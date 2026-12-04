import CollatzMoonshot.DensityZero
import CollatzMoonshot.ElemLog
import CollatzMoonshot.ElemReal
import CollatzMoonshot.GreenFunctionSyracuseEnergy
import CollatzMoonshot.SyracuseMixing
import CollatzMoonshot.TiltedSyracuseEnergy

/-!
# CollatzMoonshot.SyracuseEntropyCore

Establishes the finite Shannon entropy calculus, the normalized untilted 3-adic Syracuse
measure `syrProb`, its **Exact Entropy Concavity (`syrDelta_antitone`)**, and our original
**Exact Prime-Base `ℤ/3^Mℤ` Convolution Entropy Increase Theorem (`z3pow_conv_entropy_gain`)**
in pure core Lean 4 (zero Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms,
zero `set_option` overrides).

## Headline Theorems
1. `finEnt_nonneg`, `finEnt_le_eln`, `finEnt_concave_sum`, `finEnt_chain_rule`,
   `finEnt_cond_coarse`: Complete finite Shannon information theory on `EReal`.
2. `syrProb_two_term`, `syrProb_marginal`, `syrDelta_nonneg`, `syrDelta_antitone`:
   Exact two-term recurrence, marginal consistency, and monotone nonincreasing KL increments
   `0 ≤ syrDelta (m + 1) ≤ syrDelta m` for the untilted 3-adic Syracuse measure.
3. `z3_conv_entropy_gain`: On `ℤ/3ℤ`,
   `finEnt 3 (convZ 3 P Q) - finEnt 3 P ≥ (1 / 135) * (finEnt 3 Q)^2 * (eln 3 - finEnt 3 P)`.
4. `z3pow_conv_entropy_gain` & `z3pow_syrProb_conv_gain`: Exact zero-error multi-scale
   localization on `ℤ/3^Mℤ` via 1-step induction on `M`:
   `finEnt (3^M) (convZ (3^M) P Q) - finEnt (3^M) P ≥ (Δ_min / 135) * (finEnt (3^M) Q)^2 / M`.
-/

namespace CollatzMoonshot
namespace SyracuseEntropy

open EReal
open Classical

private theorem cancel_of_mul_eq {c x y : EReal} (hc : c ≠ 0) (h : c * x = c * y) : x = y := by
  have := inv_mul_cancel hc; grind

private theorem div_mod_mul_add (n d A : Nat) :
    n * A = (n % d) * A + (n / d) * (d * A) := by
  have h := Nat.div_add_mod n d
  conv => lhs; rw [← h]
  rw [Nat.add_mul, Nat.add_comm]
  congr 1
  rw [Nat.mul_comm d (n / d), Nat.mul_assoc]

/-! ### Part 1: Finite-Sum `sumRangeR` Bijections & Decompositions -/

private theorem pow3_pos_se (m : Nat) : 0 < 3 ^ m :=
  Nat.pow_pos (by decide)

theorem sumRangeR_ofNat (N : Nat) (f : Nat → Nat) :
    sumRangeR N (fun i => ofNat (f i)) = ofNat (sumRange N f) := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [sumRangeR_succ, ih]
    simp only [sumRange, ofNat_add]

theorem sumRangeR_ite_eq (M k : Nat) (v : EReal) (hk : k < M) :
    sumRangeR M (fun i => if i = k then v else 0) = v := by
  induction M with
  | zero => omega
  | succ M ih =>
    rw [sumRangeR_succ]
    by_cases h : M = k
    · subst h
      have h0 : sumRangeR M (fun i => if i = M then v else 0) = 0 := by
        rw [sumRangeR_congr (g := fun _ => 0) (fun i hi => by
          simp only [show i ≠ M by omega, ↓reduceIte])]
        exact sumRangeR_zero_fn M
      rw [h0]; simp only [↓reduceIte, zero_add]
    · simp only [h, ↓reduceIte, add_zero]
      exact ih (by omega)

theorem sumRangeR_ite_eq_symm (M k : Nat) (v : EReal) (hk : k < M) :
    sumRangeR M (fun i => if k = i then v else 0) = v := by
  rw [sumRangeR_congr (g := fun i => if i = k then v else 0) (fun i _ => by
    by_cases h : k = i
    · subst h; simp only [↓reduceIte]
    · have h' : i ≠ k := fun he => h he.symm
      simp only [h, h', ↓reduceIte])]
  exact sumRangeR_ite_eq M k v hk

theorem sumRangeR_bij (M : Nat) (g h : Nat → Nat) (f : Nat → EReal)
    (hg_lt : ∀ s, s < M → g s < M)
    (hh_lt : ∀ u, u < M → h u < M)
    (hhg : ∀ s, s < M → h (g s) = s)
    (hgh : ∀ u, u < M → g (h u) = u) :
    sumRangeR M (fun s => f (g s)) = sumRangeR M f := by
  have h1 : sumRangeR M (fun s => f (g s)) =
      sumRangeR M (fun s => sumRangeR M (fun u => if g s = u then f u else 0)) := by
    apply sumRangeR_congr; intro s hs
    have hsub : sumRangeR M (fun u => if g s = u then f u else 0) =
        sumRangeR M (fun u => if g s = u then f (g s) else 0) :=
      sumRangeR_congr fun u _ => by
        by_cases he : g s = u
        · rw [he]
        · simp only [he, ↓reduceIte]
    rw [hsub, sumRangeR_ite_eq_symm M (g s) (f (g s)) (hg_lt s hs)]
  rw [h1, sumRangeR_swap]
  apply sumRangeR_congr; intro u hu
  have hsub : sumRangeR M (fun s => if g s = u then f u else 0) =
      sumRangeR M (fun s => if s = h u then f u else 0) := by
    apply sumRangeR_congr; intro s hs
    have hiff : g s = u ↔ s = h u :=
      ⟨fun he => by rw [← hhg s hs, he], fun he => by rw [he, hgh u hu]⟩
    by_cases he : s = h u
    · have he' : g s = u := hiff.mpr he
      rw [he', he]; simp only [↓reduceIte]
    · have he' : g s ≠ u := fun hc => he (hiff.mp hc)
      simp only [he, he', ↓reduceIte]
  rw [hsub, sumRangeR_ite_eq M (h u) (f u) (hh_lt u hu)]

theorem sumRangeR_mul_decomp (q L : Nat) (f : Nat → EReal) :
    sumRangeR (q * L) f = sumRangeR L (fun r => sumRangeR q (fun j => f (r + j * L))) := by
  induction q with
  | zero =>
    rw [Nat.zero_mul, sumRangeR_zero]
    have h0 : (fun r => sumRangeR 0 (fun j => f (r + j * L))) = fun _ => 0 := rfl
    rw [h0, sumRangeR_zero_fn]
  | succ q ih =>
    have hadd : (q + 1) * L = q * L + L := by rw [Nat.add_mul, Nat.one_mul]
    rw [hadd, sumRangeR_append, ih]
    have hstep : (fun r => sumRangeR (q + 1) (fun j => f (r + j * L))) =
        (fun r => sumRangeR q (fun j => f (r + j * L)) + f (r + q * L)) := rfl
    rw [hstep, sumRangeR_add]
    congr 1
    exact sumRangeR_congr fun r _ => congrArg f (Nat.add_comm _ _)

theorem sumRangeR_div_mod (A B : Nat) (f : Nat → EReal) :
    sumRangeR (A * B) f = sumRangeR A (fun q => sumRangeR B (fun r => f (q * B + r))) := by
  rw [sumRangeR_mul_decomp, sumRangeR_swap]
  exact sumRangeR_congr fun q _ => sumRangeR_congr fun r _ => congrArg f (Nat.add_comm _ _)

theorem sumRangeR_mul3_split (L : Nat) (f : Nat → EReal) :
    sumRangeR (3 * L) f = sumRangeR L (fun t => f (3 * t) + f (3 * t + 1) + f (3 * t + 2)) := by
  rw [Nat.mul_comm 3 L, sumRangeR_div_mod L 3]
  apply sumRangeR_congr; intro t _
  rw [sumRangeR_succ, sumRangeR_succ, sumRangeR_succ, sumRangeR_zero]
  simp only [Nat.add_zero, zero_add]
  have h1 : t * 3 = 3 * t := Nat.mul_comm t 3
  rw [h1]

theorem sumRangeR_add_mod_bij (M c : Nat) (hM : 0 < M) (f : Nat → EReal) :
    sumRangeR M (fun x => f ((x + c) % M)) = sumRangeR M f := by
  let c' := c % M
  let invc := (M - c') % M
  have hc'lt : c' < M := Nat.mod_lt c hM
  have hsum_mod : (c + invc) % M = 0 := by
    dsimp only [invc, c']
    rw [Nat.add_mod, Nat.mod_mod]
    by_cases hc0 : c % M = 0
    · rw [hc0, Nat.sub_zero, Nat.mod_self, Nat.add_zero, Nat.zero_mod]
    · have hlt : M - c % M < M := by omega
      rw [Nat.mod_eq_of_lt hlt, show c % M + (M - c % M) = M by omega, Nat.mod_self]
  apply sumRangeR_bij M (fun x => (x + c) % M) (fun y => (y + invc) % M) f
  · intro s _; exact Nat.mod_lt _ hM
  · intro u _; exact Nat.mod_lt _ hM
  · intro s hs
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc, Nat.add_mod s,
        hsum_mod, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hs]
  · intro u hu
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc, Nat.add_comm invc c,
        Nat.add_mod u, hsum_mod, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hu]

theorem sumRangeR_mul_two_pow_bij (m rv : Nat) (f : Nat → EReal) :
    sumRangeR (3 ^ (m + 1)) (fun s => f ((2 ^ rv * s) % 3 ^ (m + 1))) =
    sumRangeR (3 ^ (m + 1)) f := by
  let M := 3 ^ (m + 1)
  let L := 2 * 3 ^ m
  have hM : 0 < M := pow3_pos_se (m + 1)
  have hL : 0 < L := by dsimp only [L]; have := pow3_pos_se m; omega
  let r := rv % L
  let invr := L - r
  have hinv_add : r + invr = L := by dsimp only [r, invr]; have := Nat.mod_lt rv hL; omega
  have hphi : 2 ^ L % M = 1 := two_pow_phi_mod_pow3 m
  have hq : ∀ q : Nat, 2 ^ (L * q) % M = 1 := by
    intro q
    induction q with
    | zero =>
      simp only [Nat.mul_zero, Nat.pow_zero]
      have h1 : 1 < M := by dsimp only [M]; have := pow3_pos_se m; rw [Nat.pow_succ]; omega
      exact Nat.mod_eq_of_lt h1
    | succ q ih =>
      rw [Nat.mul_succ, Nat.pow_add, Nat.mul_mod, ih, hphi, Nat.mul_one]
      have h1 : 1 < M := by dsimp only [M]; have := pow3_pos_se m; rw [Nat.pow_succ]; omega
      exact Nat.mod_eq_of_lt h1
  have h2rv : 2 ^ rv % M = 2 ^ r % M := by
    have hdm := Nat.div_add_mod rv L
    conv => lhs; rw [← hdm, Nat.pow_add, Nat.mul_mod, hq (rv / L), Nat.one_mul, Nat.mod_mod]
  have hmul1 : (2 ^ invr * 2 ^ rv) % M = 1 := by
    rw [Nat.mul_mod, h2rv, ← Nat.mul_mod, ← Nat.pow_add, Nat.add_comm invr r, hinv_add, hphi]
  have hmul2 : (2 ^ rv * 2 ^ invr) % M = 1 := by rw [Nat.mul_comm, hmul1]
  apply sumRangeR_bij M (fun s => (2 ^ rv * s) % M) (fun u => (2 ^ invr * u) % M) f
  · intro s _; exact Nat.mod_lt _ hM
  · intro u _; exact Nat.mod_lt _ hM
  · intro s hs
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc,
        Nat.mul_mod (2 ^ invr * 2 ^ rv), hmul1, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hs]
  · intro u hu
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc,
        Nat.mul_mod (2 ^ rv * 2 ^ invr), hmul2, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hu]

theorem sumRangeR_eq_zero_of_nonneg {N : Nat} {f : Nat → EReal}
    (hnn : ∀ i, i < N → 0 ≤ f i) (hsum : sumRangeR N f = 0) :
    ∀ i, i < N → f i = 0 := by
  intro i hi
  have hle := sumRangeR_single_le hnn hi
  rw [hsum] at hle
  exact le_antisymm hle (hnn i hi)

theorem sumRangeR_three (f : Nat → EReal) :
    sumRangeR 3 f = f 0 + f 1 + f 2 := by
  rw [sumRangeR_succ, sumRangeR_succ, sumRangeR_succ, sumRangeR_zero, zero_add]

theorem sumRangeR_two (f : Nat → EReal) :
    sumRangeR 2 f = f 0 + f 1 := by
  rw [sumRangeR_succ, sumRangeR_succ, sumRangeR_zero, zero_add]

/-! ### Part 2: Finite Shannon Entropy `finEnt` and Exact Information-Theoretic Laws -/

noncomputable def xlogx (p : EReal) : EReal :=
  if 0 < p then p * eln p else 0

theorem xlogx_zero : xlogx 0 = 0 := by
  unfold xlogx; simp only [lt_irrefl, ↓reduceIte]

theorem xlogx_nonpos {p : EReal} (hp : p ≤ 0) : xlogx p = 0 := by
  unfold xlogx
  have hnot : ¬ (0 < p) := not_lt.mpr hp
  simp only [hnot, ↓reduceIte]

theorem xlogx_pos {p : EReal} (hp : 0 < p) : xlogx p = p * eln p := by
  unfold xlogx; simp only [hp, ↓reduceIte]

theorem xlogx_le_zero {p : EReal} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : xlogx p ≤ 0 := by
  by_cases hpos : 0 < p
  · rw [xlogx_pos hpos]
    have hln : eln p ≤ 0 := by rw [← eln_one]; exact eln_mono hpos hp1
    have := mul_le_mul_of_nonneg_left hln hp0; grind
  · rw [xlogx_nonpos (not_lt.mp hpos)]; exact le_refl 0

theorem xlogx_mul {a b : EReal} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    xlogx (a * b) = a * xlogx b + b * xlogx a := by
  by_cases ha0 : a = 0
  · rw [ha0, zero_mul, xlogx_zero, zero_mul, mul_zero, add_zero]
  · by_cases hb0 : b = 0
    · rw [hb0, mul_zero, xlogx_zero, mul_zero, zero_mul, add_zero]
    · have hap : 0 < a := ⟨ha, fun h => ha0 h.symm⟩
      have hbp : 0 < b := ⟨hb, fun h => hb0 h.symm⟩
      rw [xlogx_pos (mul_pos hap hbp), xlogx_pos hap, xlogx_pos hbp, eln_mul hap hbp]; grind

theorem xlogx_div {a b : EReal} (ha : 0 ≤ a) (hb : 0 < b) :
    xlogx (a / b) = (xlogx a - a * eln b) / b := by
  by_cases ha0 : a = 0
  · rw [ha0, div_eq_mul_inv, zero_mul, xlogx_zero, zero_mul, sub_self, div_eq_mul_inv, zero_mul]
  · have hap : 0 < a := ⟨ha, fun h => ha0 h.symm⟩
    rw [xlogx_pos (div_pos hap hb), xlogx_pos hap, eln_div hap hb, div_eq_mul_inv, div_eq_mul_inv]
    grind

/-- Core KL scalar lower bound: for `0 ≤ u` and `0 < v`, `u - v ≤ xlogx u - u * eln v`. -/
theorem xlogx_sub_eln_ge {u v : EReal} (hu : 0 ≤ u) (hv : 0 < v) :
    u - v ≤ xlogx u - u * eln v := by
  by_cases hu0 : u = 0
  · rw [hu0, xlogx_zero, zero_mul]; grind
  · have hup : 0 < u := ⟨hu, fun h => hu0 h.symm⟩
    rw [xlogx_pos hup]
    have h1 := eln_le_sub_one (div_pos hv hup)
    rw [eln_div hv hup] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hu
    have hcancel : u * (v / u) = v := by
      rw [mul_comm, div_mul_cancel hu0]
    rw [mul_sub, mul_sub, hcancel, mul_one] at h2
    grind

/-- Pinsker scalar lower bound extended to `u = 0`: for `0 ≤ u`, `0 < v`,
    `(2 / 3) * ((u - v)^2 / (u + v)) ≤ xlogx u - u * eln v - (u - v)`. -/
theorem xlogx_pinsker {u v : EReal} (hu : 0 ≤ u) (hv : 0 < v) :
    ((2 : EReal) / 3) * (((u - v) * (u - v)) / (u + v)) ≤ xlogx u - u * eln v - (u - v) := by
  by_cases hu0 : u = 0
  · rw [hu0, xlogx_zero, zero_mul, zero_add]
    have hne : v ≠ 0 := (ne_of_lt hv).symm
    have hsq : ((0 - v) * (0 - v)) / v = v := by
      have h1 : (0 - v) * (0 - v) = v * v := by grind
      rw [h1, mul_div_cancel hne]
    rw [hsq]
    have h23 : (2 : EReal) / 3 ≤ 1 := by
      rw [div_le_iff (by grind : (0 : EReal) < 3)]; grind
    have hm := mul_le_mul_of_nonneg_right h23 (le_of_lt hv)
    grind
  · have hup : 0 < u := ⟨hu, fun h => hu0 h.symm⟩
    rw [xlogx_pos hup]
    have hp := pinsker_scalar hup hv
    rw [eln_div hup hv] at hp
    grind

/-- Simplified `L^2` Pinsker bound for `0 ≤ u ≤ 1, 0 < v ≤ 1`:
    `(1 / 3) * (u - v)^2 ≤ xlogx u - u * eln v - (u - v)`. -/
theorem xlogx_pinsker_sq {u v : EReal} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 < v) (hv1 : v ≤ 1) :
    ((1 : EReal) / 3) * ((u - v) * (u - v)) ≤ xlogx u - u * eln v - (u - v) := by
  refine le_trans ?_ (xlogx_pinsker hu0 hv0)
  have huv_pos : 0 < u + v := by grind
  have huv_le2 : u + v ≤ 2 := by grind
  have hinv : inv (2 : EReal) ≤ inv (u + v) := inv_le_inv huv_pos huv_le2
  have hmul := mul_le_mul_of_nonneg_left hinv (sq_nonneg (u - v))
  have hmul2 := mul_le_mul_of_nonneg_left hmul (div_nonneg (by grind : (0 : EReal) ≤ 2) (by grind : (0 : EReal) ≤ 3))
  have h2ne : (2 : EReal) ≠ 0 := by grind
  have hinv2 : (2 : EReal) * inv 2 = 1 := mul_inv_cancel h2ne
  have hL : ((2 : EReal) / 3) * ((u - v) * (u - v) * inv 2) = ((1 : EReal) / 3) * ((u - v) * (u - v)) := by
    simp only [div_eq_mul_inv]; grind
  have hR : ((2 : EReal) / 3) * ((u - v) * (u - v) * inv (u + v)) =
      ((2 : EReal) / 3) * (((u - v) * (u - v)) / (u + v)) := by
    simp only [div_eq_mul_inv]
  rwa [hL, hR] at hmul2

/-- Weighted Jensen inequality for `xlogx`:
    `xlogx (∑ w_k a_k) ≤ ∑ w_k xlogx (a_k)` for `w_k ≥ 0`, `∑ w_k = 1`, `a_k ≥ 0`. -/
theorem xlogx_convex_sum (K : Nat) (w a : Nat → EReal)
    (hw : ∀ k, k < K → 0 ≤ w k) (hw1 : sumRangeR K w = 1)
    (ha : ∀ k, k < K → 0 ≤ a k) :
    xlogx (sumRangeR K (fun k => w k * a k)) ≤ sumRangeR K (fun k => w k * xlogx (a k)) := by
  let A := sumRangeR K (fun k => w k * a k)
  have hAnn : 0 ≤ A := sumRangeR_nonneg fun k hk => mul_nonneg (hw k hk) (ha k hk)
  by_cases hA0 : A = 0
  · change xlogx A ≤ _
    rw [hA0, xlogx_zero]
    have hzero : ∀ k, k < K → w k * a k = 0 :=
      sumRangeR_eq_zero_of_nonneg (fun k hk => mul_nonneg (hw k hk) (ha k hk)) hA0
    have heq : sumRangeR K (fun k => w k * xlogx (a k)) = 0 := by
      rw [sumRangeR_congr (g := fun _ => 0) (fun k hk => by
        rcases eq_zero_or_eq_zero_of_mul_eq_zero (hzero k hk) with hw0 | ha0
        · rw [hw0, zero_mul]
        · rw [ha0, xlogx_zero, mul_zero])]
      exact sumRangeR_zero_fn K
    rw [heq]; exact le_refl 0
  · have hApos : 0 < A := ⟨hAnn, fun h => hA0 h.symm⟩
    have hpt : ∀ k, k < K → w k * (a k - A) ≤ w k * (xlogx (a k) - a k * eln A) := fun k hk =>
      mul_le_mul_of_nonneg_left (xlogx_sub_eln_ge (ha k hk) hApos) (hw k hk)
    have hsum := sumRangeR_le hpt
    have hL : sumRangeR K (fun k => w k * (a k - A)) = 0 := by
      rw [sumRangeR_congr (fun k _ => mul_sub (w k) (a k) A), sumRangeR_sub,
          sumRangeR_mul_right, hw1]; change A - 1 * A = 0; grind
    have hR : sumRangeR K (fun k => w k * (xlogx (a k) - a k * eln A)) =
        sumRangeR K (fun k => w k * xlogx (a k)) - xlogx A := by
      rw [sumRangeR_congr (fun k _ => mul_sub (w k) (xlogx (a k)) (a k * eln A)), sumRangeR_sub]
      have h2 : sumRangeR K (fun k => w k * (a k * eln A)) = A * eln A := by
        rw [sumRangeR_congr (fun k _ => (mul_assoc (w k) (a k) (eln A)).symm), sumRangeR_mul_right]
      rw [h2, xlogx_pos hApos]
    rw [hL, hR] at hsum
    grind

/-- Finite Shannon entropy `H(p) = - ∑_{i < M} xlogx (p i)`. -/
noncomputable def finEnt (M : Nat) (p : Nat → EReal) : EReal :=
  -(sumRangeR M (fun i => xlogx (p i)))

theorem finEnt_congr {M : Nat} {p q : Nat → EReal} (h : ∀ i, i < M → p i = q i) :
    finEnt M p = finEnt M q := by
  unfold finEnt; congr 1
  exact sumRangeR_congr fun i hi => congrArg xlogx (h i hi)

theorem finEnt_bij (M : Nat) (g h : Nat → Nat) (p : Nat → EReal)
    (hg_lt : ∀ s, s < M → g s < M)
    (hh_lt : ∀ u, u < M → h u < M)
    (hhg : ∀ s, s < M → h (g s) = s)
    (hgh : ∀ u, u < M → g (h u) = u) :
    finEnt M (fun s => p (g s)) = finEnt M p := by
  unfold finEnt; congr 1
  exact sumRangeR_bij M g h (fun u => xlogx (p u)) hg_lt hh_lt hhg hgh

theorem finEnt_one (p : Nat → EReal) (hp : p 0 = 1) : finEnt 1 p = 0 := by
  unfold finEnt
  rw [sumRangeR_succ, sumRangeR_zero, zero_add, hp, xlogx_pos zero_lt_one, eln_one, mul_zero]; grind

theorem finEnt_nonneg {M : Nat} {p : Nat → EReal}
    (hp : ∀ i, i < M → 0 ≤ p i) (hsum : sumRangeR M p = 1) :
    0 ≤ finEnt M p := by
  unfold finEnt
  have hle : sumRangeR M (fun i => xlogx (p i)) ≤ 0 := by
    rw [← sumRangeR_zero_fn M]
    apply sumRangeR_le; intro i hi
    have h1 : p i ≤ 1 := by rw [← hsum]; exact sumRangeR_single_le hp hi
    exact xlogx_le_zero (hp i hi) h1
  grind

theorem finEnt_le_eln {M : Nat} {p : Nat → EReal} (hM : 1 ≤ M)
    (hp : ∀ i, i < M → 0 ≤ p i) (hsum : sumRangeR M p = 1) :
    finEnt M p ≤ eln (ofNat M) := by
  have hMpos : (0 : EReal) < ofNat M := ofNat_pos (by omega)
  have hinvpos : (0 : EReal) < inv (ofNat M) := inv_pos hMpos
  have hpt : ∀ i, i < M → p i - inv (ofNat M) ≤ xlogx (p i) - p i * eln (inv (ofNat M)) :=
    fun i hi => xlogx_sub_eln_ge (hp i hi) hinvpos
  have hle := sumRangeR_le hpt
  rw [sumRangeR_sub, sumRangeR_const, hsum, mul_inv_cancel (ne_of_lt hMpos).symm, sub_self,
      sumRangeR_sub, sumRangeR_mul_right, hsum, one_mul, eln_inv hMpos] at hle
  unfold finEnt; grind

/-- Concavity of finite Shannon entropy for arbitrary finite mixtures. -/
theorem finEnt_concave_sum (K M : Nat) (w : Nat → EReal) (P : Nat → Nat → EReal)
    (hw : ∀ k, k < K → 0 ≤ w k) (hw1 : sumRangeR K w = 1)
    (hP : ∀ k, k < K → ∀ i, i < M → 0 ≤ P k i) :
    sumRangeR K (fun k => w k * finEnt M (P k)) ≤
    finEnt M (fun i => sumRangeR K (fun k => w k * P k i)) := by
  have hpt : ∀ i, i < M → xlogx (sumRangeR K (fun k => w k * P k i)) ≤
      sumRangeR K (fun k => w k * xlogx (P k i)) :=
    fun i hi => xlogx_convex_sum K w (fun k => P k i) hw hw1 (fun k hk => hP k hk i hi)
  have hsum := sumRangeR_le hpt
  rw [sumRangeR_swap] at hsum
  have hR : sumRangeR K (fun k => sumRangeR M (fun i => w k * xlogx (P k i))) =
      -(sumRangeR K (fun k => w k * finEnt M (P k))) := by
    have h1 : -(sumRangeR K (fun k => w k * finEnt M (P k))) =
        (-1 : EReal) * sumRangeR K (fun k => w k * finEnt M (P k)) := by grind
    rw [h1, ← sumRangeR_mul_left]
    apply sumRangeR_congr; intro k _
    rw [sumRangeR_mul_left]; unfold finEnt; grind
  rw [hR] at hsum
  unfold finEnt
  let A := sumRangeR M (fun i => xlogx (sumRangeR K (fun k => w k * P k i)))
  let B := sumRangeR K (fun k => w k * -(sumRangeR M (fun i => xlogx (P k i))))
  have hAB : A ≤ -B := hsum
  change B ≤ -A; grind

/-- Exact 2-component mixture concavity:
    `(1 - t) * H(P) + t * H(Q) ≤ H((1 - t) P + t Q)` for `0 ≤ t ≤ 1`. -/
theorem finEnt_mix2_ge {M : Nat} {t : EReal} {P Q : Nat → EReal}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hP : ∀ i, i < M → 0 ≤ P i) (hQ : ∀ i, i < M → 0 ≤ Q i) :
    (1 - t) * finEnt M P + t * finEnt M Q ≤
    finEnt M (fun i => (1 - t) * P i + t * Q i) := by
  let w : Nat → EReal := fun k => if k = 0 then 1 - t else t
  let fam : Nat → Nat → EReal := fun k => if k = 0 then P else Q
  have hc := finEnt_concave_sum 2 M w fam
    (fun k _ => by dsimp only [w]; by_cases h : k = 0 <;> simp only [h, ↓reduceIte] <;> grind)
    (by rw [sumRangeR_two]; dsimp only [w]; simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide]; grind)
    (fun k _ i hi => by dsimp only [fam]; by_cases h : k = 0 <;> simp only [h, ↓reduceIte]; exact hP i hi; exact hQ i hi)
  have hL : sumRangeR 2 (fun k => w k * finEnt M (fam k)) =
      (1 - t) * finEnt M P + t * finEnt M Q := by
    rw [sumRangeR_two]; dsimp only [w, fam]
    simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide]
  have hR : finEnt M (fun i => sumRangeR 2 (fun k => w k * fam k i)) =
      finEnt M (fun i => (1 - t) * P i + t * Q i) := by
    apply finEnt_congr; intro i _
    rw [sumRangeR_two]; dsimp only [w, fam]
    simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide]
  rwa [hL, hR] at hc

/-- Exact Chain Rule for finite Shannon entropy on `[0, A) × [0, B)`. -/
theorem finEnt_chain_rule (A B : Nat) (J : Nat → Nat → EReal)
    (hJ : ∀ a, a < A → ∀ b, b < B → 0 ≤ J a b) :
    let p : Nat → EReal := fun a => sumRangeR B (fun b => J a b);
    let c : Nat → Nat → EReal := fun a b => if 0 < p a then J a b / p a else 0;
    -(sumRangeR A (fun a => sumRangeR B (fun b => xlogx (J a b)))) =
    finEnt A p + sumRangeR A (fun a => p a * finEnt B (c a)) := by
  intro p c
  have hpt : ∀ a, a < A → -(sumRangeR B (fun b => xlogx (J a b))) =
      -(xlogx (p a)) + p a * finEnt B (c a) := by
    intro a ha
    have hpnn : 0 ≤ p a := sumRangeR_nonneg fun b hb => hJ a ha b hb
    by_cases hp0 : p a = 0
    · have hJb0 : ∀ b, b < B → J a b = 0 := sumRangeR_eq_zero_of_nonneg (fun b hb => hJ a ha b hb) hp0
      have hsum0 : sumRangeR B (fun b => xlogx (J a b)) = 0 := by
        rw [sumRangeR_congr (g := fun _ => 0) (fun b hb => by rw [hJb0 b hb, xlogx_zero])]
        exact sumRangeR_zero_fn B
      rw [hsum0, hp0, xlogx_zero, zero_mul]; grind
    · have hpp : 0 < p a := ⟨hpnn, fun h => hp0 h.symm⟩
      have hterm : ∀ b, b < B → xlogx (J a b) = p a * xlogx (c a b) + c a b * xlogx (p a) := by
        intro b hb
        have hcb : c a b = J a b / p a := by dsimp only [c]; simp only [hpp, ↓reduceIte]
        have hJeq : J a b = p a * c a b := by rw [hcb, mul_comm, div_mul_cancel hp0]
        conv => lhs; rw [hJeq]
        exact xlogx_mul hpnn (by rw [hcb]; exact div_nonneg (hJ a ha b hb) hpnn)
      rw [sumRangeR_congr hterm, sumRangeR_add, sumRangeR_mul_left, sumRangeR_mul_right]
      have hcsum : sumRangeR B (fun b => c a b) = 1 := by
        rw [sumRangeR_congr (fun b _ => show c a b = J a b * inv (p a) by
          dsimp only [c]; simp only [hpp, ↓reduceIte, div_eq_mul_inv]),
          sumRangeR_mul_right]
        exact mul_inv_cancel hp0
      rw [hcsum, one_mul]; unfold finEnt; grind
  have hsum : -(sumRangeR A (fun a => sumRangeR B (fun b => xlogx (J a b)))) =
      sumRangeR A (fun a => -(sumRangeR B (fun b => xlogx (J a b)))) := by
    have h1 : -(sumRangeR A (fun a => sumRangeR B (fun b => xlogx (J a b)))) =
        (-1 : EReal) * sumRangeR A (fun a => sumRangeR B (fun b => xlogx (J a b))) := by grind
    rw [h1, ← sumRangeR_mul_left]
    exact sumRangeR_congr fun a _ => by grind
  rw [hsum, sumRangeR_congr hpt, sumRangeR_add]
  congr 1
  unfold finEnt
  have h1 : -(sumRangeR A (fun a => xlogx (p a))) =
      (-1 : EReal) * sumRangeR A (fun a => xlogx (p a)) := by grind
  rw [h1, ← sumRangeR_mul_left]
  exact sumRangeR_congr fun a _ => by grind

/-- Coarse-graining / conditioning-reduces-entropy inequality:
    if `f : Nat → Nat` maps `[0, A)` into `[0, C)`, then conditioning on `a` gives
    `≤` conditional entropy than conditioning on `f a`. -/
theorem finEnt_cond_coarse (A B C : Nat) (f : Nat → Nat) (hf : ∀ a, a < A → f a < C)
    (J : Nat → Nat → EReal) (hJ : ∀ a, a < A → ∀ b, b < B → 0 ≤ J a b) :
    let p : Nat → EReal := fun a => sumRangeR B (fun b => J a b)
    let c : Nat → Nat → EReal := fun a b => if 0 < p a then J a b / p a else 0
    let K : Nat → Nat → EReal := fun y b => sumRangeR A (fun a => if f a = y then J a b else 0)
    let q : Nat → EReal := fun y => sumRangeR B (fun b => K y b)
    let d : Nat → Nat → EReal := fun y b => if 0 < q y then K y b / q y else 0
    sumRangeR A (fun a => p a * finEnt B (c a)) ≤ sumRangeR C (fun y => q y * finEnt B (d y)) := by
  intro p c K q d
  have hq_eq : ∀ y, q y = sumRangeR A (fun a => if f a = y then p a else 0) := by
    intro y
    dsimp only [q, K, p]
    rw [sumRangeR_swap]
    apply sumRangeR_congr; intro a _
    by_cases he : f a = y
    · simp only [he, ↓reduceIte]
    · simp only [he, ↓reduceIte, sumRangeR_zero_fn]
  have hL_part : sumRangeR A (fun a => p a * finEnt B (c a)) =
      sumRangeR C (fun y => sumRangeR A (fun a => if f a = y then p a * finEnt B (c a) else 0)) := by
    rw [sumRangeR_swap]
    apply sumRangeR_congr; intro a ha
    exact (sumRangeR_ite_eq_symm C (f a) (p a * finEnt B (c a)) (hf a ha)).symm
  rw [hL_part]
  apply sumRangeR_le; intro y _
  have hqnn : 0 ≤ q y := sumRangeR_nonneg fun b hb =>
    sumRangeR_nonneg fun a ha => by split; exact hJ a ha b hb; exact le_refl 0
  by_cases hq0 : q y = 0
  · rw [hq0, zero_mul]
    rw [hq_eq] at hq0
    have hp0 : ∀ a, a < A → (if f a = y then p a else 0) = 0 :=
      sumRangeR_eq_zero_of_nonneg
        (fun a ha => by split; exact sumRangeR_nonneg fun b hb => hJ a ha b hb; exact le_refl 0) hq0
    have hzero : sumRangeR A (fun a => if f a = y then p a * finEnt B (c a) else 0) = 0 := by
      rw [sumRangeR_congr (g := fun _ => 0) (fun a ha => by
        by_cases he : f a = y
        · have hpa := hp0 a ha; simp only [he, ↓reduceIte] at hpa ⊢; rw [hpa, zero_mul]
        · simp only [he, ↓reduceIte])]
      exact sumRangeR_zero_fn A
    rw [hzero]; exact le_refl 0
  · have hqp : 0 < q y := ⟨hqnn, fun h => hq0 h.symm⟩
    let w : Nat → EReal := fun a => (if f a = y then p a else 0) / q y
    have hw : ∀ a, a < A → 0 ≤ w a := fun a ha =>
      div_nonneg (by split; exact sumRangeR_nonneg fun b hb => hJ a ha b hb; exact le_refl 0) hqnn
    have hw1 : sumRangeR A w = 1 := by
      dsimp only [w]
      rw [sumRangeR_congr (fun a _ => div_eq_mul_inv _ _), sumRangeR_mul_right, ← hq_eq y]
      exact mul_inv_cancel hq0
    have hc_nn : ∀ a, a < A → ∀ b, b < B → 0 ≤ c a b := fun a ha b hb => by
      dsimp only [c]; split
      · exact div_nonneg (hJ a ha b hb) (sumRangeR_nonneg fun b' hb' => hJ a ha b' hb')
      · exact le_refl 0
    have hconc := finEnt_concave_sum A B w c hw hw1 hc_nn
    have hmix_eq : ∀ b, b < B → sumRangeR A (fun a => w a * c a b) = d y b := by
      intro b hb
      dsimp only [w, d, K]; simp only [hqp, ↓reduceIte]
      have hterm : ∀ a, a < A → (if f a = y then p a else 0) / q y * c a b =
          (if f a = y then J a b else 0) * inv (q y) := by
        intro a ha
        by_cases he : f a = y
        · simp only [he, ↓reduceIte]
          have hpnn : 0 ≤ p a := sumRangeR_nonneg fun b' hb' => hJ a ha b' hb'
          by_cases hpa0 : p a = 0
          · have hJb0 := sumRangeR_eq_zero_of_nonneg (fun b' hb' => hJ a ha b' hb') hpa0 b hb
            rw [hpa0, hJb0, div_eq_mul_inv, zero_mul, zero_mul]
          · have hpap : 0 < p a := ⟨hpnn, fun h => hpa0 h.symm⟩
            dsimp only [c]; simp only [hpap, ↓reduceIte, div_eq_mul_inv]
            have hcan := mul_inv_cancel hpa0
            grind
        · simp only [he, ↓reduceIte, div_eq_mul_inv, zero_mul]
      rw [sumRangeR_congr hterm, sumRangeR_mul_right, div_eq_mul_inv]
    rw [finEnt_congr hmix_eq] at hconc
    have hm := mul_le_mul_of_nonneg_left hconc hqnn
    have hL_eq : q y * sumRangeR A (fun a => w a * finEnt B (c a)) =
        sumRangeR A (fun a => if f a = y then p a * finEnt B (c a) else 0) := by
      rw [← sumRangeR_mul_left]
      apply sumRangeR_congr; intro a _
      dsimp only [w]
      have hcan := mul_inv_cancel hq0
      by_cases he : f a = y
      · simp only [he, ↓reduceIte, div_eq_mul_inv]; grind
      · simp only [he, ↓reduceIte, div_eq_mul_inv, zero_mul, mul_zero]
    rwa [hL_eq] at hm

/-! ### Part 3: Normalized Syracuse Measure `syrProb` and Exact Entropy Concavity -/

/-- Normalized untilted (`r = 1/2`) 3-adic Syracuse measure mod `3^m` in `EReal`. -/
noncomputable def syrProb (m s : Nat) : EReal :=
  ofNat (muTiltNum 1 2 m s) / ofNat (tiltDenom 1 2 m)

theorem tiltDenom_half_pos (m : Nat) : (0 : EReal) < ofNat (tiltDenom 1 2 m) :=
  ofNat_pos (tiltDenom_pos 1 2 m (by decide))

theorem syrProb_nonneg (m s : Nat) : 0 ≤ syrProb m s :=
  div_nonneg (ofNat_nonneg _) (ofNat_nonneg _)

theorem syrProb_sum_one (m : Nat) : sumRangeR (3 ^ m) (syrProb m) = 1 := by
  unfold syrProb
  rw [sumRangeR_congr (fun s _ => div_eq_mul_inv _ _), sumRangeR_mul_right,
      sumRangeR_ofNat, sumRange_muTiltNum 1 2 m (by decide)]
  exact mul_inv_cancel (ne_of_lt (tiltDenom_half_pos m)).symm

theorem syrProb_zero_eq (s : Nat) : syrProb 0 s = if s = 0 then 1 else 0 := by
  unfold syrProb muTiltNum tiltDenom
  have h1 : inv (ofNat 1) = 1 := by
    have := mul_inv_cancel (x := (1 : EReal)) (by grind); rw [ofNat_one]; grind
  by_cases hs : s = 0
  · simp only [hs, ↓reduceIte, div_eq_mul_inv]; rw [h1, ofNat_one, mul_one]
  · simp only [hs, ↓reduceIte, div_eq_mul_inv, ofNat_zero, zero_mul]

theorem syrProb_zero_of_dvd3 (m s : Nat) (hm : 1 ≤ m) (hs : s % 3 = 0) :
    syrProb m s = 0 := by
  cases m with
  | zero => omega
  | succ k =>
    unfold syrProb
    have h0 : muTiltNum 1 2 (k + 1) s = 0 := by
      simp only [muTiltNum]
      have hzero : sumRange (2 * 3 ^ k) (fun rv =>
          let val := (2 ^ rv * s) % 3 ^ (k + 1)
          if val % 3 = 1 then tiltStepNum 1 2 (2 * 3 ^ k) rv * muTiltNum 1 2 k (val / 3) else 0) =
          sumRange (2 * 3 ^ k) (fun _ => 0) := by
        have hcongr : ∀ N (f g : Nat → Nat), (∀ i, i < N → f i = g i) → sumRange N f = sumRange N g := by
          intro N f g h
          induction N with
          | zero => rfl
          | succ N ih => simp only [sumRange]; rw [ih (fun i hi => h i (by omega)), h N (by omega)]
        apply hcongr; intro rv _
        have h3dvd : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
        have hm3 : (2 ^ rv * s) % 3 ^ (k + 1) % 3 = 0 := by
          rw [h3dvd, Nat.mod_mul_right_mod, Nat.mul_mod, hs, Nat.mul_zero, Nat.zero_mod]
        simp only [show (2 ^ rv * s) % 3 ^ (k + 1) % 3 ≠ 1 by omega, ↓reduceIte]
      have hsr0 : ∀ N, sumRange N (fun _ => 0) = 0 := by
        intro N; induction N with | zero => rfl | succ N ih => simp only [sumRange, ih, Nat.add_zero]
      rw [hzero, hsr0]
    rw [h0, ofNat_zero, div_eq_mul_inv, zero_mul]

/-- Exact normalized 2-term Syracuse recurrence:
    `syrProb (m + 1) s = (1 / 2) * syrProb (m + 1) ((2 * s) % 3^(m + 1)) +
      (1 / 2) * (if ((2 * s) % 3^(m + 1)) % 3 = 1 then syrProb m (((2 * s) % 3^(m + 1)) / 3) else 0)`. -/
theorem syrProb_two_term (m s : Nat) :
    syrProb (m + 1) s =
      ((1 : EReal) / 2) * syrProb (m + 1) ((2 * s) % 3 ^ (m + 1)) +
      ((1 : EReal) / 2) * (if ((2 * s) % 3 ^ (m + 1)) % 3 = 1 then
        syrProb m (((2 * s) % 3 ^ (m + 1)) / 3) else 0) := by
  have hdiff := muTiltNum_two_term_diff 1 2 m s (by decide)
  have h12 : 2 - 1 = 1 := by decide
  have h1pow : 1 ^ (2 * 3 ^ m) = 1 := Nat.one_pow _
  rw [h12, Nat.one_mul, Nat.one_mul, h1pow] at hdiff
  have hdiffR := congrArg ofNat hdiff
  rw [ofNat_mul, ofNat_add] at hdiffR
  let D1 := ofNat (tiltDenom 1 2 (m + 1))
  let D0 := ofNat (tiltDenom 1 2 m)
  let Δ := ofNat (2 ^ (2 * 3 ^ m) - 1)
  have hD1_eq : D1 = D0 * Δ := by
    dsimp only [D1, D0, Δ, tiltDenom]; rw [h1pow, ofNat_mul]
  have hD1_pos : 0 < D1 := tiltDenom_half_pos (m + 1)
  have hD0_pos : 0 < D0 := tiltDenom_half_pos m
  have hD1_ne : D1 ≠ 0 := (ne_of_lt hD1_pos).symm
  have hD0_ne : D0 ≠ 0 := (ne_of_lt hD0_pos).symm
  have h2ne : (2 : EReal) ≠ 0 := by grind
  have h2can : (2 : EReal) * inv 2 = 1 := mul_inv_cancel h2ne
  have hD1can : D1 * inv D1 = 1 := mul_inv_cancel hD1_ne
  have hD0can : D0 * inv D0 = 1 := mul_inv_cancel hD0_ne
  have hΔ_div : Δ * inv D1 = inv D0 := by
    have hmul : (Δ * inv D1) * D0 = 1 := by
      have : (Δ * inv D1) * D0 = (D0 * Δ) * inv D1 := by grind
      rw [this, ← hD1_eq, hD1can]
    grind
  unfold syrProb
  change ofNat (muTiltNum 1 2 (m + 1) s) / D1 =
    ((1 : EReal) / 2) * (ofNat (muTiltNum 1 2 (m + 1) ((2 * s) % 3 ^ (m + 1))) / D1) +
    ((1 : EReal) / 2) * (if ((2 * s) % 3 ^ (m + 1)) % 3 = 1 then
      ofNat (muTiltNum 1 2 m (((2 * s) % 3 ^ (m + 1)) / 3)) / D0 else 0)
  by_cases hc : ((2 * s) % 3 ^ (m + 1)) % 3 = 1
  · simp only [hc, ↓reduceIte] at hdiffR ⊢
    rw [ofNat_mul] at hdiffR
    have h2eq : ofNat 2 = (2 : EReal) := rfl
    rw [h2eq] at hdiffR
    simp only [div_eq_mul_inv]
    have hstep := congrArg (fun z => z * (inv 2 * inv D1)) hdiffR
    grind
  · simp only [hc, ↓reduceIte, ofNat_zero, add_zero] at hdiffR ⊢
    have h2eq : ofNat 2 = (2 : EReal) := rfl
    rw [h2eq] at hdiffR
    simp only [div_eq_mul_inv]
    have hstep := congrArg (fun z => z * (inv 2 * inv D1)) hdiffR
    grind

/-- Uniqueness helper: if `f : Nat → EReal` satisfies `f w = (1/2) * f ((2 * w) % 3^(m+1))`
    on `[0, 3^(m+1))`, then `f w = 0` for all `w < 3^(m+1)`. -/
theorem zero_of_half_mul2_eq (m : Nat) (f : Nat → EReal)
    (hrec : ∀ w, w < 3 ^ (m + 1) → f w = ((1 : EReal) / 2) * f ((2 * w) % 3 ^ (m + 1))) :
    ∀ w, w < 3 ^ (m + 1) → f w = 0 := by
  have hsum_abs : sumRangeR (3 ^ (m + 1)) (fun w => (f w).abs) =
      ((1 : EReal) / 2) * sumRangeR (3 ^ (m + 1)) (fun w => (f w).abs) := by
    have h1 : sumRangeR (3 ^ (m + 1)) (fun w => (f w).abs) =
        sumRangeR (3 ^ (m + 1)) (fun w => ((1 : EReal) / 2) * (f ((2 * w) % 3 ^ (m + 1))).abs) := by
      apply sumRangeR_congr; intro w hw
      rw [hrec w hw, abs_mul, abs_of_nonneg (div_nonneg (by grind) (by grind))]
    conv => lhs; rw [h1]
    rw [sumRangeR_mul_left]
    have hbij : sumRangeR (3 ^ (m + 1)) (fun w => (f ((2 * w) % 3 ^ (m + 1))).abs) =
        sumRangeR (3 ^ (m + 1)) (fun w => (f w).abs) := by
      simpa only [Nat.pow_one] using sumRangeR_mul_two_pow_bij m 1 (fun u => (f u).abs)
    rw [hbij]
  have h2ne : (2 : EReal) ≠ 0 := by grind
  have hhalf : ((1 : EReal) / 2) * 2 = 1 := div_mul_cancel h2ne
  have hS0 : sumRangeR (3 ^ (m + 1)) (fun w => (f w).abs) = 0 := by grind
  intro w hw
  have habs0 := sumRangeR_eq_zero_of_nonneg (fun u _ => abs_nonneg (f u)) hS0 w hw
  exact abs_eq_zero.mp habs0

/-- Helper: summing a function over the 3 lifts `(2 * (w + j * 3^(m+1))) % 3^(m+2)`
    equals summing over `(2 * w) % 3^(m+1) + k * 3^(m+1)`. -/
theorem sum3_two_mul_lifts (m w : Nat) (F : Nat → EReal) :
    sumRangeR 3 (fun j => F ((2 * (w + j * 3 ^ (m + 1))) % 3 ^ (m + 2))) =
    sumRangeR 3 (fun k => F ((2 * w) % 3 ^ (m + 1) + k * 3 ^ (m + 1))) := by
  let A := 3 ^ (m + 1)
  have hApos : 0 < A := pow3_pos_se (m + 1)
  have h3A : 3 ^ (m + 2) = 3 * A := by dsimp only [A]; rw [Nat.pow_succ, Nat.mul_comm]
  rw [h3A]
  let r := (2 * w) % A
  let q := (2 * w) / A
  have hdm : A * q + r = 2 * w := Nat.div_add_mod (2 * w) A
  have hrlt : r < A := Nat.mod_lt _ hApos
  have hform : ∀ j, (2 * (w + j * A)) % (3 * A) = r + ((q + 2 * j) % 3) * A := by
    intro j
    have h1 : 2 * (w + j * A) = r + (q + 2 * j) * A := by
      have : 2 * (w + j * A) = 2 * w + (2 * j) * A := by rw [Nat.mul_add, Nat.mul_assoc]
      rw [this, ← hdm, Nat.add_mul, Nat.mul_comm A q]; omega
    have h2 : r + (q + 2 * j) * A = (r + ((q + 2 * j) % 3) * A) + ((q + 2 * j) / 3) * (3 * A) := by
      rw [div_mod_mul_add (q + 2 * j) 3 A, Nat.add_assoc]
    have hlt : r + ((q + 2 * j) % 3) * A < 3 * A := by
      have hmod3 : (q + 2 * j) % 3 < 3 := Nat.mod_lt _ (by decide)
      have hle : ((q + 2 * j) % 3 + 1) * A ≤ 3 * A := Nat.mul_le_mul_right A (by omega)
      rw [Nat.add_mul, Nat.one_mul] at hle; omega
    rw [h1, h2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  rw [sumRangeR_congr (fun j _ => congrArg F (hform j))]
  apply sumRangeR_bij 3 (fun j => (q + 2 * j) % 3) (fun k => (2 * k + q) % 3)
    (fun k => F (r + k * A))
  · intro s _; exact Nat.mod_lt _ (by decide)
  · intro u _; exact Nat.mod_lt _ (by decide)
  · intro s hs; omega
  · intro u hu; omega

/-- Helper: `(r + k * 3^(m+1)) / 3 = r / 3 + k * 3^m`. -/
theorem add_mul_pow3_div3 (m r k : Nat) :
    (r + k * 3 ^ (m + 1)) / 3 = r / 3 + k * 3 ^ m := by
  have h1 : k * 3 ^ (m + 1) = (k * 3 ^ m) * 3 := by
    rw [Nat.pow_succ, ← Nat.mul_assoc]
  rw [h1, Nat.add_mul_div_right _ _ (by decide)]

/-- Helper: `(r + k * 3^(m+1)) % 3 = r % 3`. -/
theorem add_mul_pow3_mod3 (m r k : Nat) :
    (r + k * 3 ^ (m + 1)) % 3 = r % 3 := by
  have h1 : k * 3 ^ (m + 1) = (k * 3 ^ m) * 3 := by
    rw [Nat.pow_succ, ← Nat.mul_assoc]
  rw [h1, Nat.add_mul_mod_self_right]

/-- Exact marginal consistency of `syrProb`:
    `∑_{j < 3} syrProb (m + 1) (w + j * 3^m) = syrProb m w` for every `m` and `w < 3^m`. -/
theorem syrProb_marginal (m : Nat) :
    ∀ w, w < 3 ^ m → sumRangeR 3 (fun j => syrProb (m + 1) (w + j * 3 ^ m)) = syrProb m w := by
  induction m with
  | zero =>
    intro w hw
    have hw0 : w = 0 := by simpa using hw
    subst hw0
    have h1 : sumRangeR 3 (fun j => syrProb 1 (0 + j * 3 ^ 0)) = sumRangeR (3 ^ 1) (syrProb 1) :=
      sumRangeR_congr fun j _ => congrArg (syrProb 1) (by omega)
    rw [h1, syrProb_sum_one 1, syrProb_zero_eq 0]; simp only [↓reduceIte]
  | succ m ih =>
    let d : Nat → EReal := fun w =>
      sumRangeR 3 (fun j => syrProb (m + 2) (w + j * 3 ^ (m + 1))) - syrProb (m + 1) w
    have hrec : ∀ w, w < 3 ^ (m + 1) → d w = ((1 : EReal) / 2) * d ((2 * w) % 3 ^ (m + 1)) := by
      intro w hw
      dsimp only [d]
      have hS1 : sumRangeR 3 (fun j => syrProb (m + 2) (w + j * 3 ^ (m + 1))) =
          ((1 : EReal) / 2) * sumRangeR 3 (fun k => syrProb (m + 2) ((2 * w) % 3 ^ (m + 1) + k * 3 ^ (m + 1))) +
          ((1 : EReal) / 2) * (if ((2 * w) % 3 ^ (m + 1)) % 3 = 1 then
            syrProb m (((2 * w) % 3 ^ (m + 1)) / 3) else 0) := by
        rw [sumRangeR_congr (fun j _ => syrProb_two_term (m + 1) (w + j * 3 ^ (m + 1))),
            sumRangeR_add, sumRangeR_mul_left, sumRangeR_mul_left]
        congr 1
        · congr 1
          exact sum3_two_mul_lifts m w (syrProb (m + 2))
        · congr 1
          rw [sum3_two_mul_lifts m w (fun u => if u % 3 = 1 then syrProb (m + 1) (u / 3) else 0)]
          by_cases hc : ((2 * w) % 3 ^ (m + 1)) % 3 = 1
          · simp only [hc, ↓reduceIte]
            have hcongr : sumRangeR 3 (fun k =>
                if ((2 * w) % 3 ^ (m + 1) + k * 3 ^ (m + 1)) % 3 = 1 then
                  syrProb (m + 1) (((2 * w) % 3 ^ (m + 1) + k * 3 ^ (m + 1)) / 3) else 0) =
                sumRangeR 3 (fun k => syrProb (m + 1) (((2 * w) % 3 ^ (m + 1)) / 3 + k * 3 ^ m)) := by
              apply sumRangeR_congr; intro k _
              rw [add_mul_pow3_mod3, add_mul_pow3_div3]; simp only [hc, ↓reduceIte]
            rw [hcongr]
            have hdivlt : ((2 * w) % 3 ^ (m + 1)) / 3 < 3 ^ m := by
              have hlt := Nat.mod_lt (2 * w) (pow3_pos_se (m + 1))
              have h3 : 3 ^ (m + 1) = 3 * 3 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
              omega
            exact ih _ hdivlt
          · simp only [hc, ↓reduceIte]
            rw [sumRangeR_congr (g := fun _ => 0) (fun k _ => by
              rw [add_mul_pow3_mod3]; simp only [hc, ↓reduceIte])]
            exact sumRangeR_zero_fn 3
      rw [hS1, syrProb_two_term m w]
      grind
    intro w hw
    have h0 := zero_of_half_mul2_eq m d hrec w hw
    dsimp only [d] at h0; grind

/-- Multi-scale projection `projMod M k P r = ∑_{t < 3^(M - k)} P (r + t * 3^k)`. -/
noncomputable def projMod (M k : Nat) (P : Nat → EReal) (r : Nat) : EReal :=
  sumRangeR (3 ^ (M - k)) (fun t => P (r + t * 3 ^ k))

/-- Single-scale top-trit marginal `marg3 M P r = ∑_{d < 3} P (r + d * 3^M)`. -/
noncomputable def marg3 (M : Nat) (P : Nat → EReal) (r : Nat) : EReal :=
  sumRangeR 3 (fun d => P (r + d * 3 ^ M))

theorem projMod_self (M : Nat) (P : Nat → EReal) (r : Nat) :
    projMod M M P r = P r := by
  unfold projMod; rw [Nat.sub_self, Nat.pow_zero, sumRangeR_succ, sumRangeR_zero, zero_add]
  simp only [Nat.zero_mul, Nat.add_zero]

theorem projMod_succ_self (M : Nat) (P : Nat → EReal) (r : Nat) :
    projMod (M + 1) M P r = marg3 M P r := by
  unfold projMod marg3
  have h1 : M + 1 - M = 1 := by omega
  rw [h1, Nat.pow_one]

theorem projMod_marg3 {M k : Nat} (hk : k ≤ M) (P : Nat → EReal) (r : Nat) :
    projMod M k (marg3 M P) r = projMod (M + 1) k P r := by
  unfold projMod marg3
  have hpow : 3 ^ M = 3 ^ (M - k) * 3 ^ k := by
    rw [← Nat.pow_add, show M - k + k = M by omega]
  have hsub : M + 1 - k = (M - k) + 1 := by omega
  rw [hsub, Nat.pow_succ, Nat.mul_comm (3 ^ (M - k)) 3, sumRangeR_mul_decomp 3 (3 ^ (M - k))]
  apply sumRangeR_congr; intro t _
  apply sumRangeR_congr; intro d _
  congr 1
  rw [hpow, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]

theorem projMod_syrProb {M k : Nat} (hk : k ≤ M) :
    ∀ r, r < 3 ^ k → projMod M k (syrProb M) r = syrProb k r := by
  have hd : M = k + (M - k) := by omega
  induction hdiff : M - k generalizing M with
  | zero =>
    have hEq : M = k := by omega
    subst hEq; intro r _; exact projMod_self _ (syrProb _) r
  | succ d ih =>
    intro r hr
    have hM : M = (M - 1) + 1 := by omega
    have hk' : k ≤ M - 1 := by omega
    rw [hM, ← projMod_marg3 hk' (syrProb (M - 1 + 1)) r]
    have hmarg : ∀ u, u < 3 ^ (M - 1) → marg3 (M - 1) (syrProb (M - 1 + 1)) u = syrProb (M - 1) u :=
      syrProb_marginal (M - 1)
    have hcongr : projMod (M - 1) k (marg3 (M - 1) (syrProb (M - 1 + 1))) r =
        projMod (M - 1) k (syrProb (M - 1)) r := by
      unfold projMod
      apply sumRangeR_congr; intro t ht
      apply hmarg
      have hpow : 3 ^ (M - 1) = 3 ^ (M - 1 - k) * 3 ^ k := by
        rw [← Nat.pow_add, show M - 1 - k + k = M - 1 by omega]
      rw [hpow]
      have hle : (t + 1) * 3 ^ k ≤ 3 ^ (M - 1 - k) * 3 ^ k := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at hle; omega
    rw [hcongr]
    exact ih hk' (by omega) (by omega) r hr

/-- KL divergence to uniform on `ℤ/3^mℤ`: `syrKL m = m * eln 3 - finEnt (3^m) (syrProb m)`. -/
noncomputable def syrKL (m : Nat) : EReal :=
  ofNat m * eln 3 - finEnt (3 ^ m) (syrProb m)

/-- Single-scale KL increment `syrDelta m = syrKL (m + 1) - syrKL m`. -/
noncomputable def syrDelta (m : Nat) : EReal :=
  syrKL (m + 1) - syrKL m

theorem syrKL_zero : syrKL 0 = 0 := by
  unfold syrKL
  rw [ofNat_zero, zero_mul, Nat.pow_zero, finEnt_one _ (by rw [syrProb_zero_eq]; simp only [↓reduceIte])]
  grind

theorem syrKL_nonneg (m : Nat) : 0 ≤ syrKL m := by
  unfold syrKL
  have hle := finEnt_le_eln (M := 3 ^ m) (p := syrProb m)
    (pow3_pos_se m) (fun s _ => syrProb_nonneg m s) (syrProb_sum_one m)
  have hln3 : eln (ofNat (3 ^ m)) = ofNat m * eln 3 := by
    have h3 : ofNat 3 = (3 : EReal) := rfl
    rw [ofNat_pow, h3, eln_pow (by grind : (0 : EReal) < 3)]
  rw [hln3] at hle; grind

theorem syrDelta_eq (m : Nat) :
    syrDelta m = eln 3 - (finEnt (3 ^ (m + 1)) (syrProb (m + 1)) - finEnt (3 ^ m) (syrProb m)) := by
  unfold syrDelta syrKL
  rw [ofNat_add, ofNat_one]; grind

theorem syrKL_eq_sum_delta (m : Nat) :
    syrKL m = sumRangeR m syrDelta := by
  induction m with
  | zero => rw [syrKL_zero, sumRangeR_zero]
  | succ m ih => rw [sumRangeR_succ, ← ih]; unfold syrDelta; grind

/-- Nonnegativity of `syrDelta m`: `H(μ_{m+1}) - H(μ_m) ≤ eln 3`. -/
theorem syrDelta_nonneg (m : Nat) : 0 ≤ syrDelta m := by
  rw [syrDelta_eq]
  let A := 3 ^ m
  let J : Nat → Nat → EReal := fun w d => syrProb (m + 1) (w + d * A)
  have hJnn : ∀ w, w < A → ∀ d, d < 3 → 0 ≤ J w d := fun _ _ _ _ => syrProb_nonneg _ _
  have hchain := finEnt_chain_rule A 3 J hJnn
  dsimp only at hchain
  have hL : -(sumRangeR A (fun w => sumRangeR 3 (fun d => xlogx (J w d)))) =
      finEnt (3 ^ (m + 1)) (syrProb (m + 1)) := by
    unfold finEnt; congr 1
    have hpow : 3 ^ (m + 1) = 3 * A := by dsimp only [A]; rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow, sumRangeR_mul_decomp 3 A]
  have hm_eq : ∀ w, w < A → sumRangeR 3 (fun d => J w d) = syrProb m w := syrProb_marginal m
  rw [hL, finEnt_congr hm_eq] at hchain
  have hcond_le : sumRangeR A (fun w => (sumRangeR 3 (fun d => J w d)) *
      finEnt 3 (fun d => if 0 < sumRangeR 3 (fun d' => J w d') then J w d / sumRangeR 3 (fun d' => J w d') else 0)) ≤
      eln 3 := by
    have hpt : ∀ w, w < A → (sumRangeR 3 (fun d => J w d)) *
        finEnt 3 (fun d => if 0 < sumRangeR 3 (fun d' => J w d') then J w d / sumRangeR 3 (fun d' => J w d') else 0) ≤
        syrProb m w * eln 3 := by
      intro w hw
      rw [hm_eq w hw]
      have hpnn := syrProb_nonneg m w
      by_cases hp0 : syrProb m w = 0
      · rw [hp0, zero_mul, zero_mul]; exact le_refl 0
      · have hpp : 0 < syrProb m w := ⟨hpnn, fun h => hp0 h.symm⟩
        apply mul_le_mul_of_nonneg_left _ hpnn
        have hsum1 : sumRangeR 3 (fun d => if 0 < syrProb m w then J w d / syrProb m w else 0) = 1 := by
          rw [sumRangeR_congr (g := fun d => J w d * inv (syrProb m w))
                (fun d _ => by simp only [hpp, ↓reduceIte, div_eq_mul_inv]),
              sumRangeR_mul_right, hm_eq w hw]
          exact mul_inv_cancel hp0
        have hle := finEnt_le_eln (M := 3) (by decide)
          (fun d _ => by simp only [hpp, ↓reduceIte]; exact div_nonneg (syrProb_nonneg _ _) hpnn) hsum1
        exact hle
    have hs := sumRangeR_le hpt
    rw [sumRangeR_mul_right, syrProb_sum_one m, one_mul] at hs
    exact hs
  grind

/-- Exact binary-choice joint distribution `syrJoint m s e` on `[0, 3^(m+1)) × {0, 1}`
    representing the two terms of `syrProb_two_term`. -/
noncomputable def syrJoint (m s e : Nat) : EReal :=
  if e = 0 then
    ((1 : EReal) / 2) * syrProb (m + 1) ((2 * s) % 3 ^ (m + 1))
  else
    ((1 : EReal) / 2) * (if ((2 * s) % 3 ^ (m + 1)) % 3 = 1 then
      syrProb m (((2 * s) % 3 ^ (m + 1)) / 3) else 0)

private theorem syrJoint_nonneg (m s e : Nat) : 0 ≤ syrJoint m s e := by
  unfold syrJoint; split
  · exact mul_nonneg (div_nonneg (by grind) (by grind)) (syrProb_nonneg _ _)
  · split
    · exact mul_nonneg (div_nonneg (by grind) (by grind)) (syrProb_nonneg _ _)
    · rw [mul_zero]; exact le_refl 0

private theorem syrJoint_marg_s (m s : Nat) :
    sumRangeR 2 (fun e => syrJoint m s e) = syrProb (m + 1) s := by
  rw [sumRangeR_two]; unfold syrJoint
  simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide]
  exact (syrProb_two_term m s).symm

/-- Exact joint entropy identity:
    `H(syrJoint m) = (1 / 2) * H(μ_{m+1}) + (1 / 2) * H(μ_m) + eln 2`. -/
private theorem syrJoint_ent_eq (m : Nat) :
    -(sumRangeR (3 ^ (m + 1)) (fun s => sumRangeR 2 (fun e => xlogx (syrJoint m s e)))) =
    ((1 : EReal) / 2) * finEnt (3 ^ (m + 1)) (syrProb (m + 1)) +
    ((1 : EReal) / 2) * finEnt (3 ^ m) (syrProb m) + eln 2 := by
  have h2pos : (0 : EReal) < 2 := by grind
  have hhalf_nn : (0 : EReal) ≤ (1 : EReal) / 2 := div_nonneg (by grind) (by grind)
  have hhalf_pos : (0 : EReal) < (1 : EReal) / 2 := div_pos (by grind) h2pos
  have hxlog_half : xlogx ((1 : EReal) / 2) = -(((1 : EReal) / 2) * eln 2) := by
    rw [xlogx_pos hhalf_pos, div_eq_mul_inv, one_mul, eln_inv h2pos]; grind
  have hsplit : sumRangeR (3 ^ (m + 1)) (fun s => sumRangeR 2 (fun e => xlogx (syrJoint m s e))) =
      sumRangeR (3 ^ (m + 1)) (fun s => xlogx (syrJoint m s 0)) +
      sumRangeR (3 ^ (m + 1)) (fun s => xlogx (syrJoint m s 1)) := by
    rw [← sumRangeR_add]
    exact sumRangeR_congr fun s _ => sumRangeR_two (fun e => xlogx (syrJoint m s e))
  rw [hsplit]
  -- Term 0: bijection `u = (2 * s) % 3^(m+1)`
  have hT0 : sumRangeR (3 ^ (m + 1)) (fun s => xlogx (syrJoint m s 0)) =
      -(((1 : EReal) / 2) * finEnt (3 ^ (m + 1)) (syrProb (m + 1))) - ((1 : EReal) / 2) * eln 2 := by
    have h1 : sumRangeR (3 ^ (m + 1)) (fun s => xlogx (syrJoint m s 0)) =
        sumRangeR (3 ^ (m + 1)) (fun u => xlogx (((1 : EReal) / 2) * syrProb (m + 1) u)) := by
      have hbij := sumRangeR_mul_two_pow_bij m 1 (fun u => xlogx (((1 : EReal) / 2) * syrProb (m + 1) u))
      simpa only [Nat.pow_one, syrJoint, ↓reduceIte] using hbij
    rw [h1, sumRangeR_congr (fun u _ => xlogx_mul hhalf_nn (syrProb_nonneg (m + 1) u)),
        sumRangeR_add, sumRangeR_mul_left, sumRangeR_mul_right, syrProb_sum_one (m + 1),
        one_mul, hxlog_half]
    unfold finEnt; grind
  -- Term 1: bijection `u = (2 * s) % 3^(m+1)`, then pick `u = 3 * t + 1`
  have hT1 : sumRangeR (3 ^ (m + 1)) (fun s => xlogx (syrJoint m s 1)) =
      -(((1 : EReal) / 2) * finEnt (3 ^ m) (syrProb m)) - ((1 : EReal) / 2) * eln 2 := by
    have h1 : sumRangeR (3 ^ (m + 1)) (fun s => xlogx (syrJoint m s 1)) =
        sumRangeR (3 ^ (m + 1)) (fun u =>
          xlogx (((1 : EReal) / 2) * (if u % 3 = 1 then syrProb m (u / 3) else 0))) := by
      have hbij := sumRangeR_mul_two_pow_bij m 1
        (fun u => xlogx (((1 : EReal) / 2) * (if u % 3 = 1 then syrProb m (u / 3) else 0)))
      simpa only [Nat.pow_one, syrJoint, show (1 : Nat) ≠ 0 by decide, ↓reduceIte] using hbij
    rw [h1]
    have hpow : 3 ^ (m + 1) = 3 * 3 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow, sumRangeR_mul3_split]
    have hsimp : sumRangeR (3 ^ m) (fun t =>
        xlogx (((1 : EReal) / 2) * (if (3 * t) % 3 = 1 then syrProb m ((3 * t) / 3) else 0)) +
        xlogx (((1 : EReal) / 2) * (if (3 * t + 1) % 3 = 1 then syrProb m ((3 * t + 1) / 3) else 0)) +
        xlogx (((1 : EReal) / 2) * (if (3 * t + 2) % 3 = 1 then syrProb m ((3 * t + 2) / 3) else 0))) =
        sumRangeR (3 ^ m) (fun t => xlogx (((1 : EReal) / 2) * syrProb m t)) := by
      apply sumRangeR_congr; intro t _
      have hm0 : (3 * t) % 3 ≠ 1 := by omega
      have hm1 : (3 * t + 1) % 3 = 1 := by omega
      have hm2 : (3 * t + 2) % 3 ≠ 1 := by omega
      have hd1 : (3 * t + 1) / 3 = t := by omega
      simp only [hm0, hm1, hm2, hd1, ↓reduceIte, mul_zero, xlogx_zero, zero_add, add_zero]
    rw [hsimp, sumRangeR_congr (fun t _ => xlogx_mul hhalf_nn (syrProb_nonneg m t)),
        sumRangeR_add, sumRangeR_mul_left, sumRangeR_mul_right, syrProb_sum_one m,
        one_mul, hxlog_half]
    unfold finEnt; grind
  rw [hT0, hT1]
  have hh := half_add_half (eln 2)
  have hrew : ((1 : EReal) / 2) * eln 2 = eln 2 / 2 := by simp only [div_eq_mul_inv]; grind
  grind

/-- Exact conditional-entropy formula for `syrDelta m`:
    `syrDelta m = eln 3 - 2 * eln 2 + 2 * H(E | X mod 3^(m+1))`. -/
theorem syrDelta_eq_cond_ent (m : Nat) :
    syrDelta m = eln 3 - 2 * eln 2 +
      2 * sumRangeR (3 ^ (m + 1)) (fun s =>
        syrProb (m + 1) s * finEnt 2 (fun e => if 0 < syrProb (m + 1) s then syrJoint m s e / syrProb (m + 1) s else 0)) := by
  have hchain := finEnt_chain_rule (3 ^ (m + 1)) 2 (syrJoint m) (fun s _ e _ => syrJoint_nonneg m s e)
  dsimp only at hchain
  rw [syrJoint_ent_eq m] at hchain
  have hmarg : ∀ s, s < 3 ^ (m + 1) → sumRangeR 2 (fun e => syrJoint m s e) = syrProb (m + 1) s :=
    fun s _ => syrJoint_marg_s m s
  rw [finEnt_congr hmarg] at hchain
  have hcongr_cond : sumRangeR (3 ^ (m + 1)) (fun s =>
      sumRangeR 2 (fun e => syrJoint m s e) *
      finEnt 2 (fun e => if 0 < sumRangeR 2 (fun e' => syrJoint m s e') then
        syrJoint m s e / sumRangeR 2 (fun e' => syrJoint m s e') else 0)) =
      sumRangeR (3 ^ (m + 1)) (fun s =>
        syrProb (m + 1) s *
        finEnt 2 (fun e => if 0 < syrProb (m + 1) s then syrJoint m s e / syrProb (m + 1) s else 0)) := by
    apply sumRangeR_congr; intro s hs
    rw [hmarg s hs]
  rw [hcongr_cond] at hchain
  rw [syrDelta_eq m]
  have h2ne : (2 : EReal) ≠ 0 := by grind
  have hhalf : ((1 : EReal) / 2) * 2 = 1 := div_mul_cancel h2ne
  grind

/-- **Headline Theorem (Exact Syracuse Entropy Concavity)**:
    The KL increments `syrDelta m = syrKL (m + 1) - syrKL m` are monotonically nonincreasing:
    `syrDelta (m + 1) ≤ syrDelta m` for EVERY `m : Nat`! -/
theorem syrDelta_antitone (m : Nat) : syrDelta (m + 1) ≤ syrDelta m := by
  rw [syrDelta_eq_cond_ent (m + 1), syrDelta_eq_cond_ent m]
  let A := 3 ^ (m + 1)
  let A2 := 3 ^ (m + 2)
  have hApos : 0 < A := pow3_pos_se (m + 1)
  have hcoarse := finEnt_cond_coarse A2 2 A (fun s => s % A) (fun _ _ => Nat.mod_lt _ hApos)
    (syrJoint (m + 1)) (fun s _ e _ => syrJoint_nonneg (m + 1) s e)
  dsimp only at hcoarse
  -- Show pushforward of `syrJoint (m + 1)` under `s ↦ s % 3^(m+1)` is EXACTLY `syrJoint m`!
  have hpush : ∀ w, w < A → ∀ e, e < 2 →
      sumRangeR A2 (fun s => if s % A = w then syrJoint (m + 1) s e else 0) = syrJoint m w e := by
    intro w hw e _
    have hpow : A2 = 3 * A := by dsimp only [A2, A]; rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow, sumRangeR_mul_decomp 3 A]
    have hpick : sumRangeR A (fun r => sumRangeR 3 (fun j =>
        if (r + j * A) % A = w then syrJoint (m + 1) (r + j * A) e else 0)) =
        sumRangeR A (fun r => if r = w then sumRangeR 3 (fun j => syrJoint (m + 1) (w + j * A) e) else 0) := by
      apply sumRangeR_congr; intro r hr
      have hmod : ∀ j, (r + j * A) % A = r := fun j => by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
      by_cases he : r = w
      · subst he; simp only [↓reduceIte]
        exact sumRangeR_congr fun j _ => by rw [hmod j]; simp only [↓reduceIte]
      · simp only [he, ↓reduceIte]
        rw [sumRangeR_congr (g := fun _ => 0) (fun j _ => by rw [hmod j]; simp only [he, ↓reduceIte])]
        exact sumRangeR_zero_fn 3
    rw [hpick, sumRangeR_ite_eq A w _ hw]
    by_cases he0 : e = 0
    · subst he0; unfold syrJoint; simp only [↓reduceIte]
      rw [sumRangeR_mul_left]
      congr 1
      rw [sum3_two_mul_lifts m w (syrProb (m + 2))]
      exact syrProb_marginal (m + 1) ((2 * w) % A) (Nat.mod_lt _ hApos)
    · unfold syrJoint; simp only [he0, ↓reduceIte]
      rw [sumRangeR_mul_left]; congr 1
      rw [sum3_two_mul_lifts m w (fun u => if u % 3 = 1 then syrProb (m + 1) (u / 3) else 0)]
      by_cases hc : ((2 * w) % 3 ^ (m + 1)) % 3 = 1
      · simp only [hc, ↓reduceIte]
        have hcongr : sumRangeR 3 (fun k =>
            if ((2 * w) % 3 ^ (m + 1) + k * 3 ^ (m + 1)) % 3 = 1 then
              syrProb (m + 1) (((2 * w) % 3 ^ (m + 1) + k * 3 ^ (m + 1)) / 3) else 0) =
            sumRangeR 3 (fun k => syrProb (m + 1) (((2 * w) % 3 ^ (m + 1)) / 3 + k * 3 ^ m)) := by
          apply sumRangeR_congr; intro k _
          rw [add_mul_pow3_mod3, add_mul_pow3_div3]; simp only [hc, ↓reduceIte]
        rw [hcongr]
        have hdivlt : ((2 * w) % 3 ^ (m + 1)) / 3 < 3 ^ m := by
          have hlt := Nat.mod_lt (2 * w) hApos
          have h3 : 3 ^ (m + 1) = 3 * 3 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
          omega
        exact syrProb_marginal m _ hdivlt
      · simp only [hc, ↓reduceIte]
        rw [sumRangeR_congr (g := fun _ => 0) (fun k _ => by
          rw [add_mul_pow3_mod3]; simp only [hc, ↓reduceIte])]
        exact sumRangeR_zero_fn 3
  have hL_eq : sumRangeR A2 (fun s =>
      sumRangeR 2 (fun e => syrJoint (m + 1) s e) *
      finEnt 2 (fun e => if 0 < sumRangeR 2 (fun e' => syrJoint (m + 1) s e') then
        syrJoint (m + 1) s e / sumRangeR 2 (fun e' => syrJoint (m + 1) s e') else 0)) =
      sumRangeR A2 (fun s =>
        syrProb (m + 2) s *
        finEnt 2 (fun e => if 0 < syrProb (m + 2) s then syrJoint (m + 1) s e / syrProb (m + 2) s else 0)) := by
    apply sumRangeR_congr; intro s _; rw [syrJoint_marg_s (m + 1) s]
  have hR_eq : sumRangeR A (fun w =>
      sumRangeR 2 (fun e => sumRangeR A2 (fun s => if s % A = w then syrJoint (m + 1) s e else 0)) *
      finEnt 2 (fun e =>
        if 0 < sumRangeR 2 (fun e' => sumRangeR A2 (fun s => if s % A = w then syrJoint (m + 1) s e' else 0)) then
          sumRangeR A2 (fun s => if s % A = w then syrJoint (m + 1) s e else 0) /
          sumRangeR 2 (fun e' => sumRangeR A2 (fun s => if s % A = w then syrJoint (m + 1) s e' else 0))
        else 0)) =
      sumRangeR A (fun w =>
        syrProb (m + 1) w *
        finEnt 2 (fun e => if 0 < syrProb (m + 1) w then syrJoint m w e / syrProb (m + 1) w else 0)) := by
    apply sumRangeR_congr; intro w hw
    have hsum_w : sumRangeR 2 (fun e => sumRangeR A2 (fun s => if s % A = w then syrJoint (m + 1) s e else 0)) =
        syrProb (m + 1) w := by
      rw [sumRangeR_congr (fun e he => hpush w hw e he), syrJoint_marg_s m w]
    rw [hsum_w]
    congr 1
    apply finEnt_congr; intro e he
    rw [hpush w hw e he]
  rw [hL_eq, hR_eq] at hcoarse
  grind

theorem syrDelta_anti_le {m n : Nat} (hmn : m ≤ n) : syrDelta n ≤ syrDelta m := by
  have hd : n = m + (n - m) := by omega
  rw [hd]
  induction (n - m) with
  | zero => rw [Nat.add_zero]; exact le_refl _
  | succ k ih => rw [Nat.add_succ]; exact le_trans (syrDelta_antitone (m + k)) ih

/-! ### Part 4: Exact Prime-Base `ℤ/3^Mℤ` Convolution Entropy Increase Theorem -/

/-- Exact cyclic convolution on `ℤ/Mℤ`:
    `(convZ M P Q) z = ∑_{x < M} ∑_{y < M} 1_{(x + y) % M = z} P x * Q y`. -/
noncomputable def convZ (M : Nat) (P Q : Nat → EReal) (z : Nat) : EReal :=
  sumRangeR M (fun x => sumRangeR M (fun y => if (x + y) % M = z then P x * Q y else 0))

theorem convZ_nonneg {M : Nat} {P Q : Nat → EReal}
    (hP : ∀ x, x < M → 0 ≤ P x) (hQ : ∀ y, y < M → 0 ≤ Q y) (z : Nat) :
    0 ≤ convZ M P Q z :=
  sumRangeR_nonneg fun x hx => sumRangeR_nonneg fun y hy => by
    split; exact mul_nonneg (hP x hx) (hQ y hy); exact le_refl 0

theorem convZ_sum_one {M : Nat} {P Q : Nat → EReal} (hM : 0 < M)
    (hP1 : sumRangeR M P = 1) (hQ1 : sumRangeR M Q = 1) :
    sumRangeR M (convZ M P Q) = 1 := by
  unfold convZ
  rw [sumRangeR_swap]
  have h1 : sumRangeR M (fun x => sumRangeR M (fun z =>
      sumRangeR M (fun y => if (x + y) % M = z then P x * Q y else 0))) =
      sumRangeR M (fun x => sumRangeR M (fun y => P x * Q y)) := by
    apply sumRangeR_congr; intro x _
    rw [sumRangeR_swap]
    apply sumRangeR_congr; intro y _
    exact sumRangeR_ite_eq_symm M ((x + y) % M) (P x * Q y) (Nat.mod_lt _ hM)
  rw [h1]
  have h2 : sumRangeR M (fun x => sumRangeR M (fun y => P x * Q y)) =
      sumRangeR M P * sumRangeR M Q := by
    rw [sumRangeR_congr (fun x _ => sumRangeR_mul_left (P x) M Q), sumRangeR_mul_right]
  rw [h2, hP1, hQ1, one_mul]

theorem convZ_comm (M : Nat) (P Q : Nat → EReal) (z : Nat) :
    convZ M P Q z = convZ M Q P z := by
  unfold convZ
  rw [sumRangeR_swap]
  apply sumRangeR_congr; intro y _
  apply sumRangeR_congr; intro x _
  rw [Nat.add_comm x y, mul_comm (P x) (Q y)]

/-- Shift-convolution formula: `convZ M P Q z = ∑_{g < M} Q g * P ((z + M - g) % M)`. -/
theorem convZ_eq_shift_sum {M : Nat} (hM : 0 < M) (P Q : Nat → EReal) {z : Nat} (hz : z < M) :
    convZ M P Q z = sumRangeR M (fun g => Q g * P ((z + M - g) % M)) := by
  unfold convZ
  rw [sumRangeR_swap]
  apply sumRangeR_congr; intro g hg
  have hlt : (z + M - g) % M < M := Nat.mod_lt _ hM
  have hiff : ∀ x, x < M → ((x + g) % M = z ↔ x = (z + M - g) % M) := by
    intro x hx
    constructor
    · intro h
      have h1 : x = (x + g + (M - g)) % M := by
        rw [Nat.add_assoc, show g + (M - g) = M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
      have h2 : (x + g + (M - g)) % M = (z + (M - g)) % M := by
        rw [Nat.add_mod (x + g), h]
        conv => rhs; rw [Nat.add_mod, Nat.mod_eq_of_lt hz]
      rw [h1, h2, show z + (M - g) = z + M - g by omega]
    · intro h
      rw [h, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show z + M - g + g = z + M by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hz]
  have hcongr : sumRangeR M (fun x => if (x + g) % M = z then P x * Q g else 0) =
      sumRangeR M (fun x => if x = (z + M - g) % M then P ((z + M - g) % M) * Q g else 0) := by
    apply sumRangeR_congr; intro x hx
    by_cases h : x = (z + M - g) % M
    · have h' := (hiff x hx).mpr h
      rw [h', h]; simp only [↓reduceIte]
    · have h' : (x + g) % M ≠ z := fun hc => h ((hiff x hx).mp hc)
      simp only [h, h', ↓reduceIte]
  rw [hcongr, sumRangeR_ite_eq M _ _ hlt, mul_comm]

/-- Explicit 3-element expansion of `convZ 3 P Q` at `0, 1, 2`. -/
private theorem convZ3_vals (P Q : Nat → EReal) :
    convZ 3 P Q 0 = Q 0 * P 0 + Q 1 * P 2 + Q 2 * P 1 ∧
    convZ 3 P Q 1 = Q 0 * P 1 + Q 1 * P 0 + Q 2 * P 2 ∧
    convZ 3 P Q 2 = Q 0 * P 2 + Q 1 * P 1 + Q 2 * P 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [convZ_eq_shift_sum (by decide) P Q (by decide), sumRangeR_three]
  · rw [convZ_eq_shift_sum (by decide) P Q (by decide), sumRangeR_three]
  · rw [convZ_eq_shift_sum (by decide) P Q (by decide), sumRangeR_three]

/-- **Lemma 1 + Lemma 3 on `ℤ/3ℤ` (Exact Prime-Base Pinsker + Variance Identity)**:
    `finEnt 3 (convZ 3 P Q) - finEnt 3 P ≥ (1 / 6) * (1 - ∑_{g<3} Q g^2) * (eln 3 - finEnt 3 P)`. -/
theorem z3_conv_pinsker_var {P Q : Nat → EReal}
    (hP : ∀ i, i < 3 → 0 ≤ P i) (hP1 : sumRangeR 3 P = 1)
    (hQ : ∀ g, g < 3 → 0 ≤ Q g) (hQ1 : sumRangeR 3 Q = 1) :
    ((1 : EReal) / 6) * (1 - (Q 0 * Q 0 + Q 1 * Q 1 + Q 2 * Q 2)) * (eln 3 - finEnt 3 P) ≤
    finEnt 3 (convZ 3 P Q) - finEnt 3 P := by
  let R := convZ 3 P Q
  let tau : Nat → Nat → EReal := fun g x => P ((x + 3 - g) % 3)
  have hP0 := hP 0 (by decide); have hP1' := hP 1 (by decide); have hP2 := hP 2 (by decide)
  have hQ0 := hQ 0 (by decide); have hQ1' := hQ 1 (by decide); have hQ2 := hQ 2 (by decide)
  rw [sumRangeR_three] at hP1 hQ1
  have hRvals := convZ3_vals P Q
  have hRnn : ∀ x, x < 3 → 0 ≤ R x := fun x _ => convZ_nonneg hP hQ x
  have hR1 : sumRangeR 3 R = 1 := convZ_sum_one (by decide) (by rw [sumRangeR_three]; exact hP1)
    (by rw [sumRangeR_three]; exact hQ1)
  have hRle1 : ∀ x, x < 3 → R x ≤ 1 := fun x hx => by rw [← hR1]; exact sumRangeR_single_le hRnn hx
  have hPle1 : ∀ i, i < 3 → P i ≤ 1 := fun i hi => by
    have : sumRangeR 3 P = 1 := by rw [sumRangeR_three]; exact hP1
    rw [← this]; exact sumRangeR_single_le hP hi
  -- Step 1: Holevo/KL identity `finEnt 3 R - finEnt 3 P = ∑_g q_g ∑_x D_1(tau g x, R x)`
  let D1 : EReal → EReal → EReal := fun u v =>
    if 0 < v then xlogx u - u * eln v - (u - v) else 0
  have hQsum1 : sumRangeR 3 Q = 1 := by rw [sumRangeR_three]; exact hQ1
  have hPsum1 : sumRangeR 3 P = 1 := by rw [sumRangeR_three]; exact hP1
  have htau_ent : ∀ g, g < 3 → sumRangeR 3 (fun x => xlogx (tau g x)) = sumRangeR 3 (fun x => xlogx (P x)) := by
    intro g hg
    have hbij := sumRangeR_add_mod_bij 3 (3 - g) (by decide) (fun x => xlogx (P x))
    rw [← hbij]
    exact sumRangeR_congr fun x _ => by
      dsimp only [tau]; congr 2; omega
  have hR_eq_mix : ∀ x, x < 3 → R x = sumRangeR 3 (fun g => Q g * tau g x) := fun x hx => by
    dsimp only [R, tau]; exact convZ_eq_shift_sum (by decide) P Q hx
  have hD_ident : finEnt 3 R - finEnt 3 P =
      sumRangeR 3 (fun g => Q g * sumRangeR 3 (fun x => D1 (tau g x) (R x))) := by
    have hswap : sumRangeR 3 (fun g => Q g * sumRangeR 3 (fun x => D1 (tau g x) (R x))) =
        sumRangeR 3 (fun x => sumRangeR 3 (fun g => Q g * D1 (tau g x) (R x))) := by
      rw [sumRangeR_congr (fun g _ => (sumRangeR_mul_left (Q g) 3 _).symm), sumRangeR_swap]
    rw [hswap]
    have hpt_x : ∀ x, x < 3 → sumRangeR 3 (fun g => Q g * D1 (tau g x) (R x)) =
        sumRangeR 3 (fun g => Q g * xlogx (tau g x)) - xlogx (R x) := by
      intro x hx
      by_cases hRx0 : R x = 0
      · have hzero : ∀ g, g < 3 → Q g * tau g x = 0 := by
          have hmix := hR_eq_mix x hx; rw [hRx0] at hmix
          exact sumRangeR_eq_zero_of_nonneg
            (fun g hg => mul_nonneg (hQ g hg) (hP _ (Nat.mod_lt _ (by decide)))) hmix.symm
        have hL0 : sumRangeR 3 (fun g => Q g * D1 (tau g x) (R x)) = 0 := by
          rw [sumRangeR_congr (g := fun _ => 0) (fun g _ => by
            dsimp only [D1]; rw [hRx0]; simp only [lt_irrefl, ↓reduceIte, mul_zero])]
          exact sumRangeR_zero_fn 3
        have hR0 : sumRangeR 3 (fun g => Q g * xlogx (tau g x)) = 0 := by
          rw [sumRangeR_congr (g := fun _ => 0) (fun g hg => by
            rcases eq_zero_or_eq_zero_of_mul_eq_zero (hzero g hg) with hq0 | ht0
            · rw [hq0, zero_mul]
            · rw [ht0, xlogx_zero, mul_zero])]
          exact sumRangeR_zero_fn 3
        rw [hL0, hR0, hRx0, xlogx_zero]; grind
      · have hRxp : 0 < R x := ⟨hRnn x hx, fun h => hRx0 h.symm⟩
        have hexp : ∀ g, g < 3 → Q g * D1 (tau g x) (R x) =
            Q g * xlogx (tau g x) - (Q g * tau g x) * eln (R x) - (Q g * tau g x - Q g * R x) := by
          intro g _; dsimp only [D1]; simp only [hRxp, ↓reduceIte]; grind
        rw [sumRangeR_congr hexp, sumRangeR_sub, sumRangeR_sub, sumRangeR_sub,
            sumRangeR_mul_right, sumRangeR_mul_right, ← hR_eq_mix x hx, hQsum1,
            one_mul, xlogx_pos hRxp]
        grind
    rw [sumRangeR_congr hpt_x, sumRangeR_sub, sumRangeR_swap]
    have hfirst : sumRangeR 3 (fun g => sumRangeR 3 (fun x => Q g * xlogx (tau g x))) =
        sumRangeR 3 (fun x => xlogx (P x)) := by
      rw [sumRangeR_congr (fun g hg => by
        rw [sumRangeR_mul_left, htau_ent g hg]), sumRangeR_mul_right, hQsum1, one_mul]
    rw [hfirst]; unfold finEnt; grind
  -- Step 2: Apply `xlogx_pinsker_sq` pointwise to get `≥ (1/3) ∑_g q_g ∑_x (tau g x - R x)^2`
  have hpinsker : ((1 : EReal) / 3) *
      sumRangeR 3 (fun g => Q g * sumRangeR 3 (fun x => (tau g x - R x) * (tau g x - R x))) ≤
      finEnt 3 R - finEnt 3 P := by
    rw [hD_ident, ← sumRangeR_mul_left]
    apply sumRangeR_le; intro g hg
    by_cases hQg0 : Q g = 0
    · rw [hQg0, zero_mul, zero_mul, mul_zero]; exact le_refl 0
    · have hQgp : 0 < Q g := ⟨hQ g hg, fun h => hQg0 h.symm⟩
      have hinner : ((1 : EReal) / 3) * (Q g * sumRangeR 3 (fun x => (tau g x - R x) * (tau g x - R x))) =
          Q g * sumRangeR 3 (fun x => ((1 : EReal) / 3) * ((tau g x - R x) * (tau g x - R x))) := by
        rw [sumRangeR_mul_left]; grind
      rw [hinner]
      apply mul_le_mul_of_nonneg_left _ (hQ g hg)
      apply sumRangeR_le; intro x hx
      by_cases hRx0 : R x = 0
      · have hzero := sumRangeR_eq_zero_of_nonneg
          (fun g' hg' => mul_nonneg (hQ g' hg') (hP _ (Nat.mod_lt _ (by decide))))
          (by rw [← hR_eq_mix x hx]; exact hRx0) g hg
        have htau0 : tau g x = 0 := by
          rcases eq_zero_or_eq_zero_of_mul_eq_zero hzero with hq | ht
          · exact absurd hq hQg0
          · exact ht
        rw [htau0, hRx0]; dsimp only [D1]; simp only [lt_irrefl, ↓reduceIte]; grind
      · have hRxp : 0 < R x := ⟨hRnn x hx, fun h => hRx0 h.symm⟩
        dsimp only [D1]; simp only [hRxp, ↓reduceIte]
        exact xlogx_pinsker_sq (hP _ (Nat.mod_lt _ (by decide))) (hPle1 _ (Nat.mod_lt _ (by decide)))
          hRxp (hRle1 x hx)
  -- Step 3: Exact prime-base `ℤ/3ℤ` variance identity:
  -- `2 * ∑_g Q g ∑_x (tau g x - R x)^2 = (1 - ∑_g Q g^2) * V_3(P)`
  let V3 := (P 0 - P 1) * (P 0 - P 1) + (P 1 - P 2) * (P 1 - P 2) + (P 2 - P 0) * (P 2 - P 0)
  have hvar : 2 * sumRangeR 3 (fun g => Q g * sumRangeR 3 (fun x => (tau g x - R x) * (tau g x - R x))) =
      (1 - (Q 0 * Q 0 + Q 1 * Q 1 + Q 2 * Q 2)) * V3 := by
    rw [sumRangeR_three, sumRangeR_three, sumRangeR_three, sumRangeR_three]
    dsimp only [tau, V3, R]
    rw [hRvals.1, hRvals.2.1, hRvals.2.2]
    grind
  -- Step 4: `eln 3 - finEnt 3 P ≤ V3` via `eln (3 * p) ≤ 3 * p - 1`
  have hkl_le_V3 : eln 3 - finEnt 3 P ≤ V3 := by
    have hpt : ∀ i, i < 3 → xlogx (P i) + P i * eln 3 ≤ 3 * (P i * P i) - P i := by
      intro i hi
      by_cases hpi0 : P i = 0
      · rw [hpi0, xlogx_zero]; grind
      · have hpip : 0 < P i := ⟨hP i hi, fun h => hpi0 h.symm⟩
        rw [xlogx_pos hpip]
        have h1 := eln_le_sub_one (mul_pos (by grind : (0 : EReal) < 3) hpip)
        rw [eln_mul (by grind : (0 : EReal) < 3) hpip] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 (hP i hi)
        grind
    have hs := sumRangeR_le hpt
    rw [sumRangeR_add, sumRangeR_mul_right, hPsum1, one_mul] at hs
    rw [sumRangeR_three (fun i => 3 * (P i * P i) - P i)] at hs
    have hV3_eq : (3 * (P 0 * P 0) - P 0) + (3 * (P 1 * P 1) - P 1) + (3 * (P 2 * P 2) - P 2) = V3 := by
      dsimp only [V3]; grind
    rw [hV3_eq] at hs
    unfold finEnt; grind
  -- Combine Steps 2, 3, 4
  have h1q_nn : 0 ≤ 1 - (Q 0 * Q 0 + Q 1 * Q 1 + Q 2 * Q 2) := by
    have h01 : 0 ≤ Q 0 * Q 1 := mul_nonneg hQ0 hQ1'
    have h12 : 0 ≤ Q 1 * Q 2 := mul_nonneg hQ1' hQ2
    have h20 : 0 ≤ Q 2 * Q 0 := mul_nonneg hQ2 hQ0
    have hsq1 : (Q 0 + Q 1 + Q 2) * (Q 0 + Q 1 + Q 2) = 1 := by rw [hQ1, one_mul]
    grind
  have h6eq : ((1 : EReal) / 6) * (2 * sumRangeR 3 (fun g => Q g * sumRangeR 3 (fun x => (tau g x - R x) * (tau g x - R x)))) =
      ((1 : EReal) / 3) * sumRangeR 3 (fun g => Q g * sumRangeR 3 (fun x => (tau g x - R x) * (tau g x - R x))) := by
    apply cancel_of_mul_eq (c := 6) (by grind)
    have hinv6 : (6 : EReal) * inv 6 = 1 := mul_inv_cancel (by grind)
    have hinv3 : (3 : EReal) * inv 3 = 1 := mul_inv_cancel (by grind)
    simp only [div_eq_mul_inv]; grind
  have hstep1 := mul_le_mul_of_nonneg_left hkl_le_V3
    (mul_nonneg (div_nonneg (by grind : (0 : EReal) ≤ 1) (by grind : (0 : EReal) ≤ 6)) h1q_nn)
  conv at hstep1 => rhs; rw [mul_assoc, ← hvar, h6eq]
  exact le_trans hstep1 hpinsker

/-- **Lemma 4 on `ℤ/3ℤ` (Entropy-Square Collision Bound, zero `sqrt`)**:
    `(2 / 45) * (finEnt 3 Q)^2 ≤ 1 - (Q 0^2 + Q 1^2 + Q 2^2)`. -/
theorem z3_coll_ge_ent_sq {Q : Nat → EReal}
    (hQ : ∀ g, g < 3 → 0 ≤ Q g) (hQ1 : sumRangeR 3 Q = 1) :
    ((2 : EReal) / 45) * (finEnt 3 Q * finEnt 3 Q) ≤
    1 - (Q 0 * Q 0 + Q 1 * Q 1 + Q 2 * Q 2) := by
  have hord : ∀ a b c : EReal, 0 ≤ a → 0 ≤ b → 0 ≤ c → a + b + c = 1 → b ≤ a → c ≤ a →
      ((2 : EReal) / 45) * ((-(xlogx a + xlogx b + xlogx c)) * (-(xlogx a + xlogx b + xlogx c))) ≤
      1 - (a * a + b * b + c * c) := by
    intro a b c ha hb hc hsum hba hca
    let s := b + c
    have hs_nn : 0 ≤ s := by dsimp only [s]; grind
    have hs_le1 : s ≤ 1 := by dsimp only [s]; grind
    have ha_ge : (1 : EReal) / 3 ≤ a := by rw [div_le_iff (by grind : (0 : EReal) < 3)]; grind
    have ha_pos : 0 < a := lt_of_lt_of_le (div_pos (by grind) (by grind)) ha_ge
    have ha_le1 : a ≤ 1 := by grind
    have hb_le1 : b ≤ 1 := by grind
    have hc_le1 : c ≤ 1 := by grind
    -- Collision lower bound: `1 - (a^2 + b^2 + c^2) ≥ (2 / 3) * s`
    have hcoll : ((2 : EReal) / 3) * s ≤ 1 - (a * a + b * b + c * c) := by
      have hdecomp : 1 - (a * a + b * b + c * c) = a * s + b * (1 - b) + c * (1 - c) := by
        dsimp only [s]; grind
      have ht1 : ((1 : EReal) / 3) * s ≤ a * s := mul_le_mul_of_nonneg_right ha_ge hs_nn
      have ht2 : ((1 : EReal) / 3) * b ≤ b * (1 - b) := by
        have h1b : (1 : EReal) / 3 ≤ 1 - b := by grind
        have := mul_le_mul_of_nonneg_left h1b hb; grind
      have ht3 : ((1 : EReal) / 3) * c ≤ c * (1 - c) := by
        have h1c : (1 : EReal) / 3 ≤ 1 - c := by grind
        have := mul_le_mul_of_nonneg_left h1c hc; grind
      have hinv3 : (3 : EReal) * inv 3 = 1 := mul_inv_cancel (by grind)
      have h23 : ((2 : EReal) / 3) * s = ((1 : EReal) / 3) * s + ((1 : EReal) / 3) * b + ((1 : EReal) / 3) * c := by
        dsimp only [s]; simp only [div_eq_mul_inv]; grind
      rw [hdecomp, h23]; grind
    -- Entropy upper bound: `(-xlogx a - xlogx b - xlogx c)^2 ≤ 15 * s`
    have hxa_le : -(xlogx a) ≤ s := by
      rw [xlogx_pos ha_pos]
      have h1 := eln_le_sub_one (inv_pos ha_pos)
      rw [eln_inv ha_pos] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 ha
      have hcan := mul_inv_cancel (ne_of_lt ha_pos).symm
      dsimp only [s]; grind
    have hxa_nn : 0 ≤ -(xlogx a) := by have := xlogx_le_zero ha ha_le1; grind
    have hxa_sq : (-(xlogx a)) * (-(xlogx a)) ≤ s := by
      have h1 := mul_le_mul hxa_le hxa_le hxa_nn hs_nn
      have h2 : s * s ≤ s := by have := mul_le_mul_of_nonneg_left hs_le1 hs_nn; grind
      exact le_trans h1 h2
    have hxb_sq : (-(xlogx b)) * (-(xlogx b)) ≤ 4 * b := by
      by_cases hb0 : b = 0
      · rw [hb0, xlogx_zero]; grind
      · have hbp : 0 < b := ⟨hb, fun h => hb0 h.symm⟩
        rw [xlogx_pos hbp]; exact neg_mul_eln_sq_le hbp hb_le1
    have hxc_sq : (-(xlogx c)) * (-(xlogx c)) ≤ 4 * c := by
      by_cases hc0 : c = 0
      · rw [hc0, xlogx_zero]; grind
      · have hcp : 0 < c := ⟨hc, fun h => hc0 h.symm⟩
        rw [xlogx_pos hcp]; exact neg_mul_eln_sq_le hcp hc_le1
    have hcs3 : ∀ u v w : EReal, (u + v + w) * (u + v + w) ≤ 3 * (u * u + v * v + w * w) := by
      intro u v w
      have h1 := sq_nonneg (u - v); have h2 := sq_nonneg (v - w); have h3 := sq_nonneg (w - u)
      grind
    have hent_sq : (-(xlogx a + xlogx b + xlogx c)) * (-(xlogx a + xlogx b + xlogx c)) ≤ 15 * s := by
      have heq : -(xlogx a + xlogx b + xlogx c) = -(xlogx a) + -(xlogx b) + -(xlogx c) := by grind
      rw [heq]
      have h1 := hcs3 (-(xlogx a)) (-(xlogx b)) (-(xlogx c))
      dsimp only [s] at hxa_sq ⊢
      grind
    have hscale : ((2 : EReal) / 45) * (15 * s) = ((2 : EReal) / 3) * s := by
      apply cancel_of_mul_eq (c := 45) (by grind)
      have h45 : (45 : EReal) * inv 45 = 1 := mul_inv_cancel (by grind)
      have h3 : (3 : EReal) * inv 3 = 1 := mul_inv_cancel (by grind)
      simp only [div_eq_mul_inv]; grind
    have hmul := mul_le_mul_of_nonneg_left hent_sq
      (div_nonneg (by grind : (0 : EReal) ≤ 2) (by grind : (0 : EReal) ≤ 45))
    rw [hscale] at hmul
    exact le_trans hmul hcoll
  rw [sumRangeR_three] at hQ1
  unfold finEnt; rw [sumRangeR_three]
  have hQ0 := hQ 0 (by decide); have hQ1' := hQ 1 (by decide); have hQ2 := hQ 2 (by decide)
  rcases le_total (Q 1) (Q 0) with h10 | h01
  · rcases le_total (Q 2) (Q 0) with h20 | h02
    · exact hord (Q 0) (Q 1) (Q 2) hQ0 hQ1' hQ2 hQ1 h10 h20
    · have h := hord (Q 2) (Q 0) (Q 1) hQ2 hQ0 hQ1' (by grind) h02 (le_trans h10 h02)
      have he1 : xlogx (Q 2) + xlogx (Q 0) + xlogx (Q 1) = xlogx (Q 0) + xlogx (Q 1) + xlogx (Q 2) := by grind
      have he2 : Q 2 * Q 2 + Q 0 * Q 0 + Q 1 * Q 1 = Q 0 * Q 0 + Q 1 * Q 1 + Q 2 * Q 2 := by grind
      rwa [he1, he2] at h
  · rcases le_total (Q 2) (Q 1) with h21 | h12
    · have h := hord (Q 1) (Q 0) (Q 2) hQ1' hQ0 hQ2 (by grind) h01 h21
      have he1 : xlogx (Q 1) + xlogx (Q 0) + xlogx (Q 2) = xlogx (Q 0) + xlogx (Q 1) + xlogx (Q 2) := by grind
      have he2 : Q 1 * Q 1 + Q 0 * Q 0 + Q 2 * Q 2 = Q 0 * Q 0 + Q 1 * Q 1 + Q 2 * Q 2 := by grind
      rwa [he1, he2] at h
    · have h := hord (Q 2) (Q 0) (Q 1) hQ2 hQ0 hQ1' (by grind) (le_trans h01 h12) h12
      have he1 : xlogx (Q 2) + xlogx (Q 0) + xlogx (Q 1) = xlogx (Q 0) + xlogx (Q 1) + xlogx (Q 2) := by grind
      have he2 : Q 2 * Q 2 + Q 0 * Q 0 + Q 1 * Q 1 = Q 0 * Q 0 + Q 1 * Q 1 + Q 2 * Q 2 := by grind
      rwa [he1, he2] at h

/-- **Combined `ℤ/3ℤ` Prime-Base Convolution Entropy Gain**:
    `(1 / 135) * (finEnt 3 Q)^2 * (eln 3 - finEnt 3 P) ≤ finEnt 3 (convZ 3 P Q) - finEnt 3 P`. -/
theorem z3_conv_entropy_gain {P Q : Nat → EReal}
    (hP : ∀ i, i < 3 → 0 ≤ P i) (hP1 : sumRangeR 3 P = 1)
    (hQ : ∀ g, g < 3 → 0 ≤ Q g) (hQ1 : sumRangeR 3 Q = 1) :
    ((1 : EReal) / 135) * (finEnt 3 Q * finEnt 3 Q) * (eln 3 - finEnt 3 P) ≤
    finEnt 3 (convZ 3 P Q) - finEnt 3 P := by
  have h1 := z3_conv_pinsker_var hP hP1 hQ hQ1
  have h2 := z3_coll_ge_ent_sq hQ hQ1
  have hkl_nn : 0 ≤ eln 3 - finEnt 3 P := by
    have h3 : ofNat 3 = (3 : EReal) := rfl
    have := finEnt_le_eln (M := 3) (by decide) hP hP1; rw [h3] at this; grind
  have hstep := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h2 (div_nonneg (by grind : (0 : EReal) ≤ 1) (by grind : (0 : EReal) ≤ 6))) hkl_nn
  have hconst : ((1 : EReal) / 6) * (((2 : EReal) / 45) * (finEnt 3 Q * finEnt 3 Q)) * (eln 3 - finEnt 3 P) =
      ((1 : EReal) / 135) * (finEnt 3 Q * finEnt 3 Q) * (eln 3 - finEnt 3 P) := by
    apply cancel_of_mul_eq (c := 270) (by grind)
    have hinv6 : (6 : EReal) * inv 6 = 1 := mul_inv_cancel (by grind)
    have hinv45 : (45 : EReal) * inv 45 = 1 := mul_inv_cancel (by grind)
    have hinv135 : (135 : EReal) * inv 135 = 1 := mul_inv_cancel (by grind)
    simp only [div_eq_mul_inv]; grind
  rw [hconst] at hstep
  exact le_trans hstep h1

/-- Marginal of `convZ (3 * A) P Q` mod `A` is `convZ A (marg3) (marg3)`. -/
private theorem convZ_marg3_eq (M : Nat) (P Q : Nat → EReal) {r : Nat} (hr : r < 3 ^ M) :
    marg3 M (convZ (3 ^ (M + 1)) P Q) r = convZ (3 ^ M) (marg3 M P) (marg3 M Q) r := by
  let A := 3 ^ M
  have hApos : 0 < A := pow3_pos_se M
  have h3A : 3 ^ (M + 1) = 3 * A := by dsimp only [A]; rw [Nat.pow_succ, Nat.mul_comm]
  unfold marg3 convZ
  rw [h3A]
  rw [sumRangeR_congr (fun d _ => sumRangeR_mul_decomp 3 A _),
      sumRangeR_swap]
  have hstep : ∀ r1, r1 < A →
      sumRangeR 3 (fun d => sumRangeR 3 (fun d1 => sumRangeR (3 * A) (fun y =>
        if (r1 + d1 * A + y) % (3 * A) = r + d * A then P (r1 + d1 * A) * Q y else 0))) =
      sumRangeR A (fun r2 => if (r1 + r2) % A = r then
        sumRangeR 3 (fun d1 => P (r1 + d1 * A)) * sumRangeR 3 (fun d2 => Q (r2 + d2 * A)) else 0) := by
    intro r1 hr1
    have hexp : ∀ d, d < 3 → sumRangeR 3 (fun d1 => sumRangeR (3 * A) (fun y =>
        if (r1 + d1 * A + y) % (3 * A) = r + d * A then P (r1 + d1 * A) * Q y else 0)) =
        sumRangeR A (fun r2 => sumRangeR 3 (fun d1 => sumRangeR 3 (fun d2 =>
          if (r1 + d1 * A + (r2 + d2 * A)) % (3 * A) = r + d * A then
            P (r1 + d1 * A) * Q (r2 + d2 * A) else 0))) := by
      intro d _
      rw [sumRangeR_congr (fun d1 _ => sumRangeR_mul_decomp 3 A _), sumRangeR_swap]
    rw [sumRangeR_congr hexp, sumRangeR_swap]
    apply sumRangeR_congr; intro r2 hr2
    rw [sumRangeR_swap]
    have hinner : sumRangeR 3 (fun d1 => sumRangeR 3 (fun d => sumRangeR 3 (fun d2 =>
        if (r1 + d1 * A + (r2 + d2 * A)) % (3 * A) = r + d * A then
          P (r1 + d1 * A) * Q (r2 + d2 * A) else 0))) =
        sumRangeR 3 (fun d1 => sumRangeR 3 (fun d2 =>
          if (r1 + r2) % A = r then P (r1 + d1 * A) * Q (r2 + d2 * A) else 0)) := by
      apply sumRangeR_congr; intro d1 _
      rw [sumRangeR_swap]
      apply sumRangeR_congr; intro d2 _
      have hdm := Nat.div_add_mod (r1 + r2) A
      let c := (r1 + r2) / A
      let rem := (r1 + r2) % A
      have hremlt : rem < A := Nat.mod_lt _ hApos
      have hsum_mod : (r1 + d1 * A + (r2 + d2 * A)) % (3 * A) = rem + ((d1 + d2 + c) % 3) * A := by
        have hdm' : c * A + rem = r1 + r2 := by dsimp only [c, rem]; rw [Nat.mul_comm]; exact hdm
        have h1 : r1 + d1 * A + (r2 + d2 * A) = rem + (d1 + d2 + c) * A := by
          rw [Nat.add_mul, Nat.add_mul]; omega
        have h2 : rem + (d1 + d2 + c) * A = (rem + ((d1 + d2 + c) % 3) * A) + ((d1 + d2 + c) / 3) * (3 * A) := by
          rw [div_mod_mul_add (d1 + d2 + c) 3 A, ← Nat.add_assoc]
        have hlt : rem + ((d1 + d2 + c) % 3) * A < 3 * A := by
          have h3 : (d1 + d2 + c) % 3 < 3 := Nat.mod_lt _ (by decide)
          have hle : ((d1 + d2 + c) % 3 + 1) * A ≤ 3 * A := Nat.mul_le_mul_right A (by omega)
          rw [Nat.add_mul, Nat.one_mul] at hle; omega
        rw [h1, h2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
      by_cases hrem : (r1 + r2) % A = r
      · simp only [hrem, ↓reduceIte]
        have hrem' : rem = r := hrem
        have hiff : ∀ d, d < 3 → (rem + ((d1 + d2 + c) % 3) * A = r + d * A ↔ d = (d1 + d2 + c) % 3) := by
          intro d _; rw [hrem']
          constructor
          · intro h
            have hmul : ((d1 + d2 + c) % 3) * A = d * A := by omega
            exact (Nat.eq_of_mul_eq_mul_right hApos hmul).symm
          · intro h; rw [h]
        have hcongr : sumRangeR 3 (fun d =>
            if (r1 + d1 * A + (r2 + d2 * A)) % (3 * A) = r + d * A then
              P (r1 + d1 * A) * Q (r2 + d2 * A) else 0) =
            sumRangeR 3 (fun d =>
              if d = (d1 + d2 + c) % 3 then P (r1 + d1 * A) * Q (r2 + d2 * A) else 0) := by
          apply sumRangeR_congr; intro d hd
          rw [hsum_mod]
          by_cases h : d = (d1 + d2 + c) % 3
          · simp only [h, (hiff d hd).mpr h, ↓reduceIte]
          · have h' : rem + ((d1 + d2 + c) % 3) * A ≠ r + d * A := fun hc => h ((hiff d hd).mp hc)
            simp only [h, h', ↓reduceIte]
        rw [hcongr, sumRangeR_ite_eq 3 _ _ (Nat.mod_lt _ (by decide))]
      · simp only [hrem, ↓reduceIte]
        have hrem' : rem ≠ r := hrem
        have hzero : sumRangeR 3 (fun d =>
            if (r1 + d1 * A + (r2 + d2 * A)) % (3 * A) = r + d * A then
              P (r1 + d1 * A) * Q (r2 + d2 * A) else 0) = 0 := by
          rw [sumRangeR_congr (g := fun _ => 0) (fun d _ => by
            rw [hsum_mod]
            have hne : rem + ((d1 + d2 + c) % 3) * A ≠ r + d * A := by
              intro hc
              have hm := congrArg (· % A) hc
              rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
                  Nat.mod_eq_of_lt hremlt, Nat.mod_eq_of_lt hr] at hm
              exact hrem' hm
            simp only [hne, ↓reduceIte])]
          exact sumRangeR_zero_fn 3
        exact hzero
    rw [hinner]
    by_cases hrem : (r1 + r2) % A = r
    · simp only [hrem, ↓reduceIte]
      rw [sumRangeR_congr (fun d1 _ => sumRangeR_mul_left (P (r1 + d1 * A)) 3 _), sumRangeR_mul_right]
    · simp only [hrem, ↓reduceIte]
      rw [sumRangeR_congr (g := fun _ => 0) (fun d1 _ => sumRangeR_zero_fn 3), sumRangeR_zero_fn]
  exact sumRangeR_congr hstep

/-- Elementary 1-step Cauchy-Schwarz identity: `A^2 / M + B^2 ≥ (A + B)^2 / (M + 1)`. -/
private theorem sq_div_add_sq_ge {M : Nat} (hM : 1 ≤ M) (A B : EReal) :
    ((A + B) * (A + B)) / ofNat (M + 1) ≤ (A * A) / ofNat M + B * B := by
  have hMp : (0 : EReal) < ofNat M := ofNat_pos (by omega)
  have hM1p : (0 : EReal) < ofNat (M + 1) := ofNat_pos (by omega)
  have hMne : ofNat M ≠ 0 := (ne_of_lt hMp).symm
  have hM1ne : ofNat (M + 1) ≠ 0 := (ne_of_lt hM1p).symm
  have hinvM : ofNat M * inv (ofNat M) = 1 := mul_inv_cancel hMne
  have hinvM1 : ofNat (M + 1) * inv (ofNat (M + 1)) = 1 := mul_inv_cancel hM1ne
  rw [div_le_iff hM1p]
  have hmul : (A * A / ofNat M + B * B) * ofNat (M + 1) * ofNat M =
      (A * A + ofNat M * (B * B)) * ofNat (M + 1) := by
    rw [div_eq_mul_inv]; grind
  have hsq : 0 ≤ (A - ofNat M * B) * (A - ofNat M * B) := sq_nonneg _
  have hM1eq : ofNat (M + 1) = ofNat M + 1 := by rw [ofNat_add, ofNat_one]
  have hge : (A + B) * (A + B) * ofNat M ≤ (A * A + ofNat M * (B * B)) * ofNat (M + 1) := by
    rw [hM1eq]; grind
  rw [← hmul] at hge
  have hfin := mul_le_mul_of_nonneg_right hge (le_of_lt (inv_pos hMp))
  grind

/-- **Headline Theorem (Exact Prime-Base `ℤ/3^Mℤ` Convolution Entropy Increase)**:
    For ANY `M ≥ 1`, ANY distributions `P, Q` on `[0, 3^M)`, and ANY `Δ_min ≥ 0`
    lower-bounding every single-scale KL increment of `P`:
      `finEnt (3^M) (convZ (3^M) P Q) - finEnt (3^M) P ≥ (Δ_min / 135) * (finEnt (3^M) Q)^2 / M`. -/
theorem z3pow_conv_entropy_gain (M : Nat) (hM : 1 ≤ M) (P Q : Nat → EReal) (Δ_min : EReal)
    (hΔnn : 0 ≤ Δ_min)
    (hP : ∀ x, x < 3 ^ M → 0 ≤ P x) (hP1 : sumRangeR (3 ^ M) P = 1)
    (hQ : ∀ y, y < 3 ^ M → 0 ≤ Q y) (hQ1 : sumRangeR (3 ^ M) Q = 1)
    (hΔ : ∀ k, k < M → Δ_min ≤ eln 3 -
      (finEnt (3 ^ (k + 1)) (projMod M (k + 1) P) - finEnt (3 ^ k) (projMod M k P))) :
    (Δ_min / 135) * ((finEnt (3 ^ M) Q * finEnt (3 ^ M) Q) / ofNat M) ≤
    finEnt (3 ^ M) (convZ (3 ^ M) P Q) - finEnt (3 ^ M) P := by
  induction M generalizing P Q with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      have h1 : 3 ^ 1 = 3 := by decide
      rw [h1] at hP hP1 hQ hQ1 ⊢
      have hinv1 : inv (ofNat 1) = 1 := by
        have := mul_inv_cancel (x := (1 : EReal)) (by grind); rw [ofNat_one]; grind
      rw [div_eq_mul_inv (y := ofNat 1), hinv1, mul_one]
      have hΔ0 := hΔ 0 (by decide)
      have hproj1 : finEnt 3 (projMod 1 1 P) = finEnt 3 P :=
        finEnt_congr fun r _ => projMod_self 1 P r
      have hproj0 : finEnt 1 (projMod 1 0 P) = 0 := by
        apply finEnt_one
        unfold projMod; rw [Nat.sub_zero, Nat.pow_zero]
        have heq : sumRangeR (3 ^ 1) (fun t => P (0 + t * 1)) = sumRangeR 3 P :=
          sumRangeR_congr fun t _ => congrArg P (by omega)
        rw [heq, hP1]
      rw [Nat.pow_zero, h1, hproj1, hproj0] at hΔ0
      have hΔ0' : Δ_min ≤ eln 3 - finEnt 3 P := by grind
      have hgain := z3_conv_entropy_gain hP hP1 hQ hQ1
      have hstep := mul_le_mul_of_nonneg_left hΔ0'
        (mul_nonneg (div_nonneg (by grind : (0 : EReal) ≤ 1) (by grind : (0 : EReal) ≤ 135))
          (sq_nonneg (finEnt 3 Q)))
      have hL : (Δ_min / 135) * (finEnt 3 Q * finEnt 3 Q) =
          ((1 : EReal) / 135) * (finEnt 3 Q * finEnt 3 Q) * Δ_min := by
        simp only [div_eq_mul_inv]; grind
      rw [hL]; exact le_trans hstep hgain
    · have hm1 : 1 ≤ m := by omega
      let A := 3 ^ m
      have hApos : 0 < A := pow3_pos_se m
      have h3A : 3 ^ (m + 1) = 3 * A := by dsimp only [A]; rw [Nat.pow_succ, Nat.mul_comm]
      let P0 := marg3 m P
      let Q0 := marg3 m Q
      have hP0_nn : ∀ r, r < A → 0 ≤ P0 r := fun r hr =>
        sumRangeR_nonneg fun d hd => hP (r + d * A) (by
          rw [h3A]; have := Nat.mul_le_mul_right A (show d + 1 ≤ 3 by omega); rw [Nat.add_mul, Nat.one_mul] at this; omega)
      have hQ0_nn : ∀ s, s < A → 0 ≤ Q0 s := fun s hs =>
        sumRangeR_nonneg fun d hd => hQ (s + d * A) (by
          rw [h3A]; have := Nat.mul_le_mul_right A (show d + 1 ≤ 3 by omega); rw [Nat.add_mul, Nat.one_mul] at this; omega)
      have hP0_1 : sumRangeR A P0 = 1 := by
        have h := sumRangeR_mul_decomp 3 A P; rw [← h3A, hP1] at h; exact h.symm
      have hQ0_1 : sumRangeR A Q0 = 1 := by
        have h := sumRangeR_mul_decomp 3 A Q; rw [← h3A, hQ1] at h; exact h.symm
      -- Step 1: Apply IH to `P0, Q0` at scale `m`
      have hIH := ih hm1 P0 Q0 hP0_nn hP0_1 hQ0_nn hQ0_1 (fun k hk => by
        have hdk := hΔ k (by omega)
        have he1 : finEnt (3 ^ (k + 1)) (projMod m (k + 1) P0) =
            finEnt (3 ^ (k + 1)) (projMod (m + 1) (k + 1) P) :=
          finEnt_congr fun r _ => projMod_marg3 (by omega) P r
        have he2 : finEnt (3 ^ k) (projMod m k P0) =
            finEnt (3 ^ k) (projMod (m + 1) k P) :=
          finEnt_congr fun r _ => projMod_marg3 (by omega) P r
        rwa [he1, he2])
      -- Step 2: Chain-rule decomposition of `P`, `Q`, and `R = convZ (3*A) P Q`
      let R := convZ (3 ^ (m + 1)) P Q
      let R0 := convZ A P0 Q0
      have hR_nn : ∀ x, x < 3 ^ (m + 1) → 0 ≤ R x := fun x _ => convZ_nonneg hP hQ x
      have hlt3A : ∀ r, r < A → ∀ d, d < 3 → r + d * A < 3 ^ (m + 1) := fun r hr d hd => by
        rw [h3A]; have := Nat.mul_le_mul_right A (show d + 1 ≤ 3 by omega); rw [Nat.add_mul, Nat.one_mul] at this; omega
      let Pr : Nat → Nat → EReal := fun r d => if 0 < P0 r then P (r + d * A) / P0 r else 0
      let Qs : Nat → Nat → EReal := fun s d => if 0 < Q0 s then Q (s + d * A) / Q0 s else 0
      let Rr : Nat → Nat → EReal := fun r d => if 0 < R0 r then R (r + d * A) / R0 r else 0
      have hchainP : finEnt (3 ^ (m + 1)) P = finEnt A P0 + sumRangeR A (fun r => P0 r * finEnt 3 (Pr r)) := by
        have hc := finEnt_chain_rule A 3 (fun r d => P (r + d * A)) (fun r hr d hd => hP _ (hlt3A r hr d hd))
        dsimp only at hc
        have hL : -(sumRangeR A (fun r => sumRangeR 3 (fun d => xlogx (P (r + d * A))))) = finEnt (3 ^ (m + 1)) P := by
          unfold finEnt; congr 1; rw [h3A, sumRangeR_mul_decomp 3 A]
        rw [hL] at hc; exact hc
      have hchainQ : finEnt (3 ^ (m + 1)) Q = finEnt A Q0 + sumRangeR A (fun s => Q0 s * finEnt 3 (Qs s)) := by
        have hc := finEnt_chain_rule A 3 (fun s d => Q (s + d * A)) (fun s hs d hd => hQ _ (hlt3A s hs d hd))
        dsimp only at hc
        have hL : -(sumRangeR A (fun s => sumRangeR 3 (fun d => xlogx (Q (s + d * A))))) = finEnt (3 ^ (m + 1)) Q := by
          unfold finEnt; congr 1; rw [h3A, sumRangeR_mul_decomp 3 A]
        rw [hL] at hc; exact hc
      have hchainR : finEnt (3 ^ (m + 1)) R = finEnt A R0 + sumRangeR A (fun r => R0 r * finEnt 3 (Rr r)) := by
        have hc := finEnt_chain_rule A 3 (fun r d => R (r + d * A)) (fun r hr d hd => hR_nn _ (hlt3A r hr d hd))
        dsimp only at hc
        have hL : -(sumRangeR A (fun r => sumRangeR 3 (fun d => xlogx (R (r + d * A))))) = finEnt (3 ^ (m + 1)) R := by
          unfold finEnt; congr 1; rw [h3A, sumRangeR_mul_decomp 3 A]
        have hmargR : ∀ r, r < A → sumRangeR 3 (fun d => R (r + d * A)) = R0 r :=
          fun r hr => convZ_marg3_eq m P Q hr
        rw [hL, finEnt_congr hmargR] at hc
        rw [hc]; congr 1
        apply sumRangeR_congr; intro r hr; simp only [hmargR r hr]; rfl
      -- Step 3: Exact conditioning inequality `∑_{r,s} P0 r * Q0 s * H(Pr r *_3 Qs s) ≤ ∑_r R0 r * H(Rr r)`
      let J : Nat → Nat → EReal := fun idx d =>
        let r1 := idx / A
        let r2 := idx % A
        let c := (r1 + r2) / A
        sumRangeR 3 (fun d1 => sumRangeR 3 (fun d2 =>
          if (d1 + d2 + c) % 3 = d then P (r1 + d1 * A) * Q (r2 + d2 * A) else 0))
      have hJnn : ∀ idx, idx < A * A → ∀ d, d < 3 → 0 ≤ J idx d := by
        intro idx hidx d _
        have hr1 : idx / A < A := by
          have : (idx / A) * A ≤ idx := by rw [Nat.mul_comm]; exact Nat.mul_div_le idx A
          by_cases h : idx / A < A
          · exact h
          · have hge := Nat.mul_le_mul_right A (show A ≤ idx / A by omega); omega
        have hr2 : idx % A < A := Nat.mod_lt _ hApos
        exact sumRangeR_nonneg fun d1 hd1 => sumRangeR_nonneg fun d2 hd2 => by
          split
          · exact mul_nonneg (hP _ (hlt3A _ hr1 d1 hd1)) (hQ _ (hlt3A _ hr2 d2 hd2))
          · exact le_refl 0
      have hJmarg : ∀ r1, r1 < A → ∀ r2, r2 < A →
          sumRangeR 3 (fun d => J (r1 * A + r2) d) = P0 r1 * Q0 r2 := by
        intro r1 hr1 r2 hr2
        have hdiv : (r1 * A + r2) / A = r1 := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hApos, Nat.div_eq_of_lt hr2, Nat.zero_add]
        have hmod : (r1 * A + r2) % A = r2 := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr2]
        dsimp only [J]
        rw [hdiv, hmod, sumRangeR_swap]
        have h1 : sumRangeR 3 (fun d1 => sumRangeR 3 (fun d => sumRangeR 3 (fun d2 =>
            if (d1 + d2 + (r1 + r2) / A) % 3 = d then P (r1 + d1 * A) * Q (r2 + d2 * A) else 0))) =
            sumRangeR 3 (fun d1 => sumRangeR 3 (fun d2 => P (r1 + d1 * A) * Q (r2 + d2 * A))) := by
          apply sumRangeR_congr; intro d1 _
          rw [sumRangeR_swap]
          apply sumRangeR_congr; intro d2 _
          exact sumRangeR_ite_eq_symm 3 ((d1 + d2 + (r1 + r2) / A) % 3) _ (Nat.mod_lt _ (by decide))
        rw [h1, sumRangeR_congr (fun d1 _ => sumRangeR_mul_left (P (r1 + d1 * A)) 3 _), sumRangeR_mul_right]
        rfl
      have hJcond_ent : ∀ r1, r1 < A → ∀ r2, r2 < A →
          let p := sumRangeR 3 (fun d => J (r1 * A + r2) d)
          p * finEnt 3 (fun d => if 0 < p then J (r1 * A + r2) d / p else 0) =
          P0 r1 * Q0 r2 * finEnt 3 (convZ 3 (Pr r1) (Qs r2)) := by
        intro r1 hr1 r2 hr2 p
        have hp_eq : p = P0 r1 * Q0 r2 := hJmarg r1 hr1 r2 hr2
        rw [hp_eq]
        by_cases hP0_zero : P0 r1 = 0
        · rw [hP0_zero, zero_mul, zero_mul, zero_mul]
        · by_cases hQ0_zero : Q0 r2 = 0
          · rw [hQ0_zero, mul_zero, zero_mul, zero_mul]
          · have hP0p : 0 < P0 r1 := ⟨hP0_nn r1 hr1, fun h => hP0_zero h.symm⟩
            have hQ0p : 0 < Q0 r2 := ⟨hQ0_nn r2 hr2, fun h => hQ0_zero h.symm⟩
            have hPQp : 0 < P0 r1 * Q0 r2 := mul_pos hP0p hQ0p
            congr 1
            have hdiv : (r1 * A + r2) / A = r1 := by
              rw [Nat.add_comm, Nat.add_mul_div_right _ _ hApos, Nat.div_eq_of_lt hr2, Nat.zero_add]
            have hmod : (r1 * A + r2) % A = r2 := by
              rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr2]
            let c := (r1 + r2) / A
            have hval : ∀ d, d < 3 → (if 0 < P0 r1 * Q0 r2 then J (r1 * A + r2) d / (P0 r1 * Q0 r2) else 0) =
                convZ 3 (Pr r1) (Qs r2) ((d + (3 - c % 3)) % 3) := by
              intro d hd
              simp only [hPQp, ↓reduceIte]
              dsimp only [J]; rw [hdiv, hmod]
              unfold convZ
              rw [div_eq_mul_inv, inv_mul_rev, ← sumRangeR_mul_right]
              apply sumRangeR_congr; intro d1 _
              rw [← sumRangeR_mul_right]
              apply sumRangeR_congr; intro d2 _
              have hiff : (d1 + d2 + c) % 3 = d ↔ (d1 + d2) % 3 = (d + (3 - c % 3)) % 3 := by omega
              by_cases h : (d1 + d2 + c) % 3 = d
              · have h' := hiff.mp h
                have hL : (if (d1 + d2 + c) % 3 = d then P (r1 + d1 * A) * Q (r2 + d2 * A) else 0) =
                    P (r1 + d1 * A) * Q (r2 + d2 * A) := by simp only [h, ↓reduceIte]
                have hR : (if (d1 + d2) % 3 = (d + (3 - c % 3)) % 3 then Pr r1 d1 * Qs r2 d2 else 0) =
                    Pr r1 d1 * Qs r2 d2 := by simp only [h', ↓reduceIte]
                rw [hL, hR]; dsimp only [Pr, Qs]; simp only [hP0p, hQ0p, ↓reduceIte, div_eq_mul_inv]; grind
              · have h' : (d1 + d2) % 3 ≠ (d + (3 - c % 3)) % 3 := fun hc => h (hiff.mpr hc)
                have hL : (if (d1 + d2 + c) % 3 = d then P (r1 + d1 * A) * Q (r2 + d2 * A) else 0) = 0 := by
                  simp only [h, ↓reduceIte]
                have hR : (if (d1 + d2) % 3 = (d + (3 - c % 3)) % 3 then Pr r1 d1 * Qs r2 d2 else 0) = 0 := by
                  simp only [h', ↓reduceIte]
                rw [hL, hR, zero_mul]
            rw [finEnt_congr hval]
            unfold finEnt; congr 1
            exact sumRangeR_add_mod_bij 3 (3 - c % 3) (by decide) (fun u => xlogx (convZ 3 (Pr r1) (Qs r2) u))
      have hJpush : ∀ r, r < A → ∀ d, d < 3 →
          sumRangeR (A * A) (fun idx => if (idx / A + idx % A) % A = r then J idx d else 0) =
          R (r + d * A) := by
        intro r hr d hd
        rw [sumRangeR_div_mod A A]
        have hL : sumRangeR A (fun r1 => sumRangeR A (fun r2 =>
            if ((r1 * A + r2) / A + (r1 * A + r2) % A) % A = r then J (r1 * A + r2) d else 0)) =
            sumRangeR A (fun r1 => sumRangeR A (fun r2 =>
              sumRangeR 3 (fun d1 => sumRangeR 3 (fun d2 =>
                if (r1 + d1 * A + (r2 + d2 * A)) % (3 * A) = r + d * A then
                  P (r1 + d1 * A) * Q (r2 + d2 * A) else 0)))) := by
          apply sumRangeR_congr; intro r1 hr1
          apply sumRangeR_congr; intro r2 hr2
          have hdiv : (r1 * A + r2) / A = r1 := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ hApos, Nat.div_eq_of_lt hr2, Nat.zero_add]
          have hmod : (r1 * A + r2) % A = r2 := by
            rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr2]
          rw [hdiv, hmod]; dsimp only [J]; rw [hdiv, hmod]
          have hsum_mod : ∀ d1 d2, (r1 + d1 * A + (r2 + d2 * A)) % (3 * A) =
              (r1 + r2) % A + ((d1 + d2 + (r1 + r2) / A) % 3) * A := by
            intro d1 d2
            have hdm' : ((r1 + r2) / A) * A + (r1 + r2) % A = r1 + r2 := by
              rw [Nat.mul_comm]; exact Nat.div_add_mod (r1 + r2) A
            have h1 : r1 + d1 * A + (r2 + d2 * A) = (r1 + r2) % A + (d1 + d2 + (r1 + r2) / A) * A := by
              rw [Nat.add_mul, Nat.add_mul]; omega
            have h2 : (r1 + r2) % A + (d1 + d2 + (r1 + r2) / A) * A =
                ((r1 + r2) % A + ((d1 + d2 + (r1 + r2) / A) % 3) * A) +
                ((d1 + d2 + (r1 + r2) / A) / 3) * (3 * A) := by
              rw [div_mod_mul_add (d1 + d2 + (r1 + r2) / A) 3 A, ← Nat.add_assoc]
            have hlt : (r1 + r2) % A + ((d1 + d2 + (r1 + r2) / A) % 3) * A < 3 * A := by
              have h3 : (d1 + d2 + (r1 + r2) / A) % 3 < 3 := Nat.mod_lt _ (by decide)
              have hremlt : (r1 + r2) % A < A := Nat.mod_lt _ hApos
              have hle : ((d1 + d2 + (r1 + r2) / A) % 3 + 1) * A ≤ 3 * A := Nat.mul_le_mul_right A (by omega)
              rw [Nat.add_mul, Nat.one_mul] at hle; omega
            rw [h1, h2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
          by_cases hrem : (r1 + r2) % A = r
          · simp only [hrem, ↓reduceIte]
            apply sumRangeR_congr; intro d1 _
            apply sumRangeR_congr; intro d2 _
            rw [hsum_mod d1 d2, hrem]
            have hiff : (d1 + d2 + (r1 + r2) / A) % 3 = d ↔
                r + ((d1 + d2 + (r1 + r2) / A) % 3) * A = r + d * A := by
              constructor
              · intro h; rw [h]
              · intro h; exact Nat.eq_of_mul_eq_mul_right hApos (by omega)
            by_cases h : (d1 + d2 + (r1 + r2) / A) % 3 = d
            · simp only [h, ↓reduceIte]
            · have h' : r + ((d1 + d2 + (r1 + r2) / A) % 3) * A ≠ r + d * A := fun hc => h (hiff.mpr hc)
              simp only [h, h', ↓reduceIte]
          · simp only [hrem, ↓reduceIte]
            symm
            rw [sumRangeR_congr (g := fun _ => 0) (fun d1 _ => by
              rw [sumRangeR_congr (g := fun _ => 0) (fun d2 _ => by
                rw [hsum_mod d1 d2]
                have hne : (r1 + r2) % A + ((d1 + d2 + (r1 + r2) / A) % 3) * A ≠ r + d * A := by
                  intro hc
                  have hm := congrArg (· % A) hc
                  rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
                      Nat.mod_eq_of_lt (Nat.mod_lt _ hApos), Nat.mod_eq_of_lt hr] at hm
                  exact hrem hm
                simp only [hne, ↓reduceIte])]
              exact sumRangeR_zero_fn 3), sumRangeR_zero_fn]
        rw [hL]
        dsimp only [R]; unfold convZ; rw [h3A, sumRangeR_mul_decomp 3 A]
        apply sumRangeR_congr; intro r1 _
        rw [sumRangeR_congr (fun d1 _ => sumRangeR_mul_decomp 3 A _), sumRangeR_swap]
      have hcoarse := finEnt_cond_coarse (A * A) 3 A (fun idx => (idx / A + idx % A) % A)
        (fun _ _ => Nat.mod_lt _ hApos) J hJnn
      dsimp only at hcoarse
      have hcoarseL : sumRangeR (A * A) (fun idx =>
          sumRangeR 3 (fun d => J idx d) *
          finEnt 3 (fun d => if 0 < sumRangeR 3 (fun d' => J idx d') then
            J idx d / sumRangeR 3 (fun d' => J idx d') else 0)) =
          sumRangeR A (fun r1 => sumRangeR A (fun r2 =>
            P0 r1 * Q0 r2 * finEnt 3 (convZ 3 (Pr r1) (Qs r2)))) := by
        rw [sumRangeR_div_mod A A]
        exact sumRangeR_congr fun r1 hr1 => sumRangeR_congr fun r2 hr2 => hJcond_ent r1 hr1 r2 hr2
      have hcoarseR : sumRangeR A (fun r =>
          sumRangeR 3 (fun d => sumRangeR (A * A) (fun idx => if (idx / A + idx % A) % A = r then J idx d else 0)) *
          finEnt 3 (fun d =>
            if 0 < sumRangeR 3 (fun d' => sumRangeR (A * A) (fun idx => if (idx / A + idx % A) % A = r then J idx d' else 0)) then
              sumRangeR (A * A) (fun idx => if (idx / A + idx % A) % A = r then J idx d else 0) /
              sumRangeR 3 (fun d' => sumRangeR (A * A) (fun idx => if (idx / A + idx % A) % A = r then J idx d' else 0))
            else 0)) =
          sumRangeR A (fun r => R0 r * finEnt 3 (Rr r)) := by
        apply sumRangeR_congr; intro r hr
        have hsum_r : sumRangeR 3 (fun d => sumRangeR (A * A) (fun idx =>
            if (idx / A + idx % A) % A = r then J idx d else 0)) = R0 r := by
          rw [sumRangeR_congr (fun d hd => hJpush r hr d hd)]
          exact convZ_marg3_eq m P Q hr
        rw [hsum_r]; congr 1
        exact finEnt_congr fun d hd => by rw [hJpush r hr d hd]
      rw [hcoarseL, hcoarseR] at hcoarse
      -- Step 4: Subtract `∑ P0 r1 * H(Pr r1)` and apply `z3_conv_entropy_gain` + Jensen!
      have hP_sub : sumRangeR A (fun r1 => P0 r1 * finEnt 3 (Pr r1)) =
          sumRangeR A (fun r1 => sumRangeR A (fun r2 => P0 r1 * Q0 r2 * finEnt 3 (Pr r1))) := by
        apply sumRangeR_congr; intro r1 _
        have h1 : sumRangeR A (fun r2 => P0 r1 * Q0 r2 * finEnt 3 (Pr r1)) =
            (P0 r1 * finEnt 3 (Pr r1)) * sumRangeR A Q0 := by
          rw [← sumRangeR_mul_left]
          exact sumRangeR_congr fun r2 _ => by grind
        rw [h1, hQ0_1, mul_one]
      have htop_gain : ((1 : EReal) / 135) *
          ((sumRangeR A (fun r2 => Q0 r2 * finEnt 3 (Qs r2))) *
           (sumRangeR A (fun r2 => Q0 r2 * finEnt 3 (Qs r2)))) *
          (eln 3 - (finEnt (3 ^ (m + 1)) P - finEnt A P0)) ≤
          sumRangeR A (fun r => R0 r * finEnt 3 (Rr r)) - sumRangeR A (fun r1 => P0 r1 * finEnt 3 (Pr r1)) := by
        have hdiff_ge : sumRangeR A (fun r1 => sumRangeR A (fun r2 =>
            P0 r1 * Q0 r2 * (finEnt 3 (convZ 3 (Pr r1) (Qs r2)) - finEnt 3 (Pr r1)))) ≤
            sumRangeR A (fun r => R0 r * finEnt 3 (Rr r)) - sumRangeR A (fun r1 => P0 r1 * finEnt 3 (Pr r1)) := by
          have heq : sumRangeR A (fun r1 => sumRangeR A (fun r2 =>
              P0 r1 * Q0 r2 * (finEnt 3 (convZ 3 (Pr r1) (Qs r2)) - finEnt 3 (Pr r1)))) =
              sumRangeR A (fun r1 => sumRangeR A (fun r2 => P0 r1 * Q0 r2 * finEnt 3 (convZ 3 (Pr r1) (Qs r2)))) -
              sumRangeR A (fun r1 => P0 r1 * finEnt 3 (Pr r1)) := by
            rw [hP_sub, ← sumRangeR_sub]
            exact sumRangeR_congr fun r1 _ => by
              rw [← sumRangeR_sub]
              exact sumRangeR_congr fun r2 _ => by grind
          rw [heq]; grind
        have hpt_gain : sumRangeR A (fun r1 => sumRangeR A (fun r2 =>
            P0 r1 * Q0 r2 * (((1 : EReal) / 135) * (finEnt 3 (Qs r2) * finEnt 3 (Qs r2)) * (eln 3 - finEnt 3 (Pr r1))))) ≤
            sumRangeR A (fun r1 => sumRangeR A (fun r2 =>
              P0 r1 * Q0 r2 * (finEnt 3 (convZ 3 (Pr r1) (Qs r2)) - finEnt 3 (Pr r1)))) := by
          apply sumRangeR_le; intro r1 hr1
          apply sumRangeR_le; intro r2 hr2
          by_cases hP0z : P0 r1 = 0
          · rw [hP0z, zero_mul, zero_mul, zero_mul]; exact le_refl 0
          · by_cases hQ0z : Q0 r2 = 0
            · rw [hQ0z, mul_zero, zero_mul, zero_mul]; exact le_refl 0
            · have hP0p : 0 < P0 r1 := ⟨hP0_nn r1 hr1, fun h => hP0z h.symm⟩
              have hQ0p : 0 < Q0 r2 := ⟨hQ0_nn r2 hr2, fun h => hQ0z h.symm⟩
              apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hP0_nn r1 hr1) (hQ0_nn r2 hr2))
              apply z3_conv_entropy_gain
              · intro d hd; dsimp only [Pr]; simp only [hP0p, ↓reduceIte]
                exact div_nonneg (hP _ (hlt3A r1 hr1 d hd)) (hP0_nn r1 hr1)
              · dsimp only [Pr]
                rw [sumRangeR_congr (g := fun d => P (r1 + d * A) * inv (P0 r1))
                      (fun d _ => by simp only [hP0p, ↓reduceIte, div_eq_mul_inv]),
                    sumRangeR_mul_right]
                exact mul_inv_cancel hP0z
              · intro d hd; dsimp only [Qs]; simp only [hQ0p, ↓reduceIte]
                exact div_nonneg (hQ _ (hlt3A r2 hr2 d hd)) (hQ0_nn r2 hr2)
              · dsimp only [Qs]
                rw [sumRangeR_congr (g := fun d => Q (r2 + d * A) * inv (Q0 r2))
                      (fun d _ => by simp only [hQ0p, ↓reduceIte, div_eq_mul_inv]),
                    sumRangeR_mul_right]
                exact mul_inv_cancel hQ0z
        have hfact : sumRangeR A (fun r1 => sumRangeR A (fun r2 =>
            P0 r1 * Q0 r2 * (((1 : EReal) / 135) * (finEnt 3 (Qs r2) * finEnt 3 (Qs r2)) * (eln 3 - finEnt 3 (Pr r1))))) =
            ((1 : EReal) / 135) *
            (sumRangeR A (fun r2 => Q0 r2 * (finEnt 3 (Qs r2) * finEnt 3 (Qs r2)))) *
            (eln 3 - (finEnt (3 ^ (m + 1)) P - finEnt A P0)) := by
          have hP_ent : sumRangeR A (fun r1 => P0 r1 * (eln 3 - finEnt 3 (Pr r1))) =
              eln 3 - (finEnt (3 ^ (m + 1)) P - finEnt A P0) := by
            rw [sumRangeR_congr (fun r1 _ => mul_sub (P0 r1) (eln 3) (finEnt 3 (Pr r1))),
                sumRangeR_sub, sumRangeR_mul_right, hP0_1, one_mul, hchainP]; grind
          rw [← hP_ent]
          have hsep : sumRangeR A (fun r1 => sumRangeR A (fun r2 =>
              P0 r1 * Q0 r2 * (((1 : EReal) / 135) * (finEnt 3 (Qs r2) * finEnt 3 (Qs r2)) * (eln 3 - finEnt 3 (Pr r1))))) =
              sumRangeR A (fun r1 => (((1 : EReal) / 135) * (P0 r1 * (eln 3 - finEnt 3 (Pr r1)))) *
                sumRangeR A (fun r2 => Q0 r2 * (finEnt 3 (Qs r2) * finEnt 3 (Qs r2)))) := by
            apply sumRangeR_congr; intro r1 _
            rw [← sumRangeR_mul_left]
            exact sumRangeR_congr fun r2 _ => by grind
          rw [hsep, sumRangeR_mul_right, sumRangeR_mul_left]; grind
        have hjen := sumRangeR_jensen_sq A Q0 (fun r2 => finEnt 3 (Qs r2)) hQ0_nn
        rw [hQ0_1, one_mul] at hjen
        have hΔm_nn : 0 ≤ eln 3 - (finEnt (3 ^ (m + 1)) P - finEnt A P0) := by
          have hdm := hΔ m (Nat.lt_succ_self m)
          have he1 : finEnt (3 ^ (m + 1)) (projMod (m + 1) (m + 1) P) = finEnt (3 ^ (m + 1)) P :=
            finEnt_congr fun r _ => projMod_self (m + 1) P r
          have he2 : finEnt (3 ^ m) (projMod (m + 1) m P) = finEnt A P0 :=
            finEnt_congr fun r _ => projMod_succ_self m P r
          rw [he1, he2] at hdm
          exact le_trans hΔnn hdm
        have hmid := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hjen (div_nonneg (by grind : (0 : EReal) ≤ 1) (by grind : (0 : EReal) ≤ 135)))
          hΔm_nn
        rw [← hfact] at hmid
        exact le_trans hmid (le_trans hpt_gain hdiff_ge)
      -- Step 5: Combine IH + top-level gain via `sq_div_add_sq_ge`!
      have hΔtop : Δ_min ≤ eln 3 - (finEnt (3 ^ (m + 1)) P - finEnt A P0) := by
        have hdm := hΔ m (Nat.lt_succ_self m)
        have he1 : finEnt (3 ^ (m + 1)) (projMod (m + 1) (m + 1) P) = finEnt (3 ^ (m + 1)) P :=
          finEnt_congr fun r _ => projMod_self (m + 1) P r
        have he2 : finEnt (3 ^ m) (projMod (m + 1) m P) = finEnt A P0 :=
          finEnt_congr fun r _ => projMod_succ_self m P r
        rwa [he1, he2] at hdm
      let B_top := sumRangeR A (fun r2 => Q0 r2 * finEnt 3 (Qs r2))
      have htop2 : (Δ_min / 135) * (B_top * B_top) ≤
          sumRangeR A (fun r => R0 r * finEnt 3 (Rr r)) - sumRangeR A (fun r1 => P0 r1 * finEnt 3 (Pr r1)) := by
        refine le_trans ?_ htop_gain
        have h1 := mul_le_mul_of_nonneg_left hΔtop
          (mul_nonneg (div_nonneg (by grind : (0 : EReal) ≤ 1) (by grind : (0 : EReal) ≤ 135)) (sq_nonneg B_top))
        have heq : (Δ_min / 135) * (B_top * B_top) = ((1 : EReal) / 135) * (B_top * B_top) * Δ_min := by
          simp only [div_eq_mul_inv]; grind
        rwa [heq]
      have hadd := add_le_add hIH htop2
      have hsum_R : (finEnt A R0 - finEnt A P0) +
          (sumRangeR A (fun r => R0 r * finEnt 3 (Rr r)) - sumRangeR A (fun r1 => P0 r1 * finEnt 3 (Pr r1))) =
          finEnt (3 ^ (m + 1)) R - finEnt (3 ^ (m + 1)) P := by
        rw [hchainR, hchainP]; grind
      rw [hsum_R, ← mul_add] at hadd
      have hcs := sq_div_add_sq_ge hm1 (finEnt A Q0) B_top
      have hQ_eq : finEnt A Q0 + B_top = finEnt (3 ^ (m + 1)) Q := hchainQ.symm
      rw [hQ_eq] at hcs
      have hfinal := mul_le_mul_of_nonneg_left hcs (div_nonneg hΔnn (by grind : (0 : EReal) ≤ 135))
      exact le_trans hfinal hadd

/-- Helper: scaling by `2^S mod 3^M` commutes with `projMod` on `syrProb`. -/
theorem projMod_syrProb_scale2 (M k S : Nat) (hk : k ≤ M) :
    ∀ r, r < 3 ^ k →
      projMod M k (fun x => syrProb M ((2 ^ S * x) % 3 ^ M)) r =
      syrProb k ((2 ^ S * r) % 3 ^ k) := by
  intro r hr
  unfold projMod
  let q := 3 ^ (M - k)
  let A := 3 ^ k
  have hqpos : 0 < q := pow3_pos_se (M - k)
  have hApos : 0 < A := pow3_pos_se k
  have hpow : 3 ^ M = A * q := by
    dsimp only [A, q]; rw [← Nat.pow_add, show k + (M - k) = M by omega]
  have h2S_coprime : ∀ t, (2 ^ S * (r + t * A)) % 3 ^ M =
      (2 ^ S * r) % A + (((2 ^ S * r) / A + 2 ^ S * t) % q) * A := by
    intro t
    rw [hpow]
    have hdm := Nat.div_add_mod (2 ^ S * r) A
    have h1 : 2 ^ S * (r + t * A) = (2 ^ S * r) % A + ((2 ^ S * r) / A + 2 ^ S * t) * A := by
      rw [Nat.mul_add, ← Nat.mul_assoc (2 ^ S) t A, Nat.add_mul, Nat.mul_comm A ((2 ^ S * r) / A)] at *; omega
    have h2 : (2 ^ S * r) % A + ((2 ^ S * r) / A + 2 ^ S * t) * A =
        ((2 ^ S * r) % A + (((2 ^ S * r) / A + 2 ^ S * t) % q) * A) +
        (((2 ^ S * r) / A + 2 ^ S * t) / q) * (A * q) := by
      rw [div_mod_mul_add ((2 ^ S * r) / A + 2 ^ S * t) q A, Nat.mul_comm q A, Nat.add_assoc]
    have hlt : (2 ^ S * r) % A + (((2 ^ S * r) / A + 2 ^ S * t) % q) * A < A * q := by
      have h1' := Nat.mod_lt (2 ^ S * r) hApos
      have h2' := Nat.mod_lt ((2 ^ S * r) / A + 2 ^ S * t) hqpos
      have hle : (((2 ^ S * r) / A + 2 ^ S * t) % q + 1) * A ≤ q * A := Nat.mul_le_mul_right A (by omega)
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm q A] at hle; omega
    rw [h1, h2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  rw [sumRangeR_congr (fun t _ => congrArg (syrProb M) (h2S_coprime t))]
  -- Reindex `t ↦ ((2^S * r) / A + 2^S * t) % q` on `[0, q)`
  have hbij : sumRangeR q (fun t => syrProb M ((2 ^ S * r) % A + (((2 ^ S * r) / A + 2 ^ S * t) % q) * A)) =
      sumRangeR q (fun u => syrProb M ((2 ^ S * r) % A + u * A)) := by
    by_cases hMk : M - k = 0
    · have hq1 : q = 1 := by dsimp only [q]; rw [hMk, Nat.pow_zero]
      rw [hq1, sumRangeR_succ, sumRangeR_zero, zero_add, sumRangeR_succ, sumRangeR_zero, zero_add]
      simp only [Nat.mod_one]
    · have hd1 : M - k = (M - k - 1) + 1 := by omega
      have hqeq : q = 3 ^ ((M - k - 1) + 1) := by dsimp only [q]; rw [← hd1]
      rw [hqeq]
      let shift := (2 ^ S * r) / A
      have hstep1 := sumRangeR_mul_two_pow_bij (M - k - 1) S
        (fun u => syrProb M ((2 ^ S * r) % A + ((shift + u) % 3 ^ ((M - k - 1) + 1)) * A))
      have hstep2 := sumRangeR_add_mod_bij (3 ^ ((M - k - 1) + 1)) shift (pow3_pos_se _)
        (fun u => syrProb M ((2 ^ S * r) % A + u * A))
      have hcongr : sumRangeR (3 ^ ((M - k - 1) + 1)) (fun t =>
          syrProb M ((2 ^ S * r) % A + ((shift + 2 ^ S * t) % 3 ^ ((M - k - 1) + 1)) * A)) =
          sumRangeR (3 ^ ((M - k - 1) + 1)) (fun t =>
            syrProb M ((2 ^ S * r) % A + ((shift + (2 ^ S * t) % 3 ^ ((M - k - 1) + 1)) % 3 ^ ((M - k - 1) + 1)) * A)) :=
        sumRangeR_congr fun t _ => by
          congr 2; congr 1
          rw [Nat.add_mod shift (2 ^ S * t), Nat.add_mod shift ((2 ^ S * t) % _), Nat.mod_mod]
      rw [hcongr, hstep1]
      have hcomm : sumRangeR (3 ^ ((M - k - 1) + 1)) (fun u =>
          syrProb M ((2 ^ S * r) % A + ((shift + u) % 3 ^ ((M - k - 1) + 1)) * A)) =
          sumRangeR (3 ^ ((M - k - 1) + 1)) (fun u =>
            syrProb M ((2 ^ S * r) % A + ((u + shift) % 3 ^ ((M - k - 1) + 1)) * A)) :=
        sumRangeR_congr fun u _ => by rw [Nat.add_comm shift u]
      rw [hcomm, hstep2]
  rw [hbij]
  exact projMod_syrProb hk ((2 ^ S * r) % A) (Nat.mod_lt _ hApos)

/-- **Corollary (Scaled Syracuse Convolution Entropy Gain on `ℤ/3^Mℤ`)**:
    For ANY `M ≥ 1`, ANY `S : Nat`, and ANY distribution `Q` on `[0, 3^M)`:
    convolving `syrProb M` scaled by `2^S` with `Q` increases entropy by at least
    `(syrDelta (M - 1) / 135) * (finEnt (3^M) Q)^2 / M`! -/
theorem z3pow_syrProb_conv_gain (M S : Nat) (hM : 1 ≤ M) (Q : Nat → EReal)
    (hQ : ∀ y, y < 3 ^ M → 0 ≤ Q y) (hQ1 : sumRangeR (3 ^ M) Q = 1) :
    (syrDelta (M - 1) / 135) * ((finEnt (3 ^ M) Q * finEnt (3 ^ M) Q) / ofNat M) ≤
    finEnt (3 ^ M) (convZ (3 ^ M) (fun x => syrProb M ((2 ^ S * x) % 3 ^ M)) Q) -
    finEnt (3 ^ M) (syrProb M) := by
  let PS : Nat → EReal := fun x => syrProb M ((2 ^ S * x) % 3 ^ M)
  have hbijM : ∀ (k : Nat) (f : Nat → EReal),
      sumRangeR (3 ^ k) (fun x => f ((2 ^ S * x) % 3 ^ k)) = sumRangeR (3 ^ k) f := by
    intro k f
    cases k with
    | zero =>
      rw [Nat.pow_zero, sumRangeR_succ, sumRangeR_zero, zero_add, sumRangeR_succ, sumRangeR_zero, zero_add]
      simp only [Nat.mod_one]
    | succ k' => exact sumRangeR_mul_two_pow_bij k' S f
  have hPS_ent : ∀ k, k ≤ M → finEnt (3 ^ k) (projMod M k PS) = finEnt (3 ^ k) (syrProb k) := by
    intro k hk
    rw [finEnt_congr (fun r hr => projMod_syrProb_scale2 M k S hk r hr)]
    unfold finEnt; congr 1; exact hbijM k (fun u => xlogx (syrProb k u))
  have hPS_1 : sumRangeR (3 ^ M) PS = 1 := by
    dsimp only [PS]; rw [hbijM M (syrProb M), syrProb_sum_one M]
  have hgain := z3pow_conv_entropy_gain M hM PS Q (syrDelta (M - 1)) (syrDelta_nonneg (M - 1))
    (fun x _ => syrProb_nonneg M _) hPS_1 hQ hQ1 (fun k hk => by
      rw [hPS_ent (k + 1) (by omega), hPS_ent k (by omega), ← syrDelta_eq k]
      exact syrDelta_anti_le (by omega))
  have hPS_self : finEnt (3 ^ M) PS = finEnt (3 ^ M) (syrProb M) := by
    have := hPS_ent M (Nat.le_refl M)
    rwa [finEnt_congr (fun r _ => projMod_self M PS r)] at this
  rwa [hPS_self] at hgain

end SyracuseEntropy
end CollatzMoonshot

