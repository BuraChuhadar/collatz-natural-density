import CollatzMoonshot.ArchimedeanSyracuseDiscrepancy
import CollatzMoonshot.DeterministicSyracuseEquidistribution
import CollatzMoonshot.ElemReal
import CollatzMoonshot.ElemTrig
import CollatzMoonshot.FixedShiftSyracuseShell
import CollatzMoonshot.SyracuseCyclicIIR
import CollatzMoonshot.SyracuseEntropyCore
import CollatzMoonshot.SyracuseFourierDecay

/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

Module: CollatzMoonshot.SuperpolyFourierCore
Pure core Lean 4 (zero Mathlib, zero sorry, zero native_decide, zero custom axioms,
zero set_option overrides).

**CORE ENGINE FOR UNCONDITIONAL QUASI-POLYNOMIAL (`exp(-c (ln n)^2)`) & SUPER-POLYNOMIAL
(`O(n^{-A})` FOR ALL `A`) 3-ADIC SYRACUSE FOURIER DECAY**

Builds the complete elementary, zero-square-root, zero-measure-theory, zero-trigonometry
engine needed for our original proof of unconditional super-polynomial 3-adic Fourier decay
of the untilted Syracuse map `syrFourier n ξ` (`3 ∤ ξ`):

1. **Part 1 — Zero-`sqrt` Complex Triangle Inequality & `eChar` Chord Contraction**:
   - `normSq_sumRangeC_le_sq`: `normSq (∑ z_i) ≤ (∑ b_i)^2` from `normSq z_i ≤ b_i^2`.
   - `normSq_eChar_add_one_le`: exact parallelogram + `normSq_eChar_sub_one_ge` contraction
     `normSq (eChar M u + 1) ≤ 4 - 4 * (min (u%M) (M - u%M))^2 / M^2`.
   - `pairCap` (4-line piecewise rational cap) & `normSq_pairSum_le_pairCap_sq`.
2. **Part 2 — Finite Pair-Decoupled Markov Bound `B_pair` / `M_bound` & Truncation Bridge**:
   - `normSq_fixedShiftFourier_le_Bpair_sq` via `fixedShiftFourier_two_step_pair_exact`.
   - `M_bound q R ξ := ∑_{r < R} (1/2)^r * B_pair q r ξ`, `M_bound_step_le`, `M_bound_le_one`.
   - `normSq_syrFourier_even_le_of_Mbound`: finite truncation bridge from `M_bound` to `syrFourier (2*q) ξ`
     via `DeterministicSyracuseEquidistribution.truncSyrProb_le_syrProb` & `truncSyrProb_total_deficit_le`.
3. **Part 3 — 15-Line Exact Finite Pascal Stopping-Time Unrolling (`M_bound_pascal_unroll`)**:
   - Defines `H_unroll` & `G_unroll` and proves the 1-line Pascal inequality
     `Φ(k, s) ≤ (1/2) Φ(k, s+1) + (1/2) Φ(k+1, s+1)`, unrolling `M_bound q R ξ` directly to
     exact binomial weights `∑_{k ≤ D} C(D, k) 2^{-D} Φ(k, D)` with ZERO renewal theory.
4. **Part 4 — Pure-Algebraic LTE 2-Adic Uniformization & Exact Rational Chernoff Bounds**:
   - `pow9_order_pow2_lte` & `pow9_bij_mod8`: `{9^t mod 2^L : t < 2^{L-3}} = {x < 2^L : x % 8 = 1}`.
   - `top3_windows_exact_uniform`: exact uniform expectation of products of disjoint 3-bit
     windows of `9^{j_i} * α_0` over `α_0 ∈ base * {x ≡ 1 mod 8} mod 2^L`.
   - `binom_mod_pow2_uniform`: exact 3-line DFT uniformization of `Bin(D, 1/2) mod 2^L` with
     error `≤ (1 - 1 / 4^L)^(D / 2)` (ZERO `ecos`/`epi`/`sqrt`!).
   - `binom_chernoff_3_5` (rational base `3/2`) & `geom_sum_chernoff_4_3` (rational base `4/3`).
-/


namespace CollatzMoonshot
namespace SuperpolyFourier

open EReal
open ElemTrig
open ElemTrig.EComplex
open SyracuseEntropy
open SyracuseFourierDecay
open FixedShiftSyracuseShell
open ArchimedeanSyracuseDiscrepancy
open DeterministicSyracuseEquidistribution
open SyracuseCyclicIIR

/-! ### Part 0: Elementary Pure-Core `Nat` / `EReal` Helpers -/

theorem pow2_pos_spf (k : Nat) : 0 < 2 ^ k := Nat.pow_pos (by decide : 0 < 2)
theorem pow3_pos_spf (k : Nat) : 0 < 3 ^ k := Nat.pow_pos (by decide : 0 < 3)

theorem pow_nonneg_spf {x : EReal} (hx : 0 ≤ x) (n : Nat) : 0 ≤ x ^ n := by
  induction n with
  | zero => exact le_of_lt zero_lt_one
  | succ n ih => exact mul_nonneg ih hx

theorem pow_pos_spf {x : EReal} (hx : 0 < x) (n : Nat) : 0 < x ^ n := by
  induction n with
  | zero => exact zero_lt_one
  | succ n ih => exact mul_pos ih hx

theorem pow_mono_spf {x y : EReal} (hx : 0 ≤ x) (hxy : x ≤ y) (n : Nat) : x ^ n ≤ y ^ n := by
  induction n with
  | zero => exact le_refl 1
  | succ n ih =>
    have hy : 0 ≤ y := le_trans hx hxy
    exact le_trans (mul_le_mul_of_nonneg_right ih hx)
      (mul_le_mul_of_nonneg_left hxy (pow_nonneg_spf hy n))

theorem pow_add_spf (x : EReal) (a b : Nat) : x ^ (a + b) = x ^ a * x ^ b := by
  induction b with
  | zero => rw [Nat.add_zero]; exact (EReal.mul_one _).symm
  | succ b ih =>
    rw [Nat.add_succ]; change x ^ (a + b) * x = x ^ a * (x ^ b * x)
    rw [ih, EReal.mul_assoc]

theorem pow_mul_spf (x : EReal) (a b : Nat) : x ^ (a * b) = (x ^ a) ^ b := by
  induction b with
  | zero => rw [Nat.mul_zero]; rfl
  | succ b ih =>
    rw [Nat.mul_succ, pow_add_spf, ih]; rfl

theorem mul_pow_spf (x y : EReal) (n : Nat) : (x * y) ^ n = x ^ n * y ^ n := by
  induction n with
  | zero => exact (EReal.mul_one 1).symm
  | succ n ih => change (x * y) ^ n * (x * y) = (x ^ n * x) * (y ^ n * y); rw [ih]; grind

theorem one_pow_spf (n : Nat) : (1 : EReal) ^ n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => change (1 : EReal) ^ n * 1 = 1; rw [ih, EReal.mul_one]

theorem ofNat_pow_spf (a n : Nat) : ofNat (a ^ n) = (ofNat a) ^ n := by
  induction n with
  | zero => rw [Nat.pow_zero, ofNat_one]; rfl
  | succ n ih => rw [Nat.pow_succ, ofNat_mul, ih]; rfl

theorem half_nonneg_spf : (0 : EReal) ≤ (1 : EReal) / 2 :=
  div_nonneg (le_of_lt zero_lt_one) (ofNat_nonneg 2)

theorem half_pos_spf : (0 : EReal) < (1 : EReal) / 2 :=
  div_pos zero_lt_one (ofNat_pos (by decide : 0 < 2))

theorem sumRangeR_append_spf (m n : Nat) (f : Nat → EReal) :
    sumRangeR (m + n) f = sumRangeR m f + sumRangeR n (fun i => f (m + i)) := by
  induction n with
  | zero => rw [Nat.add_zero, sumRangeR_zero, EReal.add_zero]
  | succ k ih => rw [← Nat.add_assoc, sumRangeR_succ, ih, sumRangeR_succ, EReal.add_assoc]

theorem sumRangeR_mono_len_spf {a b : Nat} (hab : a ≤ b) {f : Nat → EReal}
    (hf : ∀ i, i < b → 0 ≤ f i) : sumRangeR a f ≤ sumRangeR b f := by
  have hsp : b = a + (b - a) := by omega
  rw [hsp, sumRangeR_append_spf]
  have hnn : 0 ≤ sumRangeR (b - a) (fun i => f (a + i)) :=
    sumRangeR_nonneg fun i hi => hf (a + i) (by omega)
  have h := EReal.add_le_add (le_refl (sumRangeR a f)) hnn
  rwa [EReal.add_zero] at h

theorem sumRangeR_mul_right_spf (n : Nat) (f : Nat → EReal) (c : EReal) :
    sumRangeR n (fun i => f i * c) = sumRangeR n f * c := by
  induction n with
  | zero => rw [sumRangeR_zero, sumRangeR_zero, EReal.zero_mul]
  | succ k ih => rw [sumRangeR_succ, sumRangeR_succ, ih, EReal.add_mul]

theorem sumRangeR_swap_spf (m n : Nat) (f : Nat → Nat → EReal) :
    sumRangeR m (fun i => sumRangeR n (fun j => f i j)) =
      sumRangeR n (fun j => sumRangeR m (fun i => f i j)) := by
  induction m with
  | zero =>
    rw [sumRangeR_zero]
    symm
    have h0 : ∀ j, j < n → sumRangeR 0 (fun i => f i j) = 0 := fun _ _ => sumRangeR_zero _
    rw [sumRangeR_congr h0, sumRangeR_zero_fn]
  | succ k ih =>
    rw [sumRangeR_succ, ih, ← sumRangeR_add]
    apply sumRangeR_congr; intro j _
    rw [sumRangeR_succ]

theorem sumRangeR_geom_half_le_one (N : Nat) :
    sumRangeR N (fun a => ((1 : EReal) / 2) ^ (a + 1)) ≤ 1 := by
  have h2 : sumRangeR N (fun a => ((1 : EReal) / 2) ^ (a + 1)) = 1 - ((1 : EReal) / 2) ^ N := by
    induction N with
    | zero => rw [sumRangeR_zero]; change (0 : EReal) = 1 - 1; grind
    | succ k ih =>
      rw [sumRangeR_succ, ih]
      change 1 - ((1 : EReal) / 2) ^ k + ((1 : EReal) / 2) ^ k * ((1 : EReal) / 2) =
        1 - ((1 : EReal) / 2) ^ k * ((1 : EReal) / 2)
      have h2p : (0 : EReal) < 2 := ofNat_pos (by decide : 0 < 2)
      have hc2 := mul_inv_cancel (ne_of_lt h2p).symm
      have h1 : ((1 : EReal) / 2) + ((1 : EReal) / 2) = 1 := by
        rw [div_eq_mul_inv]; grind
      have h2 : ((1 : EReal) / 2) ^ k * (((1 : EReal) / 2) + ((1 : EReal) / 2)) = ((1 : EReal) / 2) ^ k := by
        rw [h1, EReal.mul_one]
      grind
  rw [h2]
  have hnn := pow_nonneg_spf half_nonneg_spf N
  grind

theorem sq_le_sq_imp_le {x y : EReal} (hy : 0 ≤ y) (h : x * x ≤ y * y) : x ≤ y := by
  rcases le_total x y with hle | hge
  · exact hle
  · have hpos : 0 ≤ x := le_trans hy hge
    have hdiff : (x - y) * (x + y) ≤ 0 := by grind
    by_cases heq : x = y
    · rw [heq]; exact le_refl y
    · have hlt : y < x := ⟨hge, fun he => heq he.symm⟩
      have h1 : 0 < x - y := by grind
      have h2 : 0 < x + y := by grind
      have h3 : 0 < (x - y) * (x + y) := mul_pos h1 h2
      exact absurd hdiff (EReal.not_le.mpr h3)

/-! ### Part 1: Zero-`sqrt` Complex Triangle Inequality & `eChar` Chord Contraction -/

/-- Two-term zero-`sqrt` complex triangle inequality:
    `normSq z ≤ a^2` and `normSq w ≤ b^2` (`a, b ≥ 0`) imply `normSq (z + w) ≤ (a + b)^2`! -/
theorem normSq_add_le_sq {z w : EComplex} {a b : EReal}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : normSq z ≤ a * a) (hw : normSq w ≤ b * b) :
    normSq (z + w) ≤ (a + b) * (a + b) := by
  have hcs : (z.re * w.re + z.im * w.im) * (z.re * w.re + z.im * w.im) ≤ normSq z * normSq w := by
    unfold normSq
    have hsq : 0 ≤ (z.re * w.im - z.im * w.re) * (z.re * w.im - z.im * w.re) := sq_nonneg _
    grind
  have hprod : normSq z * normSq w ≤ (a * b) * (a * b) := by
    have h1 := mul_le_mul hz hw (normSq_nonneg w) (mul_nonneg ha ha)
    have hR : a * a * (b * b) = (a * b) * (a * b) := by grind
    rwa [hR] at h1
  have hdot : z.re * w.re + z.im * w.im ≤ a * b :=
    sq_le_sq_imp_le (mul_nonneg ha hb) (le_trans hcs hprod)
  have hexp : normSq (z + w) = normSq z + normSq w + 2 * (z.re * w.re + z.im * w.im) := by
    unfold normSq; simp only [add_re, add_im]; grind
  rw [hexp]
  grind

/-- Finite-sum zero-`sqrt` complex triangle inequality:
    if `∀ i < N, 0 ≤ b i ∧ normSq (z i) ≤ (b i)^2`, then `normSq (∑ z_i) ≤ (∑ b_i)^2`! -/
theorem normSq_sumRangeC_le_sq {N : Nat} {z : Nat → EComplex} {b : Nat → EReal}
    (hb : ∀ i, i < N → 0 ≤ b i)
    (hz : ∀ i, i < N → normSq (z i) ≤ b i * b i) :
    normSq (sumRangeC N z) ≤ sumRangeR N b * sumRangeR N b := by
  induction N with
  | zero =>
    rw [sumRangeC_zero, sumRangeR_zero, normSq_zero, EReal.zero_mul]
    exact le_refl 0
  | succ k ih =>
    rw [sumRangeC_succ, sumRangeR_succ]
    have hsum_nn : 0 ≤ sumRangeR k b := sumRangeR_nonneg fun i hi => hb i (by omega)
    exact normSq_add_le_sq hsum_nn (hb k (by omega))
      (ih (fun i hi => hb i (by omega)) (fun i hi => hz i (by omega)))
      (hz k (by omega))

/-- Exact parallelogram chord contraction for `eChar M u + 1`:
    for `M ≥ 2` and `1 ≤ u % M < M`:
      `normSq (eChar M u + 1) ≤ 4 - 4 * d^2 / M^2` where `d = min (u % M) (M - u % M)`! -/
theorem normSq_eChar_add_one_le {M u : Nat} (hM : 2 ≤ M) (hu0 : u % M ≠ 0) :
    let d := min (u % M) (M - u % M)
    normSq (eChar M u + 1) ≤ 4 - 4 * (ofNat d * ofNat d) / (ofNat M * ofNat M) := by
  have hMpos : 0 < M := by omega
  have hlt : u % M < M := Nat.mod_lt u hMpos
  have hge1 : 1 ≤ u % M := by omega
  have hpar : normSq (eChar M (u % M) + 1) + normSq (eChar M (u % M) - 1) = 4 := by
    have hns := eChar_normSq M (u % M)
    unfold normSq at hns ⊢
    simp only [add_re, add_im, sub_re, sub_im, one_re, one_im]
    grind
  have hmod : eChar M u = eChar M (u % M) := (eChar_mod hMpos u).symm
  rw [hmod]
  have hlb := normSq_eChar_sub_one_ge hM hge1 hlt
  grind

/-- Exact pair-sum `∑_{j < s} eChar (3^n) ((inv2Pow3 (n - 1))^(j + 1) * ξ)`. -/
noncomputable def pairSum (n s ξ : Nat) : EComplex :=
  sumRangeC s (fun j => eChar (3 ^ n) ((inv2Pow3 (n - 1)) ^ (j + 1) * ξ))

/-- Distance of `u` from `0` modulo `M`. -/
def modDist (M u : Nat) : Nat := min (u % M) (M - u % M)

/-- Clean 4-line piecewise rational upper bound `pairCap n s ξ` on `|pairSum n s ξ|`:
    - `s = 0`: `0`
    - `s = 1`: `1`
    - `s = 2`: `49/25` if `5*d ≥ M`, `511/256` if `16*d ≥ M`, else `2`
    - `s ≥ 3`: `s - 1/8` if `16*d ≥ 7*M`, else `s`
    where `M = 3^n` and `d = modDist M ((inv2Pow3 (n - 1))^s * ξ)`! -/
noncomputable def pairCap (n s ξ : Nat) : EReal :=
  let M := 3 ^ n
  let d := modDist M ((inv2Pow3 (n - 1)) ^ s * ξ)
  if s = 0 then 0
  else if s = 1 then 1
  else if s = 2 then
    if 5 * d ≥ M then ofNat 49 / ofNat 25
    else if 16 * d ≥ M then ofNat 511 / ofNat 256
    else 2
  else
    if 16 * d ≥ 7 * M then ofNat s - 1 / ofNat 8 else ofNat s

theorem pairCap_nonneg (n s ξ : Nat) : 0 ≤ pairCap n s ξ := by
  unfold pairCap
  dsimp only
  split
  · exact le_refl 0
  · split
    · exact le_of_lt zero_lt_one
    · split
      · split
        · exact div_nonneg (ofNat_nonneg 49) (ofNat_nonneg 25)
        · split
          · exact div_nonneg (ofNat_nonneg 511) (ofNat_nonneg 256)
          · exact ofNat_nonneg 2
      · rename_i hs0 hs1 hs2
        split
        · have hs3 : (ofNat 3 : EReal) ≤ ofNat s := ofNat_le_iff.mpr (by omega)
          have h3e : (ofNat 3 : EReal) = 3 := rfl
          rw [h3e] at hs3
          have h18 : (1 : EReal) / ofNat 8 ≤ 1 := by
            rw [div_le_iff (ofNat_pos (by decide : 0 < 8)), EReal.one_mul]
            exact ofNat_le_iff.mpr (by decide)
          grind
        · exact ofNat_nonneg s

theorem pairCap_le_ofNat (n s ξ : Nat) : pairCap n s ξ ≤ ofNat s := by
  unfold pairCap
  dsimp only
  split
  · subst_vars; rw [ofNat_zero]; exact le_refl 0
  · split
    · subst_vars; rw [ofNat_one]; exact le_refl 1
    · split
      · rename_i _ _ hs2
        subst hs2
        have h2e : ofNat 2 = (2 : EReal) := rfl
        split
        · rw [div_le_iff (ofNat_pos (by decide : 0 < 25)), ← ofNat_mul]
          exact ofNat_le_iff.mpr (by decide)
        · split
          · rw [div_le_iff (ofNat_pos (by decide : 0 < 256)), ← ofNat_mul]
            exact ofNat_le_iff.mpr (by decide)
          · rw [h2e]; exact le_refl 2
      · split
        · have h18 : (0 : EReal) ≤ 1 / ofNat 8 := div_nonneg (le_of_lt zero_lt_one) (ofNat_nonneg 8)
          grind
        · exact le_refl _

/-- Key algebraic identity: for `n ≥ 1`, `j ≥ 1`, `c = inv2Pow3 (n - 1)`,
    `normSq (eChar (3^n) (c^j * ξ) + eChar (3^n) (c^(j+1) * ξ)) = normSq (eChar (3^n) (c^(j+1) * ξ) + 1)`. -/
private theorem normSq_consec_pair_eChar {n : Nat} (hn : 1 ≤ n) (j ξ : Nat) :
    let c := inv2Pow3 (n - 1)
    normSq (eChar (3 ^ n) (c ^ j * ξ) + eChar (3 ^ n) (c ^ (j + 1) * ξ)) =
      normSq (eChar (3 ^ n) (c ^ (j + 1) * ξ) + 1) := by
  dsimp only
  let M := 3 ^ n
  have hM : 0 < M := pow3_pos_spf n
  let c := inv2Pow3 (n - 1)
  have hn1 : (n - 1) + 1 = n := by omega
  have h2c : (2 * c) % M = 1 := by
    have h := two_mul_inv2Pow3_mod (n - 1)
    rwa [hn1] at h
  have h2eq : (2 * (c ^ (j + 1) * ξ)) % M = (c ^ j * ξ) % M := by
    have h1 : 2 * (c ^ (j + 1) * ξ) = (2 * c) * (c ^ j * ξ) := by
      rw [Nat.pow_succ c j]; ac_rfl
    rw [h1, Nat.mul_mod (2 * c), h2c, Nat.one_mul, Nat.mod_mod]
  let u := eChar M (c ^ (j + 1) * ξ)
  have hu2 : eChar M (c ^ j * ξ) = u * u := by
    rw [← eChar_mod hM (c ^ j * ξ), ← h2eq, eChar_mod hM,
        show 2 * (c ^ (j + 1) * ξ) = c ^ (j + 1) * ξ + c ^ (j + 1) * ξ by omega, eChar_add]
  have hfac : eChar M (c ^ j * ξ) + eChar M (c ^ (j + 1) * ξ) = u * (u + 1) := by
    rw [hu2]
    change u * u + u = u * (u + 1)
    rw [EComplex.mul_add, EComplex.mul_one]
  change normSq (eChar M (c ^ j * ξ) + eChar M (c ^ (j + 1) * ξ)) = normSq (u + 1)
  rw [hfac, normSq_mul, eChar_normSq, EReal.one_mul]

/-- Rational threshold helper: if `A * d ≥ B * M` (`M ≥ 2, A > 0, B > 0`),
    then `4 - 4 * d^2 / M^2 ≤ 4 - 4 * B^2 / A^2`. -/
private theorem chord_ratio_le {M d A B : Nat} (hM : 2 ≤ M) (hA : 1 ≤ A)
    (hd : A * d ≥ B * M) :
    4 - 4 * (ofNat d * ofNat d) / (ofNat M * ofNat M) ≤
      4 - 4 * (ofNat B * ofNat B) / (ofNat A * ofNat A) := by
  have hMpos : (0 : EReal) < ofNat M * ofNat M := mul_pos (ofNat_pos (by omega)) (ofNat_pos (by omega))
  have hApos : (0 : EReal) < ofNat A * ofNat A := mul_pos (ofNat_pos (by omega)) (ofNat_pos (by omega))
  have hsq : B * B * (M * M) ≤ A * A * (d * d) := by
    have h1 := Nat.mul_le_mul hd hd
    have hL : B * M * (B * M) = B * B * (M * M) := by ac_rfl
    have hR : A * d * (A * d) = A * A * (d * d) := by ac_rfl
    rwa [hL, hR] at h1
  have hsqR : (ofNat B * ofNat B) * (ofNat M * ofNat M) ≤ (ofNat A * ofNat A) * (ofNat d * ofNat d) := by
    rw [← ofNat_mul, ← ofNat_mul, ← ofNat_mul, ← ofNat_mul, ← ofNat_mul, ← ofNat_mul]
    exact ofNat_le_iff.mpr hsq
  have hdiv : (ofNat B * ofNat B) / (ofNat A * ofNat A) ≤ (ofNat d * ofNat d) / (ofNat M * ofNat M) := by
    rw [div_le_iff hApos]
    have hmul := mul_le_mul_of_nonneg_right hsqR (le_of_lt (inv_pos hMpos))
    have hMc := mul_inv_cancel (ne_of_lt hMpos).symm
    have hL : ofNat B * ofNat B * (ofNat M * ofNat M) * inv (ofNat M * ofNat M) = ofNat B * ofNat B := by
      rw [EReal.mul_assoc, hMc, EReal.mul_one]
    have hR : ofNat A * ofNat A * (ofNat d * ofNat d) * inv (ofNat M * ofNat M) =
        (ofNat d * ofNat d) / (ofNat M * ofNat M) * (ofNat A * ofNat A) := by
      rw [div_eq_mul_inv]; grind
    rwa [hL, hR] at hmul
  have h4 := mul_le_mul_of_nonneg_left hdiv (by exact ofNat_nonneg 4 : (0 : EReal) ≤ 4)
  rw [div_eq_mul_inv, div_eq_mul_inv] at h4 ⊢
  grind

/-- **Master Pair-Sum Bound (`normSq_pairSum_le_pairCap_sq`)**:
    For EVERY `n ≥ 1`, `s : Nat`, and `ξ : Nat`:
      `normSq (pairSum n s ξ) ≤ (pairCap n s ξ)^2`! -/
theorem normSq_pairSum_le_pairCap_sq {n : Nat} (hn : 1 ≤ n) (s ξ : Nat) :
    normSq (pairSum n s ξ) ≤ pairCap n s ξ * pairCap n s ξ := by
  let M := 3 ^ n
  have hM2 : 2 ≤ M := by
    have h3 := Nat.pow_le_pow_right (by decide : 1 ≤ 3) hn
    dsimp only [M]; omega
  let c := inv2Pow3 (n - 1)
  let d := modDist M (c ^ s * ξ)
  unfold pairSum pairCap
  dsimp only
  split
  · rename_i hs0; subst hs0
    rw [sumRangeC_zero, normSq_zero, EReal.zero_mul]; exact le_refl 0
  · split
    · rename_i _ hs1; subst hs1
      rw [sumRangeC_succ, sumRangeC_zero, EComplex.zero_add, eChar_normSq, EReal.one_mul]
      exact le_refl 1
    · split
      · rename_i _ _ hs2; subst hs2
        rw [sumRangeC_succ, sumRangeC_succ, sumRangeC_zero, EComplex.zero_add]
        have hpair := normSq_consec_pair_eChar hn 1 ξ
        change normSq (eChar (3 ^ n) (c ^ 1 * ξ) + eChar (3 ^ n) (c ^ 2 * ξ)) ≤ _
        rw [hpair]
        split
        · rename_i h5d
          have h5d' : 5 * d ≥ M := h5d
          have hu0 : (c ^ 2 * ξ) % M ≠ 0 := by
            intro h0; have hd0 : d = 0 := by dsimp only [d, modDist]; rw [h0]; simp
            omega
          have hch := normSq_eChar_add_one_le (M := M) (u := c ^ 2 * ξ) hM2 hu0
          have hcr := chord_ratio_le (M := M) (d := d) (A := 5) (B := 1) hM2 (by decide) (by omega)
          have hnum : 4 - 4 * (ofNat 1 * ofNat 1) / (ofNat 5 * ofNat 5) ≤
              (ofNat 49 / ofNat 25) * (ofNat 49 / ofNat 25) := by
            have h25p : (0 : EReal) < ofNat 25 := ofNat_pos (by decide)
            have h25c := mul_inv_cancel (ne_of_lt h25p).symm
            have h625 : ofNat 25 * ofNat 25 = ofNat 625 := (ofNat_mul 25 25).symm
            have h55 : ofNat 5 * ofNat 5 = ofNat 25 := (ofNat_mul 5 5).symm
            have h4e : (4 : EReal) = ofNat 4 := rfl
            rw [h55]
            have hchk : (4 * ofNat 625 - 4 * ofNat 25) ≤ ofNat 49 * ofNat 49 := by
              rw [h4e, ← ofNat_mul, ← ofNat_mul, ← ofNat_mul]
              have hL : ofNat (4 * 625) - ofNat (4 * 25) = ofNat 2400 := by
                have : ofNat 2400 + ofNat (4 * 25) = ofNat (4 * 625) := by rw [← ofNat_add]
                grind
              rw [hL]; exact ofNat_le_iff.mpr (by decide)
            have hmul := mul_le_mul_of_nonneg_right hchk (inv_nonneg (le_of_lt (mul_pos h25p h25p)))
            rw [inv_mul_rev] at hmul
            rw [div_eq_mul_inv, div_eq_mul_inv]
            have hL' : (4 * ofNat 625 - 4 * ofNat 25) * (inv (ofNat 25) * inv (ofNat 25)) =
                4 - 4 * (ofNat 1 * ofNat 1) * inv (ofNat 25) := by
              rw [← h625, ofNat_one]; grind
            have hR' : ofNat 49 * ofNat 49 * (inv (ofNat 25) * inv (ofNat 25)) =
                ofNat 49 * inv (ofNat 25) * (ofNat 49 * inv (ofNat 25)) := by grind
            rwa [hL', hR'] at hmul
          exact le_trans hch (le_trans hcr hnum)
        · split
          · rename_i _ h16d
            have h16d' : 16 * d ≥ M := h16d
            have hu0 : (c ^ 2 * ξ) % M ≠ 0 := by
              intro h0; have hd0 : d = 0 := by dsimp only [d, modDist]; rw [h0]; simp
              omega
            have hch := normSq_eChar_add_one_le (M := M) (u := c ^ 2 * ξ) hM2 hu0
            have hcr := chord_ratio_le (M := M) (d := d) (A := 16) (B := 1) hM2 (by decide) (by omega)
            have hnum : 4 - 4 * (ofNat 1 * ofNat 1) / (ofNat 16 * ofNat 16) ≤
                (ofNat 511 / ofNat 256) * (ofNat 511 / ofNat 256) := by
              have h256p : (0 : EReal) < ofNat 256 := ofNat_pos (by decide)
              have h256c := mul_inv_cancel (ne_of_lt h256p).symm
              have h1616 : ofNat 16 * ofNat 16 = ofNat 256 := (ofNat_mul 16 16).symm
              have h4e : (4 : EReal) = ofNat 4 := rfl
              rw [h1616]
              have hchk : 4 * (ofNat 256 * ofNat 256) - 4 * ofNat 256 ≤ ofNat 511 * ofNat 511 := by
                rw [h4e, ← ofNat_mul, ← ofNat_mul, ← ofNat_mul, ← ofNat_mul]
                have hL : ofNat (4 * (256 * 256)) - ofNat (4 * 256) = ofNat 261120 := by
                  have : ofNat 261120 + ofNat (4 * 256) = ofNat (4 * (256 * 256)) := by rw [← ofNat_add]
                  grind
                rw [hL]; exact ofNat_le_iff.mpr (by decide)
              have hmul := mul_le_mul_of_nonneg_right hchk (inv_nonneg (le_of_lt (mul_pos h256p h256p)))
              rw [inv_mul_rev] at hmul
              rw [div_eq_mul_inv, div_eq_mul_inv]
              have hL' : (4 * (ofNat 256 * ofNat 256) - 4 * ofNat 256) * (inv (ofNat 256) * inv (ofNat 256)) =
                  4 - 4 * (ofNat 1 * ofNat 1) * inv (ofNat 256) := by
                rw [ofNat_one]; grind
              have hR' : ofNat 511 * ofNat 511 * (inv (ofNat 256) * inv (ofNat 256)) =
                  ofNat 511 * inv (ofNat 256) * (ofNat 511 * inv (ofNat 256)) := by grind
              rwa [hL', hR'] at hmul
            exact le_trans hch (le_trans hcr hnum)
          · have h2 := normSq_add_le_sq (z := eChar M (c ^ 2 * ξ)) (w := (1 : EComplex))
              (le_of_lt zero_lt_one) (le_of_lt zero_lt_one)
              (by rw [eChar_normSq, EReal.one_mul]; exact le_refl 1)
              (by rw [normSq_one, EReal.one_mul]; exact le_refl 1)
            have h11 : (1 : EReal) + 1 = 2 := by grind
            rwa [h11] at h2
      · -- Case `s ≥ 3`
        rename_i hs0 hs1 hs2
        have hs3 : 3 ≤ s := by omega
        split
        · rename_i h16d
          have h16d' : 16 * d ≥ 7 * M := h16d
          have hu0 : (c ^ s * ξ) % M ≠ 0 := by
            intro h0; have hd0 : d = 0 := by dsimp only [d, modDist]; rw [h0]; simp
            omega
          -- Split `sumRangeC s` into `sumRangeC (s - 2)` + last pair `(s - 2, s - 1)`!
          have hs_eq : s = (s - 2) + 2 := by omega
          have hsplit : sumRangeC s (fun j => eChar (3 ^ n) (c ^ (j + 1) * ξ)) =
              sumRangeC (s - 2) (fun j => eChar (3 ^ n) (c ^ (j + 1) * ξ)) +
              (eChar (3 ^ n) (c ^ (s - 1) * ξ) + eChar (3 ^ n) (c ^ s * ξ)) := by
            conv => lhs; arg 1; rw [hs_eq]
            rw [sumRangeC_succ, sumRangeC_succ, EComplex.add_assoc]
            have h1 : s - 2 + 1 = s - 1 := by omega
            have h2 : s - 1 + 1 = s := by omega
            rw [h1, h2]
          rw [hsplit]
          have hpref : normSq (sumRangeC (s - 2) (fun j => eChar (3 ^ n) (c ^ (j + 1) * ξ))) ≤
              ofNat (s - 2) * ofNat (s - 2) := by
            have h := normSq_sumRangeC_le_sq (N := s - 2)
              (z := fun j => eChar (3 ^ n) (c ^ (j + 1) * ξ)) (b := fun _ => (1 : EReal))
              (fun _ _ => le_of_lt zero_lt_one)
              (fun j _ => by rw [eChar_normSq, EReal.one_mul]; exact le_refl 1)
            rwa [sumRangeR_const, EReal.mul_one] at h
          have hlast : normSq (eChar (3 ^ n) (c ^ (s - 1) * ξ) + eChar (3 ^ n) (c ^ s * ξ)) ≤
              (ofNat 15 / ofNat 8) * (ofNat 15 / ofNat 8) := by
            have hpair := normSq_consec_pair_eChar hn (s - 1) ξ
            have hs_sub : (s - 1) + 1 = s := by omega
            rw [hs_sub] at hpair
            rw [hpair]
            have hch := normSq_eChar_add_one_le (M := M) (u := c ^ s * ξ) hM2 hu0
            have hcr := chord_ratio_le (M := M) (d := d) (A := 16) (B := 7) hM2 (by decide) (by omega)
            have hnum : 4 - 4 * (ofNat 7 * ofNat 7) / (ofNat 16 * ofNat 16) ≤
                (ofNat 15 / ofNat 8) * (ofNat 15 / ofNat 8) := by
              have h64p : (0 : EReal) < ofNat 64 := ofNat_pos (by decide)
              have h64c := mul_inv_cancel (ne_of_lt h64p).symm
              have h88 : ofNat 8 * ofNat 8 = ofNat 64 := (ofNat_mul 8 8).symm
              have h1616 : ofNat 16 * ofNat 16 = ofNat 4 * ofNat 64 := by rw [← ofNat_mul, ← ofNat_mul]
              have h4p : (0 : EReal) < ofNat 4 := ofNat_pos (by decide)
              have h4c := mul_inv_cancel (ne_of_lt h4p).symm
              have h4e : ofNat 4 = (4 : EReal) := rfl
              rw [h1616, div_eq_mul_inv, div_eq_mul_inv, inv_mul_rev]
              have hL : 4 - 4 * (ofNat 7 * ofNat 7) * (inv (ofNat 64) * inv (ofNat 4)) =
                  (4 * ofNat 64 - ofNat 7 * ofNat 7) * inv (ofNat 64) := by
                rw [h4e] at h4c; grind
              have hR : ofNat 15 * inv (ofNat 8) * (ofNat 15 * inv (ofNat 8)) =
                  (ofNat 15 * ofNat 15) * inv (ofNat 64) := by
                rw [← h88, inv_mul_rev]; grind
              rw [hL, hR]
              apply mul_le_mul_of_nonneg_right _ (inv_nonneg (le_of_lt h64p))
              rw [← h4e, ← ofNat_mul, ← ofNat_mul, ← ofNat_mul]
              have hL2 : ofNat (4 * 64) - ofNat (7 * 7) = ofNat 207 := by
                have : ofNat 207 + ofNat (7 * 7) = ofNat (4 * 64) := by rw [← ofNat_add]
                grind
              rw [hL2]; exact ofNat_le_iff.mpr (by decide)
            exact le_trans hch (le_trans hcr hnum)
          have hcomb := normSq_add_le_sq (ofNat_nonneg (s - 2)) (div_nonneg (ofNat_nonneg 15) (ofNat_nonneg 8))
            hpref hlast
          have hsum_eq : ofNat (s - 2) + ofNat 15 / ofNat 8 = ofNat s - 1 / ofNat 8 := by
            have hs2_eq : ofNat (s - 2) + ofNat 2 = ofNat s := by rw [← ofNat_add]; congr 1; omega
            have h16 : (ofNat 2 : EReal) = ofNat 16 / ofNat 8 := by
              rw [div_eq_mul_inv]
              have h16e : (ofNat 16 : EReal) = ofNat 2 * ofNat 8 := by rw [← ofNat_mul]
              have h8c := mul_inv_cancel (ne_of_lt (ofNat_pos (by decide : 0 < 8))).symm
              rw [h16e, EReal.mul_assoc, h8c, EReal.mul_one]
            have h151 : ofNat 15 / ofNat 8 + 1 / ofNat 8 = ofNat 16 / ofNat 8 := by
              rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
              have : (ofNat 16 : EReal) = ofNat 15 + 1 := by rw [← ofNat_one, ← ofNat_add]
              rw [this]; grind
            grind
          rwa [hsum_eq] at hcomb
        · have h := normSq_sumRangeC_le_sq (N := s)
            (z := fun j => eChar (3 ^ n) (c ^ (j + 1) * ξ)) (b := fun _ => (1 : EReal))
            (fun _ _ => le_of_lt zero_lt_one)
            (fun j _ => by rw [eChar_normSq, EReal.one_mul]; exact le_refl 1)
          rwa [sumRangeR_const, EReal.mul_one] at h

/-! ### Part 2: Pair-Decoupled Markov Bound `B_pair` / `M_bound` & Truncation Bridge -/

/-- Exact pair-decoupled recursive upper bound on `|fixedShiftFourier (2 * q) r ξ|`! -/
noncomputable def B_pair : Nat → Nat → Nat → EReal
  | 0, r, _ => if r = 0 then 1 else 0
  | q + 1, r, ξ =>
      sumRangeR r (fun s =>
        pairCap (2 * q + 2) s ξ * B_pair q (r - 1 - s) ((inv2Pow3 (2 * q + 1)) ^ (s + 1) * ξ))

theorem B_pair_nonneg (q r ξ : Nat) : 0 ≤ B_pair q r ξ := by
  induction q generalizing r ξ with
  | zero =>
    unfold B_pair; split
    · exact le_of_lt zero_lt_one
    · exact le_refl 0
  | succ q ih =>
    unfold B_pair
    exact sumRangeR_nonneg fun s _ => mul_nonneg (pairCap_nonneg _ _ _) (ih _ _)

theorem B_pair_mod (q r ξ : Nat) : B_pair q r (ξ % 3 ^ (2 * q)) = B_pair q r ξ := by
  induction q generalizing r ξ with
  | zero => rfl
  | succ q ih =>
    unfold B_pair
    apply sumRangeR_congr; intro s _
    have hM : 3 ^ (2 * (q + 1)) = 3 ^ (2 * q + 2) := rfl
    have hdiv : 3 ^ (2 * q) ∣ 3 ^ (2 * q + 2) := ⟨9, by rw [Nat.pow_succ, Nat.pow_succ]; grind⟩
    have hcap : pairCap (2 * q + 2) s (ξ % 3 ^ (2 * (q + 1))) = pairCap (2 * q + 2) s ξ := by
      unfold pairCap modDist
      have hm : ((inv2Pow3 (2 * q + 1)) ^ s * (ξ % 3 ^ (2 * (q + 1)))) % 3 ^ (2 * q + 2) =
          ((inv2Pow3 (2 * q + 1)) ^ s * ξ) % 3 ^ (2 * q + 2) := by
        rw [hM, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      simp only [show 2 * q + 2 - 1 = 2 * q + 1 by omega, hm]
    have hB : B_pair q (r - 1 - s) ((inv2Pow3 (2 * q + 1)) ^ (s + 1) * (ξ % 3 ^ (2 * (q + 1)))) =
        B_pair q (r - 1 - s) ((inv2Pow3 (2 * q + 1)) ^ (s + 1) * ξ) := by
      rw [← ih, ← ih (ξ := (inv2Pow3 (2 * q + 1)) ^ (s + 1) * ξ)]
      congr 1
      rw [Nat.mul_mod, hM, Nat.mod_mod_of_dvd ξ hdiv, ← Nat.mul_mod]
    rw [hcap, hB]

/-- **Exact Soundness**: `normSq (fixedShiftFourier (2 * q) r ξ) ≤ (B_pair q r ξ)^2`! -/
theorem normSq_fixedShiftFourier_le_Bpair_sq (q r ξ : Nat) :
    normSq (fixedShiftFourier (2 * q) r ξ) ≤ B_pair q r ξ * B_pair q r ξ := by
  induction q generalizing r ξ with
  | zero =>
    unfold fixedShiftFourier dft B_pair
    simp only [Nat.mul_zero, Nat.pow_zero, sumRangeC_succ, sumRangeC_zero, EComplex.zero_add,
      Nat.mul_zero, eChar_zero]
    cases r with
    | zero =>
      simp only [↓reduceIte, fixedShiftCount, ofNat_one, EReal.one_mul]
      change normSq (scale 1 1) ≤ 1
      rw [scale_one, normSq_one]; exact le_refl 1
    | succ r =>
      have hne : r + 1 ≠ 0 := by omega
      simp only [hne, ↓reduceIte, fixedShiftCount, ofNat_zero, scale_zero, normSq_zero, EReal.zero_mul]
      exact le_refl 0
  | succ q ih =>
    have heq := fixedShiftFourier_two_step_pair_exact (2 * q) r ξ
    have h2q : 2 * (q + 1) = 2 * q + 2 := by omega
    rw [h2q, heq]
    unfold B_pair
    apply normSq_sumRangeC_le_sq
    · intro s _; exact mul_nonneg (pairCap_nonneg _ _ _) (B_pair_nonneg _ _ _)
    · intro s _
      rw [normSq_mul, normSq_mul, eChar_normSq, EReal.one_mul]
      have h1 : normSq (sumRangeC s (fun j => eChar (3 ^ (2 * q + 2)) ((inv2Pow3 (2 * q + 1)) ^ (j + 1) * ξ))) ≤
          pairCap (2 * q + 2) s ξ * pairCap (2 * q + 2) s ξ :=
        normSq_pairSum_le_pairCap_sq (n := 2 * q + 2) (by omega) s ξ
      have h2 := ih (r - 1 - s) ((inv2Pow3 (2 * q + 1)) ^ (s + 1) * ξ)
      have hm := mul_le_mul h1 h2 (normSq_nonneg _) (mul_nonneg (pairCap_nonneg _ _ _) (pairCap_nonneg _ _ _))
      have hR : pairCap (2 * q + 2) s ξ * pairCap (2 * q + 2) s ξ *
          (B_pair q (r - 1 - s) ((inv2Pow3 (2 * q + 1)) ^ (s + 1) * ξ) *
           B_pair q (r - 1 - s) ((inv2Pow3 (2 * q + 1)) ^ (s + 1) * ξ)) =
          pairCap (2 * q + 2) s ξ * B_pair q (r - 1 - s) ((inv2Pow3 (2 * q + 1)) ^ (s + 1) * ξ) *
          (pairCap (2 * q + 2) s ξ * B_pair q (r - 1 - s) ((inv2Pow3 (2 * q + 1)) ^ (s + 1) * ξ)) := by grind
      rwa [hR] at hm

/-- Finite-truncation pair-decoupled Markov upper bound:
    `M_bound q R ξ := ∑_{r < R} (1/2)^r * B_pair q r ξ`. -/
noncomputable def M_bound (q R ξ : Nat) : EReal :=
  sumRangeR R (fun r => ((1 : EReal) / 2) ^ r * B_pair q r ξ)

theorem M_bound_nonneg (q R ξ : Nat) : 0 ≤ M_bound q R ξ :=
  sumRangeR_nonneg fun r _ => mul_nonneg (pow_nonneg_spf half_nonneg_spf r) (B_pair_nonneg q r ξ)

theorem M_bound_mod (q R ξ : Nat) : M_bound q R (ξ % 3 ^ (2 * q)) = M_bound q R ξ := by
  unfold M_bound
  exact sumRangeR_congr fun r _ => by rw [B_pair_mod]

theorem M_bound_mono_R {q R1 R2 ξ : Nat} (hR : R1 ≤ R2) :
    M_bound q R1 ξ ≤ M_bound q R2 ξ :=
  sumRangeR_mono_len_spf hR fun r _ => mul_nonneg (pow_nonneg_spf half_nonneg_spf r) (B_pair_nonneg q r ξ)

theorem M_bound_zero_le_one (R ξ : Nat) : M_bound 0 R ξ ≤ 1 := by
  cases R with
  | zero => unfold M_bound; rw [sumRangeR_zero]; exact le_of_lt zero_lt_one
  | succ R =>
    unfold M_bound
    rw [show R + 1 = 1 + R by omega, sumRangeR_append_spf, sumRangeR_succ, sumRangeR_zero, EReal.zero_add]
    have h0 : ((1 : EReal) / 2) ^ 0 * B_pair 0 0 ξ = 1 := by
      unfold B_pair; change (1 : EReal) * (if 0 = 0 then 1 else 0) = 1
      simp only [↓reduceIte, EReal.one_mul]
    have hrest : sumRangeR R (fun i => ((1 : EReal) / 2) ^ (1 + i) * B_pair 0 (1 + i) ξ) = 0 := by
      have h0' : ∀ i, i < R → ((1 : EReal) / 2) ^ (1 + i) * B_pair 0 (1 + i) ξ = 0 := fun i _ => by
        unfold B_pair
        have hne : 1 + i ≠ 0 := by omega
        simp only [hne, ↓reduceIte, EReal.mul_zero]
      rw [sumRangeR_congr h0', sumRangeR_zero_fn]
    rw [h0, hrest, EReal.add_zero]; exact le_refl 1

/-- **Exact 1-Pair Markov Step Inequality (`M_bound_step_le`)**:
    For EVERY `q, R, ξ`:
      `M_bound (q + 1) R ξ ≤ ∑_{s < R} (1/2)^(s + 1) * pairCap (2*q + 2) s ξ * M_bound q R (c^(s + 1) * ξ)`
    where `c = inv2Pow3 (2 * q + 1)`! -/
theorem M_bound_step_le (q R ξ : Nat) :
    M_bound (q + 1) R ξ ≤
      sumRangeR R (fun s =>
        ((1 : EReal) / 2) ^ (s + 1) * pairCap (2 * q + 2) s ξ *
          M_bound q R ((inv2Pow3 (2 * q + 1)) ^ (s + 1) * ξ)) := by
  let c := inv2Pow3 (2 * q + 1)
  -- Express `M_bound (q + 1) R ξ` as a double sum over `r < R, s < R` with `if s < r`
  have h1 : M_bound (q + 1) R ξ =
      sumRangeR R (fun r => sumRangeR R (fun s =>
        if s < r then ((1 : EReal) / 2) ^ r * (pairCap (2 * q + 2) s ξ * B_pair q (r - 1 - s) (c ^ (s + 1) * ξ)) else 0)) := by
    unfold M_bound
    apply sumRangeR_congr; intro r hr
    conv => lhs; rhs; unfold B_pair
    rw [← sumRangeR_mul_left]
    have hsp : R = r + (R - r) := by omega
    conv => rhs; arg 1; rw [hsp]
    rw [sumRangeR_append_spf]
    have hL : sumRangeR r (fun s => if s < r then ((1 : EReal) / 2) ^ r *
          (pairCap (2 * q + 2) s ξ * B_pair q (r - 1 - s) (c ^ (s + 1) * ξ)) else 0) =
        sumRangeR r (fun s => ((1 : EReal) / 2) ^ r *
          (pairCap (2 * q + 2) s ξ * B_pair q (r - 1 - s) (c ^ (s + 1) * ξ))) :=
      sumRangeR_congr fun s hs => by simp [hs]
    have hR0 : sumRangeR (R - r) (fun i => if r + i < r then ((1 : EReal) / 2) ^ r *
          (pairCap (2 * q + 2) (r + i) ξ * B_pair q (r - 1 - (r + i)) (c ^ (r + i + 1) * ξ)) else 0) = 0 := by
      have hz : ∀ i, i < R - r → (if r + i < r then ((1 : EReal) / 2) ^ r *
          (pairCap (2 * q + 2) (r + i) ξ * B_pair q (r - 1 - (r + i)) (c ^ (r + i + 1) * ξ)) else 0) = 0 := fun i _ => by
        have : ¬ (r + i < r) := by omega
        simp [this]
      rw [sumRangeR_congr hz, sumRangeR_zero_fn]
    rw [hL, hR0, EReal.add_zero]
  rw [h1, sumRangeR_swap_spf]
  apply sumRangeR_le; intro s hs
  -- Split `r < R` into `r < s + 1` (all zero!) and `r = (s + 1) + r'` (`r' < R - (s + 1)`)
  have hsp : R = (s + 1) + (R - (s + 1)) := by omega
  conv => lhs; arg 1; rw [hsp]
  rw [sumRangeR_append_spf]
  have hZ : sumRangeR (s + 1) (fun r => if s < r then ((1 : EReal) / 2) ^ r *
        (pairCap (2 * q + 2) s ξ * B_pair q (r - 1 - s) (c ^ (s + 1) * ξ)) else 0) = 0 := by
    have hz : ∀ r, r < s + 1 → (if s < r then ((1 : EReal) / 2) ^ r *
        (pairCap (2 * q + 2) s ξ * B_pair q (r - 1 - s) (c ^ (s + 1) * ξ)) else 0) = 0 := fun r hr => by
      have : ¬ (s < r) := by omega
      simp [this]
    rw [sumRangeR_congr hz, sumRangeR_zero_fn]
  rw [hZ, EReal.zero_add]
  have hrew : sumRangeR (R - (s + 1)) (fun r' => if s < s + 1 + r' then ((1 : EReal) / 2) ^ (s + 1 + r') *
        (pairCap (2 * q + 2) s ξ * B_pair q (s + 1 + r' - 1 - s) (c ^ (s + 1) * ξ)) else 0) =
      ((1 : EReal) / 2) ^ (s + 1) * pairCap (2 * q + 2) s ξ * M_bound q (R - (s + 1)) (c ^ (s + 1) * ξ) := by
    unfold M_bound
    rw [← sumRangeR_mul_left]
    apply sumRangeR_congr; intro r' _
    have hlt : s < s + 1 + r' := by omega
    have hsub : s + 1 + r' - 1 - s = r' := by omega
    simp only [hlt, ↓reduceIte, hsub, pow_add_spf]
    grind
  rw [hrew]
  exact mul_le_mul_of_nonneg_left (M_bound_mono_R (by omega))
    (mul_nonneg (pow_nonneg_spf half_nonneg_spf (s + 1)) (pairCap_nonneg _ _ _))

/-- Exact negative-binomial probability bound `∑_{s < R} (1/2)^(s+1) * s ≤ 1`! -/
theorem sumRangeR_pair_prob_le_one (R : Nat) :
    sumRangeR R (fun s => ((1 : EReal) / 2) ^ (s + 1) * ofNat s) ≤ 1 := by
  have h1 : sumRangeR R (fun s => ((1 : EReal) / 2) ^ (s + 1) * ofNat s) ≤
      sumRangeR R (fun a1 => ((1 : EReal) / 2) ^ (a1 + 1) * sumRangeR R (fun a2 => ((1 : EReal) / 2) ^ (a2 + 1))) := by
    have h2 : sumRangeR R (fun s => ((1 : EReal) / 2) ^ (s + 1) * ofNat s) =
        sumRangeR R (fun s => sumRangeR s (fun a1 => ((1 : EReal) / 2) ^ (a1 + 1) * ((1 : EReal) / 2) ^ (s - 1 - a1 + 1))) := by
      apply sumRangeR_congr; intro s _
      have hpt : ∀ a1, a1 < s →
          ((1 : EReal) / 2) ^ (a1 + 1) * ((1 : EReal) / 2) ^ (s - 1 - a1 + 1) = ((1 : EReal) / 2) ^ (s + 1) := fun a1 ha1 => by
        rw [← pow_add_spf]; congr 1; omega
      rw [sumRangeR_congr hpt, sumRangeR_const, EReal.mul_comm]
    rw [h2]
    have hpad : sumRangeR R (fun s => sumRangeR s (fun a1 => ((1 : EReal) / 2) ^ (a1 + 1) * ((1 : EReal) / 2) ^ (s - 1 - a1 + 1))) =
        sumRangeR R (fun s => sumRangeR R (fun a1 => if a1 < s then ((1 : EReal) / 2) ^ (a1 + 1) * ((1 : EReal) / 2) ^ (s - 1 - a1 + 1) else 0)) := by
      apply sumRangeR_congr; intro s hs
      have hsp : R = s + (R - s) := by omega
      conv => rhs; arg 1; rw [hsp]
      rw [sumRangeR_append_spf]
      have hL : sumRangeR s (fun a1 => if a1 < s then ((1 : EReal) / 2) ^ (a1 + 1) * ((1 : EReal) / 2) ^ (s - 1 - a1 + 1) else 0) =
          sumRangeR s (fun a1 => ((1 : EReal) / 2) ^ (a1 + 1) * ((1 : EReal) / 2) ^ (s - 1 - a1 + 1)) :=
        sumRangeR_congr fun a1 ha1 => by simp [ha1]
      have hZ : sumRangeR (R - s) (fun i => if s + i < s then ((1 : EReal) / 2) ^ (s + i + 1) * ((1 : EReal) / 2) ^ (s - 1 - (s + i) + 1) else 0) = 0 := by
        have hz : ∀ i, i < R - s → (if s + i < s then ((1 : EReal) / 2) ^ (s + i + 1) * ((1 : EReal) / 2) ^ (s - 1 - (s + i) + 1) else 0) = 0 := fun i _ => by
          have h : ¬ (s + i < s) := by omega
          simp only [h, ↓reduceIte]
        rw [sumRangeR_congr hz, sumRangeR_zero_fn]
      rw [hL, hZ, EReal.add_zero]
    rw [hpad, sumRangeR_swap_spf]
    apply sumRangeR_le; intro a1 ha1
    have hsp : R = (a1 + 1) + (R - (a1 + 1)) := by omega
    conv => lhs; arg 1; rw [hsp]
    rw [sumRangeR_append_spf]
    have hZ : sumRangeR (a1 + 1) (fun s => if a1 < s then ((1 : EReal) / 2) ^ (a1 + 1) * ((1 : EReal) / 2) ^ (s - 1 - a1 + 1) else 0) = 0 := by
      have hz : ∀ s, s < a1 + 1 → (if a1 < s then ((1 : EReal) / 2) ^ (a1 + 1) * ((1 : EReal) / 2) ^ (s - 1 - a1 + 1) else 0) = 0 := fun s _ => by
        have h : ¬ (a1 < s) := by omega
        simp only [h, ↓reduceIte]
      rw [sumRangeR_congr hz, sumRangeR_zero_fn]
    rw [hZ, EReal.zero_add]
    have hrew : sumRangeR (R - (a1 + 1)) (fun a2 => if a1 < a1 + 1 + a2 then ((1 : EReal) / 2) ^ (a1 + 1) *
          ((1 : EReal) / 2) ^ (a1 + 1 + a2 - 1 - a1 + 1) else 0) =
        ((1 : EReal) / 2) ^ (a1 + 1) * sumRangeR (R - (a1 + 1)) (fun a2 => ((1 : EReal) / 2) ^ (a2 + 1)) := by
      rw [← sumRangeR_mul_left]
      apply sumRangeR_congr; intro a2 _
      have hlt : a1 < a1 + 1 + a2 := by omega
      simp [hlt]
    rw [hrew]
    exact mul_le_mul_of_nonneg_left
      (sumRangeR_mono_len_spf (by omega) fun a2 _ => pow_nonneg_spf half_nonneg_spf (a2 + 1))
      (pow_nonneg_spf half_nonneg_spf (a1 + 1))
  refine le_trans h1 ?_
  rw [sumRangeR_mul_right_spf]
  have hg := sumRangeR_geom_half_le_one R
  have hgnn : 0 ≤ sumRangeR R (fun a => ((1 : EReal) / 2) ^ (a + 1)) :=
    sumRangeR_nonneg fun a _ => pow_nonneg_spf half_nonneg_spf (a + 1)
  have h := mul_le_mul hg hg hgnn (le_of_lt zero_lt_one)
  rwa [EReal.mul_one] at h

/-- Universal trivial bound `M_bound q R ξ ≤ 1` for EVERY `q, R, ξ`! -/
theorem M_bound_le_one (q R ξ : Nat) : M_bound q R ξ ≤ 1 := by
  induction q generalizing ξ with
  | zero => exact M_bound_zero_le_one R ξ
  | succ q ih =>
    refine le_trans (M_bound_step_le q R ξ) ?_
    have hpt : ∀ s, s < R →
        ((1 : EReal) / 2) ^ (s + 1) * pairCap (2 * q + 2) s ξ * M_bound q R ((inv2Pow3 (2 * q + 1)) ^ (s + 1) * ξ) ≤
        ((1 : EReal) / 2) ^ (s + 1) * ofNat s := fun s _ => by
      have h1 : M_bound q R ((inv2Pow3 (2 * q + 1)) ^ (s + 1) * ξ) ≤ 1 := ih _
      have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (pow_nonneg_spf half_nonneg_spf (s + 1)) (pairCap_nonneg (2 * q + 2) s ξ))
      rw [EReal.mul_one] at h2
      exact le_trans h2 (mul_le_mul_of_nonneg_left (pairCap_le_ofNat (2 * q + 2) s ξ) (pow_nonneg_spf half_nonneg_spf (s + 1)))
    exact le_trans (sumRangeR_le hpt) (sumRangeR_pair_prob_le_one R)

/-- **Finite-Truncation Bridge (`normSq_syrFourier_even_le_of_Mbound`)**:
    If `∀ R, M_bound q R ξ ≤ B` (`0 ≤ B`), then `normSq (syrFourier (2 * q) ξ) ≤ B^2`! -/
theorem normSq_syrFourier_even_le_of_Mbound {q ξ : Nat} (hq : 1 ≤ q) {B : EReal}
    (hB : 0 ≤ B) (hM : ∀ R, M_bound q R ξ ≤ B) :
    normSq (syrFourier (2 * q) ξ) ≤ B * B := by
  let n := 2 * q
  have hn : 1 ≤ n := by dsimp only [n]; omega
  -- Show `∀ ε > 0, normSq (syrFourier n ξ) ≤ (B + ε) * (B + ε)`
  have heps : ∀ ε : EReal, 0 < ε → normSq (syrFourier n ξ) ≤ (B + ε) * (B + ε) := by
    intro ε hε
    -- Pick `K` large enough that `2^(n-1) * (3/4)^K ≤ ε`!
    have h34_lt : ((1 : EReal) + (1 : EReal) / 2) / 2 = ofNat 3 / ofNat 4 := by
      have h2e : (2 : EReal) = ofNat 2 := rfl
      have h2p : (0 : EReal) < 2 := ofNat_pos (by decide : 0 < 2)
      have hc2 : (2 : EReal) * inv 2 = 1 := mul_inv_cancel (ne_of_lt h2p).symm
      have h42 : (ofNat 4 : EReal) = 2 * 2 := by rw [h2e, ← ofNat_mul]
      have h3e : (ofNat 3 : EReal) = 2 + 1 := by rw [h2e, ← ofNat_one, ← ofNat_add]
      rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, h42, h3e, inv_mul_rev]; grind
    -- Exists K with `(4/3)^K > 2^(n-1) / ε`!
    obtain ⟨K, hK⟩ : ∃ K : Nat, (2 : EReal) ^ (n - 1) * (ofNat 3 / ofNat 4) ^ K ≤ ε := by
      have hpos_num : 0 < (2 : EReal) ^ (n - 1) := pow_pos_spf (ofNat_pos (by decide : 0 < 2)) (n - 1)
      obtain ⟨N, hN⟩ := exists_nat_gt ((2 : EReal) ^ (n - 1) / ε)
      -- Use `(4/3)^(3*N) ≥ (2)^N ≥ N` (since `(4/3)^3 = 64/27 > 2`!)
      refine ⟨3 * N, ?_⟩
      have h64 : (2 : EReal) ≤ (ofNat 4 / ofNat 3) ^ 3 := by
        have h3p : (0 : EReal) < ofNat 3 := ofNat_pos (by decide)
        rw [div_eq_mul_inv, mul_pow_spf]
        have hinv3 : inv (ofNat 3) ^ 3 = inv (ofNat 27) := by
          have h27 : (ofNat 27 : EReal) = ofNat 3 ^ 3 := by rw [← ofNat_pow_spf 3 3]
          have h1 : (ofNat 3 : EReal) ^ 3 * inv (ofNat 3) ^ 3 = 1 := by
            rw [← mul_pow_spf, mul_inv_cancel (ne_of_lt h3p).symm, one_pow_spf]
          have h27p : (0 : EReal) < ofNat 27 := ofNat_pos (by decide)
          have h27c := mul_inv_cancel (ne_of_lt h27p).symm
          rw [← h27] at h1; grind
        rw [hinv3, ← ofNat_pow_spf 4 3]
        have h27p : (0 : EReal) < ofNat 27 := ofNat_pos (by decide)
        have hle : ofNat 2 * ofNat 27 ≤ ofNat (4 ^ 3) := by rw [← ofNat_mul]; exact ofNat_le_iff.mpr (by decide)
        have hm := mul_le_mul_of_nonneg_right hle (inv_nonneg (le_of_lt h27p))
        rw [EReal.mul_assoc, mul_inv_cancel (ne_of_lt h27p).symm, EReal.mul_one] at hm
        exact hm
      have hpow_ge : ofNat N ≤ (ofNat 4 / ofNat 3) ^ (3 * N) := by
        have h1_all : ∀ k : Nat, k ≤ 2 ^ k := by
          intro k; induction k with
          | zero => decide
          | succ m ihm => have hpos := pow2_pos_spf m; rw [Nat.pow_succ]; omega
        have h1 : N ≤ 2 ^ N := h1_all N
        have h2e : (2 : EReal) = ofNat 2 := rfl
        have h2 : ofNat N ≤ (2 : EReal) ^ N := by rw [h2e, ← ofNat_pow_spf 2 N]; exact ofNat_le_iff.mpr h1
        have h3 : (2 : EReal) ^ N ≤ ((ofNat 4 / ofNat 3) ^ 3) ^ N :=
          pow_mono_spf (ofNat_nonneg 2) h64 N
        rw [← pow_mul_spf] at h3
        exact le_trans h2 h3
      have hlt_pow : (2 : EReal) ^ (n - 1) / ε < (ofNat 4 / ofNat 3) ^ (3 * N) := lt_of_lt_of_le hN hpow_ge
      have hrec : (ofNat 3 / ofNat 4) ^ (3 * N) * (ofNat 4 / ofNat 3) ^ (3 * N) = 1 := by
        rw [← mul_pow_spf]
        have h1 : (ofNat 3 / ofNat 4) * (ofNat 4 / ofNat 3) = 1 := by
          have hc3 := mul_inv_cancel (ne_of_lt (ofNat_pos (by decide : 0 < 3))).symm
          have hc4 := mul_inv_cancel (ne_of_lt (ofNat_pos (by decide : 0 < 4))).symm
          rw [div_eq_mul_inv, div_eq_mul_inv]; grind
        rw [h1, one_pow_spf]
      have hm := mul_le_mul_of_nonneg_right (le_of_lt hlt_pow)
        (mul_nonneg (le_of_lt hε) (pow_nonneg_spf (div_nonneg (ofNat_nonneg 3) (ofNat_nonneg 4)) (3 * N)))
      have hεc := mul_inv_cancel (ne_of_lt hε).symm
      have hL : (2 : EReal) ^ (n - 1) / ε * (ε * (ofNat 3 / ofNat 4) ^ (3 * N)) =
          (2 : EReal) ^ (n - 1) * (ofNat 3 / ofNat 4) ^ (3 * N) := by
        rw [div_eq_mul_inv]; grind
      have hR : (ofNat 4 / ofNat 3) ^ (3 * N) * (ε * (ofNat 3 / ofNat 4) ^ (3 * N)) = ε := by
        have : (ofNat 4 / ofNat 3) ^ (3 * N) * (ε * (ofNat 3 / ofNat 4) ^ (3 * N)) =
            ε * ((ofNat 3 / ofNat 4) ^ (3 * N) * (ofNat 4 / ofNat 3) ^ (3 * N)) := by grind
        rw [this, hrec, EReal.mul_one]
      rwa [hL, hR] at hm
    -- Split `syrFourier n ξ = dft (truncSyrProb n K) + dft (syrProb n - truncSyrProb n K)`!
    let Z1 : EComplex := dft (3 ^ n) (truncSyrProb n K) ξ
    let Z2 : EComplex := dft (3 ^ n) (fun u => syrProb n u - truncSyrProb n K u) ξ
    have hsplit : syrFourier n ξ = Z1 + Z2 := by
      dsimp only [Z1, Z2]
      unfold syrFourier dft
      rw [← sumRangeC_add]
      apply sumRangeC_congr; intro u _
      rw [← add_scale]
      have : truncSyrProb n K u + (syrProb n u - truncSyrProb n K u) = syrProb n u := by grind
      rw [this]
    have hZ1_eq : Z1 = sumRangeC (K + 1) (fun r => scale (((1 : EReal) / 2) ^ r) (fixedShiftFourier n r ξ)) := by
      dsimp only [Z1]; unfold fixedShiftFourier truncSyrProb dft
      have h1 : sumRangeC (3 ^ n) (fun u => scale (sumRangeR (K + 1) (fun r => ((1 : EReal) / 2) ^ r * ofNat (fixedShiftCount n r u)))
            (eChar (3 ^ n) (ξ * u))) =
          sumRangeC (3 ^ n) (fun u => sumRangeC (K + 1) (fun r =>
            scale (((1 : EReal) / 2) ^ r * ofNat (fixedShiftCount n r u)) (eChar (3 ^ n) (ξ * u)))) := by
        apply sumRangeC_congr; intro u _
        induction (K + 1) with
        | zero => rw [sumRangeR_zero, sumRangeC_zero, scale_zero]
        | succ m ihm => rw [sumRangeR_succ, sumRangeC_succ, add_scale, ihm]
      rw [h1, sumRangeC_swap]
      apply sumRangeC_congr; intro r _
      rw [← sumRangeC_scale]
      apply sumRangeC_congr; intro u _
      rw [scale_assoc]
    have hZ1_bd : normSq Z1 ≤ B * B := by
      rw [hZ1_eq]
      have h1 := normSq_sumRangeC_le_sq (N := K + 1)
        (z := fun r => scale (((1 : EReal) / 2) ^ r) (fixedShiftFourier n r ξ))
        (b := fun r => ((1 : EReal) / 2) ^ r * B_pair q r ξ)
        (fun r _ => mul_nonneg (pow_nonneg_spf half_nonneg_spf r) (B_pair_nonneg q r ξ))
        (fun r _ => by
          rw [normSq_scale]
          have h := normSq_fixedShiftFourier_le_Bpair_sq q r ξ
          have hm := mul_le_mul_of_nonneg_left h (mul_nonneg (pow_nonneg_spf half_nonneg_spf r) (pow_nonneg_spf half_nonneg_spf r))
          have hR : ((1 : EReal) / 2) ^ r * ((1 : EReal) / 2) ^ r * (B_pair q r ξ * B_pair q r ξ) =
              (((1 : EReal) / 2) ^ r * B_pair q r ξ) * (((1 : EReal) / 2) ^ r * B_pair q r ξ) := by grind
          rwa [hR] at hm)
      have hMB : sumRangeR (K + 1) (fun r => ((1 : EReal) / 2) ^ r * B_pair q r ξ) ≤ B := hM (K + 1)
      have hMnn : 0 ≤ M_bound q (K + 1) ξ := M_bound_nonneg q (K + 1) ξ
      exact le_trans h1 (mul_le_mul hMB hMB hMnn hB)
    have hZ2_bd : normSq Z2 ≤ ε * ε := by
      dsimp only [Z2]; unfold dft
      have h1 := normSq_sumRangeC_le_sq (N := 3 ^ n)
        (z := fun u => scale (syrProb n u - truncSyrProb n K u) (eChar (3 ^ n) (ξ * u)))
        (b := fun u => syrProb n u - truncSyrProb n K u)
        (fun u hu => by have := truncSyrProb_le_syrProb (n := n) (K := K) hu; grind)
        (fun u _ => by rw [normSq_scale, eChar_normSq, EReal.mul_one]; exact le_refl _)
      have hsum_diff : sumRangeR (3 ^ n) (fun u => syrProb n u - truncSyrProb n K u) =
          1 - sumRangeR (3 ^ n) (truncSyrProb n K) := by
        have hsub : ∀ m (f g : Nat → EReal), sumRangeR m (fun u => f u - g u) = sumRangeR m f - sumRangeR m g := by
          intro m f g; induction m with
          | zero => rw [sumRangeR_zero, sumRangeR_zero, sumRangeR_zero]; grind
          | succ m ihm => rw [sumRangeR_succ, sumRangeR_succ, sumRangeR_succ, ihm]; grind
        rw [hsub, syrProb_sum_one n]
      have hdef := truncSyrProb_total_deficit_le hn K
      rw [h34_lt] at hdef
      have hleε : sumRangeR (3 ^ n) (fun u => syrProb n u - truncSyrProb n K u) ≤ ε := by
        rw [hsum_diff]; exact le_trans hdef hK
      have hnn : 0 ≤ sumRangeR (3 ^ n) (fun u => syrProb n u - truncSyrProb n K u) :=
        sumRangeR_nonneg fun u hu => by have := truncSyrProb_le_syrProb (n := n) (K := K) hu; grind
      exact le_trans h1 (mul_le_mul hleε hleε hnn (le_of_lt hε))
    rw [hsplit]
    exact normSq_add_le_sq hB (le_of_lt hε) hZ1_bd hZ2_bd
  -- Standard `∀ ε > 0, x ≤ (B + ε)^2 → x ≤ B^2`!
  by_cases hle : normSq (syrFourier n ξ) ≤ B * B
  · exact hle
  · exfalso
    have hgt : B * B < normSq (syrFourier n ξ) := EReal.not_le.mp hle
    let δ := normSq (syrFourier n ξ) - B * B
    have hδ : 0 < δ := by dsimp only [δ]; grind
    have h2B1 : 0 < 2 * B + 1 := by grind
    obtain ⟨m, hm_pos, hm_le1, hm_ltδ⟩ : ∃ m : EReal, 0 < m ∧ m ≤ 1 ∧ m < δ := by
      have h2p : (0 : EReal) < 2 := ofNat_pos (by decide : 0 < 2)
      have hc2 : (2 : EReal) * inv 2 = 1 := mul_inv_cancel (ne_of_lt h2p).symm
      have hhalf_lt1 : (1 : EReal) / 2 < 1 := by
        have h12 : (1 : EReal) < 2 := ofNat_lt_iff.mpr (by decide)
        have hm := mul_lt_mul_of_pos_right h12 (inv_pos h2p)
        rw [EReal.one_mul, hc2] at hm
        rw [div_eq_mul_inv, EReal.one_mul]; exact hm
      have hhalf1 : (1 : EReal) / 2 ≤ 1 := le_of_lt hhalf_lt1
      rcases le_total δ 1 with h1 | h1
      · refine ⟨δ / 2, div_pos hδ h2p, ?_, ?_⟩
        · exact le_trans (div_le_div_of_nonneg_right h1 (le_of_lt h2p)) hhalf1
        · have hm := mul_lt_mul_of_pos_left hhalf_lt1 hδ
          have hL : δ * ((1 : EReal) / 2) = δ / 2 := by rw [div_eq_mul_inv, div_eq_mul_inv]; grind
          rw [hL, EReal.mul_one] at hm; exact hm
      · by_cases heq1 : δ = 1
        · exact ⟨(1 : EReal) / 2, half_pos_spf, hhalf1, by rw [heq1]; exact hhalf_lt1⟩
        · have h1lt : 1 < δ := ⟨h1, fun h => heq1 h.symm⟩
          exact ⟨(1 : EReal) / 2, half_pos_spf, hhalf1, lt_of_le_of_lt hhalf1 h1lt⟩
    let ε := inv (2 * B + 1) * m
    have hε_pos : 0 < ε := mul_pos (inv_pos h2B1) hm_pos
    have hε_le1 : ε ≤ 1 := by
      have hinv_le1 : inv (2 * B + 1) ≤ 1 := by
        have h1 : (1 : EReal) ≤ 2 * B + 1 := by grind
        have hm := mul_le_mul_of_nonneg_right h1 (inv_nonneg (le_of_lt h2B1))
        rwa [EReal.one_mul, mul_inv_cancel (ne_of_lt h2B1).symm] at hm
      have h := mul_le_mul hinv_le1 hm_le1 (le_of_lt hm_pos) (le_of_lt zero_lt_one)
      rwa [EReal.mul_one] at h
    have hsq_lt : (B + ε) * (B + ε) < normSq (syrFourier n ξ) := by
      have h1 : (B + ε) * (B + ε) = B * B + ε * (2 * B + ε) := by grind
      have h2 : ε * (2 * B + ε) ≤ ε * (2 * B + 1) := mul_le_mul_of_nonneg_left (by grind) (le_of_lt hε_pos)
      have h3 : ε * (2 * B + 1) = m := by
        dsimp only [ε]
        have hc := mul_inv_cancel (ne_of_lt h2B1).symm
        grind
      rw [h1]
      have h4 : B * B + ε * (2 * B + ε) ≤ B * B + m := by rw [← h3]; grind
      have h5 : B * B + m < B * B + δ := by grind
      have h6 : B * B + δ = normSq (syrFourier n ξ) := by dsimp only [δ]; grind
      rw [← h6]; exact lt_of_le_of_lt h4 h5
    exact absurd (heps ε hε_pos) (EReal.not_le.mpr hsq_lt)

/-! ### Part 3: 15-Line Exact Finite Pascal Stopping-Time Unrolling -/

/-- Exact Pascal half-step (odd parity) unrolling function:
    `H_unroll q R c ξ s := ∑_{a < R} (1/2)^(a + 1) * M_bound (q - 1) R (c^(s + a + 1) * ξ)` (if `q ≥ 1`, else `1`). -/
noncomputable def H_unroll (q R c ξ s : Nat) : EReal :=
  if q = 0 then 1
  else sumRangeR R (fun a => ((1 : EReal) / 2) ^ (a + 1) * M_bound (q - 1) R (c ^ (s + a + 1) * ξ))

/-- Exact Pascal full-step (even parity) unrolling function:
    `G_unroll q R c ξ s := ∑_{a < R} (1/2)^(a + 1) * H_unroll q R c ξ (s + a + 1)` (if `q ≥ 1`, else `1`). -/
noncomputable def G_unroll (q R c ξ s : Nat) : EReal :=
  if q = 0 then 1
  else sumRangeR R (fun a => ((1 : EReal) / 2) ^ (a + 1) * H_unroll q R c ξ (s + a + 1))

/-- Unified parity-indexed Pascal unrolling state `Phi_unroll q R c ξ k s`:
    - `k` even: `G_unroll (q - k / 2) R c ξ s`
    - `k` odd:  `H_unroll (q - k / 2) R c ξ s`! -/
noncomputable def Phi_unroll (q R c ξ k s : Nat) : EReal :=
  if k % 2 = 0 then G_unroll (q - k / 2) R c ξ s else H_unroll (q - k / 2) R c ξ s

theorem H_unroll_nonneg (q R c ξ s : Nat) : 0 ≤ H_unroll q R c ξ s := by
  unfold H_unroll; split
  · exact le_of_lt zero_lt_one
  · exact sumRangeR_nonneg fun a _ => mul_nonneg (pow_nonneg_spf half_nonneg_spf (a + 1)) (M_bound_nonneg _ _ _)

theorem H_unroll_le_one (q R c ξ s : Nat) : H_unroll q R c ξ s ≤ 1 := by
  unfold H_unroll; split
  · exact le_refl 1
  · refine le_trans (sumRangeR_le fun a _ => ?_) (sumRangeR_geom_half_le_one R)
    have h := mul_le_mul_of_nonneg_left (M_bound_le_one (q - 1) R (c ^ (s + a + 1) * ξ))
      (pow_nonneg_spf half_nonneg_spf (a + 1))
    rwa [EReal.mul_one] at h

theorem G_unroll_nonneg (q R c ξ s : Nat) : 0 ≤ G_unroll q R c ξ s := by
  unfold G_unroll; split
  · exact le_of_lt zero_lt_one
  · exact sumRangeR_nonneg fun a _ => mul_nonneg (pow_nonneg_spf half_nonneg_spf (a + 1)) (H_unroll_nonneg _ _ _ _ _)

theorem G_unroll_le_one (q R c ξ s : Nat) : G_unroll q R c ξ s ≤ 1 := by
  unfold G_unroll; split
  · exact le_refl 1
  · refine le_trans (sumRangeR_le fun a _ => ?_) (sumRangeR_geom_half_le_one R)
    have h := mul_le_mul_of_nonneg_left (H_unroll_le_one q R c ξ (s + a + 1))
      (pow_nonneg_spf half_nonneg_spf (a + 1))
    rwa [EReal.mul_one] at h

theorem Phi_unroll_nonneg (q R c ξ k s : Nat) : 0 ≤ Phi_unroll q R c ξ k s := by
  unfold Phi_unroll; split
  · exact G_unroll_nonneg _ _ _ _ _
  · exact H_unroll_nonneg _ _ _ _ _

theorem Phi_unroll_le_one (q R c ξ k s : Nat) : Phi_unroll q R c ξ k s ≤ 1 := by
  unfold Phi_unroll; split
  · exact G_unroll_le_one _ _ _ _ _
  · exact H_unroll_le_one _ _ _ _ _

/-- Key modular compatibility: if `c % 3^(2*m) = inv2Pow3 (2*m - 1)` (automatically true for `c = inv2Pow3 (2*q - 1)`
    when `m ≤ q`!), then `M_bound m R (c^s * ξ) ≤ G_unroll m R c ξ s`! -/
theorem M_bound_le_G_unroll {q m R ξ s : Nat} (hm : m ≤ q) :
    M_bound m R ((inv2Pow3 (2 * q - 1)) ^ s * ξ) ≤ G_unroll m R (inv2Pow3 (2 * q - 1)) ξ s := by
  let c := inv2Pow3 (2 * q - 1)
  cases m with
  | zero =>
    unfold G_unroll; simp only [↓reduceIte]
    exact M_bound_zero_le_one R _
  | succ m =>
    have hc_eq : c % 3 ^ (2 * m + 2) = inv2Pow3 (2 * m + 1) := by
      have hle : 2 * m + 1 ≤ 2 * q - 1 := by omega
      have h := inv2Pow3_mod_smaller hle
      simpa [show 2 * m + 1 + 1 = 2 * m + 2 by omega] using h
    have hstep := M_bound_step_le m R (c ^ s * ξ)
    have hcap_le : sumRangeR R (fun t => ((1 : EReal) / 2) ^ (t + 1) * pairCap (2 * m + 2) t (c ^ s * ξ) *
          M_bound m R ((inv2Pow3 (2 * m + 1)) ^ (t + 1) * (c ^ s * ξ))) ≤
        sumRangeR R (fun t => ((1 : EReal) / 2) ^ (t + 1) * ofNat t * M_bound m R (c ^ (s + t + 1) * ξ)) := by
      apply sumRangeR_le; intro t _
      have hM_eq : M_bound m R ((inv2Pow3 (2 * m + 1)) ^ (t + 1) * (c ^ s * ξ)) =
          M_bound m R (c ^ (s + t + 1) * ξ) := by
        rw [← M_bound_mod, ← M_bound_mod (ξ := c ^ (s + t + 1) * ξ)]
        congr 1
        have hdiv : 3 ^ (2 * m) ∣ 3 ^ (2 * m + 2) := ⟨9, by rw [Nat.pow_succ, Nat.pow_succ]; grind⟩
        have hc2m : (inv2Pow3 (2 * m + 1)) % 3 ^ (2 * m) = c % 3 ^ (2 * m) := by
          rw [← hc_eq, Nat.mod_mod_of_dvd _ hdiv]
        have hpow_mod : ∀ e, ((inv2Pow3 (2 * m + 1)) ^ e) % 3 ^ (2 * m) = (c ^ e) % 3 ^ (2 * m) := fun e => by
          induction e with
          | zero => rfl
          | succ e ihe => rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, ihe, hc2m, ← Nat.mul_mod]
        rw [Nat.mul_mod, hpow_mod (t + 1), ← Nat.mul_mod, ← Nat.mul_assoc, ← Nat.pow_add,
            show t + 1 + s = s + t + 1 by omega]
      rw [hM_eq]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pairCap_le_ofNat _ _ _) (pow_nonneg_spf half_nonneg_spf (t + 1)))
        (M_bound_nonneg _ _ _)
    refine le_trans hstep (le_trans hcap_le ?_)
    -- Rewrite `∑_{t < R} (1/2)^(t+1) * t * M(s + t + 1) ≤ ∑_{a1 < R} (1/2)^(a1+1) * ∑_{a2 < R} (1/2)^(a2+1) * M(s + a1 + 1 + a2 + 1)`
    unfold G_unroll H_unroll
    have hne : m + 1 ≠ 0 := by omega
    simp only [hne, ↓reduceIte, Nat.add_sub_cancel]
    have hdecomp : sumRangeR R (fun t => ((1 : EReal) / 2) ^ (t + 1) * ofNat t * M_bound m R (c ^ (s + t + 1) * ξ)) =
        sumRangeR R (fun t => sumRangeR R (fun a1 =>
          if a1 < t then ((1 : EReal) / 2) ^ (a1 + 1) * (((1 : EReal) / 2) ^ (t - 1 - a1 + 1) * M_bound m R (c ^ (s + t + 1) * ξ)) else 0)) := by
      apply sumRangeR_congr; intro t ht
      have hsp : R = t + (R - t) := by omega
      conv => rhs; arg 1; rw [hsp]
      rw [sumRangeR_append_spf]
      have hL : sumRangeR t (fun a1 => if a1 < t then ((1 : EReal) / 2) ^ (a1 + 1) *
            (((1 : EReal) / 2) ^ (t - 1 - a1 + 1) * M_bound m R (c ^ (s + t + 1) * ξ)) else 0) =
          ((1 : EReal) / 2) ^ (t + 1) * ofNat t * M_bound m R (c ^ (s + t + 1) * ξ) := by
        have hpt : ∀ a1, a1 < t →
            (if a1 < t then ((1 : EReal) / 2) ^ (a1 + 1) *
              (((1 : EReal) / 2) ^ (t - 1 - a1 + 1) * M_bound m R (c ^ (s + t + 1) * ξ)) else 0) =
            ((1 : EReal) / 2) ^ (t + 1) * M_bound m R (c ^ (s + t + 1) * ξ) := fun a1 ha1 => by
          simp only [ha1, ↓reduceIte]
          rw [← EReal.mul_assoc, ← pow_add_spf]
          congr 2; omega
        rw [sumRangeR_congr hpt, sumRangeR_const]; grind
      have hZ : sumRangeR (R - t) (fun i => if t + i < t then ((1 : EReal) / 2) ^ (t + i + 1) *
            (((1 : EReal) / 2) ^ (t - 1 - (t + i) + 1) * M_bound m R (c ^ (s + t + 1) * ξ)) else 0) = 0 := by
        have hz : ∀ i, i < R - t → (if t + i < t then ((1 : EReal) / 2) ^ (t + i + 1) *
            (((1 : EReal) / 2) ^ (t - 1 - (t + i) + 1) * M_bound m R (c ^ (s + t + 1) * ξ)) else 0) = 0 := fun i _ => by
          have h : ¬ (t + i < t) := by omega
          simp only [h, ↓reduceIte]
        rw [sumRangeR_congr hz, sumRangeR_zero_fn]
      rw [hL, hZ, EReal.add_zero]
    rw [hdecomp, sumRangeR_swap_spf]
    apply sumRangeR_le; intro a1 ha1
    have hsp : R = (a1 + 1) + (R - (a1 + 1)) := by omega
    conv => lhs; arg 1; rw [hsp]
    rw [sumRangeR_append_spf]
    have hZ : sumRangeR (a1 + 1) (fun t => if a1 < t then ((1 : EReal) / 2) ^ (a1 + 1) *
          (((1 : EReal) / 2) ^ (t - 1 - a1 + 1) * M_bound m R (c ^ (s + t + 1) * ξ)) else 0) = 0 := by
      have hz : ∀ t, t < a1 + 1 → (if a1 < t then ((1 : EReal) / 2) ^ (a1 + 1) *
          (((1 : EReal) / 2) ^ (t - 1 - a1 + 1) * M_bound m R (c ^ (s + t + 1) * ξ)) else 0) = 0 := fun t _ => by
        have h : ¬ (a1 < t) := by omega
        simp only [h, ↓reduceIte]
      rw [sumRangeR_congr hz, sumRangeR_zero_fn]
    rw [hZ, EReal.zero_add]
    have hrew : sumRangeR (R - (a1 + 1)) (fun a2 => if a1 < a1 + 1 + a2 then ((1 : EReal) / 2) ^ (a1 + 1) *
          (((1 : EReal) / 2) ^ (a1 + 1 + a2 - 1 - a1 + 1) * M_bound m R (c ^ (s + (a1 + 1 + a2) + 1) * ξ)) else 0) =
        ((1 : EReal) / 2) ^ (a1 + 1) * sumRangeR (R - (a1 + 1)) (fun a2 =>
          ((1 : EReal) / 2) ^ (a2 + 1) * M_bound m R (c ^ (s + a1 + 1 + a2 + 1) * ξ)) := by
      rw [← sumRangeR_mul_left]
      apply sumRangeR_congr; intro a2 _
      have hlt : a1 < a1 + 1 + a2 := by omega
      have hsub2 : s + (a1 + 1 + a2) + 1 = s + a1 + 1 + a2 + 1 := by omega
      simp [hlt, hsub2]
    rw [hrew]
    exact mul_le_mul_of_nonneg_left
      (sumRangeR_mono_len_spf (by omega) fun a2 _ => mul_nonneg (pow_nonneg_spf half_nonneg_spf (a2 + 1)) (M_bound_nonneg _ _ _))
      (pow_nonneg_spf half_nonneg_spf (a1 + 1))

/-- **1-Line Pascal Bit-Step Inequality for `Phi_unroll`**:
    `Phi_unroll q R c ξ k s ≤ (1/2) * Phi_unroll q R c ξ k (s + 1) + (1/2) * Phi_unroll q R c ξ (k + 1) (s + 1)`
    for `c = inv2Pow3 (2 * q - 1)`! -/
theorem Phi_unroll_pascal_step (q R ξ k s : Nat) :
    let c := inv2Pow3 (2 * q - 1)
    Phi_unroll q R c ξ k s ≤
      ((1 : EReal) / 2) * Phi_unroll q R c ξ k (s + 1) +
      ((1 : EReal) / 2) * Phi_unroll q R c ξ (k + 1) (s + 1) := by
  let c := inv2Pow3 (2 * q - 1)
  have h12 : ((1 : EReal) / 2) * 1 + ((1 : EReal) / 2) * 1 = 1 := by
    have hc2 : (2 : EReal) * inv 2 = 1 := mul_inv_cancel (ne_of_lt (ofNat_pos (by decide : 0 < 2))).symm
    rw [div_eq_mul_inv]; grind
  -- Generic geometric shift split: `∑_{a < R} (1/2)^(a+1) f(s+a+1) ≤ (1/2) f(s+1) + (1/2) ∑_{a < R} (1/2)^(a+1) f(s+1+a+1)`
  have hshift_geom : ∀ (f : Nat → EReal), (∀ u, 0 ≤ f u) →
      sumRangeR R (fun a => ((1 : EReal) / 2) ^ (a + 1) * f (s + a + 1)) ≤
        ((1 : EReal) / 2) * f (s + 1) +
        ((1 : EReal) / 2) * sumRangeR R (fun a => ((1 : EReal) / 2) ^ (a + 1) * f (s + 1 + a + 1)) := by
    intro f hf
    cases R with
    | zero =>
      simp only [sumRangeR_zero, EReal.mul_zero, EReal.add_zero]
      exact mul_nonneg half_nonneg_spf (hf (s + 1))
    | succ R' =>
      rw [show R' + 1 = 1 + R' by omega, sumRangeR_append_spf, sumRangeR_succ, sumRangeR_zero, EReal.zero_add]
      have h0 : ((1 : EReal) / 2) ^ (0 + 1) * f (s + 0 + 1) = ((1 : EReal) / 2) * f (s + 1) := by
        simp only [Nat.zero_add, Nat.add_zero]; change (1 * ((1 : EReal) / 2)) * f (s + 1) = _; rw [EReal.one_mul]
      have hrest : sumRangeR R' (fun i => ((1 : EReal) / 2) ^ (1 + i + 1) * f (s + (1 + i) + 1)) =
          ((1 : EReal) / 2) * sumRangeR R' (fun i => ((1 : EReal) / 2) ^ (i + 1) * f (s + 1 + i + 1)) := by
        rw [← sumRangeR_mul_left]
        apply sumRangeR_congr; intro i _
        have he1 : 1 + i + 1 = 1 + (i + 1) := by omega
        have he2 : s + (1 + i) + 1 = s + 1 + i + 1 := by omega
        rw [he1, he2, pow_add_spf]
        change (1 * ((1 : EReal) / 2)) * ((1 : EReal) / 2) ^ (i + 1) * f _ = _
        rw [EReal.one_mul, EReal.mul_assoc]
      rw [h0, hrest]
      apply EReal.add_le_add (le_refl _)
      exact mul_le_mul_of_nonneg_left
        (sumRangeR_mono_len_spf (by omega) fun i _ => mul_nonneg (pow_nonneg_spf half_nonneg_spf (i + 1)) (hf _))
        half_nonneg_spf
  unfold Phi_unroll
  by_cases hev : k % 2 = 0
  · have hodd : (k + 1) % 2 ≠ 0 := by omega
    have hdiv : (k + 1) / 2 = k / 2 := by omega
    simp only [hev, hodd, hdiv, ↓reduceIte]
    by_cases hq0 : q - k / 2 = 0
    · unfold G_unroll H_unroll; simp only [hq0, ↓reduceIte]; rw [h12]; exact le_refl 1
    · unfold G_unroll; simp only [hq0, ↓reduceIte]
      have h := hshift_geom (fun u => H_unroll (q - k / 2) R c ξ u) (fun u => H_unroll_nonneg _ _ _ _ u)
      rwa [EReal.add_comm] at h
  · have hev1 : (k + 1) % 2 = 0 := by omega
    have hdiv : (k + 1) / 2 = k / 2 + 1 := by omega
    simp only [hev, hev1, hdiv, ↓reduceIte]
    by_cases hq0 : q - k / 2 = 0
    · have hq0' : q - (k / 2 + 1) = 0 := by omega
      unfold H_unroll G_unroll; simp only [hq0, hq0', ↓reduceIte]; rw [h12]; exact le_refl 1
    · have hsub : q - (k / 2 + 1) = q - k / 2 - 1 := by omega
      rw [hsub]
      unfold H_unroll; simp only [hq0, ↓reduceIte]
      have h := hshift_geom (fun u => M_bound (q - k / 2 - 1) R (c ^ u * ξ)) (fun u => M_bound_nonneg _ _ _)
      have hM_le : M_bound (q - k / 2 - 1) R (c ^ (s + 1) * ξ) ≤ G_unroll (q - k / 2 - 1) R c ξ (s + 1) :=
        M_bound_le_G_unroll (q := q) (by omega)
      have hfin : sumRangeR R (fun a => ((1 : EReal) / 2) ^ (a + 1) * M_bound (q - k / 2 - 1) R (c ^ (s + a + 1) * ξ)) ≤
          ((1 : EReal) / 2) * G_unroll (q - k / 2 - 1) R c ξ (s + 1) +
          ((1 : EReal) / 2) * sumRangeR R (fun a => ((1 : EReal) / 2) ^ (a + 1) * M_bound (q - k / 2 - 1) R (c ^ (s + 1 + a + 1) * ξ)) :=
        le_trans h (EReal.add_le_add (mul_le_mul_of_nonneg_left hM_le half_nonneg_spf) (le_refl _))
      rwa [EReal.add_comm] at hfin

/-- **Exact Finite Pascal Stopping-Time Unrolling Theorem (`M_bound_pascal_unroll`)**:
    For EVERY `q, R, ξ, D : Nat`:
      `M_bound q R ξ ≤ ∑_{k < D + 1} C(D, k) * (1/2)^D * Phi_unroll q R (inv2Pow3 (2*q - 1)) ξ k D`! -/
theorem M_bound_pascal_unroll (q R ξ D : Nat) :
    let c := inv2Pow3 (2 * q - 1)
    M_bound q R ξ ≤
      sumRangeR (D + 1) (fun k =>
        ofNat (binomNat D k) * ((1 : EReal) / 2) ^ D * Phi_unroll q R c ξ k D) := by
  let c := inv2Pow3 (2 * q - 1)
  have hgen : ∀ d k s,
      Phi_unroll q R c ξ k s ≤
        sumRangeR (d + 1) (fun j =>
          ofNat (binomNat d j) * ((1 : EReal) / 2) ^ d * Phi_unroll q R c ξ (k + j) (s + d)) := by
    intro d
    induction d with
    | zero =>
      intro k s
      rw [sumRangeR_succ, sumRangeR_zero, EReal.zero_add, binomNat_zero_right, ofNat_one,
          Nat.add_zero, Nat.add_zero]
      change Phi_unroll q R c ξ k s ≤ 1 * 1 * Phi_unroll q R c ξ k s
      rw [EReal.one_mul, EReal.one_mul]; exact le_refl _
    | succ d ih =>
      intro k s
      have h1 := Phi_unroll_pascal_step q R ξ k s
      have hA := ih k (s + 1)
      have hB := ih (k + 1) (s + 1)
      have hcomb := le_trans h1 (EReal.add_le_add
        (mul_le_mul_of_nonneg_left hA half_nonneg_spf)
        (mul_le_mul_of_nonneg_left hB half_nonneg_spf))
      -- Combine the two `sumRangeR (d + 1)` sums via Pascal's identity `binomNat (d + 1) (j + 1) = binomNat d (j + 1) + binomNat d j`!
      have hS_eq :
          ((1 : EReal) / 2) * sumRangeR (d + 1) (fun j => ofNat (binomNat d j) * ((1 : EReal) / 2) ^ d * Phi_unroll q R c ξ (k + j) (s + 1 + d)) +
          ((1 : EReal) / 2) * sumRangeR (d + 1) (fun j => ofNat (binomNat d j) * ((1 : EReal) / 2) ^ d * Phi_unroll q R c ξ (k + 1 + j) (s + 1 + d)) =
          sumRangeR (d + 2) (fun j => ofNat (binomNat (d + 1) j) * ((1 : EReal) / 2) ^ (d + 1) * Phi_unroll q R c ξ (k + j) (s + (d + 1))) := by
        -- Pad first sum with `0` at `j = d + 1`, pad second sum with `0` at `j = 0`!
        have hpad1 : ((1 : EReal) / 2) * sumRangeR (d + 1) (fun j => ofNat (binomNat d j) * ((1 : EReal) / 2) ^ d * Phi_unroll q R c ξ (k + j) (s + 1 + d)) =
            sumRangeR (d + 2) (fun j => ofNat (binomNat d j) * ((1 : EReal) / 2) ^ (d + 1) * Phi_unroll q R c ξ (k + j) (s + (d + 1))) := by
          rw [sumRangeR_succ (d + 1), binomNat_zero_of_lt (by omega : d < d + 1), ofNat_zero, EReal.zero_mul, EReal.zero_mul, EReal.add_zero]
          rw [← sumRangeR_mul_left]
          apply sumRangeR_congr; intro j _
          have hs_eq : s + 1 + d = s + (d + 1) := by omega
          rw [hs_eq]; change ((1 : EReal) / 2) * (ofNat (binomNat d j) * ((1 : EReal) / 2) ^ d * _) =
              ofNat (binomNat d j) * (((1 : EReal) / 2) ^ d * ((1 : EReal) / 2)) * _
          grind
        have hpad2 : ((1 : EReal) / 2) * sumRangeR (d + 1) (fun j => ofNat (binomNat d j) * ((1 : EReal) / 2) ^ d * Phi_unroll q R c ξ (k + 1 + j) (s + 1 + d)) =
            sumRangeR (d + 2) (fun j => (if j = 0 then 0 else ofNat (binomNat d (j - 1))) * ((1 : EReal) / 2) ^ (d + 1) * Phi_unroll q R c ξ (k + j) (s + (d + 1))) := by
          conv => rhs; rw [show d + 2 = 1 + (d + 1) by omega, sumRangeR_append_spf, sumRangeR_succ, sumRangeR_zero, EReal.zero_add]
          have hz0 : ((if (0 : Nat) = 0 then (0 : EReal) else ofNat (binomNat d (0 - 1))) * ((1 : EReal) / 2) ^ (d + 1) * Phi_unroll q R c ξ (k + 0) (s + (d + 1))) = 0 := by
            simp only [↓reduceIte, EReal.zero_mul]
          rw [hz0, EReal.zero_add, ← sumRangeR_mul_left]
          apply sumRangeR_congr; intro j _
          have hne : 1 + j ≠ 0 := by omega
          have hsub : 1 + j - 1 = j := by omega
          have hk_eq : k + 1 + j = k + (1 + j) := by omega
          have hs_eq : s + 1 + d = s + (d + 1) := by omega
          simp only [hne, ↓reduceIte, hsub, hk_eq, hs_eq]
          change ((1 : EReal) / 2) * (ofNat (binomNat d j) * ((1 : EReal) / 2) ^ d * _) =
              ofNat (binomNat d j) * (((1 : EReal) / 2) ^ d * ((1 : EReal) / 2)) * _
          grind
        rw [hpad1, hpad2, ← sumRangeR_add]
        apply sumRangeR_congr; intro j _
        cases j with
        | zero =>
          have h0 : (if (0 : Nat) = 0 then (0 : EReal) else ofNat (binomNat d (0 - 1))) = 0 := rfl
          rw [h0, EReal.zero_mul, EReal.zero_mul, EReal.add_zero, binomNat_zero_right, binomNat_zero_right]
        | succ j =>
          have hne : j + 1 ≠ 0 := by omega
          simp only [hne, ↓reduceIte, Nat.add_sub_cancel]
          have hpas : binomNat (d + 1) (j + 1) = binomNat d (j + 1) + binomNat d j := rfl
          rw [hpas, ofNat_add]; grind
      rwa [hS_eq] at hcomb
  have hstart : M_bound q R ξ ≤ Phi_unroll q R c ξ 0 0 := by
    unfold Phi_unroll; simp only [Nat.zero_mod, ↓reduceIte, Nat.zero_div, Nat.sub_zero]
    have h := M_bound_le_G_unroll (q := q) (m := q) (R := R) (ξ := ξ) (s := 0) (Nat.le_refl q)
    simpa only [Nat.pow_zero, Nat.one_mul] using h
  have hfin := hgen D 0 0
  simp only [Nat.zero_add] at hfin
  exact le_trans hstart hfin

/-! ### Part 4: Pure-Algebraic LTE 2-Adic Uniformization & Exact Rational Chernoff Bounds -/

/-- Exact 2-adic Lifting-The-Exponent (LTE) for `9`:
    for every `k : Nat`, `9 ^ (2 ^ k) = 1 + 2 ^ (k + 3) * m` with `m` odd! -/
theorem pow9_two_pow_lte (k : Nat) :
    ∃ m : Nat, m % 2 = 1 ∧ 9 ^ (2 ^ k) = 1 + 2 ^ (k + 3) * m := by
  induction k with
  | zero => exact ⟨1, by decide, by decide⟩
  | succ k ih =>
    obtain ⟨m, hm_odd, hm_eq⟩ := ih
    refine ⟨m * (1 + 2 ^ (k + 2) * m), ?_, ?_⟩
    · have h2p : 2 ∣ 2 ^ (k + 2) := ⟨2 ^ (k + 1), by rw [Nat.pow_succ, Nat.mul_comm]⟩
      have h2m : (2 ^ (k + 2) * m) % 2 = 0 := by
        rcases h2p with ⟨q, hq⟩; rw [hq, Nat.mul_assoc]; omega
      rw [Nat.mul_mod, hm_odd, Nat.add_mod, h2m]
    · have hpow : 9 ^ (2 ^ (k + 1)) = (9 ^ (2 ^ k)) * (9 ^ (2 ^ k)) := by
        rw [Nat.pow_succ 2 k, Nat.pow_mul, Nat.pow_two]
      rw [hpow, hm_eq]
      have h2k3 : 2 ^ (k + 3) = 2 * 2 ^ (k + 2) := by rw [Nat.pow_succ, Nat.mul_comm]
      have h2k4 : 2 ^ (k + 1 + 3) = 2 * 2 ^ (k + 3) := by
        rw [show k + 1 + 3 = (k + 3) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      have hexp : (1 + 2 ^ (k + 3) * m) * (1 + 2 ^ (k + 3) * m) =
          1 + (2 * 2 ^ (k + 3)) * m + (2 * 2 ^ (k + 3)) * (2 ^ (k + 2) * (m * m)) := by
        have hsq : 2 ^ (k + 3) * 2 ^ (k + 3) = (2 * 2 ^ (k + 3)) * 2 ^ (k + 2) := by
          conv => lhs; rhs; rw [h2k3]
          ac_rfl
        have h1 : (1 + 2 ^ (k + 3) * m) * (1 + 2 ^ (k + 3) * m) =
            1 + 2 * 2 ^ (k + 3) * m + (2 ^ (k + 3) * 2 ^ (k + 3)) * (m * m) := by grind
        rw [h1, hsq]; ac_rfl
      rw [hexp, ← h2k4]
      have : 1 + 2 ^ (k + 1 + 3) * m + 2 ^ (k + 1 + 3) * (2 ^ (k + 2) * (m * m)) =
          1 + 2 ^ (k + 1 + 3) * (m * (1 + 2 ^ (k + 2) * m)) := by grind
      exact this

/-- Exact order of `9` modulo `2 ^ (k + 3)`: for `0 < d < 2 ^ k`, `9 ^ d % 2 ^ (k + 3) ≠ 1`! -/
theorem pow9_order_exact (k d : Nat) (hd0 : 0 < d) (hd : d < 2 ^ k) :
    9 ^ d % 2 ^ (k + 3) ≠ 1 := by
  -- Write `d = 2 ^ v * r` with `r` odd and `v < k`, then `9 ^ d ≡ 1 + 2 ^ (v + 3) * (odd) (mod 2 ^ (v + 4))`!
  have hfact : ∀ n, 0 < n → ∃ v r, r % 2 = 1 ∧ n = 2 ^ v * r := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn
      by_cases hev : n % 2 = 0
      · obtain ⟨v, r, hr, heq⟩ := ih (n / 2) (by omega) (by omega)
        refine ⟨v + 1, r, hr, ?_⟩
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ v) 2, Nat.mul_assoc, ← heq]; omega
      · exact ⟨0, n, by omega, by simp⟩
  obtain ⟨v, r, hr_odd, hd_eq⟩ := hfact d hd0
  have hv_lt : v < k := by
    by_cases hge : k ≤ v
    · have h1 := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hge
      have hr1 : 1 ≤ r := by omega
      have h2 := Nat.mul_le_mul h1 hr1
      omega
    · omega
  obtain ⟨m, hm_odd, hm_eq⟩ := pow9_two_pow_lte v
  -- Show `(1 + 2^(v+3) * m) ^ r ≡ 1 + r * 2^(v+3) * m (mod 2^(v+4))` by induction on `r`!
  have hpow_r : ∀ t, (1 + 2 ^ (v + 3) * m) ^ t % 2 ^ (v + 4) = (1 + t * (2 ^ (v + 3) * m)) % 2 ^ (v + 4) := by
    intro t; induction t with
    | zero => simp
    | succ t iht =>
      rw [Nat.pow_succ, Nat.mul_mod, iht, ← Nat.mul_mod]
      have hexp : (1 + t * (2 ^ (v + 3) * m)) * (1 + 2 ^ (v + 3) * m) =
          (1 + (t + 1) * (2 ^ (v + 3) * m)) + 2 ^ (v + 4) * (2 ^ (v + 2) * t * m * m) := by
        have hsq : 2 ^ (v + 3) * 2 ^ (v + 3) = 2 ^ (v + 4) * 2 ^ (v + 2) := by
          have h1 : 2 ^ (v + 4) = 2 * 2 ^ (v + 3) := by
            rw [show v + 4 = (v + 3) + 1 by omega, Nat.pow_succ]; omega
          have h2 : 2 ^ (v + 3) = 2 * 2 ^ (v + 2) := by
            rw [show v + 3 = (v + 2) + 1 by omega, Nat.pow_succ]; omega
          grind
        have h1 : (1 + t * (2 ^ (v + 3) * m)) * (1 + 2 ^ (v + 3) * m) =
            1 + (t + 1) * (2 ^ (v + 3) * m) + (2 ^ (v + 3) * 2 ^ (v + 3)) * (t * (m * m)) := by grind
        rw [h1, hsq]; ac_rfl
      rw [hexp, Nat.add_mul_mod_self_left]
  intro hmod1
  have hdiv : 2 ^ (v + 4) ∣ 2 ^ (k + 3) := ⟨2 ^ (k + 3 - (v + 4)), by rw [← Nat.pow_add]; congr 1; omega⟩
  have hmod_small : 9 ^ d % 2 ^ (v + 4) = 1 := by
    have h1 := Nat.mod_mod_of_dvd (9 ^ d) hdiv
    rw [hmod1] at h1
    have hlt1 : 1 < 2 ^ (v + 4) := by have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 1 ≤ v + 4); omega
    rw [Nat.mod_eq_of_lt hlt1] at h1
    exact h1.symm
  rw [hd_eq, Nat.pow_mul, hm_eq, hpow_r r] at hmod_small
  -- Now `(1 + r * 2^(v+3) * m) % 2^(v+4) = 1` contradicts `r * m` odd!
  have hrm_odd : (r * m) % 2 = 1 := by rw [Nat.mul_mod, hr_odd, hm_odd]
  have hrm_eq : r * m = 2 * ((r * m) / 2) + 1 := by omega
  have hrew : 1 + r * (2 ^ (v + 3) * m) = (1 + 2 ^ (v + 3)) + 2 ^ (v + 4) * ((r * m) / 2) := by
    have h1 : r * (2 ^ (v + 3) * m) = 2 ^ (v + 3) * (r * m) := by ac_rfl
    have h2 : 2 ^ (v + 4) = 2 ^ (v + 3) * 2 := by rw [show v + 4 = (v + 3) + 1 by omega, Nat.pow_succ]
    rw [h1, hrm_eq, h2]; grind
  rw [hrew, Nat.add_mul_mod_self_left] at hmod_small
  have hlt2 : 1 + 2 ^ (v + 3) < 2 ^ (v + 4) := by
    have h2 : 2 ^ (v + 4) = 2 ^ (v + 3) + 2 ^ (v + 3) := by
      rw [show v + 4 = (v + 3) + 1 by omega, Nat.pow_succ]; omega
    have hge : 2 ≤ 2 ^ (v + 3) := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 1 ≤ v + 3)
    omega
  rw [Nat.mod_eq_of_lt hlt2] at hmod_small
  have hpos := pow2_pos_spf (v + 3)
  omega

private def findPreAux (h : Nat → Nat) (y : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => if h k = y then k else findPreAux h y k

/-- **Exact Bijection `t ↦ (9 ^ t % 2 ^ (k + 3)) / 8`** on `Fin (2 ^ k)`:
    For EVERY `k : Nat`, as `t` ranges over `0 .. 2^k - 1`, `9 ^ t % 2 ^ (k + 3)` visits EVERY
    element `8 * u + 1` (`u < 2^k`) **EXACTLY ONCE**! -/
theorem sumRangeR_pow9_bij (k : Nat) (f : Nat → EReal) :
    sumRangeR (2 ^ k) (fun t => f (9 ^ t % 2 ^ (k + 3))) =
      sumRangeR (2 ^ k) (fun u => f (8 * u + 1)) := by
  let N := 2 ^ k
  let M := 2 ^ (k + 3)
  have hM : M = 8 * N := by dsimp only [M, N]; rw [Nat.pow_add]; change 2 ^ k * 8 = 8 * 2 ^ k; omega
  have h9mod8 : ∀ t, 9 ^ t % 8 = 1 := fun t => by
    induction t with
    | zero => decide
    | succ t ih => rw [Nat.pow_succ, Nat.mul_mod, ih]
  have h9M8 : ∀ t, (9 ^ t % M) % 8 = 1 := fun t => by
    have hdiv : 8 ∣ M := ⟨N, hM⟩
    rw [Nat.mod_mod_of_dvd _ hdiv, h9mod8 t]
  let g : Nat → Nat := fun t => (9 ^ t % M) / 8
  have hg_lt : ∀ t, t < N → g t < N := fun t _ => by
    change (9 ^ t % M) / 8 < N
    have hlt : 9 ^ t % M < M := Nat.mod_lt (9 ^ t) (pow2_pos_spf (k + 3))
    omega
  have hg_eq : ∀ t, 8 * g t + 1 = 9 ^ t % M := fun t => by
    dsimp only [g]; have h := h9M8 t; omega
  have hg_inj : ∀ t1 t2, t1 < N → t2 < N → g t1 = g t2 → t1 = t2 := fun t1 t2 ht1 ht2 hge => by
    have hmeq : 9 ^ t1 % M = 9 ^ t2 % M := by rw [← hg_eq t1, ← hg_eq t2, hge]
    by_cases hle : t1 ≤ t2
    · by_cases heq : t1 = t2
      · exact heq
      · exfalso
        have hd0 : 0 < t2 - t1 := by omega
        have hd_lt : t2 - t1 < N := by omega
        have hfac : 9 ^ t2 = 9 ^ t1 * 9 ^ (t2 - t1) := by rw [← Nat.pow_add]; congr 1; omega
        -- Cancel `9 ^ t1` (odd, invertible mod `M`!) via Euler/LTE: `9 ^ (2^k) ≡ 1 (mod M)`!
        obtain ⟨m0, _, hm0⟩ := pow9_two_pow_lte k
        have h9N : 9 ^ N % M = 1 := by
          dsimp only [N, M]; rw [hm0, Nat.add_mul_mod_self_left]
          have h1 : 1 < 2 ^ (k + 3) := by have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 1 ≤ k + 3); omega
          exact Nat.mod_eq_of_lt h1
        have h9inv : (9 ^ (N - t1) * 9 ^ t1) % M = 1 := by
          rw [← Nat.pow_add, show N - t1 + t1 = N by omega, h9N]
        have hcancel : 9 ^ (t2 - t1) % M = 1 := by
          have h1 : (9 ^ (N - t1) * 9 ^ t2) % M = (9 ^ (N - t1) * 9 ^ t1) % M := by
            rw [Nat.mul_mod, ← hmeq, ← Nat.mul_mod]
          rw [h9inv, hfac, ← Nat.mul_assoc, Nat.mul_mod (9 ^ (N - t1) * 9 ^ t1), h9inv, Nat.one_mul, Nat.mod_mod] at h1
          exact h1
        exact pow9_order_exact k (t2 - t1) hd0 hd_lt hcancel
    · exfalso
      have hd0 : 0 < t1 - t2 := by omega
      have hd_lt : t1 - t2 < N := by omega
      have hfac : 9 ^ t1 = 9 ^ t2 * 9 ^ (t1 - t2) := by rw [← Nat.pow_add]; congr 1; omega
      obtain ⟨m0, _, hm0⟩ := pow9_two_pow_lte k
      have h9N : 9 ^ N % M = 1 := by
        dsimp only [N, M]; rw [hm0, Nat.add_mul_mod_self_left]
        have h1 : 1 < 2 ^ (k + 3) := by have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 1 ≤ k + 3); omega
        exact Nat.mod_eq_of_lt h1
      have h9inv : (9 ^ (N - t2) * 9 ^ t2) % M = 1 := by
        rw [← Nat.pow_add, show N - t2 + t2 = N by omega, h9N]
      have hcancel : 9 ^ (t1 - t2) % M = 1 := by
        have h1 : (9 ^ (N - t2) * 9 ^ t1) % M = (9 ^ (N - t2) * 9 ^ t2) % M := by
          rw [Nat.mul_mod, hmeq, ← Nat.mul_mod]
        rw [h9inv, hfac, ← Nat.mul_assoc, Nat.mul_mod (9 ^ (N - t2) * 9 ^ t2), h9inv, Nat.one_mul, Nat.mod_mod] at h1
        exact h1
      exact pow9_order_exact k (t1 - t2) hd0 hd_lt hcancel
  -- Finite pigeonhole: any injective `g : Fin N → Fin N` is bijective!
  have hbij_fin : ∀ (n : Nat) (h : Nat → Nat) (F : Nat → EReal),
      (∀ i, i < n → h i < n) →
      (∀ i j, i < n → j < n → h i = h j → i = j) →
      sumRangeR n (fun i => F (h i)) = sumRangeR n F := by
    intro n h F hlt hinj
    -- Build explicit count: for each `y < n`, `∃! x < n, h x = y` (by strong induction on `n`!)
    have hsurj : ∀ (m : Nat) (hh : Nat → Nat),
        (∀ i, i < m → hh i < m) →
        (∀ i j, i < m → j < m → hh i = hh j → i = j) →
        ∀ y, y < m → ∃ x, x < m ∧ hh x = y := by
      intro m; induction m with
      | zero => intro _ _ _ y hy; omega
      | succ m ihm =>
        intro hh hltm hinjm y hy
        -- Check if `∃ i < m + 1, hh i = m` (if not, `hh` maps `m + 1` elements injectively into `m`, contradiction!)
        have hex_val : ∀ (a b : Nat) (f0 : Nat → Nat),
            (∀ i, i < a → f0 i < b) →
            (∀ i j, i < a → j < a → f0 i = f0 j → i = j) → a ≤ b := by
          intro a; induction a with
          | zero => intro _ _ _ _; exact Nat.zero_le _
          | succ a iha =>
            intro b f0 hfb hinj0
            cases b with
            | zero => have := hfb 0 (by omega); omega
            | succ b =>
              -- Swap `f0 a` with `b` in codomain so `0..a-1` map into `0..b-1`!
              let f1 : Nat → Nat := fun i => if f0 i = b then f0 a else f0 i
              have hf1_lt : ∀ i, i < a → f1 i < b := fun i hi => by
                dsimp only [f1]
                by_cases hEq : f0 i = b
                · simp only [hEq, ↓reduceIte]
                  have hne : f0 a ≠ b := fun ha => by
                    have := hinj0 i a (by omega) (by omega) (by rw [hEq, ha]); omega
                  have hfa := hfb a (by omega); omega
                · simp only [hEq, ↓reduceIte]; have hfi := hfb i (by omega); omega
              have hf1_inj : ∀ i j, i < a → j < a → f1 i = f1 j → i = j := fun i j hi hj heq => by
                dsimp only [f1] at heq
                by_cases hiB : f0 i = b <;> by_cases hjB : f0 j = b
                · exact hinj0 i j (by omega) (by omega) (by rw [hiB, hjB])
                · simp only [hiB, hjB, ↓reduceIte] at heq
                  have := hinj0 a j (by omega) (by omega) heq; omega
                · simp only [hiB, hjB, ↓reduceIte] at heq
                  have := hinj0 i a (by omega) (by omega) heq; omega
                · simp only [hiB, hjB, ↓reduceIte] at heq
                  exact hinj0 i j (by omega) (by omega) heq
              have := iha b f1 hf1_lt hf1_inj; omega
        -- Check whether `y` is in image of `hh`!
        by_cases hhit : ∃ x, x < m + 1 ∧ hh x = y
        · exact hhit
        · exfalso
          -- If `y` is NOT hit, compress codomain `[0, m+1) \ {y}` into `[0, m)`!
          let f0 : Nat → Nat := fun i => if hh i < y then hh i else hh i - 1
          have hf0_lt : ∀ i, i < m + 1 → f0 i < m := fun i hi => by
            dsimp only [f0]
            have hne : hh i ≠ y := fun h => hhit ⟨i, hi, h⟩
            have hlt' := hltm i hi
            split <;> omega
          have hf0_inj : ∀ i j, i < m + 1 → j < m + 1 → f0 i = f0 j → i = j := fun i j hi hj heq => by
            dsimp only [f0] at heq
            have hnei : hh i ≠ y := fun h => hhit ⟨i, hi, h⟩
            have hnej : hh j ≠ y := fun h => hhit ⟨j, hj, h⟩
            by_cases h1 : hh i < y <;> by_cases h2 : hh j < y
            · simp only [h1, h2, ↓reduceIte] at heq; exact hinjm i j hi hj heq
            · simp only [h1, h2, ↓reduceIte] at heq; omega
            · simp only [h1, h2, ↓reduceIte] at heq; omega
            · simp only [h1, h2, ↓reduceIte] at heq; exact hinjm i j hi hj (by omega)
          have := hex_val (m + 1) m f0 hf0_lt hf0_inj; omega
    -- Construct computable inverse via bounded search `findPreAux`!
    have hfind : ∀ y, y < n → findPreAux h y n < n ∧ h (findPreAux h y n) = y := by
      intro y hy
      obtain ⟨x, hx, hxy⟩ := hsurj n h hlt hinj y hy
      have haux : ∀ k, (∃ z, z < k ∧ h z = y) → findPreAux h y k < k ∧ h (findPreAux h y k) = y := by
        intro k; induction k with
        | zero => intro ⟨z, hz, _⟩; omega
        | succ k ihk =>
          intro ⟨z, hz, hzy⟩
          unfold findPreAux
          by_cases hk : h k = y
          · simp only [hk, ↓reduceIte]; exact ⟨by omega, trivial⟩
          · simp only [hk, ↓reduceIte]
            have hzk : z < k := by
              by_cases hzeq : z = k
              · subst hzeq; exact absurd hzy hk
              · omega
            obtain ⟨h1, h2⟩ := ihk ⟨z, hzk, hzy⟩
            exact ⟨by omega, h2⟩
      exact haux n ⟨x, hx, hxy⟩
    exact ElemTrig.sumRangeR_bij n h (fun y => findPreAux h y n) F hlt
      (fun y hy => (hfind y hy).1)
      (fun i hi => hinj _ i (hfind (h i) (hlt i hi)).1 hi (hfind (h i) (hlt i hi)).2)
      (fun y hy => (hfind y hy).2)
  have h1 : sumRangeR N (fun t => f (9 ^ t % M)) = sumRangeR N (fun t => f (8 * g t + 1)) :=
    sumRangeR_congr fun t _ => by rw [hg_eq t]
  rw [h1]
  exact hbij_fin N g (fun u => f (8 * u + 1)) hg_lt hg_inj

/-- **Exact Linear Coset Bijection**: multiplying by an odd `base` permutes `u < 2^k` via
    `(base * (8 * u + 1)) % 2^(k + 3)` = `(8 * v + base % 8) % 2^(k + 3)`!
    More generally: for ANY odd `a` and ANY `m : Nat`, `u ↦ (a * u + b) % 2^m` is a bijection on `Fin (2^m)`! -/
theorem sumRangeR_affine_odd_pow2_bij {a : Nat} (ha : a % 2 = 1) (b m : Nat) (f : Nat → EReal) :
    sumRangeR (2 ^ m) (fun u => f ((a * u + b) % 2 ^ m)) = sumRangeR (2 ^ m) f := by
  let M := 2 ^ m
  have hM : 0 < M := pow2_pos_spf m
  -- Existence of modular inverse of odd `a` mod `2^m` (by induction on `m`!)
  have hex_inv : ∀ k, ∃ inva, (a * inva) % 2 ^ k = 1 % 2 ^ k := by
    intro k; induction k with
    | zero => exact ⟨1, by rw [Nat.pow_zero, Nat.mul_one, Nat.mod_one, Nat.mod_one]⟩
    | succ k ih =>
      obtain ⟨x, hx⟩ := ih
      -- Hensel lift: if `a * x ≡ 1 (mod 2^k)`, then `a * (x * (2 - a * x)) ≡ 1 (mod 2^(k+1))`!
      -- Pure Nat version: either `(a * x) % 2^(k+1) = 1`, or `(a * (x + 2^k)) % 2^(k+1) = 1`!
      have h2k : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
      have hlt : (a * x) % 2 ^ (k + 1) < 2 ^ (k + 1) := Nat.mod_lt _ (pow2_pos_spf (k + 1))
      have hmodk : ((a * x) % 2 ^ (k + 1)) % 2 ^ k = 1 % 2 ^ k := by
        have hdiv : 2 ^ k ∣ 2 ^ (k + 1) := ⟨2, Nat.pow_succ 2 k⟩
        rw [Nat.mod_mod_of_dvd _ hdiv, hx]
      by_cases hk0 : k = 0
      · subst hk0; exact ⟨1, by rw [Nat.mul_one]; exact ha⟩
      · have h1lt : 1 < 2 ^ k := by have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 1 ≤ k); omega
        have h1lt' : 1 < 2 ^ (k + 1) := by omega
        rw [Nat.mod_eq_of_lt h1lt] at hmodk
        rw [Nat.mod_eq_of_lt h1lt']
        -- `(a * x) % 2^(k+1)` is either `1` or `1 + 2^k`!
        have hcases : (a * x) % 2 ^ (k + 1) = 1 ∨ (a * x) % 2 ^ (k + 1) = 1 + 2 ^ k := by
          have hdiv := Nat.div_add_mod ((a * x) % 2 ^ (k + 1)) (2 ^ k)
          rw [hmodk] at hdiv
          let qv := ((a * x) % 2 ^ (k + 1)) / 2 ^ k
          have hq_lt : qv < 2 := by
            by_cases hge : 2 ≤ qv
            · have hm := Nat.mul_le_mul_left (2 ^ k) hge
              change 2 ^ k * 2 ≤ 2 ^ k * (((a * x) % 2 ^ (k + 1)) / 2 ^ k) at hm
              omega
            · omega
          have hq : ((a * x) % 2 ^ (k + 1)) / 2 ^ k = 0 ∨ ((a * x) % 2 ^ (k + 1)) / 2 ^ k = 1 := by
            have hgen : ∀ n : Nat, n < 2 → n = 0 ∨ n = 1 := fun n hn => by omega
            exact hgen _ hq_lt
          rcases hq with h0 | h1
          · rw [h0, Nat.mul_zero, Nat.zero_add] at hdiv; left; exact hdiv.symm
          · rw [h1, Nat.mul_one] at hdiv; right; omega
        rcases hcases with h1 | h2
        · exact ⟨x, h1⟩
        · refine ⟨x + 2 ^ k, ?_⟩
          rw [Nat.mul_add, Nat.add_mod, h2]
          have ha2 : a = 2 * (a / 2) + 1 := by omega
          have h2a : (a * 2 ^ k) % 2 ^ (k + 1) = 2 ^ k := by
            rw [ha2, Nat.add_mul, Nat.one_mul,
                show 2 * (a / 2) * 2 ^ k = 2 ^ (k + 1) * (a / 2) by rw [Nat.pow_succ]; ac_rfl,
                Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 2 ^ k < 2 ^ (k + 1))]
          rw [h2a, show 1 + 2 ^ k + 2 ^ k = 1 + 2 ^ (k + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt h1lt']
  obtain ⟨inva, hinva⟩ := hex_inv m
  let g : Nat → Nat := fun u => (a * u + b) % M
  let ginv : Nat → Nat := fun v => (inva * (v + M - b % M)) % M
  have hrg : ∀ u, u < M → g u < M := fun u _ => Nat.mod_lt _ hM
  have hrgi : ∀ v, v < M → ginv v < M := fun v _ => Nat.mod_lt _ hM
  have hgi1 : ∀ u, u < M → ginv (g u) = u := fun u hu => by
    dsimp only [g, ginv]
    have hsub : ((a * u + b) % M + M - b % M) % M = (a * u) % M := by
      have h1 : (a * u + b) % M + M = ((a * u + b) % M + M - b % M) + b % M := by
        have := Nat.mod_lt b hM; omega
      have h2 : (((a * u + b) % M + M - b % M) + b % M) % M = (a * u + b) % M := by
        rw [← h1, Nat.add_mod_right, Nat.mod_mod]
      -- Cancel `b % M` mod `M`!
      have hb_lt : b % M < M := Nat.mod_lt b hM
      have h3 : (((a * u + b) % M + M - b % M) % M + b % M) % M = ((a * u) % M + b % M) % M := by
        rw [Nat.mod_add_mod, h2, Nat.add_mod]
      have hltA := Nat.mod_lt ((a * u + b) % M + M - b % M) hM
      have hltB := Nat.mod_lt (a * u) hM
      -- Two numbers `< M` with `(A + c) % M = (B + c) % M` (`c < M`) are equal!
      have hA_cases : (((a * u + b) % M + M - b % M) % M + b % M) % M =
          if ((a * u + b) % M + M - b % M) % M + b % M < M then ((a * u + b) % M + M - b % M) % M + b % M
          else ((a * u + b) % M + M - b % M) % M + b % M - M := by
        split
        · rename_i hlt; exact Nat.mod_eq_of_lt hlt
        · rename_i hge
          have h1' : ((a * u + b) % M + M - b % M) % M + b % M =
              (((a * u + b) % M + M - b % M) % M + b % M - M) + M := by omega
          conv => lhs; rw [h1', Nat.add_mod_right]
          exact Nat.mod_eq_of_lt (by omega)
      have hB_cases : ((a * u) % M + b % M) % M =
          if (a * u) % M + b % M < M then (a * u) % M + b % M
          else (a * u) % M + b % M - M := by
        split
        · rename_i hlt; exact Nat.mod_eq_of_lt hlt
        · rename_i hge
          have h1' : (a * u) % M + b % M = ((a * u) % M + b % M - M) + M := by omega
          conv => lhs; rw [h1', Nat.add_mod_right]
          exact Nat.mod_eq_of_lt (by omega)
      rw [hA_cases, hB_cases] at h3
      split at h3 <;> split at h3 <;> omega
    rw [Nat.mul_mod, hsub, ← Nat.mul_mod, ← Nat.mul_assoc, Nat.mul_comm inva a,
        Nat.mul_mod (a * inva), hinva, ← Nat.mul_mod, Nat.one_mul, Nat.mod_eq_of_lt hu]
  have hgi2 : ∀ v, v < M → g (ginv v) = v := fun v hv => by
    dsimp only [g, ginv]
    rw [Nat.add_mod, Nat.mul_mod a, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc,
        Nat.mul_mod (a * inva), hinva, ← Nat.mul_mod, Nat.one_mul,
        ← Nat.add_mod, show v + M - b % M + b = (v + (b - b % M)) + M by have := Nat.mod_lt b hM; have := Nat.mod_le b M; omega,
        Nat.add_mod_right]
    have hbm : (b - b % M) % M = 0 := by
      have hdiv := Nat.div_add_mod b M
      have : b - b % M = M * (b / M) := by omega
      rw [this, Nat.mul_mod_right]
    rw [Nat.add_mod, hbm, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hv]
  exact ElemTrig.sumRangeR_bij M g ginv f hrg hrgi hgi1 hgi2

/-- **Exact Uniform Top-3-Bit Disjoint-Window Expectation (`top3_windows_exact_uniform`)**:
    Fix `L ≥ 3`, odd `base`, and `M` disjoint 3-bit windows specified by `j_i : Nat` and `B_i : Nat`
    (`i < M`) satisfying:
    - `4 ≤ B_0` (so bits `B_0 - 1 ≥ 3` lie strictly above the fixed mod-8 bits `0, 1, 2`!),
    - `B_i + 3 ≤ B_{i + 1}` (strictly disjoint 3-bit windows!),
    - `B_{M - 1} + 2 ≤ L` (all windows fit inside `2^L`!),
    and ANY per-window nonnegative weights `w : Nat → Nat → EReal` depending ONLY on the 3-bit value
    `top3_i(u) = ((9^(j_i) * base * (8 * u + 1)) % 2^(B_i + 2)) / 2^(B_i - 1) ∈ {0..7}`!
    Then the exact average over `u < 2^(L - 3)` factors **EXACTLY** as the product of the 8-element averages:
      `∑_{u < 2^(L - 3)} ∏_{i < M} w i (top3_i u) = 2^(L - 3 - 3*M) * ∏_{i < M} (∑_{d < 8} w i d)`! -/
noncomputable def prodRangeR : Nat → (Nat → EReal) → EReal
  | 0, _ => 1
  | n + 1, f => prodRangeR n f * f n

theorem prodRangeR_nonneg {n : Nat} {f : Nat → EReal} (hf : ∀ i, i < n → 0 ≤ f i) :
    0 ≤ prodRangeR n f := by
  induction n with
  | zero => exact le_of_lt zero_lt_one
  | succ k ih => exact mul_nonneg (ih fun i hi => hf i (by omega)) (hf k (by omega))

theorem prodRangeR_congr {n : Nat} {f g : Nat → EReal} (h : ∀ i, i < n → f i = g i) :
    prodRangeR n f = prodRangeR n g := by
  induction n with
  | zero => rfl
  | succ k ih => rw [prodRangeR, prodRangeR, ih (fun i hi => h i (by omega)), h k (by omega)]

theorem prodRangeR_const (n : Nat) (c : EReal) : prodRangeR n (fun _ => c) = c ^ n := by
  induction n with
  | zero => rfl
  | succ k ih => rw [prodRangeR, ih]; rfl

theorem prodRangeR_le {n : Nat} {f g : Nat → EReal}
    (hf : ∀ i, i < n → 0 ≤ f i) (hle : ∀ i, i < n → f i ≤ g i) :
    prodRangeR n f ≤ prodRangeR n g := by
  induction n with
  | zero => exact le_refl 1
  | succ k ih =>
    rw [prodRangeR, prodRangeR]
    exact mul_le_mul (ih (fun i hi => hf i (by omega)) (fun i hi => hle i (by omega)))
      (hle k (by omega)) (hf k (by omega)) (le_trans (prodRangeR_nonneg fun i hi => hf i (by omega))
        (ih (fun i hi => hf i (by omega)) (fun i hi => hle i (by omega))))

/-- Exact 3-bit window extraction: `top3At a B x := ((a * x) % 2^(B + 2)) / 2^(B - 1)`. -/
def top3At (a B x : Nat) : Nat := ((a * x) % 2 ^ (B + 2)) / 2 ^ (B - 1)

theorem top3_windows_exact_uniform
    {L M base : Nat} (hbase : base % 2 = 1)
    (j B : Nat → Nat)
    (hB0 : ∀ i, i < M → 4 ≤ B i)
    (hBstep : ∀ i, i + 1 < M → B i + 3 ≤ B (i + 1))
    (hBL : ∀ i, i < M → B i + 2 ≤ L)
    (w : Nat → Nat → EReal) :
    sumRangeR (2 ^ (L - 3)) (fun u =>
      prodRangeR M (fun i => w i (top3At (9 ^ j i * base) (B i) (8 * u + 1)))) =
      ofNat (2 ^ (L - 3 - 3 * M)) * prodRangeR M (fun i => sumRangeR 8 (w i)) := by
  -- Helper: split `sumRangeR (a * b)` into double sum `∑_{q < a} ∑_{r < b} f (r + b * q)`
  have hsplit_mul : ∀ (a b : Nat) (f : Nat → EReal),
      sumRangeR (a * b) f = sumRangeR b (fun r => sumRangeR a (fun q => f (r + b * q))) := by
    intro a b f
    induction a with
    | zero =>
      rw [Nat.zero_mul, sumRangeR_zero]
      symm; rw [sumRangeR_congr (fun _ _ => sumRangeR_zero _), sumRangeR_zero_fn]
    | succ a iha =>
      rw [Nat.succ_mul, sumRangeR_append_spf, iha]
      have hR : sumRangeR b (fun r => sumRangeR (a + 1) (fun q => f (r + b * q))) =
          sumRangeR b (fun r => sumRangeR a (fun q => f (r + b * q))) +
          sumRangeR b (fun r => f (r + b * a)) := by
        rw [← sumRangeR_add]
        apply sumRangeR_congr; intro r _
        rw [sumRangeR_succ]
      rw [hR]
      congr 1
      apply sumRangeR_congr; intro r _
      congr 1; ac_rfl
  -- Helper: `9 ^ e * base` is odd
  have hodd_a : ∀ e, (9 ^ e * base) % 2 = 1 := fun e => by
    have h9 : 9 ^ e % 2 = 1 := by
      induction e with
      | zero => decide
      | succ e ihe => rw [Nat.pow_succ, Nat.mul_mod, ihe]
    rw [Nat.mul_mod, h9, hbase]
  -- Strong induction on `M` (peeling off the TOPMOST window `M - 1`, which lives in bits `[B(M-1)-1 .. B(M-1)+1]`!)
  induction M generalizing L with
  | zero =>
    simp only [prodRangeR, Nat.mul_zero, Nat.sub_zero, sumRangeR_const, EReal.mul_one]
  | succ m ihm =>
    have hBm_ge : 4 ≤ B m := hB0 m (by omega)
    have hBm_le : B m + 2 ≤ L := hBL m (by omega)
    have hL3 : 3 ≤ L := by omega
    -- First peel off the unused top bits above `B m + 2` (from `2^(L - 3)` down to `2^(B m - 1)`)!
    -- Wait: `8 * (r + 2^(B m - 1) * q) + 1 = (8 * r + 1) + 2^(B m + 2) * q`!
    -- So EVERY window `i ≤ m` (which takes `% 2^(B i + 2)` with `B i + 2 ≤ B m + 2`) is 100% INDEPENDENT of `q`!
    let E := B m - 1 -- note `E ≥ 3`, `E + 3 = B m + 2 ≤ L`, so `E ≤ L - 3` and `E - 3 = B m - 4`!
    have hE_le : E + 3 ≤ L := by dsimp only [E]; omega
    have hsplit_top : 2 ^ (L - 3) = 2 ^ (L - (B m + 2)) * 2 ^ (B m - 1) := by
      rw [← Nat.pow_add]; congr 1; omega
    have htop_eq : sumRangeR (2 ^ (L - 3)) (fun u =>
          prodRangeR (m + 1) (fun i => w i (top3At (9 ^ j i * base) (B i) (8 * u + 1)))) =
        ofNat (2 ^ (L - (B m + 2))) * sumRangeR (2 ^ (B m - 1)) (fun r =>
          prodRangeR (m + 1) (fun i => w i (top3At (9 ^ j i * base) (B i) (8 * r + 1)))) := by
      rw [hsplit_top, hsplit_mul]
      have hBi_le_Bm : ∀ i, i < m + 1 → B i ≤ B m := by
        intro i hi
        have hmono : ∀ a b, a ≤ b → b < m + 1 → B a ≤ B b := by
          intro a b hab
          induction hab with
          | refl => intro _; exact Nat.le_refl _
          | @step c hle ihc =>
            intro hc
            have h1 := hBstep c (by omega)
            have h2 := ihc (by omega)
            change B a ≤ B (c + 1); omega
        exact hmono i m (by omega) (by omega)
      have hconst : ∀ r, r < 2 ^ (B m - 1) →
          sumRangeR (2 ^ (L - (B m + 2))) (fun q =>
            prodRangeR (m + 1) (fun i => w i (top3At (9 ^ j i * base) (B i) (8 * (r + 2 ^ (B m - 1) * q) + 1)))) =
          ofNat (2 ^ (L - (B m + 2))) *
            prodRangeR (m + 1) (fun i => w i (top3At (9 ^ j i * base) (B i) (8 * r + 1))) := fun r _ => by
        have hpt : ∀ q, q < 2 ^ (L - (B m + 2)) →
            prodRangeR (m + 1) (fun i => w i (top3At (9 ^ j i * base) (B i) (8 * (r + 2 ^ (B m - 1) * q) + 1))) =
            prodRangeR (m + 1) (fun i => w i (top3At (9 ^ j i * base) (B i) (8 * r + 1))) := fun q _ => by
          apply prodRangeR_congr; intro i hi
          congr 1
          unfold top3At
          congr 1
          have h8 : 8 * (r + 2 ^ (B m - 1) * q) + 1 = (8 * r + 1) + 2 ^ (B m + 2) * q := by
            have h23 : 8 * 2 ^ (B m - 1) = 2 ^ (B m + 2) := by
              have : (8 : Nat) = 2 ^ 3 := rfl
              rw [this, ← Nat.pow_add]; congr 1; omega
            grind
          have hdiv : 2 ^ (B i + 2) ∣ 2 ^ (B m + 2) :=
            ⟨2 ^ (B m - B i), by rw [← Nat.pow_add]; congr 1; have := hBi_le_Bm i hi; omega⟩
          rcases hdiv with ⟨t0, ht0⟩
          rw [h8, Nat.mul_add, ht0, show (9 ^ j i * base) * (2 ^ (B i + 2) * t0 * q) =
              2 ^ (B i + 2) * ((9 ^ j i * base) * t0 * q) by ac_rfl, Nat.add_mul_mod_self_left]
        rw [sumRangeR_congr hpt, sumRangeR_const]
      rw [sumRangeR_congr hconst, ← sumRangeR_mul_left]
    rw [htop_eq]
    -- Now split `2 ^ (B m - 1) = 8 * 2 ^ (B m - 4)`:
    -- Write `r = r0 + 2 ^ (B m - 4) * d` (`r0 < 2 ^ (B m - 4)`, `d < 8`)!
    -- Notice: `8 * (r0 + 2 ^ (B m - 4) * d) + 1 = (8 * r0 + 1) + 2 ^ (B m - 1) * d`!
    -- 1. Every lower window `i < m` has `B i + 2 ≤ B m - 1`, so it depends ONLY on `r0`!
    -- 2. Window `m` has `top3At a_m (B m) ((8*r0 + 1) + 2^(B m - 1) * d) = (a_m * d + ((a_m * (8*r0+1)) % 2^(B m + 2)) / 2^(B m - 1)) % 8`!
    -- 3. By `sumRangeR_affine_odd_pow2_bij` (with `m = 3`, `2^3 = 8`), summing over `d < 8` equals `sumRangeR 8 (w m)`!
    have hsplit8 : 2 ^ (B m - 1) = 8 * 2 ^ (B m - 4) := by
      have : (8 : Nat) = 2 ^ 3 := rfl
      rw [this, ← Nat.pow_add]; congr 1; omega
    rw [hsplit8, hsplit_mul]
    have hinner_m : ∀ r0, r0 < 2 ^ (B m - 4) →
        sumRangeR 8 (fun d =>
          prodRangeR (m + 1) (fun i => w i (top3At (9 ^ j i * base) (B i) (8 * (r0 + 2 ^ (B m - 4) * d) + 1)))) =
        prodRangeR m (fun i => w i (top3At (9 ^ j i * base) (B i) (8 * r0 + 1))) * sumRangeR 8 (w m) := by
      intro r0 _
      have hBi_lt : ∀ i, i < m → B i + 2 ≤ B m - 1 := by
        intro i hi
        have hstep1 := hBstep (m - 1) (by omega)
        have hmono : ∀ a b, a ≤ b → b < m → B a ≤ B b := by
          intro a b hab
          induction hab with
          | refl => intro _; exact Nat.le_refl _
          | @step c _ ihc => intro hc; have := hBstep c (by omega); have := ihc (by omega); change B a ≤ B (c + 1); omega
        have hle := hmono i (m - 1) (by omega) (by omega)
        have hm1 : m - 1 + 1 = m := by omega
        rw [hm1] at hstep1; omega
      have hlow : ∀ d, prodRangeR m (fun i => w i (top3At (9 ^ j i * base) (B i) (8 * (r0 + 2 ^ (B m - 4) * d) + 1))) =
          prodRangeR m (fun i => w i (top3At (9 ^ j i * base) (B i) (8 * r0 + 1))) := fun d => by
        apply prodRangeR_congr; intro i hi
        congr 1; unfold top3At; congr 1
        have h8 : 8 * (r0 + 2 ^ (B m - 4) * d) + 1 = (8 * r0 + 1) + 2 ^ (B m - 1) * d := by
          rw [Nat.mul_add, ← Nat.mul_assoc, ← hsplit8]; omega
        have hdiv : 2 ^ (B i + 2) ∣ 2 ^ (B m - 1) :=
          ⟨2 ^ (B m - 1 - (B i + 2)), by rw [← Nat.pow_add]; congr 1; have := hBi_lt i hi; omega⟩
        rcases hdiv with ⟨t0, ht0⟩
        rw [h8, Nat.mul_add, ht0, show (9 ^ j i * base) * (2 ^ (B i + 2) * t0 * d) =
            2 ^ (B i + 2) * ((9 ^ j i * base) * t0 * d) by ac_rfl, Nat.add_mul_mod_self_left]
      have htop_d : ∀ d, top3At (9 ^ j m * base) (B m) (8 * (r0 + 2 ^ (B m - 4) * d) + 1) =
          ((9 ^ j m * base) * d + top3At (9 ^ j m * base) (B m) (8 * r0 + 1)) % 8 := fun d => by
        unfold top3At
        have h8 : 8 * (r0 + 2 ^ (B m - 4) * d) + 1 = (8 * r0 + 1) + 2 ^ (B m - 1) * d := by
          rw [Nat.mul_add, ← Nat.mul_assoc, ← hsplit8]; omega
        let am := 9 ^ j m * base
        let S := 2 ^ (B m - 1)
        have hSpos : 0 < S := pow2_pos_spf (B m - 1)
        have h8S : 2 ^ (B m + 2) = 8 * S := by
          dsimp only [S]; have : (8 : Nat) = 2 ^ 3 := rfl
          rw [this, ← Nat.pow_add]; congr 1; omega
        rw [h8, Nat.mul_add, h8S]
        -- Write `am * (8*r0 + 1) = S * q + rem` (`rem < S`)!
        let q := (am * (8 * r0 + 1)) / S
        let rem := (am * (8 * r0 + 1)) % S
        have hqr : am * (8 * r0 + 1) = S * q + rem := (Nat.div_add_mod _ _).symm
        have hrem_lt : rem < S := Nat.mod_lt _ hSpos
        have hL_eq : (am * (8 * r0 + 1) + am * (S * d)) % (8 * S) = S * ((am * d + q) % 8) + rem := by
          have h1 : am * (8 * r0 + 1) + am * (S * d) = S * (am * d + q) + rem := by rw [hqr]; grind
          rw [h1]
          have hdiv8 := (Nat.div_add_mod (am * d + q) 8).symm
          have h2 : S * (am * d + q) + rem = (8 * S) * ((am * d + q) / 8) + (S * ((am * d + q) % 8) + rem) := by
            conv => lhs; lhs; rhs; rw [hdiv8]
            grind
          rw [h2, Nat.mul_add_mod]
          have hlt8 : (am * d + q) % 8 < 8 := Nat.mod_lt _ (by decide)
          have hlt_tot : S * ((am * d + q) % 8) + rem < 8 * S := by
            have : S * ((am * d + q) % 8) + S ≤ S * 8 := by
              rw [show S * ((am * d + q) % 8) + S = S * (((am * d + q) % 8) + 1) by grind]
              exact Nat.mul_le_mul_left S (by omega)
            omega
          exact Nat.mod_eq_of_lt hlt_tot
        have hR_q : ((am * (8 * r0 + 1)) % (8 * S)) / S = q % 8 := by
          have hdiv8 := (Nat.div_add_mod q 8).symm
          have h2 : am * (8 * r0 + 1) = (8 * S) * (q / 8) + (S * (q % 8) + rem) := by
            rw [hqr]
            conv => lhs; lhs; rhs; rw [hdiv8]
            grind
          rw [h2, Nat.mul_add_mod]
          have hlt8 : q % 8 < 8 := Nat.mod_lt _ (by decide)
          have hlt_tot : S * (q % 8) + rem < 8 * S := by
            have : S * (q % 8) + S ≤ S * 8 := by
              rw [show S * (q % 8) + S = S * (q % 8 + 1) by grind]
              exact Nat.mul_le_mul_left S (by omega)
            omega
          rw [Nat.mod_eq_of_lt hlt_tot, Nat.mul_add_div hSpos, Nat.div_eq_of_lt hrem_lt, Nat.add_zero]
        rw [hL_eq, Nat.mul_add_div hSpos, Nat.div_eq_of_lt hrem_lt, Nat.add_zero, hR_q]
        change (am * d + q) % 8 = (am * d + q % 8) % 8
        rw [Nat.add_mod, Nat.add_mod (am * d) (q % 8), Nat.mod_mod]
      have hrew : sumRangeR 8 (fun d => prodRangeR (m + 1) (fun i =>
            w i (top3At (9 ^ j i * base) (B i) (8 * (r0 + 2 ^ (B m - 4) * d) + 1)))) =
          prodRangeR m (fun i => w i (top3At (9 ^ j i * base) (B i) (8 * r0 + 1))) *
          sumRangeR 8 (fun d => w m (((9 ^ j m * base) * d + top3At (9 ^ j m * base) (B m) (8 * r0 + 1)) % 8)) := by
        rw [← sumRangeR_mul_left]
        apply sumRangeR_congr; intro d _
        rw [prodRangeR, hlow d, htop_d d]
      rw [hrew]
      congr 1
      exact sumRangeR_affine_odd_pow2_bij (hodd_a (j m)) _ 3 (w m)
    rw [sumRangeR_congr hinner_m, sumRangeR_mul_right_spf]
    -- Apply IH at `L' = B m - 1` (`L' - 3 = B m - 4`, `B i + 2 ≤ B m - 1 = L'` for `i < m`!)
    have hBi_lt' : ∀ i, i < m → B i + 2 ≤ B m - 1 := by
      intro i hi
      have hstep1 := hBstep (m - 1) (by omega)
      have hmono : ∀ a b, a ≤ b → b < m → B a ≤ B b := by
        intro a b hab
        induction hab with
        | refl => intro _; exact Nat.le_refl _
        | @step c _ ihc => intro hc; have := hBstep c (by omega); have := ihc (by omega); change B a ≤ B (c + 1); omega
      have hle := hmono i (m - 1) (by omega) (by omega)
      have hm1 : m - 1 + 1 = m := by omega
      rw [hm1] at hstep1; omega
    have hih := ihm (L := B m - 1) (fun i hi => hB0 i (by omega)) (fun i hi => hBstep i (by omega)) hBi_lt'
    have hBm4 : B m - 1 - 3 = B m - 4 := by omega
    rw [hBm4] at hih
    rw [hih, prodRangeR]
    -- Combine `2^(L - (B m + 2)) * 2^(B m - 4 - 3*m) = 2^(L - 3 - 3*(m+1))`!
    have hpow_comb : ofNat (2 ^ (L - (B m + 2))) * ofNat (2 ^ (B m - 4 - 3 * m)) =
        ofNat (2 ^ (L - 3 - 3 * (m + 1))) := by
      rw [← ofNat_mul, ← Nat.pow_add]
      congr 2
      have h3m_le : 3 * m ≤ B m - 4 := by
        -- By induction: `B i ≥ 4 + 3 * i` for all `i < m + 1`!
        have hlin : ∀ i, i < m + 1 → 4 + 3 * i ≤ B i := by
          intro i; induction i with
          | zero => intro hi; have := hB0 0 hi; omega
          | succ i ihi => intro hi; have := ihi (by omega); have := hBstep i (by omega); omega
        have := hlin m (by omega); omega
      omega
    have hre : ofNat (2 ^ (L - (B m + 2))) *
        (ofNat (2 ^ (B m - 4 - 3 * m)) * prodRangeR m (fun i => sumRangeR 8 (w i)) * sumRangeR 8 (w m)) =
        (ofNat (2 ^ (L - (B m + 2))) * ofNat (2 ^ (B m - 4 - 3 * m))) *
          (prodRangeR m (fun i => sumRangeR 8 (w i)) * sumRangeR 8 (w m)) := by grind
    rw [hre, hpow_comb]

/-- **Exact 3-Line DFT Uniformization of `Bin(D, 1/2) mod M` (`binom_mod_pow2_uniform`)**:
    For EVERY `L ≥ 1`, `D : Nat`, and `u < 2^L`:
      `∑_{k ≤ D, k % 2^L = u} C(D, k) * (1/2)^D ≤ 1 / 2^L + (1 - 1 / 4^L)^(D / 2)`!
    Proved purely via discrete Fourier inversion on `ℤ / 2^L ℤ` + `normSq_eChar_add_one_le`
    (ZERO `ecos`, ZERO `epi`, ZERO `sqrt`!)! -/
theorem binom_mod_pow2_uniform {L : Nat} (hL : 1 ≤ L) (D u : Nat) :
    let M := 2 ^ L
    sumRangeR (D + 1) (fun k =>
      if k % M = u % M then ofNat (binomNat D k) * ((1 : EReal) / 2) ^ D else 0) ≤
      1 / ofNat M + (1 - 1 / ofNat (4 ^ L)) ^ (D / 2) := by
  let M := 2 ^ L
  have hM2 : 2 ≤ M := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hL
  have hMpos : 0 < M := pow2_pos_spf L
  have hMR_pos : (0 : EReal) < ofNat M := ofNat_pos hMpos
  have hMc := mul_inv_cancel (ne_of_lt hMR_pos).symm
  -- Exact complex orthogonality indicator: `∑_{j < M} eChar M (j * (k + M - u % M)) = M` iff `k % M = u % M`, else `0`!
  have hortho : ∀ k, (sumRangeC M (fun j => eChar M (j * (k + M - u % M)))).re =
      if k % M = u % M then ofNat M else 0 := fun k => by
    have h1 : sumRangeC M (fun j => eChar M (j * (k + M - u % M))) =
        sumRangeC M (fun j => eChar M ((k + M - u % M) * j)) :=
      sumRangeC_congr fun j _ => by rw [Nat.mul_comm]
    rw [h1, sumRangeC_eChar_ortho hMpos (k + M - u % M)]
    have hiff : (k + M - u % M) % M = 0 ↔ k % M = u % M := by
      have hu : u % M < M := Nat.mod_lt u hMpos
      have hk : k % M < M := Nat.mod_lt k hMpos
      have hdiv := Nat.div_add_mod k M
      have heq : k + M - u % M = M * (k / M) + (k % M + M - u % M) := by omega
      rw [heq, Nat.mul_add_mod]
      constructor
      · intro h0
        by_cases hku : k % M < u % M
        · have : k % M + M - u % M < M := by omega
          rw [Nat.mod_eq_of_lt this] at h0; omega
        · have : k % M + M - u % M = (k % M - u % M) + M := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h0; omega
      · intro heq'
        rw [heq', show u % M + M - u % M = M by omega, Nat.mod_self]
    by_cases h : k % M = u % M
    · have h0 := hiff.mpr h
      simp only [h, h0, ↓reduceIte]; rfl
    · have h0 : (k + M - u % M) % M ≠ 0 := fun hz => h (hiff.mp hz)
      simp only [h, h0, ↓reduceIte]; rfl
  -- Exact binomial expansion: `∑_{k ≤ D} C(D, k) * ((1/2)^D) * eChar M (j * k) = (scale (1/2) (1 + eChar M j)) ^ D`!
  have hbinom_ec : ∀ j,
      sumRangeC (D + 1) (fun k => scale (ofNat (binomNat D k) * ((1 : EReal) / 2) ^ D) (eChar M (j * k))) =
        (scale ((1 : EReal) / 2) (1 + eChar M j)) ^ D := by
    intro j
    induction D with
    | zero =>
      rw [sumRangeC_succ, sumRangeC_zero, EComplex.zero_add, binomNat_zero_right, ofNat_one,
          Nat.mul_zero, eChar_zero]
      change scale (1 * 1) 1 = 1
      rw [EReal.one_mul, scale_one]
    | succ d ihd =>
      change _ = (scale ((1 : EReal) / 2) (1 + eChar M j)) ^ d * scale ((1 : EReal) / 2) (1 + eChar M j)
      rw [← ihd]
      -- Expand `S_d * (scale (1/2) 1 + scale (1/2) (eChar M j))` via Pascal's identity!
      have hsc : scale ((1 : EReal) / 2) (1 + eChar M j) =
          scale ((1 : EReal) / 2) 1 + scale ((1 : EReal) / 2) (eChar M j) := scale_add _ _ _
      rw [hsc, EComplex.mul_add]
      have hT1 : sumRangeC (d + 1) (fun k => scale (ofNat (binomNat d k) * ((1 : EReal) / 2) ^ d) (eChar M (j * k))) *
            scale ((1 : EReal) / 2) 1 =
          sumRangeC (d + 2) (fun k => scale (ofNat (binomNat d k) * ((1 : EReal) / 2) ^ (d + 1)) (eChar M (j * k))) := by
        rw [sumRangeC_succ (d + 1), binomNat_zero_of_lt (by omega : d < d + 1), ofNat_zero, EReal.zero_mul,
            scale_zero, EComplex.add_zero, ← sumRangeC_mul_right]
        apply sumRangeC_congr; intro k _
        rw [scale_mul_scale, EComplex.mul_one]
        congr 1; change _ = ofNat (binomNat d k) * (((1 : EReal) / 2) ^ d * ((1 : EReal) / 2)); grind
      have hT2 : sumRangeC (d + 1) (fun k => scale (ofNat (binomNat d k) * ((1 : EReal) / 2) ^ d) (eChar M (j * k))) *
            scale ((1 : EReal) / 2) (eChar M j) =
          sumRangeC (d + 2) (fun k => scale ((if k = 0 then 0 else ofNat (binomNat d (k - 1))) * ((1 : EReal) / 2) ^ (d + 1)) (eChar M (j * k))) := by
        conv => rhs; rw [show d + 2 = 1 + (d + 1) by omega, sumRangeC_append, sumRangeC_succ, sumRangeC_zero, EComplex.zero_add]
        have hz0 : scale ((if (0 : Nat) = 0 then (0 : EReal) else ofNat (binomNat d (0 - 1))) * ((1 : EReal) / 2) ^ (d + 1)) (eChar M (j * 0)) = 0 := by
          simp only [↓reduceIte, EReal.zero_mul, scale_zero]
        rw [hz0, EComplex.zero_add, ← sumRangeC_mul_right]
        apply sumRangeC_congr; intro k _
        have hne : 1 + k ≠ 0 := by omega
        have hsub : 1 + k - 1 = k := by omega
        simp only [hne, ↓reduceIte, hsub]
        rw [scale_mul_scale, ← eChar_add, show j * k + j = j * (1 + k) by grind]
        congr 1; change _ = ofNat (binomNat d k) * (((1 : EReal) / 2) ^ d * ((1 : EReal) / 2)); grind
      rw [hT1, hT2, ← sumRangeC_add]
      apply sumRangeC_congr; intro k _
      rw [← add_scale]
      congr 1
      cases k with
      | zero =>
        have h0 : (if (0 : Nat) = 0 then (0 : EReal) else ofNat (binomNat d (0 - 1))) = 0 := rfl
        rw [h0, EReal.zero_mul, EReal.add_zero, binomNat_zero_right, binomNat_zero_right]
      | succ k =>
        have hne : k + 1 ≠ 0 := by omega
        simp only [hne, ↓reduceIte, Nat.add_sub_cancel]
        have hpas : binomNat (d + 1) (k + 1) = binomNat d (k + 1) + binomNat d k := rfl
        rw [hpas, ofNat_add]; grind
  -- Combine orthogonality + binomial expansion!
  have hmain : ofNat M * sumRangeR (D + 1) (fun k =>
        if k % M = u % M then ofNat (binomNat D k) * ((1 : EReal) / 2) ^ D else 0) =
      sumRangeR M (fun j =>
        (eChar M (j * (M - u % M)) * (scale ((1 : EReal) / 2) (1 + eChar M j)) ^ D).re) := by
    have hL : ofNat M * sumRangeR (D + 1) (fun k =>
          if k % M = u % M then ofNat (binomNat D k) * ((1 : EReal) / 2) ^ D else 0) =
        sumRangeR (D + 1) (fun k =>
          ofNat (binomNat D k) * ((1 : EReal) / 2) ^ D *
            (sumRangeC M (fun j => eChar M (j * (k + M - u % M)))).re) := by
      rw [← sumRangeR_mul_left]
      apply sumRangeR_congr; intro k _
      rw [hortho k]; split <;> grind
    rw [hL]
    have hre1 : sumRangeR (D + 1) (fun k =>
          ofNat (binomNat D k) * ((1 : EReal) / 2) ^ D *
            (sumRangeC M (fun j => eChar M (j * (k + M - u % M)))).re) =
        (sumRangeC (D + 1) (fun k =>
          sumRangeC M (fun j => scale (ofNat (binomNat D k) * ((1 : EReal) / 2) ^ D)
            (eChar M (j * (k + M - u % M)))))).re := by
      rw [sumRangeC_re]
      apply sumRangeR_congr; intro k _
      rw [sumRangeC_scale]; rfl
    rw [hre1, sumRangeC_swap, sumRangeC_re]
    apply sumRangeR_congr; intro j _
    congr 1
    have hfac : sumRangeC (D + 1) (fun k => scale (ofNat (binomNat D k) * ((1 : EReal) / 2) ^ D)
          (eChar M (j * (k + M - u % M)))) =
        eChar M (j * (M - u % M)) *
          sumRangeC (D + 1) (fun k => scale (ofNat (binomNat D k) * ((1 : EReal) / 2) ^ D) (eChar M (j * k))) := by
      rw [← sumRangeC_mul_left]
      apply sumRangeC_congr; intro k _
      have hu : u % M ≤ M := Nat.le_of_lt (Nat.mod_lt u hMpos)
      have heq : j * (k + M - u % M) = j * (M - u % M) + j * k := by
        rw [show k + M - u % M = (M - u % M) + k by omega, Nat.mul_add]
      rw [heq, eChar_add, scale_eq_mul, scale_eq_mul, ← EComplex.mul_assoc,
          EComplex.mul_comm (ofEReal _) (eChar M (j * (M - u % M))), EComplex.mul_assoc]
    rw [hfac, hbinom_ec j]
  -- Split `j = 0` (gives `1`!) and `1 ≤ j < M` (each bounded by `(1 - 1 / 4^L)^(D / 2)`!)
  have hM_sp : M = 1 + (M - 1) := by omega
  have hsum_bd : sumRangeR M (fun j =>
        (eChar M (j * (M - u % M)) * (scale ((1 : EReal) / 2) (1 + eChar M j)) ^ D).re) ≤
      1 + ofNat (M - 1) * (1 - 1 / ofNat (4 ^ L)) ^ (D / 2) := by
    conv => lhs; arg 1; rw [hM_sp]
    rw [sumRangeR_append_spf, sumRangeR_succ, sumRangeR_zero, EReal.zero_add]
    have hj0 : (eChar M (0 * (M - u % M)) * (scale ((1 : EReal) / 2) (1 + eChar M 0)) ^ D).re = 1 := by
      rw [Nat.zero_mul, eChar_zero, EComplex.one_mul]
      have h11 : scale ((1 : EReal) / 2) (1 + (1 : EComplex)) = 1 := by
        apply EComplex.ext
        · simp only [scale_re, add_re, one_re]; rw [div_eq_mul_inv]
          have hc2 : (2 : EReal) * inv 2 = 1 := mul_inv_cancel (ne_of_lt (ofNat_pos (by decide : 0 < 2))).symm; grind
        · simp only [scale_im, add_im, one_im]; grind
      have hpow1 : ∀ k : Nat, (1 : EComplex) ^ k = 1 := fun k => by
        induction k with | zero => rfl | succ d ih => change (1 : EComplex) ^ d * 1 = 1; rw [ih, EComplex.mul_one]
      rw [h11, hpow1 D]; rfl
    rw [hj0]
    apply EReal.add_le_add (le_refl 1)
    have hrest : ∀ i, i < M - 1 →
        (eChar M ((1 + i) * (M - u % M)) * (scale ((1 : EReal) / 2) (1 + eChar M (1 + i))) ^ D).re ≤
        (1 - 1 / ofNat (4 ^ L)) ^ (D / 2) := fun i hi => by
      let z := eChar M ((1 + i) * (M - u % M)) * (scale ((1 : EReal) / 2) (1 + eChar M (1 + i))) ^ D
      have hbase_nn : 0 ≤ (1 : EReal) - 1 / ofNat (4 ^ L) := by
        have h4ge : (1 : EReal) ≤ ofNat (4 ^ L) := ofNat_le_iff.mpr (Nat.pow_pos (by decide))
        have h14 : 1 / ofNat (4 ^ L) ≤ 1 := by
          rw [div_le_iff (ofNat_pos (Nat.pow_pos (by decide))), EReal.one_mul]; exact h4ge
        grind
      have hbase_le1 : (1 : EReal) - 1 / ofNat (4 ^ L) ≤ 1 := by
        have := div_nonneg (le_of_lt zero_lt_one) (ofNat_nonneg (4 ^ L)); grind
      apply sq_le_sq_imp_le (pow_nonneg_spf hbase_nn (D / 2))
      refine le_trans (re_sq_le_normSq z) ?_
      dsimp only [z]
      rw [normSq_mul, eChar_normSq, EReal.one_mul, normSq_pow, normSq_scale]
      have hj_ne : (1 + i) % M ≠ 0 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
      have hch := normSq_eChar_add_one_le (M := M) (u := 1 + i) hM2 hj_ne
      have hd1 : 1 ≤ min ((1 + i) % M) (M - (1 + i) % M) := by
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      have hMsq : ofNat M * ofNat M = ofNat (4 ^ L) := by
        rw [← ofNat_mul]; congr 1; dsimp only [M]
        rw [← Nat.mul_pow]
      have h1step : ((1 : EReal) / 2) * ((1 : EReal) / 2) * normSq (1 + eChar M (1 + i)) ≤
          1 - 1 / ofNat (4 ^ L) := by
        rw [EComplex.add_comm 1 (eChar M (1 + i))]
        have hge1 : (1 : EReal) ≤ ofNat (min ((1 + i) % M) (M - (1 + i) % M)) * ofNat (min ((1 + i) % M) (M - (1 + i) % M)) := by
          rw [← ofNat_mul]; exact ofNat_le_iff.mpr (Nat.mul_pos hd1 hd1)
        have hle1 : 4 - 4 * (ofNat (min ((1 + i) % M) (M - (1 + i) % M)) * ofNat (min ((1 + i) % M) (M - (1 + i) % M))) / (ofNat M * ofNat M) ≤
            4 - 4 / ofNat (4 ^ L) := by
          rw [hMsq]
          have hdiv := div_le_div_of_nonneg_right hge1 (ofNat_nonneg (4 ^ L))
          have h4 := mul_le_mul_of_nonneg_left hdiv (by exact ofNat_nonneg 4 : (0 : EReal) ≤ 4)
          rw [div_eq_mul_inv, div_eq_mul_inv] at h4 ⊢; grind
        have hch' := le_trans hch hle1
        have hm := mul_le_mul_of_nonneg_left hch' (mul_nonneg half_nonneg_spf half_nonneg_spf)
        have hc2 : (2 : EReal) * inv 2 = 1 := mul_inv_cancel (ne_of_lt (ofNat_pos (by decide : 0 < 2))).symm
        have hR : ((1 : EReal) / 2) * ((1 : EReal) / 2) * (4 - 4 / ofNat (4 ^ L)) = 1 - 1 / ofNat (4 ^ L) := by
          rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]; grind
        rwa [hR] at hm
      have hpowD := pow_mono_spf (mul_nonneg (mul_nonneg half_nonneg_spf half_nonneg_spf) (normSq_nonneg _)) h1step D
      have hD_ge : 2 * (D / 2) ≤ D := by omega
      have hD_pow : (1 - 1 / ofNat (4 ^ L)) ^ D ≤ (1 - 1 / ofNat (4 ^ L)) ^ (2 * (D / 2)) := by
        have hsp : D = 2 * (D / 2) + (D - 2 * (D / 2)) := by omega
        conv => lhs; rw [hsp, pow_add_spf]
        have hle1 : (1 - 1 / ofNat (4 ^ L)) ^ (D - 2 * (D / 2)) ≤ 1 := by
          conv => rhs; rw [← one_pow_spf (D - 2 * (D / 2))]
          exact pow_mono_spf hbase_nn hbase_le1 _
        have hm := mul_le_mul_of_nonneg_left hle1 (pow_nonneg_spf hbase_nn (2 * (D / 2)))
        rwa [EReal.mul_one] at hm
      have hsq : (1 - 1 / ofNat (4 ^ L)) ^ (2 * (D / 2)) =
          (1 - 1 / ofNat (4 ^ L)) ^ (D / 2) * (1 - 1 / ofNat (4 ^ L)) ^ (D / 2) := by
        rw [Nat.two_mul, pow_add_spf]
      exact le_trans hpowD (by rwa [hsq] at hD_pow)
    refine le_trans (sumRangeR_le hrest) ?_
    rw [sumRangeR_const]; exact le_refl _
  -- Divide by `ofNat M`!
  have hle_M : ofNat M * sumRangeR (D + 1) (fun k =>
        if k % M = u % M then ofNat (binomNat D k) * ((1 : EReal) / 2) ^ D else 0) ≤
      1 + ofNat M * (1 - 1 / ofNat (4 ^ L)) ^ (D / 2) := by
    rw [hmain]
    refine le_trans hsum_bd (EReal.add_le_add (le_refl 1) ?_)
    exact mul_le_mul_of_nonneg_right (ofNat_le_iff.mpr (by omega))
      (pow_nonneg_spf (by
        have h14 : 1 / ofNat (4 ^ L) ≤ 1 := by
          rw [div_le_iff (ofNat_pos (Nat.pow_pos (by decide))), EReal.one_mul]
          exact ofNat_le_iff.mpr (Nat.pow_pos (by decide))
        grind) (D / 2))
  have hm := mul_le_mul_of_nonneg_right hle_M (inv_nonneg (le_of_lt hMR_pos))
  have hL' : ofNat M * sumRangeR (D + 1) (fun k =>
        if k % M = u % M then ofNat (binomNat D k) * ((1 : EReal) / 2) ^ D else 0) * inv (ofNat M) =
      sumRangeR (D + 1) (fun k =>
        if k % M = u % M then ofNat (binomNat D k) * ((1 : EReal) / 2) ^ D else 0) := by grind
  have hR' : (1 + ofNat M * (1 - 1 / ofNat (4 ^ L)) ^ (D / 2)) * inv (ofNat M) =
      1 / ofNat M + (1 - 1 / ofNat (4 ^ L)) ^ (D / 2) := by
    rw [div_eq_mul_inv (1 : EReal) (ofNat M)]; grind
  rwa [hL', hR'] at hm

/-- Exact binomial moment generating identity `∑_{k ≤ D} C(D, k) * (1/2)^D * t^k = ((1 + t) / 2)^D`! -/
theorem binom_mgf_eq (D : Nat) (t : EReal) :
    sumRangeR (D + 1) (fun k => ofNat (binomNat D k) * ((1 : EReal) / 2) ^ D * t ^ k) =
      ((1 + t) / 2) ^ D := by
  induction D with
  | zero =>
    rw [sumRangeR_succ, sumRangeR_zero, EReal.zero_add, binomNat_zero_right, ofNat_one]
    change 1 * 1 * 1 = 1; rw [EReal.one_mul, EReal.one_mul]
  | succ d ih =>
    change _ = ((1 + t) / 2) ^ d * ((1 + t) / 2)
    rw [← ih]
    have hsp : (1 + t) / 2 = ((1 : EReal) / 2) + ((1 : EReal) / 2) * t := by
      rw [div_eq_mul_inv, div_eq_mul_inv]; grind
    rw [hsp, EReal.mul_add]
    have hT1 : sumRangeR (d + 1) (fun k => ofNat (binomNat d k) * ((1 : EReal) / 2) ^ d * t ^ k) * ((1 : EReal) / 2) =
        sumRangeR (d + 2) (fun k => ofNat (binomNat d k) * ((1 : EReal) / 2) ^ (d + 1) * t ^ k) := by
      rw [sumRangeR_succ (d + 1), binomNat_zero_of_lt (by omega : d < d + 1), ofNat_zero, EReal.zero_mul,
          EReal.zero_mul, EReal.add_zero, ← sumRangeR_mul_right_spf]
      apply sumRangeR_congr; intro k _
      change _ = ofNat (binomNat d k) * (((1 : EReal) / 2) ^ d * ((1 : EReal) / 2)) * t ^ k; grind
    have hT2 : sumRangeR (d + 1) (fun k => ofNat (binomNat d k) * ((1 : EReal) / 2) ^ d * t ^ k) * (((1 : EReal) / 2) * t) =
        sumRangeR (d + 2) (fun k => (if k = 0 then 0 else ofNat (binomNat d (k - 1))) * ((1 : EReal) / 2) ^ (d + 1) * t ^ k) := by
      conv => rhs; rw [show d + 2 = 1 + (d + 1) by omega, sumRangeR_append_spf, sumRangeR_succ, sumRangeR_zero, EReal.zero_add]
      have hz0 : (if (0 : Nat) = 0 then (0 : EReal) else ofNat (binomNat d (0 - 1))) * ((1 : EReal) / 2) ^ (d + 1) * t ^ 0 = 0 := by
        simp only [↓reduceIte, EReal.zero_mul]
      rw [hz0, EReal.zero_add, ← sumRangeR_mul_right_spf]
      apply sumRangeR_congr; intro k _
      have hne : 1 + k ≠ 0 := by omega
      have hsub : 1 + k - 1 = k := by omega
      simp only [hne, ↓reduceIte, hsub]
      have ht : t ^ (1 + k) = t ^ k * t := by rw [Nat.add_comm, pow_add_spf]; change t ^ k * (1 * t) = _; rw [EReal.one_mul]
      rw [ht]
      change _ = ofNat (binomNat d k) * (((1 : EReal) / 2) ^ d * ((1 : EReal) / 2)) * (t ^ k * t)
      grind
    rw [hT1, hT2, ← sumRangeR_add]
    apply sumRangeR_congr; intro k _
    cases k with
    | zero =>
      have h0 : (if (0 : Nat) = 0 then (0 : EReal) else ofNat (binomNat d (0 - 1))) = 0 := rfl
      rw [h0, EReal.zero_mul, EReal.zero_mul, EReal.add_zero, binomNat_zero_right, binomNat_zero_right]
    | succ k =>
      have hne : k + 1 ≠ 0 := by omega
      simp only [hne, ↓reduceIte, Nat.add_sub_cancel]
      have hpas : binomNat (d + 1) (k + 1) = binomNat d (k + 1) + binomNat d k := rfl
      rw [hpas, ofNat_add]; grind

/-- **Exact Rational Binomial Chernoff (`binom_chernoff_3_5_tail`)**:
    For EVERY `D, shift : Nat`:
      `∑_{k ≤ D, 5*(k + shift) ≥ 3*D} C(D, k) * (1/2)^D ≤ (3/2)^(shift + 3) * (3125/3456)^(D / 5)`! -/
theorem binom_chernoff_3_5_tail (D shift : Nat) :
    sumRangeR (D + 1) (fun k =>
      if 5 * (k + shift) ≥ 3 * D then ofNat (binomNat D k) * ((1 : EReal) / 2) ^ D else 0) ≤
      (ofNat 3 / ofNat 2) ^ (shift + 3) * (ofNat 3125 / ofNat 3456) ^ (D / 5) := by
  let t : EReal := ofNat 3 / ofNat 2
  have ht_pos : 0 < t := div_pos (ofNat_pos (by decide)) (ofNat_pos (by decide))
  have ht_ge1 : (1 : EReal) ≤ t := by
    dsimp only [t]
    have h := ofNat_le_iff.mpr (by decide : 2 ≤ 3)
    have hm := mul_le_mul_of_nonneg_right h (inv_nonneg (le_of_lt (ofNat_pos (by decide : 0 < 2))))
    rwa [mul_inv_cancel (ne_of_lt (ofNat_pos (by decide : 0 < 2))).symm, ← div_eq_mul_inv] at hm
  have h54 : (1 + t) / 2 = ofNat 5 / ofNat 4 := by
    dsimp only [t]
    have h2e : (2 : EReal) = ofNat 2 := rfl
    have hc2 : (2 : EReal) * inv 2 = 1 := mul_inv_cancel (ne_of_lt (ofNat_pos (by decide : 0 < 2))).symm
    have h42 : (ofNat 4 : EReal) = 2 * 2 := by rw [h2e, ← ofNat_mul]
    have h5e : (ofNat 5 : EReal) = 2 + ofNat 3 := by rw [h2e, ← ofNat_add]
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, h42, h5e, inv_mul_rev, ← h2e]; grind
  have hpt : ∀ k, k < D + 1 →
      t ^ (3 * (D / 5)) * (if 5 * (k + shift) ≥ 3 * D then ofNat (binomNat D k) * ((1 : EReal) / 2) ^ D else 0) ≤
      t ^ shift * (ofNat (binomNat D k) * ((1 : EReal) / 2) ^ D * t ^ k) := fun k _ => by
    split
    · rename_i hge
      have hexp : 3 * (D / 5) ≤ k + shift := by omega
      have ht_le : t ^ (3 * (D / 5)) ≤ t ^ (k + shift) := by
        have hsp : k + shift = 3 * (D / 5) + (k + shift - 3 * (D / 5)) := by omega
        conv => rhs; rw [hsp, pow_add_spf]
        have h1 : (1 : EReal) ≤ t ^ (k + shift - 3 * (D / 5)) := by
          conv => lhs; rw [← one_pow_spf (k + shift - 3 * (D / 5))]
          exact pow_mono_spf (le_of_lt zero_lt_one) ht_ge1 _
        have hm := mul_le_mul_of_nonneg_left h1 (pow_nonneg_spf (le_of_lt ht_pos) (3 * (D / 5)))
        rwa [EReal.mul_one] at hm
      rw [pow_add_spf] at ht_le
      have hm := mul_le_mul_of_nonneg_right ht_le (mul_nonneg (ofNat_nonneg (binomNat D k)) (pow_nonneg_spf half_nonneg_spf D))
      grind
    · rw [EReal.mul_zero]
      exact mul_nonneg (pow_nonneg_spf (le_of_lt ht_pos) shift)
        (mul_nonneg (mul_nonneg (ofNat_nonneg _) (pow_nonneg_spf half_nonneg_spf D)) (pow_nonneg_spf (le_of_lt ht_pos) k))
  have hsum := sumRangeR_le hpt
  rw [sumRangeR_mul_left, sumRangeR_mul_left, binom_mgf_eq, h54] at hsum
  -- Write `(5/4)^D = (5/4)^(5*(D/5)) * (5/4)^(D%5) ≤ (3125/1024)^(D/5) * (3/2)^3`!
  have h54_ge1 : (1 : EReal) ≤ ofNat 5 / ofNat 4 := by
    have h := ofNat_le_iff.mpr (by decide : 4 ≤ 5)
    have hm := mul_le_mul_of_nonneg_right h (inv_nonneg (le_of_lt (ofNat_pos (by decide : 0 < 4))))
    rwa [mul_inv_cancel (ne_of_lt (ofNat_pos (by decide : 0 < 4))).symm, ← div_eq_mul_inv] at hm
  have h54_nn : (0 : EReal) ≤ ofNat 5 / ofNat 4 := le_trans (le_of_lt zero_lt_one) h54_ge1
  have hrem_le : (ofNat 5 / ofNat 4) ^ (D % 5) ≤ t ^ 3 := by
    have hr4 : D % 5 ≤ 4 := by omega
    have hle4 : (ofNat 5 / ofNat 4) ^ (D % 5) ≤ (ofNat 5 / ofNat 4) ^ 4 := by
      have hpow4 : (ofNat 5 / ofNat 4) ^ 4 = (ofNat 5 / ofNat 4) ^ (D % 5) * (ofNat 5 / ofNat 4) ^ (4 - D % 5) := by
        rw [← pow_add_spf]; congr 1; omega
      rw [hpow4]
      have h1 : (1 : EReal) ≤ (ofNat 5 / ofNat 4) ^ (4 - D % 5) := by
        conv => lhs; rw [← one_pow_spf (4 - D % 5)]
        exact pow_mono_spf (le_of_lt zero_lt_one) h54_ge1 _
      have hm := mul_le_mul_of_nonneg_left h1 (pow_nonneg_spf h54_nn (D % 5))
      rwa [EReal.mul_one] at hm
    refine le_trans hle4 ?_
    -- `(5/4)^4 = 625/256 ≤ 27/8 = (3/2)^3` since `625 * 8 = 5000 ≤ 6912 = 27 * 256`!
    have hpow_div : ∀ (a b n : Nat), 0 < b → (ofNat a / ofNat b) ^ n = ofNat (a ^ n) / ofNat (b ^ n) := by
      intro a b n hb
      have hb_pos : (0 : EReal) < ofNat b := ofNat_pos hb
      have hbn_pos : (0 : EReal) < ofNat (b ^ n) := ofNat_pos (Nat.pow_pos hb)
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_pow_spf, ← ofNat_pow_spf a n]
      congr 1
      have h1 : ofNat (b ^ n) * (inv (ofNat b)) ^ n = 1 := by
        rw [ofNat_pow_spf, ← mul_pow_spf, mul_inv_cancel (ne_of_lt hb_pos).symm, one_pow_spf]
      have hc := mul_inv_cancel (ne_of_lt hbn_pos).symm
      grind
    dsimp only [t]
    rw [hpow_div 5 4 4 (by decide), hpow_div 3 2 3 (by decide)]
    have h256p : (0 : EReal) < ofNat (4 ^ 4) := ofNat_pos (by decide)
    have h8p : (0 : EReal) < ofNat (2 ^ 3) := ofNat_pos (by decide)
    have hnat : ofNat (5 ^ 4) * ofNat (2 ^ 3) ≤ ofNat (3 ^ 3) * ofNat (4 ^ 4) := by
      rw [← ofNat_mul, ← ofNat_mul]; exact ofNat_le_iff.mpr (by decide)
    have hm := mul_le_mul_of_nonneg_right hnat (mul_nonneg (inv_nonneg (le_of_lt h256p)) (inv_nonneg (le_of_lt h8p)))
    have hc1 := mul_inv_cancel (ne_of_lt h256p).symm
    have hc2 := mul_inv_cancel (ne_of_lt h8p).symm
    rw [div_eq_mul_inv, div_eq_mul_inv]; grind
  have hD_sp : (ofNat 5 / ofNat 4) ^ D ≤ (ofNat 3125 / ofNat 1024) ^ (D / 5) * t ^ 3 := by
    have hD_eq : D = 5 * (D / 5) + D % 5 := by omega
    conv => lhs; rw [hD_eq, pow_add_spf, pow_mul_spf]
    have h55 : (ofNat 5 / ofNat 4) ^ 5 = ofNat 3125 / ofNat 1024 := by
      have h4p : (0 : EReal) < ofNat 4 := ofNat_pos (by decide)
      have h1024p : (0 : EReal) < ofNat 1024 := ofNat_pos (by decide)
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_pow_spf, ← ofNat_pow_spf 5 5]
      have h5eq : (5 ^ 5 : Nat) = 3125 := by decide
      rw [h5eq]; congr 1
      have h1 : ofNat 1024 * inv (ofNat 4) ^ 5 = 1 := by
        have h4eq : (ofNat 1024 : EReal) = ofNat 4 ^ 5 := by rw [← ofNat_pow_spf 4 5]
        rw [h4eq, ← mul_pow_spf, mul_inv_cancel (ne_of_lt h4p).symm, one_pow_spf]
      have hc := mul_inv_cancel (ne_of_lt h1024p).symm
      grind
    rw [h55]
    exact mul_le_mul_of_nonneg_left hrem_le (pow_nonneg_spf (div_nonneg (ofNat_nonneg 3125) (ofNat_nonneg 1024)) (D / 5))
  have hsum2 : t ^ (3 * (D / 5)) * sumRangeR (D + 1) (fun k =>
        if 5 * (k + shift) ≥ 3 * D then ofNat (binomNat D k) * ((1 : EReal) / 2) ^ D else 0) ≤
      t ^ (shift + 3) * (ofNat 3125 / ofNat 1024) ^ (D / 5) := by
    refine le_trans hsum ?_
    have hm := mul_le_mul_of_nonneg_left hD_sp (pow_nonneg_spf (le_of_lt ht_pos) shift)
    rw [pow_add_spf]; grind
  -- Multiply by `(inv (t^3))^(D/5) = (ofNat 8 / ofNat 27)^(D/5)`!
  have ht3_eq : t ^ 3 = ofNat 27 / ofNat 8 := by
    dsimp only [t]
    have h2p : (0 : EReal) < ofNat 2 := ofNat_pos (by decide)
    have h8p : (0 : EReal) < ofNat 8 := ofNat_pos (by decide)
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_pow_spf, ← ofNat_pow_spf 3 3]
    have h3eq : (3 ^ 3 : Nat) = 27 := by decide
    rw [h3eq]; congr 1
    have h1 : ofNat 8 * inv (ofNat 2) ^ 3 = 1 := by
      have h2eq : (ofNat 8 : EReal) = ofNat 2 ^ 3 := by rw [← ofNat_pow_spf 2 3]
      rw [h2eq, ← mul_pow_spf, mul_inv_cancel (ne_of_lt h2p).symm, one_pow_spf]
    have hc := mul_inv_cancel (ne_of_lt h8p).symm
    grind
  have hcancel : (ofNat 8 / ofNat 27) * (ofNat 27 / ofNat 8) = 1 := by
    have hc8 := mul_inv_cancel (ne_of_lt (ofNat_pos (by decide : 0 < 8))).symm
    have hc27 := mul_inv_cancel (ne_of_lt (ofNat_pos (by decide : 0 < 27))).symm
    rw [div_eq_mul_inv, div_eq_mul_inv]; grind
  have hprod : (ofNat 8 / ofNat 27) * (ofNat 3125 / ofNat 1024) = ofNat 3125 / ofNat 3456 := by
    have h1024 : (ofNat 1024 : EReal) = ofNat 8 * ofNat 128 := by rw [← ofNat_mul]
    have h3456 : (ofNat 3456 : EReal) = ofNat 27 * ofNat 128 := by rw [← ofNat_mul]
    have hc8 := mul_inv_cancel (ne_of_lt (ofNat_pos (by decide : 0 < 8))).symm
    have hc27 := mul_inv_cancel (ne_of_lt (ofNat_pos (by decide : 0 < 27))).symm
    have hc128 := mul_inv_cancel (ne_of_lt (ofNat_pos (by decide : 0 < 128))).symm
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, h1024, h3456, inv_mul_rev, inv_mul_rev]; grind
  have hm := mul_le_mul_of_nonneg_left hsum2
    (pow_nonneg_spf (div_nonneg (ofNat_nonneg 8) (ofNat_nonneg 27)) (D / 5))
  have hL_simp : (ofNat 8 / ofNat 27) ^ (D / 5) * (t ^ (3 * (D / 5)) *
        sumRangeR (D + 1) (fun k => if 5 * (k + shift) ≥ 3 * D then ofNat (binomNat D k) * ((1 : EReal) / 2) ^ D else 0)) =
      sumRangeR (D + 1) (fun k => if 5 * (k + shift) ≥ 3 * D then ofNat (binomNat D k) * ((1 : EReal) / 2) ^ D else 0) := by
    rw [← EReal.mul_assoc, pow_mul_spf, ht3_eq, ← mul_pow_spf, hcancel, one_pow_spf, EReal.one_mul]
  have hR_simp : (ofNat 8 / ofNat 27) ^ (D / 5) * (t ^ (shift + 3) * (ofNat 3125 / ofNat 1024) ^ (D / 5)) =
      t ^ (shift + 3) * (ofNat 3125 / ofNat 3456) ^ (D / 5) := by
    have h1 : (ofNat 8 / ofNat 27) ^ (D / 5) * (t ^ (shift + 3) * (ofNat 3125 / ofNat 1024) ^ (D / 5)) =
        t ^ (shift + 3) * ((ofNat 8 / ofNat 27) ^ (D / 5) * (ofNat 3125 / ofNat 1024) ^ (D / 5)) := by grind
    rw [h1, ← mul_pow_spf, hprod]
  rwa [hL_simp, hR_simp] at hm

/-- **Exact Rational Pair-Step MGF at `z = 4/3` (`sumRangeR_pair_mgf_4_3`)**:
    For EVERY truncation `R : Nat`:
      `∑_{s < R} (1/2)^(s + 1) * s * (4/3)^(s + 1) ≤ 4`!
    Used in Regime 3 to bound the `2*M + 2`-pair overflow probability `P(∑ (s_i + 1) ≥ T) ≤ 4^(2*M + 2) * (3/4)^T`! -/
theorem sumRangeR_pair_mgf_4_3 (R : Nat) :
    sumRangeR R (fun s => ((1 : EReal) / 2) ^ (s + 1) * ofNat s * (ofNat 4 / ofNat 3) ^ (s + 1)) ≤ ofNat 4 := by
  have h2e : (2 : EReal) = ofNat 2 := rfl
  have h23_eq : ((1 : EReal) / 2) * (ofNat 4 / ofNat 3) = ofNat 2 / ofNat 3 := by
    have hc2 : (2 : EReal) * inv 2 = 1 := mul_inv_cancel (ne_of_lt (ofNat_pos (by decide : 0 < 2))).symm
    have h42 : (ofNat 4 : EReal) = 2 * 2 := by rw [h2e, ← ofNat_mul]
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, h42, ← h2e]; grind
  have h23_nn : (0 : EReal) ≤ ofNat 2 / ofNat 3 := div_nonneg (ofNat_nonneg 2) (ofNat_nonneg 3)
  have hgeom23 : ∀ m, sumRangeR m (fun a => (ofNat 2 / ofNat 3) ^ (a + 1)) ≤ 2 := by
    intro m
    -- Exact telescoping: `(1/3) * ∑_{a < m} (2/3)^(a+1) = (2/3) * (1 - (2/3)^m) ≤ 2/3`!
    have htel : (ofNat 1 / ofNat 3) * sumRangeR m (fun a => (ofNat 2 / ofNat 3) ^ (a + 1)) =
        (ofNat 2 / ofNat 3) * (1 - (ofNat 2 / ofNat 3) ^ m) := by
      induction m with
      | zero =>
        rw [sumRangeR_zero, EReal.mul_zero]; change _ = (ofNat 2 / ofNat 3) * (1 - 1); grind
      | succ m ih =>
        rw [sumRangeR_succ, EReal.mul_add, ih]
        have h13 : (ofNat 1 / ofNat 3 : EReal) = 1 - ofNat 2 / ofNat 3 := by
          have hc3 := mul_inv_cancel (ne_of_lt (ofNat_pos (by decide : 0 < 3))).symm
          have h3e : (ofNat 3 : EReal) = 1 + ofNat 2 := by rw [← ofNat_one, ← ofNat_add]
          rw [div_eq_mul_inv, div_eq_mul_inv, ofNat_one]; grind
        have hpow : (ofNat 2 / ofNat 3) ^ (m + 1) = (ofNat 2 / ofNat 3) ^ m * (ofNat 2 / ofNat 3) := rfl
        rw [h13, hpow]; grind
    have hle : (ofNat 1 / ofNat 3) * sumRangeR m (fun a => (ofNat 2 / ofNat 3) ^ (a + 1)) ≤ ofNat 2 / ofNat 3 := by
      rw [htel]
      have h1 : (1 : EReal) - (ofNat 2 / ofNat 3) ^ m ≤ 1 := by
        have := pow_nonneg_spf h23_nn m; grind
      have hm := mul_le_mul_of_nonneg_left h1 h23_nn
      rwa [EReal.mul_one] at hm
    have hm := mul_le_mul_of_nonneg_left hle (ofNat_nonneg 3)
    have hc3 := mul_inv_cancel (ne_of_lt (ofNat_pos (by decide : 0 < 3))).symm
    have hL : ofNat 3 * ((ofNat 1 / ofNat 3) * sumRangeR m (fun a => (ofNat 2 / ofNat 3) ^ (a + 1))) =
        sumRangeR m (fun a => (ofNat 2 / ofNat 3) ^ (a + 1)) := by
      rw [div_eq_mul_inv, ofNat_one]; grind
    have hR : ofNat 3 * (ofNat 2 / ofNat 3) = 2 := by rw [div_eq_mul_inv, ← h2e]; grind
    rwa [hL, hR] at hm
  have hrew : sumRangeR R (fun s => ((1 : EReal) / 2) ^ (s + 1) * ofNat s * (ofNat 4 / ofNat 3) ^ (s + 1)) =
      sumRangeR R (fun s => (ofNat 2 / ofNat 3) ^ (s + 1) * ofNat s) := by
    apply sumRangeR_congr; intro s _
    have h1 : ((1 : EReal) / 2) ^ (s + 1) * ofNat s * (ofNat 4 / ofNat 3) ^ (s + 1) =
        (((1 : EReal) / 2) ^ (s + 1) * (ofNat 4 / ofNat 3) ^ (s + 1)) * ofNat s := by grind
    rw [h1, ← mul_pow_spf, h23_eq]
  rw [hrew]
  -- Exact double-sum decomposition: `∑_{s < R} (2/3)^(s+1) * s ≤ (∑_{a1 < R} (2/3)^(a1+1)) * (∑_{a2 < R} (2/3)^(a2+1)) ≤ 2 * 2 = 4`!
  have hdecomp : sumRangeR R (fun s => (ofNat 2 / ofNat 3) ^ (s + 1) * ofNat s) =
      sumRangeR R (fun s => sumRangeR R (fun a1 =>
        if a1 < s then (ofNat 2 / ofNat 3) ^ (a1 + 1) * (ofNat 2 / ofNat 3) ^ (s - 1 - a1 + 1) else 0)) := by
    apply sumRangeR_congr; intro s hs
    have hsp : R = s + (R - s) := by omega
    conv => rhs; arg 1; rw [hsp]
    rw [sumRangeR_append_spf]
    have hL : sumRangeR s (fun a1 => if a1 < s then (ofNat 2 / ofNat 3) ^ (a1 + 1) * (ofNat 2 / ofNat 3) ^ (s - 1 - a1 + 1) else 0) =
        (ofNat 2 / ofNat 3) ^ (s + 1) * ofNat s := by
      have hpt : ∀ a1, a1 < s →
          (if a1 < s then (ofNat 2 / ofNat 3) ^ (a1 + 1) * (ofNat 2 / ofNat 3) ^ (s - 1 - a1 + 1) else 0) =
          (ofNat 2 / ofNat 3) ^ (s + 1) := fun a1 ha1 => by
        simp only [ha1, ↓reduceIte]; rw [← pow_add_spf]; congr 1; omega
      rw [sumRangeR_congr hpt, sumRangeR_const, EReal.mul_comm]
    have hZ : sumRangeR (R - s) (fun i => if s + i < s then (ofNat 2 / ofNat 3) ^ (s + i + 1) * (ofNat 2 / ofNat 3) ^ (s - 1 - (s + i) + 1) else 0) = 0 := by
      have hz : ∀ i, i < R - s → (if s + i < s then (ofNat 2 / ofNat 3) ^ (s + i + 1) * (ofNat 2 / ofNat 3) ^ (s - 1 - (s + i) + 1) else 0) = 0 := fun i _ => by
        have h : ¬ (s + i < s) := by omega
        simp only [h, ↓reduceIte]
      rw [sumRangeR_congr hz, sumRangeR_zero_fn]
    rw [hL, hZ, EReal.add_zero]
  rw [hdecomp, sumRangeR_swap_spf]
  have h1 : sumRangeR R (fun a1 => sumRangeR R (fun s =>
        if a1 < s then (ofNat 2 / ofNat 3) ^ (a1 + 1) * (ofNat 2 / ofNat 3) ^ (s - 1 - a1 + 1) else 0)) ≤
      sumRangeR R (fun a1 => (ofNat 2 / ofNat 3) ^ (a1 + 1) * sumRangeR R (fun a2 => (ofNat 2 / ofNat 3) ^ (a2 + 1))) := by
    apply sumRangeR_le; intro a1 ha1
    have hsp : R = (a1 + 1) + (R - (a1 + 1)) := by omega
    conv => lhs; arg 1; rw [hsp]
    rw [sumRangeR_append_spf]
    have hZ : sumRangeR (a1 + 1) (fun s => if a1 < s then (ofNat 2 / ofNat 3) ^ (a1 + 1) * (ofNat 2 / ofNat 3) ^ (s - 1 - a1 + 1) else 0) = 0 := by
      have hz : ∀ s, s < a1 + 1 → (if a1 < s then (ofNat 2 / ofNat 3) ^ (a1 + 1) * (ofNat 2 / ofNat 3) ^ (s - 1 - a1 + 1) else 0) = 0 := fun s _ => by
        have h : ¬ (a1 < s) := by omega
        simp only [h, ↓reduceIte]
      rw [sumRangeR_congr hz, sumRangeR_zero_fn]
    rw [hZ, EReal.zero_add]
    have hrew2 : sumRangeR (R - (a1 + 1)) (fun a2 => if a1 < a1 + 1 + a2 then (ofNat 2 / ofNat 3) ^ (a1 + 1) *
          (ofNat 2 / ofNat 3) ^ (a1 + 1 + a2 - 1 - a1 + 1) else 0) =
        (ofNat 2 / ofNat 3) ^ (a1 + 1) * sumRangeR (R - (a1 + 1)) (fun a2 => (ofNat 2 / ofNat 3) ^ (a2 + 1)) := by
      rw [← sumRangeR_mul_left]
      apply sumRangeR_congr; intro a2 _
      have hlt : a1 < a1 + 1 + a2 := by omega
      simp [hlt]
    rw [hrew2]
    exact mul_le_mul_of_nonneg_left
      (sumRangeR_mono_len_spf (by omega) fun a2 _ => pow_nonneg_spf h23_nn (a2 + 1))
      (pow_nonneg_spf h23_nn (a1 + 1))
  refine le_trans h1 ?_
  rw [sumRangeR_mul_right_spf]
  have hg := hgeom23 R
  have hgnn : 0 ≤ sumRangeR R (fun a => (ofNat 2 / ofNat 3) ^ (a + 1)) :=
    sumRangeR_nonneg fun a _ => pow_nonneg_spf h23_nn (a + 1)
  have h := mul_le_mul hg hg hgnn (ofNat_nonneg 2)
  have h4 : (2 : EReal) * 2 = ofNat 4 := by rw [h2e, ← ofNat_mul]
  rwa [h4] at h

end SuperpolyFourier
end CollatzMoonshot
