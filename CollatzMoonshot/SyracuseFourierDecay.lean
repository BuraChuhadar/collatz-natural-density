import CollatzMoonshot.Basic
import CollatzMoonshot.DensityZero
import CollatzMoonshot.ElemReal
import CollatzMoonshot.ElemTrig
import CollatzMoonshot.LogDensityTransport
import CollatzMoonshot.PureTvTaoBridge
import CollatzMoonshot.SyracuseEntropyCore
import CollatzMoonshot.SyracuseMixing

/-!
# CollatzMoonshot.SyracuseFourierDecay

Unconditional polynomial pointwise Fourier decay and Archimedean Weyl equidistribution
of the 3-adic Syracuse measures `syrProb n` on `ℤ/3^nℤ`, together with the exact
Fourier-`L²` bridge to `PureTvTaoBridge.DyadicTvSummable` and Tao's almost-bounded
Collatz orbit theorem.

## Main Results (all 100% unconditional, zero Mathlib, zero `sorry`, zero custom axioms)

1. **`geomWalk_l2_mix` / `geomWalk_linf_mix`** (Fourier spectral mixing of `geomWalkNum`):
   Upgrades the Doeblin mixing bound of `SyracuseMixing.lean` (`t ≫ 2^L`) to the exact
   quadratic spectral gap (`t ≫ L² log L`):
   `∑_{r < L} (geomWalkProb L m r - 1 / L)² ≤ (1 / (1 + 8 / L²))^m`.

2. **`syrProb_le_two_thirds_pow` & `syrE2_le_two_pow`**:
   `∀ k s, syrProb k s ≤ (2 / 3)^k` and `3^k * ∑_{s < 3^k} (syrProb k s)² ≤ 2^k`.

3. **`syrFourier_one_step` & `syrFourier_split_normSq_le`**:
   Exact 1-step transfer operator for `syrFourier n ξ := dft (3^n) (syrProb n) ξ`,
   yielding the exact `m`-step convexity splitting:
   `normSq (syrFourier (k + m) ξ) ≤ ∑_{r < 2*3^(k-1)} geomWalkProb (2*3^(k-1)) m r * normSq (syrFourier k (inv2^r * ξ))`.

4. **`syrFourier_poly_decay_unconditional`**:
   `∃ C > 0, ∀ n ≥ 1, ∀ ξ, ξ % 3 ≠ 0 → (normSq (syrFourier n ξ)) ^ 10 ≤ C / ofNat n`.
   (Pointwise `O(n^{-1/20})` decay of `|syrFourier n ξ|` uniformly over all `3 ∤ ξ`.)

5. **`syrFourier_archimedean_poly_decay` & `syrFourier_archimedean_tendsto_zero`**:
   For every nonzero integer frequency `ξ ≥ 1`, `syrFourier n ξ = syrFourier (n - v3 ξ) (ξ / 3^(v3 ξ))`
   for all `n > v3 ξ`, giving unconditional polynomial Weyl equidistribution of
   `(Syr_n mod 3^n) / 3^n` on `[0, 1)`.

6. **`syrTV_sq_le_fourier_l2` & `fourier_l2_summable_implies_tao_almost_bounded`**:
   Exact Parseval bridge bounding `(syrTV m n)²` by the shell Fourier `L²` energy
   `∑_{r=m+1}^n ∑_{ξ < 3^r, ξ % 3 ≠ 0} normSq (syrFourier r ξ)`, directly plugged into
   `PureTvTaoBridge.dyadic_tv_summable_implies_tao_almost_bounded`.
-/

namespace CollatzMoonshot
namespace SyracuseFourierDecay

open EReal
open ElemTrig
open ElemTrig.EComplex
open SyracuseEntropy

/-! ### Part 0: Tiny Arithmetic & Summation Helpers -/

private theorem div_lt_of_lt_mul {a b c : EReal} (hb : 0 < b) (h : a < c * b) : a / b < c := by
  have hm := mul_lt_mul_of_pos_right h (inv_pos hb)
  have hcan := mul_inv_cancel (ne_of_lt hb).symm
  rw [div_eq_mul_inv]; grind

private theorem one_div_le_one_div {a b : EReal} (ha : 0 < a) (hab : a ≤ b) :
    (1 : EReal) / b ≤ 1 / a := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hab (le_of_lt (inv_pos hb))) (le_of_lt (inv_pos ha))
  have hca := mul_inv_cancel (ne_of_lt ha).symm
  have hcb := mul_inv_cancel (ne_of_lt hb).symm
  simp only [div_eq_mul_inv]; grind

private theorem two_pow_mod3_ne_zero (r : Nat) : 2 ^ r % 3 ≠ 0 := by
  induction r with
  | zero => decide
  | succ r ih => rw [Nat.pow_succ]; omega

private theorem nat_mul_mod_left (a b n : Nat) : ((a % n) * b) % n = (a * b) % n := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private theorem nat_mul_mod_right (a b n : Nat) : (a * (b % n)) % n = (a * b) % n := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private theorem pow3_pos_sfd (n : Nat) : 0 < 3 ^ n := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ]; omega

private theorem pow2_ge_two {L : Nat} (hL : 1 ≤ L) : 2 ≤ 2 ^ L := by
  have h1 : 2 ^ 1 ≤ 2 ^ L := Nat.pow_le_pow_right (by decide : 0 < 2) hL
  simpa using h1

private theorem pow2_sub_one_pos {L : Nat} (hL : 1 ≤ L) : 0 < 2 ^ L - 1 := by
  have := pow2_ge_two hL; omega

private theorem one_pow_ereal (n : Nat) : (1 : EReal) ^ n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => change (1 : EReal) ^ n * 1 = 1; rw [ih, EReal.mul_one]

private theorem mul_pow_ereal (a b : EReal) (n : Nat) : (a * b) ^ n = a ^ n * b ^ n := by
  induction n with
  | zero => exact (EReal.mul_one 1).symm
  | succ n ih => change (a * b) ^ n * (a * b) = (a ^ n * a) * (b ^ n * b); rw [ih]; grind

private theorem sq_eq_pow2 (x : EReal) : x * x = x ^ 2 := by
  change x * x = (1 * x) * x; rw [EReal.one_mul]

private theorem scale_scale_c (a b : EReal) (z : EComplex) :
    scale a (scale b z) = scale (a * b) z :=
  EComplex.ext (by change a * (b * z.re) = (a * b) * z.re; grind)
               (by change a * (b * z.im) = (a * b) * z.im; grind)

private theorem scale_zero_right_c (a : EReal) : scale a (0 : EComplex) = 0 :=
  EComplex.ext (by change a * 0 = 0; exact EReal.mul_zero a)
               (by change a * 0 = 0; exact EReal.mul_zero a)

private theorem sub_zero_c (z : EComplex) : z - 0 = z :=
  EComplex.ext (by change z.re - 0 = z.re; grind)
               (by change z.im - 0 = z.im; grind)

private theorem sumRange_congr_nat {N : Nat} {a b : Nat → Nat}
    (h : ∀ i, i < N → a i = b i) : sumRange N a = sumRange N b := by
  induction N with
  | zero => rfl
  | succ N ih => simp only [sumRange]; rw [ih (fun i hi => h i (by omega)), h N (by omega)]

private theorem sumRange_shift1_nat (N : Nat) (h : Nat → Nat) :
    sumRange (N + 1) h = h 0 + sumRange N (fun i => h (i + 1)) := by
  induction N with
  | zero => simp [sumRange]
  | succ N ih =>
    change sumRange (N + 1) h + h (N + 1) = h 0 + (sumRange N (fun i => h (i + 1)) + h (N + 1))
    rw [ih]; omega

private theorem sumRange_rev_nat (K : Nat) (f : Nat → Nat) :
    sumRange K (fun i => f (K - 1 - i)) = sumRange K f := by
  induction K with
  | zero => rfl
  | succ K ih =>
    rw [sumRange_shift1_nat K (fun i => f (K + 1 - 1 - i))]
    have hcon : sumRange K (fun i => f (K + 1 - 1 - (i + 1))) = sumRange K (fun i => f (K - 1 - i)) :=
      sumRange_congr_nat fun i _ => congrArg f (by omega)
    rw [hcon, ih, sumRange, show K + 1 - 1 - 0 = K by omega, Nat.add_comm]

private theorem sumRange_mul_left_nat (N c : Nat) (f : Nat → Nat) :
    c * sumRange N f = sumRange N (fun i => c * f i) := by
  induction N with
  | zero => simp [sumRange]
  | succ N ih => simp only [sumRange, Nat.mul_add, ih]

private theorem nat_le_pow3_mul3 (t : Nat) : t ≤ 3 ^ (3 * t) := by
  induction t with
  | zero => decide
  | succ t ih => rw [Nat.mul_add, Nat.pow_add]; have := pow3_pos_sfd (3 * t); omega

private theorem bernoulli_ge {x : EReal} (hx : 0 ≤ x) (n : Nat) :
    1 + ofNat n * x ≤ (1 + x) ^ n := by
  induction n with
  | zero => rw [ofNat_zero, EReal.zero_mul, EReal.add_zero]; exact le_refl 1
  | succ n ih =>
    change 1 + ofNat (n + 1) * x ≤ (1 + x) ^ n * (1 + x)
    have h1x : (0 : EReal) ≤ 1 + x := by grind
    have hm := mul_le_mul_of_nonneg_right ih h1x
    have hsq : 0 ≤ ofNat n * (x * x) := mul_nonneg (ofNat_nonneg n) (sq_nonneg x)
    rw [ofNat_add, ofNat_one]
    have hexp : (1 + ofNat n * x) * (1 + x) = 1 + (ofNat n + 1) * x + ofNat n * (x * x) := by
      rw [EReal.add_mul, EReal.mul_add, EReal.mul_add]; grind
    rw [hexp] at hm; grind

private theorem pow_add_ereal (x : EReal) (a b : Nat) : x ^ (a + b) = x ^ a * x ^ b := by
  induction b with
  | zero => rw [Nat.add_zero]; change x ^ a = x ^ a * 1; exact (EReal.mul_one _).symm
  | succ b ih =>
    rw [Nat.add_succ]
    change x ^ (a + b) * x = x ^ a * (x ^ b * x)
    rw [ih]; grind

private theorem pow_mul_ereal (x : EReal) (a b : Nat) : x ^ (a * b) = (x ^ a) ^ b := by
  induction b with
  | zero => rw [Nat.mul_zero]; rfl
  | succ b ih =>
    rw [Nat.mul_succ, pow_add_ereal, ih]; rfl

private theorem pow_le_pow_of_le {a b : EReal} (ha : 0 ≤ a) (hab : a ≤ b) (n : Nat) :
    a ^ n ≤ b ^ n := by
  induction n with
  | zero => exact le_refl 1
  | succ n ih =>
    change a ^ n * a ≤ b ^ n * b
    exact mul_le_mul ih hab ha (le_trans (pow_nonneg ha n) ih)

private theorem pow_anti_of_le_one {a : EReal} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) {m n : Nat} (hmn : m ≤ n) :
    a ^ n ≤ a ^ m := by
  obtain ⟨d, rfl⟩ : ∃ d, n = m + d := ⟨n - m, by omega⟩
  rw [pow_add_ereal]
  have hd : a ^ d ≤ 1 := by
    have := pow_le_pow_of_le ha0 ha1 d
    rwa [one_pow_ereal d] at this
  have hm := mul_le_mul_of_nonneg_left hd (pow_nonneg ha0 m)
  rwa [EReal.mul_one] at hm

private theorem pow_pos_ereal {a : EReal} (ha : 0 < a) (n : Nat) : 0 < a ^ n := by
  induction n with
  | zero => exact zero_lt_one
  | succ n ih => change 0 < a ^ n * a; exact mul_pos ih ha

private theorem pow_div_ereal (a b : EReal) (n : Nat) : (a / b) ^ n = a ^ n / b ^ n := by
  induction n with
  | zero =>
    change (1 : EReal) = 1 / 1; exact (div_self (by grind)).symm
  | succ n ih =>
    change (a / b) ^ n * (a / b) = (a ^ n * a) / (b ^ n * b)
    rw [ih, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, inv_mul_rev]; grind

private theorem sumRangeR_inj_le (L M : Nat) (g : Nat → Nat) (f : Nat → EReal)
    (hg : ∀ r, r < L → g r < M)
    (hinj : ∀ r1 r2, r1 < L → r2 < L → g r1 = g r2 → r1 = r2)
    (hf : ∀ y, y < M → 0 ≤ f y) :
    sumRangeR L (fun r => f (g r)) ≤ sumRangeR M f := by
  have h1 : sumRangeR L (fun r => f (g r)) =
      sumRangeR L (fun r => sumRangeR M (fun y => if y = g r then f y else 0)) :=
    sumRangeR_congr fun r hr => (ElemTrig.sumRangeR_ite_eq M (g r) f (hg r hr)).symm
  rw [h1, sumRangeR_swap]
  apply sumRangeR_le; intro y hy
  by_cases hex : ∃ r0, r0 < L ∧ g r0 = y
  · obtain ⟨r0, hr0, hgr0⟩ := hex
    have hcongr : sumRangeR L (fun r => if y = g r then f y else 0) =
        sumRangeR L (fun r => if r = r0 then f y else 0) := by
      apply sumRangeR_congr; intro r hr
      split
      · next hyeq =>
        have hrr0 : r = r0 := hinj r r0 hr hr0 (hyeq.symm.trans hgr0.symm)
        split
        · rfl
        · next hne => exact absurd hrr0 hne
      · next hyne =>
        split
        · next hrr0 => exact absurd (by rw [hrr0, hgr0]) hyne
        · rfl
    rw [hcongr, ElemTrig.sumRangeR_ite_eq L r0 (fun _ => f y) hr0]
    exact le_refl _
  · have hzero : sumRangeR L (fun r => if y = g r then f y else 0) =
        sumRangeR L (fun _ => 0) := by
      apply sumRangeR_congr; intro r hr
      have hne : y ≠ g r := fun h => hex ⟨r, hr, h.symm⟩
      simp only [hne, ↓reduceIte]
    rw [hzero, sumRangeR_zero_fn]
    exact hf y hy

private theorem eChar_mul_scale {M c k : Nat} (hc : 0 < c) (hM : 0 < M) :
    eChar (c * M) (c * k) = eChar M k := by
  unfold eChar
  have hc_pos : (0 : EReal) < ofNat c := ofNat_pos hc
  have hM_pos : (0 : EReal) < ofNat M := ofNat_pos hM
  have hc_can := mul_inv_cancel (ne_of_lt hc_pos).symm
  have harg : 2 * epi * ofNat (c * k) / ofNat (c * M) = 2 * epi * ofNat k / ofNat M := by
    rw [ofNat_mul, ofNat_mul, div_eq_mul_inv, div_eq_mul_inv, inv_mul_rev]; grind
  rw [harg]

/-! ### Part 1: Exact Fourier Spectral Mixing of `geomWalkNum` on `ℤ/Lℤ` -/

/-- Normalized single step of the folded `Geom(1/2)` walk on `ℤ/Lℤ`. -/
noncomputable def geomStepProb (L r : Nat) : EReal :=
  ofNat (geomStepNum L r) / ofNat (2 ^ L - 1)

/-- Normalized `m`-step distribution of the folded `Geom(1/2)` walk on `ℤ/Lℤ`. -/
noncomputable def geomWalkProb (L m r : Nat) : EReal :=
  ofNat (geomWalkNum L m r) / ofNat ((2 ^ L - 1) ^ m)

theorem geomStepProb_nonneg (L r : Nat) : 0 ≤ geomStepProb L r :=
  div_nonneg (ofNat_nonneg _) (ofNat_nonneg _)

theorem geomWalkProb_nonneg (L m r : Nat) : 0 ≤ geomWalkProb L m r :=
  div_nonneg (ofNat_nonneg _) (ofNat_nonneg _)

theorem geomWalkProb_sum_one {L : Nat} (hL : 1 ≤ L) (m : Nat) :
    sumRangeR L (geomWalkProb L m) = 1 := by
  unfold geomWalkProb
  rw [sumRangeR_congr (fun r _ => div_eq_mul_inv _ _), sumRangeR_mul_right,
      sumRangeR_ofNat, sumRange_geomWalkNum L m hL]
  have hpos : (0 : EReal) < ofNat ((2 ^ L - 1) ^ m) :=
    ofNat_pos (Nat.pow_pos (pow2_sub_one_pos hL))
  exact mul_inv_cancel (ne_of_lt hpos).symm

theorem geomStepProb_sum_one {L : Nat} (hL : 1 ≤ L) :
    sumRangeR L (geomStepProb L) = 1 := by
  have h1 := geomWalkProb_sum_one hL 1
  have hcongr : sumRangeR L (geomWalkProb L 1) = sumRangeR L (geomStepProb L) := by
    apply sumRangeR_congr; intro r hr
    unfold geomWalkProb geomStepProb
    have hnum : geomWalkNum L 1 r = geomStepNum L r := by
      simp only [geomWalkNum]
      have hterm : ∀ s, s < L →
          (if s = 0 then 1 else 0) * geomStepNum L ((r + L - s) % L) =
          if s = 0 then geomStepNum L r else 0 := by
        intro s _
        by_cases hs : s = 0
        · subst hs; simp only [↓reduceIte, Nat.one_mul, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
        · simp only [hs, ↓reduceIte, Nat.zero_mul]
      have hsum : sumRange L (fun s => (if s = 0 then 1 else 0) * geomStepNum L ((r + L - s) % L)) =
          sumRange L (fun s => if s = 0 then geomStepNum L r else 0) := by
        have hcon : ∀ N (f g : Nat → Nat), (∀ i, i < N → f i = g i) → sumRange N f = sumRange N g := by
          intro N f g h; induction N with
          | zero => rfl
          | succ N ih => simp only [sumRange]; rw [ih (fun i hi => h i (by omega)), h N (by omega)]
        exact hcon L _ _ hterm
      rw [hsum]
      have hite : ∀ N, 1 ≤ N → sumRange N (fun s => if s = 0 then geomStepNum L r else 0) = geomStepNum L r := by
        intro N hN; induction N with
        | zero => omega
        | succ N ih =>
          simp only [sumRange]
          cases N with
          | zero => simp [sumRange]
          | succ N' =>
            rw [ih (by omega)]; have hne : N' + 1 ≠ 0 := by omega
            simp only [hne, ↓reduceIte, Nat.add_zero]
      exact hite L hL
    rw [hnum, Nat.pow_one]
  rwa [hcongr] at h1

/-- **Exact Closed-Form DFT of `geomStepProb L`**:
    `(ofEReal 2 - eChar L ξ) * dft L (geomStepProb L) ξ = eChar L ξ`. -/
theorem geomStepProb_dft_eq {L : Nat} (hL : 1 ≤ L) (ξ : Nat) :
    (ofEReal 2 - eChar L ξ) * dft L (geomStepProb L) ξ = eChar L ξ := by
  let ω := eChar L ξ
  have hω_pow : ∀ r, eChar L (ξ * r) = ω ^ r := fun r => eChar_mul L ξ r
  have hωL : ω ^ L = 1 := by rw [← eChar_mul, Nat.mul_comm, ← eChar_mod (by omega), Nat.mul_mod_right, eChar_zero]
  let g : Nat → EComplex := fun r => scale (ofNat (2 ^ (L - r))) (ω ^ r)
  let S : EComplex := sumRangeC L (fun r => scale (ofNat (geomStepNum L r)) (ω ^ r))
  have hS_eq : S = sumRangeC L (fun j => g (j + 1)) := by
    cases L with
    | zero => omega
    | succ M =>
      dsimp only [S]
      rw [sumRangeC_shift1 M, sumRangeC_succ M (fun j => g (j + 1)), EComplex.add_comm]
      congr 1
      dsimp only [g, geomStepNum]; simp only [↓reduceIte, Nat.sub_self, Nat.pow_zero, hωL, pow_zero]
  have htele : (ofEReal 2 - ω) * S = scale (ofNat (2 ^ L - 1)) ω := by
    rw [hS_eq, EComplex.sub_mul, ← sumRangeC_mul_left, ← sumRangeC_mul_left]
    cases L with
    | zero => omega
    | succ M =>
      rw [sumRangeC_shift1 M (fun j => ofEReal 2 * g (j + 1)),
          sumRangeC_succ M (fun j => ω * g (j + 1))]
      have hmatch : sumRangeC M (fun j => ofEReal 2 * g (j + 1 + 1)) =
          sumRangeC M (fun j => ω * g (j + 1)) := by
        apply sumRangeC_congr; intro j hj
        dsimp only [g]
        have h2R : (2 : EReal) = ofNat 2 := rfl
        rw [← scale_eq_mul, scale_scale_c, h2R, ← ofNat_mul]
        have h2pow : 2 * 2 ^ (M + 1 - (j + 1 + 1)) = 2 ^ (M + 1 - (j + 1)) := by
          have hexp : M + 1 - (j + 1) = (M + 1 - (j + 1 + 1)) + 1 := by omega
          rw [hexp, Nat.pow_succ, Nat.mul_comm]
        rw [h2pow]
        have hmulw : ω * scale (ofNat (2 ^ (M + 1 - (j + 1)))) (ω ^ (j + 1)) =
            scale (ofNat (2 ^ (M + 1 - (j + 1)))) (ω ^ (j + 1 + 1)) := by
          rw [scale_eq_mul, scale_eq_mul, ← EComplex.mul_assoc,
              EComplex.mul_comm ω (ofEReal _), EComplex.mul_assoc,
              EComplex.mul_comm ω (ω ^ (j + 1)), ← pow_succ ω (j + 1)]
        exact hmulw.symm
      rw [hmatch]
      have hcancel : ∀ A B C : EComplex, (A + B) - (B + C) = A - C := fun A B C =>
        EComplex.ext (by change (A.re + B.re) - (B.re + C.re) = A.re - C.re; grind)
                     (by change (A.im + B.im) - (B.im + C.im) = A.im - C.im; grind)
      rw [hcancel]
      have hg1 : ofEReal 2 * g 1 = scale (ofNat (2 ^ (M + 1))) ω := by
        have h2R : (2 : EReal) = ofNat 2 := rfl
        dsimp only [g]; rw [← scale_eq_mul, scale_scale_c, h2R, ← ofNat_mul]
        have h2pow : 2 * 2 ^ (M + 1 - 1) = 2 ^ (M + 1) := by
          rw [show M + 1 - 1 = M by omega, Nat.pow_succ, Nat.mul_comm]
        have hω1 : ω ^ 1 = ω := by change (1 : EComplex) * ω = ω; exact EComplex.one_mul ω
        rw [h2pow, hω1]
      have hgL : ω * g (M + 1) = scale (ofNat 1) ω := by
        dsimp only [g]; rw [Nat.sub_self, Nat.pow_zero, hωL, ofNat_one, scale_one, EComplex.mul_one]
        exact (scale_one ω).symm
      rw [hg1, hgL]
      have hge1 : 1 ≤ 2 ^ (M + 1) := Nat.two_pow_pos _
      have hsubR : ofNat (2 ^ (M + 1)) - ofNat 1 = ofNat (2 ^ (M + 1) - 1) := by
        have hadd : ofNat (2 ^ (M + 1) - 1) + ofNat 1 = ofNat (2 ^ (M + 1)) := by
          rw [← ofNat_add, show 2 ^ (M + 1) - 1 + 1 = 2 ^ (M + 1) by omega]
        grind
      exact EComplex.ext
        (by change ofNat (2 ^ (M + 1)) * ω.re - ofNat 1 * ω.re = ofNat (2 ^ (M + 1) - 1) * ω.re
            rw [← EReal.sub_mul, hsubR])
        (by change ofNat (2 ^ (M + 1)) * ω.im - ofNat 1 * ω.im = ofNat (2 ^ (M + 1) - 1) * ω.im
            rw [← EReal.sub_mul, hsubR])
  -- Divide `htele` by `2^L - 1 > 0`
  have hdft_eq : dft L (geomStepProb L) ξ = scale (inv (ofNat (2 ^ L - 1))) S := by
    unfold dft geomStepProb
    dsimp only [S]
    rw [← sumRangeC_scale]
    apply sumRangeC_congr; intro r _
    rw [hω_pow r, div_eq_mul_inv, scale_scale_c, EReal.mul_comm]
  rw [hdft_eq, scale_eq_mul, ← EComplex.mul_assoc, EComplex.mul_comm (ofEReal 2 - ω) (ofEReal _),
      EComplex.mul_assoc, htele, ← scale_eq_mul, scale_scale_c]
  have hpos : (0 : EReal) < ofNat (2 ^ L - 1) := ofNat_pos (pow2_sub_one_pos hL)
  have hcan : inv (ofNat (2 ^ L - 1)) * ofNat (2 ^ L - 1) = 1 := by
    rw [EReal.mul_comm]; exact mul_inv_cancel (ne_of_lt hpos).symm
  rw [hcan, scale_one]

/-- Exact spectral gap bound on the single-step Fourier multiplier of `geomStepProb L`:
    for `L ≥ 2` and `1 ≤ ξ < L`, `normSq (dft L (geomStepProb L) ξ) ≤ 1 / (1 + 8 / L²)`. -/
theorem geomStepProb_dft_normSq_le {L ξ : Nat} (hL : 2 ≤ L) (hξ1 : 1 ≤ ξ) (hξL : ξ < L) :
    normSq (dft L (geomStepProb L) ξ) ≤ 1 / (1 + 8 / (ofNat L * ofNat L)) := by
  have hprod := congrArg normSq (geomStepProb_dft_eq (L := L) (by omega) ξ)
  rw [normSq_mul, eChar_normSq] at hprod
  have hnorm_ge : 1 + 8 / (ofNat L * ofNat L) ≤ normSq (ofEReal 2 - eChar L ξ) := by
    have hns : normSq (ofEReal 2 - eChar L ξ) = 1 + 4 * (1 - ecos (2 * epi * ofNat ξ / ofNat L)) := by
      have hu := eChar_normSq L ξ
      unfold normSq eChar ofEReal at *
      change (2 - ecos (2 * epi * ofNat ξ / ofNat L)) * (2 - ecos (2 * epi * ofNat ξ / ofNat L)) +
             (0 - esin (2 * epi * ofNat ξ / ofNat L)) * (0 - esin (2 * epi * ofNat ξ / ofNat L)) = _
      change ecos (2 * epi * ofNat ξ / ofNat L) * ecos (2 * epi * ofNat ξ / ofNat L) +
             esin (2 * epi * ofNat ξ / ofNat L) * esin (2 * epi * ofNat ξ / ofNat L) = 1 at hu
      grind
    rw [hns]
    have hcos := one_sub_ecos_ge hL hξ1 hξL
    have hm := mul_le_mul_of_nonneg_left hcos (by grind : (0 : EReal) ≤ 4)
    have h42 : 4 * ((2 : EReal) / (ofNat L * ofNat L)) = 8 / (ofNat L * ofNat L) := by
      simp only [div_eq_mul_inv]; grind
    rw [h42] at hm; grind
  have hLpos : (0 : EReal) < ofNat L * ofNat L := mul_pos (ofNat_pos (by omega)) (ofNat_pos (by omega))
  have hden_pos : (0 : EReal) < 1 + 8 / (ofNat L * ofNat L) :=
    lt_of_lt_of_le zero_lt_one (by have := div_nonneg (by grind : (0 : EReal) ≤ 8) (le_of_lt hLpos); grind)
  rw [le_div_iff hden_pos]
  have hm := mul_le_mul_of_nonneg_left hnorm_ge (normSq_nonneg (dft L (geomStepProb L) ξ))
  rw [EReal.mul_comm (normSq (dft L (geomStepProb L) ξ)) (normSq _), hprod] at hm
  exact hm

/-- Exact convolution identity for `geomWalkProb L (m + 1)`. -/
theorem geomWalkProb_succ_eq_conv {L : Nat} (hL : 1 ≤ L) (m z : Nat) (hz : z < L) :
    geomWalkProb L (m + 1) z =
      sumRangeR L (fun x => sumRangeR L (fun y =>
        if (x + y) % L = z then geomWalkProb L m x * geomStepProb L y else 0)) := by
  have hinner : ∀ x, x < L →
      sumRangeR L (fun y => if (x + y) % L = z then geomWalkProb L m x * geomStepProb L y else 0) =
      geomWalkProb L m x * geomStepProb L ((z + L - x) % L) := by
    intro x hx
    have hiff : ∀ y, y < L → ((x + y) % L = z ↔ y = (z + L - x) % L) := by
      intro y hy
      constructor
      · intro hmod
        by_cases hxz : x ≤ z
        · have hsub : (z + L - x) % L = z - x := by
            have : z + L - x = (z - x) + L := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hsub]
          by_cases hlt : x + y < L
          · rw [Nat.mod_eq_of_lt hlt] at hmod; omega
          · have h1 : x + y = (x + y - L) + L := by omega
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hmod; omega
        · have hsub : (z + L - x) % L = z + L - x := Nat.mod_eq_of_lt (by omega)
          rw [hsub]
          by_cases hlt : x + y < L
          · rw [Nat.mod_eq_of_lt hlt] at hmod; omega
          · have h1 : x + y = (x + y - L) + L := by omega
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hmod; omega
      · intro hy_eq; rw [hy_eq]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have hsum : x + (z + L - x) = z + L := by omega
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hz]
    have hcongr : sumRangeR L (fun y => if (x + y) % L = z then geomWalkProb L m x * geomStepProb L y else 0) =
        sumRangeR L (fun y => if y = (z + L - x) % L then geomWalkProb L m x * geomStepProb L y else 0) := by
      apply sumRangeR_congr; intro y hy
      split
      · next h2 =>
        have h1 : y = (z + L - x) % L := (hiff y hy).mp h2
        split
        · rfl
        · next hne => exact absurd h1 hne
      · next h2 =>
        split
        · next h1 => exact absurd ((hiff y hy).mpr h1) h2
        · rfl
    rw [hcongr, ElemTrig.sumRangeR_ite_eq L ((z + L - x) % L) _ (Nat.mod_lt _ (by omega))]
  rw [sumRangeR_congr hinner]
  unfold geomWalkProb geomStepProb
  simp only [geomWalkNum]
  have hden : ofNat ((2 ^ L - 1) ^ (m + 1)) = ofNat ((2 ^ L - 1) ^ m) * ofNat (2 ^ L - 1) := by
    rw [Nat.pow_succ, ofNat_mul]
  rw [hden, div_eq_mul_inv, inv_mul_rev, ← sumRangeR_ofNat, ← sumRangeR_mul_right]
  apply sumRangeR_congr; intro x _
  rw [ofNat_mul, div_eq_mul_inv, div_eq_mul_inv]; grind

/-- Exact `m`-th power DFT formula for `geomWalkProb L m`. -/
theorem geomWalkProb_dft_eq_pow {L : Nat} (hL : 1 ≤ L) (m ξ : Nat) :
    dft L (geomWalkProb L m) ξ = (dft L (geomStepProb L) ξ) ^ m := by
  induction m with
  | zero =>
    unfold dft geomWalkProb geomWalkNum
    have hcongr : sumRangeC L (fun x => scale (ofNat (if x = 0 then 1 else 0) / ofNat ((2 ^ L - 1) ^ 0)) (eChar L (ξ * x))) =
        sumRangeC L (fun x => if x = 0 then 1 else 0) := by
      apply sumRangeC_congr; intro x _
      by_cases hx : x = 0
      · subst hx; simp only [↓reduceIte, Nat.pow_zero, Nat.mul_zero, eChar_zero]
        have h1 : ofNat 1 / ofNat 1 = (1 : EReal) := by rw [ofNat_one]; exact div_self (by grind)
        rw [h1, scale_one]
      · simp only [hx, ↓reduceIte, ofNat_zero, div_eq_mul_inv, EReal.zero_mul, scale_zero]
    rw [hcongr]
    cases L with
    | zero => omega
    | succ M =>
      rw [sumRangeC_shift1 M]
      have htail : sumRangeC M (fun j => if j + 1 = 0 then (1 : EComplex) else 0) =
          sumRangeC M (fun _ => 0) :=
        sumRangeC_congr fun j _ => by simp only [show j + 1 ≠ 0 by omega, ↓reduceIte]
      rw [htail, sumRangeC_zero_fn, EComplex.add_zero]; simp only [↓reduceIte]; rfl
  | succ m ih =>
    have hcongr : dft L (geomWalkProb L (m + 1)) ξ =
        dft L (fun z => sumRangeR L (fun x => sumRangeR L (fun y =>
          if (x + y) % L = z then geomWalkProb L m x * geomStepProb L y else 0))) ξ := by
      unfold dft
      exact sumRangeC_congr fun z hz => by rw [geomWalkProb_succ_eq_conv hL m z hz]
    rw [hcongr, dft_conv (by omega), ih, pow_succ]

/-- **Exact `L²` Fourier Mixing of `geomWalkProb L m` on `ℤ/Lℤ`**:
    `∑_{r < L} (geomWalkProb L m r - 1 / L)² ≤ (1 / (1 + 8 / L²))^m`. -/
theorem geomWalk_l2_mix {L : Nat} (hL : 2 ≤ L) (m : Nat) :
    sumRangeR L (fun r => (geomWalkProb L m r - 1 / ofNat L) * (geomWalkProb L m r - 1 / ofNat L)) ≤
      (1 / (1 + 8 / (ofNat L * ofNat L))) ^ m := by
  let f : Nat → EReal := fun r => geomWalkProb L m r - 1 / ofNat L
  have hpar := parseval_dft (by omega : 0 < L) f
  have hdft0 : dft L f 0 = 0 := by
    unfold dft f
    apply EComplex.ext
    · rw [sumRangeC_re]
      have hc : sumRangeR L (fun x => (scale (geomWalkProb L m x - 1 / ofNat L) (eChar L (0 * x))).re) =
          sumRangeR L (fun x => geomWalkProb L m x - 1 / ofNat L) := by
        apply sumRangeR_congr; intro x _
        rw [Nat.zero_mul, eChar_zero, scale_re, one_re, EReal.mul_one]
      rw [hc, sumRangeR_sub, geomWalkProb_sum_one (by omega), sumRangeR_const]
      have hcan := mul_inv_cancel (ne_of_lt (ofNat_pos (by omega : 0 < L))).symm
      rw [div_eq_mul_inv, EReal.one_mul, hcan, zero_re]; grind
    · rw [sumRangeC_im]
      have hc : sumRangeR L (fun x => (scale (geomWalkProb L m x - 1 / ofNat L) (eChar L (0 * x))).im) =
          sumRangeR L (fun _ => 0) := by
        apply sumRangeR_congr; intro x _
        rw [Nat.zero_mul, eChar_zero, scale_im, one_im, EReal.mul_zero]
      rw [hc, sumRangeR_zero_fn]; rfl
  have hdft_nz : ∀ ξ, 1 ≤ ξ → ξ < L → dft L f ξ = dft L (geomWalkProb L m) ξ := by
    intro ξ hξ1 hξL
    unfold dft f
    have hsplit : sumRangeC L (fun x => scale (geomWalkProb L m x - 1 / ofNat L) (eChar L (ξ * x))) =
        sumRangeC L (fun x => scale (geomWalkProb L m x) (eChar L (ξ * x))) -
        scale (1 / ofNat L) (sumRangeC L (fun x => eChar L (ξ * x))) := by
      rw [← sumRangeC_scale]
      apply EComplex.ext
      · rw [sub_re, sumRangeC_re, sumRangeC_re, sumRangeC_re, ← sumRangeR_sub]
        apply sumRangeR_congr; intro x _
        rw [scale_re, scale_re, scale_re, EReal.sub_mul]
      · rw [sub_im, sumRangeC_im, sumRangeC_im, sumRangeC_im, ← sumRangeR_sub]
        apply sumRangeR_congr; intro x _
        rw [scale_im, scale_im, scale_im, EReal.sub_mul]
    rw [hsplit, sumRangeC_eChar_ortho (by omega)]
    have hmod : ξ % L ≠ 0 := by rw [Nat.mod_eq_of_lt hξL]; omega
    simp only [hmod, ↓reduceIte, scale_zero_right_c, sub_zero_c]
  have hsum_le : sumRangeR L (fun ξ => normSq (dft L f ξ)) ≤
      ofNat L * (1 / (1 + 8 / (ofNat L * ofNat L))) ^ m := by
    let B : EReal := (1 / (1 + 8 / (ofNat L * ofNat L))) ^ m
    have hB_nn : 0 ≤ B := by
      dsimp only [B]
      have hLpos : (0 : EReal) < ofNat L * ofNat L := mul_pos (ofNat_pos (by omega)) (ofNat_pos (by omega))
      have hden_nn : (0 : EReal) ≤ 1 + 8 / (ofNat L * ofNat L) := by
        have := div_nonneg (by grind : (0 : EReal) ≤ 8) (le_of_lt hLpos); grind
      exact pow_nonneg (div_nonneg (by grind) hden_nn) m
    have hpt : ∀ ξ, ξ < L → normSq (dft L f ξ) ≤ B := by
      intro ξ hξ
      by_cases h0 : ξ = 0
      · subst h0; rw [hdft0, normSq_zero]; exact hB_nn
      · rw [hdft_nz ξ (by omega) hξ, geomWalkProb_dft_eq_pow (by omega), normSq_pow]
        exact pow_le_pow_of_le (normSq_nonneg _) (geomStepProb_dft_normSq_le hL (by omega) hξ) m
    exact le_trans (sumRangeR_le hpt) (by rw [sumRangeR_const]; exact le_refl _)
  rw [hpar] at hsum_le
  have hLpos : (0 : EReal) < ofNat L := ofNat_pos (by omega)
  have hinv := inv_pos hLpos
  have hcan := mul_inv_cancel (ne_of_lt hLpos).symm
  have hm := mul_le_mul_of_nonneg_left hsum_le (le_of_lt hinv)
  grind

/-! ### Part 2: Elementary `ℓ^∞` and `L²` Energy Bounds on `syrProb` -/

/-- **Pointwise `ℓ^∞` Bound on `syrProb`**: `syrProb k s ≤ (2 / 3)^k` for all `k, s`. -/
theorem syrProb_le_two_thirds_pow (k : Nat) :
    ∀ s, s < 3 ^ k → syrProb k s ≤ ((2 : EReal) / 3) ^ k := by
  induction k with
  | zero =>
    intro s _
    rw [syrProb_zero_eq]; change (if s = 0 then (1 : EReal) else 0) ≤ 1
    split <;> grind
  | succ k ih =>
    let M := 3 ^ (k + 1)
    let C : EReal := ((2 : EReal) / 3) ^ k
    have h2step : ∀ s, s < M →
        syrProb (k + 1) s ≤ ((1 : EReal) / 4) * syrProb (k + 1) ((4 * s) % M) + ((1 : EReal) / 2) * C := by
      intro s _
      let s1 := (2 * s) % M
      have h1 := syrProb_two_term k s
      have h2 := syrProb_two_term k s1
      have hs2_eq : (2 * s1) % M = (4 * s) % M := by
        dsimp only [s1]
        rw [Nat.mul_mod 2 ((2 * s) % M), Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc]
      rw [hs2_eq] at h2
      let b1 : EReal := if s1 % 3 = 1 then syrProb k (s1 / 3) else 0
      let b2 : EReal := if ((4 * s) % M) % 3 = 1 then syrProb k (((4 * s) % M) / 3) else 0
      have hb1_le : b1 ≤ C := by
        dsimp only [b1]; split
        · exact ih (s1 / 3) (by
            have hlt : s1 < 3 ^ (k + 1) := Nat.mod_lt _ (pow3_pos_sfd (k + 1))
            have hp : 3 ^ (k + 1) = 3 ^ k * 3 := Nat.pow_succ 3 k
            omega)
        · exact pow_nonneg (div_nonneg (by grind) (by grind)) k
      have hb2_le : b2 ≤ C := by
        dsimp only [b2]; split
        · exact ih (((4 * s) % M) / 3) (by
            have hlt : (4 * s) % M < 3 ^ (k + 1) := Nat.mod_lt _ (pow3_pos_sfd (k + 1))
            have hp : 3 ^ (k + 1) = 3 ^ k * 3 := Nat.pow_succ 3 k
            omega)
        · exact pow_nonneg (div_nonneg (by grind) (by grind)) k
      have hcomb : ((1 : EReal) / 4) * b2 + ((1 : EReal) / 2) * b1 ≤ ((1 : EReal) / 2) * C := by
        have h3dvd : M = 3 * 3 ^ k := by dsimp only [M]; rw [Nat.pow_succ, Nat.mul_comm]
        have hs1_mod3 : s1 % 3 = (2 * s) % 3 := by
          dsimp only [s1]; rw [h3dvd, Nat.mod_mul_right_mod]
        have hs2_mod3 : ((4 * s) % M) % 3 = (4 * s) % 3 := by
          rw [h3dvd, Nat.mod_mul_right_mod]
        by_cases hc1 : s1 % 3 = 1
        · have hc2 : ((4 * s) % M) % 3 ≠ 1 := by omega
          have hb2_0 : b2 = 0 := by dsimp only [b2]; simp only [hc2, ↓reduceIte]
          rw [hb2_0, EReal.mul_zero, EReal.zero_add]
          exact mul_le_mul_of_nonneg_left hb1_le (div_nonneg (by grind) (by grind))
        · have hb1_0 : b1 = 0 := by dsimp only [b1]; simp only [hc1, ↓reduceIte]
          rw [hb1_0, EReal.mul_zero, EReal.add_zero]
          have h14_12 : (1 : EReal) / 4 ≤ (1 : EReal) / 2 := by
            have h4 := mul_inv_cancel (x := (4 : EReal)) (by grind)
            have h2 := mul_inv_cancel (x := (2 : EReal)) (by grind)
            rw [div_le_iff (by grind : (0 : EReal) < 4)]
            have : ((1 : EReal) / 2) * 4 = 2 := by rw [div_eq_mul_inv]; grind
            rw [this]; grind
          have hb2_nn : 0 ≤ b2 := by
            dsimp only [b2]; split
            · exact syrProb_nonneg _ _
            · exact le_refl 0
          exact le_trans (mul_le_mul_of_nonneg_right h14_12 hb2_nn)
                         (mul_le_mul_of_nonneg_left hb2_le (div_nonneg (by grind) (by grind)))
      have h14 : ((1 : EReal) / 2) * ((1 : EReal) / 2) = (1 : EReal) / 4 := by
        have h4eq : (4 : EReal) = 2 * 2 := by grind
        simp only [div_eq_mul_inv, h4eq, inv_mul_rev]; grind
      change syrProb (k + 1) s = ((1 : EReal) / 2) * syrProb (k + 1) s1 + ((1 : EReal) / 2) * b1 at h1
      change syrProb (k + 1) s1 = ((1 : EReal) / 2) * syrProb (k + 1) ((4 * s) % M) + ((1 : EReal) / 2) * b2 at h2
      rw [h1, h2]
      have hexp : ((1 : EReal) / 2) * (((1 : EReal) / 2) * syrProb (k + 1) ((4 * s) % M) + ((1 : EReal) / 2) * b2) +
          ((1 : EReal) / 2) * b1 =
          ((1 : EReal) / 4) * syrProb (k + 1) ((4 * s) % M) + (((1 : EReal) / 4) * b2 + ((1 : EReal) / 2) * b1) := by
        rw [EReal.mul_add, ← EReal.mul_assoc, ← EReal.mul_assoc, h14]; grind
      rw [hexp]; grind
    -- Iterate `h2step` `t` times along `s ↦ 4^t * s % M`:
    have hiter : ∀ t s, s < M →
        syrProb (k + 1) s ≤ ((1 : EReal) / 4) ^ t * syrProb (k + 1) ((4 ^ t * s) % M) +
          (1 - ((1 : EReal) / 4) ^ t) * (((2 : EReal) / 3) * C) := by
      intro t
      induction t with
      | zero =>
        intro s hs
        rw [Nat.pow_zero, Nat.one_mul, Nat.mod_eq_of_lt hs]
        change syrProb (k + 1) s ≤ 1 * syrProb (k + 1) s + (1 - 1) * _
        grind
      | succ t iht =>
        intro s hs
        have hs1 := h2step s hs
        have hs_lt : (4 * s) % M < M := Nat.mod_lt _ (pow3_pos_sfd (k + 1))
        have ih1 := iht ((4 * s) % M) hs_lt
        have hmod : (4 ^ t * ((4 * s) % M)) % M = (4 ^ (t + 1) * s) % M := by
          rw [Nat.mul_mod (4 ^ t), Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc, ← Nat.pow_succ]
        rw [hmod] at ih1
        have h14_nn : (0 : EReal) ≤ (1 : EReal) / 4 := div_nonneg (by grind) (by grind)
        have hm := mul_le_mul_of_nonneg_left ih1 h14_nn
        have hcomb := le_trans hs1 (by grind : ((1 : EReal) / 4) * syrProb (k + 1) ((4 * s) % M) + ((1 : EReal) / 2) * C ≤
          ((1 : EReal) / 4) * (((1 : EReal) / 4) ^ t * syrProb (k + 1) ((4 ^ (t + 1) * s) % M) +
            (1 - ((1 : EReal) / 4) ^ t) * (((2 : EReal) / 3) * C)) + ((1 : EReal) / 2) * C)
        have hpow_step : ((1 : EReal) / 4) * ((1 : EReal) / 4) ^ t = ((1 : EReal) / 4) ^ (t + 1) := by
          change ((1 : EReal) / 4) * ((1 : EReal) / 4) ^ t = ((1 : EReal) / 4) ^ t * ((1 : EReal) / 4); grind
        have hcoef : ((1 : EReal) / 4) * ((1 - ((1 : EReal) / 4) ^ t) * (((2 : EReal) / 3) * C)) +
            ((1 : EReal) / 2) * C =
            (1 - ((1 : EReal) / 4) ^ (t + 1)) * (((2 : EReal) / 3) * C) := by
          rw [← hpow_step]
          have h4 := mul_inv_cancel (x := (4 : EReal)) (by grind)
          have h3 := mul_inv_cancel (x := (3 : EReal)) (by grind)
          have h2 := mul_inv_cancel (x := (2 : EReal)) (by grind)
          have h16 : ((1 : EReal) / 4) * ((2 : EReal) / 3) + (1 : EReal) / 2 = (2 : EReal) / 3 := by
            -- Multiply both sides by 12: 2 + 6 = 8
            have h12 : ((((1 : EReal) / 4) * ((2 : EReal) / 3) + (1 : EReal) / 2) * 12) = ((2 : EReal) / 3) * 12 := by
              simp only [div_eq_mul_inv]; rw [EReal.add_mul]
              have ht1 : (1 * inv 4 * (2 * inv 3)) * 12 = 2 := by
                have : (12 : EReal) = 4 * 3 := by grind
                rw [this]; grind
              have ht2 : (1 * inv 2) * 12 = 6 := by
                have : (12 : EReal) = 2 * 6 := by grind
                rw [this]; grind
              have ht3 : (2 * inv 3) * 12 = 8 := by
                have : (12 : EReal) = 3 * 4 := by grind
                rw [this]; grind
              rw [ht1, ht2, ht3]; grind
            have h12c := mul_inv_cancel (x := (12 : EReal)) (by grind)
            have := congrArg (fun u => u * inv 12) h12; grind
          have hL : ((1 : EReal) / 4) * ((1 - ((1 : EReal) / 4) ^ t) * (((2 : EReal) / 3) * C)) + ((1 : EReal) / 2) * C =
              (((1 : EReal) / 4) * ((2 : EReal) / 3) + (1 : EReal) / 2) * C -
              (((1 : EReal) / 4) * ((1 : EReal) / 4) ^ t) * (((2 : EReal) / 3) * C) := by
            rw [EReal.sub_mul, EReal.mul_sub, EReal.add_mul]; grind
          rw [hL, h16, EReal.sub_mul]; grind
        have hRHS : ((1 : EReal) / 4) * (((1 : EReal) / 4) ^ t * syrProb (k + 1) ((4 ^ (t + 1) * s) % M) +
            (1 - ((1 : EReal) / 4) ^ t) * (((2 : EReal) / 3) * C)) + ((1 : EReal) / 2) * C =
            ((1 : EReal) / 4) ^ (t + 1) * syrProb (k + 1) ((4 ^ (t + 1) * s) % M) +
            (1 - ((1 : EReal) / 4) ^ (t + 1)) * (((2 : EReal) / 3) * C) := by
          rw [EReal.mul_add, ← EReal.mul_assoc, hpow_step, EReal.add_assoc, hcoef]
        rwa [hRHS] at hcomb
    -- Specialize to `t = 3^k`: `4^(3^k) = 2^(2 * 3^k) ≡ 1 (mod 3^(k+1))`!
    intro s hs
    have hcycle := hiter (3 ^ k) s hs
    have h4mod : 4 ^ (3 ^ k) % M = 1 := by
      have h4eq : 4 ^ (3 ^ k) = 2 ^ (2 * 3 ^ k) := by
        rw [Nat.pow_mul]
      rw [h4eq]; exact two_pow_phi_mod_pow3 k
    have hs_back : (4 ^ (3 ^ k) * s) % M = s := by
      rw [Nat.mul_mod, h4mod, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hs]
    rw [hs_back] at hcycle
    let α : EReal := ((1 : EReal) / 4) ^ (3 ^ k)
    have hα_lt1 : α < 1 := by
      have hge1 : 1 ≤ 3 ^ k := pow3_pos_sfd k
      have h14_nn : (0 : EReal) ≤ (1 : EReal) / 4 := div_nonneg (by grind) (by grind)
      have h14_le1 : (1 : EReal) / 4 ≤ 1 := by rw [div_le_iff (by grind : (0 : EReal) < 4)]; grind
      have hle := pow_anti_of_le_one h14_nn h14_le1 hge1
      have h14_lt1 : ((1 : EReal) / 4) ^ 1 < 1 := by
        change (1 : EReal) * (1 / 4) < 1; rw [EReal.one_mul]
        exact div_lt_of_lt_mul (by grind : (0 : EReal) < 4) (by grind)
      exact lt_of_le_of_lt hle h14_lt1
    have h1α_pos : 0 < 1 - α := sub_pos.mpr hα_lt1
    have hfact : (1 - α) * syrProb (k + 1) s ≤ (1 - α) * (((2 : EReal) / 3) * C) := by
      dsimp only [α] at *; grind
    have hmul := mul_le_mul_of_nonneg_left hfact (le_of_lt (inv_pos h1α_pos))
    have hcan := mul_inv_cancel (ne_of_lt h1α_pos).symm
    have hfin : syrProb (k + 1) s ≤ ((2 : EReal) / 3) * C := by grind
    have hpow_eq : ((2 : EReal) / 3) * C = ((2 : EReal) / 3) ^ (k + 1) := by
      dsimp only [C]; change ((2 : EReal) / 3) * ((2 : EReal) / 3) ^ k = ((2 : EReal) / 3) ^ k * ((2 : EReal) / 3); grind
    rwa [hpow_eq] at hfin

/-- **Exact `L²` Energy Bound on `syrProb`**: `3^k * ∑_{s < 3^k} (syrProb k s)² ≤ 2^k`. -/
theorem syrE2_le_two_pow (k : Nat) :
    ofNat (3 ^ k) * sumRangeR (3 ^ k) (fun s => syrProb k s * syrProb k s) ≤ (2 : EReal) ^ k := by
  have hsum : sumRangeR (3 ^ k) (fun s => syrProb k s * syrProb k s) ≤ ((2 : EReal) / 3) ^ k := by
    have hle : sumRangeR (3 ^ k) (fun s => syrProb k s * syrProb k s) ≤
        sumRangeR (3 ^ k) (fun s => ((2 : EReal) / 3) ^ k * syrProb k s) :=
      sumRangeR_le fun s hs => mul_le_mul_of_nonneg_right (syrProb_le_two_thirds_pow k s hs) (syrProb_nonneg k s)
    rw [sumRangeR_mul_left, syrProb_sum_one k, EReal.mul_one] at hle
    exact hle
  have hm := mul_le_mul_of_nonneg_left hsum (ofNat_nonneg (3 ^ k))
  have hcancel : ofNat (3 ^ k) * ((2 : EReal) / 3) ^ k = (2 : EReal) ^ k := by
    rw [pow_div_ereal, ofNat_pow]
    have h3 : (ofNat 3 : EReal) = 3 := rfl
    rw [h3, div_eq_mul_inv]
    have hpos : (0 : EReal) < (3 : EReal) ^ k := pow_pos_ereal (by grind) k
    have hcan := mul_inv_cancel (ne_of_lt hpos).symm
    grind
  rwa [hcancel] at hm

/-! ### Part 3: Exact Fourier Transfer Operator & `m`-Step Convexity Splitting -/

/-- Exact Fourier transform of the `n`-step Syracuse measure on `ℤ/3^nℤ`. -/
noncomputable def syrFourier (n ξ : Nat) : EComplex :=
  dft (3 ^ n) (syrProb n) ξ

/-- Multiplicative inverse of `2` modulo `3^(n+1)`: `inv2Pow3 n = 2^(2 * 3^n - 1) % 3^(n+1)`. -/
def inv2Pow3 (n : Nat) : Nat :=
  2 ^ (2 * 3 ^ n - 1) % 3 ^ (n + 1)

theorem two_mul_inv2Pow3_mod (n : Nat) :
    (2 * inv2Pow3 n) % 3 ^ (n + 1) = 1 := by
  unfold inv2Pow3
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  have hpos : 1 ≤ 2 * 3 ^ n := by have := pow3_pos_sfd n; omega
  have h2pow : 2 * 2 ^ (2 * 3 ^ n - 1) = 2 ^ (2 * 3 ^ n) := by
    rw [Nat.mul_comm, ← Nat.pow_succ]
    exact congrArg (2 ^ ·) (by omega)
  rw [h2pow]
  exact two_pow_phi_mod_pow3 n

theorem inv2Pow3_pow_phi_mod (n : Nat) :
    (inv2Pow3 n) ^ (2 * 3 ^ n) % 3 ^ (n + 1) = 1 := by
  unfold inv2Pow3
  have hmod_pow : ∀ k, (2 ^ (2 * 3 ^ n - 1) % 3 ^ (n + 1)) ^ k % 3 ^ (n + 1) =
      (2 ^ (2 * 3 ^ n - 1)) ^ k % 3 ^ (n + 1) := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      rw [Nat.pow_succ _ k, Nat.pow_succ _ k, Nat.mul_mod, ih, Nat.mod_mod, ← Nat.mul_mod]
  rw [hmod_pow, ← Nat.pow_mul, Nat.mul_comm (2 * 3 ^ n - 1), Nat.pow_mul]
  have hpow1 : ∀ e, (2 ^ (2 * 3 ^ n)) ^ e % 3 ^ (n + 1) = 1 := by
    intro e; induction e with
    | zero =>
      rw [Nat.pow_zero]; exact Nat.mod_eq_of_lt (by have := pow3_pos_sfd n; rw [Nat.pow_succ]; omega)
    | succ e ih =>
      rw [Nat.pow_succ _ e, Nat.mul_mod, ih, two_pow_phi_mod_pow3 n, Nat.one_mul]
      exact Nat.mod_eq_of_lt (by have := pow3_pos_sfd n; rw [Nat.pow_succ]; omega)
  exact hpow1 (2 * 3 ^ n - 1)

theorem inv2Pow3_mod_smaller {j n : Nat} (hjn : j ≤ n) :
    inv2Pow3 n % 3 ^ (j + 1) = inv2Pow3 j := by
  have hdvd : 3 ^ (j + 1) ∣ 3 ^ (n + 1) := by
    obtain ⟨d, hd⟩ : ∃ d, n + 1 = (j + 1) + d := ⟨n - j, by omega⟩
    exact ⟨3 ^ d, by rw [hd, Nat.pow_add]⟩
  obtain ⟨q, hq⟩ := hdvd
  have h1 : (2 * inv2Pow3 n) % 3 ^ (j + 1) = 1 := by
    have h := two_mul_inv2Pow3_mod n
    have hmod : (2 * inv2Pow3 n) % 3 ^ (n + 1) % 3 ^ (j + 1) = (2 * inv2Pow3 n) % 3 ^ (j + 1) := by
      rw [hq]; exact Nat.mod_mul_right_mod _ _ q
    rw [← hmod, h]
    exact Nat.mod_eq_of_lt (by have := pow3_pos_sfd j; rw [Nat.pow_succ]; omega)
  have h2 := two_mul_inv2Pow3_mod j
  have ha_lt : inv2Pow3 j < 3 ^ (j + 1) := Nat.mod_lt _ (pow3_pos_sfd (j + 1))
  calc inv2Pow3 n % 3 ^ (j + 1)
      = (1 * inv2Pow3 n) % 3 ^ (j + 1) := by rw [Nat.one_mul]
    _ = ((2 * inv2Pow3 j) % 3 ^ (j + 1) * inv2Pow3 n) % 3 ^ (j + 1) := by rw [h2]
    _ = ((2 * inv2Pow3 j) * inv2Pow3 n) % 3 ^ (j + 1) := by
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    _ = (inv2Pow3 j * (2 * inv2Pow3 n)) % 3 ^ (j + 1) := by
          congr 1; rw [Nat.mul_comm 2 (inv2Pow3 j), Nat.mul_assoc]
    _ = (inv2Pow3 j * ((2 * inv2Pow3 n) % 3 ^ (j + 1))) % 3 ^ (j + 1) :=
          (nat_mul_mod_right _ _ _).symm
    _ = inv2Pow3 j % 3 ^ (j + 1) := by rw [h1, Nat.mul_one]
    _ = inv2Pow3 j := Nat.mod_eq_of_lt ha_lt

theorem syrFourier_normSq_le_one (n ξ : Nat) : normSq (syrFourier n ξ) ≤ 1 := by
  unfold syrFourier dft
  have hcs := normSq_sumRangeC_scale_le (3 ^ n) (syrProb n) (fun s => eChar (3 ^ n) (ξ * s))
    (fun s _ => syrProb_nonneg n s)
  rw [syrProb_sum_one n, EReal.one_mul] at hcs
  have hcongr : sumRangeR (3 ^ n) (fun s => syrProb n s * normSq (eChar (3 ^ n) (ξ * s))) = 1 := by
    rw [sumRangeR_congr (fun s _ => by rw [eChar_normSq, EReal.mul_one]), syrProb_sum_one n]
  rwa [hcongr] at hcs

theorem syrFourier_mod (n ξ : Nat) : syrFourier n (ξ % 3 ^ n) = syrFourier n ξ :=
  dft_mod (pow3_pos_sfd n) (syrProb n) ξ

/-- **Exact 2-Term Fourier Recurrence of `syrProb`**:
    `ofEReal 2 * syrFourier (n + 1) ξ = syrFourier (n + 1) (inv2Pow3 n * ξ) +
      eChar (3^(n+1)) (inv2Pow3 n * ξ) * syrFourier n (inv2Pow3 n * ξ)`. -/
theorem syrFourier_two_term (n ξ : Nat) :
    ofEReal 2 * syrFourier (n + 1) ξ =
      syrFourier (n + 1) (inv2Pow3 n * ξ) +
      eChar (3 ^ (n + 1)) (inv2Pow3 n * ξ) * syrFourier n (inv2Pow3 n * ξ) := by
  let M := 3 ^ (n + 1)
  have hM : 0 < M := pow3_pos_sfd (n + 1)
  let a := inv2Pow3 n
  have h2a : (2 * a) % M = 1 := two_mul_inv2Pow3_mod n
  have h2_half : ∀ z : EReal, 2 * (((1 : EReal) / 2) * z) = z := fun z => by
    have := mul_inv_cancel (x := (2 : EReal)) (by grind)
    rw [div_eq_mul_inv]; grind
  -- Expand LHS using `syrProb_two_term`
  have hLHS : ofEReal 2 * syrFourier (n + 1) ξ =
      sumRangeC M (fun s => scale (syrProb (n + 1) ((2 * s) % M)) (eChar M (ξ * s))) +
      sumRangeC M (fun s => scale (if ((2 * s) % M) % 3 = 1 then syrProb n (((2 * s) % M) / 3) else 0) (eChar M (ξ * s))) := by
    unfold syrFourier dft
    rw [← sumRangeC_mul_left, ← sumRangeC_add]
    apply sumRangeC_congr; intro s _
    rw [← scale_eq_mul, scale_scale_c, syrProb_two_term n s, EReal.mul_add, h2_half, h2_half]
    exact EComplex.ext (by change (_ + _) * _ = _ * _ + _ * _; rw [EReal.add_mul])
                       (by change (_ + _) * _ = _ * _ + _ * _; rw [EReal.add_mul])
  rw [hLHS]
  -- Bijection `s ↦ (2 * s) % M` with inverse `t ↦ (a * t) % M`
  have hbij_left : ∀ s, s < M → (a * ((2 * s) % M)) % M = s := fun s hs => by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc, Nat.mul_comm a 2,
        Nat.mul_mod, h2a, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hs]
  have hbij_right : ∀ t, t < M → (2 * ((a * t) % M)) % M = t := fun t ht => by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc,
        Nat.mul_mod, h2a, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt ht]
  have heChar_inv : ∀ t, t < M → eChar M (ξ * ((a * t) % M)) = eChar M ((a * ξ) * t) := fun t _ => by
    rw [← eChar_mod hM (ξ * ((a * t) % M)), ← eChar_mod hM ((a * ξ) * t)]
    congr 1
    rw [Nat.mul_mod ξ ((a * t) % M), Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc, Nat.mul_comm ξ a]
  congr 1
  · -- First sum = `syrFourier (n + 1) (a * ξ)`
    have hreidx := sumRangeC_bij M (fun t => (a * t) % M) (fun s => (2 * s) % M)
      (fun s => scale (syrProb (n + 1) ((2 * s) % M)) (eChar M (ξ * s)))
      (fun _ _ => Nat.mod_lt _ hM) (fun _ _ => Nat.mod_lt _ hM) hbij_right hbij_left
    rw [← hreidx]; unfold syrFourier dft
    exact sumRangeC_congr fun t ht => by rw [hbij_right t ht, heChar_inv t ht]
  · -- Second sum = `eChar M (a * ξ) * syrFourier n (a * ξ)`
    have hreidx := sumRangeC_bij M (fun t => (a * t) % M) (fun s => (2 * s) % M)
      (fun s => scale (if ((2 * s) % M) % 3 = 1 then syrProb n (((2 * s) % M) / 3) else 0) (eChar M (ξ * s)))
      (fun _ _ => Nat.mod_lt _ hM) (fun _ _ => Nat.mod_lt _ hM) hbij_right hbij_left
    rw [← hreidx]
    have hsimp : sumRangeC M (fun t => scale (if ((2 * ((a * t) % M)) % M) % 3 = 1
          then syrProb n (((2 * ((a * t) % M)) % M) / 3) else 0) (eChar M (ξ * ((a * t) % M)))) =
        sumRangeC (3 ^ n * 3) (fun t => scale (if t % 3 = 1 then syrProb n (t / 3) else 0) (eChar M ((a * ξ) * t))) := by
      have hcon : sumRangeC M (fun t => scale (if ((2 * ((a * t) % M)) % M) % 3 = 1
            then syrProb n (((2 * ((a * t) % M)) % M) / 3) else 0) (eChar M (ξ * ((a * t) % M)))) =
          sumRangeC M (fun t => scale (if t % 3 = 1 then syrProb n (t / 3) else 0) (eChar M ((a * ξ) * t))) :=
        sumRangeC_congr fun t ht => by rw [hbij_right t ht, heChar_inv t ht]
      rw [hcon]; congr 1
    rw [hsimp]
    -- Split `sumRangeC (3^n * 3)` into `∑_{u < 3^n} (f(3u) + f(3u+1) + f(3u+2))`
    have hsplit3 : ∀ K (F : Nat → EComplex),
        sumRangeC (K * 3) F = sumRangeC K (fun u => F (3 * u) + F (3 * u + 1) + F (3 * u + 2)) := by
      intro K F; induction K with
      | zero => rfl
      | succ K ih =>
        have h3 : (K + 1) * 3 = K * 3 + 1 + 1 + 1 := by omega
        rw [h3, sumRangeC_succ, sumRangeC_succ, sumRangeC_succ, ih, sumRangeC_succ, Nat.mul_comm K 3]
        rw [EComplex.add_assoc (sumRangeC K _), EComplex.add_assoc (sumRangeC K _)]
    rw [hsplit3]
    unfold syrFourier dft
    rw [← sumRangeC_mul_left]
    apply sumRangeC_congr; intro u _
    have hm0 : (3 * u) % 3 ≠ 1 := by omega
    have hm1 : (3 * u + 1) % 3 = 1 := by omega
    have hm2 : (3 * u + 2) % 3 ≠ 1 := by omega
    have hd1 : (3 * u + 1) / 3 = u := by omega
    simp only [hm0, hm1, hm2, ↓reduceIte, hd1, scale_zero, EComplex.zero_add, EComplex.add_zero]
    rw [scale_eq_mul, scale_eq_mul, ← EComplex.mul_assoc,
        EComplex.mul_comm (eChar M (a * ξ)) (ofEReal _), EComplex.mul_assoc]
    congr 1
    rw [Nat.mul_add, Nat.mul_one, eChar_add, EComplex.mul_comm]
    congr 1
    have hM3 : M = 3 * 3 ^ n := by dsimp only [M]; rw [Nat.pow_succ, Nat.mul_comm]
    rw [hM3, ← Nat.mul_assoc, Nat.mul_comm (a * ξ) 3, Nat.mul_assoc]
    exact eChar_mul_scale (by decide : 0 < 3) (pow3_pos_sfd n)

/-- **Exact Closed-Form 1-Step Fourier Transfer Operator**:
    `syrFourier (n + 1) ξ = ∑_{r < 2*3^n} geomStepProb (2*3^n) r • (eChar (3^(n+1)) (a^r * ξ) * syrFourier n (a^r * ξ))`. -/
theorem syrFourier_one_step (n ξ : Nat) :
    syrFourier (n + 1) ξ =
      sumRangeC (2 * 3 ^ n) (fun r =>
        scale (geomStepProb (2 * 3 ^ n) r)
          (eChar (3 ^ (n + 1)) ((inv2Pow3 n) ^ r * ξ) * syrFourier n ((inv2Pow3 n) ^ r * ξ))) := by
  let M := 3 ^ (n + 1)
  let L := 2 * 3 ^ n
  let a := inv2Pow3 n
  let f : Nat → EComplex := fun η => syrFourier (n + 1) η
  let g : Nat → EComplex := fun η => eChar M η * syrFourier n η
  have hstep : ∀ η, ofEReal 2 * f η = f (a * η) + g (a * η) := fun η => syrFourier_two_term n η
  -- Unroll `j` times: `2^j * f ξ = f (a^j * ξ) + ∑_{t < j} 2^(j - 1 - t) • g (a^(t+1) * ξ)`
  have hunroll : ∀ j, scale (ofNat (2 ^ j)) (f ξ) =
      f (a ^ j * ξ) + sumRangeC j (fun t => scale (ofNat (2 ^ (j - 1 - t))) (g (a ^ (t + 1) * ξ))) := by
    intro j; induction j with
    | zero =>
      rw [Nat.pow_zero, Nat.pow_zero, Nat.one_mul, ofNat_one, scale_one, sumRangeC_zero, EComplex.add_zero]
    | succ j ih =>
      have h2R : (2 : EReal) = ofNat 2 := rfl
      have h2mul : scale (ofNat (2 ^ (j + 1))) (f ξ) = ofEReal 2 * scale (ofNat (2 ^ j)) (f ξ) := by
        rw [← scale_eq_mul, scale_scale_c, h2R, ← ofNat_mul, Nat.pow_succ, Nat.mul_comm]
      rw [h2mul, ih, EComplex.mul_add, hstep (a ^ j * ξ)]
      have hpow_a : a * (a ^ j * ξ) = a ^ (j + 1) * ξ := by
        rw [← Nat.mul_assoc, Nat.pow_succ, Nat.mul_comm a (a ^ j)]
      rw [hpow_a, EComplex.add_assoc]; congr 1
      rw [sumRangeC_succ, EComplex.add_comm]
      congr 1
      · rw [← sumRangeC_mul_left]
        apply sumRangeC_congr; intro t ht
        rw [← scale_eq_mul, scale_scale_c, h2R, ← ofNat_mul]
        have h2p : 2 * 2 ^ (j - 1 - t) = 2 ^ (j + 1 - 1 - t) := by
          have hexp : j + 1 - 1 - t = (j - 1 - t) + 1 := by omega
          rw [hexp, Nat.pow_succ, Nat.mul_comm]
        rw [h2p]
      · have h0 : j + 1 - 1 - j = 0 := by omega
        rw [h0, Nat.pow_zero, ofNat_one, scale_one]
  have hL_pos : 1 ≤ L := by dsimp only [L]; have := pow3_pos_sfd n; omega
  have hfull := hunroll L
  have haL_f : f (a ^ L * ξ) = f ξ := by
    dsimp only [f]
    rw [← syrFourier_mod (n + 1) (a ^ L * ξ), ← syrFourier_mod (n + 1) ξ]
    congr 1
    rw [Nat.mul_mod, inv2Pow3_pow_phi_mod n, Nat.one_mul, Nat.mod_mod]
  have haL_g : g (a ^ L * ξ) = g ξ := by
    dsimp only [g]
    have hM := pow3_pos_sfd (n + 1)
    have h3n := pow3_pos_sfd n
    have hmodM : (a ^ L * ξ) % M = ξ % M := by
      rw [Nat.mul_mod, inv2Pow3_pow_phi_mod n, Nat.one_mul, Nat.mod_mod]
    have hmodN : (a ^ L * ξ) % 3 ^ n = ξ % 3 ^ n := by
      have hM3 : M = 3 ^ n * 3 := Nat.pow_succ 3 n
      have h1 : (a ^ L * ξ) % M % 3 ^ n = (a ^ L * ξ) % 3 ^ n := by
        rw [hM3]; exact Nat.mod_mul_right_mod _ _ 3
      have h2 : ξ % M % 3 ^ n = ξ % 3 ^ n := by
        rw [hM3]; exact Nat.mod_mul_right_mod _ _ 3
      rw [← h1, hmodM, h2]
    congr 1
    · rw [← eChar_mod hM (a ^ L * ξ), hmodM, eChar_mod hM ξ]
    · rw [← syrFourier_mod n (a ^ L * ξ), hmodN, syrFourier_mod n ξ]
  rw [haL_f] at hfull
  have hsub : scale (ofNat (2 ^ L - 1)) (f ξ) =
      sumRangeC L (fun t => scale (ofNat (2 ^ (L - 1 - t))) (g (a ^ (t + 1) * ξ))) := by
    have h2L : ofNat (2 ^ L - 1) + 1 = ofNat (2 ^ L) := by
      have hge1 : 1 ≤ 2 ^ L := Nat.two_pow_pos L
      have : ofNat (2 ^ L - 1) + ofNat 1 = ofNat (2 ^ L) := by
        rw [← ofNat_add, show 2 ^ L - 1 + 1 = 2 ^ L by omega]
      exact this
    apply EComplex.ext
    · have hre := congrArg EComplex.re hfull
      rw [scale_re, add_re] at hre
      rw [scale_re]; grind
    · have him := congrArg EComplex.im hfull
      rw [scale_im, add_im] at him
      rw [scale_im]; grind
  -- Re-index `t ∈ [0, L)` to `r ∈ [0, L)` (`t = L - 1` becomes `r = 0`, `t < L - 1` becomes `r = t + 1`)
  have hreidx : sumRangeC L (fun t => scale (ofNat (2 ^ (L - 1 - t))) (g (a ^ (t + 1) * ξ))) =
      sumRangeC L (fun r => scale (ofNat (geomStepNum L r)) (g (a ^ r * ξ))) := by
    let fl : Nat → EComplex := fun t => scale (ofNat (2 ^ (L - 1 - t))) (g (a ^ (t + 1) * ξ))
    let fr : Nat → EComplex := fun r => scale (ofNat (geomStepNum L r)) (g (a ^ r * ξ))
    have hL1 : L = (L - 1) + 1 := by omega
    have hl : sumRangeC L fl = sumRangeC (L - 1) fl + fl (L - 1) := by
      conv => lhs; rw [hL1]; rw [sumRangeC_succ]
    have hr : sumRangeC L fr = fr 0 + sumRangeC (L - 1) (fun t => fr (t + 1)) := by
      conv => lhs; rw [hL1]; rw [sumRangeC_shift1]
    change sumRangeC L fl = sumRangeC L fr
    rw [hl, hr, EComplex.add_comm]
    congr 1
    · dsimp only [fl, fr, geomStepNum]
      have h0 : L - 1 - (L - 1) = 0 := Nat.sub_self _
      have hL_eq : (L - 1) + 1 = L := by omega
      simp only [↓reduceIte]
      rw [h0, hL_eq, Nat.pow_zero, Nat.pow_zero, Nat.one_mul, haL_g]
    · apply sumRangeC_congr; intro t ht
      dsimp only [fl, fr, geomStepNum]
      simp only [show t + 1 ≠ 0 by omega, ↓reduceIte]
      have hexp : L - 1 - t = L - (t + 1) := by omega
      rw [hexp]
  rw [hreidx] at hsub
  -- Multiply by `inv (ofNat (2^L - 1))`
  have hd_pos : (0 : EReal) < ofNat (2 ^ L - 1) := ofNat_pos (pow2_sub_one_pos hL_pos)
  have hcan : inv (ofNat (2 ^ L - 1)) * ofNat (2 ^ L - 1) = 1 := by
    rw [EReal.mul_comm]; exact mul_inv_cancel (ne_of_lt hd_pos).symm
  have hfin := congrArg (scale (inv (ofNat (2 ^ L - 1)))) hsub
  rw [scale_scale_c, hcan, scale_one, ← sumRangeC_scale] at hfin
  change f ξ = _
  rw [hfin]
  apply sumRangeC_congr; intro r _
  rw [scale_scale_c, EReal.mul_comm, ← div_eq_mul_inv]; rfl

/-- Folding identity for `geomStepProb`: projecting `geomStepProb (q * L)` modulo `L`
    recovers `geomStepProb L` identically! -/
theorem geomStepProb_fold {L q u : Nat} (hL : 1 ≤ L) (hq : 1 ≤ q) (hu : u < L) :
    sumRangeR q (fun b => geomStepProb (q * L) (b * L + u)) = geomStepProb L u := by
  -- Prove the exact Nat identity first: `(2^L - 1) * ∑_{b < q} geomStepNum (q*L) (b*L + u) = geomStepNum L u * (2^(q*L) - 1)`
  have hgeom : ∀ k : Nat, (2 ^ L - 1) * sumRange k (fun j => 2 ^ (j * L)) = 2 ^ (k * L) - 1 := by
    intro k; induction k with
    | zero => simp [sumRange]
    | succ k ih =>
      simp only [sumRange, Nat.mul_add, ih]
      have h1 : 1 ≤ 2 ^ (k * L) := Nat.two_pow_pos _
      have h2 : 1 ≤ 2 ^ L := Nat.two_pow_pos L
      have hexp : 2 ^ ((k + 1) * L) = 2 ^ L * 2 ^ (k * L) := by
        rw [Nat.add_mul, Nat.one_mul, Nat.pow_add, Nat.mul_comm]
      rw [hexp, Nat.mul_sub_right_distrib, Nat.one_mul]
      have hle : 2 ^ (k * L) ≤ 2 ^ L * 2 ^ (k * L) := by
        have := Nat.mul_le_mul_right (2 ^ (k * L)) h2; simpa using this
      omega
  have hsum_nat : sumRange q (fun b => geomStepNum (q * L) (b * L + u)) =
      geomStepNum L u * sumRange q (fun j => 2 ^ (j * L)) := by
    by_cases hu0 : u = 0
    · subst hu0
      have hg0 : geomStepNum L 0 = 1 := rfl
      rw [hg0, Nat.one_mul]
      -- LHS: `b = 0` gives `1 = 2^(0*L)`; `b ≥ 1` gives `2^((q - b) * L)`. Reverse sum matches `∑_{j < q} 2^(j * L)`!
      cases q with
      | zero => omega
      | succ q' =>
        rw [sumRange_shift1_nat q' (fun b => geomStepNum ((q' + 1) * L) (b * L + 0)),
            sumRange_shift1_nat q' (fun j => 2 ^ (j * L))]
        have h0L : geomStepNum ((q' + 1) * L) (0 * L + 0) = 1 := by simp [geomStepNum]
        have h0R : 2 ^ (0 * L) = 1 := by simp
        rw [h0L, h0R]; congr 1
        rw [← sumRange_rev_nat q' (fun i => 2 ^ ((i + 1) * L))]
        apply sumRange_congr_nat; intro i hi
        have hne : (i + 1) * L + 0 ≠ 0 := by have := Nat.mul_pos (show 0 < i + 1 by omega) hL; omega
        dsimp only [geomStepNum]; simp only [hne, ↓reduceIte]
        congr 1
        have hsub : (q' + 1) * L - ((i + 1) * L + 0) = (q' - 1 - i + 1) * L := by
          have hz : (i + 1) * L + 0 = (i + 1) * L := Nat.add_zero _
          rw [hz, ← Nat.sub_mul]; congr 1; omega
        exact hsub
    · have hgu : geomStepNum L u = 2 ^ (L - u) := by dsimp only [geomStepNum]; simp only [hu0, ↓reduceIte]
      rw [hgu]
      rw [← sumRange_rev_nat q (fun j => 2 ^ (j * L))]
      rw [sumRange_mul_left_nat]
      apply sumRange_congr_nat; intro b hb
      have hne : b * L + u ≠ 0 := by omega
      dsimp only [geomStepNum]; simp only [hne, ↓reduceIte, ← Nat.pow_add]
      congr 1
      have hsub : q * L - (b * L + u) = (L - u) + (q - 1 - b) * L := by
        have h1 : q * L = (b + 1 + (q - 1 - b)) * L := by congr 1; omega
        rw [h1, Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
      exact hsub
  have hnat_eq : (2 ^ L - 1) * sumRange q (fun b => geomStepNum (q * L) (b * L + u)) =
      geomStepNum L u * (2 ^ (q * L) - 1) := by
    rw [hsum_nat, Nat.mul_left_comm, hgeom q]
  have hR_eq := congrArg ofNat hnat_eq
  rw [ofNat_mul, ofNat_mul, ← sumRangeR_ofNat] at hR_eq
  have hdL_pos : (0 : EReal) < ofNat (2 ^ L - 1) := ofNat_pos (pow2_sub_one_pos hL)
  have hdqL_pos : (0 : EReal) < ofNat (2 ^ (q * L) - 1) :=
    ofNat_pos (pow2_sub_one_pos (by have := Nat.mul_pos hq hL; omega))
  have hc1 := mul_inv_cancel (ne_of_lt hdL_pos).symm
  have hc2 := mul_inv_cancel (ne_of_lt hdqL_pos).symm
  unfold geomStepProb
  rw [sumRangeR_congr (fun b _ => div_eq_mul_inv _ _), sumRangeR_mul_right, div_eq_mul_inv]
  grind

/-- **Exact `m`-Step Convexity Splitting Bound for `syrFourier`**:
    For every `k ≥ 1`, every `m : Nat`, and every frequency `ξ : Nat`, letting `L = 2 * 3^(k - 1)`:
    `normSq (syrFourier (k + m) ξ) ≤ ∑_{r < L} geomWalkProb L m r * normSq (syrFourier k ((inv2Pow3 (k - 1))^r * ξ))`. -/
theorem syrFourier_split_normSq_le {k : Nat} (hk : 1 ≤ k) (m : Nat) :
    ∀ ξ : Nat,
      normSq (syrFourier (k + m) ξ) ≤
        sumRangeR (2 * 3 ^ (k - 1)) (fun r =>
          geomWalkProb (2 * 3 ^ (k - 1)) m r *
            normSq (syrFourier k ((inv2Pow3 (k - 1)) ^ r * ξ))) := by
  let j := k - 1
  have hkj : k = j + 1 := by omega
  let L := 2 * 3 ^ j
  have hL_pos : 1 ≤ L := by dsimp only [L]; have := pow3_pos_sfd j; omega
  let a := inv2Pow3 j
  have hF_mod : ∀ r η, normSq (syrFourier k (a ^ (r % L) * η)) = normSq (syrFourier k (a ^ r * η)) := by
    intro r η
    congr 1
    rw [← syrFourier_mod k (a ^ (r % L) * η), ← syrFourier_mod k (a ^ r * η)]
    congr 1
    rw [hkj]
    have hdm := Nat.div_add_mod r L
    have hpowL : ∀ e, (a ^ L) ^ e % 3 ^ (j + 1) = 1 := by
      intro e; induction e with
      | zero => rw [Nat.pow_zero]; exact Nat.mod_eq_of_lt (by have := pow3_pos_sfd j; rw [Nat.pow_succ]; omega)
      | succ e ih =>
        rw [Nat.pow_succ, Nat.mul_mod, ih, inv2Pow3_pow_phi_mod j, Nat.one_mul]
        exact Nat.mod_eq_of_lt (by have := pow3_pos_sfd j; rw [Nat.pow_succ]; omega)
    have ha_mod : a ^ r % 3 ^ (j + 1) = a ^ (r % L) % 3 ^ (j + 1) := by
      conv => lhs; rw [← hdm, Nat.pow_add, Nat.pow_mul]
      rw [Nat.mul_mod, hpowL (r / L), Nat.one_mul, Nat.mod_mod]
    rw [Nat.mul_mod (a ^ r), ha_mod, ← Nat.mul_mod]
  induction m with
  | zero =>
    intro ξ
    rw [Nat.add_zero]
    have hcongr : sumRangeR L (fun r => geomWalkProb L 0 r * normSq (syrFourier k (a ^ r * ξ))) =
        sumRangeR L (fun r => if r = 0 then normSq (syrFourier k ξ) else 0) := by
      apply sumRangeR_congr; intro r _
      unfold geomWalkProb geomWalkNum
      by_cases hr : r = 0
      · subst hr; simp only [↓reduceIte, Nat.pow_zero, Nat.one_mul]
        have h1 : ofNat 1 / ofNat 1 = (1 : EReal) := by rw [ofNat_one]; exact div_self (by grind)
        rw [h1, EReal.one_mul]
      · simp only [hr, ↓reduceIte, ofNat_zero, div_eq_mul_inv, EReal.zero_mul]
    rw [hcongr, ElemTrig.sumRangeR_ite_eq L 0 _ (by omega)]
    exact le_refl _
  | succ m ih =>
    intro ξ
    have hkm : k + (m + 1) = (k + m) + 1 := by omega
    rw [hkm, syrFourier_one_step (k + m) ξ]
    let L' := 2 * 3 ^ (k + m)
    let a' := inv2Pow3 (k + m)
    have hL'_pos : 1 ≤ L' := by dsimp only [L']; have := pow3_pos_sfd (k + m); omega
    have hcs := normSq_sumRangeC_scale_le L' (geomStepProb L')
      (fun t => eChar (3 ^ (k + m + 1)) (a' ^ t * ξ) * syrFourier (k + m) (a' ^ t * ξ))
      (fun t _ => geomStepProb_nonneg L' t)
    rw [geomStepProb_sum_one hL'_pos, EReal.one_mul] at hcs
    have hnorm_simp : sumRangeR L' (fun t => geomStepProb L' t *
          normSq (eChar (3 ^ (k + m + 1)) (a' ^ t * ξ) * syrFourier (k + m) (a' ^ t * ξ))) =
        sumRangeR L' (fun t => geomStepProb L' t * normSq (syrFourier (k + m) (a' ^ t * ξ))) :=
      sumRangeR_congr fun t _ => by rw [normSq_mul, eChar_normSq, EReal.one_mul]
    rw [hnorm_simp] at hcs
    -- Apply IH to each `normSq (syrFourier (k + m) (a' ^ t * ξ))`
    have hstep2 : sumRangeR L' (fun t => geomStepProb L' t * normSq (syrFourier (k + m) (a' ^ t * ξ))) ≤
        sumRangeR L' (fun t => geomStepProb L' t *
          sumRangeR L (fun s => geomWalkProb L m s * normSq (syrFourier k (a ^ s * (a' ^ t * ξ))))) :=
      sumRangeR_le fun t _ => mul_le_mul_of_nonneg_left (ih (a' ^ t * ξ)) (geomStepProb_nonneg L' t)
    refine le_trans (le_trans hcs hstep2) ?_
    -- Replace `a' ^ t` by `a ^ t` mod `3^k` (since `j ≤ k + m`)
    have ha'_eq : ∀ t s, normSq (syrFourier k (a ^ s * (a' ^ t * ξ))) =
        normSq (syrFourier k (a ^ ((s + t) % L) * ξ)) := by
      intro t s
      rw [hF_mod (s + t) ξ]
      congr 1
      rw [← syrFourier_mod k (a ^ s * (a' ^ t * ξ)), ← syrFourier_mod k (a ^ (s + t) * ξ)]
      congr 1; rw [hkj]
      have hpow_eq : a' ^ t % 3 ^ (j + 1) = a ^ t % 3 ^ (j + 1) := by
        have hbase : a' % 3 ^ (j + 1) = a := inv2Pow3_mod_smaller (by omega)
        induction t with
        | zero => rfl
        | succ t iht =>
          rw [Nat.pow_succ _ t, Nat.pow_succ _ t, Nat.mul_mod, iht, hbase,
              ← nat_mul_mod_left (a ^ t) a (3 ^ (j + 1))]
      rw [← Nat.mul_assoc, Nat.pow_add a s t, Nat.mul_mod (a ^ s * a' ^ t),
          Nat.mul_mod (a ^ s) (a' ^ t), hpow_eq, ← Nat.mul_mod (a ^ s) (a ^ t), ← Nat.mul_mod]
    have hcongr1 : sumRangeR L' (fun t => geomStepProb L' t *
          sumRangeR L (fun s => geomWalkProb L m s * normSq (syrFourier k (a ^ s * (a' ^ t * ξ))))) =
        sumRangeR L' (fun t => sumRangeR L (fun s =>
          geomStepProb L' t * (geomWalkProb L m s * normSq (syrFourier k (a ^ ((s + t) % L) * ξ))))) := by
      apply sumRangeR_congr; intro t _
      rw [← sumRangeR_mul_left]
      exact sumRangeR_congr fun s _ => by rw [ha'_eq t s]
    rw [hcongr1]
    -- Fold `L' = 3^(m + 1) * L` using `sumRangeR_div_mod` + `geomStepProb_fold`!
    let q := 3 ^ (m + 1)
    have hL'_eq : L' = q * L := by
      dsimp only [L', q, L]
      rw [show k + m = (m + 1) + j by omega, Nat.pow_add, Nat.mul_left_comm]
    have hfold : sumRangeR L' (fun t => sumRangeR L (fun s =>
          geomStepProb L' t * (geomWalkProb L m s * normSq (syrFourier k (a ^ ((s + t) % L) * ξ))))) =
        sumRangeR L (fun u => sumRangeR L (fun s =>
          geomStepProb L u * (geomWalkProb L m s * normSq (syrFourier k (a ^ ((s + u) % L) * ξ))))) := by
      rw [hL'_eq, sumRangeR_div_mod q L, sumRangeR_swap]
      apply sumRangeR_congr; intro u hu
      rw [sumRangeR_swap]
      apply sumRangeR_congr; intro s _
      have hmod_u : ∀ b, (s + (b * L + u)) % L = (s + u) % L := fun b => by
        rw [show s + (b * L + u) = (s + u) + b * L by omega, Nat.add_mul_mod_self_right]
      rw [sumRangeR_congr (fun b _ => by rw [hmod_u b]), sumRangeR_mul_right,
          geomStepProb_fold hL_pos (pow3_pos_sfd (m + 1)) hu]
    rw [hfold, sumRangeR_swap]
    -- Rewrite via convolution `geomWalkProb L (m + 1)`
    have hconv_eq : sumRangeR L (fun s => sumRangeR L (fun u =>
          geomStepProb L u * (geomWalkProb L m s * normSq (syrFourier k (a ^ ((s + u) % L) * ξ))))) =
        sumRangeR L (fun r => geomWalkProb L (m + 1) r * normSq (syrFourier k (a ^ r * ξ))) := by
      have hLHS_ind : sumRangeR L (fun s => sumRangeR L (fun u =>
            geomStepProb L u * (geomWalkProb L m s * normSq (syrFourier k (a ^ ((s + u) % L) * ξ))))) =
          sumRangeR L (fun s => sumRangeR L (fun u => sumRangeR L (fun r =>
            if (s + u) % L = r then
              (geomWalkProb L m s * geomStepProb L u) * normSq (syrFourier k (a ^ r * ξ))
            else 0))) := by
        apply sumRangeR_congr; intro s _
        apply sumRangeR_congr; intro u _
        have hlt : (s + u) % L < L := Nat.mod_lt _ (by omega)
        have hite := ElemTrig.sumRangeR_ite_eq L ((s + u) % L)
          (fun r => (geomWalkProb L m s * geomStepProb L u) * normSq (syrFourier k (a ^ r * ξ))) hlt
        have hswap_ite : sumRangeR L (fun r =>
              if (s + u) % L = r then (geomWalkProb L m s * geomStepProb L u) * normSq (syrFourier k (a ^ r * ξ)) else 0) =
            sumRangeR L (fun r =>
              if r = (s + u) % L then (geomWalkProb L m s * geomStepProb L u) * normSq (syrFourier k (a ^ r * ξ)) else 0) :=
          sumRangeR_congr fun r _ => by
            split
            · next h1 =>
              split
              · rfl
              · next h2 => exact absurd h1.symm h2
            · next h1 =>
              split
              · next h2 => exact absurd h2.symm h1
              · rfl
        rw [hswap_ite, hite]; grind
      rw [hLHS_ind]
      have hswap1 : sumRangeR L (fun s => sumRangeR L (fun u => sumRangeR L (fun r =>
            if (s + u) % L = r then (geomWalkProb L m s * geomStepProb L u) * normSq (syrFourier k (a ^ r * ξ)) else 0))) =
          sumRangeR L (fun r => sumRangeR L (fun s => sumRangeR L (fun u =>
            if (s + u) % L = r then (geomWalkProb L m s * geomStepProb L u) * normSq (syrFourier k (a ^ r * ξ)) else 0))) := by
        rw [sumRangeR_congr (fun s _ => sumRangeR_swap L L _), sumRangeR_swap]
      rw [hswap1]
      apply sumRangeR_congr; intro r hr
      rw [geomWalkProb_succ_eq_conv hL_pos m r hr, ← sumRangeR_mul_right]
      apply sumRangeR_congr; intro s _
      rw [← sumRangeR_mul_right]
      apply sumRangeR_congr; intro u _
      split <;> simp [EReal.zero_mul]
    rw [hconv_eq]; exact le_refl _

/-! ### Part 4: Unconditional Polynomial Pointwise Fourier Decay -/

/-- Exact orbit Parseval average over the multiplicative orbit of `2^{-r} ξ` mod `3^k`:
    for `k ≥ 1` and `ξ % 3 ≠ 0`,
    `(1 / (2 * 3^(k - 1))) * ∑_{r < 2 * 3^(k - 1)} normSq (syrFourier k ((inv2Pow3 (k-1))^r * ξ)) ≤ (3 / 2) * (2 / 3)^k`. -/
theorem syrFourier_orbit_avg_le {k ξ : Nat} (hk : 1 ≤ k) (hξ : ξ % 3 ≠ 0) :
    (1 / ofNat (2 * 3 ^ (k - 1))) *
      sumRangeR (2 * 3 ^ (k - 1)) (fun r => normSq (syrFourier k ((inv2Pow3 (k - 1)) ^ r * ξ))) ≤
      ((3 : EReal) / 2) * ((2 : EReal) / 3) ^ k := by
  let j := k - 1
  have hkj : k = j + 1 := by omega
  let L := 2 * 3 ^ j
  let M := 3 ^ (j + 1)
  have hL_pos : 0 < L := by dsimp only [L]; have := pow3_pos_sfd j; omega
  have hM_pos : 0 < M := pow3_pos_sfd (j + 1)
  -- Re-index `r ↦ (L - r) % L`: `inv2Pow3 j ^ ((L - r) % L) ≡ 2^r (mod M)`!
  have hinv_to_two : ∀ r, r < L →
      ((inv2Pow3 j) ^ ((L - r) % L) * ξ) % M = (2 ^ r * ξ) % M := by
    intro r hr
    have hmul : (2 ^ r * (inv2Pow3 j) ^ r) % M = 1 := by
      induction r with
      | zero => rw [Nat.pow_zero, Nat.pow_zero, Nat.mul_one]; exact Nat.mod_eq_of_lt (by have := pow3_pos_sfd j; dsimp only [M]; rw [Nat.pow_succ]; omega)
      | succ r ih =>
        have hMgt1 : 1 < M := by dsimp only [M]; rw [Nat.pow_succ]; have := pow3_pos_sfd j; omega
        have hrearr : 2 ^ r * 2 * (inv2Pow3 j ^ r * inv2Pow3 j) =
            (2 ^ r * inv2Pow3 j ^ r) * (2 * inv2Pow3 j) := by ac_rfl
        rw [Nat.pow_succ 2 r, Nat.pow_succ (inv2Pow3 j) r, hrearr]
        rw [Nat.mul_mod, ih (by omega), two_mul_inv2Pow3_mod j, Nat.mul_one]
        exact Nat.mod_eq_of_lt hMgt1
    have hpow_eq : (inv2Pow3 j) ^ ((L - r) % L) % M = 2 ^ r % M := by
      by_cases hr0 : r = 0
      · subst hr0; rw [Nat.sub_zero, Nat.mod_self, Nat.pow_zero, Nat.pow_zero]
      · have hsub : (L - r) % L = L - r := Nat.mod_eq_of_lt (by omega)
        rw [hsub]
        calc (inv2Pow3 j) ^ (L - r) % M
            = ((inv2Pow3 j) ^ (L - r) * 1) % M := by rw [Nat.mul_one]
          _ = ((inv2Pow3 j) ^ (L - r) * ((2 ^ r * (inv2Pow3 j) ^ r) % M)) % M := by rw [hmul]
          _ = ((inv2Pow3 j) ^ (L - r) * (2 ^ r * (inv2Pow3 j) ^ r)) % M :=
                nat_mul_mod_right _ _ M
          _ = (((inv2Pow3 j) ^ (L - r) * (inv2Pow3 j) ^ r) * 2 ^ r) % M := by
                congr 1; rw [Nat.mul_comm (2 ^ r), ← Nat.mul_assoc]
          _ = ((inv2Pow3 j) ^ L * 2 ^ r) % M := by rw [← Nat.pow_add, show L - r + r = L by omega]
          _ = ((inv2Pow3 j) ^ L % M * 2 ^ r) % M :=
                (nat_mul_mod_left _ _ M).symm
          _ = 2 ^ r % M := by rw [inv2Pow3_pow_phi_mod j, Nat.one_mul]
    rw [Nat.mul_mod, hpow_eq, ← Nat.mul_mod]
  have hbij : sumRangeR L (fun r => normSq (syrFourier k ((inv2Pow3 j) ^ r * ξ))) =
      sumRangeR L (fun r => normSq (syrFourier k ((2 ^ r * ξ) % M))) := by
    have hinv_self : ∀ r, r < L → (L - (L - r) % L) % L = r := fun r hr => by
      by_cases hr0 : r = 0
      · subst hr0; rw [Nat.sub_zero, Nat.mod_self, Nat.sub_zero, Nat.mod_self]
      · have hlt_lr : L - r < L := by omega
        rw [Nat.mod_eq_of_lt hlt_lr, show L - (L - r) = r by omega, Nat.mod_eq_of_lt hr]
    rw [← ElemTrig.sumRangeR_bij L (fun r => (L - r) % L) (fun r => (L - r) % L)
          (fun r => normSq (syrFourier k ((inv2Pow3 j) ^ r * ξ)))
          (fun _ _ => Nat.mod_lt _ hL_pos) (fun _ _ => Nat.mod_lt _ hL_pos) hinv_self hinv_self]
    apply sumRangeR_congr; intro r hr
    rw [← syrFourier_mod k, hkj, hinv_to_two r hr]
  rw [hbij]
  -- Map `r ↦ (2^r * ξ) % M` is injective on `[0, L)` into `[0, M)` by `two_pow_mul_unit_bij`
  have hinj : ∀ r1 r2, r1 < L → r2 < L → (2 ^ r1 * ξ) % M = (2 ^ r2 * ξ) % M → r1 = r2 := by
    intro r1 r2 hr1 hr2 heq
    let y := (2 ^ r1 * ξ) % M
    have hy_lt : y < M := Nat.mod_lt _ hM_pos
    have hy3 : y % 3 ≠ 0 := by
      dsimp only [y]
      have hM3 : M = 3 * 3 ^ j := by dsimp only [M]; rw [Nat.pow_succ, Nat.mul_comm]
      rw [hM3, Nat.mod_mul_right_mod, Nat.mul_mod]
      have hnot0 := two_pow_mod3_ne_zero r1
      have h2m3 : 2 ^ r1 % 3 = 1 ∨ 2 ^ r1 % 3 = 2 := by omega
      rcases h2m3 with h | h <;> (rw [h]; omega)
    obtain ⟨a0, _, _, huniq⟩ := two_pow_mul_unit_bij j ξ y hξ hy_lt hy3
    have h1 := huniq r1 hr1 rfl
    have h2 := huniq r2 hr2 heq.symm
    omega
  have hsum_le : sumRangeR L (fun r => normSq (syrFourier k ((2 ^ r * ξ) % M))) ≤
      sumRangeR M (fun y => normSq (syrFourier k y)) :=
    sumRangeR_inj_le L M (fun r => (2 ^ r * ξ) % M) (fun y => normSq (syrFourier k y))
      (fun _ _ => Nat.mod_lt _ hM_pos) hinj (fun _ _ => normSq_nonneg _)
  -- Apply `parseval_dft` + `syrE2_le_two_pow`!
  have hpar : sumRangeR M (fun y => normSq (syrFourier k y)) =
      ofNat (3 ^ k) * sumRangeR (3 ^ k) (fun s => syrProb k s * syrProb k s) := by
    rw [hkj]; exact parseval_dft hM_pos (syrProb (j + 1))
  have hle_2k : sumRangeR L (fun r => normSq (syrFourier k ((2 ^ r * ξ) % M))) ≤ (2 : EReal) ^ k :=
    le_trans hsum_le (hpar ▸ syrE2_le_two_pow k)
  have hm := mul_le_mul_of_nonneg_left hle_2k (div_nonneg (by grind : (0 : EReal) ≤ 1) (ofNat_nonneg L))
  have hRHS_eq : (1 / ofNat L) * (2 : EReal) ^ k = ((3 : EReal) / 2) * ((2 : EReal) / 3) ^ k := by
    have hL_mul : 3 * L = 2 * 3 ^ k := by dsimp only [L]; rw [hkj, Nat.pow_succ]; omega
    have hL_R : (3 : EReal) * ofNat L = 2 * (3 : EReal) ^ k := by
      have := congrArg ofNat hL_mul
      rw [ofNat_mul 3 L, ofNat_mul 2 (3 ^ k), ofNat_pow 3 k] at this; exact this
    have hL_posR : (0 : EReal) < ofNat L := ofNat_pos hL_pos
    have h3k_pos : (0 : EReal) < (3 : EReal) ^ k := pow_pos_ereal (by grind) k
    have hcL := mul_inv_cancel (ne_of_lt hL_posR).symm
    have hc3 := mul_inv_cancel (ne_of_lt h3k_pos).symm
    have hc2 := mul_inv_cancel (x := (2 : EReal)) (by grind)
    rw [pow_div_ereal]; simp only [div_eq_mul_inv]; grind
  rwa [hRHS_eq] at hm

/-- **Combined `(k, m)` Fourier Decay Bound (Zero Square Roots!)**:
    For `k ≥ 1`, `m : Nat`, `ξ % 3 ≠ 0`, with `L = 2 * 3^(k - 1)`:
    `(normSq (syrFourier (k + m) ξ))² ≤ (9 / 2) * (4 / 9)^k + 2 * L * (1 / (1 + 8 / L²))^m`. -/
theorem syrFourier_split_sq_bound {k : Nat} (hk : 1 ≤ k) (m : Nat) {ξ : Nat} (hξ : ξ % 3 ≠ 0) :
    let L := 2 * 3 ^ (k - 1)
    normSq (syrFourier (k + m) ξ) * normSq (syrFourier (k + m) ξ) ≤
      ((9 : EReal) / 2) * ((4 : EReal) / 9) ^ k +
      2 * ofNat L * (1 / (1 + 8 / (ofNat L * ofNat L))) ^ m := by
  intro L
  have hL2 : 2 ≤ L := by dsimp only [L]; have := pow3_pos_sfd (k - 1); omega
  let F : Nat → EReal := fun r => normSq (syrFourier k ((inv2Pow3 (k - 1)) ^ r * ξ))
  have hF_nn : ∀ r, 0 ≤ F r := fun r => normSq_nonneg _
  have hF_le1 : ∀ r, F r ≤ 1 := fun r => syrFourier_normSq_le_one k _
  let x := normSq (syrFourier (k + m) ξ)
  let S := sumRangeR L (fun r => geomWalkProb L m r * F r)
  let A := (1 / ofNat L) * sumRangeR L F
  have hx_le : x ≤ S := syrFourier_split_normSq_le hk m ξ
  have hx_nn : 0 ≤ x := normSq_nonneg _
  have hA_le : A ≤ ((3 : EReal) / 2) * ((2 : EReal) / 3) ^ k := syrFourier_orbit_avg_le hk hξ
  have hA_nn : 0 ≤ A := mul_nonneg (div_nonneg (by grind) (ofNat_nonneg L)) (sumRangeR_nonneg fun r _ => hF_nn r)
  -- `S - A = ∑_{r < L} (geomWalkProb L m r - 1/L) * F r`
  have hSA : S - A = sumRangeR L (fun r => (geomWalkProb L m r - 1 / ofNat L) * F r) := by
    dsimp only [S, A]
    rw [← sumRangeR_mul_left, ← sumRangeR_sub]
    apply sumRangeR_congr; intro r _
    rw [EReal.sub_mul]
  -- Cauchy-Schwarz on `S - A`:
  have hcs := sumRangeR_cauchy_schwarz L (fun r => geomWalkProb L m r - 1 / ofNat L) F
  rw [← hSA] at hcs
  have hmix := geomWalk_l2_mix hL2 m
  have hF2 : sumRangeR L (fun r => F r * F r) ≤ ofNat L := by
    refine le_trans (sumRangeR_le fun r _ => ?_) (by rw [sumRangeR_const, EReal.mul_one]; exact le_refl _)
    have hm := mul_le_mul_of_nonneg_right (hF_le1 r) (hF_nn r)
    rw [EReal.one_mul] at hm
    exact le_trans hm (hF_le1 r)
  have hF2_nn : 0 ≤ sumRangeR L (fun r => F r * F r) := sumRangeR_nonneg fun r _ => sq_nonneg _
  have hdiff_sq : (S - A) * (S - A) ≤ ofNat L * (1 / (1 + 8 / (ofNat L * ofNat L))) ^ m := by
    have hm := mul_le_mul hmix hF2 hF2_nn (by
      have hLpos : (0 : EReal) < ofNat L * ofNat L := mul_pos (ofNat_pos (by omega)) (ofNat_pos (by omega))
      exact pow_nonneg (div_nonneg (by grind) (by have := div_nonneg (by grind : (0 : EReal) ≤ 8) (le_of_lt hLpos); grind)) m)
    rw [EReal.mul_comm ((1 / (1 + 8 / (ofNat L * ofNat L))) ^ m) (ofNat L)] at hm
    exact le_trans hcs hm
  -- Now `x^2 ≤ S^2 ≤ 2 A^2 + 2 (S - A)^2`!
  have hx2_le_S2 : x * x ≤ S * S := mul_le_mul hx_le hx_le hx_nn (le_trans hx_nn hx_le)
  have hS2_le : S * S ≤ 2 * (A * A) + 2 * ((S - A) * (S - A)) := by
    have hsq := sq_nonneg (S - 2 * A)
    have hexp : 2 * (A * A) + 2 * ((S - A) * (S - A)) - S * S = (S - 2 * A) * (S - 2 * A) := by
      rw [EReal.sub_mul, EReal.mul_sub, EReal.mul_sub, EReal.sub_mul, EReal.mul_sub, EReal.mul_sub]; grind
    grind
  have hA2_le : 2 * (A * A) ≤ ((9 : EReal) / 2) * ((4 : EReal) / 9) ^ k := by
    have hAA := mul_le_mul hA_le hA_le hA_nn (le_trans hA_nn hA_le)
    have h2AA := mul_le_mul_of_nonneg_left hAA (by grind : (0 : EReal) ≤ 2)
    have hsimp : 2 * ((((3 : EReal) / 2) * ((2 : EReal) / 3) ^ k) * (((3 : EReal) / 2) * ((2 : EReal) / 3) ^ k)) =
        ((9 : EReal) / 2) * ((4 : EReal) / 9) ^ k := by
      have hpow_sq : ((2 : EReal) / 3) ^ k * ((2 : EReal) / 3) ^ k = ((4 : EReal) / 9) ^ k := by
        rw [← mul_pow_ereal]
        have h23 : ((2 : EReal) / 3) * ((2 : EReal) / 3) = (4 : EReal) / 9 := by
          have h9eq : (9 : EReal) = 3 * 3 := by grind
          simp only [div_eq_mul_inv, h9eq, inv_mul_rev]; grind
        rw [h23]
      have h32 : 2 * (((3 : EReal) / 2) * ((3 : EReal) / 2)) = (9 : EReal) / 2 := by
        have h2 := mul_inv_cancel (x := (2 : EReal)) (by grind)
        simp only [div_eq_mul_inv]; grind
      have hrearr : 2 * ((((3 : EReal) / 2) * ((2 : EReal) / 3) ^ k) * (((3 : EReal) / 2) * ((2 : EReal) / 3) ^ k)) =
          (2 * (((3 : EReal) / 2) * ((3 : EReal) / 2))) * (((2 : EReal) / 3) ^ k * ((2 : EReal) / 3) ^ k) := by grind
      rw [hrearr, h32, hpow_sq]
    rwa [hsimp] at h2AA
  have h2diff := mul_le_mul_of_nonneg_left hdiff_sq (by grind : (0 : EReal) ≤ 2)
  have hfin := le_trans hx2_le_S2 (le_trans hS2_le (add_le_add hA2_le h2diff))
  grind

/-- Helper: for every `m ≥ 27`, there exists `k ≥ 1` with `3^(3*k) ≤ m < 3^(3*(k + 1))`. -/
private theorem exists_scale_k {m : Nat} (hm : 27 ≤ m) :
    ∃ k : Nat, 1 ≤ k ∧ 3 ^ (3 * k) ≤ m ∧ m < 3 ^ (3 * (k + 1)) := by
  have haux : ∀ bound, ∀ n, 27 ≤ n → n ≤ bound →
      ∃ k : Nat, 1 ≤ k ∧ 3 ^ (3 * k) ≤ n ∧ n < 3 ^ (3 * (k + 1)) := by
    intro bound
    induction bound with
    | zero => intro n hn hle; omega
    | succ b ih =>
      intro n hn hle
      by_cases hsmall : n < 729
      · exact ⟨1, by omega, by omega, hsmall⟩
      · have hdiv_ge : 27 ≤ n / 27 := by omega
        have hdiv_le : n / 27 ≤ b := by omega
        obtain ⟨k, hk1, hk_lo, hk_hi⟩ := ih (n / 27) hdiv_ge hdiv_le
        refine ⟨k + 1, by omega, ?_, ?_⟩
        · have hpow : 3 ^ (3 * (k + 1)) = 3 ^ (3 * k) * 27 := by
            rw [Nat.mul_add, Nat.pow_add]
          rw [hpow]; omega
        · have hpow : 3 ^ (3 * (k + 1 + 1)) = 3 ^ (3 * (k + 1)) * 27 := by
            rw [Nat.mul_add, Nat.pow_add]
          rw [hpow]; omega
  exact haux m m hm (Nat.le_refl m)

private theorem eight_mul_le_nine_pow3 (k : Nat) : 8 * k ≤ 9 * 3 ^ k := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; have := pow3_pos_sfd k; omega

/-- **HEADLINE THEOREM 1 — UNCONDITIONAL POLYNOMIAL POINTWISE FOURIER DECAY (`syrFourier_poly_decay_unconditional`)**:
    There exists an explicit constant `C > 0` such that for EVERY `n ≥ 1` and EVERY frequency
    `ξ` with `ξ % 3 ≠ 0`:
    `(normSq (syrFourier n ξ)) ^ 10 ≤ C / ofNat n` (i.e. `|syrFourier n ξ| ≤ C' · n^{-1/20}`). -/
theorem syrFourier_poly_decay_unconditional :
    ∃ C : EReal, 0 < C ∧ ∀ n : Nat, 1 ≤ n → ∀ ξ : Nat, ξ % 3 ≠ 0 →
      (normSq (syrFourier n ξ)) ^ 10 ≤ C / ofNat n := by
  -- Constant `C = 10000000` easily covers both `n < 60` (`normSq ≤ 1`) and `n ≥ 60` (`(11/2)^5 * 54 < 280000`).
  refine ⟨(10000000 : EReal), by grind, fun n hn ξ hξ => ?_⟩
  have hns_nn : 0 ≤ normSq (syrFourier n ξ) := normSq_nonneg _
  have hns_le1 : normSq (syrFourier n ξ) ≤ 1 := syrFourier_normSq_le_one n ξ
  have hn_pos : (0 : EReal) < ofNat n := ofNat_pos (by omega)
  by_cases hsmall : n < 60
  · have hpow1 : (normSq (syrFourier n ξ)) ^ 10 ≤ 1 := by
      have h := pow_le_pow_of_le hns_nn hns_le1 10
      rwa [one_pow_ereal 10] at h
    refine le_trans hpow1 ?_
    rw [le_div_iff hn_pos, EReal.one_mul]
    have : (10000000 : EReal) = ofNat 10000000 := rfl
    rw [this]; exact ofNat_le_iff.mpr (by omega)
  · -- Large `n ≥ 60`: choose `k ≥ 1` for `m0 = n / 2 ≥ 30` with `3^(3*k) ≤ m0 < 3^(3*(k+1))`,
    -- then `k ≤ m0` so `m := n - k ≥ m0 ≥ 3^(3*k)` and `n = k + m ≤ 3 * m0 < 3 * 3^(3*(k+1))`!
    let m0 := n / 2
    have hm0_ge : 27 ≤ m0 := by dsimp only [m0]; omega
    obtain ⟨k, hk1, hk_lo, hk_hi⟩ := exists_scale_k hm0_ge
    have hk_le_m0 : k ≤ m0 := Nat.le_trans (nat_le_pow3_mul3 k) hk_lo
    let m := n - k
    have hn_eq : k + m = n := by dsimp only [m]; omega
    have hm_ge : 3 ^ (3 * k) ≤ m := by dsimp only [m, m0] at *; omega
    have hn_lt : n < 3 * 3 ^ (3 * (k + 1)) := by dsimp only [m0] at hk_hi; omega
    let L := 2 * 3 ^ (k - 1)
    have hL2 : 2 ≤ L := by dsimp only [L]; have := pow3_pos_sfd (k - 1); omega
    have hsq := syrFourier_split_sq_bound hk1 m hξ
    rw [hn_eq] at hsq
    -- Show `2 * L * (1 / (1 + 8/L^2))^m ≤ (4 / 9)^k`!
    have hmix_bd : 2 * ofNat L * (1 / (1 + 8 / (ofNat L * ofNat L))) ^ m ≤ ((4 : EReal) / 9) ^ k := by
      -- First `2 * k * L^2 ≤ 3^(3*k) ≤ m`
      have h2kL2 : 2 * k * (L * L) ≤ m := by
        have hLL : L * L = 4 * 3 ^ (2 * (k - 1)) := by
          dsimp only [L]
          have hrearr : (2 * 3 ^ (k - 1)) * (2 * 3 ^ (k - 1)) = 4 * (3 ^ (k - 1) * 3 ^ (k - 1)) := by
            have h4 : 4 = 2 * 2 := rfl; rw [h4]; ac_rfl
          rw [hrearr, ← Nat.pow_add, show k - 1 + (k - 1) = 2 * (k - 1) by omega]
        have hstep : 2 * k * (L * L) = (8 * k) * 3 ^ (2 * (k - 1)) := by
          rw [hLL, ← Nat.mul_assoc]; congr 1; omega
        have h9 : 9 * 3 ^ k * 3 ^ (2 * (k - 1)) = 3 ^ (3 * k) := by
          have h9eq : 9 = 3 ^ 2 := rfl
          rw [h9eq, ← Nat.pow_add, ← Nat.pow_add]
          congr 1; omega
        have hle := Nat.mul_le_mul_right (3 ^ (2 * (k - 1))) (eight_mul_le_nine_pow3 k)
        rw [h9] at hle; omega
      let base : EReal := 1 + 8 / (ofNat L * ofNat L)
      have hL2_pos : (0 : EReal) < ofNat L * ofNat L := mul_pos (ofNat_pos (by omega)) (ofNat_pos (by omega))
      have hbase_gt1 : 1 < base := by
        dsimp only [base]
        have : (0 : EReal) < 8 / (ofNat L * ofNat L) := div_pos (by grind) hL2_pos
        grind
      have hbase_L2 : (9 : EReal) ≤ base ^ (L * L) := by
        have hb := bernoulli_ge (div_nonneg (by grind : (0 : EReal) ≤ 8) (le_of_lt hL2_pos)) (L * L)
        have hsimp : ofNat (L * L) * (8 / (ofNat L * ofNat L)) = 8 := by
          rw [ofNat_mul, div_eq_mul_inv]
          have hcan := mul_inv_cancel (ne_of_lt hL2_pos).symm
          grind
        rw [hsimp] at hb; grind
      have hbase_m : (9 : EReal) ^ (2 * k) ≤ base ^ m := by
        have h1 : (9 : EReal) ^ (2 * k) ≤ (base ^ (L * L)) ^ (2 * k) :=
          pow_le_pow_of_le (by grind : (0 : EReal) ≤ 9) hbase_L2 (2 * k)
        rw [← pow_mul_ereal, Nat.mul_comm (L * L) (2 * k)] at h1
        have hmono : base ^ (2 * k * (L * L)) ≤ base ^ m := by
          obtain ⟨d, hd⟩ : ∃ d, m = 2 * k * (L * L) + d := ⟨m - 2 * k * (L * L), by omega⟩
          rw [hd, pow_add_ereal]
          have hd1 : (1 : EReal) ≤ base ^ d := by
            have := pow_le_pow_of_le (by grind : (0 : EReal) ≤ 1) (le_of_lt hbase_gt1) d
            rwa [one_pow_ereal d] at this
          have hm1 := mul_le_mul_of_nonneg_left hd1
            (pow_nonneg (le_of_lt (lt_trans zero_lt_one hbase_gt1)) (2 * k * (L * L)))
          rwa [EReal.mul_one] at hm1
        exact le_trans h1 hmono
      have hinv_m : (1 / base) ^ m ≤ 1 / (9 : EReal) ^ (2 * k) := by
        rw [pow_div_ereal, one_pow_ereal m]
        have h9pos : (0 : EReal) < (9 : EReal) ^ (2 * k) := pow_pos_ereal (by grind) (2 * k)
        have hbm_pos : (0 : EReal) < base ^ m := pow_pos_ereal (lt_trans zero_lt_one hbase_gt1) m
        rw [div_le_iff hbm_pos]
        have hm1 := mul_le_mul_of_nonneg_left hbase_m (le_of_lt (inv_pos h9pos))
        have hcan := mul_inv_cancel (ne_of_lt h9pos).symm
        rw [div_eq_mul_inv]; grind
      -- Now `2 * L * (1 / 9^(2*k)) ≤ (4 / 9)^k` because `2 * L = 4 * 3^(k-1) ≤ 4^k * 9^k`!
      have hnum : 2 * ofNat L ≤ (4 : EReal) ^ k * (9 : EReal) ^ k := by
        have hnat : 2 * L ≤ 4 ^ k * 9 ^ k := by
          have h2L : 2 * L = 4 * 3 ^ (k - 1) := by dsimp only [L]; omega
          have h4k : 4 ≤ 4 ^ k := by
            have := Nat.pow_le_pow_right (by decide : 0 < 4) hk1; simpa using this
          have h39 : 3 ^ (k - 1) ≤ 9 ^ k := by
            have h1 : 3 ^ (k - 1) ≤ 3 ^ k := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega)
            have h2 : 3 ^ k ≤ 9 ^ k := Nat.pow_le_pow_left (by decide : 3 ≤ 9) k
            omega
          rw [h2L]; exact Nat.mul_le_mul h4k h39
        have hR := ofNat_le_iff.mpr hnat
        rw [ofNat_mul 2 L, ofNat_mul (4 ^ k) (9 ^ k), ofNat_pow 4 k, ofNat_pow 9 k] at hR
        exact hR
      have h9pos : (0 : EReal) < (9 : EReal) ^ k := pow_pos_ereal (by grind) k
      have h92k : (9 : EReal) ^ (2 * k) = (9 : EReal) ^ k * (9 : EReal) ^ k := by
        rw [show 2 * k = k + k by omega, pow_add_ereal]
      have hstep := mul_le_mul_of_nonneg_left hinv_m (mul_nonneg (by grind : (0 : EReal) ≤ 2) (ofNat_nonneg L))
      refine le_trans hstep ?_
      rw [h92k, pow_div_ereal]
      have hcan := mul_inv_cancel (ne_of_lt h9pos).symm
      have hinv2 := inv_pos (mul_pos h9pos h9pos)
      have hm2 := mul_le_mul_of_nonneg_right hnum (le_of_lt hinv2)
      simp only [div_eq_mul_inv, inv_mul_rev] at hm2 ⊢
      grind
    -- Combine both terms: `(normSq)^2 ≤ (11 / 2) * (4 / 9)^k`
    have hsq2 : normSq (syrFourier n ξ) * normSq (syrFourier n ξ) ≤ ((11 : EReal) / 2) * ((4 : EReal) / 9) ^ k := by
      have hcoef : ((9 : EReal) / 2) * ((4 : EReal) / 9) ^ k + ((4 : EReal) / 9) ^ k =
          ((11 : EReal) / 2) * ((4 : EReal) / 9) ^ k := by
        have h2 := mul_inv_cancel (x := (2 : EReal)) (by grind)
        simp only [div_eq_mul_inv]; grind
      exact le_trans hsq (by rw [← hcoef]; exact add_le_add (le_refl _) hmix_bd)
    -- Raise both sides to the 5th power: `(normSq)^10 ≤ (11/2)^5 * ((4/9)^5)^k`
    have hpow5 := pow_le_pow_of_le (sq_nonneg _) hsq2 5
    have hLHS10 : (normSq (syrFourier n ξ) * normSq (syrFourier n ξ)) ^ 5 = (normSq (syrFourier n ξ)) ^ 10 := by
      rw [sq_eq_pow2, ← pow_mul_ereal]
    rw [hLHS10] at hpow5
    have hmul_pow : (((11 : EReal) / 2) * ((4 : EReal) / 9) ^ k) ^ 5 =
        ((11 : EReal) / 2) ^ 5 * (((4 : EReal) / 9) ^ 5) ^ k := by
      rw [mul_pow_ereal, ← pow_mul_ereal, Nat.mul_comm k 5, pow_mul_ereal]
    rw [hmul_pow] at hpow5
    -- Bound `(4 / 9)^5 ≤ 1 / 27` (since `4^5 * 27 = 27648 ≤ 59049 = 9^5`)!
    have h49_5 : ((4 : EReal) / 9) ^ 5 ≤ 1 / 27 := by
      rw [pow_div_ereal]
      have h95_pos : (0 : EReal) < (9 : EReal) ^ 5 := pow_pos_ereal (by grind) 5
      rw [div_le_iff h95_pos]
      have hmul27 : (1 : EReal) / 27 * (9 : EReal) ^ 5 = (9 : EReal) ^ 5 / 27 := by
        simp only [div_eq_mul_inv]; grind
      rw [hmul27, le_div_iff (by grind : (0 : EReal) < 27)]
      have h45 : (4 : EReal) ^ 5 = 1024 := by
        change (((((1 : EReal) * 4) * 4) * 4) * 4) * 4 = 1024; grind
      have h95 : (9 : EReal) ^ 5 = 59049 := by
        change (((((1 : EReal) * 9) * 9) * 9) * 9) * 9 = 59049; grind
      rw [h45, h95]; grind
    have hpow_k : (((4 : EReal) / 9) ^ 5) ^ k ≤ 1 / ofNat (3 ^ (3 * k)) := by
      have h1 := pow_le_pow_of_le (pow_nonneg (div_nonneg (by grind) (by grind)) 5) h49_5 k
      have h27k : ((1 : EReal) / 27) ^ k = 1 / ofNat (3 ^ (3 * k)) := by
        rw [pow_div_ereal, one_pow_ereal k]
        have h3k : ofNat (3 ^ (3 * k)) = (27 : EReal) ^ k := by
          rw [Nat.pow_mul, ofNat_pow]; rfl
        rw [h3k]
      rwa [h27k] at h1
    -- Bound `1 / 3^(3*k) ≤ 81 / n` (since `n < 3 * 3^(3*(k+1)) = 81 * 3^(3*k)`)!
    have h81 : 1 / ofNat (3 ^ (3 * k)) ≤ 81 / ofNat n := by
      have h3k_pos : (0 : EReal) < ofNat (3 ^ (3 * k)) := ofNat_pos (pow3_pos_sfd (3 * k))
      rw [div_le_iff h3k_pos]
      have hnat : n ≤ 81 * 3 ^ (3 * k) := by
        have : 3 * 3 ^ (3 * (k + 1)) = 81 * 3 ^ (3 * k) := by
          rw [Nat.mul_add, Nat.pow_add]; omega
        omega
      have hR := ofNat_le_iff.mpr hnat
      rw [ofNat_mul] at hR
      have hcan := mul_inv_cancel (ne_of_lt hn_pos).symm
      have hm := mul_le_mul_of_nonneg_right hR (le_of_lt (inv_pos hn_pos))
      have h81_eq : (ofNat 81 : EReal) = 81 := rfl
      rw [h81_eq] at hm
      rw [div_eq_mul_inv]; grind
    -- Bound `(11/2)^5 * 81 ≤ 10000000` (actually `(11/2)^5 * 81 = 407668.78... < 10000000`)!
    have hconst : ((11 : EReal) / 2) ^ 5 * 81 ≤ 10000000 := by
      have h11 : (11 : EReal) / 2 ≤ 6 := by rw [div_le_iff (by grind : (0 : EReal) < 2)]; grind
      have hp := pow_le_pow_of_le (div_nonneg (by grind) (by grind)) h11 5
      have h65 : (6 : EReal) ^ 5 = 7776 := by
        change (((((1 : EReal) * 6) * 6) * 6) * 6) * 6 = 7776; grind
      rw [h65] at hp; grind
    have h11_nn : (0 : EReal) ≤ ((11 : EReal) / 2) ^ 5 := pow_nonneg (div_nonneg (by grind) (by grind)) 5
    have hstep1 := le_trans hpow5 (mul_le_mul_of_nonneg_left (le_trans hpow_k h81) h11_nn)
    have hstep2 : ((11 : EReal) / 2) ^ 5 * (81 / ofNat n) ≤ (10000000 : EReal) / ofNat n := by
      have hm := mul_le_mul_of_nonneg_right hconst (le_of_lt (inv_pos hn_pos))
      have hL : ((11 : EReal) / 2) ^ 5 * (81 / ofNat n) = (((11 : EReal) / 2) ^ 5 * 81) * inv (ofNat n) := by
        rw [div_eq_mul_inv 81 (ofNat n), ← EReal.mul_assoc]
      rw [hL, div_eq_mul_inv]; exact hm
    exact le_trans hstep1 hstep2

/-! ### Part 5: Unconditional Archimedean Weyl Equidistribution of `syrProb` -/

/-- Exact 3-adic valuation `v3 ξ` (number of factors of `3` dividing `ξ`, `0` if `ξ = 0`). -/
def v3 (ξ : Nat) : Nat :=
  if h : ξ = 0 then 0
  else if ξ % 3 = 0 then 1 + v3 (ξ / 3)
  else 0
termination_by ξ
decreasing_by omega

/-- Exact 3-free part `ξ / 3^(v3 ξ)`. -/
def free3 (ξ : Nat) : Nat := ξ / 3 ^ v3 ξ

theorem mul_pow3_v3_free3 {ξ : Nat} (hξ : 1 ≤ ξ) :
    3 ^ v3 ξ * free3 ξ = ξ ∧ free3 ξ % 3 ≠ 0 := by
  have haux : ∀ bound, ∀ x, 1 ≤ x → x ≤ bound → 3 ^ v3 x * (x / 3 ^ v3 x) = x ∧ (x / 3 ^ v3 x) % 3 ≠ 0 := by
    intro bound
    induction bound with
    | zero => intro x hx hle; omega
    | succ b ih =>
      intro x hx hle
      have hx0 : x ≠ 0 := by omega
      by_cases h3 : x % 3 = 0
      · have hv : v3 x = 1 + v3 (x / 3) := by
          conv => lhs; unfold v3
          simp only [hx0, h3, ↓reduceDIte, ↓reduceIte]
        have hx3_ge : 1 ≤ x / 3 := by omega
        have hx3_le : x / 3 ≤ b := by omega
        obtain ⟨heq, hmod⟩ := ih (x / 3) hx3_ge hx3_le
        rw [hv, Nat.pow_add, Nat.pow_one]
        have hdiv : x / (3 * 3 ^ v3 (x / 3)) = (x / 3) / 3 ^ v3 (x / 3) := by
          rw [Nat.div_div_eq_div_mul]
        rw [hdiv, Nat.mul_assoc, heq]
        exact ⟨by omega, hmod⟩
      · have hv : v3 x = 0 := by
          conv => lhs; unfold v3
          simp only [hx0, h3, ↓reduceDIte, ↓reduceIte]
        rw [hv, Nat.pow_zero, Nat.one_mul, Nat.div_one]
        exact ⟨rfl, h3⟩
  exact haux ξ ξ hξ (Nat.le_refl ξ)

/-- **Exact Projection Identity for `syrFourier`**:
    For every `v, k, η : Nat`, `syrFourier (k + v) (3^v * η) = syrFourier k η`! -/
theorem syrFourier_mul_pow3 (k v η : Nat) :
    syrFourier (k + v) (3 ^ v * η) = syrFourier k η := by
  unfold syrFourier dft
  have hpow : 3 ^ (k + v) = 3 ^ v * 3 ^ k := by rw [Nat.pow_add, Nat.mul_comm]
  have hcongr : sumRangeC (3 ^ (k + v)) (fun s => scale (syrProb (k + v) s) (eChar (3 ^ (k + v)) (3 ^ v * η * s))) =
      sumRangeC (3 ^ v * 3 ^ k) (fun s => scale (syrProb (k + v) s) (eChar (3 ^ k) (η * (s % 3 ^ k)))) := by
    rw [hpow]
    apply sumRangeC_congr; intro s _
    congr 1
    rw [Nat.mul_assoc, eChar_mul_scale (pow3_pos_sfd v) (pow3_pos_sfd k),
        ← eChar_mod (pow3_pos_sfd k) (η * s), ← eChar_mod (pow3_pos_sfd k) (η * (s % 3 ^ k))]
    congr 1
    exact (nat_mul_mod_right η s (3 ^ k)).symm
  rw [hcongr]
  -- Split `s = q * 3^k + r` (`q < 3^v`, `r < 3^k`) and use `projMod_syrProb`!
  apply EComplex.ext
  · rw [sumRangeC_re, sumRangeC_re, sumRangeR_div_mod (3 ^ v) (3 ^ k), sumRangeR_swap]
    apply sumRangeR_congr; intro r hr
    have hmod_r : ∀ q, (q * 3 ^ k + r) % 3 ^ k = r := fun q => by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
    have hcon : sumRangeR (3 ^ v) (fun q => (scale (syrProb (k + v) (q * 3 ^ k + r)) (eChar (3 ^ k) (η * ((q * 3 ^ k + r) % 3 ^ k)))).re) =
        sumRangeR (3 ^ v) (fun q => syrProb (k + v) (r + q * 3 ^ k) * (eChar (3 ^ k) (η * r)).re) :=
      sumRangeR_congr fun q _ => by rw [hmod_r q, scale_re, Nat.add_comm (q * 3 ^ k) r]
    rw [hcon, sumRangeR_mul_right, scale_re]
    have hproj := projMod_syrProb (M := k + v) (k := k) (by omega) r hr
    unfold projMod at hproj
    rw [show k + v - k = v by omega] at hproj
    rw [hproj]
  · rw [sumRangeC_im, sumRangeC_im, sumRangeR_div_mod (3 ^ v) (3 ^ k), sumRangeR_swap]
    apply sumRangeR_congr; intro r hr
    have hmod_r : ∀ q, (q * 3 ^ k + r) % 3 ^ k = r := fun q => by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
    have hcon : sumRangeR (3 ^ v) (fun q => (scale (syrProb (k + v) (q * 3 ^ k + r)) (eChar (3 ^ k) (η * ((q * 3 ^ k + r) % 3 ^ k)))).im) =
        sumRangeR (3 ^ v) (fun q => syrProb (k + v) (r + q * 3 ^ k) * (eChar (3 ^ k) (η * r)).im) :=
      sumRangeR_congr fun q _ => by rw [hmod_r q, scale_im, Nat.add_comm (q * 3 ^ k) r]
    rw [hcon, sumRangeR_mul_right, scale_im]
    have hproj := projMod_syrProb (M := k + v) (k := k) (by omega) r hr
    unfold projMod at hproj
    rw [show k + v - k = v by omega] at hproj
    rw [hproj]

/-- **HEADLINE THEOREM 2 — UNCONDITIONAL ARCHIMEDEAN WEYL EQUIDISTRIBUTION (`syrFourier_archimedean_poly_decay`)**:
    There exists `C > 0` such that for EVERY nonzero integer frequency `ξ ≥ 1` and EVERY `n > v3 ξ`:
    `(normSq (syrFourier n ξ)) ^ 10 ≤ C / ofNat (n - v3 ξ)`. -/
theorem syrFourier_archimedean_poly_decay :
    ∃ C : EReal, 0 < C ∧ ∀ ξ : Nat, 1 ≤ ξ → ∀ n : Nat, v3 ξ < n →
      (normSq (syrFourier n ξ)) ^ 10 ≤ C / ofNat (n - v3 ξ) := by
  obtain ⟨C, hC, hdec⟩ := syrFourier_poly_decay_unconditional
  refine ⟨C, hC, fun ξ hξ n hn => ?_⟩
  obtain ⟨hfact, hmod3⟩ := mul_pow3_v3_free3 hξ
  have hneq : n = (n - v3 ξ) + v3 ξ := by omega
  have hsf : syrFourier n ξ = syrFourier (n - v3 ξ) (free3 ξ) := by
    have h1 : syrFourier n ξ = syrFourier ((n - v3 ξ) + v3 ξ) (3 ^ v3 ξ * free3 ξ) := by
      rw [← hneq, hfact]
    rw [h1]
    exact syrFourier_mul_pow3 (n - v3 ξ) (v3 ξ) (free3 ξ)
  rw [hsf]
  exact hdec (n - v3 ξ) (by omega) (free3 ξ) hmod3

/-- **Unconditional Weyl Criterion Corollary**: for every nonzero integer frequency `ξ ≥ 1`,
    `normSq (syrFourier n ξ) → 0` as `n → ∞`. -/
theorem syrFourier_archimedean_tendsto_zero (ξ : Nat) (hξ : 1 ≤ ξ) :
    ∀ ε : EReal, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → normSq (syrFourier n ξ) ≤ ε := by
  obtain ⟨C, hC, hdec⟩ := syrFourier_archimedean_poly_decay
  intro ε hε
  have hε10_pos : 0 < ε ^ 10 := pow_pos_ereal hε 10
  obtain ⟨K, hK_pos, hK_lt⟩ := exists_invNat_lt (div_pos hε10_pos hC)
  refine ⟨v3 ξ + K + 1, fun n hn => ?_⟩
  have h10 := hdec ξ hξ n (by omega)
  have hK_le : K ≤ n - v3 ξ := by omega
  have hC_div : C / ofNat (n - v3 ξ) ≤ ε ^ 10 := by
    have hK_inv : inv (ofNat (n - v3 ξ)) ≤ ofRat (invNatQ K) := by
      have hinvK : ofRat (invNatQ K) = inv (ofNat K) := by
        have hK_p : (0 : EReal) < ofNat K := ofNat_pos hK_pos
        have hcan := mul_inv_cancel (ne_of_lt hK_p).symm
        have hq : ofRat (invNatQ K) * ofNat K = 1 := by
          have h1 : ofNat K = ofRat (K : Rat) := rfl
          rw [h1, ← ofRat_mul, rat_invNatQ_mul_self hK_pos]; rfl
        grind
      rw [hinvK]
      have hpos1 : (0 : EReal) < ofNat K := ofNat_pos hK_pos
      have hpos2 : (0 : EReal) < ofNat (n - v3 ξ) := ofNat_pos (by omega)
      have hle := ofNat_le_iff.mpr hK_le
      have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle (le_of_lt (inv_pos hpos2))) (le_of_lt (inv_pos hpos1))
      have hc1 := mul_inv_cancel (ne_of_lt hpos1).symm
      have hc2 := mul_inv_cancel (ne_of_lt hpos2).symm
      grind
    have hmul := mul_le_mul_of_nonneg_left (le_trans hK_inv (le_of_lt hK_lt)) (le_of_lt hC)
    have hcan := mul_inv_cancel (ne_of_lt hC).symm
    simp only [div_eq_mul_inv] at hmul ⊢; grind
  have hns10 : (normSq (syrFourier n ξ)) ^ 10 ≤ ε ^ 10 := le_trans h10 hC_div
  exact Classical.byContradiction fun hgt => by
    have hlt : ε < normSq (syrFourier n ξ) := not_le.mp hgt
    have hpow_lt : ∀ e, 1 ≤ e → ε ^ e < (normSq (syrFourier n ξ)) ^ e := by
      intro e he; induction e with
      | zero => omega
      | succ e ihe =>
        cases e with
        | zero =>
          change 1 * ε < 1 * normSq (syrFourier n ξ)
          rw [EReal.one_mul, EReal.one_mul]; exact hlt
        | succ e' =>
          have hprev := ihe (by omega)
          change ε ^ (e' + 1) * ε < (normSq (syrFourier n ξ)) ^ (e' + 1) * normSq (syrFourier n ξ)
          have h1 := mul_lt_mul_of_pos_right hprev hε
          have h2 := mul_lt_mul_of_pos_left hlt (pow_pos_ereal (lt_trans hε hlt) (e' + 1))
          exact lt_trans h1 h2
    have := hpow_lt 10 (by omega)
    exact lt_irrefl _ (lt_of_lt_of_le this hns10)

/-! ### Part 6: Exact Fourier-`L²` Bridge to `PureTvTaoBridge` and Tao's Theorem -/

/-- Exact shell Fourier `L²` energy at scale `r ≥ 1`:
    `syrFourierShellL2 r = ∑_{ξ < 3^r, ξ % 3 ≠ 0} normSq (syrFourier r ξ)`. -/
noncomputable def syrFourierShellL2 (r : Nat) : EReal :=
  sumRangeR (3 ^ r) (fun ξ => if ξ % 3 ≠ 0 then normSq (syrFourier r ξ) else 0)

theorem syrFourierShellL2_nonneg (r : Nat) : 0 ≤ syrFourierShellL2 r :=
  sumRangeR_nonneg fun _ _ => by
    split
    · exact normSq_nonneg _
    · exact le_refl 0

/-- **Exact Parseval Bound on `syrTV m n`**:
    For every `m ≤ n`,
    `(syrTV m n)² ≤ ∑_{d < n - m} syrFourierShellL2 (m + 1 + d)`. -/
theorem syrTV_sq_le_fourier_l2 {m n : Nat} (hmn : m ≤ n) :
    syrTV m n * syrTV m n ≤
      sumRangeR (n - m) (fun d => syrFourierShellL2 (m + 1 + d)) := by
  let f : Nat → EReal := fun u => syrProb n u - syrProb m (u % 3 ^ m) / ofNat (3 ^ (n - m))
  -- Step 1: Cauchy-Schwarz on `syrTV m n = ∑ |f u|`: `(syrTV m n)^2 ≤ 3^n * ∑ (f u)^2`
  have hcs := sumRangeR_cauchy_schwarz (3 ^ n) (fun _ => (1 : EReal)) (fun u => (f u).abs)
  have htv_eq : sumRangeR (3 ^ n) (fun u => (1 : EReal) * (f u).abs) = syrTV m n :=
    sumRangeR_congr fun u _ => EReal.one_mul _
  have hones : sumRangeR (3 ^ n) (fun _ => (1 : EReal) * (1 : EReal)) = ofNat (3 ^ n) := by
    rw [sumRangeR_congr (fun _ _ => EReal.one_mul 1), sumRangeR_const, EReal.mul_one]
  have hfsq : sumRangeR (3 ^ n) (fun u => (f u).abs * (f u).abs) = sumRangeR (3 ^ n) (fun u => f u * f u) :=
    sumRangeR_congr fun u _ => by rw [← abs_mul, abs_of_nonneg (sq_nonneg (f u))]
  rw [htv_eq, hones, hfsq] at hcs
  -- Step 2: Parseval turns `3^n * ∑ (f u)^2` into `∑_{ξ < 3^n} normSq (dft (3^n) f ξ)`!
  rw [← parseval_dft (pow3_pos_sfd n) f] at hcs
  -- Step 3: Compute `dft (3^n) f ξ`: `0` when `3^(n-m) ∣ ξ`, and `syrFourier n ξ` when `¬ (3^(n-m) ∣ ξ)`!
  let k := n - m
  have hn_eq : m + k = n := by omega
  have hdft_f : ∀ ξ, ξ < 3 ^ n →
      dft (3 ^ n) f ξ = if ξ % 3 ^ k = 0 then 0 else syrFourier n ξ := by
    intro ξ _
    let g : Nat → EReal := fun u => syrProb m (u % 3 ^ m) / ofNat (3 ^ k)
    have hsub : dft (3 ^ n) f ξ = syrFourier n ξ - dft (3 ^ n) g ξ := by
      unfold syrFourier dft f g
      apply EComplex.ext
      · rw [sub_re, sumRangeC_re, sumRangeC_re, sumRangeC_re, ← sumRangeR_sub]
        exact sumRangeR_congr fun u _ => by rw [scale_re, scale_re, scale_re, EReal.sub_mul]
      · rw [sub_im, sumRangeC_im, sumRangeC_im, sumRangeC_im, ← sumRangeR_sub]
        exact sumRangeR_congr fun u _ => by rw [scale_im, scale_im, scale_im, EReal.sub_mul]
    rw [hsub]
    -- Compute `dft (3^n) g ξ` by splitting `u = q * 3^m + r` (`q < 3^k`, `r < 3^m`)!
    have hdft_g : dft (3 ^ n) g ξ = if ξ % 3 ^ k = 0 then syrFourier n ξ else 0 := by
      unfold dft g
      have hpow : 3 ^ n = 3 ^ k * 3 ^ m := by rw [← hn_eq, Nat.pow_add, Nat.mul_comm]
      have hsplit : sumRangeC (3 ^ n) (fun u => scale (syrProb m (u % 3 ^ m) / ofNat (3 ^ k)) (eChar (3 ^ n) (ξ * u))) =
          scale (inv (ofNat (3 ^ k)))
            (sumRangeC (3 ^ m) (fun r => scale (syrProb m r) (eChar (3 ^ n) (ξ * r))) *
             sumRangeC (3 ^ k) (fun q => eChar (3 ^ k) (ξ * q))) := by
        rw [← sumRangeC_mul_right, ← sumRangeC_scale]
        -- Expand by `div_mod` on both `.re` and `.im`
        have hre_im : ∀ u, u < 3 ^ k * 3 ^ m →
            scale (syrProb m (u % 3 ^ m) / ofNat (3 ^ k)) (eChar (3 ^ n) (ξ * u)) =
            scale (inv (ofNat (3 ^ k)))
              (scale (syrProb m (u % 3 ^ m)) (eChar (3 ^ n) (ξ * (u % 3 ^ m))) *
               eChar (3 ^ k) (ξ * (u / 3 ^ m))) := by
          intro u _
          rw [div_eq_mul_inv, EReal.mul_comm, ← scale_scale_c]
          congr 1
          rw [scale_eq_mul, scale_eq_mul, EComplex.mul_assoc]
          congr 1
          have hdm := Nat.div_add_mod u (3 ^ m)
          have harg : ξ * u = ξ * (u % 3 ^ m) + 3 ^ m * (ξ * (u / 3 ^ m)) := by
            conv => lhs; rw [← hdm, Nat.mul_add]
            rw [Nat.add_comm, ← Nat.mul_assoc, Nat.mul_comm ξ (3 ^ m), Nat.mul_assoc]
          rw [harg, eChar_add]
          congr 1
          have hpow2 : 3 ^ n = 3 ^ m * 3 ^ k := by rw [← hn_eq, Nat.pow_add]
          rw [hpow2]
          exact eChar_mul_scale (pow3_pos_sfd m) (pow3_pos_sfd k)
        have hswap_fn : sumRangeC (3 ^ n) (fun u => scale (syrProb m (u % 3 ^ m) / ofNat (3 ^ k)) (eChar (3 ^ n) (ξ * u))) =
            sumRangeC (3 ^ m) (fun r => sumRangeC (3 ^ k) (fun q =>
              scale (inv (ofNat (3 ^ k)))
                (scale (syrProb m r) (eChar (3 ^ n) (ξ * r)) * eChar (3 ^ k) (ξ * q)))) := by
          apply EComplex.ext
          · rw [sumRangeC_re, sumRangeC_re]
            have hsum_re : sumRangeR (3 ^ n) (fun u => (scale (syrProb m (u % 3 ^ m) / ofNat (3 ^ k)) (eChar (3 ^ n) (ξ * u))).re) =
                sumRangeR (3 ^ k * 3 ^ m) (fun u => (scale (syrProb m (u % 3 ^ m) / ofNat (3 ^ k)) (eChar (3 ^ n) (ξ * u))).re) := by
              congr 1
            rw [hsum_re, sumRangeR_div_mod (3 ^ k) (3 ^ m), sumRangeR_swap]
            apply sumRangeR_congr; intro r hr
            rw [sumRangeC_re]
            apply sumRangeR_congr; intro q hq
            have hlt : q * 3 ^ m + r < 3 ^ k * 3 ^ m := by
              have : (q + 1) * 3 ^ m ≤ 3 ^ k * 3 ^ m := Nat.mul_le_mul_right _ (by omega)
              rw [Nat.add_mul, Nat.one_mul] at this; omega
            rw [hre_im (q * 3 ^ m + r) hlt]
            have hmod : (q * 3 ^ m + r) % 3 ^ m = r := by
              rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
            have hdiv : (q * 3 ^ m + r) / 3 ^ m = q := by
              rw [Nat.add_comm, Nat.add_mul_div_right _ _ (pow3_pos_sfd m), Nat.div_eq_of_lt hr, Nat.zero_add]
            rw [hmod, hdiv]
          · rw [sumRangeC_im, sumRangeC_im]
            have hsum_im : sumRangeR (3 ^ n) (fun u => (scale (syrProb m (u % 3 ^ m) / ofNat (3 ^ k)) (eChar (3 ^ n) (ξ * u))).im) =
                sumRangeR (3 ^ k * 3 ^ m) (fun u => (scale (syrProb m (u % 3 ^ m) / ofNat (3 ^ k)) (eChar (3 ^ n) (ξ * u))).im) := by
              congr 1
            rw [hsum_im, sumRangeR_div_mod (3 ^ k) (3 ^ m), sumRangeR_swap]
            apply sumRangeR_congr; intro r hr
            rw [sumRangeC_im]
            apply sumRangeR_congr; intro q hq
            have hlt : q * 3 ^ m + r < 3 ^ k * 3 ^ m := by
              have : (q + 1) * 3 ^ m ≤ 3 ^ k * 3 ^ m := Nat.mul_le_mul_right _ (by omega)
              rw [Nat.add_mul, Nat.one_mul] at this; omega
            rw [hre_im (q * 3 ^ m + r) hlt]
            have hmod : (q * 3 ^ m + r) % 3 ^ m = r := by
              rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
            have hdiv : (q * 3 ^ m + r) / 3 ^ m = q := by
              rw [Nat.add_comm, Nat.add_mul_div_right _ _ (pow3_pos_sfd m), Nat.div_eq_of_lt hr, Nat.zero_add]
            rw [hmod, hdiv]
        rw [hswap_fn]
        apply sumRangeC_congr; intro r _
        rw [sumRangeC_scale, sumRangeC_mul_left]
      rw [hsplit, sumRangeC_eChar_ortho (pow3_pos_sfd k)]
      by_cases hdivk : ξ % 3 ^ k = 0
      · simp only [hdivk, ↓reduceIte]
        have hcan : inv (ofNat (3 ^ k)) * ofNat (3 ^ k) = 1 := by
          rw [EReal.mul_comm]; exact mul_inv_cancel (ne_of_lt (ofNat_pos (pow3_pos_sfd k))).symm
        have hsc : scale (inv (ofNat (3 ^ k))) (ofEReal (ofNat (3 ^ k))) = 1 :=
          EComplex.ext (by change inv (ofNat (3 ^ k)) * ofNat (3 ^ k) = 1; exact hcan)
                       (by change inv (ofNat (3 ^ k)) * 0 = 0; exact EReal.mul_zero _)
        rw [scale_eq_mul, EComplex.mul_comm _ (ofEReal (ofNat (3 ^ k))), ← EComplex.mul_assoc,
            ← scale_eq_mul, hsc, EComplex.one_mul]
        obtain ⟨η, hη⟩ : ∃ η, ξ = 3 ^ k * η := ⟨ξ / 3 ^ k, by have := Nat.div_add_mod ξ (3 ^ k); omega⟩
        rw [hη, ← hn_eq, syrFourier_mul_pow3 m k η]
        unfold syrFourier dft
        apply sumRangeC_congr; intro r _
        congr 1
        have hpow2 : 3 ^ (m + k) = 3 ^ k * 3 ^ m := by rw [Nat.pow_add, Nat.mul_comm]
        rw [hpow2, Nat.mul_assoc]
        exact eChar_mul_scale (pow3_pos_sfd k) (pow3_pos_sfd m)
      · simp only [hdivk, ↓reduceIte, EComplex.mul_zero, scale_zero_right_c]
    rw [hdft_g]
    by_cases hdivk : ξ % 3 ^ k = 0
    · simp only [hdivk, ↓reduceIte, EComplex.sub_self]
    · simp only [hdivk, ↓reduceIte, sub_zero_c]
  -- Step 4: Partition `ξ < 3^n` with `ξ % 3^k ≠ 0` by `v = v3 ξ < k` (`r = n - v ∈ [m+1, n]`)!
  have hsum_eq : sumRangeR (3 ^ n) (fun ξ => normSq (dft (3 ^ n) f ξ)) =
      sumRangeR k (fun d => syrFourierShellL2 (m + 1 + d)) := by
    have hcon1 : sumRangeR (3 ^ n) (fun ξ => normSq (dft (3 ^ n) f ξ)) =
        sumRangeR (3 ^ n) (fun ξ => if ξ % 3 ^ k = 0 then 0 else normSq (syrFourier n ξ)) := by
      apply sumRangeR_congr; intro ξ hξ
      rw [hdft_f ξ hξ]
      split
      · exact normSq_zero
      · rfl
    rw [hcon1]
    -- Induction on `K` for `m + K`:
    have hpart : ∀ K : Nat,
        sumRangeR (3 ^ (m + K)) (fun ξ => if ξ % 3 ^ K = 0 then 0 else normSq (syrFourier (m + K) ξ)) =
        sumRangeR K (fun d => syrFourierShellL2 (m + 1 + d)) := by
      intro K
      induction K with
      | zero =>
        rw [sumRangeR_zero]
        have h0 : sumRangeR (3 ^ (m + 0)) (fun ξ => if ξ % 3 ^ 0 = 0 then (0 : EReal) else normSq (syrFourier (m + 0) ξ)) =
            sumRangeR (3 ^ (m + 0)) (fun _ => 0) :=
          sumRangeR_congr fun ξ _ => by simp only [Nat.pow_zero, Nat.mod_one, ↓reduceIte]
        rw [h0, sumRangeR_zero_fn]
      | succ K ih =>
        rw [sumRangeR_succ]
        have hsplit3 : sumRangeR (3 ^ (m + (K + 1))) (fun ξ => if ξ % 3 ^ (K + 1) = 0 then 0 else normSq (syrFourier (m + (K + 1)) ξ)) =
            sumRangeR (3 ^ (m + (K + 1))) (fun ξ => if ξ % 3 = 0 then (if ξ % 3 ^ (K + 1) = 0 then 0 else normSq (syrFourier (m + (K + 1)) ξ)) else 0) +
            sumRangeR (3 ^ (m + (K + 1))) (fun ξ => if ξ % 3 ≠ 0 then normSq (syrFourier (m + (K + 1)) ξ) else 0) := by
          rw [← sumRangeR_add]
          apply sumRangeR_congr; intro ξ _
          by_cases h3 : ξ % 3 = 0
          · simp only [h3, ↓reduceIte]
            have h0ne : (if (0 : Nat) ≠ 0 then normSq (syrFourier (m + (K + 1)) ξ) else 0) = 0 := by simp
            rw [h0ne, EReal.add_zero]
          · have hnotK : ξ % 3 ^ (K + 1) ≠ 0 := by
              intro h0
              have hpow3 : 3 ^ (K + 1) = 3 * 3 ^ K := by rw [Nat.pow_succ, Nat.mul_comm]
              have hm3 : ξ % 3 ^ (K + 1) % 3 = ξ % 3 := by rw [hpow3]; exact Nat.mod_mul_right_mod _ _ _
              rw [h0, Nat.zero_mod] at hm3; exact h3 hm3.symm
            simp only [h3, hnotK, ↓reduceIte, EReal.zero_add]
            split
            · rfl
            · next hc => exact absurd h3 hc
        rw [hsplit3]
        have hterm_last : sumRangeR (3 ^ (m + (K + 1))) (fun ξ => if ξ % 3 ≠ 0 then normSq (syrFourier (m + (K + 1)) ξ) else 0) =
            syrFourierShellL2 (m + 1 + K) := by
          rw [show m + (K + 1) = m + 1 + K by omega]; rfl
        rw [hterm_last]; congr 1
        have hpow_3 : 3 ^ (m + (K + 1)) = 3 * 3 ^ (m + K) := by
          rw [show m + (K + 1) = (m + K) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
        rw [hpow_3, sumRangeR_mul3_split (3 ^ (m + K))]
        have hcon3 : sumRangeR (3 ^ (m + K)) (fun η =>
              (if 3 * η % 3 = 0 then if 3 * η % 3 ^ (K + 1) = 0 then 0 else normSq (syrFourier (m + (K + 1)) (3 * η)) else 0) +
              (if (3 * η + 1) % 3 = 0 then if (3 * η + 1) % 3 ^ (K + 1) = 0 then 0 else normSq (syrFourier (m + (K + 1)) (3 * η + 1)) else 0) +
              (if (3 * η + 2) % 3 = 0 then if (3 * η + 2) % 3 ^ (K + 1) = 0 then 0 else normSq (syrFourier (m + (K + 1)) (3 * η + 2)) else 0)) =
            sumRangeR (3 ^ (m + K)) (fun η => if η % 3 ^ K = 0 then 0 else normSq (syrFourier (m + K) η)) := by
          apply sumRangeR_congr; intro η _
          have h0 : (3 * η) % 3 = 0 := by omega
          have h1 : (3 * η + 1) % 3 ≠ 0 := by omega
          have h2 : (3 * η + 2) % 3 ≠ 0 := by omega
          simp only [h0, h1, h2, ↓reduceIte, EReal.add_zero]
          have hmod_iff : (3 * η) % 3 ^ (K + 1) = 0 ↔ η % 3 ^ K = 0 := by
            have hp : 3 ^ (K + 1) = 3 * 3 ^ K := by rw [Nat.pow_succ, Nat.mul_comm]
            rw [hp, Nat.mul_mod_mul_left]; omega
          have hsf : syrFourier (m + (K + 1)) (3 * η) = syrFourier (m + K) η := by
            have h1' : m + (K + 1) = (m + K) + 1 := by omega
            have h3' : 3 * η = 3 ^ 1 * η := by rw [Nat.pow_one]
            rw [h1', h3']; exact syrFourier_mul_pow3 (m + K) 1 η
          by_cases hηK : η % 3 ^ K = 0
          · have h3K := hmod_iff.mpr hηK; simp only [hηK, h3K, ↓reduceIte]
          · have h3K : (3 * η) % 3 ^ (K + 1) ≠ 0 := fun h => hηK (hmod_iff.mp h)
            simp only [hηK, h3K, ↓reduceIte, hsf]
        rw [hcon3]
        exact ih
    rw [← hn_eq]
    exact hpart k
  rwa [hsum_eq] at hcs

/-- **Dyadic Fourier-`L²` Energy Criterion**:
    If `∑_{d < 2^j} syrFourierShellL2 (2^j + 1 + d) ≤ C / (j + 1)^4` for all `j`, then
    `syrTV (2^j) (2^(j+1)) ≤ √C / (j + 1)^2`, yielding `DyadicTvSummable` and therefore
    Tao's 2019 almost-bounded Collatz orbit theorem (both shortcut `T` and standard `collatz`)! -/
theorem fourier_l2_polylog_implies_tao_almost_bounded
    (hL2 : ∃ C : EReal, 0 ≤ C ∧ ∀ j : Nat,
      sumRangeR (2 ^ j) (fun d => syrFourierShellL2 (2 ^ j + 1 + d)) ≤
        C / (ofNat (j + 1) * ofNat (j + 1) * ofNat (j + 1) * ofNat (j + 1))) :
    (∀ f : Nat → Nat, (∀ B, ∃ N0, ∀ n ≥ N0, B ≤ f n) →
      HasLogDensityZero (fun n => ∀ k, f n ≤ iter T k n)) ∧
    (∀ f : Nat → Nat, (∀ B, ∃ N0, ∀ n ≥ N0, B ≤ f n) →
      HasLogDensityZero (fun n => ∀ s, f n ≤ iter collatz s n)) := by
  obtain ⟨C, hC_nn, hC_bd⟩ := hL2
  have htv_poly : ∃ C' : EReal, 0 ≤ C' ∧ ∀ j : Nat,
      syrTV (2 ^ j) (2 ^ (j + 1)) ≤ C' / (ofNat (j + 1) * ofNat (j + 1)) := by
    refine ⟨C + 1, by grind, fun j => ?_⟩
    have hsq := syrTV_sq_le_fourier_l2 (m := 2 ^ j) (n := 2 ^ (j + 1))
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
    have hsub : 2 ^ (j + 1) - 2 ^ j = 2 ^ j := by rw [Nat.pow_succ]; omega
    rw [hsub] at hsq
    have hbd := le_trans hsq (hC_bd j)
    let D : EReal := ofNat (j + 1) * ofNat (j + 1)
    have hD_pos : 0 < D := mul_pos (ofNat_pos (by omega)) (ofNat_pos (by omega))
    have hC_le_sq : C ≤ (C + 1) * (C + 1) := by
      have := sq_nonneg C; grind
    have hRHS_le : C / (D * D) ≤ ((C + 1) / D) * ((C + 1) / D) := by
      have hDD : ((C + 1) / D) * ((C + 1) / D) = ((C + 1) * (C + 1)) / (D * D) := by
        simp only [div_eq_mul_inv, inv_mul_rev]; grind
      rw [hDD]
      exact div_le_div_of_nonneg_right hC_le_sq (le_of_lt (mul_pos hD_pos hD_pos))
    have hsq_le : syrTV (2 ^ j) (2 ^ (j + 1)) * syrTV (2 ^ j) (2 ^ (j + 1)) ≤
        ((C + 1) / D) * ((C + 1) / D) := by
      have hD4 : ofNat (j + 1) * ofNat (j + 1) * ofNat (j + 1) * ofNat (j + 1) = D * D := by
        dsimp only [D]; grind
      rw [hD4] at hbd
      exact le_trans hbd hRHS_le
    exact Classical.byContradiction fun hgt => by
      have hlt : (C + 1) / D < syrTV (2 ^ j) (2 ^ (j + 1)) := not_le.mp hgt
      have h0 : 0 < (C + 1) / D := div_pos (by grind) hD_pos
      have hm1 := mul_lt_mul_of_pos_right hlt h0
      have hm2 := mul_lt_mul_of_pos_left hlt (lt_trans h0 hlt)
      exact lt_irrefl _ (lt_of_lt_of_le (lt_trans hm1 hm2) hsq_le)
  have hdyad : DyadicTvSummable := by
    obtain ⟨C', hC'_nn, hC'_bd⟩ := htv_poly
    intro ε hε
    obtain ⟨J0, hJ0_pos, hJ0_lt⟩ := exists_invNat_lt (div_pos hε (by grind : (0 : EReal) < 2 * (C' + 1)))
    refine ⟨J0, fun J hJ => ?_⟩
    have hsum_le : sumRangeR (J - J0) (fun d => syrTV (2 ^ (J0 + d)) (2 ^ (J0 + d + 1))) ≤
        (C' + 1) * sumRangeR (J - J0) (fun d => inv (ofNat (J0 + d)) - inv (ofNat (J0 + d + 1))) := by
      rw [← sumRangeR_mul_left]
      apply sumRangeR_le; intro d _
      have hj_pos : (0 : EReal) < ofNat (J0 + d) := ofNat_pos (by omega)
      have hj1_pos : (0 : EReal) < ofNat (J0 + d + 1) := ofNat_pos (by omega)
      have hdiff : inv (ofNat (J0 + d)) - inv (ofNat (J0 + d + 1)) =
          1 / (ofNat (J0 + d) * ofNat (J0 + d + 1)) := by
        have hc1 := mul_inv_cancel (ne_of_lt hj_pos).symm
        have hc2 := mul_inv_cancel (ne_of_lt hj1_pos).symm
        have hadd : ofNat (J0 + d + 1) = ofNat (J0 + d) + 1 := by rw [ofNat_add, ofNat_one]
        rw [div_eq_mul_inv, inv_mul_rev]; grind
      rw [hdiff]
      have hden : ofNat (J0 + d) * ofNat (J0 + d + 1) ≤ ofNat (J0 + d + 1) * ofNat (J0 + d + 1) :=
        mul_le_mul_of_nonneg_right (ofNat_le_iff.mpr (by omega)) (le_of_lt hj1_pos)
      have hinv_le : 1 / (ofNat (J0 + d + 1) * ofNat (J0 + d + 1)) ≤
          1 / (ofNat (J0 + d) * ofNat (J0 + d + 1)) :=
        one_div_le_one_div (mul_pos hj_pos hj1_pos) hden
      have h1 := hC'_bd (J0 + d)
      have h2 := mul_le_mul_of_nonneg_left hinv_le hC'_nn
      have h3 := mul_le_mul_of_nonneg_right (by grind : C' ≤ C' + 1)
        (div_nonneg (le_of_lt zero_lt_one) (le_of_lt (mul_pos hj_pos hj1_pos)))
      have hrew : C' * (1 / (ofNat (J0 + d + 1) * ofNat (J0 + d + 1))) =
          C' / (ofNat (J0 + d + 1) * ofNat (J0 + d + 1)) := by
        rw [div_eq_mul_inv (1 : EReal), EReal.one_mul, ← div_eq_mul_inv]
      rw [hrew] at h2
      exact le_trans h1 (le_trans h2 h3)
    -- Telescope `∑_{d < K} (inv(J0 + d) - inv(J0 + d + 1)) = inv(J0) - inv(J0 + K) ≤ inv(J0)`!
    have htele : ∀ K : Nat, sumRangeR K (fun d => inv (ofNat (J0 + d)) - inv (ofNat (J0 + d + 1))) =
        inv (ofNat J0) - inv (ofNat (J0 + K)) := by
      intro K; induction K with
      | zero => rw [sumRangeR_zero, Nat.add_zero]; grind
      | succ K ih =>
        rw [sumRangeR_succ, ih, show J0 + (K + 1) = J0 + K + 1 by omega]; grind
    rw [htele (J - J0)] at hsum_le
    have hinv_le : inv (ofNat J0) - inv (ofNat (J0 + (J - J0))) ≤ inv (ofNat J0) := by
      have hnn : 0 ≤ inv (ofNat (J0 + (J - J0))) := le_of_lt (inv_pos (ofNat_pos (by omega)))
      grind
    have hinv_eq : inv (ofNat J0) = ofRat (invNatQ J0) := by
      have hpos := ofNat_pos hJ0_pos
      have hc := mul_inv_cancel (ne_of_lt hpos).symm
      have hq : ofRat (invNatQ J0) * ofNat J0 = 1 := by
        have h1 : ofNat J0 = ofRat (J0 : Rat) := rfl
        rw [h1, ← ofRat_mul, rat_invNatQ_mul_self hJ0_pos]; rfl
      grind
    have hfin1 := le_trans hsum_le (mul_le_mul_of_nonneg_left hinv_le (by grind : (0 : EReal) ≤ C' + 1))
    rw [hinv_eq] at hfin1
    have hmul := mul_lt_mul_of_pos_left hJ0_lt (by grind : (0 : EReal) < C' + 1)
    have hlt_eps : (C' + 1) * (ε / (2 * (C' + 1))) < ε := by
      have h2C := mul_inv_cancel (x := (2 * (C' + 1) : EReal)) (by grind)
      have h2 := mul_inv_cancel (x := (2 : EReal)) (by grind)
      have hCp := mul_inv_cancel (x := (C' + 1 : EReal)) (by grind)
      have heq : (C' + 1) * (ε / (2 * (C' + 1))) = ε / 2 := by
        simp only [div_eq_mul_inv, inv_mul_rev]; grind
      rw [heq]; exact div_lt_of_lt_mul (by grind : (0 : EReal) < 2) (by grind)
    exact lt_of_le_of_lt hfin1 (lt_trans hmul hlt_eps)
  exact ⟨dyadic_tv_summable_implies_tao_almost_bounded hdyad,
         dyadic_tv_summable_implies_std_collatz_almost_bounded hdyad⟩

end SyracuseFourierDecay
end CollatzMoonshot
