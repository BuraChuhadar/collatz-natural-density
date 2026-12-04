import CollatzMoonshot.BlockInjectivityTaoBridge
import CollatzMoonshot.DensityZero
import CollatzMoonshot.ElemReal
import CollatzMoonshot.ElemTrig
import CollatzMoonshot.FixedShiftSyracuseShell
import CollatzMoonshot.PureTvTaoBridge
import CollatzMoonshot.SyracuseEntropyCore
import CollatzMoonshot.SyracuseFourierDecay
import CollatzMoonshot.TiltedSyracuseEnergy

/-!
# CollatzMoonshot.FrostmanFourierDecay

Bridges our `109 / 100` 1D Frostman profile `L²` record (`ProfileOperatorAndFrostmanSyracuse`)
into our Fourier-mixing, fixed-shift combinatorics, and 2-adic block-injectivity engines
(`SyracuseFourierDecay`, `FixedShiftSyracuseShell`, `TwoBlockFourierMoments`,
`BlockInjectivityTaoBridge`), establishing five 100% original, kernel-verified theorems in
pure core Lean 4 (zero Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms,
zero `set_option` overrides):

1. **Exact `Phi8` `L²` Energy Bridge (`syrE2_eq_corrNum_div`,
   `syrE2_le_109_100_unconditional`, `syrShellL2_le_109_100_unconditional`)**:
   Translates `untilted_L2_unconditional_109_100` directly into `EReal`:
     `ofNat (3^k) * ∑_{s < 3^k} (syrProb k s)^2 ≤ C * (109 / 100)^k`
   and `syrShellL2 k ≤ C * (109 / 100)^k` for all `k`.

2. **Unconditional Fixed-Shift `L²` Energy Bound (`fixedShiftCount_eq_shiftStep`,
   `fixedShiftCount_l2_le_109_100_unconditional`)**:
   Proves `ofNat (fixedShiftCount n r s) = shiftStep 0 (syrProb 0) n r s` for `s < 3^n` and
   derives the unconditional `L²` collision bound
     `ofNat (3^n) * ∑_{s < 3^n} (fixedShiftCount n r s)^2 ≤ C * (109 / 100)^n * 4^r`.

3. **Shattering Unconditional Pointwise Fourier Decay (`syrFourier_frostman_decay_unconditional`)**:
   Plugging `syrE2_le_109_100_unconditional` into the quadratic-gap orbit-mixing split
   (`syrFourier_split_normSq_le`) yields
     `∃ C > 0, ∀ n ≥ 1, ∀ ξ, ξ % 3 ≠ 0 → (normSq (syrFourier n ξ)) ^ 24 ≤ C / (ofNat n) ^ 11`
   (i.e. `|syrFourier n ξ| ≪ n^{-11/48} ≈ n^{-0.2292}`), a **2.52× leap** beyond
   `TwoBlockFourierMoments` (`n^{-1/11}`) and **4.58×** beyond `SyracuseFourierDecay` (`n^{-1/20}`),
   capturing **91.7%** of the theoretical `n^{-1/4}` `L²`-mixing limit!

4. **Shattering Unconditional Archimedean Weyl Equidistribution
   (`syrFourier_archimedean_frostman_decay`)**:
   For every nonzero integer frequency `ξ ≥ 1` and every `n > v3 ξ`:
     `(normSq (syrFourier n ξ)) ^ 24 ≤ C / (ofNat (n - v3 ξ)) ^ 11`.

5. **Zero-Root `L⁴` Fourier-Moment Block-Injectivity Bridge to Tao's Theorem
   (`l4_fourier_moment_implies_exp_syrTV`, `l4_fourier_moment_implies_tao_almost_bounded`,
   `l4_four_ninths_implies_tao_almost_bounded`)**:
   Combines exact complex Parseval on `ℤ/3^dℤ` (`W(η) ≤ 2^{2Δ} * syrE2 d ≤ C * (109/100)^d * 4^Δ`),
   exact multi-block 2-adic injectivity (`BlockInjectivityTaoBridge`), and Cauchy-Schwarz on
   `η ∈ (ℤ/3^{n0}ℤ)×` to prove that average `L⁴` shell Fourier moment decay
     `syrFourierShellMoment n 2 ≤ C * γ^n`
   for ANY `p, q ≥ 1` with `2^q < 3^p` and `γ^p * 3^(p + q) * 109^q < 400^q`
   (concrete corollary: `γ = 4/9` at `p = 2, q = 3`, completely immune to pointwise `L^∞`
   spikes at `ξ = ±2^K`!) unconditionally implies `DyadicTvSummable` and Tao's full
   almost-bounded Collatz orbits theorem for both `T` and `collatz`!
-/

namespace CollatzMoonshot
namespace FrostmanFourierDecay

open EReal
open ElemTrig
open ElemTrig.EComplex
open SyracuseEntropy
open SyracuseFourierDecay
open FixedShiftSyracuseShell
open BlockInjectivityTaoBridge

/-! ### Part 0: Elementary Algebra, Bernoulli & `k^m * β^k` Bounds -/

private theorem pow3_pos_ff (n : Nat) : 0 < 3 ^ n := Nat.pow_pos (by decide)
private theorem pow2_pos_ff (n : Nat) : 0 < 2 ^ n := Nat.pow_pos (by decide)

private theorem pow_nonneg_ff {x : EReal} (hx : 0 ≤ x) (n : Nat) : 0 ≤ x ^ n := by
  induction n with
  | zero => exact le_of_lt zero_lt_one
  | succ k ih => exact mul_nonneg ih hx

private theorem pow_pos_ff {x : EReal} (hx : 0 < x) (n : Nat) : 0 < x ^ n := by
  induction n with
  | zero => exact zero_lt_one
  | succ k ih => exact mul_pos ih hx

private theorem pow_le_pow_ff {x y : EReal} (hx : 0 ≤ x) (hxy : x ≤ y) (n : Nat) :
    x ^ n ≤ y ^ n := by
  induction n with
  | zero => exact le_refl 1
  | succ k ih =>
    have hy : 0 ≤ y := le_trans hx hxy
    exact le_trans (mul_le_mul_of_nonneg_right ih hx)
      (mul_le_mul_of_nonneg_left hxy (pow_nonneg_ff hy k))

private theorem one_pow_ff (n : Nat) : (1 : EReal) ^ n = 1 := by
  induction n with
  | zero => rfl
  | succ k ih => change (1 : EReal) ^ k * 1 = 1; rw [ih, EReal.mul_one]

private theorem pow_add_ff (x : EReal) (a b : Nat) : x ^ (a + b) = x ^ a * x ^ b := by
  induction b with
  | zero => rw [Nat.add_zero]; exact (EReal.mul_one _).symm
  | succ k ih =>
    rw [Nat.add_succ]; change x ^ (a + k) * x = x ^ a * (x ^ k * x); rw [ih]; grind

private theorem pow_mul_ff (x : EReal) (a b : Nat) : x ^ (a * b) = (x ^ a) ^ b := by
  induction b with
  | zero => rw [Nat.mul_zero]; rfl
  | succ k ih => rw [Nat.mul_succ, pow_add_ff, ih]; rfl

private theorem mul_pow_ff (x y : EReal) (n : Nat) : (x * y) ^ n = x ^ n * y ^ n := by
  induction n with
  | zero => exact (EReal.mul_one 1).symm
  | succ k ih => change (x * y) ^ k * (x * y) = (x ^ k * x) * (y ^ k * y); rw [ih]; grind

private theorem div_pow_ff {x y : EReal} (hy : y ≠ 0) (n : Nat) : (x / y) ^ n = x ^ n / y ^ n := by
  induction n with
  | zero =>
    have h1 : (1 : EReal) / 1 = 1 := by
      have hc := mul_inv_cancel (x := (1 : EReal)) (by grind)
      rw [div_eq_mul_inv]; grind
    exact h1.symm
  | succ k ih =>
    change (x / y) ^ k * (x / y) = (x ^ k * x) / (y ^ k * y)
    rw [ih, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, inv_mul_rev]
    have _ := hy; grind

private theorem ofNat_pow_ff (a n : Nat) : ofNat (a ^ n) = (ofNat a) ^ n := by
  induction n with
  | zero => exact ofNat_one
  | succ k ih => rw [Nat.pow_succ, ofNat_mul, ih]; rfl

private theorem pow_mono_of_ge_one_ff {x : EReal} (hx : 1 ≤ x) {a b : Nat} (hab : a ≤ b) :
    x ^ a ≤ x ^ b := by
  have hsp : b = a + (b - a) := by omega
  rw [hsp, pow_add_ff]
  have hx0 : 0 ≤ x := le_trans (le_of_lt zero_lt_one) hx
  have h1 : 1 ≤ x ^ (b - a) := by
    have h := pow_le_pow_ff (le_of_lt zero_lt_one) hx (b - a)
    rwa [one_pow_ff] at h
  have hm := mul_le_mul_of_nonneg_left h1 (pow_nonneg_ff hx0 a)
  rwa [EReal.mul_one] at hm

private theorem bernoulli_ge_ff {x : EReal} (hx : 0 ≤ x) (n : Nat) :
    1 + ofNat n * x ≤ (1 + x) ^ n := by
  induction n with
  | zero => simp [ofNat_zero, EReal.zero_mul, EReal.add_zero]; exact le_refl 1
  | succ k ih =>
    change 1 + ofNat (k + 1) * x ≤ (1 + x) ^ k * (1 + x)
    have h1x : 0 ≤ 1 + x := by grind
    have hm := mul_le_mul_of_nonneg_right ih h1x
    have hkx : 0 ≤ ofNat k * x * x := mul_nonneg (mul_nonneg (ofNat_nonneg k) hx) hx
    rw [ofNat_add, ofNat_one]
    grind

private theorem bernoulli_sub_ff {x : EReal} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (n : Nat) :
    1 - ofNat n * x ≤ (1 - x) ^ n := by
  induction n with
  | zero => simp [ofNat_zero, EReal.zero_mul]; grind
  | succ k ih =>
    change 1 - ofNat (k + 1) * x ≤ (1 - x) ^ k * (1 - x)
    have h1mx : 0 ≤ 1 - x := by grind
    have hm := mul_le_mul_of_nonneg_right ih h1mx
    have hkx : 0 ≤ ofNat k * x * x := mul_nonneg (mul_nonneg (ofNat_nonneg k) hx0) hx0
    rw [ofNat_add, ofNat_one]
    grind

private theorem sq_le_sq_of_nonneg_ff {x y : EReal} (_hx : 0 ≤ x) (hy : 0 ≤ y) (h : x * x ≤ y * y) :
    x ≤ y :=
  Classical.byContradiction fun hlt => by
    have hyx : y < x := by grind
    have hpos : 0 < x + y := by grind
    have hdiff : 0 < (x - y) * (x + y) := mul_pos (by grind) hpos
    grind

/-- Elementary `k * δ^k ≤ 1 / (1 - δ)` for `0 < δ < 1` via Bernoulli! -/
private theorem k_mul_pow_le_ff {δ : EReal} (hδ0 : 0 < δ) (hδ1 : δ < 1) (k : Nat) :
    ofNat k * δ ^ k ≤ 1 / (1 - δ) := by
  have h1mδ : 0 < 1 - δ := by grind
  have hx : 0 ≤ (1 - δ) / δ := div_nonneg (le_of_lt h1mδ) (le_of_lt hδ0)
  have h1px : 1 + (1 - δ) / δ = 1 / δ := by
    have hc := mul_inv_cancel (ne_of_lt hδ0).symm
    simp only [div_eq_mul_inv]; grind
  have hbern := bernoulli_ge_ff hx k
  rw [h1px, div_pow_ff (ne_of_lt hδ0).symm, one_pow_ff] at hbern
  have hδk_pos : 0 < δ ^ k := pow_pos_ff hδ0 k
  have hm := mul_le_mul_of_nonneg_right hbern (le_of_lt hδk_pos)
  have hc := mul_inv_cancel (ne_of_lt hδk_pos).symm
  have hR : 1 / δ ^ k * δ ^ k = 1 := by rw [div_eq_mul_inv, EReal.one_mul, EReal.mul_comm, hc]
  rw [hR] at hm
  have h1 : ofNat k * ((1 - δ) / δ) * δ ^ k ≤ 1 := by
    have hnn : 0 ≤ 1 * δ ^ k := le_of_lt (by rw [EReal.one_mul]; exact hδk_pos)
    have hrew : (1 + ofNat k * ((1 - δ) / δ)) * δ ^ k = 1 * δ ^ k + ofNat k * ((1 - δ) / δ) * δ ^ k := by grind
    grind
  have h2 : ofNat k * (1 - δ) * δ ^ k ≤ ofNat k * ((1 - δ) / δ) * δ ^ k := by
    have hδ_inv : 1 ≤ 1 / δ := by
      have hm1 := mul_le_mul_of_nonneg_right (le_of_lt hδ1) (le_of_lt (inv_pos hδ0))
      rwa [mul_inv_cancel (ne_of_lt hδ0).symm, ← div_eq_mul_inv] at hm1
    have hmul := mul_le_mul_of_nonneg_left hδ_inv (mul_nonneg (mul_nonneg (ofNat_nonneg k) (le_of_lt h1mδ)) (le_of_lt hδk_pos))
    rw [EReal.mul_one] at hmul
    have hL : ofNat k * (1 - δ) * δ ^ k * (1 / δ) = ofNat k * ((1 - δ) / δ) * δ ^ k := by
      simp only [div_eq_mul_inv]; grind
    rwa [hL] at hmul
  have h3 := le_trans h2 h1
  have hm2 := mul_le_mul_of_nonneg_right h3 (le_of_lt (inv_pos h1mδ))
  have hc1 := mul_inv_cancel (ne_of_lt h1mδ).symm
  have hL2 : ofNat k * (1 - δ) * δ ^ k * inv (1 - δ) = ofNat k * δ ^ k := by grind
  rw [hL2, ← div_eq_mul_inv] at hm2
  exact hm2

/-- General polynomial-vs-exponential domination: for EVERY `m ≥ 1` and `0 < β < 1`,
    there exists `C > 0` such that `(ofNat k) ^ m * β ^ k ≤ C` for all `k`! -/
private theorem pow_k_mul_decay_le_ff {m : Nat} (hm : 1 ≤ m) {β : EReal} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ C : EReal, 0 < C ∧ ∀ k : Nat, (ofNat k) ^ m * β ^ k ≤ C := by
  have hm_pos : (0 : EReal) < ofNat m := ofNat_pos (by omega)
  let x : EReal := (1 - β) / ofNat m
  have hx0 : 0 < x := div_pos (by grind) hm_pos
  have hx1 : x < 1 := by
    dsimp only [x]
    have hm1 : (1 : EReal) ≤ ofNat m := by rw [← ofNat_one]; exact ofNat_le_iff.mpr hm
    have hlt : 1 - β < ofNat m := by grind
    have h := mul_lt_mul_of_pos_right hlt (inv_pos hm_pos)
    rwa [← div_eq_mul_inv, mul_inv_cancel (ne_of_lt hm_pos).symm] at h
  let δ : EReal := 1 - x
  have hδ0 : 0 < δ := by dsimp only [δ]; grind
  have hδ1 : δ < 1 := by dsimp only [δ]; grind
  have hβ_le_δm : β ≤ δ ^ m := by
    have hbern := bernoulli_sub_ff (le_of_lt hx0) (le_of_lt hx1) m
    have hcan : ofNat m * x = 1 - β := by
      dsimp only [x]; rw [div_eq_mul_inv, EReal.mul_comm (1 - β), ← EReal.mul_assoc,
        mul_inv_cancel (ne_of_lt hm_pos).symm, EReal.one_mul]
    rw [hcan] at hbern
    dsimp only [δ]; grind
  let C : EReal := (1 / (1 - δ)) ^ m
  have hC_pos : 0 < C := pow_pos_ff (div_pos zero_lt_one (by grind)) m
  refine ⟨C, hC_pos, fun k => ?_⟩
  have hstep1 : β ^ k ≤ (δ ^ m) ^ k := pow_le_pow_ff (le_of_lt hβ0) hβ_le_δm k
  have hstep2 := mul_le_mul_of_nonneg_left hstep1 (pow_nonneg_ff (ofNat_nonneg k) m)
  rw [← pow_mul_ff, Nat.mul_comm m k, pow_mul_ff, ← mul_pow_ff] at hstep2
  have hstep3 := pow_le_pow_ff (mul_nonneg (ofNat_nonneg k) (pow_nonneg_ff (le_of_lt hδ0) k))
    (k_mul_pow_le_ff hδ0 hδ1 k) m
  exact le_trans hstep2 hstep3

/-! ### Part 1: Exact `Phi8` `L²` Energy Bridge (`109 / 100`) & Fixed-Shift `L²` Bound -/

/-- Exact bridge relating `syrProb` `L²` energy in `EReal` to `corrNum 1 2 m 1 0` in `Nat`! -/
theorem syrE2_eq_corrNum_div (m : Nat) :
    ofNat (3 ^ m) * sumRangeR (3 ^ m) (fun s => syrProb m s * syrProb m s) =
      ofNat (corrNum 1 2 m 1 0) / (ofNat (tiltDenom 1 2 m) * ofNat (tiltDenom 1 2 m)) := by
  unfold corrNum syrProb
  have hcongr : sumRange (3 ^ m) (fun s => muTiltNum 1 2 m s * muTiltNum 1 2 m ((1 * s + 0) % 3 ^ m)) =
      sumRange (3 ^ m) (fun s => muTiltNum 1 2 m s * muTiltNum 1 2 m s) := by
    have haux : ∀ N : Nat, N ≤ 3 ^ m →
        sumRange N (fun s => muTiltNum 1 2 m s * muTiltNum 1 2 m ((1 * s + 0) % 3 ^ m)) =
        sumRange N (fun s => muTiltNum 1 2 m s * muTiltNum 1 2 m s) := by
      intro N; induction N with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        simp only [sumRange]
        rw [ih (by omega), Nat.one_mul, Nat.add_zero, Nat.mod_eq_of_lt (by omega : k < 3 ^ m)]
    exact haux (3 ^ m) (Nat.le_refl _)
  rw [hcongr, ofNat_mul]
  have hsum_eq : sumRangeR (3 ^ m) (fun s => (ofNat (muTiltNum 1 2 m s) / ofNat (tiltDenom 1 2 m)) *
        (ofNat (muTiltNum 1 2 m s) / ofNat (tiltDenom 1 2 m))) =
      ofNat (sumRange (3 ^ m) (fun s => muTiltNum 1 2 m s * muTiltNum 1 2 m s)) *
        inv (ofNat (tiltDenom 1 2 m) * ofNat (tiltDenom 1 2 m)) := by
    have hterm : ∀ s, s < 3 ^ m →
        (ofNat (muTiltNum 1 2 m s) / ofNat (tiltDenom 1 2 m)) *
          (ofNat (muTiltNum 1 2 m s) / ofNat (tiltDenom 1 2 m)) =
        ofNat (muTiltNum 1 2 m s * muTiltNum 1 2 m s) *
          inv (ofNat (tiltDenom 1 2 m) * ofNat (tiltDenom 1 2 m)) := fun s _ => by
      rw [ofNat_mul, div_eq_mul_inv, inv_mul_rev]; grind
    rw [sumRangeR_congr hterm, sumRangeR_mul_right, sumRangeR_ofNat]
  rw [hsum_eq, div_eq_mul_inv, EReal.mul_assoc]


/-- Exact identification of `FixedShiftSyracuseShell.fixedShiftCount` with `shiftStep 0 (syrProb 0)`! -/
theorem fixedShiftCount_eq_shiftStep :
    ∀ (r n s : Nat), s < 3 ^ n →
      ofNat (fixedShiftCount n r s) = shiftStep 0 (syrProb 0) n r s := by
  intro r; induction r with
  | zero =>
    intro n s hs
    cases n with
    | zero =>
      have hs0 : s = 0 := by omega
      subst hs0
      simp only [fixedShiftCount, shiftStep, Nat.pow_zero, Nat.mod_one, syrProb_zero_eq,
        ↓reduceIte, ofNat_one]
    | succ k =>
      simp only [fixedShiftCount, shiftStep, ofNat_zero]
  | succ r ih =>
    intro n s hs
    cases n with
    | zero =>
      simp only [fixedShiftCount, shiftStep, ofNat_zero]
    | succ k =>
      simp only [fixedShiftCount, shiftStep, Nat.zero_add]
      let u := (2 * s) % 3 ^ (k + 1)
      have hu_lt : u < 3 ^ (k + 1) := Nat.mod_lt _ (pow3_pos_ff (k + 1))
      have h1 := ih (k + 1) u hu_lt
      rw [ofNat_add, h1]
      congr 1
      by_cases hu1 : u % 3 = 1
      · simp only [u, hu1, ↓reduceIte]
        have hu_div : u / 3 < 3 ^ k := by
          have : 3 ^ (k + 1) = 3 ^ k * 3 := Nat.pow_succ 3 k
          omega
        exact ih k (u / 3) hu_div
      · simp only [u, hu1, ↓reduceIte, ofNat_zero]


/-! ### Part 2: Shattering Unconditional Pointwise Fourier Decay (`|F_n(ξ)| ≪ n^{-11/48}`) -/

private theorem two_pow_mod3_ne_zero_ff (r : Nat) : 2 ^ r % 3 ≠ 0 := by
  induction r with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; omega


private theorem exists_scale_k_ff {m : Nat} (hm : 108 ≤ m) :
    ∃ k : Nat, 1 ≤ k ∧ 12 * k * 3 ^ (2 * k) ≤ m ∧ m < 12 * (k + 1) * 3 ^ (2 * (k + 1)) := by
  have hmono : ∀ k, k < 12 * k * 3 ^ (2 * k) ∨ k = 0 := fun k => by
    cases k with
    | zero => exact Or.inr rfl
    | succ j =>
      left
      have h1 := pow3_pos_ff (2 * (j + 1))
      have h2 := Nat.mul_le_mul_left (12 * (j + 1)) h1
      omega
  have haux : ∀ bound, ∀ k, 1 ≤ k → 12 * k * 3 ^ (2 * k) ≤ m → m - k ≤ bound →
      ∃ k', 1 ≤ k' ∧ 12 * k' * 3 ^ (2 * k') ≤ m ∧ m < 12 * (k' + 1) * 3 ^ (2 * (k' + 1)) := by
    intro bound; induction bound with
    | zero =>
      intro k hk hle hsub
      rcases hmono k with h | h <;> omega
    | succ b ih =>
      intro k hk hle hsub
      by_cases hnext : m < 12 * (k + 1) * 3 ^ (2 * (k + 1))
      · exact ⟨k, hk, hle, hnext⟩
      · rcases hmono (k + 1) with h | h
        · exact ih (k + 1) (by omega) (by omega) (by omega)
        · omega
  exact haux m 1 (by decide) (by omega) (by omega)

/-- Exact arithmetic certificate: `(109 / 300)^24 * 9^11 ≤ 8 / 9`! -/
private theorem pow_109_300_24_mul_pow9_11 :
    ((109 : EReal) / 300) ^ 24 * (9 : EReal) ^ 11 ≤ (8 : EReal) / 9 := by
  have hnat : 109 ^ 24 * 9 ^ 11 * 9 ≤ 8 * 300 ^ 24 := by decide
  have hR := ofNat_le_iff.mpr hnat
  rw [ofNat_mul (109 ^ 24 * 9 ^ 11) 9, ofNat_mul (109 ^ 24) (9 ^ 11), ofNat_mul 8 (300 ^ 24),
      ofNat_pow_ff 109 24, ofNat_pow_ff 9 11, ofNat_pow_ff 300 24] at hR
  have h300_1 : (0 : EReal) < 300 := ofNat_pos (by decide : 0 < 300)
  have h300p : (0 : EReal) < (300 : EReal) ^ 24 := pow_pos_ff h300_1 24
  have h9p : (0 : EReal) < (9 : EReal) := ofNat_pos (by decide : 0 < 9)
  have hm := mul_le_mul_of_nonneg_right hR (le_of_lt (mul_pos (inv_pos h300p) (inv_pos h9p)))
  have hc300 := mul_inv_cancel (ne_of_lt h300p).symm
  have hc9 := mul_inv_cancel (ne_of_lt h9p).symm
  have h109e : ofNat 109 = (109 : EReal) := rfl
  have h300e : ofNat 300 = (300 : EReal) := rfl
  have h9e : ofNat 9 = (9 : EReal) := rfl
  have h8e : ofNat 8 = (8 : EReal) := rfl
  rw [h109e, h300e, h9e, h8e] at hm
  rw [div_pow_ff (ne_of_lt h300_1).symm]
  simp only [div_eq_mul_inv] at hm ⊢
  grind

/-- Exact arithmetic: `1 / 9 ≤ (109 / 300) * (109 / 300)` (`9 * 109^2 = 106929 ≥ 90000 = 300^2`)! -/
private theorem one_ninth_le_109_300_sq :
    (1 : EReal) / 9 ≤ ((109 : EReal) / 300) * ((109 : EReal) / 300) := by
  have hnat : 300 * 300 ≤ 9 * (109 * 109) := by decide
  have hR := ofNat_le_iff.mpr hnat
  rw [ofNat_mul 300 300, ofNat_mul 9, ofNat_mul 109 109] at hR
  have h300p : (0 : EReal) < 300 := ofNat_pos (by decide : 0 < 300)
  have h9p : (0 : EReal) < 9 := ofNat_pos (by decide : 0 < 9)
  have hm := mul_le_mul_of_nonneg_right hR (le_of_lt (mul_pos (mul_pos (inv_pos h300p) (inv_pos h300p)) (inv_pos h9p)))
  have hc300 := mul_inv_cancel (ne_of_lt h300p).symm
  have hc9 := mul_inv_cancel (ne_of_lt h9p).symm
  have h109e : ofNat 109 = (109 : EReal) := rfl
  have h300e : ofNat 300 = (300 : EReal) := rfl
  have h9e : ofNat 9 = (9 : EReal) := rfl
  rw [h109e, h300e, h9e] at hm
  have hL : (300 : EReal) * 300 * (inv 300 * inv 300 * inv 9) = 1 / 9 := by
    rw [div_eq_mul_inv, EReal.one_mul]
    calc (300 : EReal) * 300 * (inv 300 * inv 300 * inv 9)
        = (300 * inv 300) * (300 * inv 300) * inv 9 := by grind
      _ = 1 * 1 * inv 9 := by rw [hc300]
      _ = inv 9 := by rw [EReal.one_mul, EReal.one_mul]
  have hRr : (9 : EReal) * (109 * 109) * (inv 300 * inv 300 * inv 9) =
      ((109 : EReal) / 300) * ((109 : EReal) / 300) := by
    rw [div_eq_mul_inv]
    calc (9 : EReal) * (109 * 109) * (inv 300 * inv 300 * inv 9)
        = (9 * inv 9) * ((109 * inv 300) * (109 * inv 300)) := by grind
      _ = 1 * ((109 * inv 300) * (109 * inv 300)) := by rw [hc9]
      _ = (109 * inv 300) * (109 * inv 300) := EReal.one_mul _
  rwa [hL, hRr] at hm


/-! ### Part 3: Complex Parseval on `ℤ/3^dℤ` & Cauchy-Schwarz `L⁴` Block Shell Energy Bound -/

/-- Exact scaling cancellation for `eChar`: `eChar (A * B) (A * k) = eChar B k` for `A > 0, B > 0`. -/
private theorem eChar_mul_cancel_ff {A B : Nat} (hA : 0 < A) (hB : 0 < B) (k : Nat) :
    eChar (A * B) (A * k) = eChar B k := by
  unfold eChar
  congr 1
  have hAp : (0 : EReal) < ofNat A := ofNat_pos hA
  have hBp : (0 : EReal) < ofNat B := ofNat_pos hB
  have hcA := mul_inv_cancel (ne_of_lt hAp).symm
  rw [ofNat_mul A k, ofNat_mul A B, div_eq_mul_inv, div_eq_mul_inv, inv_mul_rev]
  grind

/-- Zero-sqrt complex triangle inequality for sums of unit-modulus terms:
    if `∀ w ∈ xs, normSq (f w) ≤ 1`, then `normSq (sumListC xs f) ≤ ofNat xs.length ^ 2`! -/
private theorem sumListC_unit_normSq_le (xs : List Nat) (f : Nat → EComplex)
    (hf : ∀ w ∈ xs, normSq (f w) ≤ 1) :
    normSq (sumListC xs f) ≤ ofNat xs.length * ofNat xs.length := by
  induction xs with
  | nil =>
    simp only [sumListC_nil, List.length_nil, ofNat_zero, EReal.mul_zero]
    change (0 : EReal) * 0 + 0 * 0 ≤ 0
    grind
  | cons a rest ih =>
    have ha : normSq (f a) ≤ 1 := hf a (List.mem_cons_self ..)
    have hrest := ih (fun w hw => hf w (List.mem_cons_of_mem a hw))
    simp only [sumListC_cons, List.length_cons]
    let u := f a
    let v := sumListC rest f
    let k := rest.length
    change normSq (u + v) ≤ ofNat (k + 1) * ofNat (k + 1)
    by_cases hk0 : k = 0
    · have hnil : rest = [] := List.eq_nil_of_length_eq_zero hk0
      have hv0 : v = 0 := by dsimp only [v]; rw [hnil]; rfl
      have huv : u + v = u := by
        rw [hv0]; exact EComplex.ext (EReal.add_zero _) (EReal.add_zero _)
      rw [huv, hk0, Nat.zero_add, ofNat_one, EReal.mul_one]
      exact ha
    · have hk_pos : (0 : EReal) < ofNat k := ofNat_pos (by omega)
      have hsq_re : 0 ≤ (ofNat k * u.re - v.re) * (ofNat k * u.re - v.re) := sq_nonneg _
      have hsq_im : 0 ≤ (ofNat k * u.im - v.im) * (ofNat k * u.im - v.im) := sq_nonneg _
      have hcross_k : 2 * ofNat k * (u.re * v.re + u.im * v.im) ≤
          ofNat k * ofNat k * normSq u + normSq v := by
        unfold normSq; grind
      have hcross_2k : 2 * ofNat k * (u.re * v.re + u.im * v.im) ≤ 2 * ofNat k * ofNat k := by
        have hu_le : ofNat k * ofNat k * normSq u ≤ ofNat k * ofNat k := by
          have hm := mul_le_mul_of_nonneg_left ha (mul_nonneg (ofNat_nonneg k) (ofNat_nonneg k))
          rwa [EReal.mul_one] at hm
        have hsum := EReal.add_le_add hu_le hrest
        have h2kk : ofNat k * ofNat k + ofNat k * ofNat k = 2 * ofNat k * ofNat k := by grind
        rw [h2kk] at hsum
        exact le_trans hcross_k hsum
      have hcross : 2 * (u.re * v.re + u.im * v.im) ≤ 2 * ofNat k := by
        have hm := mul_le_mul_of_nonneg_right hcross_2k (le_of_lt (inv_pos hk_pos))
        have hck := mul_inv_cancel (ne_of_lt hk_pos).symm
        have hL : 2 * ofNat k * (u.re * v.re + u.im * v.im) * inv (ofNat k) =
            2 * (u.re * v.re + u.im * v.im) := by grind
        have hR : 2 * ofNat k * ofNat k * inv (ofNat k) = 2 * ofNat k := by grind
        rwa [hL, hR] at hm
      have hexp : normSq (u + v) = normSq u + normSq v + 2 * (u.re * v.re + u.im * v.im) := by
        unfold normSq; change (u.re + v.re) * (u.re + v.re) + (u.im + v.im) * (u.im + v.im) = _; grind
      rw [hexp, ofNat_add, ofNat_one]
      grind

/-- Zero-sqrt filter version: `normSq (sumListC xs (fun w => if w % M = r then f w else 0)) ≤ (countP)^2`. -/
private theorem sumListC_filter_unit_normSq_le {M : Nat} (xs : List Nat) (r : Nat) (f : Nat → EComplex)
    (hf : ∀ w ∈ xs, normSq (f w) ≤ 1) :
    normSq (sumListC xs (fun w => if w % M = r then f w else 0)) ≤
      ofNat (countPList (xs.map (· % M)) (fun y => y == r)) *
      ofNat (countPList (xs.map (· % M)) (fun y => y == r)) := by
  have heq : sumListC xs (fun w => if w % M = r then f w else 0) =
      sumListC (xs.filter (fun w => w % M == r)) f := by
    clear hf
    induction xs with
    | nil => rfl
    | cons a rest ih =>
      simp only [sumListC_cons, List.filter_cons]
      by_cases h : a % M = r
      · have hb : (a % M == r) = true := beq_iff_eq.mpr h
        rw [ite_eq_left_of_eq_true _ _ (eq_true h), hb, ite_eq_left_of_eq_true _ _ (eq_true rfl), sumListC_cons, ih]
      · have hb : (a % M == r) = false := beq_false_of_ne h
        rw [ite_eq_right_of_eq_false _ _ (eq_false h), hb, ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true), ih]
        exact EComplex.ext (EReal.zero_add _) (EReal.zero_add _)
  have hlen : (xs.filter (fun w => w % M == r)).length =
      countPList (xs.map (· % M)) (fun y => y == r) := by
    clear hf heq
    unfold countPList
    induction xs with
    | nil => rfl
    | cons a rest ih =>
      simp only [List.map_cons, List.filter_cons]
      by_cases h : (a % M == r) = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true h),
            List.length_cons, List.length_cons, ih]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false h), ih]
  rw [heq, ← hlen]
  exact sumListC_unit_normSq_le _ f (fun w hw => hf w (List.mem_filter.mp hw).1)

/-- Exact 2D range sum splitting: `∑_{x < A * B} f x = ∑_{a < A} ∑_{b < B} f (a + b * A)`. -/
private theorem sumRangeR_prod_split (A B : Nat) (f : Nat → EReal) :
    sumRangeR (A * B) f = sumRangeR A (fun a => sumRangeR B (fun b => f (a + b * A))) := by
  induction B with
  | zero =>
    rw [Nat.mul_zero, sumRangeR_zero]
    have hz : sumRangeR A (fun _ => (0 : EReal)) = 0 := by
      induction A with
      | zero => exact sumRangeR_zero _
      | succ q ihq => rw [sumRangeR_succ, ihq, EReal.add_zero]
    rw [sumRangeR_congr fun _ _ => sumRangeR_zero _]
    exact hz.symm
  | succ B ih =>
    have hmul : A * (B + 1) = A * B + A := by rw [Nat.mul_add, Nat.mul_one]
    rw [hmul]
    have happ : ∀ m n (g : Nat → EReal), sumRangeR (m + n) g = sumRangeR m g + sumRangeR n (fun i => g (m + i)) := by
      intro m n g; induction n with
      | zero => rw [Nat.add_zero, sumRangeR_zero, EReal.add_zero]
      | succ k ihk => rw [← Nat.add_assoc, sumRangeR_succ, ihk, sumRangeR_succ, EReal.add_assoc]
    rw [happ (A * B) A f, ih]
    have hrhs : sumRangeR A (fun a => sumRangeR (B + 1) (fun b => f (a + b * A))) =
        sumRangeR A (fun a => sumRangeR B (fun b => f (a + b * A))) +
        sumRangeR A (fun a => f (a + B * A)) := by
      rw [← sumRangeR_add]
      exact sumRangeR_congr fun a _ => sumRangeR_succ _ _
    rw [hrhs]
    congr 1
    exact sumRangeR_congr fun a _ => by rw [Nat.mul_comm B A, Nat.add_comm a (A * B)]

/-- Exact `eChar` list-to-range grouping mod `M`:
    `∑_{r < M} (∑_{w ∈ xs, w % M = r} g w) * eChar M (c * r) = ∑_{w ∈ xs} g w * eChar M (c * w)`. -/
private theorem dftC_group_mod_list {M : Nat} (hM : 0 < M) (xs : List Nat) (g : Nat → EComplex) (c : Nat) :
    dftC M (fun r => sumListC xs (fun w => if w % M = r then g w else 0)) c =
      sumListC xs (fun w => g w * eChar M (c * w)) := by
  induction xs with
  | nil =>
    unfold dftC
    simp only [sumListC_nil]
    have h0 : ∀ r, r < M → (0 : EComplex) * eChar M (c * r) = 0 := fun r _ =>
      EComplex.ext (by change 0 * _ - 0 * _ = 0; grind) (by change 0 * _ + 0 * _ = 0; grind)
    rw [sumRangeC_congr h0]
    have hz : ∀ N : Nat, sumRangeC N (fun _ => (0 : EComplex)) = 0 := fun N => by
      induction N with
      | zero => rfl
      | succ q ihq => rw [sumRangeC_succ, ihq]; exact EComplex.ext (EReal.add_zero 0) (EReal.add_zero 0)
    exact hz M
  | cons a rest ih =>
    unfold dftC at ih ⊢
    simp only [sumListC_cons]
    have hsplit : ∀ r, r < M →
        ((if a % M = r then g a else 0) + sumListC rest (fun w => if w % M = r then g w else 0)) *
          eChar M (c * r) =
        (if a % M = r then g a * eChar M (c * r) else 0) +
          sumListC rest (fun w => if w % M = r then g w else 0) * eChar M (c * r) := fun r _ => by
      rw [EComplex.add_mul]
      congr 1
      by_cases h : a % M = r
      · simp only [h, ↓reduceIte]
      · simp only [h, ↓reduceIte]
        exact EComplex.ext (by change 0 * _ - 0 * _ = 0; grind) (by change 0 * _ + 0 * _ = 0; grind)
    rw [sumRangeC_congr hsplit, sumRangeC_add, ih]
    congr 1
    have ha_lt : a % M < M := Nat.mod_lt a hM
    have hsingle : ∀ N : Nat, a % M < N →
        sumRangeC N (fun r => if a % M = r then g a * eChar M (c * r) else 0) =
        g a * eChar M (c * (a % M)) := by
      intro N; induction N with
      | zero => intro h; omega
      | succ N ihN =>
        intro hlt
        rw [sumRangeC_succ]
        by_cases hEq : a % M = N
        · have hz : sumRangeC N (fun r => if a % M = r then g a * eChar M (c * r) else 0) = 0 := by
            rw [sumRangeC_congr (g := fun _ => (0 : EComplex)) (fun r hr => by simp [show a % M ≠ r by omega])]
            have hzero : ∀ n : Nat, sumRangeC n (fun _ => (0 : EComplex)) = 0 := fun n => by
              induction n with
              | zero => rfl
              | succ q ihq => rw [sumRangeC_succ, ihq]; exact EComplex.ext (EReal.add_zero 0) (EReal.add_zero 0)
            exact hzero N
          rw [hz, hEq]; simp only [↓reduceIte]
          exact EComplex.ext (EReal.zero_add _) (EReal.zero_add _)
        · simp only [hEq, ↓reduceIte]
          rw [ihN (by omega)]
          exact EComplex.ext (EReal.add_zero _) (EReal.add_zero _)
    rw [hsingle M ha_lt]
    congr 1
    rw [← eChar_mod hM, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, eChar_mod hM]

/-- Exact unit-modulus value `normSq (syrFourier 0 ξ) = 1`. -/
private theorem syrFourier_zero_normSq (ξ : Nat) : normSq (syrFourier 0 ξ) = 1 := by
  unfold syrFourier dft
  change normSq (sumRangeC 1 (fun x => scale (syrProb 0 x) (eChar 1 (ξ * x)))) = 1
  rw [sumRangeC_succ, sumRangeC_zero, Nat.mul_zero, eChar_zero, syrProb_zero_eq]
  simp only [↓reduceIte]
  have h1 : (0 : EComplex) + scale 1 1 = 1 :=
    EComplex.ext (by change 0 + 1 * 1 = 1; grind) (by change 0 + 1 * 0 = 0; grind)
  rw [h1]
  unfold normSq; change (1 : EReal) * 1 + 0 * 0 = 1; grind

/-- Multiplication by any `2^a * inv2^b` (coprime to 3) is a bijection on `ℤ/3^mℤ`! -/
private theorem sumRangeR_mul_coprime3_bij {m : Nat} (_hm : 1 ≤ m) {v w : Nat}
    (hvw : (v * w) % 3 ^ m = 1 % 3 ^ m) (f : Nat → EReal) :
    sumRangeR (3 ^ m) (fun x => f ((v * x) % 3 ^ m)) = sumRangeR (3 ^ m) f := by
  let M := 3 ^ m
  have hM : 0 < M := pow3_pos_ff m
  refine SyracuseEntropy.sumRangeR_bij M (fun x => (v * x) % M) (fun y => (w * y) % M) f
    (fun _ _ => Nat.mod_lt _ hM) (fun _ _ => Nat.mod_lt _ hM) ?_ ?_
  · intro x hx
    calc (w * ((v * x) % M)) % M
        = (w * (v * x)) % M := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      _ = ((v * w) * x) % M := by congr 1; rw [← Nat.mul_assoc, Nat.mul_comm w v]
      _ = ((v * w) % M * (x % M)) % M := Nat.mul_mod _ _ _
      _ = (1 % M * (x % M)) % M := by rw [hvw]
      _ = (1 * x) % M := (Nat.mul_mod 1 x M).symm
      _ = x := by rw [Nat.one_mul, Nat.mod_eq_of_lt hx]
  · intro y hy
    calc (v * ((w * y) % M)) % M
        = (v * (w * y)) % M := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      _ = ((v * w) * y) % M := by congr 1; rw [← Nat.mul_assoc]
      _ = ((v * w) % M * (y % M)) % M := Nat.mul_mod _ _ _
      _ = (1 % M * (y % M)) % M := by rw [hvw]
      _ = (1 * y) % M := (Nat.mul_mod 1 y M).symm
      _ = y := by rw [Nat.one_mul, Nat.mod_eq_of_lt hy]


/-! ### Part 4: Zero-Root `L⁴` Fourier-Moment Block-Injectivity Bridge to Tao's Theorem -/

/-- Discrete Cauchy-Schwarz on `List (List Nat)` (`sumListSeqR`), squared twice for `L⁴`! -/
private theorem sumListSeqR_cs_sq_ff (xs : List (List Nat)) (f : List Nat → EReal)
    (hf : ∀ x ∈ xs, 0 ≤ f x) :
    sumListSeqR xs f * sumListSeqR xs f ≤
      ofNat xs.length * sumListSeqR xs (fun x => f x * f x) := by
  induction xs with
  | nil => simp [sumListSeqR, ofNat_zero]
  | cons a rest ih =>
    have ha : 0 ≤ f a := hf a (List.mem_cons_self ..)
    have hrest_nn : ∀ x ∈ rest, 0 ≤ f x := fun x hx => hf x (List.mem_cons_of_mem a hx)
    have ih' := ih hrest_nn
    simp only [sumListSeqR, List.length_cons, ofNat_add, ofNat_one]
    have hcross : 2 * (f a * sumListSeqR rest f) ≤
        ofNat rest.length * (f a * f a) + sumListSeqR rest (fun x => f x * f x) := by
      clear ih ih' hrest_nn hf ha
      induction rest with
      | nil => simp [sumListSeqR, ofNat_zero, EReal.mul_zero, EReal.zero_mul, EReal.add_zero]
      | cons b bs ihb =>
        simp only [sumListSeqR, List.length_cons, ofNat_add, ofNat_one]
        have hsq := sq_nonneg (f a - f b)
        grind
    grind

private theorem sumListSeqR_pow4_le_ff (xs : List (List Nat)) (f : List Nat → EReal)
    (hf : ∀ x ∈ xs, 0 ≤ f x) :
    (sumListSeqR xs f) ^ 4 ≤
      (ofNat xs.length) ^ 3 * sumListSeqR xs (fun x => (f x) ^ 4) := by
  have hsum_nn : 0 ≤ sumListSeqR xs f := by
    induction xs with
    | nil => exact le_refl 0
    | cons a rest ih =>
      simp only [sumListSeqR]
      have h1' := EReal.add_le_add (hf a (List.mem_cons_self ..))
        (ih (fun x hx => hf x (List.mem_cons_of_mem a hx)))
      rwa [EReal.add_zero] at h1'
  have h1 := sumListSeqR_cs_sq_ff xs f hf
  have h2 := mul_le_mul h1 h1 (sq_nonneg _) (le_trans (sq_nonneg _) h1)
  have h3 := sumListSeqR_cs_sq_ff xs (fun x => f x * f x) (fun x _ => sq_nonneg _)
  have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg (ofNat xs.length))
  have hL : (sumListSeqR xs f) ^ 4 = (sumListSeqR xs f * sumListSeqR xs f) * (sumListSeqR xs f * sumListSeqR xs f) := by
    let S := sumListSeqR xs f
    change (((1 * S) * S) * S) * S = (S * S) * (S * S)
    rw [EReal.one_mul]; grind
  have hM : (ofNat xs.length * sumListSeqR xs (fun x => f x * f x)) *
        (ofNat xs.length * sumListSeqR xs (fun x => f x * f x)) =
      (ofNat xs.length * ofNat xs.length) *
        (sumListSeqR xs (fun x => f x * f x) * sumListSeqR xs (fun x => f x * f x)) := by grind
  have hR : (ofNat xs.length * ofNat xs.length) *
        (ofNat xs.length * sumListSeqR xs (fun x => (f x * f x) * (f x * f x))) =
      (ofNat xs.length) ^ 3 * sumListSeqR xs (fun x => (f x) ^ 4) := by
    have hp3 : (ofNat xs.length) ^ 3 = (ofNat xs.length * ofNat xs.length) * ofNat xs.length := by
      let L := ofNat xs.length
      change ((1 * L) * L) * L = (L * L) * L
      rw [EReal.one_mul]
    have hcongr : sumListSeqR xs (fun x => (f x * f x) * (f x * f x)) =
        sumListSeqR xs (fun x => (f x) ^ 4) := by
      clear h1 h2 h3 h4 hsum_nn hL hM hp3
      induction xs with
      | nil => rfl
      | cons a rest ih =>
        simp only [sumListSeqR, ih (fun x hx => hf x (List.mem_cons_of_mem a hx))]
        congr 1
        let fa := f a
        change (fa * fa) * (fa * fa) = (((1 * fa) * fa) * fa) * fa
        rw [EReal.one_mul]; grind
    rw [← EReal.mul_assoc, ← hp3, hcongr]
  rw [hL, ← hR]; exact le_trans h2 (by rw [hM]; exact h4)

/-- Exact helper: `sumListSeqR (blockShiftSeqs L U 1) (fun ds => g ds)` summed over `[L, U]`! -/
private theorem sumListSeqR_single_block_quarter {d L U : Nat} (hd : 1 ≤ d) (hL : d ≤ L) (hLU : L ≤ U) :
    sumListSeqR (blockShiftSeqs L U 1)
      (fun ds => ofNat (binomNat (shiftSum ds - 1) (d - 1)) * ((1 : EReal) / 4) ^ (shiftSum ds)) ≤
      ((1 : EReal) / 2) ^ L := by
  -- `blockShiftSeqs L U 1` is `(List.range (U - L + 1)).map (fun i => [L + i])`!
  have hsum_eq : sumListSeqR (blockShiftSeqs L U 1)
        (fun ds => ofNat (binomNat (shiftSum ds - 1) (d - 1)) * ((1 : EReal) / 4) ^ (shiftSum ds)) =
      sumRangeR (U - L + 1)
        (fun i => ofNat (binomNat (L + i - 1) (d - 1)) * ((1 : EReal) / 4) ^ (L + i)) := by
    have haux : ∀ k : Nat,
        sumListSeqR (blockShiftSeqs L (L + k) 1)
          (fun ds => ofNat (binomNat (shiftSum ds - 1) (d - 1)) * ((1 : EReal) / 4) ^ (shiftSum ds)) =
        sumRangeR (k + 1)
          (fun i => ofNat (binomNat (L + i - 1) (d - 1)) * ((1 : EReal) / 4) ^ (L + i)) := by
      intro k
      -- Unfold `blockShiftSeqs L (L + k) 1`!
      have hlist : ∀ n : Nat,
          sumListSeqR ((List.range n).map (fun i => [L + i]))
            (fun ds => ofNat (binomNat (shiftSum ds - 1) (d - 1)) * ((1 : EReal) / 4) ^ (shiftSum ds)) =
          sumRangeR n (fun i => ofNat (binomNat (L + i - 1) (d - 1)) * ((1 : EReal) / 4) ^ (L + i)) := by
        intro n; induction n with
        | zero => rfl
        | succ n ihn =>
          rw [List.range_succ, List.map_append, sumRangeR_succ]
          have happ : ∀ (as bs : List (List Nat)) (f : List Nat → EReal),
              sumListSeqR (as ++ bs) f = sumListSeqR as f + sumListSeqR bs f := by
            intro as bs f; induction as with
            | nil => simp [sumListSeqR, EReal.zero_add]
            | cons a rest iha => simp only [List.cons_append, sumListSeqR, iha, EReal.add_assoc]
          rw [happ, ihn]
          simp [sumListSeqR, shiftSum, EReal.add_zero]
      have hseq : blockShiftSeqs L (L + k) 1 = (List.range (k + 1)).map (fun i => [L + i]) := by
        simp only [blockShiftSeqs, show L + k - L + 1 = k + 1 by omega]
        have hfm : ∀ xs : List Nat,
            xs.flatMap (fun t => ([] :: []).map (fun rest => (L + t) :: rest)) = xs.map (fun i => [L + i]) := by
          intro xs; induction xs with
          | nil => rfl
          | cons x rest ihx =>
            change ([L + x] :: []) ++ rest.flatMap (fun t => ([] :: []).map (fun rest => (L + t) :: rest)) =
              [L + x] :: rest.map (fun i => [L + i])
            rw [ihx]; rfl
        exact hfm (List.range (k + 1))
      rw [hseq, hlist (k + 1)]
    have hUeq : U = L + (U - L) := by omega
    conv => lhs; rw [hUeq]
    exact haux (U - L)
  rw [hsum_eq]
  have hrew : sumRangeR (U - L + 1) (fun i => ofNat (binomNat (L + i - 1) (d - 1)) * ((1 : EReal) / 4) ^ (L + i)) =
      sumRangeR (U - L + 1) (fun t => ((1 : EReal) / 2) ^ (L + t) * ((1 : EReal) / 2) ^ (L + t) *
        ofNat (binomNat (L + t - 1) (d - 1))) := by
    apply sumRangeR_congr; intro t _
    have h14 : ((1 : EReal) / 2) ^ (L + t) * ((1 : EReal) / 2) ^ (L + t) = ((1 : EReal) / 4) ^ (L + t) := by
      rw [← mul_pow_ff]; congr 1
      have h42 : (4 : EReal) = 2 * 2 := by grind
      rw [div_eq_mul_inv, div_eq_mul_inv, h42, inv_mul_rev]; grind
    rw [h14, EReal.mul_comm]
  rw [hrew]
  exact negBinom_quarter_tail_le hd hL hLU


/-! #### Elementary Chernoff & Zero-Root Helpers for the `L⁴` Tao Bridge -/

private theorem nat_pow_succ_ge_ff (a : Nat) : ∀ k : Nat, 1 ≤ k → a ^ k + k * a ^ (k - 1) ≤ (a + 1) ^ k := by
  intro k; induction k with
  | zero => intro h; omega
  | succ k ih =>
    intro _
    by_cases hk0 : k = 0
    · subst hk0; simp
    · have ih' := ih (by omega)
      have h1 : (a + 1) ^ (k + 1) = (a + 1) ^ k * a + (a + 1) ^ k := by
        rw [Nat.pow_succ, Nat.mul_add, Nat.mul_one]
      have h2 : a ^ k * a + k * a ^ (k - 1) * a ≤ (a + 1) ^ k * a := by
        rw [← Nat.add_mul]; exact Nat.mul_le_mul_right a ih'
      have h3 : a ^ k ≤ (a + 1) ^ k := Nat.pow_le_pow_left (by omega) k
      have h4 : k * a ^ (k - 1) * a = k * a ^ k := by
        have hk1 : k - 1 + 1 = k := by omega
        rw [Nat.mul_assoc, ← Nat.pow_succ, Nat.succ_eq_add_one, hk1]
      rw [h1, Nat.pow_succ (n := a) (m := k)]
      have h5 : (k + 1) * a ^ k = k * a ^ k + a ^ k := by rw [Nat.add_mul, Nat.one_mul]
      rw [show k + 1 - 1 = k by omega, h5]; omega

private theorem pow_le_of_lt_one_ff {ρ ε : EReal} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hε : 0 < ε) :
    ∃ K : Nat, 1 ≤ K ∧ ρ ^ K ≤ ε := by
  by_cases hρz : ρ = 0
  · refine ⟨1, Nat.le_refl 1, ?_⟩
    rw [hρz]; change (1 : EReal) * 0 ≤ ε; rw [EReal.mul_zero]; exact le_of_lt hε
  · have hρp : 0 < ρ := ⟨hρ0, fun h => hρz h.symm⟩
    have hδp : 0 < (1 - ρ) / ρ := div_pos (by grind) hρp
    obtain ⟨N, hN⟩ := exists_nat_gt ((1 / ε) / ((1 - ρ) / ρ))
    let K := N + 1
    refine ⟨K, by omega, ?_⟩
    have h1pδ : 1 + (1 - ρ) / ρ = 1 / ρ := by
      have hc := mul_inv_cancel (ne_of_lt hρp).symm; simp only [div_eq_mul_inv]; grind
    have hbern := bernoulli_ge_ff (le_of_lt hδp) K
    rw [h1pδ, div_pow_ff (ne_of_lt hρp).symm, one_pow_ff] at hbern
    have hK_gt : 1 / ε < ofNat K * ((1 - ρ) / ρ) := by
      have hNK : ofNat N < ofNat K := ofNat_lt_iff.mpr (by omega)
      have hlt := lt_trans hN hNK
      have hm := mul_lt_mul_of_pos_right hlt hδp
      have hcan : (1 / ε) / ((1 - ρ) / ρ) * ((1 - ρ) / ρ) = 1 / ε := by
        rw [div_eq_mul_inv, EReal.mul_assoc, EReal.mul_comm (inv _) _,
            mul_inv_cancel (ne_of_lt hδp).symm, EReal.mul_one]
      rwa [hcan] at hm
    have hinv_le : 1 / ε ≤ 1 / ρ ^ K := le_trans (le_of_lt hK_gt) (by grind)
    have hρK_pos : 0 < ρ ^ K := pow_pos_ff hρp K
    have h1 := mul_le_mul_of_nonneg_right hinv_le (le_of_lt hρK_pos)
    have hcan_ρ : (1 / ρ ^ K) * ρ ^ K = 1 := by
      rw [div_eq_mul_inv, EReal.one_mul, EReal.mul_comm, mul_inv_cancel (ne_of_lt hρK_pos).symm]
    rw [hcan_ρ] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hε)
    have hcan_ε : ε * (1 / ε) = 1 := by
      rw [div_eq_mul_inv, EReal.one_mul]; exact mul_inv_cancel (ne_of_lt hε).symm
    rw [← EReal.mul_assoc, hcan_ε, EReal.one_mul, EReal.mul_one] at h2
    exact h2

private theorem chernoff_upper_base_lt_one_ff (M : Nat) (hM : 1 ≤ M) :
    let t : EReal := ofNat (4 * M) / ofNat (4 * M + 1)
    0 < t ∧ t ≤ 1 ∧ (1 / t) ^ M * ((1 + t) / 2) ^ (2 * M + 1) < 1 := by
  intro t
  have h4M_pos : (0 : EReal) < ofNat (4 * M) := ofNat_pos (by omega)
  have h4M1_pos : (0 : EReal) < ofNat (4 * M + 1) := ofNat_pos (by omega)
  have h8M1_pos : (0 : EReal) < ofNat (8 * M + 1) := ofNat_pos (by omega)
  have h8M2_pos : (0 : EReal) < ofNat (8 * M + 2) := ofNat_pos (by omega)
  have ht_pos : 0 < t := div_pos h4M_pos h4M1_pos
  have ht_le1 : t ≤ 1 := by
    dsimp only [t]
    have hle : ofNat (4 * M) ≤ ofNat (4 * M + 1) := ofNat_le_iff.mpr (by omega)
    have hm := mul_le_mul_of_nonneg_right hle (le_of_lt (inv_pos h4M1_pos))
    rwa [← div_eq_mul_inv, mul_inv_cancel (ne_of_lt h4M1_pos).symm] at hm
  refine ⟨ht_pos, ht_le1, ?_⟩
  have h1t_eq : 1 / t = ofNat (4 * M + 1) / ofNat (4 * M) := by
    dsimp only [t]
    have hc1 := mul_inv_cancel (ne_of_lt h4M_pos).symm
    have hc2 := mul_inv_cancel (ne_of_lt h4M1_pos).symm
    simp only [div_eq_mul_inv, inv_mul_rev, inv_inv (ne_of_lt h4M1_pos).symm]; grind
  have h1pt_eq : (1 + t) / 2 = ofNat (8 * M + 1) / ofNat (8 * M + 2) := by
    dsimp only [t]
    have h81 : ofNat (8 * M + 1) = ofNat (4 * M + 1) + ofNat (4 * M) := by
      rw [← ofNat_add]; congr 1; omega
    have h82 : ofNat (8 * M + 2) = 2 * ofNat (4 * M + 1) := by
      rw [show 8 * M + 2 = 2 * (4 * M + 1) by omega, ofNat_mul]; rfl
    have hc2 := mul_inv_cancel (ne_of_lt h4M1_pos).symm
    have h2c := mul_inv_cancel (x := (2 : EReal)) (by grind)
    rw [h81, h82]; simp only [div_eq_mul_inv, inv_mul_rev]; grind
  rw [h1t_eq, h1pt_eq]
  let u := ofNat (8 * M + 2) / ofNat (8 * M + 1)
  have hu_pos : 0 < u := div_pos h8M2_pos h8M1_pos
  let B := t * (u * u)
  have h64M2_ge1 : 1 ≤ 64 * M * M := Nat.mul_pos (Nat.mul_pos (by decide : 0 < 64) hM) hM
  have hB_ge : 1 - 1 / ofNat (64 * M * M) ≤ B := by
    have h64_pos : (0 : EReal) < ofNat (64 * M * M) := ofNat_pos h64M2_ge1
    have hD_pos : (0 : EReal) < ofNat ((4 * M + 1) * (8 * M + 1) * (8 * M + 1)) :=
      ofNat_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
    have hB_eq : B = ofNat (4 * M * (8 * M + 2) * (8 * M + 2)) /
        ofNat ((4 * M + 1) * (8 * M + 1) * (8 * M + 1)) := by
      dsimp only [B, t, u]
      rw [ofNat_mul (4 * M * (8 * M + 2)), ofNat_mul (4 * M),
          ofNat_mul ((4 * M + 1) * (8 * M + 1)), ofNat_mul (4 * M + 1)]
      simp only [div_eq_mul_inv, inv_mul_rev]; grind
    rw [hB_eq]
    have hnat : (64 * M * M - 1) * ((4 * M + 1) * (8 * M + 1) * (8 * M + 1)) ≤
        (64 * M * M) * (4 * M * (8 * M + 2) * (8 * M + 2)) := by
      have hexp1 : (64 * M * M - 1) * ((4 * M + 1) * (8 * M + 1) * (8 * M + 1)) +
          ((4 * M + 1) * (8 * M + 1) * (8 * M + 1)) =
          (64 * M * M) * ((4 * M + 1) * (8 * M + 1) * (8 * M + 1)) := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel h64M2_ge1]
      have hdiff : (64 * M * M) * ((4 * M + 1) * (8 * M + 1) * (8 * M + 1)) =
          (64 * M * M) * (4 * M * (8 * M + 2) * (8 * M + 2)) + (64 * M * M) * (4 * M + 1) := by grind
      have hcmp : (64 * M * M) * (4 * M + 1) ≤ (4 * M + 1) * (8 * M + 1) * (8 * M + 1) := by
        have h1 : 64 * M * M ≤ (8 * M + 1) * (8 * M + 1) := by grind
        have h2 := Nat.mul_le_mul_left (4 * M + 1) h1; grind
      omega
    have hR := ofNat_le_iff.mpr hnat
    have h64sub : ofNat (64 * M * M - 1) = ofNat (64 * M * M) - 1 := by
      have hadd := ofNat_add (64 * M * M - 1) 1
      rw [Nat.sub_add_cancel h64M2_ge1, ofNat_one] at hadd; grind
    rw [ofNat_mul (64 * M * M - 1), ofNat_mul (64 * M * M), h64sub] at hR
    have hm := mul_le_mul_of_nonneg_right hR (le_of_lt (mul_pos (inv_pos h64_pos) (inv_pos hD_pos)))
    have hc1 := mul_inv_cancel (ne_of_lt h64_pos).symm
    have hc2 := mul_inv_cancel (ne_of_lt hD_pos).symm
    simp only [div_eq_mul_inv] at hm ⊢; grind
  have h64_pos : (0 : EReal) < ofNat (64 * M * M) := ofNat_pos h64M2_ge1
  have h64M_pos : (0 : EReal) < ofNat (64 * M) := ofNat_pos (by omega)
  have hp0 : 0 ≤ 1 / ofNat (64 * M * M) := div_nonneg (le_of_lt zero_lt_one) (le_of_lt h64_pos)
  have hp1 : 1 / ofNat (64 * M * M) ≤ 1 := by
    have h1 : (1 : EReal) ≤ ofNat (64 * M * M) := by rw [← ofNat_one]; exact ofNat_le_iff.mpr h64M2_ge1
    have hm := mul_le_mul_of_nonneg_right h1 (le_of_lt (inv_pos h64_pos))
    rwa [EReal.one_mul, mul_inv_cancel (ne_of_lt h64_pos).symm, ← EReal.one_mul (inv _), ← div_eq_mul_inv] at hm
  have hBM_ge : 1 - 1 / ofNat (64 * M) ≤ B ^ M := by
    have hbern := bernoulli_sub_ff hp0 hp1 M
    have h1sub_nn : 0 ≤ 1 - 1 / ofNat (64 * M * M) := by grind
    have hpow := pow_le_pow_ff h1sub_nn hB_ge M
    have hsimp : ofNat M * (1 / ofNat (64 * M * M)) = 1 / ofNat (64 * M) := by
      have hsplit : ofNat (64 * M * M) = ofNat (64 * M) * ofNat M := ofNat_mul (64 * M) M
      have hM_ne : ofNat M ≠ 0 := (ne_of_lt (ofNat_pos hM)).symm
      have hcM := mul_inv_cancel hM_ne
      rw [hsplit]; simp only [div_eq_mul_inv, inv_mul_rev]; grind
    rw [hsimp] at hbern; exact le_trans hbern hpow
  have hR_gt1 : 1 < u * B ^ M := by
    have h1 : (1 - 1 / ofNat (64 * M)) * u ≤ u * B ^ M := by
      rw [EReal.mul_comm (1 - 1 / ofNat (64 * M)) u]
      exact mul_le_mul_of_nonneg_left hBM_ge (le_of_lt hu_pos)
    have h2 : 1 < (1 - 1 / ofNat (64 * M)) * u := by
      dsimp only [u]
      have hnat : 64 * M * (8 * M + 1) < (64 * M - 1) * (8 * M + 2) := by
        have h64ge : 1 ≤ 64 * M := by omega
        have h1' : (64 * M - 1) * (8 * M + 2) + (8 * M + 2) = 64 * M * (8 * M + 2) := by
          rw [← Nat.add_one_mul, Nat.sub_add_cancel h64ge]
        have h2' : 64 * M * (8 * M + 2) = 64 * M * (8 * M + 1) + 64 * M := by grind
        omega
      have hR := ofNat_lt_iff.mpr hnat
      have h64sub : ofNat (64 * M - 1) = ofNat (64 * M) - 1 := by
        have hadd := ofNat_add (64 * M - 1) 1
        rw [Nat.sub_add_cancel (by omega : 1 ≤ 64 * M), ofNat_one] at hadd; grind
      rw [ofNat_mul (64 * M), ofNat_mul (64 * M - 1), h64sub] at hR
      have hm := mul_lt_mul_of_pos_right hR (mul_pos (inv_pos h64M_pos) (inv_pos h8M1_pos))
      have hc1 := mul_inv_cancel (ne_of_lt h64M_pos).symm
      have hc2 := mul_inv_cancel (ne_of_lt h8M1_pos).symm
      simp only [div_eq_mul_inv] at hm ⊢; grind
    exact lt_of_lt_of_le h2 h1
  let Lval := (ofNat (4 * M + 1) / ofNat (4 * M)) ^ M * (ofNat (8 * M + 1) / ofNat (8 * M + 2)) ^ (2 * M + 1)
  have hL_pos : 0 < Lval :=
    mul_pos (pow_pos_ff (div_pos h4M1_pos h4M_pos) M) (pow_pos_ff (div_pos h8M1_pos h8M2_pos) (2 * M + 1))
  have hLR : Lval * (u * B ^ M) = 1 := by
    dsimp only [Lval, B]
    rw [mul_pow_ff t (u * u) M, mul_pow_ff u u M, ← pow_add_ff u M M]
    have h2M : M + M = 2 * M := by omega
    rw [h2M]
    have hu_pow : u * u ^ (2 * M) = u ^ (2 * M + 1) := by
      change u * u ^ (2 * M) = u ^ (2 * M) * u; exact EReal.mul_comm _ _
    have hre : ((ofNat (4 * M + 1) / ofNat (4 * M)) ^ M * (ofNat (8 * M + 1) / ofNat (8 * M + 2)) ^ (2 * M + 1)) *
        (u * (t ^ M * u ^ (2 * M))) =
        ((ofNat (4 * M + 1) / ofNat (4 * M)) ^ M * t ^ M) *
        ((ofNat (8 * M + 1) / ofNat (8 * M + 2)) ^ (2 * M + 1) * (u * u ^ (2 * M))) := by grind
    rw [hre, hu_pow, ← mul_pow_ff, ← mul_pow_ff]
    have hc1 : (ofNat (4 * M + 1) / ofNat (4 * M)) * t = 1 := by
      dsimp only [t]
      have c1 := mul_inv_cancel (ne_of_lt h4M_pos).symm
      have c2 := mul_inv_cancel (ne_of_lt h4M1_pos).symm
      simp only [div_eq_mul_inv]; grind
    have hc2 : (ofNat (8 * M + 1) / ofNat (8 * M + 2)) * u = 1 := by
      dsimp only [u]
      have c1 := mul_inv_cancel (ne_of_lt h8M1_pos).symm
      have c2 := mul_inv_cancel (ne_of_lt h8M2_pos).symm
      simp only [div_eq_mul_inv]; grind
    rw [hc1, hc2, one_pow_ff, one_pow_ff, EReal.mul_one]
  have hm := mul_lt_mul_of_pos_left hR_gt1 hL_pos
  rw [EReal.mul_one, hLR] at hm
  exact hm

private theorem chernoff_lower_base_lt_one_ff (M : Nat) (hM : 1 ≤ M) :
    let t := ofNat (4 * M) / ofNat (4 * M - 1)
    1 ≤ t ∧ (1 / t) ^ M * ((1 + t) / 2) ^ (2 * M - 1) < 1 := by
  intro t
  cases M with
  | zero => omega
  | succ M' =>
    have h4M_eq : 4 * (M' + 1) = 4 * M' + 4 := by omega
    have h4M1_eq : 4 * (M' + 1) - 1 = 4 * M' + 3 := by omega
    have h2M1_eq : 2 * (M' + 1) - 1 = 2 * M' + 1 := by omega
    have h4M1_pos : (0 : EReal) < ofNat (4 * (M' + 1) - 1) := ofNat_pos (by omega)
    have h8M1_pos : (0 : EReal) < ofNat (8 * M' + 7) := ofNat_pos (by omega)
    have h8M2_pos : (0 : EReal) < ofNat (8 * M' + 6) := ofNat_pos (by omega)
    have ht_ge1 : 1 ≤ t := by
      dsimp only [t]
      have hle : ofNat (4 * (M' + 1) - 1) ≤ ofNat (4 * (M' + 1)) := ofNat_le_iff.mpr (by omega)
      have hm := mul_le_mul_of_nonneg_right hle (le_of_lt (inv_pos h4M1_pos))
      rwa [mul_inv_cancel (ne_of_lt h4M1_pos).symm, ← div_eq_mul_inv] at hm
    refine ⟨ht_ge1, ?_⟩
    have h1t_eq : 1 / t = ofNat (4 * M' + 3) / ofNat (4 * M' + 4) := by
      dsimp only [t]; rw [h4M1_eq, h4M_eq]
      have c1 := mul_inv_cancel (ne_of_lt (ofNat_pos (n := 4 * M' + 4) (by omega))).symm
      have c2 := mul_inv_cancel (ne_of_lt (ofNat_pos (n := 4 * M' + 3) (by omega))).symm
      simp only [div_eq_mul_inv, inv_mul_rev, inv_inv (ne_of_lt (ofNat_pos (n := 4 * M' + 3) (by omega))).symm]
      grind
    have h1pt_eq : (1 + t) / 2 = ofNat (8 * M' + 7) / ofNat (8 * M' + 6) := by
      dsimp only [t]; rw [h4M1_eq, h4M_eq]
      have h87 : ofNat (8 * M' + 7) = ofNat (4 * M' + 3) + ofNat (4 * M' + 4) := by
        rw [← ofNat_add]; congr 1; omega
      have h86 : ofNat (8 * M' + 6) = 2 * ofNat (4 * M' + 3) := by
        rw [show 8 * M' + 6 = 2 * (4 * M' + 3) by omega, ofNat_mul]; rfl
      have c2 := mul_inv_cancel (ne_of_lt (ofNat_pos (n := 4 * M' + 3) (by omega))).symm
      have h2c := mul_inv_cancel (x := (2 : EReal)) (by grind)
      rw [h87, h86]; simp only [div_eq_mul_inv, inv_mul_rev]; grind
    rw [h1t_eq, h1pt_eq, h2M1_eq]
    let v := ofNat (8 * M' + 6) / ofNat (8 * M' + 7)
    let w := ofNat (8 * M' + 7) / ofNat (8 * M' + 6)
    have hw_pos : 0 < w := div_pos h8M1_pos h8M2_pos
    let B := t * (v * v)
    let M0 := M' + 1
    have h32M2_ge1 : 1 ≤ 32 * M0 * M0 :=
      Nat.mul_pos (Nat.mul_pos (by decide : 0 < 32) (by dsimp only [M0]; omega)) (by dsimp only [M0]; omega)
    have h32_pos : (0 : EReal) < ofNat (32 * M0 * M0) := ofNat_pos h32M2_ge1
    have h32M_pos : (0 : EReal) < ofNat (32 * M0) := ofNat_pos (by dsimp only [M0]; omega)
    have hB_ge : 1 - 1 / ofNat (32 * M0 * M0) ≤ B := by
      have hD_pos : (0 : EReal) < ofNat ((4 * M' + 3) * (8 * M' + 7) * (8 * M' + 7)) :=
        ofNat_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
      have hB_eq : B = ofNat ((4 * M' + 4) * (8 * M' + 6) * (8 * M' + 6)) /
          ofNat ((4 * M' + 3) * (8 * M' + 7) * (8 * M' + 7)) := by
        dsimp only [B, t, v]; rw [h4M1_eq, h4M_eq]
        rw [ofNat_mul ((4 * M' + 4) * (8 * M' + 6)), ofNat_mul (4 * M' + 4),
            ofNat_mul ((4 * M' + 3) * (8 * M' + 7)), ofNat_mul (4 * M' + 3)]
        simp only [div_eq_mul_inv, inv_mul_rev]; grind
      rw [hB_eq]
      have hnat : (32 * M0 * M0 - 1) * ((4 * M' + 3) * (8 * M' + 7) * (8 * M' + 7)) ≤
          (32 * M0 * M0) * ((4 * M' + 4) * (8 * M' + 6) * (8 * M' + 6)) := by
        have hexp1 : (32 * M0 * M0 - 1) * ((4 * M' + 3) * (8 * M' + 7) * (8 * M' + 7)) +
            ((4 * M' + 3) * (8 * M' + 7) * (8 * M' + 7)) =
            (32 * M0 * M0) * ((4 * M' + 3) * (8 * M' + 7) * (8 * M' + 7)) := by
          rw [← Nat.add_one_mul, Nat.sub_add_cancel h32M2_ge1]
        have hdiff : (32 * M0 * M0) * ((4 * M' + 3) * (8 * M' + 7) * (8 * M' + 7)) =
            (32 * M0 * M0) * ((4 * M' + 4) * (8 * M' + 6) * (8 * M' + 6)) + (32 * M0 * M0) * (4 * M' + 3) := by
          dsimp only [M0]; grind
        have hcmp : (32 * M0 * M0) * (4 * M' + 3) ≤ (4 * M' + 3) * (8 * M' + 7) * (8 * M' + 7) := by
          have h1 : 32 * M0 * M0 ≤ (8 * M' + 7) * (8 * M' + 7) := by dsimp only [M0]; grind
          have h2 := Nat.mul_le_mul_left (4 * M' + 3) h1; grind
        omega
      have hR := ofNat_le_iff.mpr hnat
      have h32sub : ofNat (32 * M0 * M0 - 1) = ofNat (32 * M0 * M0) - 1 := by
        have hadd := ofNat_add (32 * M0 * M0 - 1) 1
        rw [Nat.sub_add_cancel h32M2_ge1, ofNat_one] at hadd; grind
      rw [ofNat_mul (32 * M0 * M0 - 1), ofNat_mul (32 * M0 * M0), h32sub] at hR
      have hm := mul_le_mul_of_nonneg_right hR (le_of_lt (mul_pos (inv_pos h32_pos) (inv_pos hD_pos)))
      have hc1 := mul_inv_cancel (ne_of_lt h32_pos).symm
      have hc2 := mul_inv_cancel (ne_of_lt hD_pos).symm
      simp only [div_eq_mul_inv] at hm ⊢; grind
    have hp0 : 0 ≤ 1 / ofNat (32 * M0 * M0) := div_nonneg (le_of_lt zero_lt_one) (le_of_lt h32_pos)
    have hp1 : 1 / ofNat (32 * M0 * M0) ≤ 1 := by
      have h1 : (1 : EReal) ≤ ofNat (32 * M0 * M0) := by rw [← ofNat_one]; exact ofNat_le_iff.mpr h32M2_ge1
      have hm := mul_le_mul_of_nonneg_right h1 (le_of_lt (inv_pos h32_pos))
      rwa [EReal.one_mul, mul_inv_cancel (ne_of_lt h32_pos).symm, ← EReal.one_mul (inv _), ← div_eq_mul_inv] at hm
    have hBM_ge : 1 - 1 / ofNat (32 * M0) ≤ B ^ M0 := by
      have hbern := bernoulli_sub_ff hp0 hp1 M0
      have h1sub_nn : 0 ≤ 1 - 1 / ofNat (32 * M0 * M0) := by grind
      have hpow := pow_le_pow_ff h1sub_nn hB_ge M0
      have hsimp : ofNat M0 * (1 / ofNat (32 * M0 * M0)) = 1 / ofNat (32 * M0) := by
        have hsplit : ofNat (32 * M0 * M0) = ofNat (32 * M0) * ofNat M0 := ofNat_mul (32 * M0) M0
        have hM_ne : ofNat M0 ≠ 0 := (ne_of_lt (ofNat_pos (by dsimp only [M0]; omega))).symm
        have hcM := mul_inv_cancel hM_ne
        rw [hsplit]; simp only [div_eq_mul_inv, inv_mul_rev]; grind
      rw [hsimp] at hbern; exact le_trans hbern hpow
    have hR_gt1 : 1 < w * B ^ M0 := by
      have h1 : (1 - 1 / ofNat (32 * M0)) * w ≤ w * B ^ M0 := by
        rw [EReal.mul_comm (1 - 1 / ofNat (32 * M0)) w]
        exact mul_le_mul_of_nonneg_left hBM_ge (le_of_lt hw_pos)
      have h2 : 1 < (1 - 1 / ofNat (32 * M0)) * w := by
        dsimp only [w]
        have hnat : 32 * M0 * (8 * M' + 6) < (32 * M0 - 1) * (8 * M' + 7) := by
          have h32ge : 1 ≤ 32 * M0 := by dsimp only [M0]; omega
          have h1' : (32 * M0 - 1) * (8 * M' + 7) + (8 * M' + 7) = 32 * M0 * (8 * M' + 7) := by
            rw [← Nat.add_one_mul, Nat.sub_add_cancel h32ge]
          have h2' : 32 * M0 * (8 * M' + 7) = 32 * M0 * (8 * M' + 6) + 32 * M0 := by grind
          dsimp only [M0] at h1' h2' ⊢; omega
        have hR := ofNat_lt_iff.mpr hnat
        have h32sub : ofNat (32 * M0 - 1) = ofNat (32 * M0) - 1 := by
          have hadd := ofNat_add (32 * M0 - 1) 1
          rw [Nat.sub_add_cancel (by dsimp only [M0]; omega : 1 ≤ 32 * M0), ofNat_one] at hadd; grind
        rw [ofNat_mul (32 * M0), ofNat_mul (32 * M0 - 1), h32sub] at hR
        have hm := mul_lt_mul_of_pos_right hR (mul_pos (inv_pos h32M_pos) (inv_pos h8M2_pos))
        have hc1 := mul_inv_cancel (ne_of_lt h32M_pos).symm
        have hc2 := mul_inv_cancel (ne_of_lt h8M2_pos).symm
        simp only [div_eq_mul_inv] at hm ⊢; grind
      exact lt_of_lt_of_le h2 h1
    let Lval := (ofNat (4 * M' + 3) / ofNat (4 * M' + 4)) ^ M0 * w ^ (2 * M' + 1)
    have hL_pos : 0 < Lval :=
      mul_pos (pow_pos_ff (div_pos (ofNat_pos (by omega)) (ofNat_pos (by omega))) M0)
              (pow_pos_ff hw_pos (2 * M' + 1))
    have hLR : Lval * (w * B ^ M0) = 1 := by
      dsimp only [Lval, B]
      rw [mul_pow_ff t (v * v) M0, mul_pow_ff v v M0, ← pow_add_ff v M0 M0]
      have h2M0 : M0 + M0 = 2 * M' + 2 := by dsimp only [M0]; omega
      rw [h2M0]
      have hw_pow : w ^ (2 * M' + 1) * w = w ^ (2 * M' + 2) := rfl
      have hre : ((ofNat (4 * M' + 3) / ofNat (4 * M' + 4)) ^ M0 * w ^ (2 * M' + 1)) *
          (w * (t ^ M0 * v ^ (2 * M' + 2))) =
          ((ofNat (4 * M' + 3) / ofNat (4 * M' + 4)) ^ M0 * t ^ M0) *
          ((w ^ (2 * M' + 1) * w) * v ^ (2 * M' + 2)) := by grind
      rw [hre, hw_pow, ← mul_pow_ff, ← mul_pow_ff]
      have hc1 : (ofNat (4 * M' + 3) / ofNat (4 * M' + 4)) * t = 1 := by
        dsimp only [t]; rw [h4M1_eq, h4M_eq]
        have c1 := mul_inv_cancel (ne_of_lt (ofNat_pos (n := 4 * M' + 3) (by omega))).symm
        have c2 := mul_inv_cancel (ne_of_lt (ofNat_pos (n := 4 * M' + 4) (by omega))).symm
        simp only [div_eq_mul_inv]; grind
      have hc2 : w * v = 1 := by
        dsimp only [w, v]
        have c1 := mul_inv_cancel (ne_of_lt h8M1_pos).symm
        have c2 := mul_inv_cancel (ne_of_lt h8M2_pos).symm
        simp only [div_eq_mul_inv]; grind
      rw [hc1, hc2, one_pow_ff, one_pow_ff, EReal.mul_one]
    have hm := mul_lt_mul_of_pos_left hR_gt1 hL_pos
    rw [EReal.mul_one, hLR] at hm
    exact hm

private noncomputable def maxR_ff (a b : EReal) : EReal :=
  @ite EReal (a ≤ b) (Classical.propDecidable _) b a

private theorem le_maxR_left_ff (a b : EReal) : a ≤ maxR_ff a b := by
  unfold maxR_ff; split
  · next h => exact h
  · exact le_refl a

private theorem le_maxR_right_ff (a b : EReal) : b ≤ maxR_ff a b := by
  unfold maxR_ff; split
  · exact le_refl b
  · next h =>
    rcases le_total a b with hab | hba
    · exact absurd hab h
    · exact hba

private theorem maxR_lt_of_lt_ff {a b c : EReal} (ha : a < c) (hb : b < c) : maxR_ff a b < c := by
  unfold maxR_ff; split
  · exact hb
  · exact ha

private theorem x_le_avg_sq_ff (x : EReal) : x ≤ ((1 + x) / 2) * ((1 + x) / 2) := by
  have h2p : (0 : EReal) < 2 := ofNat_pos (by decide : 0 < 2)
  have hsq : 0 ≤ (1 - x) * (1 - x) := sq_nonneg (1 - x)
  have h4 : 4 * x ≤ (1 + x) * (1 + x) := by grind
  have hm := mul_le_mul_of_nonneg_right h4 (le_of_lt (mul_pos (inv_pos h2p) (inv_pos h2p)))
  have c2 : (2 : EReal) * inv 2 = 1 := mul_inv_cancel (ne_of_lt h2p).symm
  have hL : 4 * x * (inv 2 * inv 2) = x := by
    have h42 : (4 : EReal) = 2 * 2 := by grind
    rw [h42]; grind
  have hR : (1 + x) * (1 + x) * (inv 2 * inv 2) = ((1 + x) / 2) * ((1 + x) / 2) := by
    simp only [div_eq_mul_inv]; grind
  rwa [hL, hR] at hm

private theorem x_le_avg_ff {x : EReal} (hx : x < 1) : x ≤ (1 + x) / 2 := by
  have h2p : (0 : EReal) < 2 := ofNat_pos (by decide : 0 < 2)
  have h1 : 2 * x ≤ 1 + x := by grind
  have hm := mul_le_mul_of_nonneg_right h1 (le_of_lt (inv_pos h2p))
  have c2 : (2 : EReal) * inv 2 = 1 := mul_inv_cancel (ne_of_lt h2p).symm
  have hL : 2 * x * inv 2 = x := by grind
  rwa [hL, ← div_eq_mul_inv] at hm

private theorem pow4_le_pow4_of_nonneg_ff {x y : EReal} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 4 ≤ y ^ 4) :
    x ≤ y := by
  have hp4 : ∀ z : EReal, z ^ 4 = (z * z) * (z * z) := fun z => by
    change (((1 * z) * z) * z) * z = _; rw [EReal.one_mul]; grind
  rw [hp4 x, hp4 y] at h
  exact sq_le_sq_of_nonneg_ff hx hy (sq_le_sq_of_nonneg_ff (sq_nonneg x) (sq_nonneg y) h)


end FrostmanFourierDecay
end CollatzMoonshot

