import CollatzMoonshot.ArchimedeanSyracuseDiscrepancy
import CollatzMoonshot.Basic
import CollatzMoonshot.DensityZero
import CollatzMoonshot.DeterministicSyracuseEquidistribution
import CollatzMoonshot.ElemReal
import CollatzMoonshot.ElemTrig
import CollatzMoonshot.FixedShiftSyracuseShell
import CollatzMoonshot.Syracuse
import CollatzMoonshot.SyracuseEntropyCore
import CollatzMoonshot.SyracuseFourierDecay

/-!
# CollatzMoonshot.JointSyracuseEquidistribution

Establishes **100% Unconditional Microcanonical-to-Canonical Ensemble Equivalence**,
**All-Shift-Ratio Saddle-Point Fixed-Shift 3-Adic Frostman $L^2$ Bounds**, and
**Quantitative Joint `(totalShift n x, iter S n x % 3^m)` Weyl Exponential-Sum Decay &
Archimedean Interval Equidistribution Along Actual Deterministic Collatz/Syracuse Orbits**
in pure core Lean 4 (zero Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms,
zero `set_option` overrides, zero Stirling's formula, zero logarithms, zero square roots!).

## Main Original Theorems
1. **Pure-Algebraic Negative-Binomial Mode, Telescoping Ratio & Finite Chebyshev Bound**:
   - Exact global mode `negBinMode a b n = ((n - 1) * b) / (b - a) + 1` (`negBinProb_le_mode`),
     specializing to `negBinMode (r - n) (r - 1) n = r` for all `2 ≤ n < r` (`negBinMode_at_r`).
   - Exact zero-Stirling telescoping ratio `negBinProb_mode_telescope`:
     `(n - m - 1) * negBinProb a b (n - m) u ≤ (n - 1) * negBinProb a b n (negBinMode a b n)`.
   - Exact finite Binomial-to-Negative-Binomial Chebyshev lower bound (`negBinProb_saddle_lower_bound`):
     `1 / (32 * ofNat r) ≤ negBinProb (r - n) (r - 1) n r` for all `2 ≤ n < r`.
2. **All-Shift-Ratio Saddle-Point Fixed-Shift $L^2$ Energy & Frostman Bounds**:
   - `fixedShiftE2_le_saddle`: `fixedShiftE2 n r ≤ 1024 * r^2 * syrTiltedE2 (r - n) (r - 1) n`
     for EVERY `2 ≤ n < r` (typical, fast-shrinking, AND exponentially expanding `n < r < n log₂ 3`!).
   - `fixedShiftE2_universal_unconditional`: closed-form nontrivial 3-adic Frostman $L^2$ energy
     bound across the ENTIRE shift spectrum `2 ≤ n < r`.
   - Sharpened $\Phi_8$ / $\Phi_5$ fixed-ratio bounds at `r = 2n, (5n)/2, 3n, 4n, 5n`.
3. **Exact Zero-Square-Root Microcanonical-to-Canonical Ensemble Equivalence**:
   - Exact negative-hypergeometric marginal identity `sumRange_fixedShiftCount_marginal`.
   - Exact finite $\chi^2$ TV bound (`fixedShiftMarginal_l1_sq_le_mode`):
     for ALL `0 < a < b`, `1 ≤ m`, `2 ≤ n - m`, and `r = negBinMode a b n`:
       `(∑_{s0 < 3^m} |fixedShiftMarginal n m r s0 - syrProbTilted a b m s0|)^2 ≤ m / (n - m - 1)`!
   - Exact shifted-mode generalization `fixedShiftMarginal_l1_sq_le_near_mode` for `r = negBinMode a b n + d`.
4. **Unconditional Quantitative Joint `(totalShift n x, iter S n x % 3^m)` Equidistribution Along
   Actual Deterministic Collatz/Syracuse Orbits**:
   - Exact period-`2^r` deterministic counting (`block_detShiftCount_exact`, `block_detJointCount_exact`)
     and explicit `O(2^r / detShiftCount)` empirical error bound (`det_fixedShift_cesaro_error_le`)
     with ZERO truncation tail!
   - Unconditional quantitative Weyl exponential-sum decay & Archimedean interval equidistribution
     on actual deterministic fixed-shift slices for EVERY rational shift ratio `b / (b - a) > 1`,
     including typical slices (`r = 2n`), fast-shrinking slices (`r = 3n, 4n, 5n`), and
     **exponentially expanding blowup slices (`r = (3n)/2`, where $S^{[n]}(x) \approx 1.06^n x$)**!
-/

namespace CollatzMoonshot
namespace JointSyracuseEquidistribution

open EReal
open ElemTrig
open ElemTrig.EComplex
open SyracuseEntropy
open SyracuseFourierDecay
open FixedShiftSyracuseShell
open FrostmanFourierDecay
open ArchimedeanSyracuseDiscrepancy
open DeterministicSyracuseEquidistribution

/-! ### Part 0: Elementary Pure-Core `Nat` / `EReal` / `EComplex` Helpers -/

private theorem pow2_pos_jse (k : Nat) : 0 < 2 ^ k := Nat.pow_pos (by decide : 0 < 2)
private theorem pow3_pos_jse (k : Nat) : 0 < 3 ^ k := Nat.pow_pos (by decide : 0 < 3)

private theorem pow_nonneg_jse {x : EReal} (hx : 0 ≤ x) (n : Nat) : 0 ≤ x ^ n := by
  induction n with
  | zero => exact le_of_lt zero_lt_one
  | succ n ih => exact mul_nonneg ih hx

private theorem pow_pos_jse {x : EReal} (hx : 0 < x) (n : Nat) : 0 < x ^ n := by
  induction n with
  | zero => exact zero_lt_one
  | succ n ih => exact mul_pos ih hx

private theorem pow_le_pow_jse {x y : EReal} (hx : 0 ≤ x) (hxy : x ≤ y) (n : Nat) :
    x ^ n ≤ y ^ n := by
  induction n with
  | zero => exact le_refl 1
  | succ n ih =>
    have hy : 0 ≤ y := le_trans hx hxy
    exact le_trans (mul_le_mul_of_nonneg_right ih hx) (mul_le_mul_of_nonneg_left hxy (pow_nonneg_jse hy n))

private theorem one_pow_jse (n : Nat) : (1 : EReal) ^ n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => change (1 : EReal) ^ n * 1 = 1; rw [ih, EReal.mul_one]

private theorem pow_one_jse (x : EReal) : x ^ 1 = x := by
  change (1 : EReal) * x = x; exact EReal.one_mul x

private theorem mul_pow_jse (x y : EReal) (n : Nat) : (x * y) ^ n = x ^ n * y ^ n := by
  induction n with
  | zero => exact (EReal.mul_one 1).symm
  | succ n ih => change (x * y) ^ n * (x * y) = (x ^ n * x) * (y ^ n * y); rw [ih]; grind

private theorem pow_add_jse (x : EReal) (m n : Nat) : x ^ (m + n) = x ^ m * x ^ n := by
  induction n with
  | zero => rw [Nat.add_zero]; exact (EReal.mul_one _).symm
  | succ n ih => rw [Nat.add_succ]; change x ^ (m + n) * x = x ^ m * (x ^ n * x); rw [ih, EReal.mul_assoc]

private theorem pow_mul_jse (x : EReal) (m n : Nat) : x ^ (m * n) = (x ^ m) ^ n := by
  induction n with
  | zero => rw [Nat.mul_zero]; rfl
  | succ n ih => rw [Nat.mul_succ, pow_add_jse, ih]; rfl

private theorem inv_pow_jse {x : EReal} (hx : x ≠ 0) (n : Nat) : (inv x) ^ n = inv (x ^ n) := by
  have hmul : x ^ n * (inv x) ^ n = 1 := by
    rw [← mul_pow_jse, mul_inv_cancel hx, one_pow_jse]
  have hxn : x ^ n ≠ 0 := by
    intro h0; rw [h0, EReal.zero_mul] at hmul; exact (ne_of_lt zero_lt_one) hmul
  have hc := mul_inv_cancel hxn
  grind

private theorem div_pow_jse {x y : EReal} (hy : y ≠ 0) (n : Nat) : (x / y) ^ n = x ^ n / y ^ n := by
  rw [div_eq_mul_inv, mul_pow_jse, inv_pow_jse hy, div_eq_mul_inv]

private theorem ofNat_pow_jse (a n : Nat) : ofNat (a ^ n) = (ofNat a) ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.pow_succ, ofNat_mul, ih]; rfl

private theorem add_pow_le_jse {a b : EReal} (ha : 0 ≤ a) (hb : 0 ≤ b) (k : Nat) :
    (a + b) ^ k ≤ (2 : EReal) ^ k * (a ^ k + b ^ k) := by
  rcases le_total a b with hab | hba
  · have h1 : a + b ≤ 2 * b := by grind
    have h2 := pow_le_pow_jse (by grind : 0 ≤ a + b) h1 k
    rw [mul_pow_jse] at h2
    have h3 : b ^ k ≤ a ^ k + b ^ k := by
      have := EReal.add_le_add (pow_nonneg_jse ha k) (le_refl (b ^ k)); rwa [EReal.zero_add] at this
    exact le_trans h2 (mul_le_mul_of_nonneg_left h3 (pow_nonneg_jse (ofNat_nonneg 2) k))
  · have h1 : a + b ≤ 2 * a := by grind
    have h2 := pow_le_pow_jse (by grind : 0 ≤ a + b) h1 k
    rw [mul_pow_jse] at h2
    have h3 : a ^ k ≤ a ^ k + b ^ k := by
      have := EReal.add_le_add (le_refl (a ^ k)) (pow_nonneg_jse hb k); rwa [EReal.add_zero] at this
    exact le_trans h2 (mul_le_mul_of_nonneg_left h3 (pow_nonneg_jse (ofNat_nonneg 2) k))

private theorem sumRange_congr_jse {N : Nat} {f g : Nat → Nat}
    (h : ∀ k, k < N → f k = g k) : sumRange N f = sumRange N g := by
  induction N with
  | zero => rfl
  | succ k ih => simp only [sumRange, ih (fun j hj => h j (by omega)), h k (by omega)]

private theorem sumRange_add_fn_jse (N : Nat) (f g : Nat → Nat) :
    sumRange N (fun k => f k + g k) = sumRange N f + sumRange N g := by
  induction N with
  | zero => rfl
  | succ k ih => simp only [sumRange, ih]; omega

private theorem sumRange_zero_jse (N : Nat) : sumRange N (fun _ => 0) = 0 := by
  induction N with
  | zero => rfl
  | succ k ih => simp only [sumRange, ih]

private theorem sumRange_append_jse (a b : Nat) (f : Nat → Nat) :
    sumRange (a + b) f = sumRange a f + sumRange b (fun i => f (a + i)) := by
  induction b with
  | zero => simp [sumRange]
  | succ b ih => rw [← Nat.add_assoc, sumRange, ih, sumRange, Nat.add_assoc]

private theorem sumRange_shift1_jse (N : Nat) (f : Nat → Nat) :
    sumRange (N + 1) f = f 0 + sumRange N (fun i => f (i + 1)) := by
  have h := sumRange_append_jse 1 N f
  rw [Nat.add_comm 1 N] at h
  rw [h]; simp only [sumRange, Nat.zero_add]; congr 1
  exact sumRange_congr_jse fun i _ => by rw [Nat.add_comm]

private theorem sumRange_mul_left_jse (N c : Nat) (f : Nat → Nat) :
    sumRange N (fun k => c * f k) = c * sumRange N f := by
  induction N with
  | zero => simp [sumRange]
  | succ k ih => simp only [sumRange, ih, Nat.mul_add]

private theorem sumRange_mul_right_jse (N c : Nat) (f : Nat → Nat) :
    sumRange N (fun k => f k * c) = sumRange N f * c := by
  induction N with
  | zero => simp [sumRange]
  | succ k ih => simp only [sumRange, ih, Nat.add_mul]

private theorem sumRange_swap_jse (M N : Nat) (f : Nat → Nat → Nat) :
    sumRange M (fun i => sumRange N (fun j => f i j)) =
      sumRange N (fun j => sumRange M (fun i => f i j)) := by
  induction M with
  | zero => simp only [sumRange, sumRange_zero_jse]
  | succ m ih => simp only [sumRange, ih, ← sumRange_add_fn_jse]

private theorem sumRangeR_ofNat_jse (N : Nat) (f : Nat → Nat) :
    sumRangeR N (fun k => ofNat (f k)) = ofNat (sumRange N f) := by
  induction N with
  | zero => rfl
  | succ k ih => rw [sumRangeR_succ, ih]; simp only [sumRange]; rw [ofNat_add]

private theorem sumRangeR_zero_fn_jse (N : Nat) : sumRangeR N (fun _ => (0 : EReal)) = 0 := by
  rw [sumRangeR_const, EReal.mul_zero]

private theorem sumRangeR_append_jse (a b : Nat) (f : Nat → EReal) :
    sumRangeR (a + b) f = sumRangeR a f + sumRangeR b (fun i => f (a + i)) := by
  induction b with
  | zero => rw [Nat.add_zero, sumRangeR_zero, EReal.add_zero]
  | succ b ih => rw [← Nat.add_assoc, sumRangeR_succ, ih, sumRangeR_succ, EReal.add_assoc]

private theorem sumRangeR_shift1_jse (N : Nat) (f : Nat → EReal) :
    sumRangeR (N + 1) f = f 0 + sumRangeR N (fun i => f (i + 1)) := by
  have h := sumRangeR_append_jse 1 N f
  rw [Nat.add_comm 1 N] at h
  rw [h, sumRangeR_succ, sumRangeR_zero, EReal.zero_add]; congr 1
  exact sumRangeR_congr fun i _ => by rw [Nat.add_comm]

private theorem sumRangeR_sub_jse (N : Nat) (f g : Nat → EReal) :
    sumRangeR N (fun k => f k - g k) = sumRangeR N f - sumRangeR N g := by
  induction N with
  | zero => simp only [sumRangeR_zero]; grind
  | succ k ih => simp only [sumRangeR_succ, ih]; grind

private theorem sumRangeR_abs_le_jse (N : Nat) (f : Nat → EReal) :
    (sumRangeR N f).abs ≤ sumRangeR N (fun k => (f k).abs) := by
  induction N with
  | zero => rw [sumRangeR_zero, sumRangeR_zero, abs_of_nonneg (le_refl 0)]; exact le_refl 0
  | succ k ih => rw [sumRangeR_succ, sumRangeR_succ]; exact le_trans (abs_add_le _ _) (EReal.add_le_add ih (le_refl _))

private theorem sumRangeR_swap_jse (M N : Nat) (f : Nat → Nat → EReal) :
    sumRangeR M (fun i => sumRangeR N (fun j => f i j)) =
      sumRangeR N (fun j => sumRangeR M (fun i => f i j)) := by
  induction M with
  | zero =>
    rw [sumRangeR_zero, sumRangeR_congr (g := fun _ => (0 : EReal)) (fun _ _ => sumRangeR_zero _), sumRangeR_zero_fn_jse]
  | succ m ih =>
    rw [sumRangeR_succ, ih, ← sumRangeR_add]
    exact sumRangeR_congr fun j _ => (sumRangeR_succ m (fun i => f i j)).symm

private theorem sumRangeR_single_le_jse {N k : Nat} (hk : k < N) {f : Nat → EReal}
    (hf : ∀ i, i < N → 0 ≤ f i) : f k ≤ sumRangeR N f := by
  induction N with
  | zero => omega
  | succ N ih =>
    rw [sumRangeR_succ]
    by_cases he : k = N
    · subst he
      have hnn := sumRangeR_nonneg (n := k) (f := f) (fun i hi => hf i (by omega))
      grind
    · have h1 := ih (by omega) (fun i hi => hf i (by omega))
      have hnn := hf N (by omega)
      grind

private theorem sumRangeR_mono_jse {a b : Nat} (hab : a ≤ b) {f : Nat → EReal}
    (hf : ∀ i, i < b → 0 ≤ f i) : sumRangeR a f ≤ sumRangeR b f := by
  obtain ⟨d, hd⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
  rw [hd, sumRangeR_append_jse]
  have hnn : 0 ≤ sumRangeR d (fun i => f (a + i)) :=
    sumRangeR_nonneg fun i hi => hf (a + i) (by omega)
  grind

private theorem sumRangeC_re_jse (N : Nat) (f : Nat → EComplex) :
    (sumRangeC N f).re = sumRangeR N (fun k => (f k).re) := by
  induction N with
  | zero => rfl
  | succ k ih => simp only [sumRangeC_succ, sumRangeR_succ]; change (sumRangeC k f).re + (f k).re = _; rw [ih]

private theorem sumRangeC_im_jse (N : Nat) (f : Nat → EComplex) :
    (sumRangeC N f).im = sumRangeR N (fun k => (f k).im) := by
  induction N with
  | zero => rfl
  | succ k ih => simp only [sumRangeC_succ, sumRangeR_succ]; change (sumRangeC k f).im + (f k).im = _; rw [ih]

private theorem abs_sq_eq_jse (x : EReal) : x.abs * x.abs = x * x := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h]; grind

private theorem one_sub_div_eq_jse {a b : Nat} (hab : a ≤ b) (hb : 0 < b) :
    1 - ofNat a / ofNat b = ofNat (b - a) / ofNat b := by
  have hadd : ofNat (b - a) + ofNat a = ofNat b := by rw [← ofNat_add, Nat.sub_add_cancel hab]
  have hbc := mul_inv_cancel (ne_of_lt (ofNat_pos hb)).symm
  simp only [div_eq_mul_inv]; grind

private theorem sumRange_bij_jse (N : Nat) (σ τ : Nat → Nat) (f : Nat → Nat)
    (hσ : ∀ i, i < N → σ i < N) (hτ : ∀ j, j < N → τ j < N)
    (hτσ : ∀ i, i < N → τ (σ i) = i) (hστ : ∀ j, j < N → σ (τ j) = j) :
    sumRange N (fun i => f (σ i)) = sumRange N f := by
  have hR := SyracuseEntropy.sumRangeR_bij N σ τ (fun j => ofNat (f j)) hσ hτ hτσ hστ
  rw [sumRangeR_ofNat_jse, sumRangeR_ofNat_jse] at hR
  have h1 : sumRange N (fun i => f (σ i)) ≤ sumRange N f := ofNat_le_iff.mp (by rw [hR]; exact le_refl _)
  have h2 : sumRange N f ≤ sumRange N (fun i => f (σ i)) := ofNat_le_iff.mp (by rw [← hR]; exact le_refl _)
  omega

private theorem exists_nat_gt_jse (x : EReal) : ∃ N : Nat, x < ofNat N :=
  EReal.exists_nat_gt x

/-! ### Part 1: Pure-Algebraic Negative-Binomial Mode, Telescoping & Finite Chebyshev Lower Bound -/

/-- Pure-`Nat` positivity of binomial coefficients `binomNat n k > 0` for `k ≤ n`. -/
theorem binomNat_pos_of_le {n k : Nat} (h : k ≤ n) : 0 < binomNat n k := by
  induction n generalizing k with
  | zero => have hk : k = 0 := by omega
            subst hk; decide
  | succ n ih =>
    cases k with
    | zero => rw [binomNat_zero_right]; decide
    | succ k =>
      change 0 < binomNat n (k + 1) + binomNat n k
      have := ih (by omega : k ≤ n); omega

/-- Pure-`Nat` complementary scaling identity `(m + 1 - j) * C(m + 1, j) = (m + 1) * C(m, j)` for `j ≤ m + 1`. -/
theorem binomNat_mul_sub {m j : Nat} (hj : j ≤ m + 1) :
    (m + 1 - j) * binomNat (m + 1) j = (m + 1) * binomNat m j := by
  cases j with
  | zero => simp [binomNat_zero_right]
  | succ j =>
    have hmul := binomNat_mul_succ m j
    have hrec : binomNat (m + 1) (j + 1) = binomNat m (j + 1) + binomNat m j := rfl
    have htot : (m + 1) * binomNat (m + 1) (j + 1) =
        (m + 1 - (j + 1)) * binomNat (m + 1) (j + 1) + (j + 1) * binomNat (m + 1) (j + 1) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hj]
    conv at htot => lhs; rw [hrec, Nat.mul_add]
    rw [← hmul] at htot
    omega

/-- Exact negative-binomial probability mass `P(B_n = k)` for `n` i.i.d. `Geom(1 - a/b)` shifts:
    `negBinProb a b n k = C(k - 1, n - 1) * ((b - a)/b)^n * (a/b)^(k - n)` for `1 ≤ n ≤ k`, else `0`. -/
noncomputable def negBinProb (a b n k : Nat) : EReal :=
  if n ≤ k ∧ 1 ≤ n then
    ofNat (binomNat (k - 1) (n - 1)) *
      (ofNat (b - a) / ofNat b) ^ n * (ofNat a / ofNat b) ^ (k - n)
  else 0

/-- Exact global mode of `negBinProb a b n`: `kStar = ((n - 1) * b) / (b - a) + 1`. -/
def negBinMode (a b n : Nat) : Nat := ((n - 1) * b) / (b - a) + 1

theorem negBinProb_nonneg (a b n k : Nat) : 0 ≤ negBinProb a b n k := by
  unfold negBinProb
  split
  · exact mul_nonneg (mul_nonneg (ofNat_nonneg _)
      (pow_nonneg_jse (div_nonneg (ofNat_nonneg _) (ofNat_nonneg _)) n))
      (pow_nonneg_jse (div_nonneg (ofNat_nonneg _) (ofNat_nonneg _)) (k - n))
  · exact le_refl 0

theorem negBinProb_pos {a b n k : Nat} (ha : 0 < a) (hab : a < b) (hn : 1 ≤ n) (hnk : n ≤ k) :
    0 < negBinProb a b n k := by
  unfold negBinProb
  have hc : n ≤ k ∧ 1 ≤ n := ⟨hnk, hn⟩
  rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
  exact mul_pos (mul_pos (ofNat_pos (binomNat_pos_of_le (by omega)))
    (pow_pos_jse (div_pos (ofNat_pos (by omega)) (ofNat_pos (by omega))) n))
    (pow_pos_jse (div_pos (ofNat_pos ha) (ofNat_pos (by omega))) (k - n))

theorem negBinMode_ge {a b n : Nat} (hab : a < b) (hn : 1 ≤ n) : n ≤ negBinMode a b n := by
  unfold negBinMode
  have hle : (n - 1) * (b - a) ≤ (n - 1) * b := Nat.mul_le_mul_left (n - 1) (by omega)
  have hdiv : n - 1 ≤ ((n - 1) * b) / (b - a) := (Nat.le_div_iff_mul_le (by omega)).mpr hle
  omega

/-- At the saddle-point tilt `a = r - n, b = r - 1` (`2 ≤ n < r`), the exact global mode IS `r`! -/
theorem negBinMode_at_r {n r : Nat} (hn : 2 ≤ n) (hnr : n < r) :
    negBinMode (r - n) (r - 1) n = r := by
  unfold negBinMode
  have hba : (r - 1) - (r - n) = n - 1 := by omega
  rw [hba, Nat.mul_div_right (r - 1) (by omega : 0 < n - 1)]
  omega

/-- Exact 1-line mode-step identity:
    `ofNat n * negBinProb a b (n + 1) (k + 1) = ofNat k * ((b - a) / b) * negBinProb a b n k`. -/
theorem negBinProb_step_n {a b n k : Nat} (hn : 1 ≤ n) (hnk : n ≤ k) :
    ofNat n * negBinProb a b (n + 1) (k + 1) =
      ofNat k * (ofNat (b - a) / ofNat b) * negBinProb a b n k := by
  unfold negBinProb
  have hc1 : n + 1 ≤ k + 1 ∧ 1 ≤ n + 1 := ⟨by omega, by omega⟩
  have hc0 : n ≤ k ∧ 1 ≤ n := ⟨hnk, hn⟩
  rw [ite_eq_left_of_eq_true _ _ (eq_true hc1), ite_eq_left_of_eq_true _ _ (eq_true hc0)]
  have hsub1 : k + 1 - 1 = (k - 1) + 1 := by omega
  have hsub2 : n + 1 - 1 = (n - 1) + 1 := by omega
  have hsub3 : k + 1 - (n + 1) = k - n := by omega
  rw [hsub1, hsub2, hsub3]
  have hbm := congrArg ofNat (binomNat_mul_succ (k - 1) (n - 1))
  rw [show (n - 1) + 1 = n by omega, show (k - 1) + 1 = k by omega, ofNat_mul, ofNat_mul] at hbm
  have hpow : (ofNat (b - a) / ofNat b) ^ (n + 1) = (ofNat (b - a) / ofNat b) ^ n * (ofNat (b - a) / ofNat b) := rfl
  rw [hpow, show (n - 1) + 1 = n by omega, show (k - 1) + 1 = k by omega] at *
  grind

/-- Exact 1-line adjacent-`k` ratio identity:
    `ofNat (k + 1 - n) * negBinProb a b n (k + 1) = ofNat k * (a / b) * negBinProb a b n k`. -/
theorem negBinProb_step_k {a b n k : Nat} (hn : 1 ≤ n) (hnk : n ≤ k) :
    ofNat (k + 1 - n) * negBinProb a b n (k + 1) =
      ofNat k * (ofNat a / ofNat b) * negBinProb a b n k := by
  unfold negBinProb
  have hc1 : n ≤ k + 1 ∧ 1 ≤ n := ⟨by omega, hn⟩
  have hc0 : n ≤ k ∧ 1 ≤ n := ⟨hnk, hn⟩
  rw [ite_eq_left_of_eq_true _ _ (eq_true hc1), ite_eq_left_of_eq_true _ _ (eq_true hc0)]
  have hsub1 : k + 1 - 1 = (k - 1) + 1 := by omega
  have hsub2 : k + 1 - n = (k - n) + 1 := by omega
  have hbm := congrArg ofNat (binomNat_mul_sub (m := k - 1) (j := n - 1) (by omega))
  rw [show (k - 1) + 1 - (n - 1) = k + 1 - n by omega, show (k - 1) + 1 = k by omega, ofNat_mul, ofNat_mul] at hbm
  rw [hsub1, hsub2]
  have hpow : (ofNat a / ofNat b) ^ ((k - n) + 1) = (ofNat a / ofNat b) ^ (k - n) * (ofNat a / ofNat b) := rfl
  rw [hpow, show (k - 1) + 1 = k by omega] at *
  grind

/-- **Exact Global Optimality of `negBinMode a b n` (`negBinProb_le_mode`)**:
    For EVERY `0 < a < b`, EVERY `n ≥ 1`, and EVERY `k : Nat`,
      `negBinProb a b n k ≤ negBinProb a b n (negBinMode a b n)`! -/
theorem negBinProb_le_mode {a b n : Nat} (hab : a < b) (hn : 1 ≤ n) (k : Nat) :
    negBinProb a b n k ≤ negBinProb a b n (negBinMode a b n) := by
  let q := ((n - 1) * b) / (b - a)
  let kStar := negBinMode a b n
  have hkStar_eq : kStar = q + 1 := rfl
  have hq_le : q * (b - a) ≤ (n - 1) * b := Nat.div_mul_le_self ((n - 1) * b) (b - a)
  have hq_gt : (n - 1) * b < (q + 1) * (b - a) := by
    have hdm := Nat.div_add_mod ((n - 1) * b) (b - a)
    have hmod := Nat.mod_lt ((n - 1) * b) (by omega : 0 < b - a)
    dsimp only [q]
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (((n - 1) * b) / (b - a)) (b - a)]; omega
  have hinc : ∀ j, n ≤ j → j ≤ q → negBinProb a b n j ≤ negBinProb a b n (j + 1) := by
    intro j hnj hjq
    have hstep := negBinProb_step_k (a := a) (b := b) hn hnj
    have hle_nat : (j + 1 - n) * b ≤ j * a := by
      have h1 : j * (b - a) ≤ (n - 1) * b := Nat.le_trans (Nat.mul_le_mul_right (b - a) hjq) hq_le
      have hsub1 : (j + 1 - n) * b = j * b - (n - 1) * b := by
        rw [← Nat.sub_mul]; congr 1; omega
      have hsub2 : j * (b - a) = j * b - j * a := Nat.mul_sub_left_distrib j b a
      have hja_le : j * a ≤ j * b := Nat.mul_le_mul_left j (Nat.le_of_lt hab)
      omega
    have hR := ofNat_le_iff.mpr hle_nat
    rw [ofNat_mul, ofNat_mul] at hR
    have hb_pos : (0 : EReal) < ofNat b := ofNat_pos (by omega)
    have hjn_pos : (0 : EReal) < ofNat (j + 1 - n) := ofNat_pos (by omega)
    have hbc := mul_inv_cancel (ne_of_lt hb_pos).symm
    have hjnc := mul_inv_cancel (ne_of_lt hjn_pos).symm
    have h1 := mul_le_mul_of_nonneg_right hR (negBinProb_nonneg a b n j)
    have h2 : ofNat (j + 1 - n) * ofNat b * negBinProb a b n j ≤
        ofNat (j + 1 - n) * ofNat b * negBinProb a b n (j + 1) := by
      have hsb : ofNat (j + 1 - n) * ofNat b * negBinProb a b n (j + 1) =
          ofNat j * ofNat a * negBinProb a b n j := by
        have hm := congrArg (ofNat b * ·) hstep
        simp only [div_eq_mul_inv] at hm; grind
      rwa [hsb]
    have hm := mul_le_mul_of_nonneg_left h2 (le_of_lt (inv_pos (mul_pos hjn_pos hb_pos)))
    rw [inv_mul_rev] at hm; grind
  have hdec : ∀ j, kStar ≤ j → negBinProb a b n (j + 1) ≤ negBinProb a b n j := by
    intro j hj
    have hnj : n ≤ j := Nat.le_trans (negBinMode_ge hab hn) hj
    have hstep := negBinProb_step_k (a := a) (b := b) hn hnj
    have hle_nat : j * a ≤ (j + 1 - n) * b := by
      have h1 : (n - 1) * b < j * (b - a) :=
        Nat.lt_of_lt_of_le hq_gt (Nat.mul_le_mul_right (b - a) hj)
      have hsub1 : (j + 1 - n) * b = j * b - (n - 1) * b := by
        rw [← Nat.sub_mul]; congr 1; omega
      have hsub2 : j * (b - a) = j * b - j * a := Nat.mul_sub_left_distrib j b a
      have hja_le : j * a ≤ j * b := Nat.mul_le_mul_left j (Nat.le_of_lt hab)
      omega
    have hR := ofNat_le_iff.mpr hle_nat
    rw [ofNat_mul, ofNat_mul] at hR
    have hb_pos : (0 : EReal) < ofNat b := ofNat_pos (by omega)
    have hjn_pos : (0 : EReal) < ofNat (j + 1 - n) := ofNat_pos (by omega)
    have hbc := mul_inv_cancel (ne_of_lt hb_pos).symm
    have hjnc := mul_inv_cancel (ne_of_lt hjn_pos).symm
    have h1 := mul_le_mul_of_nonneg_right hR (negBinProb_nonneg a b n j)
    have hsb : ofNat (j + 1 - n) * ofNat b * negBinProb a b n (j + 1) =
        ofNat j * ofNat a * negBinProb a b n j := by
      have hm := congrArg (ofNat b * ·) hstep
      simp only [div_eq_mul_inv] at hm; grind
    rw [← hsb] at h1
    have hm := mul_le_mul_of_nonneg_left h1 (le_of_lt (inv_pos (mul_pos hjn_pos hb_pos)))
    rw [inv_mul_rev] at hm; grind
  by_cases hlt : k < n
  · unfold negBinProb
    have hno : ¬ (n ≤ k ∧ 1 ≤ n) := by omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false hno)]
    exact negBinProb_nonneg a b n kStar
  · by_cases hle : k ≤ kStar
    · obtain ⟨d, hd⟩ : ∃ d, kStar = k + d := ⟨kStar - k, by omega⟩
      have hwalk : ∀ d, k + d ≤ kStar → negBinProb a b n k ≤ negBinProb a b n (k + d) := by
        intro d; induction d with
        | zero => intro _; rw [Nat.add_zero]; exact le_refl _
        | succ d ih =>
          intro hdk
          exact le_trans (ih (by omega)) (hinc (k + d) (by omega) (by omega))
      change negBinProb a b n k ≤ negBinProb a b n kStar
      rw [hd]; exact hwalk d (by omega)
    · obtain ⟨d, hd⟩ : ∃ d, k = kStar + d := ⟨k - kStar, by omega⟩
      have hwalk : ∀ d, negBinProb a b n (kStar + d) ≤ negBinProb a b n kStar := by
        intro d; induction d with
        | zero => rw [Nat.add_zero]; exact le_refl _
        | succ d ih =>
          exact le_trans (hdec (kStar + d) (by omega)) ih
      rw [hd]; exact hwalk d

/-- Exact 1-step mode monotonicity:
    `ofNat (n - 1) * negBinProb a b n (negBinMode a b n) ≤ ofNat n * negBinProb a b (n + 1) (negBinMode a b (n + 1))`. -/
theorem negBinProb_mode_step {a b n : Nat} (hab : a < b) (hn : 2 ≤ n) :
    ofNat (n - 1) * negBinProb a b n (negBinMode a b n) ≤
      ofNat n * negBinProb a b (n + 1) (negBinMode a b (n + 1)) := by
  let kStar := negBinMode a b n
  have hk_ge : n ≤ kStar := negBinMode_ge hab (by omega)
  have hstep := negBinProb_step_n (a := a) (b := b) (by omega : 1 ≤ n) hk_ge
  have hk_ba : (n - 1) * b ≤ kStar * (b - a) := by
    dsimp only [kStar, negBinMode]
    have hdm := Nat.div_add_mod ((n - 1) * b) (b - a)
    have hmod := Nat.mod_lt ((n - 1) * b) (by omega : 0 < b - a)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (((n - 1) * b) / (b - a)) (b - a)]; omega
  have hR : ofNat (n - 1) ≤ ofNat kStar * (ofNat (b - a) / ofNat b) := by
    have h1 := ofNat_le_iff.mpr hk_ba
    rw [ofNat_mul, ofNat_mul] at h1
    have hb_pos : (0 : EReal) < ofNat b := ofNat_pos (by omega)
    have hbc := mul_inv_cancel (ne_of_lt hb_pos).symm
    have hm := mul_le_mul_of_nonneg_right h1 (le_of_lt (inv_pos hb_pos))
    simp only [div_eq_mul_inv]; grind
  have h1 := mul_le_mul_of_nonneg_right hR (negBinProb_nonneg a b n kStar)
  rw [← hstep] at h1
  exact le_trans h1 (mul_le_mul_of_nonneg_left (negBinProb_le_mode hab (by omega) (kStar + 1)) (ofNat_nonneg n))

/-- **Exact Zero-Stirling Telescoping Mode Bound (`negBinProb_mode_telescope`)**:
    For ALL `0 < a < b`, ALL `2 ≤ m1 ≤ m2`, and ALL `u : Nat`:
      `ofNat (m1 - 1) * negBinProb a b m1 u ≤ ofNat (m2 - 1) * negBinProb a b m2 (negBinMode a b m2)`! -/
theorem negBinProb_mode_telescope {a b m1 m2 : Nat} (hab : a < b) (hm1 : 2 ≤ m1) (hle : m1 ≤ m2) (u : Nat) :
    ofNat (m1 - 1) * negBinProb a b m1 u ≤
      ofNat (m2 - 1) * negBinProb a b m2 (negBinMode a b m2) := by
  have hopt := mul_le_mul_of_nonneg_left (negBinProb_le_mode (n := m1) hab (by omega) u) (ofNat_nonneg (m1 - 1))
  refine le_trans hopt ?_
  obtain ⟨d, hd⟩ : ∃ d, m2 = m1 + d := ⟨m2 - m1, by omega⟩
  rw [hd]; clear hd
  induction d with
  | zero => rw [Nat.add_zero]; exact le_refl _
  | succ d ih =>
    have hst := negBinProb_mode_step (a := a) (b := b) (n := m1 + d) hab (by omega)
    rw [show m1 + (d + 1) - 1 = m1 + d by omega]
    exact le_trans ih hst

/-- 3-line near-mode lower bound: for `0 < a < b`, `1 ≤ n`, and ANY `d : Nat`:
    `(ofNat a / ofNat b) ^ d * negBinProb a b n (negBinMode a b n) ≤ negBinProb a b n (negBinMode a b n + d)`. -/
theorem negBinProb_near_mode_ge {a b n : Nat} (hab : a < b) (hn : 1 ≤ n) (d : Nat) :
    (ofNat a / ofNat b) ^ d * negBinProb a b n (negBinMode a b n) ≤
      negBinProb a b n (negBinMode a b n + d) := by
  let kStar := negBinMode a b n
  have hk_ge : n ≤ kStar := negBinMode_ge hab hn
  induction d with
  | zero =>
    rw [Nat.add_zero]
    change (1 : EReal) * _ ≤ _
    rw [EReal.one_mul]; exact le_refl _
  | succ d ih =>
    have hstep := negBinProb_step_k (a := a) (b := b) (k := kStar + d) hn (by omega)
    have hle : ofNat (kStar + d + 1 - n) ≤ ofNat (kStar + d) := ofNat_le_iff.mpr (by omega)
    have h1 := mul_le_mul_of_nonneg_right hle (mul_nonneg (div_nonneg (ofNat_nonneg a) (ofNat_nonneg b)) (negBinProb_nonneg a b n (kStar + d)))
    have hpos : (0 : EReal) < ofNat (kStar + d + 1 - n) := ofNat_pos (by omega)
    have hcan := mul_inv_cancel (ne_of_lt hpos).symm
    have h2 : ofNat (kStar + d + 1 - n) * ((ofNat a / ofNat b) * negBinProb a b n (kStar + d)) ≤
        ofNat (kStar + d + 1 - n) * negBinProb a b n (kStar + d + 1) := by
      rw [hstep]; grind
    have h3 := mul_le_mul_of_nonneg_left h2 (le_of_lt (inv_pos hpos))
    have h3' : (ofNat a / ofNat b) * negBinProb a b n (kStar + d) ≤ negBinProb a b n (kStar + d + 1) := by
      grind
    have h4 := mul_le_mul_of_nonneg_left ih (div_nonneg (ofNat_nonneg a) (ofNat_nonneg b))
    rw [show kStar + (d + 1) = kStar + d + 1 by omega]
    change ((ofNat a / ofNat b) ^ d * (ofNat a / ofNat b)) * _ ≤ _
    refine le_trans ?_ h3'
    have hre : ((ofNat a / ofNat b) ^ d * (ofNat a / ofNat b)) * negBinProb a b n kStar =
        (ofNat a / ofNat b) * ((ofNat a / ofNat b) ^ d * negBinProb a b n kStar) := by grind
    rwa [hre]

/-- Sharp `1 + O(d^2 / n)` near-mode ratio bound:
    for `0 < a < b`, `1 ≤ n`, `d : Nat`, letting `kStar := negBinMode a b n`:
    `negBinProb a b n kStar ≤ (1 + ofNat (d * (b - a)) / ofNat (kStar * a)) ^ d * negBinProb a b n (kStar + d)`. -/
theorem negBinProb_near_mode_sharp {a b n : Nat} (ha : 0 < a) (hab : a < b) (hn : 1 ≤ n) (d : Nat) :
    negBinProb a b n (negBinMode a b n) ≤
      (1 + ofNat (d * (b - a)) / ofNat (negBinMode a b n * a)) ^ d *
        negBinProb a b n (negBinMode a b n + d) := by
  let kStar := negBinMode a b n
  have hk_ge : n ≤ kStar := negBinMode_ge hab hn
  have hka_pos : (0 : EReal) < ofNat (kStar * a) := ofNat_pos (Nat.mul_pos (by omega) ha)
  have h1step : ∀ j, j < d →
      negBinProb a b n (kStar + j) ≤
        (1 + ofNat (d * (b - a)) / ofNat (kStar * a)) * negBinProb a b n (kStar + j + 1) := by
    intro j hj
    have hstep := negBinProb_step_k (a := a) (b := b) (k := kStar + j) hn (by omega)
    have hq_le : ((n - 1) * b) / (b - a) * (b - a) ≤ (n - 1) * b := Nat.div_mul_le_self _ _
    have hnat_diff : (kStar + j + 1 - n) * b ≤ (kStar + j) * a + d * (b - a) := by
      have hk_ba : kStar * (b - a) ≤ (n - 1) * b + (b - a) := by
        dsimp only [kStar, negBinMode]; rw [Nat.add_mul, Nat.one_mul]; omega
      have hkj_ba : (kStar + j) * (b - a) ≤ (n - 1) * b + d * (b - a) := by
        rw [Nat.add_mul]
        have hj1 : (j + 1) * (b - a) ≤ d * (b - a) := Nat.mul_le_mul_right (b - a) (by omega)
        rw [Nat.add_mul, Nat.one_mul] at hj1; omega
      have hsub1 : (kStar + j + 1 - n) * b = (kStar + j) * b - (n - 1) * b := by
        rw [← Nat.sub_mul]; congr 1; omega
      have hsub2 : (kStar + j) * (b - a) = (kStar + j) * b - (kStar + j) * a := Nat.mul_sub_left_distrib _ _ _
      have ha_le : (kStar + j) * a ≤ (kStar + j) * b := Nat.mul_le_mul_left _ (Nat.le_of_lt hab)
      omega
    have hkb : ofNat (kStar + j + 1 - n) * ofNat b ≤
        ofNat (kStar + j) * ofNat a * (1 + ofNat (d * (b - a)) / ofNat (kStar * a)) := by
      have hR := ofNat_le_iff.mpr hnat_diff
      rw [ofNat_mul, ofNat_add, ofNat_mul] at hR
      have hle_ka : ofNat (kStar * a) ≤ ofNat (kStar + j) * ofNat a := by
        rw [← ofNat_mul]; exact ofNat_le_iff.mpr (Nat.mul_le_mul_right a (by omega))
      have hcan := mul_inv_cancel (ne_of_lt hka_pos).symm
      have hm := mul_le_mul_of_nonneg_right hle_ka (div_nonneg (ofNat_nonneg (d * (b - a))) (le_of_lt hka_pos))
      have hsimpl : ofNat (kStar * a) * (ofNat (d * (b - a)) / ofNat (kStar * a)) = ofNat (d * (b - a)) := by
        simp only [div_eq_mul_inv]; grind
      rw [hsimpl] at hm
      grind
    have h1 := mul_le_mul_of_nonneg_right hkb (negBinProb_nonneg a b n (kStar + j + 1))
    have hb_pos : (0 : EReal) < ofNat b := ofNat_pos (by omega)
    have hbc := mul_inv_cancel (ne_of_lt hb_pos).symm
    have hstep_b : ofNat (kStar + j + 1 - n) * ofNat b * negBinProb a b n (kStar + j + 1) =
        ofNat (kStar + j) * ofNat a * negBinProb a b n (kStar + j) := by
      have hm := congrArg (ofNat b * ·) hstep
      simp only [div_eq_mul_inv] at hm; grind
    rw [hstep_b] at h1
    have hkja_pos : (0 : EReal) < ofNat (kStar + j) * ofNat a := mul_pos (ofNat_pos (by omega)) (ofNat_pos ha)
    have hcan2 := mul_inv_cancel (ne_of_lt hkja_pos).symm
    have hfin := mul_le_mul_of_nonneg_left h1 (le_of_lt (inv_pos hkja_pos))
    grind
  have hwalk : ∀ t, t ≤ d →
      negBinProb a b n kStar ≤
        (1 + ofNat (d * (b - a)) / ofNat (kStar * a)) ^ t * negBinProb a b n (kStar + t) := by
    intro t; induction t with
    | zero => intro _; rw [Nat.add_zero]; change _ ≤ 1 * _; rw [EReal.one_mul]; exact le_refl _
    | succ t iht =>
      intro htd
      have hbase := iht (by omega)
      have hst := h1step t (by omega)
      have hnn : 0 ≤ (1 + ofNat (d * (b - a)) / ofNat (kStar * a)) ^ t :=
        pow_nonneg_jse (by have := div_nonneg (ofNat_nonneg (d * (b - a))) (le_of_lt hka_pos); grind) t
      have hm := mul_le_mul_of_nonneg_left hst hnn
      refine le_trans hbase (le_trans hm ?_)
      change _ ≤ ((1 + ofNat (d * (b - a)) / ofNat (kStar * a)) ^ t * (1 + ofNat (d * (b - a)) / ofNat (kStar * a))) *
        negBinProb a b n (kStar + (t + 1))
      rw [show kStar + (t + 1) = kStar + t + 1 by omega]; grind
  exact hwalk d (Nat.le_refl d)

/-- Elementary linear envelope `(1 + x)^d ≤ 1 + 2 * d * x` for `0 ≤ x` with `2 * d * x ≤ 1`. -/
theorem one_add_pow_le_linear {x : EReal} (hx0 : 0 ≤ x) :
    ∀ d : Nat, 2 * ofNat d * x ≤ 1 → (1 + x) ^ d ≤ 1 + 2 * ofNat d * x := by
  intro d; induction d with
  | zero =>
    intro _; simp only [ofNat_zero, EReal.mul_zero, EReal.zero_mul, EReal.add_zero]; exact le_refl 1
  | succ d ih =>
    intro hle
    have hle_prev : 2 * ofNat d * x ≤ 1 := by
      have hd1 : ofNat d ≤ ofNat (d + 1) := ofNat_le_iff.mpr (by omega)
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd1 (ofNat_nonneg 2)) hx0
      have h2e : ofNat 2 = (2 : EReal) := rfl; rw [h2e] at this; exact le_trans this hle
    have hih := ih hle_prev
    have hmul := mul_le_mul_of_nonneg_right hih (by grind : (0 : EReal) ≤ 1 + x)
    have hsq : 2 * ofNat d * x * x ≤ x := by
      have := mul_le_mul_of_nonneg_right hle_prev hx0; rwa [EReal.one_mul] at this
    change (1 + x) ^ d * (1 + x) ≤ _
    rw [ofNat_add d 1, ofNat_one]
    grind

/-! #### Finite Binomial Identities, Exact Negative-Binomial Tail & Chebyshev Mode Lower Bound -/

/-- Exact finite Binomial probability mass `C(K, i) * ((b - a)/b)^i * (a/b)^(K - i)`. -/
noncomputable def binomProb (a b K i : Nat) : EReal :=
  ofNat (binomNat K i) * (ofNat (b - a) / ofNat b) ^ i * (ofNat a / ofNat b) ^ (K - i)

theorem binomProb_nonneg (a b K i : Nat) : 0 ≤ binomProb a b K i :=
  mul_nonneg (mul_nonneg (ofNat_nonneg _)
    (pow_nonneg_jse (div_nonneg (ofNat_nonneg _) (ofNat_nonneg _)) i))
    (pow_nonneg_jse (div_nonneg (ofNat_nonneg _) (ofNat_nonneg _)) (K - i))

theorem binomProb_zero_of_gt {a b K i : Nat} (h : K < i) : binomProb a b K i = 0 := by
  unfold binomProb; rw [binomNat_zero_of_lt h, ofNat_zero, EReal.zero_mul, EReal.zero_mul]

/-- Exact finite Pascal recurrence for `binomProb`:
    `binomProb a b (K + 1) (i + 1) = t * binomProb a b K (i + 1) + (1 - t) * binomProb a b K i` (for `i ≤ K`). -/
theorem binomProb_succ_succ {a b K i : Nat} (hi : i ≤ K) :
    binomProb a b (K + 1) (i + 1) =
      (ofNat a / ofNat b) * binomProb a b K (i + 1) +
      (ofNat (b - a) / ofNat b) * binomProb a b K i := by
  unfold binomProb
  have hrec : ofNat (binomNat (K + 1) (i + 1)) = ofNat (binomNat K (i + 1)) + ofNat (binomNat K i) := by
    rw [← ofNat_add]; rfl
  rw [hrec]
  have hsub2 : K + 1 - (i + 1) = K - i := by omega
  rw [hsub2]
  have hp1 : (ofNat (b - a) / ofNat b) ^ (i + 1) = (ofNat (b - a) / ofNat b) ^ i * (ofNat (b - a) / ofNat b) := rfl
  by_cases hiK : i = K
  · subst hiK
    rw [binomNat_zero_of_lt (by omega : i < i + 1), ofNat_zero, EReal.zero_mul, EReal.zero_mul,
        EReal.zero_add, EReal.mul_zero, EReal.zero_add, hp1]
    grind
  · have hsub1 : K - i = (K - (i + 1)) + 1 := by omega
    have hpa : (ofNat a / ofNat b) ^ (K - i) = (ofNat a / ofNat b) ^ (K - (i + 1)) * (ofNat a / ofNat b) := by
      rw [hsub1]; rfl
    rw [hp1, EReal.add_mul, EReal.add_mul]
    congr 1
    · rw [hpa]; grind
    · grind

/-- Exact finite normalization `∑_{i ≤ K} binomProb a b K i = 1` for all `a < b`. -/
theorem binomProb_sum_one {a b : Nat} (hab : a < b) (K : Nat) :
    sumRangeR (K + 1) (binomProb a b K) = 1 := by
  have h1mt : ofNat a / ofNat b + ofNat (b - a) / ofNat b = 1 := by
    have := one_sub_div_eq_jse (Nat.le_of_lt hab) (by omega); grind
  induction K with
  | zero =>
    rw [sumRangeR_succ, sumRangeR_zero, EReal.zero_add]
    unfold binomProb; simp only [binomNat_zero_right, ofNat_one, Nat.sub_zero]
    change 1 * 1 * 1 = 1; rw [EReal.one_mul, EReal.one_mul]
  | succ K ih =>
    rw [sumRangeR_shift1_jse (K + 1)]
    have h0 : binomProb a b (K + 1) 0 = (ofNat a / ofNat b) * binomProb a b K 0 := by
      unfold binomProb
      simp only [binomNat_zero_right, ofNat_one, Nat.sub_zero]
      change 1 * 1 * ((ofNat a / ofNat b) ^ K * (ofNat a / ofNat b)) = (ofNat a / ofNat b) * (1 * 1 * (ofNat a / ofNat b) ^ K)
      grind
    have htail : sumRangeR (K + 1) (fun i => binomProb a b (K + 1) (i + 1)) =
        (ofNat a / ofNat b) * sumRangeR (K + 1) (fun i => binomProb a b K (i + 1)) +
        (ofNat (b - a) / ofNat b) * sumRangeR (K + 1) (binomProb a b K) := by
      rw [sumRangeR_congr (fun i hi => binomProb_succ_succ (by omega)), sumRangeR_add,
          sumRangeR_mul_left, sumRangeR_mul_left]
    have hshift_K : (ofNat a / ofNat b) * binomProb a b K 0 +
        (ofNat a / ofNat b) * sumRangeR (K + 1) (fun i => binomProb a b K (i + 1)) =
        (ofNat a / ofNat b) * sumRangeR (K + 1) (binomProb a b K) := by
      rw [← EReal.mul_add]; congr 1
      rw [sumRangeR_succ K (fun i => binomProb a b K (i + 1)),
          binomProb_zero_of_gt (by omega : K < K + 1), EReal.add_zero, ← sumRangeR_shift1_jse K]
    rw [h0, htail, ← EReal.add_assoc, hshift_K, ih, EReal.mul_one, EReal.mul_one, h1mt]

/-- Exact finite identity `∑_{k ≤ K} negBinProb a b n k + ∑_{i < n} binomProb a b K i = 1` for all `a < b, 1 ≤ n`! -/
theorem negBinProb_add_binom_tail_eq_one {a b n : Nat} (hab : a < b) (hn : 1 ≤ n) (K : Nat) :
    sumRangeR (K + 1) (negBinProb a b n) + sumRangeR n (binomProb a b K) = 1 := by
  have h1mt : ofNat a / ofNat b + ofNat (b - a) / ofNat b = 1 := by
    have := one_sub_div_eq_jse (Nat.le_of_lt hab) (by omega); grind
  induction K with
  | zero =>
    rw [sumRangeR_succ, sumRangeR_zero, EReal.zero_add]
    have hnb0 : negBinProb a b n 0 = 0 := by
      unfold negBinProb; rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    rw [hnb0, EReal.zero_add]
    have hsp : n = 1 + (n - 1) := by omega
    conv => lhs; arg 1; rw [hsp]
    rw [sumRangeR_append_jse, sumRangeR_succ, sumRangeR_zero, EReal.zero_add]
    have hb0 : binomProb a b 0 0 = 1 := by
      unfold binomProb; simp only [binomNat_zero_right, ofNat_one, Nat.sub_zero]
      change 1 * 1 * 1 = 1; rw [EReal.one_mul, EReal.one_mul]
    have htail0 : sumRangeR (n - 1) (fun i => binomProb a b 0 (1 + i)) = 0 := by
      rw [sumRangeR_congr (g := fun _ => 0) (fun i _ => binomProb_zero_of_gt (by omega))]
      exact sumRangeR_zero_fn_jse _
    rw [hb0, htail0, EReal.add_zero]
  | succ K ih =>
    rw [sumRangeR_succ (K + 1) (negBinProb a b n)]
    have hbin_step : sumRangeR n (binomProb a b (K + 1)) + negBinProb a b n (K + 1) =
        sumRangeR n (binomProb a b K) := by
      have hn1 : n = (n - 1) + 1 := by omega
      have h0 : binomProb a b (K + 1) 0 = (ofNat a / ofNat b) * binomProb a b K 0 := by
        unfold binomProb; simp only [binomNat_zero_right, ofNat_one, Nat.sub_zero]
        change 1 * 1 * ((ofNat a / ofNat b) ^ K * (ofNat a / ofNat b)) = (ofNat a / ofNat b) * (1 * 1 * (ofNat a / ofNat b) ^ K)
        grind
      have htail : sumRangeR (n - 1) (fun i => binomProb a b (K + 1) (i + 1)) =
          (ofNat a / ofNat b) * sumRangeR (n - 1) (fun i => binomProb a b K (i + 1)) +
          (ofNat (b - a) / ofNat b) * sumRangeR (n - 1) (binomProb a b K) := by
        rw [← sumRangeR_mul_left, ← sumRangeR_mul_left, ← sumRangeR_add]
        apply sumRangeR_congr; intro i hi
        by_cases hiK : i ≤ K
        · exact binomProb_succ_succ hiK
        · rw [binomProb_zero_of_gt (by omega : K + 1 < i + 1), binomProb_zero_of_gt (by omega : K < i + 1),
              binomProb_zero_of_gt (by omega : K < i), EReal.mul_zero, EReal.mul_zero, EReal.add_zero]
      have hlast : negBinProb a b n (K + 1) = (ofNat (b - a) / ofNat b) * binomProb a b K (n - 1) := by
        unfold negBinProb binomProb
        by_cases hle : n ≤ K + 1
        · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hle, hn⟩)]
          have h1 : K + 1 - 1 = K := by omega
          have h2 : K + 1 - n = K - (n - 1) := by omega
          have h3 : (ofNat (b - a) / ofNat b) ^ n = (ofNat (b - a) / ofNat b) ^ (n - 1) * (ofNat (b - a) / ofNat b) := by
            conv => lhs; rw [hn1]
            rfl
          rw [h1, h2, h3]; grind
        · rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
              binomNat_zero_of_lt (by omega : K < n - 1), ofNat_zero, EReal.zero_mul, EReal.zero_mul, EReal.mul_zero]
      conv => lhs; arg 1; arg 1; rw [hn1]
      rw [sumRangeR_shift1_jse (n - 1), h0, htail, hlast]
      have hA : (ofNat a / ofNat b) * binomProb a b K 0 +
          (ofNat a / ofNat b) * sumRangeR (n - 1) (fun i => binomProb a b K (i + 1)) =
          (ofNat a / ofNat b) * sumRangeR n (binomProb a b K) := by
        rw [← EReal.mul_add]; congr 1; conv => rhs; arg 1; rw [hn1]
        exact (sumRangeR_shift1_jse (n - 1) (binomProb a b K)).symm
      have hB : (ofNat (b - a) / ofNat b) * sumRangeR (n - 1) (binomProb a b K) +
          (ofNat (b - a) / ofNat b) * binomProb a b K (n - 1) =
          (ofNat (b - a) / ofNat b) * sumRangeR n (binomProb a b K) := by
        rw [← EReal.mul_add]; congr 1; conv => rhs; arg 1; rw [hn1]
        exact (sumRangeR_succ (n - 1) (binomProb a b K)).symm
      have hcomb : (ofNat a / ofNat b) * sumRangeR n (binomProb a b K) +
          (ofNat (b - a) / ofNat b) * sumRangeR n (binomProb a b K) =
          sumRangeR n (binomProb a b K) := by
        rw [← EReal.add_mul, h1mt, EReal.one_mul]
      grind
    grind

/-- Exact finite Binomial mean `∑_{i ≤ K} i * binomProb a b K i = K * ((b - a) / b)`. -/
theorem binomProb_mean {a b : Nat} (hab : a < b) (K : Nat) :
    sumRangeR (K + 1) (fun i => ofNat i * binomProb a b K i) =
      ofNat K * (ofNat (b - a) / ofNat b) := by
  cases K with
  | zero =>
    rw [sumRangeR_succ, sumRangeR_zero, EReal.zero_add, ofNat_zero, EReal.zero_mul, EReal.zero_mul]
  | succ K =>
    rw [sumRangeR_shift1_jse (K + 1), ofNat_zero, EReal.zero_mul, EReal.zero_add]
    have hcongr : sumRangeR (K + 1) (fun i => ofNat (i + 1) * binomProb a b (K + 1) (i + 1)) =
        ofNat (K + 1) * (ofNat (b - a) / ofNat b) * sumRangeR (K + 1) (binomProb a b K) := by
      rw [← sumRangeR_mul_left]
      apply sumRangeR_congr; intro i hi
      unfold binomProb
      have hbm := congrArg ofNat (binomNat_mul_succ K i)
      rw [ofNat_mul, ofNat_mul] at hbm
      have hpow : (ofNat (b - a) / ofNat b) ^ (i + 1) = (ofNat (b - a) / ofNat b) ^ i * (ofNat (b - a) / ofNat b) := rfl
      rw [hpow, show K + 1 - (i + 1) = K - i by omega]; grind
    rw [hcongr, binomProb_sum_one hab K, EReal.mul_one]

/-- Exact finite Binomial falling second moment `∑_{i ≤ K} i * (i - 1) * binomProb a b K i = K * (K - 1) * p^2`. -/
theorem binomProb_falling_sq {a b : Nat} (hab : a < b) (K : Nat) :
    sumRangeR (K + 1) (fun i => ofNat i * ofNat (i - 1) * binomProb a b K i) =
      ofNat K * ofNat (K - 1) * ((ofNat (b - a) / ofNat b) * (ofNat (b - a) / ofNat b)) := by
  cases K with
  | zero =>
    rw [sumRangeR_succ, sumRangeR_zero, EReal.zero_add, ofNat_zero, EReal.zero_mul, EReal.zero_mul, EReal.zero_mul]
  | succ K =>
    cases K with
    | zero =>
      rw [sumRangeR_succ, sumRangeR_succ, sumRangeR_zero, EReal.zero_add]
      simp only [Nat.sub_self, ofNat_zero, EReal.zero_mul, EReal.mul_zero, EReal.zero_add]
    | succ K =>
      rw [sumRangeR_shift1_jse (K + 2), ofNat_zero, EReal.zero_mul, EReal.zero_mul, EReal.zero_add,
          sumRangeR_shift1_jse (K + 1)]
      simp only [Nat.sub_self, ofNat_zero, EReal.mul_zero, EReal.zero_mul, EReal.zero_add]
      have hcongr : sumRangeR (K + 1) (fun i => ofNat (i + 2) * ofNat (i + 2 - 1) * binomProb a b (K + 2) (i + 2)) =
          ofNat (K + 2) * ofNat (K + 1) * ((ofNat (b - a) / ofNat b) * (ofNat (b - a) / ofNat b)) *
            sumRangeR (K + 1) (binomProb a b K) := by
        rw [← sumRangeR_mul_left]
        apply sumRangeR_congr; intro i hi
        unfold binomProb
        have h1 := congrArg ofNat (binomNat_mul_succ (K + 1) (i + 1))
        have h2 := congrArg ofNat (binomNat_mul_succ K i)
        rw [ofNat_mul, ofNat_mul] at h1 h2
        have hsub1 : i + 2 - 1 = i + 1 := by omega
        have hsub2 : K + 2 - (i + 2) = K - i := by omega
        have hpow : (ofNat (b - a) / ofNat b) ^ (i + 2) =
            (ofNat (b - a) / ofNat b) ^ i * ((ofNat (b - a) / ofNat b) * (ofNat (b - a) / ofNat b)) := by
          change ((ofNat (b - a) / ofNat b) ^ i * (ofNat (b - a) / ofNat b)) * (ofNat (b - a) / ofNat b) = _
          grind
        rw [hsub1, hsub2, hpow]
        have hcomb : ofNat (i + 2) * ofNat (i + 1) * ofNat (binomNat (K + 2) (i + 2)) =
            ofNat (K + 2) * ofNat (K + 1) * ofNat (binomNat K i) := by
          calc ofNat (i + 2) * ofNat (i + 1) * ofNat (binomNat (K + 2) (i + 2))
              = ofNat (i + 1) * (ofNat (i + 2) * ofNat (binomNat (K + 2) (i + 2))) := by grind
            _ = ofNat (i + 1) * (ofNat (K + 2) * ofNat (binomNat (K + 1) (i + 1))) := by rw [h1]
            _ = ofNat (K + 2) * (ofNat (i + 1) * ofNat (binomNat (K + 1) (i + 1))) := by grind
            _ = ofNat (K + 2) * (ofNat (K + 1) * ofNat (binomNat K i)) := by rw [h2]
            _ = ofNat (K + 2) * ofNat (K + 1) * ofNat (binomNat K i) := by grind
        grind
      rw [hcongr, binomProb_sum_one hab K, EReal.mul_one, show K + 2 - 1 = K + 1 by omega]

/-- Exact finite Binomial variance bound `∑_{i ≤ K} (i - K * p)^2 * binomProb a b K i ≤ K * p`. -/
theorem binomProb_variance_le {a b : Nat} (hab : a < b) (K : Nat) :
    let p := ofNat (b - a) / ofNat b
    sumRangeR (K + 1) (fun i => (ofNat i - ofNat K * p) * (ofNat i - ofNat K * p) * binomProb a b K i) ≤
      ofNat K * p := by
  intro p
  have hp_nn : 0 ≤ p := div_nonneg (ofNat_nonneg _) (ofNat_nonneg _)
  have h1 := binomProb_sum_one hab K
  have h2 := binomProb_mean hab K
  have h3 := binomProb_falling_sq hab K
  have hexp : sumRangeR (K + 1) (fun i => (ofNat i - ofNat K * p) * (ofNat i - ofNat K * p) * binomProb a b K i) =
      sumRangeR (K + 1) (fun i => ofNat i * ofNat (i - 1) * binomProb a b K i) +
      (1 - 2 * ofNat K * p) * sumRangeR (K + 1) (fun i => ofNat i * binomProb a b K i) +
      (ofNat K * p) * (ofNat K * p) * sumRangeR (K + 1) (binomProb a b K) := by
    rw [← sumRangeR_mul_left, ← sumRangeR_mul_left, ← sumRangeR_add, ← sumRangeR_add]
    apply sumRangeR_congr; intro i _
    have hi_eq : ofNat i * ofNat i = ofNat i * ofNat (i - 1) + ofNat i := by
      cases i with
      | zero => simp [ofNat_zero]; grind
      | succ i =>
        rw [show i + 1 - 1 = i by omega, ofNat_add i 1, ofNat_one]; grind
    grind
  rw [hexp, h1, h2, h3]
  have hK_eq : ofNat K * ofNat (K - 1) + ofNat K = ofNat K * ofNat K := by
    cases K with
    | zero => simp [ofNat_zero]; grind
    | succ K => rw [show K + 1 - 1 = K by omega, ofNat_add K 1, ofNat_one]; grind
  have hKp2_nn : 0 ≤ ofNat K * (p * p) := mul_nonneg (ofNat_nonneg K) (mul_nonneg hp_nn hp_nn)
  have hsimpl : ofNat K * ofNat (K - 1) * (p * p) + (1 - 2 * ofNat K * p) * (ofNat K * p) +
        ofNat K * p * (ofNat K * p) * 1 =
      ofNat K * p - ofNat K * (p * p) := by
    grind
  rw [hsimpl]; grind

/-- **Finite Zero-Limit Chebyshev Lower Bound on Negative-Binomial Mode (`negBinProb_mode_lower_bound`)**:
    For ALL `0 < a < b` and ALL `n ≥ 1`, letting `K := (8 * n * b) / (b - a) + 1`:
      `1 / (2 * ofNat K) ≤ negBinProb a b n (negBinMode a b n)`! -/
theorem negBinProb_mode_lower_bound {a b n : Nat} (hab : a < b) (hn : 1 ≤ n) :
    1 / (2 * ofNat ((8 * n * b) / (b - a) + 1)) ≤ negBinProb a b n (negBinMode a b n) := by
  let K := (8 * n * b) / (b - a) + 1
  let p := ofNat (b - a) / ofNat b
  have hb_pos : (0 : EReal) < ofNat b := ofNat_pos (by omega)
  have hba_pos : (0 : EReal) < ofNat (b - a) := ofNat_pos (by omega)
  have hp_pos : 0 < p := div_pos hba_pos hb_pos
  have hK_ba : 8 * n * b < K * (b - a) := by
    dsimp only [K]
    have hdm := Nat.div_add_mod (8 * n * b) (b - a)
    have hmod := Nat.mod_lt (8 * n * b) (by omega : 0 < b - a)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm ((8 * n * b) / (b - a)) (b - a)]; omega
  have hKp_gt : 8 * ofNat n < ofNat K * p := by
    have hR := ofNat_lt_iff.mpr hK_ba
    rw [ofNat_mul, ofNat_mul, ofNat_mul] at hR
    have hbc := mul_inv_cancel (ne_of_lt hb_pos).symm
    have hm := mul_lt_mul_of_pos_right hR (inv_pos hb_pos)
    have h8e : ofNat 8 = (8 : EReal) := rfl
    rw [h8e] at hm; dsimp only [p]; simp only [div_eq_mul_inv]; grind
  have hKp_pos : 0 < ofNat K * p := lt_trans (mul_pos (ofNat_pos (by decide : 0 < 8)) (ofNat_pos (by omega))) hKp_gt
  have hK_ge_n : n ≤ K := by
    have h1 : 8 * n * (b - a) ≤ 8 * n * b := Nat.mul_le_mul_left (8 * n) (by omega)
    have h2 : 8 * n ≤ (8 * n * b) / (b - a) := (Nat.le_div_iff_mul_le (by omega)).mpr h1
    dsimp only [K]; omega
  -- Chebyshev: `((K*p)/2)^2 * ∑_{i < n} Bin(K, i) ≤ Var(X) ≤ K*p`!
  have hcheb : (ofNat K * p / 2) * (ofNat K * p / 2) * sumRangeR n (binomProb a b K) ≤ ofNat K * p := by
    refine le_trans ?_ (binomProb_variance_le hab K)
    rw [← sumRangeR_mul_left]
    refine le_trans ?_ (sumRangeR_mono_jse (a := n) (b := K + 1) (by omega)
      (fun i _ => mul_nonneg (sq_nonneg _) (binomProb_nonneg a b K i)))
    apply sumRangeR_le; intro i hi
    have hi_le : ofNat i ≤ ofNat n := ofNat_le_iff.mpr (by omega)
    have h2p : (0 : EReal) < 2 := ofNat_pos (by decide : 0 < 2)
    have hc2 := mul_inv_cancel (ne_of_lt h2p).symm
    have hdiff : ofNat K * p / 2 ≤ ofNat K * p - ofNat i := by
      have h2le : ofNat K * p ≤ 2 * (ofNat K * p - ofNat i) := by
        have hnn : (0 : EReal) ≤ ofNat n := ofNat_nonneg n
        grind
      have hm := mul_le_mul_of_nonneg_right h2le (le_of_lt (inv_pos h2p))
      rw [div_eq_mul_inv (ofNat K * p) 2]; grind
    have hsq := mul_le_mul hdiff hdiff (div_nonneg (le_of_lt hKp_pos) (le_of_lt h2p))
      (le_trans (div_nonneg (le_of_lt hKp_pos) (le_of_lt h2p)) hdiff)
    have hneg_sq : (ofNat K * p - ofNat i) * (ofNat K * p - ofNat i) =
        (ofNat i - ofNat K * p) * (ofNat i - ofNat K * p) := by grind
    rw [hneg_sq] at hsq
    exact mul_le_mul_of_nonneg_right hsq (binomProb_nonneg a b K i)
  have htail_le : sumRangeR n (binomProb a b K) ≤ 1 / 2 := by
    have hKp_ge8 : (8 : EReal) ≤ ofNat K * p := by
      have hn1 : (1 : EReal) ≤ ofNat n := ofNat_le_iff.mpr hn
      grind
    have h2p : (0 : EReal) < 2 := ofNat_pos (by decide : 0 < 2)
    have hc2 := mul_inv_cancel (ne_of_lt h2p).symm
    have h4c := mul_inv_cancel (ne_of_lt hKp_pos).symm
    have hmul : (2 * (ofNat K * p)) * sumRangeR n (binomProb a b K) ≤ ofNat K * p := by
      have hge2 : 2 * (ofNat K * p) ≤ (ofNat K * p / 2) * (ofNat K * p / 2) := by
        have hm := mul_le_mul_of_nonneg_right hKp_ge8 (le_of_lt hKp_pos)
        have hm2 := mul_le_mul_of_nonneg_right hm (mul_nonneg (le_of_lt (inv_pos h2p)) (le_of_lt (inv_pos h2p)))
        rw [div_eq_mul_inv (ofNat K * p) 2]; grind
      exact le_trans (mul_le_mul_of_nonneg_right hge2 (sumRangeR_nonneg fun _ _ => binomProb_nonneg _ _ _ _)) hcheb
    have hfin := mul_le_mul_of_nonneg_left hmul (le_of_lt (inv_pos (mul_pos h2p hKp_pos)))
    rw [inv_mul_rev] at hfin; simp only [div_eq_mul_inv]; grind
  -- Combine with `negBinProb_add_binom_tail_eq_one` and `negBinProb_le_mode`!
  have hid := negBinProb_add_binom_tail_eq_one hab hn K
  have hnb_ge : (1 : EReal) / 2 ≤ sumRangeR (K + 1) (negBinProb a b n) := by
    have h2p : (0 : EReal) < 2 := ofNat_pos (by decide : 0 < 2)
    have hc2 := mul_inv_cancel (ne_of_lt h2p).symm
    simp only [div_eq_mul_inv] at htail_le ⊢; grind
  have hnb_le : sumRangeR (K + 1) (negBinProb a b n) ≤ ofNat K * negBinProb a b n (negBinMode a b n) := by
    rw [sumRangeR_shift1_jse K]
    have h0 : negBinProb a b n 0 = 0 := by
      unfold negBinProb; rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    rw [h0, EReal.zero_add, ← sumRangeR_const K]
    exact sumRangeR_le fun i _ => negBinProb_le_mode hab hn (i + 1)
  have hcomb := le_trans hnb_ge hnb_le
  have hKpos : (0 : EReal) < ofNat K := ofNat_pos (by dsimp only [K]; omega)
  have h2p : (0 : EReal) < 2 := ofNat_pos (by decide : 0 < 2)
  have hcK := mul_inv_cancel (ne_of_lt hKpos).symm
  have hc2 := mul_inv_cancel (ne_of_lt h2p).symm
  have hfin := mul_le_mul_of_nonneg_left hcomb (le_of_lt (inv_pos hKpos))
  simp only [div_eq_mul_inv, inv_mul_rev] at hfin ⊢; grind

/-- **Saddle-Point Mode Lower Bound (`negBinProb_saddle_lower_bound`)**:
    For ALL `2 ≤ n < r`: `1 / (32 * ofNat r) ≤ negBinProb (r - n) (r - 1) n r`! -/
theorem negBinProb_saddle_lower_bound {n r : Nat} (hn : 2 ≤ n) (hnr : n < r) :
    1 / (32 * ofNat r) ≤ negBinProb (r - n) (r - 1) n r := by
  have hba : (r - 1) - (r - n) = n - 1 := by omega
  have hlb := negBinProb_mode_lower_bound (a := r - n) (b := r - 1) (n := n) (by omega) (by omega)
  rw [negBinMode_at_r hn hnr, hba] at hlb
  have hK_le : (8 * n * (r - 1)) / (n - 1) + 1 ≤ 16 * r := by
    have h1 : 8 * n * (r - 1) ≤ (16 * r - 1) * (n - 1) := by
      have hn2 : n ≤ 2 * (n - 1) := by omega
      have hmul := Nat.mul_le_mul_right (r - 1) (Nat.mul_le_mul_left 8 hn2)
      have hre : 8 * (2 * (n - 1)) * (r - 1) = 16 * (r - 1) * (n - 1) := by grind
      rw [hre] at hmul
      have h2 : 16 * (r - 1) ≤ 16 * r - 1 := by omega
      exact Nat.le_trans hmul (Nat.mul_le_mul_right (n - 1) h2)
    have hdiv : (8 * n * (r - 1)) / (n - 1) ≤ 16 * r - 1 :=
      (Nat.div_le_iff_le_mul_add_pred (by omega)).mpr (by rw [Nat.mul_comm (n - 1)]; exact Nat.le_trans h1 (Nat.le_add_right _ _))
    omega
  refine le_trans ?_ hlb
  have hK_R : 2 * ofNat ((8 * n * (r - 1)) / (n - 1) + 1) ≤ 32 * ofNat r := by
    have hR := ofNat_le_iff.mpr (Nat.mul_le_mul_left 2 hK_le)
    have h2e : ofNat 2 = (2 : EReal) := rfl
    have h16e : ofNat 16 = (16 : EReal) := rfl
    rw [ofNat_mul, ofNat_mul, ofNat_mul, h2e, h16e] at hR; grind
  have h1pos : (0 : EReal) < 2 * ofNat ((8 * n * (r - 1)) / (n - 1) + 1) :=
    mul_pos (ofNat_pos (by decide : 0 < 2)) (ofNat_pos (Nat.succ_pos _))
  have h2pos : (0 : EReal) < 32 * ofNat r := mul_pos (ofNat_pos (by decide : 0 < 32)) (ofNat_pos (by omega))
  have hc1 := mul_inv_cancel (ne_of_lt h1pos).symm
  have hc2 := mul_inv_cancel (ne_of_lt h2pos).symm
  have hm := mul_le_mul_of_nonneg_right hK_R (le_of_lt (mul_pos (inv_pos h1pos) (inv_pos h2pos)))
  simp only [div_eq_mul_inv]; grind

/-! ### Part 2: Unconditional Saddle-Point Fixed-Shift `L²` Energy & 3-Adic Frostman Bounds -/

/-- Exact normalized fixed-shift Syracuse distribution on `ℤ/3^nℤ` for total shift `r ≥ n ≥ 1`. -/
noncomputable def fixedShiftProb (n r s : Nat) : EReal :=
  ofNat (fixedShiftCount n r s) / ofNat (binomNat (r - 1) (n - 1))

/-- Exact normalized fixed-shift `L²` energy `3^n * ∑_{s < 3^n} ν_{n,r}(s)^2`. -/
noncomputable def fixedShiftE2 (n r : Nat) : EReal :=
  ofNat (3 ^ n) * sumRangeR (3 ^ n) (fun s => fixedShiftProb n r s * fixedShiftProb n r s)

theorem fixedShiftProb_nonneg (n r s : Nat) : 0 ≤ fixedShiftProb n r s :=
  div_nonneg (ofNat_nonneg _) (ofNat_nonneg _)

theorem fixedShiftProb_sum_one {n r : Nat} (hn : 1 ≤ n) (hnr : n ≤ r) :
    sumRangeR (3 ^ n) (fixedShiftProb n r) = 1 := by
  unfold fixedShiftProb
  rw [sumRangeR_congr (fun s _ => div_eq_mul_inv _ _), sumRangeR_mul_right,
      sumRangeR_ofNat_jse, sumRange_fixedShiftCount hn (by omega)]
  exact mul_inv_cancel (ne_of_lt (ofNat_pos (binomNat_pos_of_le (by omega)))).symm

/-- Exact finite partial sum of `syrProbTilted a b n` over excess shifts `j < K` (`r = n + j`). -/
noncomputable def syrTiltedPartial (a b n K s : Nat) : EReal :=
  sumRangeR K (fun j =>
    (ofNat (b - a) / ofNat b) ^ n * (ofNat a / ofNat b) ^ j * ofNat (fixedShiftCount n (n + j) s))

theorem syrTiltedPartial_nonneg (a b n K s : Nat) : 0 ≤ syrTiltedPartial a b n K s :=
  sumRangeR_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (pow_nonneg_jse (div_nonneg (ofNat_nonneg _) (ofNat_nonneg _)) n)
      (pow_nonneg_jse (div_nonneg (ofNat_nonneg _) (ofNat_nonneg _)) j)) (ofNat_nonneg _)


/-- Exact total mass of `syrTiltedPartial a b n K` equals `∑_{j < K} negBinProb a b n (n + j)`! -/
theorem sumRangeR_syrTiltedPartial {a b n : Nat} (hn : 1 ≤ n) (K : Nat) :
    sumRangeR (3 ^ n) (syrTiltedPartial a b n K) =
      sumRangeR K (fun j => negBinProb a b n (n + j)) := by
  unfold syrTiltedPartial
  rw [sumRangeR_swap_jse]
  apply sumRangeR_congr; intro j _
  rw [sumRangeR_mul_left, sumRangeR_ofNat_jse, sumRange_fixedShiftCount hn (by omega)]
  unfold negBinProb
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by omega, hn⟩), show n + j - n = j by omega]
  grind


/-! ### Part 3: Exact Zero-Square-Root Microcanonical-to-Canonical Ensemble Equivalence -/

/-- Exact mod-`3^m` marginal of the microcanonical fixed-shift distribution `fixedShiftProb n r`. -/
noncomputable def fixedShiftMarginal (n m r s0 : Nat) : EReal :=
  sumRangeR (3 ^ (n - m)) (fun j => fixedShiftProb n r (s0 + j * 3 ^ m))

theorem fixedShiftMarginal_nonneg (n m r s0 : Nat) : 0 ≤ fixedShiftMarginal n m r s0 :=
  sumRangeR_nonneg fun _ _ => fixedShiftProb_nonneg _ _ _

theorem fixedShiftMarginal_sum_one {n m r : Nat} (hm : m ≤ n) (hn : 1 ≤ n) (hnr : n ≤ r) :
    sumRangeR (3 ^ m) (fixedShiftMarginal n m r) = 1 := by
  unfold fixedShiftMarginal
  have h3pow : 3 ^ n = 3 ^ (n - m) * 3 ^ m := by
    rw [← Nat.pow_add, show n - m + m = n by omega]
  have hdecomp : ∀ A B (F : Nat → EReal),
      sumRangeR (A * B) F = sumRangeR B (fun s0 => sumRangeR A (fun j => F (s0 + j * B))) := by
    intro A B F; induction A with
    | zero => simp only [Nat.zero_mul, sumRangeR_zero]; symm; exact sumRangeR_zero_fn_jse B
    | succ A ih =>
      rw [Nat.succ_mul, sumRangeR_append_jse (A * B) B, ih]
      have hstep : sumRangeR B (fun s0 => sumRangeR (A + 1) (fun j => F (s0 + j * B))) =
          sumRangeR B (fun s0 => sumRangeR A (fun j => F (s0 + j * B))) + sumRangeR B (fun s0 => F (s0 + A * B)) := by
        rw [← sumRangeR_add]; exact sumRangeR_congr fun s0 _ => sumRangeR_succ A _
      rw [hstep]; congr 1; exact sumRangeR_congr fun s0 _ => by rw [Nat.add_comm]
  rw [← hdecomp (3 ^ (n - m)) (3 ^ m) (fixedShiftProb n r), ← h3pow]
  exact fixedShiftProb_sum_one hn hnr

/-- Helper: multiplying by `2` mod `3^n` bijects the `3^(n - m)` fiber `{s0 + j * 3^m}` onto `{((2*s0)%3^m) + j' * 3^m}`. -/
private theorem sumRange_fiber_mul2_bij (n m s0 : Nat) (hmn : m ≤ n) (f : Nat → Nat) :
    sumRange (3 ^ (n - m)) (fun j => f ((2 * (s0 + j * 3 ^ m)) % 3 ^ n)) =
      sumRange (3 ^ (n - m)) (fun j => f ((2 * s0) % 3 ^ m + j * 3 ^ m)) := by
  let A := 3 ^ (n - m)
  let B := 3 ^ m
  have hA_pos : 0 < A := pow3_pos_jse (n - m)
  have hB_pos : 0 < B := pow3_pos_jse m
  have h3n : 3 ^ n = B * A := by dsimp only [A, B]; rw [← Nat.pow_add, show m + (n - m) = n by omega]
  have hA_odd : A % 2 = 1 := by
    dsimp only [A]; induction (n - m) with
    | zero => decide
    | succ k ih => rw [Nat.pow_succ]; omega
  let q0 := (2 * s0) / B
  let r0 := (2 * s0) % B
  have hdecomp : ∀ j, (2 * (s0 + j * B)) % (B * A) = r0 + ((q0 + 2 * j) % A) * B := by
    intro j
    have hdm := Nat.div_add_mod (2 * s0) B
    have h1 : 2 * (s0 + j * B) = r0 + (q0 + 2 * j) * B := by
      dsimp only [q0, r0]; rw [Nat.mul_add, Nat.add_mul, ← Nat.mul_assoc 2 j B]; rw [Nat.mul_comm B] at hdm; omega
    have hdmA := Nat.div_add_mod (q0 + 2 * j) A
    have h2 : r0 + (q0 + 2 * j) * B = (r0 + ((q0 + 2 * j) % A) * B) + ((q0 + 2 * j) / A) * (B * A) := by
      have hm := congrArg (· * B) hdmA.symm
      conv at hm => rhs; rw [Nat.add_mul, Nat.mul_comm A ((q0 + 2 * j) / A), Nat.mul_assoc ((q0 + 2 * j) / A) A B, Nat.mul_comm A B]
      omega
    have hlt : r0 + ((q0 + 2 * j) % A) * B < B * A := by
      have hr0 : r0 < B := Nat.mod_lt _ hB_pos
      have hqlt : (q0 + 2 * j) % A < A := Nat.mod_lt _ hA_pos
      have hle : ((q0 + 2 * j) % A + 1) * B ≤ A * B := Nat.mul_le_mul_right B (by omega)
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm A B] at hle; omega
    rw [h1, h2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  have hcon : sumRange A (fun j => f ((2 * (s0 + j * B)) % 3 ^ n)) =
      sumRange A (fun j => f (r0 + ((q0 + 2 * j) % A) * B)) :=
    sumRange_congr_jse fun j _ => by rw [h3n, hdecomp j]
  rw [hcon]
  let inv2 := (A + 1) / 2
  have h2inv : (2 * inv2) % A = 1 % A := by
    have : 2 * inv2 = A + 1 := by dsimp only [inv2]; omega
    rw [this, Nat.add_mod_left]
  refine sumRange_bij_jse A (fun j => (q0 + 2 * j) % A) (fun u => (inv2 * (u + A - q0 % A)) % A)
    (fun u => f (r0 + u * B))
    (fun _ _ => Nat.mod_lt _ hA_pos) (fun _ _ => Nat.mod_lt _ hA_pos) ?_ ?_
  · intro j hj
    have hq_lt : q0 % A < A := Nat.mod_lt _ hA_pos
    have hsub : ((q0 + 2 * j) % A + A - q0 % A) % A = (2 * j) % A := by
      have hadd : (q0 + 2 * j) % A = (q0 % A + (2 * j) % A) % A := Nat.add_mod _ _ _
      have h2j_lt : (2 * j) % A < A := Nat.mod_lt _ hA_pos
      by_cases hle : q0 % A + (2 * j) % A < A
      · rw [hadd, Nat.mod_eq_of_lt hle, show q0 % A + (2 * j) % A + A - q0 % A = (2 * j) % A + A by omega,
            Nat.add_mod_right, Nat.mod_mod]
      · have hwrap : (q0 % A + (2 * j) % A) % A = q0 % A + (2 * j) % A - A := by
          conv => lhs; rw [show q0 % A + (2 * j) % A = (q0 % A + (2 * j) % A - A) + A by omega]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hadd, hwrap, show q0 % A + (2 * j) % A - A + A - q0 % A = (2 * j) % A by omega, Nat.mod_mod]
    rw [Nat.mul_mod inv2, hsub, ← Nat.mul_mod inv2 (2 * j), ← Nat.mul_assoc, Nat.mul_comm inv2 2,
        Nat.mul_mod (2 * inv2), h2inv, ← Nat.mul_mod 1, Nat.one_mul, Nat.mod_eq_of_lt hj]
  · intro u hu
    have hq_lt : q0 % A < A := Nat.mod_lt _ hA_pos
    rw [Nat.add_mod q0, Nat.mul_mod 2, Nat.mod_mod, ← Nat.mul_mod 2, ← Nat.mul_assoc 2 inv2,
        Nat.mul_mod (2 * inv2), h2inv, ← Nat.mul_mod 1, Nat.one_mul]
    have h1 : (q0 % A + (u + A - q0 % A) % A) % A = (q0 % A + (u + A - q0 % A)) % A := by
      conv => rhs; rw [Nat.add_mod (q0 % A)]
      rw [Nat.mod_mod]
    rw [h1, show q0 % A + (u + A - q0 % A) = u + A by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hu]

/-- **HEADLINE THEOREM 4 — Exact Negative-Hypergeometric Marginal Identity (`sumRange_fixedShiftCount_marginal`)**:
    For EVERY `m < n`, EVERY `r : Nat`, and EVERY `s0 < 3^m`:
    - For `m = 0` (`s0 = 0`, `1 ≤ n ≤ r`): `∑_{j < 3^n} fixedShiftCount n r j = C(r - 1, n - 1)`.
    - For `1 ≤ m < n`:
      `∑_{j < 3^(n - m)} fixedShiftCount n r (s0 + j * 3^m) =
        ∑_{k < r + 1 - (n - m)} C(r - k - 1, n - m - 1) * fixedShiftCount m k s0`! -/
theorem sumRange_fixedShiftCount_marginal (m d : Nat) (hd : 1 ≤ d) :
    ∀ r s0 : Nat, s0 < 3 ^ m →
      sumRange (3 ^ d) (fun j => fixedShiftCount (m + d) r (s0 + j * 3 ^ m)) =
        sumRange (r + 1 - d) (fun k => binomNat (r - k - 1) (d - 1) * fixedShiftCount m k s0) := by
  induction m with
  | zero =>
    intro r s0 hs0
    have hs0_eq : s0 = 0 := by omega
    subst hs0_eq
    simp only [Nat.zero_add, Nat.pow_zero, Nat.mul_one]
    by_cases hdr : d ≤ r
    · rw [sumRange_fixedShiftCount hd (by omega)]
      have hpos : 1 ≤ r + 1 - d := by omega
      rw [show r + 1 - d = (r - d) + 1 by omega, sumRange_shift1_jse (r - d)]
      have h0 : fixedShiftCount 0 0 0 = 1 := rfl
      have htail : sumRange (r - d) (fun i => binomNat (r - (i + 1) - 1) (d - 1) * fixedShiftCount 0 (i + 1) 0) = 0 := by
        rw [sumRange_congr_jse (g := fun _ => 0) (fun i _ => by
          have hz : fixedShiftCount 0 (i + 1) 0 = 0 := rfl
          rw [hz, Nat.mul_zero])]
        exact sumRange_zero_jse _
      rw [Nat.sub_zero, h0, Nat.mul_one, htail, Nat.add_zero]
    · have h0L : sumRange (3 ^ d) (fixedShiftCount d r) = 0 := by
        rw [sumRange_congr_jse (g := fun _ => 0) (fun j _ => fixedShiftCount_zero_of_lt (by omega) j)]
        exact sumRange_zero_jse _
      rw [h0L, show r + 1 - d = 0 by omega]; rfl
  | succ m ihm =>
    intro r
    induction r with
    | zero =>
      intro s0 _
      have h0L : sumRange (3 ^ d) (fun j => fixedShiftCount (m + 1 + d) 0 (s0 + j * 3 ^ (m + 1))) = 0 := by
        rw [sumRange_congr_jse (g := fun _ => 0) (fun j _ => fixedShiftCount_zero_of_lt (by omega) _)]
        exact sumRange_zero_jse _
      rw [h0L]
      rw [sumRange_congr_jse (g := fun _ => 0) (fun k hk => by
        have hk0 : k = 0 := by omega
        subst hk0; rw [fixedShiftCount_zero_of_lt (by omega : 0 < m + 1) s0, Nat.mul_zero])]
      exact (sumRange_zero_jse _).symm
    | succ r ihr =>
      intro s0 hs0
      let M := 3 ^ (m + 1)
      let u := (2 * s0) % M
      have hu_lt : u < M := Nat.mod_lt _ (pow3_pos_jse (m + 1))
      have hu3_lt : u / 3 < 3 ^ m := by
        have h3 : M = 3 * 3 ^ m := by dsimp only [M]; rw [Nat.pow_succ, Nat.mul_comm]
        omega
      have h3dvd : ∀ j, ((2 * (s0 + j * M)) % 3 ^ (m + 1 + d)) % 3 = u % 3 := fun j => by
        have h1 : 3 ∣ 3 ^ (m + 1 + d) := ⟨3 ^ (m + d), by rw [show m + 1 + d = (m + d) + 1 by omega, Nat.pow_succ, Nat.mul_comm]⟩
        have h2 : 3 ∣ M := ⟨3 ^ m, by dsimp only [M]; rw [Nat.pow_succ, Nat.mul_comm]⟩
        rw [Nat.mod_mod_of_dvd _ h1]; dsimp only [u]; rw [Nat.mod_mod_of_dvd _ h2]
        have hM3 : M = 3 ^ m * 3 := Nat.pow_succ 3 m
        rw [Nat.mul_add, hM3, ← Nat.mul_assoc j, ← Nat.mul_assoc 2, Nat.add_mul_mod_self_right]
      -- Expand LHS via `fixedShiftCount_succ`!
      have hLHS_split : sumRange (3 ^ d) (fun j => fixedShiftCount (m + 1 + d) (r + 1) (s0 + j * M)) =
          sumRange (3 ^ d) (fun j => fixedShiftCount (m + 1 + d) r ((2 * (s0 + j * M)) % 3 ^ (m + 1 + d))) +
          if u % 3 = 1 then
            sumRange (3 ^ d) (fun j => fixedShiftCount (m + d) r (((2 * (s0 + j * M)) % 3 ^ (m + 1 + d)) / 3))
          else 0 := by
        have hstep : ∀ j, j < 3 ^ d →
            fixedShiftCount (m + 1 + d) (r + 1) (s0 + j * M) =
            fixedShiftCount (m + 1 + d) r ((2 * (s0 + j * M)) % 3 ^ (m + 1 + d)) +
            if u % 3 = 1 then fixedShiftCount (m + d) r (((2 * (s0 + j * M)) % 3 ^ (m + 1 + d)) / 3) else 0 := fun j _ => by
          have heq := fixedShiftCount_succ (m + d) r (s0 + j * M)
          rw [show m + d + 1 = m + 1 + d by omega] at heq
          rw [heq, h3dvd j]
        rw [sumRange_congr_jse hstep, sumRange_add_fn_jse]
        congr 1
        by_cases hc : u % 3 = 1
        · simp only [hc, ↓reduceIte]
        · simp only [hc, ↓reduceIte, sumRange_zero_jse]
      -- Apply fiber bijection to BOTH halves!
      have hterm1 : sumRange (3 ^ d) (fun j => fixedShiftCount (m + 1 + d) r ((2 * (s0 + j * M)) % 3 ^ (m + 1 + d))) =
          sumRange (3 ^ d) (fun j => fixedShiftCount (m + 1 + d) r (u + j * M)) := by
        have hbij := sumRange_fiber_mul2_bij (m + 1 + d) (m + 1) s0 (by omega) (fixedShiftCount (m + 1 + d) r)
        rwa [show m + 1 + d - (m + 1) = d by omega] at hbij
      have hterm2 : sumRange (3 ^ d) (fun j => fixedShiftCount (m + d) r (((2 * (s0 + j * M)) % 3 ^ (m + 1 + d)) / 3)) =
          sumRange (3 ^ d) (fun j => fixedShiftCount (m + d) r (u / 3 + j * 3 ^ m)) := by
        have hbij := sumRange_fiber_mul2_bij (m + 1 + d) (m + 1) s0 (by omega) (fun x => fixedShiftCount (m + d) r (x / 3))
        rw [show m + 1 + d - (m + 1) = d by omega] at hbij
        rw [hbij]
        apply sumRange_congr_jse; intro j _
        congr 1
        change (u + j * M) / 3 = u / 3 + j * 3 ^ m
        have hM3 : M = 3 ^ m * 3 := Nat.pow_succ 3 m
        rw [hM3, ← Nat.mul_assoc j, Nat.mul_comm (j * 3 ^ m) 3, Nat.add_mul_div_left _ _ (by decide : 0 < 3)]
      rw [hLHS_split, hterm1, ihr u hu_lt]
      -- Now match RHS by shifting `k = k' + 1` and applying `fixedShiftCount_succ`!
      by_cases hdr : d ≤ r + 1
      · have hRHS_shift : sumRange (r + 1 + 1 - d) (fun k => binomNat (r + 1 - k - 1) (d - 1) * fixedShiftCount (m + 1) k s0) =
            sumRange (r + 1 - d) (fun k => binomNat (r - k - 1) (d - 1) * fixedShiftCount (m + 1) (k + 1) s0) := by
          rw [show r + 1 + 1 - d = (r + 1 - d) + 1 by omega, sumRange_shift1_jse (r + 1 - d),
              fixedShiftCount_zero_of_lt (by omega : 0 < m + 1) s0, Nat.mul_zero, Nat.zero_add]
          apply sumRange_congr_jse; intro k _
          rw [show r + 1 - (k + 1) - 1 = r - k - 1 by omega]
        rw [hRHS_shift]
        have hRHS_split : sumRange (r + 1 - d) (fun k => binomNat (r - k - 1) (d - 1) * fixedShiftCount (m + 1) (k + 1) s0) =
            sumRange (r + 1 - d) (fun k => binomNat (r - k - 1) (d - 1) * fixedShiftCount (m + 1) k u) +
            if u % 3 = 1 then
              sumRange (r + 1 - d) (fun k => binomNat (r - k - 1) (d - 1) * fixedShiftCount m k (u / 3))
            else 0 := by
          have hstep : ∀ k, k < r + 1 - d →
              binomNat (r - k - 1) (d - 1) * fixedShiftCount (m + 1) (k + 1) s0 =
              binomNat (r - k - 1) (d - 1) * fixedShiftCount (m + 1) k u +
              if u % 3 = 1 then binomNat (r - k - 1) (d - 1) * fixedShiftCount m k (u / 3) else 0 := fun k _ => by
            rw [fixedShiftCount_succ m k s0]
            by_cases hc : u % 3 = 1
            · dsimp only [u, M] at hc ⊢; simp only [hc, ↓reduceIte, Nat.mul_add]
            · dsimp only [u, M] at hc ⊢; simp only [hc, ↓reduceIte, Nat.add_zero]
          rw [sumRange_congr_jse hstep, sumRange_add_fn_jse]
          congr 1
          by_cases hc : u % 3 = 1
          · simp only [hc, ↓reduceIte]
          · simp only [hc, ↓reduceIte, sumRange_zero_jse]
        rw [hRHS_split]; congr 1
        by_cases hc : u % 3 = 1
        · simp only [hc, ↓reduceIte, hterm2, ihm r (u / 3) hu3_lt]
        · simp only [hc, ↓reduceIte]
      · -- `r + 1 < d`, so `r + 1 - d = 0` and `r + 2 - d = 0`!
        rw [show r + 1 - d = 0 by omega, show r + 1 + 1 - d = 0 by omega]
        simp only [sumRange, Nat.zero_add]
        by_cases hc : u % 3 = 1
        · simp only [hc, ↓reduceIte, hterm2, ihm r (u / 3) hu3_lt, show r + 1 - d = 0 by omega]; rfl
        · simp only [hc, ↓reduceIte]


/-! ### Part 4: Exact Periodic Deterministic Fixed-Shift Counting & Joint Quantitative Equidistribution -/

/-- Pure-core zero-log polynomial-vs-exponential domination:
    for EVERY `m : Nat` and `δ > 0`, `∃ M > 0, ∀ k, (ofNat (k + 1))^m ≤ M * (1 + δ)^k`. -/
private theorem poly_le_exp_jse (m : Nat) :
    ∀ δ : EReal, 0 < δ → ∃ M : EReal, 0 < M ∧ ∀ k : Nat, (ofNat (k + 1)) ^ m ≤ M * (1 + δ) ^ k := by
  induction m with
  | zero =>
    intro δ hδ
    refine ⟨1, zero_lt_one, fun k => ?_⟩
    change (1 : EReal) ≤ 1 * (1 + δ) ^ k; rw [EReal.one_mul]
    have := pow_le_pow_jse (le_of_lt zero_lt_one) (by grind : (1 : EReal) ≤ 1 + δ) k
    rwa [one_pow_jse] at this
  | succ m ih =>
    intro δ hδ
    have h3p : (0 : EReal) < 3 := ofNat_pos (by decide : 0 < 3)
    have hc3 := mul_inv_cancel (ne_of_lt h3p).symm
    have hex_u : ∃ u : EReal, 0 < u ∧ u ≤ 1 ∧ 3 * u ≤ δ := by
      rcases le_total δ 1 with hle | hge
      · refine ⟨δ / 3, div_pos hδ h3p, ?_, ?_⟩
        · have hm := mul_le_mul_of_nonneg_right (by grind : δ ≤ 3) (le_of_lt (inv_pos h3p))
          rw [div_eq_mul_inv]; grind
        · rw [div_eq_mul_inv]; grind
      · refine ⟨1 / 3, div_pos zero_lt_one h3p, ?_, ?_⟩
        · have hm := mul_le_mul_of_nonneg_right (by grind : (1 : EReal) ≤ 3) (le_of_lt (inv_pos h3p))
          rw [div_eq_mul_inv]; grind
        · rw [div_eq_mul_inv]; grind
    obtain ⟨u, hu_pos, hu_le1, h3u⟩ := hex_u
    have hu2_le : (1 + u) * (1 + u) ≤ 1 + δ := by
      have huu : u * u ≤ u := by
        have := mul_le_mul_of_nonneg_left hu_le1 (le_of_lt hu_pos); rwa [EReal.mul_one] at this
      grind
    obtain ⟨M, hM_pos, hM_bd⟩ := ih u hu_pos
    have hlin : ∀ k : Nat, ofNat (k + 1) ≤ (1 + inv u) * (1 + u) ^ k := by
      intro k
      have hbern : 1 + ofNat k * u ≤ (1 + u) ^ k := by
        induction k with
        | zero => simp only [ofNat_zero, EReal.zero_mul, EReal.add_zero]; exact le_refl 1
        | succ k ihk =>
          change 1 + ofNat (k + 1) * u ≤ (1 + u) ^ k * (1 + u)
          have h1 := mul_le_mul_of_nonneg_right ihk (by grind : (0 : EReal) ≤ 1 + u)
          have hku : 0 ≤ ofNat k * u * u := mul_nonneg (mul_nonneg (ofNat_nonneg k) (le_of_lt hu_pos)) (le_of_lt hu_pos)
          rw [ofNat_add k 1, ofNat_one]; grind
      have hcu := mul_inv_cancel (ne_of_lt hu_pos).symm
      have h1 : ofNat (k + 1) = 1 + ofNat k := by rw [ofNat_add k 1, ofNat_one]; grind
      have h2 : (1 + ofNat k) ≤ (1 + inv u) * (1 + ofNat k * u) := by
        have hk0 : (0 : EReal) ≤ ofNat k := ofNat_nonneg k
        have hi0 : (0 : EReal) ≤ inv u := le_of_lt (inv_pos hu_pos)
        have hku_nn : (0 : EReal) ≤ ofNat k * u := mul_nonneg hk0 (le_of_lt hu_pos)
        have hexp : (1 + inv u) * (1 + ofNat k * u) = (1 + ofNat k) + (inv u + ofNat k * u) := by grind
        rw [hexp]; grind
      rw [h1]
      exact le_trans h2 (mul_le_mul_of_nonneg_left hbern (by have := inv_pos hu_pos; have := zero_lt_one; grind))
    have h1u : (0 : EReal) < 1 + inv u := by have := inv_pos hu_pos; have := zero_lt_one; grind
    have h1u_nn : (0 : EReal) ≤ 1 + u := by grind
    refine ⟨(1 + inv u) * M, mul_pos h1u hM_pos, fun k => ?_⟩
    change (ofNat (k + 1)) ^ m * ofNat (k + 1) ≤ _
    have h1 := mul_le_mul (hM_bd k) (hlin k) (ofNat_nonneg _)
      (mul_nonneg (le_of_lt hM_pos) (pow_nonneg_jse h1u_nn k))
    have h2 : (1 + u) ^ k * (1 + u) ^ k ≤ (1 + δ) ^ k := by
      rw [← mul_pow_jse]
      exact pow_le_pow_jse (mul_nonneg h1u_nn h1u_nn) hu2_le k
    have h3 := mul_le_mul_of_nonneg_left h2 (le_of_lt (mul_pos h1u hM_pos))
    refine le_trans h1 ?_
    have hre : (M * (1 + u) ^ k) * ((1 + inv u) * (1 + u) ^ k) =
        (1 + inv u) * M * ((1 + u) ^ k * (1 + u) ^ k) := by grind
    rw [hre]; exact h3

/-- Elementary telescoping harmonic-square bound `∑_{j < N} 1 / (j + 1)^2 ≤ 2`. -/
private theorem sumRangeR_inv_sq_le_two (N : Nat) :
    sumRangeR N (fun j => (1 : EReal) / (ofNat (j + 1) * ofNat (j + 1))) ≤ 2 := by
  cases N with
  | zero => rw [sumRangeR_zero]; exact ofNat_nonneg 2
  | succ k =>
    have haux : ∀ k : Nat, sumRangeR (k + 1) (fun j => (1 : EReal) / (ofNat (j + 1) * ofNat (j + 1))) ≤
        2 - 1 / ofNat (k + 1) := by
      intro k; induction k with
      | zero =>
        rw [sumRangeR_succ, sumRangeR_zero, EReal.zero_add, ofNat_one]
        have hc := mul_inv_cancel (ne_of_lt zero_lt_one).symm
        rw [EReal.mul_one, div_eq_mul_inv]; grind
      | succ k ih =>
        rw [sumRangeR_succ]
        have h1p : (0 : EReal) < ofNat (k + 1) := ofNat_pos (Nat.succ_pos k)
        have h2p : (0 : EReal) < ofNat (k + 2) := ofNat_pos (Nat.succ_pos (k + 1))
        have hc1 := mul_inv_cancel (ne_of_lt h1p).symm
        have hc2 := mul_inv_cancel (ne_of_lt h2p).symm
        have hle : (1 : EReal) / (ofNat (k + 2) * ofNat (k + 2)) ≤ 1 / ofNat (k + 1) - 1 / ofNat (k + 2) := by
          have hdiff : ofNat (k + 2) - ofNat (k + 1) = 1 := by rw [ofNat_add (k + 1) 1, ofNat_one]; grind
          have hfac : (1 : EReal) / ofNat (k + 1) - 1 / ofNat (k + 2) = 1 / (ofNat (k + 1) * ofNat (k + 2)) := by
            simp only [div_eq_mul_inv, inv_mul_rev]; grind
          rw [hfac]
          have h12 : ofNat (k + 1) * ofNat (k + 2) ≤ ofNat (k + 2) * ofNat (k + 2) :=
            mul_le_mul_of_nonneg_right (ofNat_le_iff.mpr (by omega)) (le_of_lt h2p)
          have hm := mul_le_mul_of_nonneg_right h12 (le_of_lt (mul_pos (inv_pos (mul_pos h1p h2p)) (inv_pos (mul_pos h2p h2p))))
          have hc12 := mul_inv_cancel (ne_of_lt (mul_pos h1p h2p)).symm
          have hc22 := mul_inv_cancel (ne_of_lt (mul_pos h2p h2p)).symm
          simp only [div_eq_mul_inv]; grind
        have hsum := EReal.add_le_add ih hle
        rw [show k + 1 + 1 = k + 2 by omega]; grind
    refine le_trans (haux k) ?_
    have hnn : 0 ≤ (1 : EReal) / ofNat (k + 1) := div_nonneg (le_of_lt zero_lt_one) (ofNat_nonneg _)
    grind

/-- Exact generic Archimedean $L^2$ discrepancy bound from ANY quantitative Archimedean Fourier decay! -/
theorem l2Discrepancy_of_archimedean_fourier_decay {q p : Nat} {C : EReal}
    (hq : 1 ≤ q) (hC : 0 < C) :
    ∃ C' : EReal, 0 < C' ∧ ∀ (m : Nat), 1 ≤ m → ∀ (prob : Nat → EReal),
      (∀ i, i < 3 ^ m → 0 ≤ prob i) → sumRangeR (3 ^ m) prob = 1 →
      (∀ h, 1 ≤ h → v3 h < m → (normSq (dft (3 ^ m) prob h)) ^ q ≤ C / (ofNat (m - v3 h)) ^ p) →
      (l2Discrepancy (3 ^ m) prob) ^ q ≤ C' / (ofNat m) ^ p := by
  have h8p : (0 : EReal) < 8 := ofNat_pos (by decide : 0 < 8)
  obtain ⟨Mexp, hMexp_pos, hMexp⟩ := poly_le_exp_jse p 8 h8p
  have h2p : (0 : EReal) < 2 := ofNat_pos (by decide : 0 < 2)
  have h9p : (0 : EReal) < 9 := ofNat_pos (by decide : 0 < 9)
  let Btail : EReal := (2 : EReal) ^ p * Mexp
  have hBtail_pos : 0 < Btail := mul_pos (pow_pos_jse h2p p) hMexp_pos
  have htail_bd : ∀ m : Nat, 1 ≤ m → (1 / (9 : EReal) ^ (m / 2 + 1)) ^ q ≤ Btail / (ofNat m) ^ p := by
    intro m hm
    have h19_le1 : 1 / (9 : EReal) ^ (m / 2 + 1) ≤ 1 := by
      have h9ge1 : (1 : EReal) ≤ (9 : EReal) ^ (m / 2 + 1) := by
        have := pow_le_pow_jse (le_of_lt zero_lt_one) (by grind : (1 : EReal) ≤ 9) (m / 2 + 1)
        rwa [one_pow_jse] at this
      have hpos := pow_pos_jse h9p (m / 2 + 1)
      have hm1 := mul_le_mul_of_nonneg_right h9ge1 (le_of_lt (inv_pos hpos))
      rw [mul_inv_cancel (ne_of_lt hpos).symm] at hm1; rwa [div_eq_mul_inv]
    have hpowq : (1 / (9 : EReal) ^ (m / 2 + 1)) ^ q ≤ 1 / (9 : EReal) ^ (m / 2 + 1) := by
      cases q with
      | zero => omega
      | succ q' =>
        change (1 / (9 : EReal) ^ (m / 2 + 1)) ^ q' * (1 / (9 : EReal) ^ (m / 2 + 1)) ≤ _
        have hq1 : (1 / (9 : EReal) ^ (m / 2 + 1)) ^ q' ≤ 1 := by
          have := pow_le_pow_jse (div_nonneg (le_of_lt zero_lt_one) (le_of_lt (pow_pos_jse h9p (m / 2 + 1)))) h19_le1 q'
          rwa [one_pow_jse] at this
        have hm1 := mul_le_mul_of_nonneg_right hq1 (div_nonneg (le_of_lt zero_lt_one) (le_of_lt (pow_pos_jse h9p (m / 2 + 1))))
        rwa [EReal.one_mul] at hm1
    refine le_trans hpowq ?_
    have hm_le : ofNat m ≤ 2 * ofNat (m / 2 + 1) := by
      have hR := ofNat_le_iff.mpr (by omega : m ≤ 2 * (m / 2 + 1))
      have h2e : ofNat 2 = (2 : EReal) := rfl; rwa [ofNat_mul, h2e] at hR
    have hmp : (ofNat m) ^ p ≤ (2 : EReal) ^ p * (ofNat (m / 2 + 1)) ^ p := by
      have := pow_le_pow_jse (ofNat_nonneg m) hm_le p; rwa [mul_pow_jse] at this
    have hex := hMexp (m / 2)
    have h18 : (1 : EReal) + 8 = 9 := by grind
    rw [h18] at hex
    have h9le : (9 : EReal) ^ (m / 2) ≤ (9 : EReal) ^ (m / 2 + 1) := by
      change (9 : EReal) ^ (m / 2) ≤ (9 : EReal) ^ (m / 2) * 9
      have := mul_le_mul_of_nonneg_left (by grind : (1 : EReal) ≤ 9) (pow_nonneg_jse (le_of_lt h9p) (m / 2))
      rwa [EReal.mul_one] at this
    have hcomb : (ofNat m) ^ p ≤ Btail * (9 : EReal) ^ (m / 2 + 1) := by
      have h1 := le_trans hmp (mul_le_mul_of_nonneg_left hex (pow_nonneg_jse (le_of_lt h2p) p))
      have h2 := mul_le_mul_of_nonneg_left h9le (le_of_lt hBtail_pos)
      dsimp only [Btail] at h2 ⊢; grind
    have hmp_pos : (0 : EReal) < (ofNat m) ^ p := pow_pos_jse (ofNat_pos (by omega)) p
    have h9_pos : (0 : EReal) < (9 : EReal) ^ (m / 2 + 1) := pow_pos_jse h9p (m / 2 + 1)
    have hc1 := mul_inv_cancel (ne_of_lt hmp_pos).symm
    have hc2 := mul_inv_cancel (ne_of_lt h9_pos).symm
    have hmul := mul_le_mul_of_nonneg_right hcomb (le_of_lt (mul_pos (inv_pos hmp_pos) (inv_pos h9_pos)))
    simp only [div_eq_mul_inv]; grind
  let C' : EReal := (2 : EReal) ^ q * ((2 : EReal) ^ p * C + Btail)
  have hC'_inner : 0 < (2 : EReal) ^ p * C + Btail := by
    have := mul_pos (pow_pos_jse h2p p) hC; grind
  refine ⟨C', mul_pos (pow_pos_jse h2p q) hC'_inner, fun m hm prob hp_nn hsum1 hfourier => ?_⟩
  have hM2 : 2 ≤ 3 ^ m := by have := Nat.pow_le_pow_right (by decide : 0 < 3) hm; omega
  have hsob := discrete_sobolev_l2_discrepancy hM2 hsum1
  let H := 3 ^ m / 2
  have hH_pos : 1 ≤ H := by dsimp only [H]; omega
  -- Helper: `normSq (dft (3^m) prob h) ≤ 1` for ANY probability distribution!
  have hdft_le1 : ∀ h, normSq (dft (3 ^ m) prob h) ≤ 1 := fun h => by
    unfold dft
    have hcs := normSq_sumRangeC_scale_le (3 ^ m) prob (fun s => eChar (3 ^ m) (h * s)) hp_nn
    rw [hsum1, EReal.one_mul] at hcs
    have h1 : sumRangeR (3 ^ m) (fun s => prob s * normSq (eChar (3 ^ m) (h * s))) = 1 := by
      rw [sumRangeR_congr (fun s _ => by rw [eChar_normSq, EReal.mul_one]), hsum1]
    rwa [h1] at hcs
  -- Helper: `1 ≤ h ∧ h ≤ H → v3 h < m`!
  have hv3_lt : ∀ h, 1 ≤ h → h ≤ H → v3 h < m := fun h h1 hH => by
    obtain ⟨hdiv, _⟩ := mul_pow3_v3_free3 h1
    by_cases hge : m ≤ v3 h
    · have hpow : 3 ^ m ≤ 3 ^ v3 h := Nat.pow_le_pow_right (by decide) hge
      have hf1 : 1 ≤ free3 h := by
        by_cases hf0 : free3 h = 0
        · rw [hf0, Nat.mul_zero] at hdiv; omega
        · omega
      have h3m_le : 3 ^ m ≤ h := by
        have := Nat.mul_le_mul hpow hf1; rw [Nat.mul_one, hdiv] at this; exact this
      dsimp only [H] at hH; omega
    · omega
  -- Split `sumRangeR H` into `low (v3 (j+1) ≤ m/2)` and `high (v3 (j+1) > m/2)`!
  let lowF : Nat → EReal := fun j =>
    if v3 (j + 1) ≤ m / 2 then normSq (dft (3 ^ m) prob (j + 1)) else 0
  have hlow_max : ∃ j0, j0 < H ∧ ∀ j, j < H → lowF j ≤ lowF j0 := by
    have hex : ∀ N, 1 ≤ N → ∃ j0, j0 < N ∧ ∀ j, j < N → lowF j ≤ lowF j0 := by
      intro N hN; induction N with
      | zero => omega
      | succ N ih =>
        by_cases hN0 : N = 0
        · subst hN0; exact ⟨0, by omega, fun j hj => by rw [show j = 0 by omega]; exact le_refl _⟩
        · obtain ⟨j0, hj0, hmax⟩ := ih (by omega)
          rcases le_total (lowF j0) (lowF N) with hle | hge
          · refine ⟨N, by omega, fun j hj => ?_⟩
            by_cases he : j = N
            · rw [he]; exact le_refl _
            · exact le_trans (hmax j (by omega)) hle
          · refine ⟨j0, by omega, fun j hj => ?_⟩
            by_cases he : j = N
            · rw [he]; exact hge
            · exact hmax j (by omega)
    exact hex H hH_pos
  obtain ⟨j0, hj0, hlow_bd⟩ := hlow_max
  let Mlow := lowF j0
  have hMlow_nn : 0 ≤ Mlow := by
    dsimp only [Mlow, lowF]
    split
    · exact normSq_nonneg _
    · exact le_refl 0
  have hMlow_pow : Mlow ^ q ≤ (2 : EReal) ^ p * C / (ofNat m) ^ p := by
    dsimp only [Mlow, lowF]
    by_cases hv : v3 (j0 + 1) ≤ m / 2
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hv)]
      have hfd := hfourier (j0 + 1) (by omega) (hv3_lt (j0 + 1) (by omega) (by omega))
      refine le_trans hfd ?_
      have hm_le : ofNat m ≤ 2 * ofNat (m - v3 (j0 + 1)) := by
        have hR := ofNat_le_iff.mpr (by omega : m ≤ 2 * (m - v3 (j0 + 1)))
        have h2e : ofNat 2 = (2 : EReal) := rfl; rwa [ofNat_mul, h2e] at hR
      have hmp := pow_le_pow_jse (ofNat_nonneg m) hm_le p
      rw [mul_pow_jse] at hmp
      have hp1 : (0 : EReal) < (ofNat m) ^ p := pow_pos_jse (ofNat_pos (by omega)) p
      have hp2 : (0 : EReal) < (ofNat (m - v3 (j0 + 1))) ^ p := pow_pos_jse (ofNat_pos (by omega)) p
      have hc1 := mul_inv_cancel (ne_of_lt hp1).symm
      have hc2 := mul_inv_cancel (ne_of_lt hp2).symm
      have hmul := mul_le_mul_of_nonneg_right hmp (le_of_lt (mul_pos hC (mul_pos (inv_pos hp1) (inv_pos hp2))))
      simp only [div_eq_mul_inv]; grind
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hv)]
      cases q with
      | zero => omega
      | succ q' =>
        change (0 : EReal) ^ q' * 0 ≤ _
        rw [EReal.mul_zero]
        exact div_nonneg (mul_nonneg (pow_nonneg_jse (le_of_lt h2p) p) (le_of_lt hC)) (pow_nonneg_jse (ofNat_nonneg m) p)
  -- Bound the high-valuation sum `∑_{v3(j+1) > m/2} 1 / (j + 1)^2 ≤ 2 / 9^(m/2 + 1)`!
  let D := 3 ^ (m / 2 + 1)
  have hD_pos : 0 < D := pow3_pos_jse (m / 2 + 1)
  have hhigh_le : sumRangeR H (fun j => if v3 (j + 1) ≤ m / 2 then (0 : EReal) else
        normSq (dft (3 ^ m) prob (j + 1)) / (ofNat (j + 1) * ofNat (j + 1))) ≤
      2 / (9 : EReal) ^ (m / 2 + 1) := by
    have hpt1 : sumRangeR H (fun j => if v3 (j + 1) ≤ m / 2 then (0 : EReal) else
          normSq (dft (3 ^ m) prob (j + 1)) / (ofNat (j + 1) * ofNat (j + 1))) ≤
        sumRangeR H (fun j => if (j + 1) % D = 0 then (1 : EReal) / (ofNat (j + 1) * ofNat (j + 1)) else 0) := by
      apply sumRangeR_le; intro j hj
      by_cases hv : v3 (j + 1) ≤ m / 2
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hv)]
        split
        · exact div_nonneg (le_of_lt zero_lt_one) (sq_nonneg _)
        · exact le_refl 0
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hv)]
        have hdvd : (j + 1) % D = 0 := by
          obtain ⟨hdiv, _⟩ := mul_pow3_v3_free3 (by omega : 1 ≤ j + 1)
          have hpow : D ∣ 3 ^ v3 (j + 1) := ⟨3 ^ (v3 (j + 1) - (m / 2 + 1)), by
            dsimp only [D]; rw [← Nat.pow_add, show m / 2 + 1 + (v3 (j + 1) - (m / 2 + 1)) = v3 (j + 1) by omega]⟩
          obtain ⟨qD, hqD⟩ := hpow
          have hmul : j + 1 = D * (qD * free3 (j + 1)) := by
            conv => lhs; rw [← hdiv, hqD, Nat.mul_assoc]
          rw [hmul, Nat.mul_mod_right]
        rw [ite_eq_left_of_eq_true _ _ (eq_true hdvd)]
        exact mul_le_mul_of_nonneg_right (hdft_le1 (j + 1)) (le_of_lt (inv_pos (mul_pos (ofNat_pos (Nat.succ_pos j)) (ofNat_pos (Nat.succ_pos j)))))
    refine le_trans hpt1 ?_
    -- Reindex multiples of `D` inside `[1, H]` by `k = (j + 1) / D`!
    have hmult : ∀ N : Nat, sumRangeR N (fun j => if (j + 1) % D = 0 then (1 : EReal) / (ofNat (j + 1) * ofNat (j + 1)) else 0) ≤
        (1 / (ofNat D * ofNat D)) * sumRangeR (N / D) (fun k => (1 : EReal) / (ofNat (k + 1) * ofNat (k + 1))) := by
      intro N; induction N with
      | zero => rw [sumRangeR_zero, Nat.zero_div, sumRangeR_zero, EReal.mul_zero]; exact le_refl 0
      | succ N ih =>
        rw [sumRangeR_succ]
        by_cases hmod : (N + 1) % D = 0
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hmod)]
          have hq_succ : (N + 1) / D = N / D + 1 := by
            have hdm := Nat.div_add_mod (N + 1) D
            have h1 : N + 1 = D * ((N + 1) / D) := by omega
            have hpos_q : 1 ≤ (N + 1) / D := by
              by_cases h0 : (N + 1) / D = 0
              · rw [h0, Nat.mul_zero] at h1; omega
              · exact Nat.pos_of_ne_zero h0
            have h1_ge : D ≤ D * ((N + 1) / D) := Nat.le_mul_of_pos_right D hpos_q
            have h2 : N = D * ((N + 1) / D - 1) + (D - 1) := by
              rw [Nat.mul_sub_left_distrib, Nat.mul_one]; omega
            have hdivN : N / D = (N + 1) / D - 1 := by
              conv => lhs; rw [h2]
              rw [Nat.mul_add_div hD_pos, Nat.div_eq_of_lt (by omega : D - 1 < D), Nat.add_zero]
            omega
          rw [hq_succ, sumRangeR_succ, EReal.mul_add]
          apply EReal.add_le_add ih
          have hN1 : N + 1 = D * (N / D + 1) := by
            have hdm := Nat.div_add_mod (N + 1) D; rw [hq_succ] at hdm; omega
          have hN1R : ofNat (N + 1) = ofNat D * ofNat (N / D + 1) := by rw [hN1, ofNat_mul]
          rw [hN1R]
          have hDp : (0 : EReal) < ofNat D := ofNat_pos hD_pos
          have hqp : (0 : EReal) < ofNat (N / D + 1) := ofNat_pos (Nat.succ_pos _)
          simp only [div_eq_mul_inv, inv_mul_rev]; grind
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hmod), EReal.add_zero]
          have hle_q : N / D ≤ (N + 1) / D := Nat.div_le_div_right (by omega)
          refine le_trans ih (mul_le_mul_of_nonneg_left
            (sumRangeR_mono_jse hle_q fun k _ => div_nonneg (le_of_lt zero_lt_one) (sq_nonneg _))
            (div_nonneg (le_of_lt zero_lt_one) (sq_nonneg _)))
    refine le_trans (hmult H) ?_
    have hD2 : ofNat D * ofNat D = (9 : EReal) ^ (m / 2 + 1) := by
      dsimp only [D]; rw [← ofNat_mul, ← Nat.mul_pow, show (3 : Nat) * 3 = 9 by decide, ofNat_pow_jse]
      rfl
    rw [hD2]
    have hm1 := mul_le_mul_of_nonneg_left (sumRangeR_inv_sq_le_two (H / D))
      (div_nonneg (le_of_lt zero_lt_one) (le_of_lt (pow_pos_jse h9p (m / 2 + 1))))
    have hrew : (1 / (9 : EReal) ^ (m / 2 + 1)) * 2 = 2 / (9 : EReal) ^ (m / 2 + 1) := by
      simp only [div_eq_mul_inv]; grind
    rwa [hrew] at hm1
  -- Combine low + high via `discrete_sobolev_l2_discrepancy`!
  have hsum_split : sumRangeR H (fun j => normSq (dft (3 ^ m) prob (j + 1)) / (ofNat (j + 1) * ofNat (j + 1))) ≤
      2 * Mlow + 2 / (9 : EReal) ^ (m / 2 + 1) := by
    have heq : sumRangeR H (fun j => normSq (dft (3 ^ m) prob (j + 1)) / (ofNat (j + 1) * ofNat (j + 1))) =
        sumRangeR H (fun j => lowF j / (ofNat (j + 1) * ofNat (j + 1))) +
        sumRangeR H (fun j => if v3 (j + 1) ≤ m / 2 then (0 : EReal) else
          normSq (dft (3 ^ m) prob (j + 1)) / (ofNat (j + 1) * ofNat (j + 1))) := by
      rw [← sumRangeR_add]; apply sumRangeR_congr; intro j _
      dsimp only [lowF]
      by_cases hv : v3 (j + 1) ≤ m / 2
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hv), ite_eq_left_of_eq_true _ _ (eq_true hv), EReal.add_zero]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hv), ite_eq_right_of_eq_false _ _ (eq_false hv),
            div_eq_mul_inv (0 : EReal), EReal.zero_mul, EReal.zero_add]
    rw [heq]; apply EReal.add_le_add _ hhigh_le
    have hlow_sum : sumRangeR H (fun j => lowF j / (ofNat (j + 1) * ofNat (j + 1))) ≤
        Mlow * sumRangeR H (fun j => (1 : EReal) / (ofNat (j + 1) * ofNat (j + 1))) := by
      rw [← sumRangeR_mul_left]; apply sumRangeR_le; intro j hj
      have h1 := mul_le_mul_of_nonneg_right (hlow_bd j hj)
        (le_of_lt (inv_pos (mul_pos (ofNat_pos (Nat.succ_pos j)) (ofNat_pos (Nat.succ_pos j)))))
      rw [div_eq_mul_inv (lowF j), div_eq_mul_inv 1, EReal.one_mul]; exact h1
    refine le_trans hlow_sum ?_
    have hm1 := mul_le_mul_of_nonneg_left (sumRangeR_inv_sq_le_two H) hMlow_nn
    rwa [EReal.mul_comm Mlow 2] at hm1
  have hl2_le : l2Discrepancy (3 ^ m) prob ≤ Mlow + 1 / (9 : EReal) ^ (m / 2 + 1) := by
    have hsob' : l2Discrepancy (3 ^ m) prob ≤
        (1 / 2 : EReal) * sumRangeR H (fun j => normSq (dft (3 ^ m) prob (j + 1)) / (ofNat (j + 1) * ofNat (j + 1))) := by
      refine le_trans hsob ?_
      change (1 / 2 : EReal) * sumRangeR (H + 1) _ ≤ _
      rw [sumRangeR_shift1_jse H]
      simp only [↓reduceIte, EReal.zero_add]
      have hcon : sumRangeR H (fun i => if i + 1 = 0 then (0 : EReal) else
            normSq (dft (3 ^ m) prob (i + 1)) / (ofNat (i + 1) * ofNat (i + 1))) =
          sumRangeR H (fun j => normSq (dft (3 ^ m) prob (j + 1)) / (ofNat (j + 1) * ofNat (j + 1))) :=
        sumRangeR_congr fun i _ => by rw [ite_eq_right_of_eq_false _ _ (eq_false (Nat.succ_ne_zero i))]
      rw [hcon]; exact le_refl _
    refine le_trans hsob' ?_
    have hm1 := mul_le_mul_of_nonneg_left hsum_split (div_nonneg (le_of_lt zero_lt_one) (le_of_lt h2p))
    have hc2 := mul_inv_cancel (ne_of_lt h2p).symm
    have hrew : ((1 : EReal) / 2) * (2 * Mlow + 2 / (9 : EReal) ^ (m / 2 + 1)) =
        Mlow + 1 / (9 : EReal) ^ (m / 2 + 1) := by
      simp only [div_eq_mul_inv]; grind
    rwa [hrew] at hm1
  have hl2_nn : 0 ≤ l2Discrepancy (3 ^ m) prob := by
    unfold l2Discrepancy
    exact mul_nonneg (div_nonneg (le_of_lt zero_lt_one) (ofNat_nonneg _)) (sumRangeR_nonneg fun _ _ => sq_nonneg _)
  have hpq := le_trans (pow_le_pow_jse hl2_nn hl2_le q)
    (add_pow_le_jse hMlow_nn (div_nonneg (le_of_lt zero_lt_one) (le_of_lt (pow_pos_jse h9p (m / 2 + 1)))) q)
  refine le_trans hpq ?_
  have hadd := EReal.add_le_add hMlow_pow (htail_bd m hm)
  have hm2 := mul_le_mul_of_nonneg_left hadd (pow_nonneg_jse (le_of_lt h2p) q)
  have hR : (2 : EReal) ^ q * ((2 : EReal) ^ p * C / (ofNat m) ^ p + Btail / (ofNat m) ^ p) =
      C' / (ofNat m) ^ p := by
    dsimp only [C']; simp only [div_eq_mul_inv]; grind
  rwa [hR] at hm2

/-! #### Exact Period-`2^r` Deterministic Fixed-Shift Counting & Zero-Truncation Cesàro Error -/

/-- Exact count of odd indices `k < N` with `totalShift n (2 * k + 1) = r`. -/
def detShiftCount (n r N : Nat) : Nat :=
  sumRange N (fun k => if totalShift n (2 * k + 1) = r then 1 else 0)

/-- Exact count of odd indices `k < N` with `totalShift n (2 * k + 1) = r` and `iter S n (2 * k + 1) % 3^m = s0`. -/
def detJointCount (n m r s0 N : Nat) : Nat :=
  sumRange N (fun k =>
    if totalShift n (2 * k + 1) = r ∧ iter S n (2 * k + 1) % 3 ^ m = s0 then 1 else 0)

/-- Exact count of odd indices `k < N` with `totalShift n (2 * k + 1) = r` and `α ≤ iter S n (2 * k + 1) % 3^m < β`. -/
def detJointIntervalCount (n m r α β N : Nat) : Nat :=
  sumRange N (fun k =>
    if totalShift n (2 * k + 1) = r ∧ α ≤ iter S n (2 * k + 1) % 3 ^ m ∧ iter S n (2 * k + 1) % 3 ^ m < β
    then 1 else 0)

/-- Exact period-`2^r` block count of fixed-shift residue `iter S n (2*k+1) % 3^n = s`! -/
theorem block_detExactSyrCount {n r q s : Nat} (hs : s < 3 ^ n) :
    sumRange (2 ^ r) (fun j =>
      if totalShift n (2 * (q * 2 ^ r + j) + 1) = r ∧
          iter S n (2 * (q * 2 ^ r + j) + 1) % 3 ^ n = s then 1 else 0) =
      fixedShiftCount n r s := by
  rw [← exactSyrCount_eq_fixedShiftCount n r s hs]
  unfold exactSyrCount
  apply sumRange_congr_jse; intro j _
  let x := 2 * j + 1
  let x' := 2 * (q * 2 ^ r + j) + 1
  have hmod : x' % 2 ^ (r + 1) = x % 2 ^ (r + 1) := by
    dsimp only [x, x']
    have heq : 2 * (q * 2 ^ r + j) + 1 = (2 * j + 1) + 2 ^ (r + 1) * q := by
      rw [Nat.pow_succ]; grind
    rw [heq, Nat.add_mul_mod_self_left]
  by_cases h1 : totalShift n x = r ∧ iter S n x % 3 ^ n = s
  · obtain ⟨hts, hres⟩ := iter_S_totalShift_of_mod_pow2 (by omega) (by omega) hmod.symm (by omega : totalShift n x < r + 1)
    have h1' : totalShift n x' = r ∧ iter S n x' % 3 ^ n = s := ⟨by omega, by omega⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h1')]
  · have h1' : ¬ (totalShift n x' = r ∧ iter S n x' % 3 ^ n = s) := fun h => by
      obtain ⟨hts, hres⟩ := iter_S_totalShift_of_mod_pow2 (by omega) (by omega) hmod (by omega : totalShift n x' < r + 1)
      exact h1 ⟨by omega, by omega⟩
    rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h1')]

/-- Exact period-`2^r` block count of the total fixed-shift slice `totalShift n (2*k+1) = r`! -/
theorem block_detShiftCount_exact {n r : Nat} (hn : 1 ≤ n) (hnr : n ≤ r) (q : Nat) :
    sumRange (2 ^ r) (fun j => if totalShift n (2 * (q * 2 ^ r + j) + 1) = r then 1 else 0) =
      binomNat (r - 1) (n - 1) := by
  have hpart : sumRange (2 ^ r) (fun j => if totalShift n (2 * (q * 2 ^ r + j) + 1) = r then 1 else 0) =
      sumRange (2 ^ r) (fun j => sumRange (3 ^ n) (fun s =>
        if totalShift n (2 * (q * 2 ^ r + j) + 1) = r ∧ iter S n (2 * (q * 2 ^ r + j) + 1) % 3 ^ n = s
        then 1 else 0)) := by
    apply sumRange_congr_jse; intro j _
    by_cases ht : totalShift n (2 * (q * 2 ^ r + j) + 1) = r
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ht)]
      have hlt := Nat.mod_lt (iter S n (2 * (q * 2 ^ r + j) + 1)) (pow3_pos_jse n)
      have huniq : ∀ M v, v < M → sumRange M (fun s => if totalShift n (2 * (q * 2 ^ r + j) + 1) = r ∧ v = s then 1 else 0) = 1 := by
        intro M v hv; induction M with
        | zero => omega
        | succ M ih =>
          simp only [sumRange]
          by_cases hvm : v = M
          · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨ht, hvm⟩)]
            rw [sumRange_congr_jse (g := fun _ => 0) (fun s hs => by
              rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]), sumRange_zero_jse]
          · rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ih (by omega)]
      exact (huniq (3 ^ n) _ hlt).symm
    · rw [ite_eq_right_of_eq_false _ _ (eq_false ht)]
      rw [sumRange_congr_jse (g := fun _ => 0) (fun s _ => by
        rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => ht h.1))]), sumRange_zero_jse]
  rw [hpart, sumRange_swap_jse, sumRange_congr_jse (fun s hs => block_detExactSyrCount hs),
      sumRange_fixedShiftCount hn (by omega)]

/-- Exact period-`2^r` block joint count for `(totalShift n = r, iter S n % 3^m = s0)`! -/
theorem block_detJointCount_exact {n m r s0 : Nat} (hm : m ≤ n) (hs0 : s0 < 3 ^ m) (q : Nat) :
    sumRange (2 ^ r) (fun j =>
      if totalShift n (2 * (q * 2 ^ r + j) + 1) = r ∧
          iter S n (2 * (q * 2 ^ r + j) + 1) % 3 ^ m = s0 then 1 else 0) =
      sumRange (3 ^ (n - m)) (fun t => fixedShiftCount n r (s0 + t * 3 ^ m)) := by
  have h3pow : 3 ^ n = 3 ^ m * 3 ^ (n - m) := by rw [← Nat.pow_add, show m + (n - m) = n by omega]
  have hpart : sumRange (2 ^ r) (fun j =>
        if totalShift n (2 * (q * 2 ^ r + j) + 1) = r ∧
            iter S n (2 * (q * 2 ^ r + j) + 1) % 3 ^ m = s0 then 1 else 0) =
      sumRange (2 ^ r) (fun j => sumRange (3 ^ (n - m)) (fun t =>
        if totalShift n (2 * (q * 2 ^ r + j) + 1) = r ∧
            iter S n (2 * (q * 2 ^ r + j) + 1) % 3 ^ n = s0 + t * 3 ^ m then 1 else 0)) := by
    apply sumRange_congr_jse; intro j _
    let y := iter S n (2 * (q * 2 ^ r + j) + 1)
    have hmod_m : (y % 3 ^ n) % 3 ^ m = y % 3 ^ m := by rw [h3pow]; exact Nat.mod_mul_right_mod y _ _
    by_cases hc : totalShift n (2 * (q * 2 ^ r + j) + 1) = r ∧ y % 3 ^ m = s0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
      let t0 := (y % 3 ^ n) / 3 ^ m
      have ht0_lt : t0 < 3 ^ (n - m) := by
        have hlt : y % 3 ^ n < 3 ^ m * 3 ^ (n - m) := by rw [← h3pow]; exact Nat.mod_lt y (pow3_pos_jse n)
        exact Nat.div_lt_of_lt_mul hlt
      have hy_eq : y % 3 ^ n = s0 + t0 * 3 ^ m := by
        have hdm := Nat.div_add_mod (y % 3 ^ n) (3 ^ m)
        dsimp only [t0]; rw [hmod_m, hc.2, Nat.mul_comm (3 ^ m)] at hdm; omega
      have huniq : ∀ M, t0 < M → sumRange M (fun t =>
            if totalShift n (2 * (q * 2 ^ r + j) + 1) = r ∧ y % 3 ^ n = s0 + t * 3 ^ m then 1 else 0) = 1 := by
        intro M hM; induction M with
        | zero => exfalso; exact Nat.not_lt_zero _ hM
        | succ M ih =>
          simp only [sumRange]
          by_cases hte : t0 = M
          · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hc.1, by rw [hy_eq, hte]⟩)]
            rw [sumRange_congr_jse (g := fun _ => 0) (fun t ht => by
              have hne : ¬ (totalShift n (2 * (q * 2 ^ r + j) + 1) = r ∧ y % 3 ^ n = s0 + t * 3 ^ m) := fun h => by
                have heq : t0 * 3 ^ m = t * 3 ^ m := by omega
                have := Nat.eq_of_mul_eq_mul_right (pow3_pos_jse m) heq; omega
              rw [ite_eq_right_of_eq_false _ _ (eq_false hne)]), sumRange_zero_jse]
          · have hne : ¬ (totalShift n (2 * (q * 2 ^ r + j) + 1) = r ∧ y % 3 ^ n = s0 + M * 3 ^ m) := fun h => by
              have heq : t0 * 3 ^ m = M * 3 ^ m := by omega
              have := Nat.eq_of_mul_eq_mul_right (pow3_pos_jse m) heq; omega
            rw [ite_eq_right_of_eq_false _ _ (eq_false hne), ih (by omega)]
      exact (huniq (3 ^ (n - m)) ht0_lt).symm
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
      rw [sumRange_congr_jse (g := fun _ => 0) (fun t _ => by
        have hne : ¬ (totalShift n (2 * (q * 2 ^ r + j) + 1) = r ∧ y % 3 ^ n = s0 + t * 3 ^ m) := fun h => by
          have hm0 : y % 3 ^ m = s0 := by
            rw [← hmod_m, h.2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs0]
          exact hc ⟨h.1, hm0⟩
        rw [ite_eq_right_of_eq_false _ _ (eq_false hne)]), sumRange_zero_jse]
  rw [hpart, sumRange_swap_jse]
  apply sumRange_congr_jse; intro t ht
  have hlt : s0 + t * 3 ^ m < 3 ^ n := by
    rw [h3pow]
    have hle : (t + 1) * 3 ^ m ≤ 3 ^ (n - m) * 3 ^ m := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (3 ^ (n - m)) (3 ^ m)] at hle; omega
  exact block_detExactSyrCount hlt

/-- **Exact Zero-Truncation Periodic Deterministic Cesàro Error Bound (`det_fixedShift_cesaro_error_le`)**:
    For EVERY `1 ≤ m ≤ n ≤ r`, EVERY `N ≥ 2^r`, and EVERY observable `f : Nat → EReal` bounded by `B ≥ 0`
    on `[0, 3^m)`:
      `1 ≤ detShiftCount n r N` AND
      `((1 / ofNat (detShiftCount n r N)) * ∑_{k < N, totalShift n (2k+1) = r} f (iter S n (2k+1) % 3^m) -
         ∑_{s0 < 3^m} fixedShiftMarginal n m r s0 * f s0).abs ≤
       2 * B * ofNat (2 ^ r) / ofNat (detShiftCount n r N)`! -/
theorem det_fixedShift_cesaro_error_le {n m r N : Nat} (hm : m ≤ n) (hn : 1 ≤ n) (hnr : n ≤ r)
    (hN : 2 ^ r ≤ N) {f : Nat → EReal} {B : EReal} (hB : 0 ≤ B)
    (hfB : ∀ s0, s0 < 3 ^ m → (f s0).abs ≤ B) :
    (N / 2 ^ r) * binomNat (r - 1) (n - 1) ≤ detShiftCount n r N ∧
    ((1 / ofNat (detShiftCount n r N)) *
        sumRangeR N (fun k => if totalShift n (2 * k + 1) = r then f (iter S n (2 * k + 1) % 3 ^ m) else 0) -
        sumRangeR (3 ^ m) (fun s0 => fixedShiftMarginal n m r s0 * f s0)).abs ≤
      2 * B * ofNat (2 ^ r) / ofNat (detShiftCount n r N) := by
  let Q := N / 2 ^ r
  let rem := N % 2 ^ r
  have hQ_pos : 1 ≤ Q := Nat.div_pos hN (pow2_pos_jse r)
  have hQR : N = Q * 2 ^ r + rem := by
    have h := Nat.div_add_mod N (2 ^ r); dsimp only [Q, rem]; rw [Nat.mul_comm] at h; exact h.symm
  have hrem_lt : rem < 2 ^ r := Nat.mod_lt N (pow2_pos_jse r)
  let Cbin := binomNat (r - 1) (n - 1)
  have hCbin_pos : 0 < Cbin := binomNat_pos_of_le (by omega)
  let μ := sumRangeR (3 ^ m) (fun s0 => fixedShiftMarginal n m r s0 * f s0)
  have hμ_abs : μ.abs ≤ B := by
    dsimp only [μ]
    refine le_trans (sumRangeR_abs_le_jse (3 ^ m) _) ?_
    have h1 : sumRangeR (3 ^ m) (fun s0 => (fixedShiftMarginal n m r s0 * f s0).abs) ≤
        B * sumRangeR (3 ^ m) (fixedShiftMarginal n m r) := by
      rw [← sumRangeR_mul_left]; apply sumRangeR_le; intro s0 hs0
      rw [abs_mul, abs_of_nonneg (fixedShiftMarginal_nonneg _ _ _ _), EReal.mul_comm B]
      exact mul_le_mul_of_nonneg_left (hfB s0 hs0) (fixedShiftMarginal_nonneg _ _ _ _)
    rwa [fixedShiftMarginal_sum_one hm hn hnr, EReal.mul_one] at h1
  -- Exact count on `Q` full blocks = `Q * Cbin`!
  have hcnt_Q : ∀ q : Nat, detShiftCount n r (q * 2 ^ r) = q * Cbin := by
    intro q; induction q with
    | zero => simp [detShiftCount, sumRange]
    | succ q ih =>
      unfold detShiftCount at ih ⊢
      rw [Nat.succ_mul q (2 ^ r), sumRange_append_jse, ih, block_detShiftCount_exact hn hnr q, Nat.succ_mul]
  let remCnt := sumRange rem (fun i => if totalShift n (2 * (Q * 2 ^ r + i) + 1) = r then 1 else 0)
  have hcnt_split : detShiftCount n r N = Q * Cbin + remCnt := by
    unfold detShiftCount; conv => lhs; arg 1; rw [hQR]
    rw [sumRange_append_jse]; exact congrArg (· + remCnt) (hcnt_Q Q)
  have hcnt_ge : Q * Cbin ≤ detShiftCount n r N := by omega
  have hcnt_pos : 0 < detShiftCount n r N := by have := Nat.mul_pos hQ_pos hCbin_pos; omega
  have hremCnt_le : remCnt ≤ 2 ^ r := by
    have h1 : ∀ K (g : Nat → Nat), (∀ i, i < K → g i ≤ 1) → sumRange K g ≤ K := by
      intro K g hg; induction K with
      | zero => exact Nat.le_refl 0
      | succ K ih => simp only [sumRange]; have := ih (fun i hi => hg i (by omega)); have := hg K (by omega); omega
    exact Nat.le_trans (h1 rem _ fun i _ => by split <;> omega) (Nat.le_of_lt hrem_lt)
  refine ⟨hcnt_ge, ?_⟩
  -- Exact sum of `f` on EACH full block `[q * 2^r, (q + 1) * 2^r)` = `ofNat Cbin * μ`!
  have hblk_f : ∀ q : Nat,
      sumRangeR (2 ^ r) (fun j =>
        if totalShift n (2 * (q * 2 ^ r + j) + 1) = r then f (iter S n (2 * (q * 2 ^ r + j) + 1) % 3 ^ m) else 0) =
      ofNat Cbin * μ := by
    intro q
    have hby : sumRangeR (2 ^ r) (fun j =>
          if totalShift n (2 * (q * 2 ^ r + j) + 1) = r then f (iter S n (2 * (q * 2 ^ r + j) + 1) % 3 ^ m) else 0) =
        sumRangeR (2 ^ r) (fun j => sumRangeR (3 ^ m) (fun s0 =>
          (if totalShift n (2 * (q * 2 ^ r + j) + 1) = r ∧ iter S n (2 * (q * 2 ^ r + j) + 1) % 3 ^ m = s0
           then (1 : EReal) else 0) * f s0)) := by
      apply sumRangeR_congr; intro j _
      by_cases ht : totalShift n (2 * (q * 2 ^ r + j) + 1) = r
      · rw [ite_eq_left_of_eq_true _ _ (eq_true ht)]
        have hlt := Nat.mod_lt (iter S n (2 * (q * 2 ^ r + j) + 1)) (pow3_pos_jse m)
        have hpick : ∀ M v, v < M →
            sumRangeR M (fun s0 => (if totalShift n (2 * (q * 2 ^ r + j) + 1) = r ∧ v = s0 then (1 : EReal) else 0) * f s0) = f v := by
          intro M v hv; induction M with
          | zero => omega
          | succ M ih =>
            rw [sumRangeR_succ]
            by_cases hvm : v = M
            · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨ht, hvm⟩), EReal.one_mul, hvm]
              have hz : sumRangeR M (fun s0 => (if totalShift n (2 * (q * 2 ^ r + j) + 1) = r ∧ M = s0 then (1 : EReal) else 0) * f s0) = 0 := by
                rw [sumRangeR_congr (g := fun _ => 0) (fun s0 hs0 => by
                  rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), EReal.zero_mul])]
                exact sumRangeR_zero_fn_jse M
              rw [hz, EReal.zero_add]
            · rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), EReal.zero_mul, EReal.add_zero]
              exact ih (by omega)
        exact (hpick (3 ^ m) _ hlt).symm
      · rw [ite_eq_right_of_eq_false _ _ (eq_false ht)]
        rw [sumRangeR_congr (g := fun _ => 0) (fun s0 _ => by
          rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => ht h.1)), EReal.zero_mul]), sumRangeR_zero_fn_jse]
    rw [hby, sumRangeR_swap_jse]; dsimp only [μ]; rw [← sumRangeR_mul_left]
    apply sumRangeR_congr; intro s0 hs0
    have hpull : sumRangeR (2 ^ r) (fun j =>
          (if totalShift n (2 * (q * 2 ^ r + j) + 1) = r ∧ iter S n (2 * (q * 2 ^ r + j) + 1) % 3 ^ m = s0
           then (1 : EReal) else 0) * f s0) =
        ofNat (sumRange (2 ^ r) (fun j =>
          if totalShift n (2 * (q * 2 ^ r + j) + 1) = r ∧ iter S n (2 * (q * 2 ^ r + j) + 1) % 3 ^ m = s0
          then 1 else 0)) * f s0 := by
      rw [← sumRangeR_ofNat_jse, ← sumRangeR_mul_right]
      apply sumRangeR_congr; intro j _
      by_cases h : totalShift n (2 * (q * 2 ^ r + j) + 1) = r ∧ iter S n (2 * (q * 2 ^ r + j) + 1) % 3 ^ m = s0
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true h), ofNat_one]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false h), ofNat_zero]
    rw [hpull, block_detJointCount_exact hm hs0 q]
    have hCbin_Rpos : (0 : EReal) < ofNat Cbin := ofNat_pos hCbin_pos
    have hcan := mul_inv_cancel (ne_of_lt hCbin_Rpos).symm
    have hmar : ofNat Cbin * fixedShiftMarginal n m r s0 =
        ofNat (sumRange (3 ^ (n - m)) (fun t => fixedShiftCount n r (s0 + t * 3 ^ m))) := by
      unfold fixedShiftMarginal fixedShiftProb
      rw [← sumRangeR_ofNat_jse, sumRangeR_congr (fun t _ => div_eq_mul_inv _ _), sumRangeR_mul_right]
      dsimp only [Cbin]; grind
    rw [← hmar]; grind
  -- Sum over `Q` full blocks = `ofNat (Q * Cbin) * μ`!
  have hQ_f : ∀ q : Nat,
      sumRangeR (q * 2 ^ r) (fun k => if totalShift n (2 * k + 1) = r then f (iter S n (2 * k + 1) % 3 ^ m) else 0) =
      ofNat (q * Cbin) * μ := by
    intro q; induction q with
    | zero => simp [sumRangeR_zero, ofNat_zero, EReal.zero_mul]
    | succ q ih =>
      rw [Nat.succ_mul q (2 ^ r), sumRangeR_append_jse, ih, hblk_f q, Nat.succ_mul, ofNat_add, EReal.add_mul]
  -- Remainder `rem < 2^r` contributes at most `ofNat remCnt * B` to sum and `ofNat remCnt * B` to `remCnt * μ`!
  have hcntR_pos : (0 : EReal) < ofNat (detShiftCount n r N) := ofNat_pos hcnt_pos
  have hcan := mul_inv_cancel (ne_of_lt hcntR_pos).symm
  have hfac : (1 / ofNat (detShiftCount n r N)) *
        sumRangeR N (fun k => if totalShift n (2 * k + 1) = r then f (iter S n (2 * k + 1) % 3 ^ m) else 0) - μ =
      (1 / ofNat (detShiftCount n r N)) *
        (sumRangeR N (fun k => if totalShift n (2 * k + 1) = r then f (iter S n (2 * k + 1) % 3 ^ m) else 0) -
         ofNat (detShiftCount n r N) * μ) := by
    simp only [div_eq_mul_inv]; grind
  rw [hfac, abs_mul, abs_of_nonneg (div_nonneg (le_of_lt zero_lt_one) (le_of_lt hcntR_pos))]
  have hdiff_eq : sumRangeR N (fun k => if totalShift n (2 * k + 1) = r then f (iter S n (2 * k + 1) % 3 ^ m) else 0) -
        ofNat (detShiftCount n r N) * μ =
      sumRangeR rem (fun i => if totalShift n (2 * (Q * 2 ^ r + i) + 1) = r then f (iter S n (2 * (Q * 2 ^ r + i) + 1) % 3 ^ m) else 0) -
      ofNat remCnt * μ := by
    conv => lhs; arg 1; arg 1; rw [hQR]
    rw [sumRangeR_append_jse, hQ_f Q, hcnt_split, ofNat_add, EReal.add_mul]; grind
  rw [hdiff_eq]
  have hrem_bd : (sumRangeR rem (fun i => if totalShift n (2 * (Q * 2 ^ r + i) + 1) = r
        then f (iter S n (2 * (Q * 2 ^ r + i) + 1) % 3 ^ m) else 0) - ofNat remCnt * μ).abs ≤
      2 * B * ofNat (2 ^ r) := by
    have hsub_eq : sumRangeR rem (fun i => if totalShift n (2 * (Q * 2 ^ r + i) + 1) = r
          then f (iter S n (2 * (Q * 2 ^ r + i) + 1) % 3 ^ m) else 0) - ofNat remCnt * μ =
        sumRangeR rem (fun i => if totalShift n (2 * (Q * 2 ^ r + i) + 1) = r
          then f (iter S n (2 * (Q * 2 ^ r + i) + 1) % 3 ^ m) else 0) + (-(ofNat remCnt * μ)) := by grind
    rw [hsub_eq]
    have h1 : (sumRangeR rem (fun i => if totalShift n (2 * (Q * 2 ^ r + i) + 1) = r
          then f (iter S n (2 * (Q * 2 ^ r + i) + 1) % 3 ^ m) else 0)).abs ≤ ofNat remCnt * B := by
      refine le_trans (sumRangeR_abs_le_jse rem _) ?_
      have hpt : sumRangeR rem (fun i => (if totalShift n (2 * (Q * 2 ^ r + i) + 1) = r
            then f (iter S n (2 * (Q * 2 ^ r + i) + 1) % 3 ^ m) else 0).abs) ≤
          sumRangeR rem (fun i => ofNat (if totalShift n (2 * (Q * 2 ^ r + i) + 1) = r then 1 else 0) * B) := by
        apply sumRangeR_le; intro i _
        by_cases ht : totalShift n (2 * (Q * 2 ^ r + i) + 1) = r
        · rw [ite_eq_left_of_eq_true _ _ (eq_true ht), ite_eq_left_of_eq_true _ _ (eq_true ht), ofNat_one, EReal.one_mul]
          exact hfB _ (Nat.mod_lt _ (pow3_pos_jse m))
        · rw [ite_eq_right_of_eq_false _ _ (eq_false ht), ite_eq_right_of_eq_false _ _ (eq_false ht),
              abs_of_nonneg (le_refl 0), ofNat_zero, EReal.zero_mul]; exact le_refl 0
      refine le_trans hpt ?_
      rw [sumRangeR_mul_right, sumRangeR_ofNat_jse]; exact le_refl _
    have h2 : (-(ofNat remCnt * μ)).abs ≤ ofNat remCnt * B := by
      rw [abs_neg, abs_mul, abs_of_nonneg (ofNat_nonneg remCnt)]
      exact mul_le_mul_of_nonneg_left hμ_abs (ofNat_nonneg remCnt)
    refine le_trans (abs_add_le _ _) (le_trans (EReal.add_le_add h1 h2) ?_)
    have hRle : ofNat remCnt ≤ ofNat (2 ^ r) := ofNat_le_iff.mpr hremCnt_le
    have hm := mul_le_mul_of_nonneg_left hRle (mul_nonneg (ofNat_nonneg 2) hB)
    have h2e : ofNat 2 = (2 : EReal) := rfl; rw [h2e] at hm
    have hL : ofNat remCnt * B + ofNat remCnt * B = 2 * B * ofNat remCnt := by grind
    rwa [hL]
  have hm := mul_le_mul_of_nonneg_left hrem_bd (div_nonneg (le_of_lt zero_lt_one) (le_of_lt hcntR_pos))
  have hR : (1 / ofNat (detShiftCount n r N)) * (2 * B * ofNat (2 ^ r)) =
      2 * B * ofNat (2 ^ r) / ofNat (detShiftCount n r N) := by
    simp only [div_eq_mul_inv]; grind
  rwa [hR] at hm

/-- **Exact Deterministic Fixed-Shift Cesàro Convergence (`det_fixedShift_cesaro_eq_marginal`)**:
    For EVERY `1 ≤ m ≤ n ≤ r`, EVERY observable `f : Nat → EReal`, and EVERY `ε > 0`,
    there exists `N0 ≥ 2^r` such that for ALL `N ≥ N0`:
      `1 ≤ detShiftCount n r N` and the conditional empirical average over `{k < N : totalShift n (2k+1) = r}`
      is within `ε` of `∑_{s0 < 3^m} fixedShiftMarginal n m r s0 * f s0`! -/
theorem det_fixedShift_cesaro_eq_marginal {n m r : Nat} (hm : m ≤ n) (hn : 1 ≤ n) (hnr : n ≤ r)
    (f : Nat → EReal) {ε : EReal} (hε : 0 < ε) :
    ∃ N0 : Nat, 2 ^ r ≤ N0 ∧ ∀ N : Nat, N0 ≤ N →
      1 ≤ detShiftCount n r N ∧
      ((1 / ofNat (detShiftCount n r N)) *
          sumRangeR N (fun k => if totalShift n (2 * k + 1) = r then f (iter S n (2 * k + 1) % 3 ^ m) else 0) -
          sumRangeR (3 ^ m) (fun s0 => fixedShiftMarginal n m r s0 * f s0)).abs < ε := by
  let B : EReal := 1 + sumRangeR (3 ^ m) (fun s0 => (f s0).abs)
  have hB_pos : 0 < B := by
    dsimp only [B]
    have hnn := sumRangeR_nonneg (n := 3 ^ m) (f := fun s0 => (f s0).abs) (fun _ _ => abs_nonneg _)
    grind
  have hfB : ∀ s0, s0 < 3 ^ m → (f s0).abs ≤ B := fun s0 hs0 => by
    have hs := sumRangeR_single_le_jse hs0 (f := fun j => (f j).abs) (fun _ _ => abs_nonneg _)
    dsimp only [B]; grind
  obtain ⟨M0, hM0⟩ := exists_nat_gt_jse (2 * B * ofNat (2 ^ r) / ε)
  let N0 := (M0 + 1) * 2 ^ r
  refine ⟨N0, ?_, fun N hN => ?_⟩
  · dsimp only [N0]; rw [Nat.succ_mul]; omega
  · have h2r_le : 2 ^ r ≤ N := by dsimp only [N0] at hN; rw [Nat.succ_mul] at hN; omega
    obtain ⟨hcnt_ge, herr⟩ := det_fixedShift_cesaro_error_le hm hn hnr h2r_le (le_of_lt hB_pos) hfB
    have hQ_ge : M0 + 1 ≤ N / 2 ^ r := by
      have := Nat.div_le_div_right (c := 2 ^ r) hN
      dsimp only [N0] at this; rwa [Nat.mul_div_cancel _ (pow2_pos_jse r)] at this
    have hCbin_pos : 1 ≤ binomNat (r - 1) (n - 1) := binomNat_pos_of_le (by omega)
    have hcnt_gtM0 : M0 < detShiftCount n r N := by
      have : (M0 + 1) * 1 ≤ (N / 2 ^ r) * binomNat (r - 1) (n - 1) := Nat.mul_le_mul hQ_ge hCbin_pos
      omega
    refine ⟨by omega, lt_of_le_of_lt herr ?_⟩
    have hcntR_pos : (0 : EReal) < ofNat (detShiftCount n r N) := ofNat_pos (by omega)
    have hlt_cnt : 2 * B * ofNat (2 ^ r) / ε < ofNat (detShiftCount n r N) :=
      lt_trans hM0 (ofNat_lt_iff.mpr hcnt_gtM0)
    have hm1 := mul_lt_mul_of_pos_right hlt_cnt hε
    rw [div_mul_cancel (ne_of_lt hε).symm] at hm1
    have hm2 := mul_lt_mul_of_pos_right hm1 (inv_pos hcntR_pos)
    have hcan := mul_inv_cancel (ne_of_lt hcntR_pos).symm
    simp only [div_eq_mul_inv]; grind

/-- Pure-core ε-absorption helper: for any `U > 0` and `k ≥ 1`, `∃ δ > 0, (2 * δ ^ 2) ^ k ≤ U`. -/
private theorem exists_eps_2sq_pow_le {U : EReal} (hU : 0 < U) {k : Nat} (hk : 1 ≤ k) :
    ∃ δ : EReal, 0 < δ ∧ (2 * (δ * δ)) ^ k ≤ U := by
  have h2p : (0 : EReal) < 2 := ofNat_pos (by decide : 0 < 2)
  have hU2 : 0 < U / 2 := div_pos hU h2p
  obtain ⟨K, hK⟩ := exists_nat_gt_jse (1 / (U / 2))
  let M := K + 1
  have hM_pos : (0 : EReal) < ofNat M := ofNat_pos (by dsimp only [M]; omega)
  let δ : EReal := 1 / (2 * ofNat M)
  have hδ_pos : 0 < δ := div_pos zero_lt_one (mul_pos h2p hM_pos)
  have h2δ_le1 : 2 * (δ * δ) ≤ 1 := by
    have hM1 : (1 : EReal) ≤ ofNat M := ofNat_le_iff.mpr (by dsimp only [M]; omega)
    have h2M_pos : (0 : EReal) < 2 * ofNat M := mul_pos h2p hM_pos
    have hc := mul_inv_cancel (ne_of_lt h2M_pos).symm
    have hδ_le_half : δ ≤ 1 / 2 := by
      have hm := mul_le_mul_of_nonneg_right (by grind : (2 : EReal) ≤ 2 * ofNat M)
        (le_of_lt (mul_pos (inv_pos h2p) (inv_pos h2M_pos)))
      have hc2 := mul_inv_cancel (ne_of_lt h2p).symm
      dsimp only [δ]; simp only [div_eq_mul_inv]; grind
    have hsq := mul_le_mul hδ_le_half hδ_le_half (le_of_lt hδ_pos) (div_nonneg (le_of_lt zero_lt_one) (le_of_lt h2p))
    have h2mul := mul_le_mul_of_nonneg_left hsq (le_of_lt h2p)
    have hc2 := mul_inv_cancel (ne_of_lt h2p).symm
    have hhalf : 2 * ((1 / 2 : EReal) * (1 / 2)) = 1 / 2 := by simp only [div_eq_mul_inv]; grind
    have h12 : (1 : EReal) / 2 ≤ 1 := by
      have hm := mul_le_mul_of_nonneg_right (by grind : (1 : EReal) ≤ 2) (le_of_lt (inv_pos h2p))
      rw [hc2] at hm; rwa [div_eq_mul_inv]
    exact le_trans h2mul (by rw [hhalf]; exact h12)
  have h2δ_leU : 2 * (δ * δ) ≤ U := by
    have h1M_le : 1 / ofNat M ≤ U / 2 := by
      have h1 : 1 / (U / 2) < ofNat M := lt_trans hK (ofNat_lt_iff.mpr (by dsimp only [M]; omega))
      have hm := mul_lt_mul_of_pos_right h1 hU2
      rw [div_mul_cancel (ne_of_lt hU2).symm] at hm
      have hm2 := mul_lt_mul_of_pos_right hm (inv_pos hM_pos)
      have hcM := mul_inv_cancel (ne_of_lt hM_pos).symm
      exact le_of_lt (by rw [div_eq_mul_inv 1 (ofNat M)]; grind)
    have hδ_le_1M : δ ≤ 1 / ofNat M := by
      have h2M_pos : (0 : EReal) < 2 * ofNat M := mul_pos h2p hM_pos
      have hcM := mul_inv_cancel (ne_of_lt hM_pos).symm
      have hc2M := mul_inv_cancel (ne_of_lt h2M_pos).symm
      have hm := mul_le_mul_of_nonneg_right (by grind : ofNat M ≤ 2 * ofNat M)
        (le_of_lt (mul_pos (inv_pos hM_pos) (inv_pos h2M_pos)))
      have hL : ofNat M * (inv (ofNat M) * inv (2 * ofNat M)) = inv (2 * ofNat M) := by
        rw [← EReal.mul_assoc, hcM, EReal.one_mul]
      have hR : 2 * ofNat M * (inv (ofNat M) * inv (2 * ofNat M)) = inv (ofNat M) := by
        rw [EReal.mul_comm (inv (ofNat M)), ← EReal.mul_assoc, hc2M, EReal.one_mul]
      rw [hL, hR] at hm
      dsimp only [δ]; rw [div_eq_mul_inv, div_eq_mul_inv, EReal.one_mul, EReal.one_mul]; exact hm
    have hδ_le1 : δ ≤ 1 := by
      have hM1 : (1 : EReal) ≤ ofNat M := ofNat_le_iff.mpr (by dsimp only [M]; omega)
      have h2M_pos : (0 : EReal) < 2 * ofNat M := mul_pos h2p hM_pos
      have hm := mul_le_mul_of_nonneg_right (by grind : (1 : EReal) ≤ 2 * ofNat M) (le_of_lt (inv_pos h2M_pos))
      rw [mul_inv_cancel (ne_of_lt h2M_pos).symm] at hm; dsimp only [δ]; rwa [div_eq_mul_inv]
    have hsq : δ * δ ≤ δ := by have := mul_le_mul_of_nonneg_left hδ_le1 (le_of_lt hδ_pos); rwa [EReal.mul_one] at this
    have h2sq : 2 * (δ * δ) ≤ 2 * (U / 2) := mul_le_mul_of_nonneg_left (le_trans hsq (le_trans hδ_le_1M h1M_le)) (le_of_lt h2p)
    have hc2 := mul_inv_cancel (ne_of_lt h2p).symm
    simp only [div_eq_mul_inv] at h2sq; grind
  refine ⟨δ, hδ_pos, ?_⟩
  cases k with
  | zero => omega
  | succ k' =>
    change (2 * (δ * δ)) ^ k' * (2 * (δ * δ)) ≤ U
    have hq1 : (2 * (δ * δ)) ^ k' ≤ 1 := by
      have := pow_le_pow_jse (mul_nonneg (le_of_lt h2p) (sq_nonneg δ)) h2δ_le1 k'
      rwa [one_pow_jse] at this
    have hm := mul_le_mul_of_nonneg_right hq1 (mul_nonneg (le_of_lt h2p) (sq_nonneg δ))
    rw [EReal.one_mul] at hm; exact le_trans hm h2δ_leU


/-- Pure-core ε-absorption helper for `((x ^ 3) ^ (2 * r0))` (`U > 0`, `r0 ≥ 1`). -/
private theorem exists_eps_pow3_pow2r_le {U : EReal} (hU : 0 < U) {r0 : Nat} (hr0 : 1 ≤ r0) :
    ∃ ε : EReal, 0 < ε ∧ (ε ^ 3) ^ (2 * r0) ≤ U := by
  obtain ⟨K, hK⟩ := exists_nat_gt_jse (1 / U)
  let M := K + 1
  have hM_pos : (0 : EReal) < ofNat M := ofNat_pos (by dsimp only [M]; omega)
  have hM_ge1 : (1 : EReal) ≤ ofNat M := ofNat_le_iff.mpr (by dsimp only [M]; omega)
  let ε : EReal := 1 / ofNat M
  have hε_pos : 0 < ε := div_pos zero_lt_one hM_pos
  have hε_le1 : ε ≤ 1 := by
    dsimp only [ε]
    have hm := mul_le_mul_of_nonneg_right hM_ge1 (le_of_lt (inv_pos hM_pos))
    rw [mul_inv_cancel (ne_of_lt hM_pos).symm] at hm; rwa [div_eq_mul_inv]
  have hε_leU : ε ≤ U := by
    have h1 : 1 / U < ofNat M := lt_trans hK (ofNat_lt_iff.mpr (by dsimp only [M]; omega))
    have hm := mul_lt_mul_of_pos_right h1 hU
    rw [div_mul_cancel (ne_of_lt hU).symm] at hm
    have hm2 := mul_lt_mul_of_pos_right hm (inv_pos hM_pos)
    have hcM := mul_inv_cancel (ne_of_lt hM_pos).symm
    exact le_of_lt (by dsimp only [ε]; rw [div_eq_mul_inv]; grind)
  have hpow_le : ∀ (t : EReal) (k : Nat), 0 ≤ t → t ≤ 1 → 1 ≤ k → t ^ k ≤ t := by
    intro t k ht0 ht1 hk; cases k with
    | zero => omega
    | succ k' =>
      change t ^ k' * t ≤ t
      have h1 : t ^ k' ≤ 1 := by have := pow_le_pow_jse ht0 ht1 k'; rwa [one_pow_jse] at this
      have hm := mul_le_mul_of_nonneg_right h1 ht0; rwa [EReal.one_mul] at hm
  refine ⟨ε, hε_pos, ?_⟩
  have h3 := hpow_le ε 3 (le_of_lt hε_pos) hε_le1 (by decide)
  have h2r := hpow_le (ε ^ 3) (2 * r0) (pow_nonneg_jse (le_of_lt hε_pos) 3) (le_trans h3 hε_le1) (by omega)
  exact le_trans (le_trans h2r h3) hε_leU


/-! #### Headline Unconditional Joint Equidistribution Theorems on Actual Deterministic Collatz Orbits -/


end JointSyracuseEquidistribution
end CollatzMoonshot

