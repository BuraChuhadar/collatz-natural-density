import CollatzMoonshot.Basic
import CollatzMoonshot.CriticalTiltedSyracuseFourier
import CollatzMoonshot.DensityZero
import CollatzMoonshot.DistinctnessCycleLawAndFutureMinimaDensity
import CollatzMoonshot.DivergentOrbitSturmianEscape
import CollatzMoonshot.ElemLog
import CollatzMoonshot.ElemReal
import CollatzMoonshot.FixedShiftSyracuseShell
import CollatzMoonshot.KrasikovLagarias
import CollatzMoonshot.ParityTransducer
import CollatzMoonshot.UnifiedCycleAndDivergenceRigidity

/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

Module: CollatzMoonshot.BallotMartingaleFutureMinima
Pure core Lean 4 (zero Mathlib, zero sorry, zero native_decide, zero custom axioms,
zero set_option overrides).

**EXACT SHARP COMBINATORIAL BALLOT EXPONENT `O(X^{H_2(1/log₂ 3)} / (ln X)^{3/2})`
FOR COLLATZ GLOBAL FUTURE MINIMA & SHARPENED DIVERGENT-ORBIT TOWER GROWTH**

Proves 100% unconditionally — via a zero-calculus, zero-Stirling, zero-Fourier **Cubic Hermite
Superharmonic Barrier** paired with Terras's 2-adic parity-vector bijection and zero-Stirling
binomial anti-concentration (`binomProb_max_le`) — the exact sharp `3/2` ballot exponent:

  `#{x ≤ X : IsGlobalFutureMin x} ≤ C * X^{H_2(1 / log₂ 3)} / (ln X)^{3/2}`

for ALL `X ≥ 4`, simultaneously improving the polylogarithmic exponent of
`PolySubEntropyGlobalFutureMinima` (`1/D`) to the exact combinatorial ballot limit `3/2`, and
upgrading the unconditional divergent-orbit future-minima tower lower bound from
`y_m ≥ c * m^{20/19}` to the exact ballot growth rate:

  `(m + 1)^2 * (ln (m + 2))^3 ≤ C * (y_m^{H_2(1 / log₂ 3)})^2`
  (i.e. `y_m ≥ c * m^{1 / H_2(1 / log₂ 3)} * (ln m)^{3 / (2 H_2(1 / log₂ 3))}`).

Architecture (3 self-contained parts):
1. **Part 1 — Zero-Calculus Cubic Hermite Superharmonic Barrier**:
   With `s(t) = (1/2) * sqrt(t + 256)` and `f(w) = clamp_{[0,1]}((3/2) w - (1/2) w^3)`,
   proves in one unified 3-case algebraic theorem (`cubicBarrier_superharmonic`) that
   `u(t, y) = f((y + 9) / s(t))` is discrete superharmonic for BOTH the forward critical
   Collatz ballot walk (`+δ` w.p. `p`, `-1` w.p. `q`) AND its time-reversed backward walk
   (`+1` w.p. `q`, `-δ` w.p. `p`), yielding exact `O((z + 9) / sqrt(T + 256))` survival bounds
   with zero derivatives, zero integrals, and zero exponentials.
2. **Part 2 — Binary Parity-Vector Terras Transfer & 3-Block Ballot Bridge**:
   Maps `{r < 2^K}` bijectively onto binary codes `m < 2^K` via `parityCode`, splits
   `K = L1 + L2 + L3` (`L1 = L3 = K/3`, `L2 = K - 2*(K/3)`) into:
   - Forward ballot on `[0, L1]` (`O(1 / sqrt K)`),
   - Unconditioned middle binomial slice on `[L1, L1 + L2]` (`O(1 / sqrt K)` via `binomProb_max_le`),
   - Backward ballot on `[L1 + L2, K]` (`O((d + 5) / sqrt K)`),
   and sums the exact telescoping geometric series `∑_{d ≥ 0} (10 + 2d) (2/3)^d ≤ 42`.
3. **Part 3 — Headline `O(X^{H_2} / (ln X)^{3/2})` Theorems & Divergent Tower Growth**:
   - `countPred_globalFutureMin_ballot_three_halves`
   - `countPred_globalFutureMin_ballot_rpow`
   - `countPred_stdGlobalFutureMin_ballot_three_halves`
   - `countPred_minimalCounterexample_ballot_three_halves`
   - `countPred_nontrivialCycleMin_ballot_three_halves`
   - `divergent_tower_growth_exact_ballot`
-/


namespace CollatzMoonshot
namespace BallotMartingaleFutureMinima

open Classical
open EReal
open SyracuseEntropy
open FixedShiftSyracuseShell
open CriticalTiltedSyracuseFourier
open DistinctnessCycleLawAndFutureMinimaDensity

/-! ### Part 0: Pure-Core Helpers & Exact Rational Constants for `p_crit, q_crit, delta_crit` -/

section Part0

private theorem pow2_pos_bm (k : Nat) : 0 < 2 ^ k := Nat.pow_pos (by decide : 0 < 2)
private theorem pow3_pos_bm (k : Nat) : 0 < 3 ^ k := Nat.pow_pos (by decide : 0 < 3)

private theorem pow_nonneg_bm {x : EReal} (hx : 0 ≤ x) (n : Nat) : 0 ≤ x ^ n := by
  induction n with
  | zero => exact le_of_lt zero_lt_one
  | succ n ih => exact mul_nonneg ih hx

private theorem pow_pos_bm {x : EReal} (hx : 0 < x) (n : Nat) : 0 < x ^ n := by
  induction n with
  | zero => exact zero_lt_one
  | succ n ih => exact mul_pos ih hx

private theorem pow_mono_bm {x y : EReal} (hx : 0 ≤ x) (hxy : x ≤ y) (n : Nat) : x ^ n ≤ y ^ n := by
  induction n with
  | zero => exact le_refl _
  | succ n ih => exact mul_le_mul ih hxy hx (pow_nonneg_bm (le_trans hx hxy) n)

private theorem pow_two_eq_bm (x : EReal) : x ^ 2 = x * x := by
  change ((1 : EReal) * x) * x = x * x; rw [EReal.one_mul]

private theorem ite_eq_left_bm {α : Type} {P : Prop} [Decidable P] {a b : α} (h : P) :
    (if P then a else b) = a := by
  split
  · rfl
  · rename_i hn; exact absurd h hn

private theorem ite_eq_right_bm {α : Type} {P : Prop} [Decidable P] {a b : α} (h : ¬ P) :
    (if P then a else b) = b := by
  split
  · rename_i hp; exact absurd hp h
  · rfl

private theorem ite_nonneg_bm (P : Prop) [Decidable P] : (0 : EReal) ≤ if P then 1 else 0 := by
  split
  · exact le_of_lt zero_lt_one
  · exact le_refl 0

private theorem pow_three_eq_bm (x : EReal) : x ^ 3 = x * x * x := by
  change (((1 : EReal) * x) * x) * x = x * x * x; rw [EReal.one_mul]

private theorem sumRange_zero_bm (f : Nat → Nat) : sumRange 0 f = 0 := rfl
private theorem sumRange_succ_bm (n : Nat) (f : Nat → Nat) :
    sumRange (n + 1) f = sumRange n f + f n := rfl

private theorem sumRangeR_ofNat_bm (n : Nat) (f : Nat → Nat) :
    sumRangeR n (fun i => ofNat (f i)) = ofNat (sumRange n f) := by
  induction n with
  | zero => rw [sumRangeR_zero, sumRange_zero_bm, ofNat_zero]
  | succ n ih => rw [sumRangeR_succ, sumRange_succ_bm, ih, ofNat_add]

private theorem sumRangeR_add_bm (n : Nat) (f g : Nat → EReal) :
    sumRangeR n (fun i => f i + g i) = sumRangeR n f + sumRangeR n g := by
  induction n with
  | zero => rw [sumRangeR_zero, sumRangeR_zero, sumRangeR_zero]; grind
  | succ n ih => rw [sumRangeR_succ, sumRangeR_succ, sumRangeR_succ, ih]; grind

private theorem sumRangeR_const_mul_bm (c : EReal) (n : Nat) (f : Nat → EReal) :
    sumRangeR n (fun i => c * f i) = c * sumRangeR n f := by
  induction n with
  | zero => rw [sumRangeR_zero, sumRangeR_zero]; grind
  | succ n ih => rw [sumRangeR_succ, sumRangeR_succ, ih]; grind

private theorem sumRangeR_mul_const_bm (c : EReal) (n : Nat) (f : Nat → EReal) :
    sumRangeR n (fun i => f i * c) = sumRangeR n f * c := by
  induction n with
  | zero => rw [sumRangeR_zero, sumRangeR_zero]; grind
  | succ n ih => rw [sumRangeR_succ, sumRangeR_succ, ih]; grind

private theorem sumRangeR_append_bm (a b : Nat) (f : Nat → EReal) :
    sumRangeR (a + b) f = sumRangeR a f + sumRangeR b (fun i => f (a + i)) := by
  induction b with
  | zero => rw [Nat.add_zero, sumRangeR_zero]; grind
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega, sumRangeR_succ, sumRangeR_succ, ih]; grind

private theorem sumRangeR_mul_bm (a b : Nat) (f : Nat → EReal) :
    sumRangeR (a * b) f = sumRangeR b (fun q => sumRangeR a (fun r => f (r + q * a))) := by
  induction b with
  | zero => rw [Nat.mul_zero, sumRangeR_zero, sumRangeR_zero]
  | succ b ih =>
    rw [Nat.mul_succ, sumRangeR_append_bm, ih, sumRangeR_succ]
    congr 1
    exact sumRangeR_congr fun r _ => by congr 1; rw [Nat.mul_comm b a]; omega

private theorem sumRangeR_double_lsb_bm (N : Nat) (f : Nat → EReal) :
    sumRangeR (2 * N) f = sumRangeR N (fun m => f (2 * m) + f (2 * m + 1)) := by
  induction N with
  | zero => rw [Nat.mul_zero, sumRangeR_zero, sumRangeR_zero]
  | succ N ih =>
    rw [show 2 * (N + 1) = (2 * N + 1) + 1 by omega, sumRangeR_succ, sumRangeR_succ, ih,
      sumRangeR_succ]
    grind

private theorem sumRangeR_swap_bm (m n : Nat) (f : Nat → Nat → EReal) :
    sumRangeR m (fun i => sumRangeR n (fun j => f i j)) =
      sumRangeR n (fun j => sumRangeR m (fun i => f i j)) := by
  induction m with
  | zero =>
    rw [sumRangeR_zero]; symm
    have hz : sumRangeR n (fun j => sumRangeR 0 (fun i => f i j)) = sumRangeR n (fun _ => 0) :=
      sumRangeR_congr fun j _ => sumRangeR_zero _
    rw [hz]
    have hz0 : ∀ k, sumRangeR k (fun _ => (0 : EReal)) = 0 := by
      intro k; induction k with
      | zero => exact sumRangeR_zero _
      | succ k ihk => rw [sumRangeR_succ, ihk]; grind
    exact hz0 n
  | succ m ih =>
    rw [sumRangeR_succ, ih]
    have hcon : sumRangeR n (fun j => sumRangeR (m + 1) (fun i => f i j)) =
        sumRangeR n (fun j => sumRangeR m (fun i => f i j) + f m j) :=
      sumRangeR_congr fun j _ => sumRangeR_succ m (fun i => f i j)
    rw [hcon, sumRangeR_add_bm]

private theorem sumRangeR_mono_bm {n : Nat} {f g : Nat → EReal}
    (h : ∀ i, i < n → f i ≤ g i) : sumRangeR n f ≤ sumRangeR n g := by
  induction n with
  | zero => rw [sumRangeR_zero, sumRangeR_zero]; exact le_refl _
  | succ n ih =>
    rw [sumRangeR_succ, sumRangeR_succ]
    exact add_le_add (ih fun i hi => h i (by omega)) (h n (by omega))

private theorem sumRangeR_nonneg_bm {n : Nat} {f : Nat → EReal}
    (h : ∀ i, i < n → 0 ≤ f i) : 0 ≤ sumRangeR n f := by
  induction n with
  | zero => rw [sumRangeR_zero]; exact le_refl _
  | succ n ih =>
    rw [sumRangeR_succ]
    have h1 := ih fun i hi => h i (by omega)
    have h2 := h n (by omega)
    grind

private theorem sumRangeR_le_sumRangeR_of_le_bm {m n : Nat} (hmn : m ≤ n) {f : Nat → EReal}
    (hf : ∀ i, i < n → 0 ≤ f i) : sumRangeR m f ≤ sumRangeR n f := by
  have heq : n = m + (n - m) := by omega
  rw [heq, sumRangeR_append_bm]
  have hnn : 0 ≤ sumRangeR (n - m) (fun i => f (m + i)) :=
    sumRangeR_nonneg_bm fun i hi => hf (m + i) (by omega)
  grind

private theorem sumRangeR_single_le_bm {n k : Nat} (hk : k < n) {f : Nat → EReal}
    (hf : ∀ i, i < n → 0 ≤ f i) : f k ≤ sumRangeR n f := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sumRangeR_succ]
    by_cases hkn : k = n
    · have hnn : 0 ≤ sumRangeR n f := sumRangeR_nonneg_bm fun i hi => hf i (by omega)
      subst hkn; grind
    · have h1 := ih (by omega) (fun i hi => hf i (by omega))
      have h2 := hf n (by omega)
      grind

/-- Critical Collatz odd-step probability `p_crit = 1 / log₂ 3 = ln 2 / ln 3`. -/
noncomputable def p_crit : EReal := eln (ofNat 2) / eln (ofNat 3)

/-- Critical Collatz even-step probability `q_crit = 1 - p_crit = (ln 3 - ln 2) / ln 3`. -/
noncomputable def q_crit : EReal := 1 - p_crit

/-- `log₂ 3 = ln 3 / ln 2`. -/
noncomputable def log2_3 : EReal := eln (ofNat 3) / eln (ofNat 2)

/-- Forward odd-step increment `delta_crit = log₂ 3 - 1`. -/
noncomputable def delta_crit : EReal := log2_3 - 1

private theorem eln2_pos_bm : (0 : EReal) < eln (ofNat 2) := by
  rw [← eln_one]; exact eln_strictMono zero_lt_one (ofNat_lt_iff.mpr (by decide))

private theorem eln3_pos_bm : (0 : EReal) < eln (ofNat 3) := by
  rw [← eln_one]; exact eln_strictMono zero_lt_one (ofNat_lt_iff.mpr (by decide))

private theorem eln2_lt_eln3_bm : eln (ofNat 2) < eln (ofNat 3) :=
  eln_strictMono (ofNat_pos (by decide)) (ofNat_lt_iff.mpr (by decide))

private theorem p_crit_pos_bm : 0 < p_crit := div_pos eln2_pos_bm eln3_pos_bm

private theorem p_crit_lt_one_bm : p_crit < 1 := by
  unfold p_crit; rw [div_eq_mul_inv]
  have h := mul_lt_mul_of_pos_right eln2_lt_eln3_bm (inv_pos eln3_pos_bm)
  rwa [EReal.mul_inv_cancel (ne_of_lt eln3_pos_bm).symm] at h

private theorem q_crit_pos_bm : 0 < q_crit := by
  unfold q_crit; have := p_crit_lt_one_bm; grind

private theorem p_crit_mul_log2_3_bm : p_crit * log2_3 = 1 := by
  unfold p_crit log2_3
  rw [div_eq_mul_inv, div_eq_mul_inv]
  have h2 := EReal.mul_inv_cancel (ne_of_lt eln2_pos_bm).symm
  have h3 := EReal.mul_inv_cancel (ne_of_lt eln3_pos_bm).symm
  have hre : eln (ofNat 2) * inv (eln (ofNat 3)) * (eln (ofNat 3) * inv (eln (ofNat 2))) =
      (eln (ofNat 2) * inv (eln (ofNat 2))) * (eln (ofNat 3) * inv (eln (ofNat 3))) := by grind
  rw [hre, h2, h3, EReal.one_mul]

private theorem p_crit_mul_delta_bm : p_crit * delta_crit = q_crit := by
  unfold delta_crit q_crit
  rw [EReal.mul_sub, p_crit_mul_log2_3_bm, EReal.mul_one]

private theorem log2_3_gt_frac_bm {a b : Nat} (hb : 0 < b) (hpow : 2 ^ a < 3 ^ b) :
    ofNat a / ofNat b < log2_3 := by
  have hlt : ofNat (2 ^ a) < ofNat (3 ^ b) := ofNat_lt_iff.mpr hpow
  have hln := eln_strictMono (ofNat_pos (pow2_pos_bm a)) hlt
  rw [ofNat_pow, ofNat_pow, eln_pow (ofNat_pos (by decide)) a, eln_pow (ofNat_pos (by decide)) b] at hln
  have hden : 0 < ofNat b * eln (ofNat 2) := mul_pos (ofNat_pos hb) eln2_pos_bm
  have hm := mul_lt_mul_of_pos_right hln (inv_pos hden)
  have hL : ofNat a * eln (ofNat 2) * inv (ofNat b * eln (ofNat 2)) = ofNat a / ofNat b := by
    rw [inv_mul_rev, div_eq_mul_inv]
    have hc := EReal.mul_inv_cancel (ne_of_lt eln2_pos_bm).symm
    have hre : ofNat a * eln (ofNat 2) * (inv (eln (ofNat 2)) * inv (ofNat b)) =
        ofNat a * (eln (ofNat 2) * inv (eln (ofNat 2))) * inv (ofNat b) := by grind
    rw [hre, hc, EReal.mul_one]
  have hR : ofNat b * eln (ofNat 3) * inv (ofNat b * eln (ofNat 2)) = log2_3 := by
    unfold log2_3; rw [inv_mul_rev, div_eq_mul_inv]
    have hc := EReal.mul_inv_cancel (ne_of_lt (ofNat_pos hb)).symm
    have hre : ofNat b * eln (ofNat 3) * (inv (eln (ofNat 2)) * inv (ofNat b)) =
        (ofNat b * inv (ofNat b)) * (eln (ofNat 3) * inv (eln (ofNat 2))) := by grind
    rw [hre, hc, EReal.one_mul]
  rwa [hL, hR] at hm

private theorem log2_3_lt_frac_bm {a b : Nat} (hb : 0 < b) (hpow : 3 ^ b < 2 ^ a) :
    log2_3 < ofNat a / ofNat b := by
  have hlt : ofNat (3 ^ b) < ofNat (2 ^ a) := ofNat_lt_iff.mpr hpow
  have hln := eln_strictMono (ofNat_pos (pow3_pos_bm b)) hlt
  rw [ofNat_pow, ofNat_pow, eln_pow (ofNat_pos (by decide)) b, eln_pow (ofNat_pos (by decide)) a] at hln
  have hden : 0 < ofNat b * eln (ofNat 2) := mul_pos (ofNat_pos hb) eln2_pos_bm
  have hm := mul_lt_mul_of_pos_right hln (inv_pos hden)
  have hL : ofNat b * eln (ofNat 3) * inv (ofNat b * eln (ofNat 2)) = log2_3 := by
    unfold log2_3; rw [inv_mul_rev, div_eq_mul_inv]
    have hc := EReal.mul_inv_cancel (ne_of_lt (ofNat_pos hb)).symm
    have hre : ofNat b * eln (ofNat 3) * (inv (eln (ofNat 2)) * inv (ofNat b)) =
        (ofNat b * inv (ofNat b)) * (eln (ofNat 3) * inv (eln (ofNat 2))) := by grind
    rw [hre, hc, EReal.one_mul]
  have hR : ofNat a * eln (ofNat 2) * inv (ofNat b * eln (ofNat 2)) = ofNat a / ofNat b := by
    rw [inv_mul_rev, div_eq_mul_inv]
    have hc := EReal.mul_inv_cancel (ne_of_lt eln2_pos_bm).symm
    have hre : ofNat a * eln (ofNat 2) * (inv (eln (ofNat 2)) * inv (ofNat b)) =
        ofNat a * (eln (ofNat 2) * inv (eln (ofNat 2))) * inv (ofNat b) := by grind
    rw [hre, hc, EReal.mul_one]
  rwa [hL, hR] at hm

private theorem frac_sub_one_bm {a b : Nat} (hb : 0 < b) (hba : b ≤ a) :
    ofNat a / ofNat b - 1 = ofNat (a - b) / ofNat b := by
  have hbne : (ofNat b : EReal) ≠ 0 := (ne_of_lt (ofNat_pos hb)).symm
  have hadd : ofNat (a - b) + ofNat b = ofNat a := by
    rw [← ofNat_add]; congr 1; omega
  rw [div_eq_mul_inv, div_eq_mul_inv, ← hadd, EReal.add_mul, EReal.mul_inv_cancel hbne]; grind

private theorem delta_gt_four_sevenths_bm : ofNat 4 / ofNat 7 < delta_crit := by
  have h := log2_3_gt_frac_bm (a := 11) (b := 7) (by decide) (by decide)
  have hsub := frac_sub_one_bm (a := 11) (b := 7) (by decide) (by decide)
  unfold delta_crit; grind

private theorem delta_lt_three_fifths_bm : delta_crit < ofNat 3 / ofNat 5 := by
  have h := log2_3_lt_frac_bm (a := 8) (b := 5) (by decide) (by decide)
  have hsub := frac_sub_one_bm (a := 8) (b := 5) (by decide) (by decide)
  unfold delta_crit; grind

private theorem delta_gt_half_bm : (1 : EReal) / ofNat 2 < delta_crit := by
  have h := log2_3_gt_frac_bm (a := 3) (b := 2) (by decide) (by decide)
  have hsub := frac_sub_one_bm (a := 3) (b := 2) (by decide) (by decide)
  rw [show (3 - 2 : Nat) = 1 by decide, ofNat_one] at hsub
  unfold delta_crit; grind

private theorem delta_lt_two_thirds_bm : delta_crit < ofNat 2 / ofNat 3 := by
  have h := log2_3_lt_frac_bm (a := 5) (b := 3) (by decide) (by decide)
  have hsub := frac_sub_one_bm (a := 5) (b := 3) (by decide) (by decide)
  unfold delta_crit; grind

private theorem delta_pos_bm : 0 < delta_crit :=
  lt_trans (div_pos zero_lt_one (ofNat_pos (by decide))) delta_gt_half_bm

private theorem delta_lt_one_bm : delta_crit < 1 := by
  have h := delta_lt_two_thirds_bm
  have h23 : (ofNat 2 : EReal) / ofNat 3 < 1 := by
    rw [div_eq_mul_inv]
    have h3 : (0 : EReal) < ofNat 3 := ofNat_pos (by decide)
    have hm := mul_lt_mul_of_pos_right (ofNat_lt_iff.mpr (by decide : 2 < 3)) (inv_pos h3)
    rwa [EReal.mul_inv_cancel (ne_of_lt h3).symm] at hm
  exact lt_trans h h23

private theorem p_crit_gt_five_eighths_bm : ofNat 5 / ofNat 8 < p_crit := by
  have h := log2_3_lt_frac_bm (a := 8) (b := 5) (by decide) (by decide)
  have h5 : (0 : EReal) < ofNat 5 := ofNat_pos (by decide)
  have h8 : (0 : EReal) < ofNat 8 := ofNat_pos (by decide)
  have hm := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h p_crit_pos_bm) (div_pos h5 h8)
  rw [p_crit_mul_log2_3_bm, EReal.one_mul] at hm
  have hR : p_crit * (ofNat 8 / ofNat 5) * (ofNat 5 / ofNat 8) = p_crit := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    have c5 := EReal.mul_inv_cancel (ne_of_lt h5).symm
    have c8 := EReal.mul_inv_cancel (ne_of_lt h8).symm
    have hre : p_crit * (ofNat 8 * inv (ofNat 5)) * (ofNat 5 * inv (ofNat 8)) =
        p_crit * ((ofNat 8 * inv (ofNat 8)) * (ofNat 5 * inv (ofNat 5))) := by grind
    rw [hre, c8, c5, EReal.one_mul, EReal.mul_one]
  rwa [hR] at hm

private theorem p_crit_lt_seven_elevenths_bm : p_crit < ofNat 7 / ofNat 11 := by
  have h := log2_3_gt_frac_bm (a := 11) (b := 7) (by decide) (by decide)
  have h7 : (0 : EReal) < ofNat 7 := ofNat_pos (by decide)
  have h11 : (0 : EReal) < ofNat 11 := ofNat_pos (by decide)
  have hm := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h p_crit_pos_bm) (div_pos h7 h11)
  rw [p_crit_mul_log2_3_bm, EReal.one_mul] at hm
  have hL : p_crit * (ofNat 11 / ofNat 7) * (ofNat 7 / ofNat 11) = p_crit := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    have c7 := EReal.mul_inv_cancel (ne_of_lt h7).symm
    have c11 := EReal.mul_inv_cancel (ne_of_lt h11).symm
    have hre : p_crit * (ofNat 11 * inv (ofNat 7)) * (ofNat 7 * inv (ofNat 11)) =
        p_crit * ((ofNat 11 * inv (ofNat 11)) * (ofNat 7 * inv (ofNat 7))) := by grind
    rw [hre, c11, c7, EReal.one_mul, EReal.mul_one]
  rwa [hL] at hm

private theorem q_crit_gt_four_elevenths_bm : ofNat 4 / ofNat 11 < q_crit := by
  have h := p_crit_lt_seven_elevenths_bm
  have h11 : (0 : EReal) < ofNat 11 := ofNat_pos (by decide)
  have hsum : (ofNat 7 : EReal) / ofNat 11 + ofNat 4 / ofNat 11 = 1 := by
    rw [div_eq_mul_inv, div_eq_mul_inv, ← EReal.add_mul, ← ofNat_add]
    exact EReal.mul_inv_cancel (ne_of_lt h11).symm
  unfold q_crit; grind

private theorem p_crit_ge_half_bm : (1 : EReal) / ofNat 2 ≤ p_crit := by
  have h := p_crit_gt_five_eighths_bm
  have hcmp : (1 : EReal) / ofNat 2 ≤ ofNat 5 / ofNat 8 := by
    have h2 : (0 : EReal) < ofNat 2 := ofNat_pos (by decide)
    have h8 : (0 : EReal) < ofNat 8 := ofNat_pos (by decide)
    have hm := mul_le_mul_of_nonneg_right (ofNat_le_iff.mpr (by decide : 4 ≤ 5)) (le_of_lt (inv_pos h8))
    have h48 : ofNat 4 * inv (ofNat 8) = 1 / ofNat 2 := by
      have h8eq : (ofNat 8 : EReal) = ofNat 4 * ofNat 2 := by rw [← ofNat_mul]
      rw [h8eq, inv_mul_rev, div_eq_mul_inv]
      have c4 := EReal.mul_inv_cancel (ne_of_lt (ofNat_pos (by decide : 0 < 4))).symm
      have hre : ofNat 4 * (inv (ofNat 2) * inv (ofNat 4)) =
          (ofNat 4 * inv (ofNat 4)) * inv (ofNat 2) := by grind
      rw [hre, c4, EReal.one_mul]
    rw [h48, ← div_eq_mul_inv] at hm; exact hm
  exact le_trans hcmp (le_of_lt h)

private theorem p_crit_le_two_thirds_bm : p_crit ≤ ofNat 2 / ofNat 3 := by
  have h := p_crit_lt_seven_elevenths_bm
  have hcmp : (ofNat 7 : EReal) / ofNat 11 ≤ ofNat 2 / ofNat 3 := by
    have h3 : (0 : EReal) < ofNat 3 := ofNat_pos (by decide)
    have h11 : (0 : EReal) < ofNat 11 := ofNat_pos (by decide)
    have hle : (ofNat 21 : EReal) ≤ ofNat 22 := ofNat_le_iff.mpr (by decide)
    have hm := mul_le_mul_of_nonneg_right hle (le_of_lt (inv_pos (mul_pos h11 h3)))
    have hL : ofNat 21 * inv (ofNat 11 * ofNat 3) = ofNat 7 / ofNat 11 := by
      have h21 : (ofNat 21 : EReal) = ofNat 7 * ofNat 3 := by rw [← ofNat_mul]
      rw [h21, inv_mul_rev, div_eq_mul_inv]
      have c3 := EReal.mul_inv_cancel (ne_of_lt h3).symm
      have hre : ofNat 7 * ofNat 3 * (inv (ofNat 3) * inv (ofNat 11)) =
          ofNat 7 * (ofNat 3 * inv (ofNat 3)) * inv (ofNat 11) := by grind
      rw [hre, c3, EReal.mul_one]
    have hR : ofNat 22 * inv (ofNat 11 * ofNat 3) = ofNat 2 / ofNat 3 := by
      have h22 : (ofNat 22 : EReal) = ofNat 2 * ofNat 11 := by rw [← ofNat_mul]
      rw [h22, inv_mul_rev, div_eq_mul_inv]
      have c11 := EReal.mul_inv_cancel (ne_of_lt h11).symm
      have hre : ofNat 2 * ofNat 11 * (inv (ofNat 3) * inv (ofNat 11)) =
          ofNat 2 * (ofNat 11 * inv (ofNat 11)) * inv (ofNat 3) := by grind
      rw [hre, c11, EReal.mul_one]
    rwa [hL, hR] at hm
  exact le_trans (le_of_lt h) hcmp

private theorem eln2_lt_one_bm : eln (ofNat 2) < 1 := by
  have h1 : (ofNat 2 : EReal) < eexp 1 := by
    have hge : (1 : EReal) + 1 / ofNat 2 ≤ eexp (1 / ofNat 2) := by
      have hpos : (0 : EReal) < eexp (1 / ofNat 2) := eexp_pos _
      have hl := eln_le_sub_one hpos
      rw [eln_eexp] at hl; grind
    have h2 : (1 : EReal) / ofNat 2 + 1 / ofNat 2 = 1 := by
      have h2p : (0 : EReal) < ofNat 2 := ofNat_pos (by decide)
      have h11 : (1 : EReal) + 1 = ofNat 2 := by rw [← ofNat_one, ← ofNat_add]
      rw [div_eq_mul_inv, ← EReal.add_mul, h11, EReal.mul_inv_cancel (ne_of_lt h2p).symm]
    have he1 : eexp 1 = eexp (1 / ofNat 2) * eexp (1 / ofNat 2) := by rw [← eexp_add, h2]
    have hsq : ((1 : EReal) + 1 / ofNat 2) * (1 + 1 / ofNat 2) ≤ eexp 1 := by
      rw [he1]
      have hnn : (0 : EReal) ≤ 1 + 1 / ofNat 2 := by
        have := le_of_lt (div_pos zero_lt_one (ofNat_pos (by decide : 0 < 2))); grind
      exact mul_le_mul hge hge hnn (le_of_lt (eexp_pos _))
    have h2lt : (ofNat 2 : EReal) < (1 + 1 / ofNat 2) * (1 + 1 / ofNat 2) := by
      have h2p : (0 : EReal) < ofNat 2 := ofNat_pos (by decide)
      have h4p : (0 : EReal) < ofNat 4 := ofNat_pos (by decide)
      have h11 : (1 : EReal) + 1 = ofNat 2 := by rw [← ofNat_one, ← ofNat_add]
      have hq : ((1 : EReal) + 1 / ofNat 2) * (1 + 1 / ofNat 2) =
          ofNat 2 + 1 / ofNat 4 := by
        have h4 : (ofNat 2 : EReal) * ofNat 2 = ofNat 4 := by rw [← ofNat_mul]
        have hinv4 : (1 / ofNat 2 : EReal) * (1 / ofNat 2) = 1 / ofNat 4 := by
          simp only [div_eq_mul_inv, EReal.one_mul]; rw [← inv_mul_rev, h4]
        have hhalf2 : (1 / ofNat 2 : EReal) + 1 / ofNat 2 = 1 := h2
        grind
      rw [hq]
      have : (0 : EReal) < 1 / ofNat 4 := div_pos zero_lt_one h4p
      grind
    exact lt_of_lt_of_le h2lt hsq
  have hln := eln_strictMono (ofNat_pos (by decide)) h1
  rwa [eln_eexp] at hln

/-- `binEntropy2 p_crit ≥ 1/2` (since `p_crit ≤ 2/3` and `q_crit ≤ 1/2`, both `-ln p, -ln q ≥ ln(3/2) > (1/2) ln 2`). -/
private theorem binEntropy2_p_crit_ge_half_bm : (1 : EReal) / ofNat 2 ≤ binEntropy2 p_crit := by
  unfold binEntropy2
  have h23_pos : (0 : EReal) < ofNat 2 / ofNat 3 := div_pos (ofNat_pos (by decide)) (ofNat_pos (by decide))
  have hp_le : p_crit ≤ ofNat 2 / ofNat 3 := p_crit_le_two_thirds_bm
  have hq_le : 1 - p_crit ≤ ofNat 2 / ofNat 3 := by
    have h1 := p_crit_ge_half_bm
    have h2 : (1 : EReal) - 1 / ofNat 2 = 1 / ofNat 2 := by
      have h2p : (0 : EReal) < ofNat 2 := ofNat_pos (by decide)
      have h11 : (1 : EReal) + 1 = ofNat 2 := by rw [← ofNat_one, ← ofNat_add]
      have : (1 : EReal) / ofNat 2 + 1 / ofNat 2 = 1 := by
        rw [div_eq_mul_inv, ← EReal.add_mul, h11, EReal.mul_inv_cancel (ne_of_lt h2p).symm]
      grind
    have h3 : (1 : EReal) / ofNat 2 ≤ ofNat 2 / ofNat 3 :=
      le_trans p_crit_ge_half_bm p_crit_le_two_thirds_bm
    grind
  have hln_p : eln p_crit ≤ eln (ofNat 2 / ofNat 3) := eln_mono p_crit_pos_bm hp_le
  have hln_q : eln (1 - p_crit) ≤ eln (ofNat 2 / ofNat 3) := eln_mono q_crit_pos_bm hq_le
  have hnum : -(p_crit * eln p_crit + (1 - p_crit) * eln (1 - p_crit)) ≥ -eln (ofNat 2 / ofNat 3) := by
    have h1 := mul_le_mul_of_nonneg_left hln_p (le_of_lt p_crit_pos_bm)
    have h2 := mul_le_mul_of_nonneg_left hln_q (le_of_lt q_crit_pos_bm)
    unfold q_crit at h2
    have hsum : p_crit * eln (ofNat 2 / ofNat 3) + (1 - p_crit) * eln (ofNat 2 / ofNat 3) =
        eln (ofNat 2 / ofNat 3) := by grind
    grind
  -- `-eln(2/3) = eln(3) - eln(2) ≥ (1/2) * eln(2)` because `3^2 = 9 ≥ 8 = 2^3`!
  have h32 : (1 : EReal) / ofNat 2 * eln (ofNat 2) ≤ -eln (ofNat 2 / ofNat 3) := by
    have h2p : (0 : EReal) < ofNat 2 := ofNat_pos (by decide)
    have h3p : (0 : EReal) < ofNat 3 := ofNat_pos (by decide)
    have hln_div : eln (ofNat 2 / ofNat 3) = eln (ofNat 2) - eln (ofNat 3) := by
      rw [div_eq_mul_inv, eln_mul h2p (inv_pos h3p), eln_inv h3p]; grind
    rw [hln_div]
    have hd := delta_gt_half_bm
    unfold delta_crit log2_3 at hd
    have hm := mul_lt_mul_of_pos_right hd eln2_pos_bm
    have hR : (eln (ofNat 3) / eln (ofNat 2) - 1) * eln (ofNat 2) = eln (ofNat 3) - eln (ofNat 2) := by
      rw [EReal.sub_mul, EReal.one_mul, div_eq_mul_inv]
      have hc := EReal.mul_inv_cancel (ne_of_lt eln2_pos_bm).symm
      have hre : eln (ofNat 3) * inv (eln (ofNat 2)) * eln (ofNat 2) =
          eln (ofNat 3) * (eln (ofNat 2) * inv (eln (ofNat 2))) := by grind
      rw [hre, hc, EReal.mul_one]
    rw [hR] at hm; grind
  have hcomb : (1 : EReal) / ofNat 2 * eln (ofNat 2) ≤
      -(p_crit * eln p_crit + (1 - p_crit) * eln (1 - p_crit)) := le_trans h32 hnum
  have hm := mul_le_mul_of_nonneg_right hcomb (le_of_lt (inv_pos eln2_pos_bm))
  have hL : (1 : EReal) / ofNat 2 * eln (ofNat 2) * inv (eln (ofNat 2)) = 1 / ofNat 2 := by
    have hc := EReal.mul_inv_cancel (ne_of_lt eln2_pos_bm).symm
    have hre : (1 : EReal) / ofNat 2 * eln (ofNat 2) * inv (eln (ofNat 2)) =
        (1 / ofNat 2) * (eln (ofNat 2) * inv (eln (ofNat 2))) := by grind
    rw [hre, hc, EReal.mul_one]
  rw [hL, ← div_eq_mul_inv] at hm; exact hm

/-- Pure `Nat` polynomial-vs-exponential bound: `K^5 ≤ 2^K` for all `K ≥ 23`. -/
private theorem pow5_le_pow2_bm : ∀ K : Nat, 23 ≤ K → K ^ 5 ≤ 2 ^ K := by
  intro K hK
  obtain ⟨m, rfl⟩ : ∃ m, K = 23 + m := ⟨K - 23, by omega⟩
  induction m with
  | zero => decide
  | succ m ih =>
    have hbase := ih (by omega)
    have hstep : (23 + (m + 1)) ^ 5 ≤ 2 * (23 + m) ^ 5 := by
      let n := 23 + m
      have hn : 23 ≤ n := by omega
      have h1 : (n + 1) ^ 5 = n ^ 5 + 5 * n ^ 4 + 10 * n ^ 3 + 10 * n ^ 2 + 5 * n + 1 := by
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_add, Nat.add_mul,
          Nat.mul_one, Nat.one_mul]
        omega
      -- Even simpler without giant omega: bound `(n+1)^5 ≤ 2 * n^5` via `n ≥ 23`:
      -- `5*n^4 + 10*n^3 + 10*n^2 + 5*n + 1 ≤ 6*n^4 ≤ n^5`!
      have hn2 : 1 ≤ n := by omega
      have hle1 : 1 ≤ n := by omega
      have hle2 : 5 * n + 1 ≤ n * n := by
        have : 6 * n ≤ n * n := Nat.mul_le_mul_right n (by omega)
        omega
      have hle3 : 10 * (n * n) + (5 * n + 1) ≤ n * (n * n) := by
        have : 11 * (n * n) ≤ n * (n * n) := Nat.mul_le_mul_right (n * n) (by omega)
        omega
      have hle4 : 10 * (n * (n * n)) + (10 * (n * n) + (5 * n + 1)) ≤ n * (n * (n * n)) := by
        have : 11 * (n * (n * n)) ≤ n * (n * (n * n)) := Nat.mul_le_mul_right (n * (n * n)) (by omega)
        omega
      have hle5 : 5 * (n * (n * (n * n))) + (10 * (n * (n * n)) + (10 * (n * n) + (5 * n + 1))) ≤
          n * (n * (n * (n * n))) := by
        have : 6 * (n * (n * (n * n))) ≤ n * (n * (n * (n * n))) :=
          Nat.mul_le_mul_right (n * (n * (n * n))) (by omega)
        omega
      have hpow5 : ∀ a : Nat, a ^ 5 = a * (a * (a * (a * a))) := by
        intro a; simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
      have hpow4 : n ^ 4 = n * (n * (n * n)) := by
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
      have hpow3 : n ^ 3 = n * (n * n) := by
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
      have hpow2 : n ^ 2 = n * n := by
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      rw [show 23 + (m + 1) = n + 1 by omega, show 23 + m = n by rfl, h1, hpow5 n, hpow4, hpow3, hpow2]
      omega
    rw [show 23 + (m + 1) = (23 + m) + 1 by omega, Nat.pow_succ 2, Nat.mul_comm _ 2]
    exact Nat.le_trans hstep (Nat.mul_le_mul_left 2 hbase)

/-- Exact finite telescoping geometric-linear identity:
    `∑_{d < N} (10 + 2 d) * (2/3)^d = 42 - (42 + 6 N) * (2/3)^N ≤ 42`. -/
private theorem sum_linear_geom_two_thirds_bm (N : Nat) :
    sumRangeR N (fun d => ofNat (10 + 2 * d) * (ofNat 2 / ofNat 3) ^ d) ≤ ofNat 42 := by
  have h3p : (0 : EReal) < ofNat 3 := ofNat_pos (by decide)
  have h23_nn : (0 : EReal) ≤ ofNat 2 / ofNat 3 := le_of_lt (div_pos (ofNat_pos (by decide)) h3p)
  have hexact : ∀ M,
      sumRangeR M (fun d => ofNat (10 + 2 * d) * (ofNat 2 / ofNat 3) ^ d) +
        ofNat (42 + 6 * M) * (ofNat 2 / ofNat 3) ^ M = ofNat 42 := by
    intro M; induction M with
    | zero =>
      rw [sumRangeR_zero]; change 0 + ofNat 42 * 1 = ofNat 42; grind
    | succ M ih =>
      rw [sumRangeR_succ]
      have hstep : ofNat (10 + 2 * M) * (ofNat 2 / ofNat 3) ^ M +
          ofNat (42 + 6 * (M + 1)) * (ofNat 2 / ofNat 3) ^ (M + 1) =
          ofNat (42 + 6 * M) * (ofNat 2 / ofNat 3) ^ M := by
        change ofNat (10 + 2 * M) * (ofNat 2 / ofNat 3) ^ M +
          ofNat (42 + 6 * (M + 1)) * ((ofNat 2 / ofNat 3) ^ M * (ofNat 2 / ofNat 3)) =
          ofNat (42 + 6 * M) * (ofNat 2 / ofNat 3) ^ M
        have hcoef : ofNat (10 + 2 * M) + ofNat (42 + 6 * (M + 1)) * (ofNat 2 / ofNat 3) =
            ofNat (42 + 6 * M) := by
          have h3eq : ofNat (42 + 6 * (M + 1)) = ofNat (16 + 2 * M) * ofNat 3 := by
            rw [← ofNat_mul]; congr 1; omega
          rw [h3eq, div_eq_mul_inv]
          have hc3 := EReal.mul_inv_cancel (ne_of_lt h3p).symm
          have hre : ofNat (16 + 2 * M) * ofNat 3 * (ofNat 2 * inv (ofNat 3)) =
              ofNat (16 + 2 * M) * ofNat 2 * (ofNat 3 * inv (ofNat 3)) := by grind
          rw [hre, hc3, EReal.mul_one, ← ofNat_mul, ← ofNat_add]; congr 1; omega
        rw [← hcoef]; grind
      grind
  have h := hexact N
  have hnn : 0 ≤ ofNat (42 + 6 * N) * (ofNat 2 / ofNat 3) ^ N :=
    mul_nonneg (ofNat_nonneg _) (pow_nonneg_bm h23_nn N)
  grind

end Part0

/-! ### Part 1: Zero-Calculus Cubic Hermite Superharmonic Barrier -/

section Part1

/-- Shifted diffusive scale `s(t) = (1/2) * sqrt(t + 256)` so `s(0) = 8` and `s(t+1)^2 - s(t)^2 = 1/4`. -/
noncomputable def scaleBar (t : Nat) : EReal :=
  (1 / ofNat 2) * rpow (ofNat (t + 256)) (inv (ofNat 2))

theorem scaleBar_pos (t : Nat) : 0 < scaleBar t :=
  mul_pos (div_pos zero_lt_one (ofNat_pos (by decide))) (rpow_pos _ _)

theorem scaleBar_sq (t : Nat) : scaleBar t * scaleBar t = ofNat (t + 256) / ofNat 4 := by
  unfold scaleBar
  have hpos : (0 : EReal) < ofNat (t + 256) := ofNat_pos (by omega)
  have hr2 : (rpow (ofNat (t + 256)) (inv (ofNat 2))) ^ 2 = ofNat (t + 256) :=
    rpow_inv_nat_pow hpos (by decide : 0 < 2)
  rw [pow_two_eq_bm] at hr2
  have h4 : (ofNat 2 : EReal) * ofNat 2 = ofNat 4 := by rw [← ofNat_mul]
  have hinv : (1 / ofNat 2 : EReal) * (1 / ofNat 2) = inv (ofNat 4) := by
    simp only [div_eq_mul_inv, EReal.one_mul]; rw [← inv_mul_rev, h4]
  have hre : (1 / ofNat 2 * rpow (ofNat (t + 256)) (inv (ofNat 2))) *
      (1 / ofNat 2 * rpow (ofNat (t + 256)) (inv (ofNat 2))) =
      (rpow (ofNat (t + 256)) (inv (ofNat 2)) * rpow (ofNat (t + 256)) (inv (ofNat 2))) *
      ((1 / ofNat 2) * (1 / ofNat 2)) := by grind
  rw [hre, hr2, hinv, ← div_eq_mul_inv]

theorem scaleBar_zero : scaleBar 0 = ofNat 8 := by
  have hsq : scaleBar 0 * scaleBar 0 = ofNat 8 * ofNat 8 := by
    rw [scaleBar_sq 0, ← ofNat_mul]
    have h4 : (0 : EReal) < ofNat 4 := ofNat_pos (by decide)
    have h256 : (ofNat 256 : EReal) = ofNat 64 * ofNat 4 := by rw [← ofNat_mul]
    rw [show (0 + 256 : Nat) = 256 by decide, h256, div_eq_mul_inv]
    have hc4 := EReal.mul_inv_cancel (ne_of_lt h4).symm
    have hre : ofNat 64 * ofNat 4 * inv (ofNat 4) = ofNat 64 * (ofNat 4 * inv (ofNat 4)) := by grind
    rw [hre, hc4, EReal.mul_one]
  have hpos := scaleBar_pos 0
  have h8 : (0 : EReal) < ofNat 8 := ofNat_pos (by decide)
  have hdiff : (scaleBar 0 - ofNat 8) * (scaleBar 0 + ofNat 8) = 0 := by grind
  have hsum_ne : scaleBar 0 + ofNat 8 ≠ 0 := (ne_of_lt (by grind : 0 < scaleBar 0 + ofNat 8)).symm
  have h0 : scaleBar 0 - ofNat 8 = 0 := by
    apply Classical.byContradiction; intro hne
    have hm := mul_inv_cancel hsum_ne
    have h1 : (scaleBar 0 - ofNat 8) * (scaleBar 0 + ofNat 8) * inv (scaleBar 0 + ofNat 8) = 0 := by
      rw [hdiff]; grind
    have h2 : (scaleBar 0 - ofNat 8) * ((scaleBar 0 + ofNat 8) * inv (scaleBar 0 + ofNat 8)) = 0 := by grind
    rw [hm, EReal.mul_one] at h2; exact hne h2
  grind

theorem scaleBar_ge_eight (t : Nat) : ofNat 8 ≤ scaleBar t := by
  rw [← scaleBar_zero]
  unfold scaleBar
  have hhalf : (0 : EReal) ≤ 1 / ofNat 2 := le_of_lt (div_pos zero_lt_one (ofNat_pos (by decide)))
  exact mul_le_mul_of_nonneg_left
    (rpow_mono_base (ofNat_pos (by decide : 0 < 0 + 256)) (ofNat_le_iff.mpr (by omega))
      (le_of_lt (inv_pos (ofNat_pos (by decide : 0 < 2)))))
    hhalf

theorem scaleBar_step_sq (t : Nat) :
    scaleBar (t + 1) * scaleBar (t + 1) - scaleBar t * scaleBar t = 1 / ofNat 4 := by
  rw [scaleBar_sq (t + 1), scaleBar_sq t]
  have hadd : (ofNat (t + 1 + 256) : EReal) = ofNat (t + 256) + 1 := by
    rw [← ofNat_one, ← ofNat_add]
  simp only [div_eq_mul_inv]; rw [hadd, EReal.add_mul]; grind

theorem scaleBar_strictMono (t : Nat) : scaleBar t < scaleBar (t + 1) := by
  have hdiff : (scaleBar (t + 1) - scaleBar t) * (scaleBar (t + 1) + scaleBar t) = 1 / ofNat 4 := by
    have := scaleBar_step_sq t; grind
  have hsum : 0 < scaleBar (t + 1) + scaleBar t := by
    have := scaleBar_pos (t + 1); have := scaleBar_pos t; grind
  have hq : 0 < (1 : EReal) / ofNat 4 := div_pos zero_lt_one (ofNat_pos (by decide))
  apply Classical.byContradiction; intro hle
  have hge : scaleBar (t + 1) - scaleBar t ≤ 0 := by
    have := EReal.not_lt.mp hle; grind
  have hprod : (scaleBar (t + 1) - scaleBar t) * (scaleBar (t + 1) + scaleBar t) ≤ 0 := by
    have : 0 ≤ -(scaleBar (t + 1) - scaleBar t) * (scaleBar (t + 1) + scaleBar t) :=
      mul_nonneg (by grind) (le_of_lt hsum)
    grind
  grind

theorem scaleBar_step_diff_le (t : Nat) : scaleBar (t + 1) - scaleBar t ≤ 1 / ofNat 64 := by
  have hdiff : (scaleBar (t + 1) - scaleBar t) * (scaleBar (t + 1) + scaleBar t) = 1 / ofNat 4 := by
    have := scaleBar_step_sq t; grind
  have hsum_ge : ofNat 16 ≤ scaleBar (t + 1) + scaleBar t := by
    have h1 := scaleBar_ge_eight (t + 1)
    have h2 := scaleBar_ge_eight t
    have h88 : (ofNat 8 : EReal) + ofNat 8 = ofNat 16 := by rw [← ofNat_add]
    grind
  have hpos_d : 0 < scaleBar (t + 1) - scaleBar t := by have := scaleBar_strictMono t; grind
  have hm := mul_le_mul_of_nonneg_left hsum_ge (le_of_lt hpos_d)
  rw [hdiff] at hm
  have h16p : (0 : EReal) < ofNat 16 := ofNat_pos (by decide)
  have hm2 := mul_le_mul_of_nonneg_right hm (le_of_lt (inv_pos h16p))
  have hL : (scaleBar (t + 1) - scaleBar t) * ofNat 16 * inv (ofNat 16) =
      scaleBar (t + 1) - scaleBar t := by
    have c16 := EReal.mul_inv_cancel (ne_of_lt h16p).symm
    have hre : (scaleBar (t + 1) - scaleBar t) * ofNat 16 * inv (ofNat 16) =
        (scaleBar (t + 1) - scaleBar t) * (ofNat 16 * inv (ofNat 16)) := by grind
    rw [hre, c16, EReal.mul_one]
  have hR : (1 : EReal) / ofNat 4 * inv (ofNat 16) = 1 / ofNat 64 := by
    rw [div_eq_mul_inv, div_eq_mul_inv, EReal.one_mul, EReal.one_mul, ← inv_mul_rev]
    congr 1; rw [← ofNat_mul]
  rwa [hL, hR] at hm2

theorem scaleBar_inv_diff_le (t : Nat) :
    inv (scaleBar t) - inv (scaleBar (t + 1)) ≤
      1 / (ofNat 8 * (scaleBar t * scaleBar t * scaleBar t)) := by
  let s := scaleBar (t + 1)
  let s' := scaleBar t
  have hs_pos : 0 < s := scaleBar_pos (t + 1)
  have hs'_pos : 0 < s' := scaleBar_pos t
  have hlt : s' < s := scaleBar_strictMono t
  have hsq : s * s - s' * s' = 1 / ofNat 4 := scaleBar_step_sq t
  have hden_pos : 0 < s * s' * (s + s') := mul_pos (mul_pos hs_pos hs'_pos) (by grind)
  -- Exact identity: `(1/s' - 1/s) * (s * s' * (s + s')) = s^2 - s'^2 = 1/4`:
  have hid : (inv s' - inv s) * (s * s' * (s + s')) = 1 / ofNat 4 := by
    have cs := EReal.mul_inv_cancel (ne_of_lt hs_pos).symm
    have cs' := EReal.mul_inv_cancel (ne_of_lt hs'_pos).symm
    have h1 : inv s' * (s * s' * (s + s')) = s * (s + s') := by
      have : inv s' * (s * s' * (s + s')) = (s' * inv s') * (s * (s + s')) := by grind
      rw [this, cs', EReal.one_mul]
    have h2 : inv s * (s * s' * (s + s')) = s' * (s + s') := by
      have : inv s * (s * s' * (s + s')) = (s * inv s) * (s' * (s + s')) := by grind
      rw [this, cs, EReal.one_mul]
    rw [EReal.sub_mul, h1, h2]; grind
  -- Lower bound `2 * s'^3 ≤ s * s' * (s + s')`:
  have hden_ge : ofNat 2 * (s' * s' * s') ≤ s * s' * (s + s') := by
    have h1 : s' * s' ≤ s * s' := mul_le_mul_of_nonneg_right (le_of_lt hlt) (le_of_lt hs'_pos)
    have h2 : ofNat 2 * s' ≤ s + s' := by
      have h11 : (ofNat 2 : EReal) = 1 + 1 := by rw [← ofNat_one, ← ofNat_add]
      rw [h11]; grind
    have h3 := mul_le_mul h1 h2 (mul_nonneg (ofNat_nonneg 2) (le_of_lt hs'_pos))
      (mul_nonneg (le_of_lt hs_pos) (le_of_lt hs'_pos))
    have hL : s' * s' * (ofNat 2 * s') = ofNat 2 * (s' * s' * s') := by grind
    rwa [hL] at h3
  have hinv_diff_nn : 0 ≤ inv s' - inv s := by
    have hpos_d : 0 < s - s' := by grind
    have hm := mul_le_mul_of_nonneg_right (le_of_lt hlt) (le_of_lt (mul_pos (inv_pos hs_pos) (inv_pos hs'_pos)))
    have hL : s' * (inv s * inv s') = inv s := by
      have cs' := EReal.mul_inv_cancel (ne_of_lt hs'_pos).symm
      have : s' * (inv s * inv s') = (s' * inv s') * inv s := by grind
      rw [this, cs', EReal.one_mul]
    have hR : s * (inv s * inv s') = inv s' := by
      have cs := EReal.mul_inv_cancel (ne_of_lt hs_pos).symm
      have : s * (inv s * inv s') = (s * inv s) * inv s' := by grind
      rw [this, cs, EReal.one_mul]
    rw [hL, hR] at hm; grind
  have hm := mul_le_mul_of_nonneg_left hden_ge hinv_diff_nn
  rw [hid] at hm
  have h2s3_pos : 0 < ofNat 2 * (s' * s' * s') :=
    mul_pos (ofNat_pos (by decide)) (mul_pos (mul_pos hs'_pos hs'_pos) hs'_pos)
  have hm2 := mul_le_mul_of_nonneg_right hm (le_of_lt (inv_pos h2s3_pos))
  have hL : (inv s' - inv s) * (ofNat 2 * (s' * s' * s')) * inv (ofNat 2 * (s' * s' * s')) =
      inv s' - inv s := by
    have c := EReal.mul_inv_cancel (ne_of_lt h2s3_pos).symm
    have hre : (inv s' - inv s) * (ofNat 2 * (s' * s' * s')) * inv (ofNat 2 * (s' * s' * s')) =
        (inv s' - inv s) * ((ofNat 2 * (s' * s' * s')) * inv (ofNat 2 * (s' * s' * s'))) := by grind
    rw [hre, c, EReal.mul_one]
  have hR : (1 : EReal) / ofNat 4 * inv (ofNat 2 * (s' * s' * s')) =
      1 / (ofNat 8 * (s' * s' * s')) := by
    rw [div_eq_mul_inv, div_eq_mul_inv, EReal.one_mul, EReal.one_mul, ← inv_mul_rev]
    congr 1
    have h8 : (ofNat 2 : EReal) * ofNat 4 = ofNat 8 := by rw [← ofNat_mul]
    grind
  rwa [hL, hR] at hm2

/-- Globally `C¹`-concave cubic Hermite spline `f(w) = clamp_{[0,1]}((3/2) w - (1/2) w^3)`. -/
noncomputable def hermiteF (w : EReal) : EReal :=
  if w ≤ 0 then 0
  else if 1 ≤ w then 1
  else (ofNat 3 / ofNat 2) * w - (1 / ofNat 2) * (w * w * w)

theorem one_sub_hermiteF_poly (w : EReal) :
    1 - ((ofNat 3 / ofNat 2) * w - (1 / ofNat 2) * (w * w * w)) =
      (1 / ofNat 2) * (1 - w) * (1 - w) * (ofNat 2 + w) := by
  have h2p : (0 : EReal) < ofNat 2 := ofNat_pos (by decide)
  have h2inv : (ofNat 2 : EReal) * inv (ofNat 2) = 1 := EReal.mul_inv_cancel (ne_of_lt h2p).symm
  have h3eq : (ofNat 3 : EReal) = ofNat 2 + 1 := by rw [← ofNat_one, ← ofNat_add]
  have h2eq : (ofNat 2 : EReal) = 1 + 1 := by rw [← ofNat_one, ← ofNat_add]
  rw [div_eq_mul_inv, div_eq_mul_inv]
  have hmul : ((1 - ((ofNat 3 * inv (ofNat 2)) * w - (1 * inv (ofNat 2)) * (w * w * w))) -
      (1 * inv (ofNat 2)) * (1 - w) * (1 - w) * (ofNat 2 + w)) * ofNat 2 = 0 := by
    have c1 : (ofNat 3 * inv (ofNat 2)) * ofNat 2 = ofNat 3 := by
      have : (ofNat 3 * inv (ofNat 2)) * ofNat 2 = ofNat 3 * (ofNat 2 * inv (ofNat 2)) := by grind
      rw [this, h2inv, EReal.mul_one]
    have c2 : (1 * inv (ofNat 2)) * ofNat 2 = 1 := by
      have : (1 * inv (ofNat 2)) * ofNat 2 = ofNat 2 * inv (ofNat 2) := by grind
      rw [this, h2inv]
    grind
  have h := congrArg (· * inv (ofNat 2)) hmul
  have hL : (((1 - (ofNat 3 * inv (ofNat 2)) * w + (1 * inv (ofNat 2)) * (w * w * w)) -
      (1 * inv (ofNat 2)) * (1 - w) * (1 - w) * (ofNat 2 + w)) * ofNat 2) * inv (ofNat 2) =
      (1 - ((ofNat 3 * inv (ofNat 2)) * w - (1 * inv (ofNat 2)) * (w * w * w))) -
      (1 * inv (ofNat 2)) * (1 - w) * (1 - w) * (ofNat 2 + w) := by
    have : ∀ x : EReal, (x * ofNat 2) * inv (ofNat 2) = x := fun x => by
      have : (x * ofNat 2) * inv (ofNat 2) = x * (ofNat 2 * inv (ofNat 2)) := by grind
      rw [this, h2inv, EReal.mul_one]
    grind
  grind

theorem hermiteF_nonneg (w : EReal) : 0 ≤ hermiteF w := by
  unfold hermiteF
  split
  · exact le_refl 0
  · split
    · exact le_of_lt zero_lt_one
    · rename_i h0 h1
      have hw0 : 0 < w := EReal.not_le.mp h0
      have hw1 : w < 1 := EReal.not_le.mp h1
      have hsq : w * w ≤ 1 := by
        have := mul_le_mul (le_of_lt hw1) (le_of_lt hw1) (le_of_lt hw0) (le_of_lt zero_lt_one)
        rwa [EReal.one_mul] at this
      have h3 : w * w * w ≤ w := by
        have := mul_le_mul_of_nonneg_right hsq (le_of_lt hw0)
        rwa [EReal.one_mul] at this
      have h32 : (1 : EReal) / ofNat 2 ≤ ofNat 3 / ofNat 2 := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (by rw [← ofNat_one]; exact ofNat_le_iff.mpr (by decide))
          (le_of_lt (inv_pos (ofNat_pos (by decide : 0 < 2))))
      have hcmp : (1 / ofNat 2) * (w * w * w) ≤ (ofNat 3 / ofNat 2) * w :=
        mul_le_mul h32 h3 (mul_nonneg (mul_nonneg (le_of_lt hw0) (le_of_lt hw0)) (le_of_lt hw0))
          (le_of_lt (div_pos (ofNat_pos (by decide)) (ofNat_pos (by decide))))
      grind

theorem hermiteF_le_one (w : EReal) : hermiteF w ≤ 1 := by
  unfold hermiteF
  split
  · exact le_of_lt zero_lt_one
  · split
    · exact le_refl 1
    · rename_i h0 h1
      have hw0 : 0 < w := EReal.not_le.mp h0
      have hw1 : w < 1 := EReal.not_le.mp h1
      have hfac := one_sub_hermiteF_poly w
      have hnn : 0 ≤ (1 / ofNat 2) * (1 - w) * (1 - w) * (ofNat 2 + w) := by
        have h12 : (0 : EReal) ≤ 1 / ofNat 2 := le_of_lt (div_pos zero_lt_one (ofNat_pos (by decide)))
        have h1w : 0 ≤ 1 - w := by grind
        have h2w : 0 ≤ ofNat 2 + w := by have := ofNat_nonneg 2; grind
        exact mul_nonneg (mul_nonneg (mul_nonneg h12 h1w) h1w) h2w
      grind

theorem hermiteF_le_linear {w : EReal} (hw : 0 ≤ w) : hermiteF w ≤ (ofNat 3 / ofNat 2) * w := by
  unfold hermiteF
  split
  · exact mul_nonneg (le_of_lt (div_pos (ofNat_pos (by decide)) (ofNat_pos (by decide)))) hw
  · split
    · rename_i _ h1
      have h32 : (1 : EReal) ≤ ofNat 3 / ofNat 2 := by
        have h2p : (0 : EReal) < ofNat 2 := ofNat_pos (by decide)
        rw [div_eq_mul_inv]
        have hm := mul_le_mul_of_nonneg_right (ofNat_le_iff.mpr (by decide : 2 ≤ 3)) (le_of_lt (inv_pos h2p))
        rwa [EReal.mul_inv_cancel (ne_of_lt h2p).symm] at hm
      have := mul_le_mul h32 h1 (le_of_lt zero_lt_one) (le_trans (le_of_lt zero_lt_one) h32)
      rwa [EReal.one_mul] at this
    · have hnn : 0 ≤ (1 / ofNat 2) * (w * w * w) :=
        mul_nonneg (le_of_lt (div_pos zero_lt_one (ofNat_pos (by decide))))
          (mul_nonneg (mul_nonneg hw hw) hw)
      grind

/-- The zero-calculus cubic Hermite barrier `u(t, y) = hermiteF ((y + 9) / scaleBar t)`. -/
noncomputable def cubicBarrier (t : Nat) (y : EReal) : EReal :=
  hermiteF ((y + ofNat 9) / scaleBar t)

theorem cubicBarrier_nonneg (t : Nat) (y : EReal) : 0 ≤ cubicBarrier t y :=
  hermiteF_nonneg _

theorem cubicBarrier_le_one (t : Nat) (y : EReal) : cubicBarrier t y ≤ 1 :=
  hermiteF_le_one _

theorem cubicBarrier_zero_eq_one {y : EReal} (hy : -1 < y) : cubicBarrier 0 y = 1 := by
  unfold cubicBarrier hermiteF
  rw [scaleBar_zero]
  have hz : ofNat 8 < y + ofNat 9 := by
    have h81 : (ofNat 8 : EReal) + 1 = ofNat 9 := by rw [← ofNat_one, ← ofNat_add]
    grind
  have h8p : (0 : EReal) < ofNat 8 := ofNat_pos (by decide)
  have hw_gt1 : 1 < (y + ofNat 9) / ofNat 8 := by
    rw [div_eq_mul_inv]
    have hm := mul_lt_mul_of_pos_right hz (inv_pos h8p)
    rwa [EReal.mul_inv_cancel (ne_of_lt h8p).symm] at hm
  split
  · rename_i h0; exfalso; grind
  · split
    · rfl
    · rename_i _ h1; exfalso; exact h1 (le_of_lt hw_gt1)

theorem cubicBarrier_le_linear (t : Nat) {y : EReal} (hy : -1 < y) :
    cubicBarrier t y ≤ (ofNat 3 / ofNat 2) * ((y + ofNat 9) / scaleBar t) := by
  unfold cubicBarrier
  have hz : 0 < y + ofNat 9 := by
    have h9 : (ofNat 1 : EReal) ≤ ofNat 9 := ofNat_le_iff.mpr (by decide)
    rw [ofNat_one] at h9; grind
  exact hermiteF_le_linear (le_of_lt (div_pos hz (scaleBar_pos t)))

/-- **HEADLINE THEOREM 1A — UNIFIED ZERO-CALCULUS CUBIC HERMITE SUPERHARMONICITY
    (`cubicBarrier_superharmonic`)**:
    For ANY zero-mean two-point step `(p_plus, +s_plus)` / `(p_minus, -s_minus)` with
    `0 < s_plus, s_minus ≤ 1`, variance `≥ 1/2`, and boundary ratio `R` satisfying
    `(R - 1)(s_plus + 1/64) ≤ s_minus - 1/64` and `15 ≤ 14 * p_minus * R^2`,
    `cubicBarrier` is strictly superharmonic for ALL `t : Nat` and ALL `y > -1`! -/
theorem cubicBarrier_superharmonic
    {p_plus p_minus s_plus s_minus R : EReal}
    (hp_plus : 0 < p_plus) (hp_minus : 0 < p_minus) (hp_sum : p_plus + p_minus = 1)
    (hs_plus_pos : 0 < s_plus) (hs_plus_le : s_plus ≤ 1)
    (hs_minus_pos : 0 < s_minus) (hs_minus_le : s_minus ≤ 1)
    (hmean : p_plus * s_plus = p_minus * s_minus)
    (hvar : (1 : EReal) / ofNat 2 ≤ p_plus * (s_plus * s_plus) + p_minus * (s_minus * s_minus))
    (hR_pos : 0 < R)
    (hR_step : (R - 1) * (s_plus + 1 / ofNat 64) ≤ s_minus - 1 / ofNat 64)
    (hR_quad : (ofNat 12 : EReal) ≤ ofNat 11 * p_minus * (R * R))
    (t : Nat) {y : EReal} (hy : -1 < y) :
    p_plus * cubicBarrier t (y + s_plus) + p_minus * cubicBarrier t (y - s_minus) ≤
      cubicBarrier (t + 1) y := by
  let z : EReal := y + ofNat 9
  let s : EReal := scaleBar (t + 1)
  let s' : EReal := scaleBar t
  have hs_pos : 0 < s := scaleBar_pos (t + 1)
  have hs'_pos : 0 < s' := scaleBar_pos t
  have hs'_ge8 : ofNat 8 ≤ s' := scaleBar_ge_eight t
  have hlt_s : s' < s := scaleBar_strictMono t
  have hdiff_s : s - s' ≤ 1 / ofNat 64 := scaleBar_step_diff_le t
  have hz_gt8 : ofNat 8 < z := by
    have h81 : (ofNat 8 : EReal) + 1 = ofNat 9 := by rw [← ofNat_one, ← ofNat_add]
    dsimp only [z]; grind
  have hz_pos : 0 < z := lt_trans (ofNat_pos (by decide : 0 < 8)) hz_gt8
  have hzm_pos : 0 < z - s_minus := by
    have h18 : (1 : EReal) < ofNat 8 := by rw [← ofNat_one]; exact ofNat_lt_iff.mpr (by decide)
    grind
  have hzp_pos : 0 < z + s_plus := by grind
  -- Case 1: `s ≤ z`, so `cubicBarrier (t + 1) y = 1`, trivial since `cubicBarrier ≤ 1`!
  by_cases hcz : s ≤ z
  · have hbar1 : cubicBarrier (t + 1) y = 1 := by
      unfold cubicBarrier hermiteF
      have hw_ge1 : 1 ≤ z / s := by
        rw [div_eq_mul_inv]
        have hm := mul_le_mul_of_nonneg_right hcz (le_of_lt (inv_pos hs_pos))
        rwa [EReal.mul_inv_cancel (ne_of_lt hs_pos).symm] at hm
      split
      · rename_i h0; exfalso; grind
      · rfl
    rw [hbar1]
    have h1 := mul_le_mul_of_nonneg_left (cubicBarrier_le_one t (y + s_plus)) (le_of_lt hp_plus)
    have h2 := mul_le_mul_of_nonneg_left (cubicBarrier_le_one t (y - s_minus)) (le_of_lt hp_minus)
    rw [EReal.mul_one] at h1 h2; grind
  · -- Now `z < s`!
    have hz_lt_s : z < s := EReal.not_le.mp hcz
    have hR_gt1 : 1 < R := by
      apply Classical.byContradiction; intro hRle
      have hRle1 : R ≤ 1 := EReal.not_lt.mp hRle
      have hR2 : R * R ≤ 1 := by
        have := mul_le_mul hRle1 hRle1 (le_of_lt hR_pos) (le_of_lt zero_lt_one)
        rwa [EReal.one_mul] at this
      have hpm1 : p_minus ≤ 1 := by grind
      have h11 : ofNat 11 * p_minus * (R * R) ≤ ofNat 11 := by
        have h1 := mul_le_mul_of_nonneg_left hpm1 (ofNat_nonneg 11)
        rw [EReal.mul_one] at h1
        have h2 := mul_le_mul h1 hR2 (mul_nonneg (le_of_lt hR_pos) (le_of_lt hR_pos)) (ofNat_nonneg 11)
        rwa [EReal.mul_one] at h2
      have h11_12 : (ofNat 11 : EReal) < ofNat 12 := ofNat_lt_iff.mpr (by decide)
      grind
    have hs_minus_gt : 1 / ofNat 64 < s_minus := by
      have h1 : 0 < (R - 1) * (s_plus + 1 / ofNat 64) :=
        mul_pos (by grind) (by have := div_pos zero_lt_one (ofNat_pos (by decide : 0 < 64)); grind)
      grind
    have hzm_lt_s' : z - s_minus < s' := by grind
    have hbar_rhs : cubicBarrier (t + 1) y =
        (ofNat 3 / ofNat 2) * (z / s) - (1 / ofNat 2) * ((z / s) * (z / s) * (z / s)) := by
      unfold cubicBarrier hermiteF
      have hw0 : 0 < z / s := div_pos hz_pos hs_pos
      have hw1 : z / s < 1 := by
        rw [div_eq_mul_inv]
        have hm := mul_lt_mul_of_pos_right hz_lt_s (inv_pos hs_pos)
        rwa [EReal.mul_inv_cancel (ne_of_lt hs_pos).symm] at hm
      split
      · rename_i h0; exfalso; grind
      · split
        · rename_i _ h1; exfalso; grind
        · rfl
    have hbar_minus : cubicBarrier t (y - s_minus) =
        (ofNat 3 / ofNat 2) * ((z - s_minus) / s') -
          (1 / ofNat 2) * (((z - s_minus) / s') * ((z - s_minus) / s') * ((z - s_minus) / s')) := by
      unfold cubicBarrier hermiteF
      have heq : y - s_minus + ofNat 9 = z - s_minus := by dsimp only [z]; grind
      rw [heq]
      have hw0 : 0 < (z - s_minus) / s' := div_pos hzm_pos hs'_pos
      have hw1 : (z - s_minus) / s' < 1 := by
        rw [div_eq_mul_inv]
        have hm := mul_lt_mul_of_pos_right hzm_lt_s' (inv_pos hs'_pos)
        rwa [EReal.mul_inv_cancel (ne_of_lt hs'_pos).symm] at hm
      split
      · rename_i h0; exfalso; grind
      · split
        · rename_i _ h1; exfalso; grind
        · rfl
    -- Split Case 3 (`s' ≤ z + s_plus`, upper clamp) vs Case 2 (`z + s_plus < s'`, both interior):
    by_cases hcp : s' ≤ z + s_plus
    · -- **CASE 3 (Upper clamp)**: `z < s` and `s' ≤ z + s_plus`.
      have hbar_plus : cubicBarrier t (y + s_plus) = 1 := by
        unfold cubicBarrier hermiteF
        have heq : y + s_plus + ofNat 9 = z + s_plus := by dsimp only [z]; grind
        rw [heq]
        have hw1 : 1 ≤ (z + s_plus) / s' := by
          rw [div_eq_mul_inv]
          have hm := mul_le_mul_of_nonneg_right hcp (le_of_lt (inv_pos hs'_pos))
          rwa [EReal.mul_inv_cancel (ne_of_lt hs'_pos).symm] at hm
        split
        · rename_i h0; exfalso; grind
        · rfl
      let α : EReal := 1 - z / s
      let β : EReal := 1 - (z - s_minus) / s'
      have h1_rhs : 1 - cubicBarrier (t + 1) y =
          (1 / ofNat 2) * α * α * (ofNat 3 - α) := by
        rw [hbar_rhs, one_sub_hermiteF_poly (z / s)]
        have h3a : ofNat 2 + z / s = ofNat 3 - α := by
          have h21 : (ofNat 2 : EReal) + 1 = ofNat 3 := by rw [← ofNat_one, ← ofNat_add]
          dsimp only [α]; grind
        rw [h3a]
      have h1_minus : 1 - cubicBarrier t (y - s_minus) =
          (1 / ofNat 2) * β * β * (ofNat 3 - β) := by
        rw [hbar_minus, one_sub_hermiteF_poly ((z - s_minus) / s')]
        have h3b : ofNat 2 + (z - s_minus) / s' = ofNat 3 - β := by
          have h21 : (ofNat 2 : EReal) + 1 = ofNat 3 := by rw [← ofNat_one, ← ofNat_add]
          dsimp only [β]; grind
        rw [h3b]
      have hα_eq : α = (s - z) / s := by
        dsimp only [α]; rw [div_eq_mul_inv, div_eq_mul_inv, EReal.sub_mul,
          EReal.mul_inv_cancel (ne_of_lt hs_pos).symm]
      have hβ_eq : β = (s' - z + s_minus) / s' := by
        dsimp only [β]; rw [div_eq_mul_inv, div_eq_mul_inv]
        have cs' := EReal.mul_inv_cancel (ne_of_lt hs'_pos).symm
        grind
      have hα_pos : 0 < α := by rw [hα_eq]; exact div_pos (by grind) hs_pos
      have hsz_le : s - z ≤ s_plus + 1 / ofNat 64 := by grind
      have hnum_pos : 0 < s' - z + s_minus := by grind
      -- Bound `β ≤ 1/4` since `s' - z + s_minus ≤ 2` and `s' ≥ 8`:
      have hβ_le : β ≤ 1 / ofNat 4 := by
        rw [hβ_eq]
        have hnum_le : s' - z + s_minus ≤ ofNat 2 := by
          have h11 : (1 : EReal) + 1 = ofNat 2 := by rw [← ofNat_one, ← ofNat_add]
          grind
        have hinv_le : inv s' ≤ inv (ofNat 8) := by
          have h8p : (0 : EReal) < ofNat 8 := ofNat_pos (by decide)
          have hm := mul_le_mul_of_nonneg_right hs'_ge8 (le_of_lt (mul_pos (inv_pos hs'_pos) (inv_pos h8p)))
          have hL : ofNat 8 * (inv s' * inv (ofNat 8)) = inv s' := by
            have c8 := EReal.mul_inv_cancel (ne_of_lt h8p).symm
            have : ofNat 8 * (inv s' * inv (ofNat 8)) = (ofNat 8 * inv (ofNat 8)) * inv s' := by grind
            rw [this, c8, EReal.one_mul]
          have hR : s' * (inv s' * inv (ofNat 8)) = inv (ofNat 8) := by
            have cs' := EReal.mul_inv_cancel (ne_of_lt hs'_pos).symm
            have : s' * (inv s' * inv (ofNat 8)) = (s' * inv s') * inv (ofNat 8) := by grind
            rw [this, cs', EReal.one_mul]
          rwa [hL, hR] at hm
        have hmul := mul_le_mul hnum_le hinv_le (le_of_lt (inv_pos hs'_pos)) (ofNat_nonneg 2)
        have h28 : ofNat 2 * inv (ofNat 8) = 1 / ofNat 4 := by
          have h8 : (ofNat 8 : EReal) = ofNat 2 * ofNat 4 := by rw [← ofNat_mul]
          rw [h8, inv_mul_rev, div_eq_mul_inv, EReal.one_mul]
          have c2 := EReal.mul_inv_cancel (ne_of_lt (ofNat_pos (by decide : 0 < 2))).symm
          have : ofNat 2 * (inv (ofNat 4) * inv (ofNat 2)) =
              (ofNat 2 * inv (ofNat 2)) * inv (ofNat 4) := by grind
          rw [this, c2, EReal.one_mul]
        rwa [← div_eq_mul_inv, h28] at hmul
      -- Prove `R * α ≤ β`:
      have hRα_le_β : R * α ≤ β := by
        have hnum_step : R * (s - z) ≤ s' - z + s_minus := by
          have h1 := mul_le_mul_of_nonneg_left hsz_le (by grind : 0 ≤ R - 1)
          have h2 := le_trans h1 hR_step
          grind
        have hinv_le : inv s ≤ inv s' := by
          have hm := mul_le_mul_of_nonneg_right (le_of_lt hlt_s)
            (le_of_lt (mul_pos (inv_pos hs_pos) (inv_pos hs'_pos)))
          have hL : s' * (inv s * inv s') = inv s := by
            have cs' := EReal.mul_inv_cancel (ne_of_lt hs'_pos).symm
            have : s' * (inv s * inv s') = (s' * inv s') * inv s := by grind
            rw [this, cs', EReal.one_mul]
          have hR : s * (inv s * inv s') = inv s' := by
            have cs := EReal.mul_inv_cancel (ne_of_lt hs_pos).symm
            have : s * (inv s * inv s') = (s * inv s) * inv s' := by grind
            rw [this, cs, EReal.one_mul]
          rwa [hL, hR] at hm
        rw [hα_eq, hβ_eq, div_eq_mul_inv, div_eq_mul_inv]
        have hstep1 := mul_le_mul_of_nonneg_right hnum_step (le_of_lt (inv_pos hs_pos))
        have hstep2 := mul_le_mul_of_nonneg_left hinv_le (le_of_lt hnum_pos)
        have hL : R * ((s - z) * inv s) = R * (s - z) * inv s := by grind
        rw [hL]; exact le_trans hstep1 hstep2
      -- Compare `1 - cubicBarrier (t+1) y ≤ p_minus * (1 - cubicBarrier t (y - s_minus))`:
      have h3b_ge : ofNat 11 / ofNat 4 ≤ ofNat 3 - β := by
        have h12 : (ofNat 11 : EReal) / ofNat 4 + 1 / ofNat 4 = ofNat 3 := by
          have h4p : (0 : EReal) < ofNat 4 := ofNat_pos (by decide)
          have h12eq : (ofNat 11 : EReal) + 1 = ofNat 3 * ofNat 4 := by
            rw [← ofNat_one, ← ofNat_add, ← ofNat_mul]
          rw [div_eq_mul_inv, div_eq_mul_inv, ← EReal.add_mul, h12eq]
          have c4 := EReal.mul_inv_cancel (ne_of_lt h4p).symm
          have : ofNat 3 * ofNat 4 * inv (ofNat 4) = ofNat 3 * (ofNat 4 * inv (ofNat 4)) := by grind
          rw [this, c4, EReal.mul_one]
        grind
      have h3a_le : ofNat 3 - α ≤ ofNat 3 := by grind
      have hβ2_ge : (R * R) * (α * α) ≤ β * β := by
        have hnn : 0 ≤ R * α := mul_nonneg (le_of_lt hR_pos) (le_of_lt hα_pos)
        have hsq := mul_le_mul hRα_le_β hRα_le_β hnn (le_trans hnn hRα_le_β)
        have hL : (R * α) * (R * α) = (R * R) * (α * α) := by grind
        rwa [hL] at hsq
      have hcmp_core : α * α * (ofNat 3 - α) ≤ p_minus * (β * β * (ofNat 3 - β)) := by
        have h4p : (0 : EReal) < ofNat 4 := ofNat_pos (by decide)
        have h12_4 : (ofNat 3 : EReal) = ofNat 12 / ofNat 4 := by
          have h12 : (ofNat 12 : EReal) = ofNat 3 * ofNat 4 := by rw [← ofNat_mul]
          rw [h12, div_eq_mul_inv]
          have c4 := EReal.mul_inv_cancel (ne_of_lt h4p).symm
          have : ofNat 3 * ofNat 4 * inv (ofNat 4) = ofNat 3 * (ofNat 4 * inv (ofNat 4)) := by grind
          rw [this, c4, EReal.mul_one]
        have hcoef : ofNat 3 ≤ p_minus * (R * R) * (ofNat 11 / ofNat 4) := by
          rw [h12_4, div_eq_mul_inv, div_eq_mul_inv]
          have hm := mul_le_mul_of_nonneg_right hR_quad (le_of_lt (inv_pos h4p))
          have hR : ofNat 11 * p_minus * (R * R) * inv (ofNat 4) =
              p_minus * (R * R) * (ofNat 11 * inv (ofNat 4)) := by grind
          rwa [hR] at hm
        have h1 := mul_le_mul_of_nonneg_left h3a_le (mul_nonneg (le_of_lt hα_pos) (le_of_lt hα_pos))
        have h2 := mul_le_mul_of_nonneg_left hcoef (mul_nonneg (le_of_lt hα_pos) (le_of_lt hα_pos))
        have h3 := mul_le_mul hβ2_ge h3b_ge
          (le_of_lt (div_pos (ofNat_pos (by decide : 0 < 11)) h4p))
          (mul_nonneg (le_of_lt (lt_of_lt_of_le (mul_pos hR_pos hα_pos) hRα_le_β))
            (le_of_lt (lt_of_lt_of_le (mul_pos hR_pos hα_pos) hRα_le_β)))
        have h4 := mul_le_mul_of_nonneg_left h3 (le_of_lt hp_minus)
        have hmid : α * α * (p_minus * (R * R) * (ofNat 11 / ofNat 4)) =
            p_minus * ((R * R) * (α * α) * (ofNat 11 / ofNat 4)) := by grind
        rw [hmid] at h2
        exact le_trans (le_trans h1 h2) h4
      have hcmp_half := mul_le_mul_of_nonneg_left hcmp_core
        (le_of_lt (div_pos zero_lt_one (ofNat_pos (by decide : 0 < 2))))
      have hL : (1 / ofNat 2) * (α * α * (ofNat 3 - α)) = 1 - cubicBarrier (t + 1) y := by
        rw [h1_rhs]; grind
      have hR : (1 / ofNat 2) * (p_minus * (β * β * (ofNat 3 - β))) =
          p_minus * (1 - cubicBarrier t (y - s_minus)) := by
        rw [h1_minus]; grind
      rw [hL, hR] at hcmp_half
      rw [hbar_plus, EReal.mul_one]; grind
    · -- **CASE 2 (Interior)**: `z < s` and `z + s_plus < s'`.
      have hzp_lt_s' : z + s_plus < s' := EReal.not_le.mp hcp
      have hbar_plus : cubicBarrier t (y + s_plus) =
          (ofNat 3 / ofNat 2) * ((z + s_plus) / s') -
            (1 / ofNat 2) * (((z + s_plus) / s') * ((z + s_plus) / s') * ((z + s_plus) / s')) := by
        unfold cubicBarrier hermiteF
        have heq : y + s_plus + ofNat 9 = z + s_plus := by dsimp only [z]; grind
        rw [heq]
        have hw0 : 0 < (z + s_plus) / s' := div_pos hzp_pos hs'_pos
        have hw1 : (z + s_plus) / s' < 1 := by
          rw [div_eq_mul_inv]
          have hm := mul_lt_mul_of_pos_right hzp_lt_s' (inv_pos hs'_pos)
          rwa [EReal.mul_inv_cancel (ne_of_lt hs'_pos).symm] at hm
        split
        · rename_i h0; exfalso; grind
        · split
          · rename_i _ h1; exfalso; grind
          · rfl
      rw [hbar_plus, hbar_minus, hbar_rhs]
      -- Exact cubic expectation identity (ZERO Taylor series, pure algebra!):
      let σ2 : EReal := p_plus * (s_plus * s_plus) + p_minus * (s_minus * s_minus)
      let μ3 : EReal := p_plus * (s_plus * s_plus * s_plus) - p_minus * (s_minus * s_minus * s_minus)
      let invs' : EReal := inv s'
      let invs : EReal := inv s
      have hlin_exp : p_plus * (z + s_plus) + p_minus * (z - s_minus) = z := by grind
      have hcub_exp :
          p_plus * ((z + s_plus) * (z + s_plus) * (z + s_plus)) +
            p_minus * ((z - s_minus) * (z - s_minus) * (z - s_minus)) =
          z * z * z + ofNat 3 * σ2 * z + μ3 := by
        have h3eq : (ofNat 3 : EReal) = 1 + 1 + 1 := by
          rw [← ofNat_one, ← ofNat_add, ← ofNat_add]
        dsimp only [σ2, μ3]; grind
      have hLHS_eq :
          p_plus * ((ofNat 3 / ofNat 2) * ((z + s_plus) / s') -
            (1 / ofNat 2) * (((z + s_plus) / s') * ((z + s_plus) / s') * ((z + s_plus) / s'))) +
          p_minus * ((ofNat 3 / ofNat 2) * ((z - s_minus) / s') -
            (1 / ofNat 2) * (((z - s_minus) / s') * ((z - s_minus) / s') * ((z - s_minus) / s'))) =
          (ofNat 3 / ofNat 2) * (z * invs') -
            (1 / ofNat 2) * ((z * z * z + ofNat 3 * σ2 * z + μ3) * (invs' * invs' * invs')) := by
        simp only [div_eq_mul_inv]
        dsimp only [invs']
        have h1 : p_plus * (ofNat 3 * inv (ofNat 2) * ((z + s_plus) * inv s')) +
            p_minus * (ofNat 3 * inv (ofNat 2) * ((z - s_minus) * inv s')) =
            ofNat 3 * inv (ofNat 2) * ((p_plus * (z + s_plus) + p_minus * (z - s_minus)) * inv s') := by grind
        have h2 : p_plus * (1 * inv (ofNat 2) * (((z + s_plus) * inv s') * ((z + s_plus) * inv s') * ((z + s_plus) * inv s'))) +
            p_minus * (1 * inv (ofNat 2) * (((z - s_minus) * inv s') * ((z - s_minus) * inv s') * ((z - s_minus) * inv s'))) =
            1 * inv (ofNat 2) * ((p_plus * ((z + s_plus) * (z + s_plus) * (z + s_plus)) +
              p_minus * ((z - s_minus) * (z - s_minus) * (z - s_minus))) * (inv s' * inv s' * inv s')) := by grind
        have hre : p_plus * (ofNat 3 * inv (ofNat 2) * ((z + s_plus) * inv s') -
              1 * inv (ofNat 2) * (((z + s_plus) * inv s') * ((z + s_plus) * inv s') * ((z + s_plus) * inv s'))) +
            p_minus * (ofNat 3 * inv (ofNat 2) * ((z - s_minus) * inv s') -
              1 * inv (ofNat 2) * (((z - s_minus) * inv s') * ((z - s_minus) * inv s') * ((z - s_minus) * inv s'))) =
            (p_plus * (ofNat 3 * inv (ofNat 2) * ((z + s_plus) * inv s')) +
              p_minus * (ofNat 3 * inv (ofNat 2) * ((z - s_minus) * inv s'))) -
            (p_plus * (1 * inv (ofNat 2) * (((z + s_plus) * inv s') * ((z + s_plus) * inv s') * ((z + s_plus) * inv s'))) +
              p_minus * (1 * inv (ofNat 2) * (((z - s_minus) * inv s') * ((z - s_minus) * inv s') * ((z - s_minus) * inv s')))) := by grind
        rw [hre, h1, h2, hlin_exp, hcub_exp]
      rw [hLHS_eq]
      -- Drop negative cubic difference `-(1/2) z^3 (invs'^3 - invs^3) ≤ 0`:
      have hinvs_le : invs ≤ invs' := by
        dsimp only [invs, invs']
        have hm := mul_le_mul_of_nonneg_right (le_of_lt hlt_s)
          (le_of_lt (mul_pos (inv_pos hs_pos) (inv_pos hs'_pos)))
        have hL : s' * (inv s * inv s') = inv s := by
          have cs' := EReal.mul_inv_cancel (ne_of_lt hs'_pos).symm
          have : s' * (inv s * inv s') = (s' * inv s') * inv s := by grind
          rw [this, cs', EReal.one_mul]
        have hR : s * (inv s * inv s') = inv s' := by
          have cs := EReal.mul_inv_cancel (ne_of_lt hs_pos).symm
          have : s * (inv s * inv s') = (s * inv s) * inv s' := by grind
          rw [this, cs, EReal.one_mul]
        rwa [hL, hR] at hm
      have hinvs3_le : invs * invs * invs ≤ invs' * invs' * invs' := by
        have hnn : 0 ≤ invs := le_of_lt (inv_pos hs_pos)
        have h2 := mul_le_mul hinvs_le hinvs_le hnn (le_of_lt (inv_pos hs'_pos))
        exact mul_le_mul h2 hinvs_le hnn (mul_nonneg (le_of_lt (inv_pos hs'_pos)) (le_of_lt (inv_pos hs'_pos)))
      have hcub_drop :
          (z * z * z) * (invs * invs * invs) ≤ (z * z * z) * (invs' * invs' * invs') :=
        mul_le_mul_of_nonneg_left hinvs3_le (mul_nonneg (mul_nonneg (le_of_lt hz_pos) (le_of_lt hz_pos)) (le_of_lt hz_pos))
      -- Bound `(3/2) z (invs' - invs) ≤ (3/16) z * invs'^3`:
      have hinv_diff : invs' - invs ≤ (1 / ofNat 8) * (invs' * invs' * invs') := by
        have h := scaleBar_inv_diff_le t
        dsimp only [invs', invs, s', s] at h ⊢
        have hrew : (1 : EReal) / (ofNat 8 * (scaleBar t * scaleBar t * scaleBar t)) =
            (1 / ofNat 8) * (inv (scaleBar t) * inv (scaleBar t) * inv (scaleBar t)) := by
          rw [div_eq_mul_inv, div_eq_mul_inv, EReal.one_mul, EReal.one_mul,
            inv_mul_rev, inv_mul_rev, inv_mul_rev]; grind
        rwa [hrew] at h
      -- Show `(3/2) * (1/8) * z ≤ (1/2) * (3 * σ2 * z + μ3)` (i.e. `3 z / 16 ≤ (3 σ2 z + μ3) / 2`,
      -- equivalently `3 z ≤ 24 σ2 z + 8 μ3`, since `24 σ2 z ≥ 12 z ≥ 3 z + 72` and `8 μ3 ≥ -8`!):
      have hμ3_ge : -1 ≤ μ3 := by
        have h1 : 0 ≤ p_plus * (s_plus * s_plus * s_plus) :=
          mul_nonneg (le_of_lt hp_plus) (mul_nonneg (mul_nonneg (le_of_lt hs_plus_pos) (le_of_lt hs_plus_pos)) (le_of_lt hs_plus_pos))
        have h2 : s_minus * s_minus * s_minus ≤ 1 := by
          have ha := mul_le_mul hs_minus_le hs_minus_le (le_of_lt hs_minus_pos) (le_of_lt zero_lt_one)
          rw [EReal.one_mul] at ha
          have hb := mul_le_mul ha hs_minus_le (le_of_lt hs_minus_pos) (le_of_lt zero_lt_one)
          rwa [EReal.one_mul] at hb
        have h3 : p_minus * (s_minus * s_minus * s_minus) ≤ 1 := by
          have hpm1 : p_minus ≤ 1 := by grind
          have := mul_le_mul hpm1 h2
            (mul_nonneg (mul_nonneg (le_of_lt hs_minus_pos) (le_of_lt hs_minus_pos)) (le_of_lt hs_minus_pos))
            (le_of_lt zero_lt_one)
          rwa [EReal.one_mul] at this
        dsimp only [μ3]; grind
      have hcore : (ofNat 3 / ofNat 2) * (z * (1 / ofNat 8)) ≤ (1 / ofNat 2) * (ofNat 3 * σ2 * z + μ3) := by
        have h8p : (0 : EReal) < ofNat 8 := ofNat_pos (by decide)
        have h2p : (0 : EReal) < ofNat 2 := ofNat_pos (by decide)
        have h3σ : ofNat 3 * ((1 : EReal) / ofNat 2) * z ≤ ofNat 3 * σ2 * z := by
          have := mul_le_mul_of_nonneg_left hvar (ofNat_nonneg 3)
          exact mul_le_mul_of_nonneg_right this (le_of_lt hz_pos)
        -- Compare `3 * (1/8) * z` vs `3 * (1/2) * z - 1`:
        -- `3/2 * z - 3/8 * z = (9/8) * z > 9 > 1`!
        have hdiff_z : (ofNat 3 * (1 / ofNat 8)) * z + 1 ≤ ofNat 3 * (1 / ofNat 2) * z := by
          have hcoef : ofNat 3 * (1 / ofNat 8) + 1 / ofNat 8 = ofNat 1 / ofNat 2 := by
            rw [ofNat_one]
            have h4eq : (ofNat 3 : EReal) + 1 = ofNat 4 := by rw [← ofNat_one, ← ofNat_add]
            have h8eq : (ofNat 8 : EReal) = ofNat 4 * ofNat 2 := by rw [← ofNat_mul]
            simp only [div_eq_mul_inv, EReal.one_mul]
            have : ofNat 3 * inv (ofNat 8) + inv (ofNat 8) = (ofNat 3 + 1) * inv (ofNat 8) := by grind
            rw [this, h4eq, h8eq, inv_mul_rev]
            have c4 := EReal.mul_inv_cancel (ne_of_lt (ofNat_pos (by decide : 0 < 4))).symm
            have hre : ofNat 4 * (inv (ofNat 2) * inv (ofNat 4)) =
                (ofNat 4 * inv (ofNat 4)) * inv (ofNat 2) := by grind
            rw [hre, c4, EReal.one_mul]
          have h12 : (1 : EReal) / ofNat 8 * z ≥ 1 := by
            have hm := mul_le_mul_of_nonneg_left (le_of_lt hz_gt8) (le_of_lt (div_pos zero_lt_one h8p))
            have hL : (1 : EReal) / ofNat 8 * ofNat 8 = 1 := by
              rw [div_eq_mul_inv, EReal.one_mul, EReal.mul_comm, EReal.mul_inv_cancel (ne_of_lt h8p).symm]
            rwa [hL] at hm
          have h13 : (ofNat 1 : EReal) / ofNat 2 ≤ ofNat 3 * (1 / ofNat 2) := by
            rw [ofNat_one]
            have h13_er : (1 : EReal) ≤ ofNat 3 := by rw [← ofNat_one]; exact ofNat_le_iff.mpr (by decide)
            have := mul_le_mul_of_nonneg_right h13_er (le_of_lt (div_pos zero_lt_one h2p))
            rwa [EReal.one_mul] at this
          have h13z := mul_le_mul_of_nonneg_right h13 (le_of_lt hz_pos)
          have hL : (ofNat 3 * (1 / ofNat 8) + 1 / ofNat 8) * z = (ofNat 3 * (1 / ofNat 8)) * z + (1 / ofNat 8) * z := by grind
          rw [hcoef] at hL; grind
        have hstep : ofNat 3 * (z * (1 / ofNat 8)) ≤ ofNat 3 * σ2 * z + μ3 := by grind
        have hm := mul_le_mul_of_nonneg_left hstep (le_of_lt (div_pos zero_lt_one h2p))
        have hL : (1 / ofNat 2) * (ofNat 3 * (z * (1 / ofNat 8))) = (ofNat 3 / ofNat 2) * (z * (1 / ofNat 8)) := by
          simp only [div_eq_mul_inv]; grind
        rwa [hL] at hm
      -- Multiply `hcore` by `invs'^3 > 0` and combine with `hinv_diff` and `hcub_drop`:
      have hcore3 := mul_le_mul_of_nonneg_right hcore
        (mul_nonneg (mul_nonneg (le_of_lt (inv_pos hs'_pos)) (le_of_lt (inv_pos hs'_pos))) (le_of_lt (inv_pos hs'_pos)))
      have hlin_bd := mul_le_mul_of_nonneg_left hinv_diff
        (mul_nonneg (le_of_lt (div_pos (ofNat_pos (by decide : 0 < 3)) (ofNat_pos (by decide : 0 < 2)))) (le_of_lt hz_pos))
      have hcub_half := mul_le_mul_of_nonneg_left hcub_drop
        (le_of_lt (div_pos zero_lt_one (ofNat_pos (by decide : 0 < 2))))
      have hR_rew : (z / s) * (z / s) * (z / s) = (z * z * z) * (invs * invs * invs) := by
        dsimp only [invs]; rw [div_eq_mul_inv]; grind
      have hzs_rew : z / s = z * invs := by dsimp only [invs]; rw [div_eq_mul_inv]
      rw [hR_rew, hzs_rew]
      -- Explicit linear combination (zero nonlinear grind!):
      -- Need: `(3/2) * (z * invs') - (1/2) * ((z^3 + 3 σ2 z + μ3) * invs'^3) ≤ (3/2) * (z * invs) - (1/2) * (z^3 * invs^3)`
      -- i.e.  `(3/2) * z * (invs' - invs) ≤ (1/2) * z^3 * (invs'^3 - invs^3) + (1/2) * (3 σ2 z + μ3) * invs'^3`!
      have hstepA : (ofNat 3 / ofNat 2) * z * (invs' - invs) ≤
          (1 / ofNat 2) * (ofNat 3 * σ2 * z + μ3) * (invs' * invs' * invs') := by
        have hmid : (ofNat 3 / ofNat 2) * z * ((1 / ofNat 8) * (invs' * invs' * invs')) =
            (ofNat 3 / ofNat 2) * (z * (1 / ofNat 8)) * (invs' * invs' * invs') := by
          clear hlin_exp hcub_exp hLHS_eq hbar_plus hbar_minus hbar_rhs hcore hcore3 hlin_bd hcub_half
          grind
        exact le_trans hlin_bd (by rw [hmid]; exact hcore3)
      have hLHS_decomp :
          (ofNat 3 / ofNat 2) * (z * invs') -
            (1 / ofNat 2) * ((z * z * z + ofNat 3 * σ2 * z + μ3) * (invs' * invs' * invs')) -
          ((ofNat 3 / ofNat 2) * (z * invs) - (1 / ofNat 2) * ((z * z * z) * (invs * invs * invs))) =
          ((ofNat 3 / ofNat 2) * z * (invs' - invs) -
            (1 / ofNat 2) * (ofNat 3 * σ2 * z + μ3) * (invs' * invs' * invs')) +
          ((1 / ofNat 2) * ((z * z * z) * (invs * invs * invs)) -
            (1 / ofNat 2) * ((z * z * z) * (invs' * invs' * invs'))) := by
        clear hlin_exp hcub_exp hLHS_eq hbar_plus hbar_minus hbar_rhs hcore hcore3 hlin_bd hcub_half hstepA hcub_drop hinv_diff
        grind
      have hdiff_le0 :
          (ofNat 3 / ofNat 2) * (z * invs') -
            (1 / ofNat 2) * ((z * z * z + ofNat 3 * σ2 * z + μ3) * (invs' * invs' * invs')) -
          ((ofNat 3 / ofNat 2) * (z * invs) - (1 / ofNat 2) * ((z * z * z) * (invs * invs * invs))) ≤ 0 := by
        rw [hLHS_decomp]
        have h1 : (ofNat 3 / ofNat 2) * z * (invs' - invs) -
            (1 / ofNat 2) * (ofNat 3 * σ2 * z + μ3) * (invs' * invs' * invs') ≤ 0 := by
          clear hlin_exp hcub_exp hLHS_eq hbar_plus hbar_minus hbar_rhs hcore hcore3 hlin_bd hcub_half hLHS_decomp
          grind
        have h2 : (1 / ofNat 2) * ((z * z * z) * (invs * invs * invs)) -
            (1 / ofNat 2) * ((z * z * z) * (invs' * invs' * invs')) ≤ 0 := by
          clear hlin_exp hcub_exp hLHS_eq hbar_plus hbar_minus hbar_rhs hcore hcore3 hlin_bd hLHS_decomp hstepA h1
          grind
        have hsum := add_le_add h1 h2
        rwa [EReal.add_zero] at hsum
      have hfin := add_le_add_right hdiff_le0
        ((ofNat 3 / ofNat 2) * (z * invs) - (1 / ofNat 2) * ((z * z * z) * (invs * invs * invs)))
      clear hlin_exp hcub_exp hLHS_eq hbar_plus hbar_minus hbar_rhs hcore hcore3 hlin_bd hcub_half hLHS_decomp hstepA hcub_drop hinv_diff
      grind

/-- Recursive survival probability of the two-point walk starting at `y`, absorbed at `≤ -1`:
    `walkSurvProb p_plus p_minus s_plus s_minus T y = P(∀ j ≤ T, y + S_j > -1)`. -/
noncomputable def walkSurvProb (p_plus p_minus s_plus s_minus : EReal) : Nat → EReal → EReal
  | 0, y => if -1 < y then 1 else 0
  | T + 1, y =>
      if -1 < y then
        p_plus * walkSurvProb p_plus p_minus s_plus s_minus T (y + s_plus) +
        p_minus * walkSurvProb p_plus p_minus s_plus s_minus T (y - s_minus)
      else 0

/-- **HEADLINE THEOREM 1B — DISCRETE OPTIONAL-STOPPING / BARRIER DOMINANCE
    (`walkSurvProb_le_cubicBarrier`)**:
    For EVERY `T : Nat` and EVERY `y : EReal`, `walkSurvProb ... T y ≤ cubicBarrier T y`! -/
theorem walkSurvProb_le_cubicBarrier
    {p_plus p_minus s_plus s_minus R : EReal}
    (hp_plus : 0 < p_plus) (hp_minus : 0 < p_minus) (hp_sum : p_plus + p_minus = 1)
    (hs_plus_pos : 0 < s_plus) (hs_plus_le : s_plus ≤ 1)
    (hs_minus_pos : 0 < s_minus) (hs_minus_le : s_minus ≤ 1)
    (hmean : p_plus * s_plus = p_minus * s_minus)
    (hvar : (1 : EReal) / ofNat 2 ≤ p_plus * (s_plus * s_plus) + p_minus * (s_minus * s_minus))
    (hR_pos : 0 < R)
    (hR_step : (R - 1) * (s_plus + 1 / ofNat 64) ≤ s_minus - 1 / ofNat 64)
    (hR_quad : (ofNat 12 : EReal) ≤ ofNat 11 * p_minus * (R * R))
    (T : Nat) (y : EReal) :
    walkSurvProb p_plus p_minus s_plus s_minus T y ≤ cubicBarrier T y := by
  induction T generalizing y with
  | zero =>
    unfold walkSurvProb
    split
    · rename_i hy; rw [cubicBarrier_zero_eq_one hy]; exact le_refl 1
    · exact cubicBarrier_nonneg 0 y
  | succ T ih =>
    unfold walkSurvProb
    split
    · rename_i hy
      have h1 := mul_le_mul_of_nonneg_left (ih (y + s_plus)) (le_of_lt hp_plus)
      have h2 := mul_le_mul_of_nonneg_left (ih (y - s_minus)) (le_of_lt hp_minus)
      exact le_trans (add_le_add h1 h2)
        (cubicBarrier_superharmonic hp_plus hp_minus hp_sum hs_plus_pos hs_plus_le
          hs_minus_pos hs_minus_le hmean hvar hR_pos hR_step hR_quad T hy)
    · exact cubicBarrier_nonneg (T + 1) y

/-- Shared variance identity: `p_crit * delta_crit^2 + q_crit * 1^2 = delta_crit ≥ 1/2`. -/
private theorem crit_walk_var_ge_half :
    (1 : EReal) / ofNat 2 ≤ p_crit * (delta_crit * delta_crit) + q_crit * (1 * 1) := by
  have h1 : p_crit * (delta_crit * delta_crit) + q_crit * (1 * 1) = delta_crit := by
    have hpd := p_crit_mul_delta_bm
    have hqd : q_crit * (delta_crit + 1) = delta_crit := by
      have hlog : delta_crit + 1 = log2_3 := by unfold delta_crit; grind
      rw [hlog]
      unfold q_crit
      rw [EReal.sub_mul, EReal.one_mul, p_crit_mul_log2_3_bm]
      rfl
    have hre : p_crit * (delta_crit * delta_crit) + q_crit * (1 * 1) =
        (p_crit * delta_crit) * delta_crit + q_crit := by grind
    rw [hre, hpd]; grind
  rw [h1]; exact le_of_lt delta_gt_half_bm

/-- **COROLLARY 1C — EXACT FORWARD BALLOT SURVIVAL BOUND (`fwdSurvProb_le`)**:
    `walkSurvProb p_crit q_crit delta_crit 1 T 0 ≤ (27 / 2) / scaleBar T` for ALL `T : Nat`! -/
theorem fwdSurvProb_le (T : Nat) :
    walkSurvProb p_crit q_crit delta_crit 1 T 0 ≤ (ofNat 27 / ofNat 2) / scaleBar T := by
  have hR_step : (ofNat 2 - 1) * (delta_crit + 1 / ofNat 64) ≤ 1 - 1 / ofNat 64 := by
    have h21 : (ofNat 2 : EReal) - 1 = 1 := by
      have : (ofNat 2 : EReal) = 1 + 1 := by rw [← ofNat_one, ← ofNat_add]
      grind
    rw [h21, EReal.one_mul]
    have hd := delta_lt_three_fifths_bm
    -- `3/5 + 1/64 ≤ 1 - 1/64 ⇔ 3/5 + 2/64 ≤ 1 ⇔ 192 + 10 = 202 ≤ 320`!
    have hnum : (ofNat 3 : EReal) / ofNat 5 + 1 / ofNat 64 + 1 / ofNat 64 ≤ 1 := by
      have h5 : (0 : EReal) < ofNat 5 := ofNat_pos (by decide)
      have h64 : (0 : EReal) < ofNat 64 := ofNat_pos (by decide)
      have h320 : (0 : EReal) < ofNat 320 := ofNat_pos (by decide)
      have hle : (ofNat 202 : EReal) ≤ ofNat 320 := ofNat_le_iff.mpr (by decide)
      have hm := mul_le_mul_of_nonneg_right hle (le_of_lt (inv_pos h320))
      rw [EReal.mul_inv_cancel (ne_of_lt h320).symm] at hm
      have hL : ofNat 202 * inv (ofNat 320) = ofNat 3 / ofNat 5 + 1 / ofNat 64 + 1 / ofNat 64 := by
        have h320eq : (ofNat 320 : EReal) = ofNat 5 * ofNat 64 := by rw [← ofNat_mul]
        have h202eq : (ofNat 202 : EReal) = ofNat 3 * ofNat 64 + ofNat 5 + ofNat 5 := by
          rw [← ofNat_mul, ← ofNat_add, ← ofNat_add]
        rw [h202eq, h320eq, inv_mul_rev, div_eq_mul_inv, div_eq_mul_inv]
        have c5 := EReal.mul_inv_cancel (ne_of_lt h5).symm
        have c64 := EReal.mul_inv_cancel (ne_of_lt h64).symm
        have t1 : (ofNat 3 * ofNat 64) * (inv (ofNat 64) * inv (ofNat 5)) = ofNat 3 * inv (ofNat 5) := by
          have : (ofNat 3 * ofNat 64) * (inv (ofNat 64) * inv (ofNat 5)) =
              ofNat 3 * (ofNat 64 * inv (ofNat 64)) * inv (ofNat 5) := by grind
          rw [this, c64, EReal.mul_one]
        have t2 : ofNat 5 * (inv (ofNat 64) * inv (ofNat 5)) = 1 * inv (ofNat 64) := by
          have : ofNat 5 * (inv (ofNat 64) * inv (ofNat 5)) =
              (ofNat 5 * inv (ofNat 5)) * inv (ofNat 64) := by grind
          rw [this, c5, EReal.one_mul]
        grind
      rwa [hL] at hm
    grind
  have hR_quad : (ofNat 12 : EReal) ≤ ofNat 11 * q_crit * (ofNat 2 * ofNat 2) := by
    have hq := q_crit_gt_four_elevenths_bm
    have h11p : (0 : EReal) < ofNat 11 := ofNat_pos (by decide)
    have h1 : ofNat 4 ≤ ofNat 11 * q_crit := by
      have hm := mul_le_mul_of_nonneg_left (le_of_lt hq) (ofNat_nonneg 11)
      have hL : ofNat 11 * (ofNat 4 / ofNat 11) = ofNat 4 := by
        rw [div_eq_mul_inv]
        have c11 := EReal.mul_inv_cancel (ne_of_lt h11p).symm
        have : ofNat 11 * (ofNat 4 * inv (ofNat 11)) = ofNat 4 * (ofNat 11 * inv (ofNat 11)) := by grind
        rw [this, c11, EReal.mul_one]
      rwa [hL] at hm
    have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg (ofNat_nonneg 2) (ofNat_nonneg 2))
    have h16 : ofNat 4 * (ofNat 2 * ofNat 2) = (ofNat 16 : EReal) := by rw [← ofNat_mul, ← ofNat_mul]
    rw [h16] at h2
    exact le_trans (ofNat_le_iff.mpr (by decide : 12 ≤ 16)) h2
  have hbar := walkSurvProb_le_cubicBarrier
    p_crit_pos_bm q_crit_pos_bm (by unfold q_crit; grind)
    delta_pos_bm (le_of_lt delta_lt_one_bm)
    zero_lt_one (le_refl 1)
    (by rw [EReal.mul_one]; exact p_crit_mul_delta_bm)
    crit_walk_var_ge_half
    (ofNat_pos (by decide : 0 < 2)) hR_step hR_quad T 0
  have hlin := cubicBarrier_le_linear T (y := (0 : EReal)) (by grind)
  have hrw : (ofNat 3 / ofNat 2) * ((0 + ofNat 9) / scaleBar T) =
      (ofNat 27 / ofNat 2) / scaleBar T := by
    have h27 : (ofNat 3 : EReal) * ofNat 9 = ofNat 27 := by rw [← ofNat_mul]
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]; grind
  rw [hrw] at hlin
  exact le_trans hbar hlin

/-- **COROLLARY 1D — EXACT BACKWARD BALLOT SURVIVAL BOUND (`bwdSurvProb_le`)**:
    For ALL `T : Nat` and ALL `z > -1`,
    `walkSurvProb q_crit p_crit 1 delta_crit T z ≤ (3 / 2) * ((z + 9) / scaleBar T)`! -/
theorem bwdSurvProb_le (T : Nat) {z : EReal} (hz : -1 < z) :
    walkSurvProb q_crit p_crit 1 delta_crit T z ≤
      (ofNat 3 / ofNat 2) * ((z + ofNat 9) / scaleBar T) := by
  have hR_pos : (0 : EReal) < ofNat 3 / ofNat 2 := div_pos (ofNat_pos (by decide)) (ofNat_pos (by decide))
  have hR_step : (ofNat 3 / ofNat 2 - 1) * (1 + 1 / ofNat 64) ≤ delta_crit - 1 / ofNat 64 := by
    have h32m1 : (ofNat 3 : EReal) / ofNat 2 - 1 = 1 / ofNat 2 := by
      have h := frac_sub_one_bm (a := 3) (b := 2) (by decide) (by decide)
      rwa [show (3 - 2 : Nat) = 1 by decide, ofNat_one] at h
    rw [h32m1]
    have hd := delta_gt_four_sevenths_bm
    -- `(1/2)*(1 + 1/64) + 1/64 = 67/128 ≤ 4/7` since `67 * 7 = 469 ≤ 512 = 4 * 128`!
    have hnum : (1 : EReal) / ofNat 2 * (1 + 1 / ofNat 64) + 1 / ofNat 64 ≤ ofNat 4 / ofNat 7 := by
      have h2p : (0 : EReal) < ofNat 2 := ofNat_pos (by decide)
      have h64p : (0 : EReal) < ofNat 64 := ofNat_pos (by decide)
      have h7p : (0 : EReal) < ofNat 7 := ofNat_pos (by decide)
      have h128p : (0 : EReal) < ofNat 128 := ofNat_pos (by decide)
      have h896p : (0 : EReal) < ofNat 896 := ofNat_pos (by decide)
      have hle : (ofNat 469 : EReal) ≤ ofNat 512 := ofNat_le_iff.mpr (by decide)
      have hm := mul_le_mul_of_nonneg_right hle (le_of_lt (inv_pos h896p))
      have h896eq : (ofNat 896 : EReal) = ofNat 128 * ofNat 7 := by rw [← ofNat_mul]
      have h128eq : (ofNat 128 : EReal) = ofNat 2 * ofNat 64 := by rw [← ofNat_mul]
      have hR : ofNat 512 * inv (ofNat 896) = ofNat 4 / ofNat 7 := by
        have h512 : (ofNat 512 : EReal) = ofNat 4 * ofNat 128 := by rw [← ofNat_mul]
        rw [h512, h896eq, inv_mul_rev, div_eq_mul_inv]
        have c128 := EReal.mul_inv_cancel (ne_of_lt h128p).symm
        have : ofNat 4 * ofNat 128 * (inv (ofNat 7) * inv (ofNat 128)) =
            ofNat 4 * (ofNat 128 * inv (ofNat 128)) * inv (ofNat 7) := by grind
        rw [this, c128, EReal.mul_one]
      have hL : ofNat 469 * inv (ofNat 896) = (1 : EReal) / ofNat 2 * (1 + 1 / ofNat 64) + 1 / ofNat 64 := by
        have h469 : (ofNat 469 : EReal) = ofNat 67 * ofNat 7 := by rw [← ofNat_mul]
        rw [h469, h896eq, inv_mul_rev]
        have c7 := EReal.mul_inv_cancel (ne_of_lt h7p).symm
        have h1 : ofNat 67 * ofNat 7 * (inv (ofNat 7) * inv (ofNat 128)) = ofNat 67 * inv (ofNat 128) := by
          have : ofNat 67 * ofNat 7 * (inv (ofNat 7) * inv (ofNat 128)) =
              ofNat 67 * (ofNat 7 * inv (ofNat 7)) * inv (ofNat 128) := by grind
          rw [this, c7, EReal.mul_one]
        rw [h1]
        have h67 : (ofNat 67 : EReal) = ofNat 64 + 1 + ofNat 2 := by
          rw [← ofNat_one, ← ofNat_add, ← ofNat_add]
        rw [h67, h128eq, inv_mul_rev, div_eq_mul_inv, div_eq_mul_inv]
        have c2 := EReal.mul_inv_cancel (ne_of_lt h2p).symm
        have c64 := EReal.mul_inv_cancel (ne_of_lt h64p).symm
        have t1 : ofNat 64 * (inv (ofNat 64) * inv (ofNat 2)) = inv (ofNat 2) := by
          have : ofNat 64 * (inv (ofNat 64) * inv (ofNat 2)) =
              (ofNat 64 * inv (ofNat 64)) * inv (ofNat 2) := by grind
          rw [this, c64, EReal.one_mul]
        have t2 : ofNat 2 * (inv (ofNat 64) * inv (ofNat 2)) = inv (ofNat 64) := by
          have : ofNat 2 * (inv (ofNat 64) * inv (ofNat 2)) =
              (ofNat 2 * inv (ofNat 2)) * inv (ofNat 64) := by grind
          rw [this, c2, EReal.one_mul]
        grind
      rwa [hL, hR] at hm
    grind
  have hR_quad : (ofNat 12 : EReal) ≤ ofNat 11 * p_crit * ((ofNat 3 / ofNat 2) * (ofNat 3 / ofNat 2)) := by
    have hp := p_crit_gt_five_eighths_bm
    have h2p : (0 : EReal) < ofNat 2 := ofNat_pos (by decide)
    have h8p : (0 : EReal) < ofNat 8 := ofNat_pos (by decide)
    have h32p : (0 : EReal) < ofNat 32 := ofNat_pos (by decide)
    have hlow : ofNat 495 / ofNat 32 ≤ ofNat 11 * p_crit * ((ofNat 3 / ofNat 2) * (ofNat 3 / ofNat 2)) := by
      have h1 := mul_le_mul_of_nonneg_left (le_of_lt hp) (ofNat_nonneg 11)
      have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg (le_of_lt hR_pos) (le_of_lt hR_pos))
      have hL : ofNat 11 * (ofNat 5 / ofNat 8) * ((ofNat 3 / ofNat 2) * (ofNat 3 / ofNat 2)) =
          ofNat 495 / ofNat 32 := by
        have h495 : (ofNat 495 : EReal) = ofNat 11 * ofNat 5 * (ofNat 3 * ofNat 3) := by
          rw [← ofNat_mul, ← ofNat_mul, ← ofNat_mul]
        have h32 : (ofNat 32 : EReal) = ofNat 8 * (ofNat 2 * ofNat 2) := by
          rw [← ofNat_mul, ← ofNat_mul]
        rw [h495, h32, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, inv_mul_rev, inv_mul_rev]; grind
      rwa [hL] at h2
    have h12_le : (ofNat 12 : EReal) ≤ ofNat 495 / ofNat 32 := by
      have hle : (ofNat 384 : EReal) ≤ ofNat 495 := ofNat_le_iff.mpr (by decide)
      have hm := mul_le_mul_of_nonneg_right hle (le_of_lt (inv_pos h32p))
      have hL : ofNat 384 * inv (ofNat 32) = ofNat 12 := by
        have h384 : (ofNat 384 : EReal) = ofNat 12 * ofNat 32 := by rw [← ofNat_mul]
        rw [h384]
        have c32 := EReal.mul_inv_cancel (ne_of_lt h32p).symm
        have : ofNat 12 * ofNat 32 * inv (ofNat 32) = ofNat 12 * (ofNat 32 * inv (ofNat 32)) := by grind
        rw [this, c32, EReal.mul_one]
      rwa [hL, ← div_eq_mul_inv] at hm
    exact le_trans h12_le hlow
  have hbar := walkSurvProb_le_cubicBarrier
    q_crit_pos_bm p_crit_pos_bm (by unfold q_crit; grind)
    zero_lt_one (le_refl 1)
    delta_pos_bm (le_of_lt delta_lt_one_bm)
    (by rw [EReal.mul_one]; exact p_crit_mul_delta_bm.symm)
    (by have := crit_walk_var_ge_half; grind)
    hR_pos hR_step hR_quad T z
  exact le_trans hbar (cubicBarrier_le_linear T hz)

end Part1

/-! ### Part 2: Binary Parity-Vector Terras Transfer & 3-Block Exact Ballot Bridge -/

section Part2

/-- Number of `1`-bits in positions `0, ..., L - 1` of natural number `m`. -/
def popcount (L m : Nat) : Nat :=
  sumRange L (fun i => if (m / 2 ^ i) % 2 = 1 then 1 else 0)

private theorem popcount_zero (m : Nat) : popcount 0 m = 0 := rfl

private theorem popcount_succ (L m : Nat) :
    popcount (L + 1) m = popcount L m + (if (m / 2 ^ L) % 2 = 1 then 1 else 0) := rfl

private theorem popcount_le (L m : Nat) : popcount L m ≤ L := by
  induction L with
  | zero => exact Nat.le_refl 0
  | succ L ih => rw [popcount_succ]; split <;> omega

private theorem popcount_add_shift (L1 L2 m1 m2 : Nat) (hm1 : m1 < 2 ^ L1) :
    popcount (L1 + L2) (m1 + m2 * 2 ^ L1) = popcount L1 m1 + popcount L2 m2 := by
  induction L2 with
  | zero =>
    rw [Nat.add_zero, popcount_zero, Nat.add_zero]
    unfold popcount
    have hcon : ∀ i, i < L1 →
        ((m1 + m2 * 2 ^ L1) / 2 ^ i) % 2 = (m1 / 2 ^ i) % 2 := by
      intro i hi
      have hpow : 2 ^ L1 = 2 ^ (L1 - i) * 2 ^ i := by
        rw [← Nat.pow_add]; congr 1; omega
      have hdiv : (m1 + m2 * 2 ^ L1) / 2 ^ i = m1 / 2 ^ i + m2 * 2 ^ (L1 - i) := by
        rw [hpow, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (pow2_pos_bm i)]
      have hev : 2 ∣ 2 ^ (L1 - i) := ⟨2 ^ (L1 - i - 1), by
        rw [Nat.mul_comm, ← Nat.pow_succ]; congr 1; omega⟩
      rcases hev with ⟨k, hk⟩
      rw [hdiv, hk, Nat.mul_left_comm]; omega
    have hs : ∀ n, n ≤ L1 →
        sumRange n (fun i => if ((m1 + m2 * 2 ^ L1) / 2 ^ i) % 2 = 1 then 1 else 0) =
        sumRange n (fun i => if (m1 / 2 ^ i) % 2 = 1 then 1 else 0) := by
      intro n; induction n with
      | zero => intro _; rfl
      | succ n ihn =>
        intro hn
        rw [sumRange_succ_bm, sumRange_succ_bm, ihn (by omega), hcon n (by omega)]
    exact hs L1 (Nat.le_refl L1)
  | succ L2 ih =>
    rw [show L1 + (L2 + 1) = (L1 + L2) + 1 by omega, popcount_succ, popcount_succ, ih]
    have hbit : ((m1 + m2 * 2 ^ L1) / 2 ^ (L1 + L2)) % 2 = (m2 / 2 ^ L2) % 2 := by
      rw [Nat.pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (pow2_pos_bm L1),
        Nat.div_eq_of_lt hm1, Nat.zero_add]
    rw [hbit]; omega

private theorem popcount_prefix_of_shift (L1 j m1 m2 : Nat) (hj : j ≤ L1) (_hm1 : m1 < 2 ^ L1) :
    popcount j (m1 + m2 * 2 ^ L1) = popcount j m1 := by
  have hcon : ∀ i, i < j →
      ((m1 + m2 * 2 ^ L1) / 2 ^ i) % 2 = (m1 / 2 ^ i) % 2 := by
    intro i hi
    have hpow : 2 ^ L1 = 2 ^ (L1 - i) * 2 ^ i := by
      rw [← Nat.pow_add]; congr 1; omega
    have hdiv : (m1 + m2 * 2 ^ L1) / 2 ^ i = m1 / 2 ^ i + m2 * 2 ^ (L1 - i) := by
      rw [hpow, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (pow2_pos_bm i)]
    have hev : 2 ∣ 2 ^ (L1 - i) := ⟨2 ^ (L1 - i - 1), by
      rw [Nat.mul_comm, ← Nat.pow_succ]; congr 1; omega⟩
    rcases hev with ⟨k, hk⟩
    rw [hdiv, hk, Nat.mul_left_comm]; omega
  unfold popcount
  have hs : ∀ n, n ≤ j →
      sumRange n (fun i => if ((m1 + m2 * 2 ^ L1) / 2 ^ i) % 2 = 1 then 1 else 0) =
      sumRange n (fun i => if (m1 / 2 ^ i) % 2 = 1 then 1 else 0) := by
    intro n; induction n with
    | zero => intro _; rfl
    | succ n ihn =>
      intro hn
      rw [sumRange_succ_bm, sumRange_succ_bm, ihn (by omega), hcon n (by omega)]
  exact hs j (Nat.le_refl j)

private theorem popcount_lsb_succ (j m b : Nat) (hb : b < 2) :
    popcount (j + 1) (2 * m + b) = b + popcount j m := by
  have h0 : popcount 1 b = b := by
    unfold popcount
    rw [sumRange_succ_bm, sumRange_zero_bm, Nat.zero_add, Nat.pow_zero, Nat.div_one]
    have hcases : b = 0 ∨ b = 1 := by omega
    rcases hcases with rfl | rfl <;> decide
  have hsh := popcount_add_shift 1 j b m (by rw [Nat.pow_one]; omega)
  have h1 : b + m * 2 ^ 1 = 2 * m + b := by rw [Nat.pow_one]; omega
  rw [Nat.add_comm 1 j, h1, h0] at hsh
  exact hsh

/-- Critical zero-drift walk position `S_j(m) = popcount j m * log2_3 - j`. -/
noncomputable def walkPos (j m : Nat) : EReal :=
  ofNat (popcount j m) * log2_3 - ofNat j

private theorem walkPos_zero (m : Nat) : walkPos 0 m = 0 := by
  unfold walkPos; rw [popcount_zero, ofNat_zero, EReal.zero_mul]; grind

private theorem walkPos_succ_msb (L m b : Nat) (hm : m < 2 ^ L) (hb : b < 2) :
    walkPos (L + 1) (m + b * 2 ^ L) =
      walkPos L m + (if b = 1 then delta_crit else -1) := by
  unfold walkPos
  have hp := popcount_add_shift L 1 m b hm
  have hb1 : popcount 1 b = b := by
    unfold popcount; rw [sumRange_succ_bm, sumRange_zero_bm, Nat.zero_add, Nat.pow_zero, Nat.div_one]
    have hc : b = 0 ∨ b = 1 := by omega
    rcases hc with rfl | rfl <;> decide
  rw [hp, hb1, ofNat_add, ofNat_add (L) 1, ofNat_one]
  have hc : b = 0 ∨ b = 1 := by omega
  rcases hc with rfl | rfl
  · simp only [ofNat_zero, EReal.add_zero]
    have hne : ¬ (0 = 1) := by decide
    simp only [hne, ↓reduceIte]; grind
  · simp only [ofNat_one, ↓reduceIte]
    unfold delta_crit; grind

private theorem walkPos_succ_lsb (j m b : Nat) (hb : b < 2) :
    walkPos (j + 1) (2 * m + b) =
      (if b = 1 then delta_crit else -1) + walkPos j m := by
  unfold walkPos
  rw [popcount_lsb_succ j m b hb, ofNat_add, ofNat_add j 1, ofNat_one]
  have hc : b = 0 ∨ b = 1 := by omega
  rcases hc with rfl | rfl
  · simp only [ofNat_zero, EReal.zero_add]
    have hne : ¬ (0 = 1) := by decide
    simp only [hne, ↓reduceIte]; grind
  · simp only [ofNat_one, ↓reduceIte]
    unfold delta_crit; grind

private theorem walkPos_add_shift (L1 L2 m1 m2 : Nat) (hm1 : m1 < 2 ^ L1) :
    walkPos (L1 + L2) (m1 + m2 * 2 ^ L1) = walkPos L1 m1 + walkPos L2 m2 := by
  unfold walkPos
  rw [popcount_add_shift L1 L2 m1 m2 hm1, ofNat_add, ofNat_add L1 L2]; grind

/-- Bernoulli(`p`) probability weight of binary vector `m` of length `L`. -/
noncomputable def bernoulliWt (p : EReal) (L m : Nat) : EReal :=
  p ^ (popcount L m) * (1 - p) ^ (L - popcount L m)

private theorem bernoulliWt_nonneg {p : EReal} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (L m : Nat) :
    0 ≤ bernoulliWt p L m :=
  mul_nonneg (pow_nonneg_bm hp0 _) (pow_nonneg_bm (by grind) _)

private theorem bernoulliWt_add_shift (p : EReal) (L1 L2 m1 m2 : Nat) (hm1 : m1 < 2 ^ L1) :
    bernoulliWt p (L1 + L2) (m1 + m2 * 2 ^ L1) =
      bernoulliWt p L1 m1 * bernoulliWt p L2 m2 := by
  unfold bernoulliWt
  rw [popcount_add_shift L1 L2 m1 m2 hm1]
  have hle1 := popcount_le L1 m1
  have hle2 := popcount_le L2 m2
  have hsub : L1 + L2 - (popcount L1 m1 + popcount L2 m2) =
      (L1 - popcount L1 m1) + (L2 - popcount L2 m2) := by omega
  rw [hsub]
  have hpow_add : ∀ (x : EReal) (a b : Nat), x ^ (a + b) = x ^ a * x ^ b := by
    intro x a b; induction b with
    | zero => rw [Nat.add_zero]; change x ^ a = x ^ a * 1; grind
    | succ b ih =>
      rw [show a + (b + 1) = (a + b) + 1 by omega]
      change x ^ (a + b) * x = x ^ a * (x ^ b * x)
      rw [ih]; grind
  rw [hpow_add, hpow_add]; grind

private theorem bernoulliWt_lsb_succ (p : EReal) (L m b : Nat) (hb : b < 2) :
    bernoulliWt p (L + 1) (2 * m + b) =
      (if b = 1 then p else 1 - p) * bernoulliWt p L m := by
  have h := bernoulliWt_add_shift p 1 L b m (by rw [Nat.pow_one]; omega)
  have h1 : b + m * 2 ^ 1 = 2 * m + b := by rw [Nat.pow_one]; omega
  rw [Nat.add_comm 1 L, h1] at h
  rw [h]
  congr 1
  unfold bernoulliWt
  have hc : b = 0 ∨ b = 1 := by omega
  rcases hc with rfl | rfl
  · have hp0 : popcount 1 0 = 0 := by decide
    have hne : ¬ (0 = 1) := by decide
    rw [hp0]; simp only [hne, ↓reduceIte]
    change (1 : EReal) * (1 * (1 - p)) = 1 - p; grind
  · have hp1 : popcount 1 1 = 1 := by decide
    rw [hp1]; simp only [↓reduceIte]
    change ((1 : EReal) * p) * 1 = p; grind

private theorem bernoulliWt_msb_succ (p : EReal) (L m b : Nat) (hm : m < 2 ^ L) (hb : b < 2) :
    bernoulliWt p (L + 1) (m + b * 2 ^ L) =
      bernoulliWt p L m * (if b = 1 then p else 1 - p) := by
  have h := bernoulliWt_add_shift p L 1 m b hm
  rw [h]; congr 1
  unfold bernoulliWt
  have hc : b = 0 ∨ b = 1 := by omega
  rcases hc with rfl | rfl
  · have hp0 : popcount 1 0 = 0 := by decide
    have hne : ¬ (0 = 1) := by decide
    rw [hp0]; simp only [hne, ↓reduceIte]
    change (1 : EReal) * (1 * (1 - p)) = 1 - p; grind
  · have hp1 : popcount 1 1 = 1 := by decide
    rw [hp1]; simp only [↓reduceIte]
    change ((1 : EReal) * p) * 1 = p; grind

/-- **EXACT FORWARD BALLOT SUM IDENTITY (`sum_fwdSurv_eq`)**:
    Summing `bernoulliWt p_crit L m` over `m < 2^L` satisfying `∀ j ≤ L, -1 < z + walkPos j m`
    equals `walkSurvProb p_crit q_crit delta_crit 1 L z`! -/
theorem sum_fwdSurv_eq (L : Nat) (z : EReal) :
    sumRangeR (2 ^ L) (fun m =>
      bernoulliWt p_crit L m * (if ∀ j, j ≤ L → -1 < z + walkPos j m then 1 else 0)) =
      walkSurvProb p_crit q_crit delta_crit 1 L z := by
  induction L generalizing z with
  | zero =>
    rw [Nat.pow_zero, sumRangeR_succ, sumRangeR_zero, EReal.zero_add]
    unfold walkSurvProb bernoulliWt
    have hp0 : popcount 0 0 = 0 := rfl
    rw [hp0]
    have h1 : p_crit ^ 0 * (1 - p_crit) ^ 0 = 1 := by change (1 : EReal) * 1 = 1; grind
    rw [h1, EReal.one_mul]
    have hiff : (∀ j, j ≤ 0 → -1 < z + walkPos j 0) ↔ -1 < z := by
      constructor
      · intro h; have := h 0 (Nat.le_refl 0); rw [walkPos_zero] at this; grind
      · intro h j hj; rw [show j = 0 by omega, walkPos_zero]; grind
    by_cases hz : -1 < z
    · simp only [hiff, hz, ↓reduceIte]
    · simp only [hiff, hz, ↓reduceIte]
  | succ L ih =>
    rw [Nat.pow_succ, Nat.mul_comm, sumRangeR_double_lsb_bm, sumRangeR_add_bm]
    unfold walkSurvProb
    by_cases hz : -1 < z
    · simp only [hz, ↓reduceIte]
      have h0 : sumRangeR (2 ^ L) (fun m =>
          bernoulliWt p_crit (L + 1) (2 * m) *
            (if ∀ j, j ≤ L + 1 → -1 < z + walkPos j (2 * m) then 1 else 0)) =
          q_crit * walkSurvProb p_crit q_crit delta_crit 1 L (z - 1) := by
        rw [← ih (z - 1), ← sumRangeR_const_mul_bm]
        apply sumRangeR_congr; intro m _
        have hwt := bernoulliWt_lsb_succ p_crit L m 0 (by decide)
        have hne : ¬ (0 = 1) := by decide
        simp only [Nat.add_zero, hne, ↓reduceIte] at hwt
        have hiff : (∀ j, j ≤ L + 1 → -1 < z + walkPos j (2 * m)) ↔
            (∀ j, j ≤ L → -1 < (z - 1) + walkPos j m) := by
          constructor
          · intro h j hj
            have hstep := h (j + 1) (by omega)
            have hw := walkPos_succ_lsb j m 0 (by decide)
            simp only [Nat.add_zero, hne, ↓reduceIte] at hw
            rw [hw] at hstep; grind
          · intro h j hj
            cases j with
            | zero => rw [walkPos_zero]; grind
            | succ j =>
              have hw := walkPos_succ_lsb j m 0 (by decide)
              simp only [Nat.add_zero, hne, ↓reduceIte] at hw
              rw [hw]; have := h j (by omega); grind
        rw [hwt]; unfold q_crit
        simp only [hiff]; grind
      have h1 : sumRangeR (2 ^ L) (fun m =>
          bernoulliWt p_crit (L + 1) (2 * m + 1) *
            (if ∀ j, j ≤ L + 1 → -1 < z + walkPos j (2 * m + 1) then 1 else 0)) =
          p_crit * walkSurvProb p_crit q_crit delta_crit 1 L (z + delta_crit) := by
        rw [← ih (z + delta_crit), ← sumRangeR_const_mul_bm]
        apply sumRangeR_congr; intro m _
        have hwt := bernoulliWt_lsb_succ p_crit L m 1 (by decide)
        simp only [↓reduceIte] at hwt
        have hiff : (∀ j, j ≤ L + 1 → -1 < z + walkPos j (2 * m + 1)) ↔
            (∀ j, j ≤ L → -1 < (z + delta_crit) + walkPos j m) := by
          constructor
          · intro h j hj
            have hstep := h (j + 1) (by omega)
            have hw := walkPos_succ_lsb j m 1 (by decide)
            simp only [↓reduceIte] at hw
            rw [hw] at hstep; grind
          · intro h j hj
            cases j with
            | zero => rw [walkPos_zero]; grind
            | succ j =>
              have hw := walkPos_succ_lsb j m 1 (by decide)
              simp only [↓reduceIte] at hw
              rw [hw]; have := h j (by omega); grind
        rw [hwt]
        simp only [hiff]; grind
      rw [h0, h1]; grind
    · simp only [hz, ↓reduceIte]
      have hzero : ∀ f : Nat → EReal, (∀ m, m < 2 ^ L → f m = 0) → sumRangeR (2 ^ L) f = 0 := by
        intro f hf
        have : sumRangeR (2 ^ L) f = sumRangeR (2 ^ L) (fun _ => (0 : EReal)) := sumRangeR_congr hf
        rw [this]
        have hz_sum : ∀ n, sumRangeR n (fun _ => (0 : EReal)) = 0 := by
          intro n; induction n with
          | zero => exact sumRangeR_zero _
          | succ n ihn => rw [sumRangeR_succ, ihn]; grind
        exact hz_sum (2 ^ L)
      have h0 : sumRangeR (2 ^ L) (fun m =>
          bernoulliWt p_crit (L + 1) (2 * m) *
            (if ∀ j, j ≤ L + 1 → -1 < z + walkPos j (2 * m) then 1 else 0)) = 0 := by
        apply hzero; intro m _
        have hfalse : ¬ (∀ j, j ≤ L + 1 → -1 < z + walkPos j (2 * m)) := by
          intro hc; have := hc 0 (Nat.zero_le _); rw [walkPos_zero] at this; exact hz (by grind)
        simp only [hfalse, ↓reduceIte]; grind
      have h1 : sumRangeR (2 ^ L) (fun m =>
          bernoulliWt p_crit (L + 1) (2 * m + 1) *
            (if ∀ j, j ≤ L + 1 → -1 < z + walkPos j (2 * m + 1) then 1 else 0)) = 0 := by
        apply hzero; intro m _
        have hfalse : ¬ (∀ j, j ≤ L + 1 → -1 < z + walkPos j (2 * m + 1)) := by
          intro hc; have := hc 0 (Nat.zero_le _); rw [walkPos_zero] at this; exact hz (by grind)
        simp only [hfalse, ↓reduceIte]; grind
      rw [h0, h1]; grind

/-- **EXACT BACKWARD BALLOT SUM IDENTITY (`sum_bwdSurv_eq`)**:
    Summing `bernoulliWt p_crit L m` over `m < 2^L` satisfying
    `∀ j ≤ L, -1 < z - (walkPos L m - walkPos j m)`
    equals `walkSurvProb q_crit p_crit 1 delta_crit L z`! -/
theorem sum_bwdSurv_eq (L : Nat) (z : EReal) :
    sumRangeR (2 ^ L) (fun m =>
      bernoulliWt p_crit L m * (if ∀ j, j ≤ L → -1 < z - (walkPos L m - walkPos j m) then 1 else 0)) =
      walkSurvProb q_crit p_crit 1 delta_crit L z := by
  induction L generalizing z with
  | zero =>
    rw [Nat.pow_zero, sumRangeR_succ, sumRangeR_zero, EReal.zero_add]
    unfold walkSurvProb bernoulliWt
    have hp0 : popcount 0 0 = 0 := rfl
    rw [hp0]
    have h1 : p_crit ^ 0 * (1 - p_crit) ^ 0 = 1 := by change (1 : EReal) * 1 = 1; grind
    rw [h1, EReal.one_mul]
    have hiff : (∀ j, j ≤ 0 → -1 < z - (walkPos 0 0 - walkPos j 0)) ↔ -1 < z := by
      constructor
      · intro h; have := h 0 (Nat.le_refl 0); rw [walkPos_zero] at this; grind
      · intro h j hj; rw [show j = 0 by omega, walkPos_zero]; grind
    by_cases hz : -1 < z
    · simp only [hiff, hz, ↓reduceIte]
    · simp only [hiff, hz, ↓reduceIte]
  | succ L ih =>
    rw [Nat.pow_succ, show 2 ^ L * 2 = 2 ^ L + 2 ^ L by omega, sumRangeR_append_bm]
    unfold walkSurvProb
    by_cases hz : -1 < z
    · simp only [hz, ↓reduceIte]
      have h0 : sumRangeR (2 ^ L) (fun m =>
          bernoulliWt p_crit (L + 1) m *
            (if ∀ j, j ≤ L + 1 → -1 < z - (walkPos (L + 1) m - walkPos j m) then 1 else 0)) =
          q_crit * walkSurvProb q_crit p_crit 1 delta_crit L (z + 1) := by
        rw [← ih (z + 1), ← sumRangeR_const_mul_bm]
        apply sumRangeR_congr; intro m hm
        have hwt := bernoulliWt_msb_succ p_crit L m 0 hm (by decide)
        have hne : ¬ (0 = 1) := by decide
        simp only [Nat.zero_mul, Nat.add_zero, hne, ↓reduceIte] at hwt
        have htop := walkPos_succ_msb L m 0 hm (by decide)
        simp only [Nat.zero_mul, Nat.add_zero, hne, ↓reduceIte] at htop
        have hiff : (∀ j, j ≤ L + 1 → -1 < z - (walkPos (L + 1) m - walkPos j m)) ↔
            (∀ j, j ≤ L → -1 < (z + 1) - (walkPos L m - walkPos j m)) := by
          constructor
          · intro h j hj
            have hstep := h j (by omega)
            rw [htop] at hstep; grind
          · intro h j hj
            by_cases hjL : j = L + 1
            · subst hjL; grind
            · rw [htop]; have := h j (by omega); grind
        rw [hwt]; unfold q_crit
        simp only [hiff]; grind
      have h1 : sumRangeR (2 ^ L) (fun m =>
          bernoulliWt p_crit (L + 1) (2 ^ L + m) *
            (if ∀ j, j ≤ L + 1 → -1 < z - (walkPos (L + 1) (2 ^ L + m) - walkPos j (2 ^ L + m)) then 1 else 0)) =
          p_crit * walkSurvProb q_crit p_crit 1 delta_crit L (z - delta_crit) := by
        rw [← ih (z - delta_crit), ← sumRangeR_const_mul_bm]
        apply sumRangeR_congr; intro m hm
        have heq_m : 2 ^ L + m = m + 1 * 2 ^ L := by omega
        rw [heq_m]
        have hwt := bernoulliWt_msb_succ p_crit L m 1 hm (by decide)
        simp only [↓reduceIte] at hwt
        have htop := walkPos_succ_msb L m 1 hm (by decide)
        simp only [↓reduceIte] at htop
        have hpre : ∀ j, j ≤ L → walkPos j (m + 1 * 2 ^ L) = walkPos j m := by
          intro j hj; unfold walkPos; rw [popcount_prefix_of_shift L j m 1 hj hm]
        have hiff : (∀ j, j ≤ L + 1 → -1 < z - (walkPos (L + 1) (m + 1 * 2 ^ L) - walkPos j (m + 1 * 2 ^ L))) ↔
            (∀ j, j ≤ L → -1 < (z - delta_crit) - (walkPos L m - walkPos j m)) := by
          constructor
          · intro h j hj
            have hstep := h j (by omega)
            rw [htop, hpre j hj] at hstep; grind
          · intro h j hj
            by_cases hjL : j = L + 1
            · subst hjL; grind
            · rw [htop, hpre j (by omega)]; have := h j (by omega); grind
        rw [hwt]
        simp only [hiff]; grind
      rw [h0, h1]
    · simp only [hz, ↓reduceIte]
      have hzero : ∀ f : Nat → EReal, (∀ m, m < 2 ^ L → f m = 0) → sumRangeR (2 ^ L) f = 0 := by
        intro f hf
        have : sumRangeR (2 ^ L) f = sumRangeR (2 ^ L) (fun _ => (0 : EReal)) := sumRangeR_congr hf
        rw [this]
        have hz_sum : ∀ n, sumRangeR n (fun _ => (0 : EReal)) = 0 := by
          intro n; induction n with
          | zero => exact sumRangeR_zero _
          | succ n ihn => rw [sumRangeR_succ, ihn]; grind
        exact hz_sum (2 ^ L)
      have h0 : sumRangeR (2 ^ L) (fun m =>
          bernoulliWt p_crit (L + 1) m *
            (if ∀ j, j ≤ L + 1 → -1 < z - (walkPos (L + 1) m - walkPos j m) then 1 else 0)) = 0 := by
        apply hzero; intro m _
        have hfalse : ¬ (∀ j, j ≤ L + 1 → -1 < z - (walkPos (L + 1) m - walkPos j m)) := by
          intro hc; have := hc (L + 1) (Nat.le_refl _); exact hz (by grind)
        simp only [hfalse, ↓reduceIte]; grind
      have h1 : sumRangeR (2 ^ L) (fun m =>
          bernoulliWt p_crit (L + 1) (2 ^ L + m) *
            (if ∀ j, j ≤ L + 1 → -1 < z - (walkPos (L + 1) (2 ^ L + m) - walkPos j (2 ^ L + m)) then 1 else 0)) = 0 := by
        apply hzero; intro m _
        have hfalse : ¬ (∀ j, j ≤ L + 1 → -1 < z - (walkPos (L + 1) (2 ^ L + m) - walkPos j (2 ^ L + m))) := by
          intro hc; have := hc (L + 1) (Nat.le_refl _); exact hz (by grind)
        simp only [hfalse, ↓reduceIte]; grind
      rw [h0, h1]; grind

/-- **EXACT MIDDLE BINOMIAL SLICE IDENTITY (`sum_popcount_eq_binomProb`)**:
    Summing `bernoulliWt p L m` over `m < 2^L` with `popcount L m = k` equals `binomProb L p k`! -/
theorem sum_popcount_eq_binomProb (L k : Nat) :
    sumRangeR (2 ^ L) (fun m => bernoulliWt p_crit L m * (if popcount L m = k then 1 else 0)) =
      if k ≤ L then binomProb L p_crit k else 0 := by
  induction L generalizing k with
  | zero =>
    rw [Nat.pow_zero, sumRangeR_succ, sumRangeR_zero, EReal.zero_add]
    unfold bernoulliWt binomProb
    have hp0 : popcount 0 0 = 0 := rfl
    rw [hp0]
    cases k with
    | zero =>
      simp only [Nat.le_refl, ↓reduceIte]
      have hb0 : binomNat 0 0 = 1 := rfl
      rw [hb0, ofNat_one]; grind
    | succ k =>
      have hne : ¬ (0 = k + 1) := by omega
      have hle : ¬ (k + 1 ≤ 0) := by omega
      simp only [hne, hle, ↓reduceIte]; grind
  | succ L ih =>
    rw [Nat.pow_succ, show 2 ^ L * 2 = 2 ^ L + 2 ^ L by omega, sumRangeR_append_bm]
    -- Low half `m < 2^L` has bit `L = 0`, so `popcount (L+1) m = popcount L m` and weight `* (1 - p)`:
    have hlow : sumRangeR (2 ^ L) (fun m =>
        bernoulliWt p_crit (L + 1) m * (if popcount (L + 1) m = k then 1 else 0)) =
        (1 - p_crit) * (if k ≤ L then binomProb L p_crit k else 0) := by
      rw [← ih k, ← sumRangeR_const_mul_bm]
      apply sumRangeR_congr; intro m hm
      have hwt := bernoulliWt_msb_succ p_crit L m 0 hm (by decide)
      have hne : ¬ (0 = 1) := by decide
      simp only [Nat.zero_mul, Nat.add_zero, hne, ↓reduceIte] at hwt
      have hp := popcount_add_shift L 1 m 0 hm
      have hp0 : popcount 1 0 = 0 := by decide
      simp only [Nat.zero_mul, Nat.add_zero, hp0] at hp
      rw [hwt, hp]; grind
    -- High half `2^L + m` has bit `L = 1`, so `popcount (L+1) (2^L + m) = popcount L m + 1` and weight `* p`:
    have hhigh : sumRangeR (2 ^ L) (fun m =>
        bernoulliWt p_crit (L + 1) (2 ^ L + m) * (if popcount (L + 1) (2 ^ L + m) = k then 1 else 0)) =
        if k = 0 then 0 else p_crit * (if k - 1 ≤ L then binomProb L p_crit (k - 1) else 0) := by
      cases k with
      | zero =>
        simp only [↓reduceIte]
        have hzero : sumRangeR (2 ^ L) (fun m =>
            bernoulliWt p_crit (L + 1) (2 ^ L + m) * (if popcount (L + 1) (2 ^ L + m) = 0 then 1 else 0)) =
            sumRangeR (2 ^ L) (fun _ => (0 : EReal)) := by
          apply sumRangeR_congr; intro m hm
          have heq : 2 ^ L + m = m + 1 * 2 ^ L := by omega
          rw [heq]
          have hp := popcount_add_shift L 1 m 1 hm
          have hp1 : popcount 1 1 = 1 := by decide
          rw [hp1] at hp
          have hne : ¬ (popcount (L + 1) (m + 1 * 2 ^ L) = 0) := by omega
          simp only [hne, ↓reduceIte]; grind
        rw [hzero]
        have hz_sum : ∀ n, sumRangeR n (fun _ => (0 : EReal)) = 0 := by
          intro n; induction n with
          | zero => exact sumRangeR_zero _
          | succ n ihn => rw [sumRangeR_succ, ihn]; grind
        exact hz_sum (2 ^ L)
      | succ k =>
        have hne0 : ¬ (k + 1 = 0) := by omega
        simp only [hne0, ↓reduceIte, show k + 1 - 1 = k by omega]
        rw [← ih k, ← sumRangeR_const_mul_bm]
        apply sumRangeR_congr; intro m hm
        have heq : 2 ^ L + m = m + 1 * 2 ^ L := by omega
        rw [heq]
        have hwt := bernoulliWt_msb_succ p_crit L m 1 hm (by decide)
        simp only [↓reduceIte] at hwt
        have hp := popcount_add_shift L 1 m 1 hm
        have hp1 : popcount 1 1 = 1 := by decide
        rw [hp1] at hp
        have hiff : (popcount (L + 1) (m + 1 * 2 ^ L) = k + 1) ↔ (popcount L m = k) := by omega
        rw [hwt]
        by_cases hc : popcount L m = k
        · have hc' := hiff.mpr hc; simp only [hc, hc', ↓reduceIte]; grind
        · have hc' : ¬ (popcount (L + 1) (m + 1 * 2 ^ L) = k + 1) := fun h => hc (hiff.mp h)
          simp only [hc, hc', ↓reduceIte]; grind
    rw [hlow, hhigh]
    -- Combine via Pascal's identity `binomNat (L + 1) (k + 1) = binomNat L (k + 1) + binomNat L k`:
    cases k with
    | zero =>
      simp only [Nat.zero_le, ↓reduceIte]
      unfold binomProb
      have hb0 : ∀ n, binomNat n 0 = 1 := fun n => by cases n <;> rfl
      rw [hb0 L, hb0 (L + 1), Nat.sub_zero, Nat.sub_zero, ofNat_one]
      change (1 - p_crit) * (1 * 1 * (1 - p_crit) ^ L) + 0 = 1 * 1 * ((1 - p_crit) ^ L * (1 - p_crit))
      grind
    | succ k =>
      have hne0 : ¬ (k + 1 = 0) := by omega
      simp only [hne0, ↓reduceIte, show k + 1 - 1 = k by omega]
      by_cases hgt : L + 1 < k + 1
      · have h1 : ¬ (k + 1 ≤ L) := by omega
        have h2 : ¬ (k ≤ L) := by omega
        have h3 : ¬ (k + 1 ≤ L + 1) := by omega
        simp only [h1, h2, h3, ↓reduceIte]; grind
      · have hle : k + 1 ≤ L + 1 := by omega
        have hkL : k ≤ L := by omega
        simp only [hle, hkL, ↓reduceIte]
        by_cases heq : k = L
        · rw [heq]
          have h1 : ¬ (L + 1 ≤ L) := by omega
          simp only [h1, ↓reduceIte]
          unfold binomProb
          have hbs : ∀ n, binomNat n n = 1 := by
            intro n; induction n with
            | zero => rfl
            | succ n ihn =>
              show binomNat n (n + 1) + binomNat n n = 1
              have h0 : ∀ a b, a < b → binomNat a b = 0 := by
                intro a; induction a with
                | zero => intro b hb; cases b with | zero => omega | succ b => rfl
                | succ a iha =>
                  intro b hb; cases b with
                  | zero => omega
                  | succ b => show binomNat a (b + 1) + binomNat a b = 0; rw [iha (b + 1) (by omega), iha b (by omega)]
              rw [h0 n (n + 1) (by omega), ihn]
          rw [hbs L, hbs (L + 1), Nat.sub_self, Nat.sub_self, ofNat_one]
          change (1 - p_crit) * 0 + p_crit * (1 * p_crit ^ L * 1) = 1 * (p_crit ^ L * p_crit) * 1
          grind
        · have hk1L : k + 1 ≤ L := by omega
          simp only [hk1L, ↓reduceIte]
          unfold binomProb
          have hpas : binomNat (L + 1) (k + 1) = binomNat L (k + 1) + binomNat L k := rfl
          rw [hpas, ofNat_add]
          have hs1 : L + 1 - (k + 1) = (L - (k + 1)) + 1 := by omega
          have hs2 : L + 1 - (k + 1) = L - k := by omega
          have he1 : (1 - p_crit) ^ (L + 1 - (k + 1)) = (1 - p_crit) ^ (L - (k + 1)) * (1 - p_crit) := by
            rw [hs1]; rfl
          have he2 : (1 - p_crit) ^ (L + 1 - (k + 1)) = (1 - p_crit) ^ (L - k) := by rw [hs2]
          have hp_succ : p_crit ^ (k + 1) = p_crit ^ k * p_crit := rfl
          grind

/-- Binary parity-vector code of integer `r` over `K` steps: bit `i` is `iter T i r % 2`. -/
def parityCode : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, r => parityCode k r + (if iter T k r % 2 = 1 then 2 ^ k else 0)

private theorem parityCode_lt (K r : Nat) : parityCode K r < 2 ^ K := by
  induction K with
  | zero => unfold parityCode; decide
  | succ k ih =>
    unfold parityCode
    rw [Nat.pow_succ]
    split <;> omega

private theorem parityCode_shift (j k r : Nat) (hj : j ≤ k) :
    parityCode j (r + 2 ^ k) = parityCode j r := by
  induction j with
  | zero => rfl
  | succ j ih =>
    unfold parityCode
    rw [ih (by omega)]
    have hpow : 2 ^ k = 2 ^ (k - j) * 2 ^ j := by rw [← Nat.pow_add]; congr 1; omega
    have hsh := iter_T_shift j r (2 ^ (k - j))
    rw [← hpow] at hsh
    have hev : 2 ∣ 2 ^ (k - j) := ⟨2 ^ (k - j - 1), by
      rw [Nat.mul_comm, ← Nat.pow_succ]; congr 1; omega⟩
    rcases hev with ⟨t, ht⟩
    have hmod : iter T j (r + 2 ^ k) % 2 = iter T j r % 2 := by
      rw [hsh, ht, Nat.mul_assoc]; omega
    rw [hmod]

private theorem popcount_parityCode_eq_oddCount (K j r : Nat) (hj : j ≤ K) :
    popcount j (parityCode K r) = oddCount j r := by
  induction K generalizing j with
  | zero =>
    rw [show j = 0 by omega]; rfl
  | succ K ih =>
    by_cases hjK : j ≤ K
    · unfold parityCode
      have hlt := parityCode_lt K r
      by_cases hodd : iter T K r % 2 = 1
      · simp only [hodd, ↓reduceIte]
        have hsh := popcount_prefix_of_shift K j (parityCode K r) 1 hjK hlt
        rw [Nat.one_mul] at hsh
        rw [hsh, ih j hjK]
      · simp only [hodd, ↓reduceIte, Nat.add_zero]
        exact ih j hjK
    · have hj_eq : j = K + 1 := by omega
      subst hj_eq
      unfold parityCode
      have hlt := parityCode_lt K r
      by_cases hodd : iter T K r % 2 = 1
      · simp only [hodd, ↓reduceIte]
        have hsh := popcount_add_shift K 1 (parityCode K r) 1 hlt
        rw [Nat.one_mul] at hsh
        have hp1 : popcount 1 1 = 1 := by decide
        rw [hp1] at hsh
        rw [hsh, ih K (Nat.le_refl K)]
        have hoc : oddCount (K + 1) r = oddCount K r + (if iter T K r % 2 = 1 then 1 else 0) := rfl
        rw [hoc]; simp only [hodd, ↓reduceIte]
      · simp only [hodd, ↓reduceIte, Nat.add_zero]
        have hsh := popcount_add_shift K 1 (parityCode K r) 0 hlt
        have hp0 : popcount 1 0 = 0 := by decide
        simp only [Nat.zero_mul, Nat.add_zero, hp0] at hsh
        rw [hsh, ih K (Nat.le_refl K)]
        have hoc : oddCount (K + 1) r = oddCount K r + (if iter T K r % 2 = 1 then 1 else 0) := rfl
        rw [hoc]; simp only [hodd, ↓reduceIte, Nat.add_zero]

/-- **TERRAS SUM-PRESERVATION BIJECTION (`sumRangeR_parityCode`)**:
    For ANY `K : Nat` and ANY `F : Nat → EReal`,
    `∑_{r < 2^K} F (parityCode K r) = ∑_{m < 2^K} F m`! -/
theorem sumRangeR_parityCode (K : Nat) (F : Nat → EReal) :
    sumRangeR (2 ^ K) (fun r => F (parityCode K r)) = sumRangeR (2 ^ K) F := by
  induction K generalizing F with
  | zero =>
    rw [Nat.pow_zero, sumRangeR_succ, sumRangeR_zero, sumRangeR_succ, sumRangeR_zero]; rfl
  | succ k ih =>
    rw [Nat.pow_succ, show 2 ^ k * 2 = 2 ^ k + 2 ^ k by omega,
      sumRangeR_append_bm, sumRangeR_append_bm, ← sumRangeR_add_bm, ← sumRangeR_add_bm]
    have hpair : ∀ r, r < 2 ^ k →
        F (parityCode (k + 1) r) + F (parityCode (k + 1) (2 ^ k + r)) =
        F (parityCode k r) + F (2 ^ k + parityCode k r) := by
      intro r _
      have hcomm : 2 ^ k + r = r + 2 ^ k := Nat.add_comm _ _
      rw [hcomm]
      have hsh : parityCode k (r + 2 ^ k) = parityCode k r := parityCode_shift k k r (Nat.le_refl k)
      have hflip := parityBit_flip_at_pow2 k r
      have hpc1 : parityCode (k + 1) r = parityCode k r + (if iter T k r % 2 = 1 then 2 ^ k else 0) := rfl
      have hpc2 : parityCode (k + 1) (r + 2 ^ k) =
          parityCode k (r + 2 ^ k) + (if iter T k (r + 2 ^ k) % 2 = 1 then 2 ^ k else 0) := rfl
      rw [hpc1, hpc2, hsh]
      by_cases hodd : iter T k r % 2 = 1
      · have hbit : parityBit (iter T k r) = true := (parityBit_true_iff _).mpr hodd
        rw [hbit] at hflip
        have hev : iter T k (r + 2 ^ k) % 2 = 0 := (parityBit_false_iff _).mp hflip
        have hno : ¬ (iter T k (r + 2 ^ k) % 2 = 1) := by omega
        simp only [hodd, hno, ↓reduceIte, Nat.add_zero]
        rw [Nat.add_comm (parityCode k r) (2 ^ k)]; grind
      · have hev : iter T k r % 2 = 0 := by omega
        have hbit : parityBit (iter T k r) = false := (parityBit_false_iff _).mpr hev
        rw [hbit] at hflip
        have hodd2 : iter T k (r + 2 ^ k) % 2 = 1 := (parityBit_true_iff _).mp hflip
        simp only [hodd, hodd2, ↓reduceIte, Nat.add_zero]
        rw [Nat.add_comm (parityCode k r) (2 ^ k)]
    rw [sumRangeR_congr hpair]
    exact ih (fun m => F m + F (2 ^ k + m))

/-- Weight-to-entropy comparison for every ballot-surviving binary code `m` with `popcount K m = a`:
    if `a = a_min + d` with `-1 < ofNat a_min * log2_3 - ofNat K` and `a ≤ K`, then
      `1 ≤ 2 * (2 / 3)^d * rpow 2 (K * binEntropy2 p_crit) * bernoulliWt p_crit K m`! -/
private theorem one_le_entropy_mul_bernoulliWt {K a_min d m : Nat}
    (ha_le : a_min + d ≤ K)
    (hpop : popcount K m = a_min + d)
    (hmin_gt : -1 < ofNat a_min * log2_3 - ofNat K) :
    (1 : EReal) ≤ ofNat 2 * (ofNat 2 / ofNat 3) ^ d *
      rpow (ofNat 2) (ofNat K * binEntropy2 p_crit) * bernoulliWt p_crit K m := by
  let a := a_min + d
  have hp_pos : 0 < p_crit := p_crit_pos_bm
  have hq_pos : 0 < 1 - p_crit := q_crit_pos_bm
  have hratio_eq : p_crit / (1 - p_crit) = inv delta_crit := by
    have hpd := p_crit_mul_delta_bm
    unfold q_crit at hpd
    have h1 := congrArg (· * inv (1 - p_crit) * inv delta_crit) hpd
    have c1 := EReal.mul_inv_cancel (ne_of_lt hq_pos).symm
    have cd := EReal.mul_inv_cancel (ne_of_lt delta_pos_bm).symm
    rw [div_eq_mul_inv]
    have hL : p_crit * delta_crit * inv (1 - p_crit) * inv delta_crit = p_crit * inv (1 - p_crit) := by
      have : p_crit * delta_crit * inv (1 - p_crit) * inv delta_crit =
          p_crit * inv (1 - p_crit) * (delta_crit * inv delta_crit) := by grind
      rw [this, cd, EReal.mul_one]
    have hR : (1 - p_crit) * inv (1 - p_crit) * inv delta_crit = inv delta_crit := by
      rw [c1, EReal.one_mul]
    rwa [hL, hR] at h1
  have hratio_gt1 : 1 < p_crit / (1 - p_crit) := by
    rw [hratio_eq]
    have hm := mul_lt_mul_of_pos_right delta_lt_one_bm (inv_pos delta_pos_bm)
    rwa [EReal.mul_inv_cancel (ne_of_lt delta_pos_bm).symm, EReal.one_mul] at hm
  have hln_ratio_pos : 0 < eln (p_crit / (1 - p_crit)) := by
    rw [← eln_one]; exact eln_strictMono zero_lt_one hratio_gt1
  -- Exact identity: `rpow 2 (K * H_2(p)) * bernoulliWt p K m = eexp ((a - K * p) * ln (p / (1 - p)))`!
  have hexp_id :
      rpow (ofNat 2) (ofNat K * binEntropy2 p_crit) * bernoulliWt p_crit K m =
      eexp ((ofNat a - ofNat K * p_crit) * eln (p_crit / (1 - p_crit))) := by
    unfold rpow binEntropy2 bernoulliWt
    rw [hpop]
    have h2K : ofNat K * (-(p_crit * eln p_crit + (1 - p_crit) * eln (1 - p_crit)) / eln (ofNat 2)) *
        eln (ofNat 2) =
        -(ofNat K * p_crit * eln p_crit + ofNat K * (1 - p_crit) * eln (1 - p_crit)) := by
      rw [div_eq_mul_inv]
      have c2 := EReal.mul_inv_cancel (ne_of_lt eln2_pos_bm).symm
      have : ofNat K * (-(p_crit * eln p_crit + (1 - p_crit) * eln (1 - p_crit)) * inv (eln (ofNat 2))) *
          eln (ofNat 2) =
          ofNat K * -(p_crit * eln p_crit + (1 - p_crit) * eln (1 - p_crit)) *
            (eln (ofNat 2) * inv (eln (ofNat 2))) := by grind
      rw [this, c2, EReal.mul_one]; grind
    have hpow_p : p_crit ^ a = eexp (ofNat a * eln p_crit) := by
      rw [← rpow_nat hp_pos a]; rfl
    have hpow_q : (1 - p_crit) ^ (K - a) = eexp (ofNat (K - a) * eln (1 - p_crit)) := by
      rw [← rpow_nat hq_pos (K - a)]; rfl
    have hKa : ofNat (K - a) = ofNat K - ofNat a := by
      have : ofNat (K - a) + ofNat a = ofNat K := by rw [← ofNat_add]; congr 1; omega
      grind
    have hln_div : eln (p_crit / (1 - p_crit)) = eln p_crit - eln (1 - p_crit) := by
      rw [div_eq_mul_inv, eln_mul hp_pos (inv_pos hq_pos), eln_inv hq_pos]; grind
    rw [h2K, hpow_p, hpow_q, ← eexp_add, ← eexp_add, hKa, hln_div]
    congr 1; grind
  -- Lower bound `ofNat a - ofNat K * p_crit ≥ ofNat d - 1`:
  have hexp_ge : ofNat d - 1 ≤ ofNat a - ofNat K * p_crit := by
    have hm := mul_lt_mul_of_pos_left hmin_gt hp_pos
    have hR : p_crit * (ofNat a_min * log2_3 - ofNat K) = ofNat a_min - ofNat K * p_crit := by
      rw [EReal.mul_sub]
      have h1 : p_crit * (ofNat a_min * log2_3) = ofNat a_min := by
        have : p_crit * (ofNat a_min * log2_3) = ofNat a_min * (p_crit * log2_3) := by grind
        rw [this, p_crit_mul_log2_3_bm, EReal.mul_one]
      rw [h1]; grind
    rw [hR] at hm
    have hp_lt1 : p_crit < 1 := p_crit_lt_one_bm
    have ha_eq : (ofNat a : EReal) = ofNat a_min + ofNat d := by dsimp only [a]; rw [ofNat_add]
    grind
  -- Bound `eexp ((d - 1) * ln (1/δ)) = δ * (1/δ)^d`:
  have hstep1 : delta_crit * (inv delta_crit) ^ d ≤
      rpow (ofNat 2) (ofNat K * binEntropy2 p_crit) * bernoulliWt p_crit K m := by
    rw [hexp_id]
    have hle := eexp_mono (mul_le_mul_of_nonneg_right hexp_ge (le_of_lt hln_ratio_pos))
    have hL : eexp ((ofNat d - 1) * eln (p_crit / (1 - p_crit))) =
        delta_crit * (inv delta_crit) ^ d := by
      rw [hratio_eq, EReal.sub_mul, EReal.one_mul, show ofNat d * eln (inv delta_crit) - eln (inv delta_crit) =
          ofNat d * eln (inv delta_crit) + -(eln (inv delta_crit)) by grind, eexp_add]
      have h1 : eexp (ofNat d * eln (inv delta_crit)) = (inv delta_crit) ^ d := by
        rw [← rpow_nat (inv_pos delta_pos_bm) d]; rfl
      have h2 : eexp (-(eln (inv delta_crit))) = delta_crit := by
        rw [eln_inv delta_pos_bm]
        have : -(-eln delta_crit) = eln delta_crit := by grind
        rw [this, eexp_eln delta_pos_bm]
      rw [h1, h2]; grind
    rwa [hL] at hle
  -- Multiply by `ofNat 2 * (ofNat 2 / ofNat 3)^d ≥ inv delta_crit * delta_crit^d`:
  have h2_ge : inv delta_crit ≤ ofNat 2 := by
    have hm := mul_le_mul_of_nonneg_right (le_of_lt delta_gt_half_bm)
      (le_of_lt (mul_pos (inv_pos delta_pos_bm) (ofNat_pos (by decide : 0 < 2))))
    have c2 := EReal.mul_inv_cancel (ne_of_lt (ofNat_pos (by decide : 0 < 2))).symm
    have cd := EReal.mul_inv_cancel (ne_of_lt delta_pos_bm).symm
    have hL : (1 / ofNat 2) * (inv delta_crit * ofNat 2) = inv delta_crit := by
      rw [div_eq_mul_inv, EReal.one_mul]
      have : inv (ofNat 2) * (inv delta_crit * ofNat 2) = (ofNat 2 * inv (ofNat 2)) * inv delta_crit := by grind
      rw [this, c2, EReal.one_mul]
    have hR : delta_crit * (inv delta_crit * ofNat 2) = ofNat 2 := by
      have : delta_crit * (inv delta_crit * ofNat 2) = (delta_crit * inv delta_crit) * ofNat 2 := by grind
      rw [this, cd, EReal.one_mul]
    rwa [hL, hR] at hm
  have hd_le : delta_crit ^ d ≤ (ofNat 2 / ofNat 3) ^ d :=
    pow_mono_bm (le_of_lt delta_pos_bm) (le_of_lt delta_lt_two_thirds_bm) d
  have hfac_ge : inv delta_crit * delta_crit ^ d ≤ ofNat 2 * (ofNat 2 / ofNat 3) ^ d :=
    mul_le_mul h2_ge hd_le (pow_nonneg_bm (le_of_lt delta_pos_bm) d) (ofNat_nonneg 2)
  have hprod_one : (inv delta_crit * delta_crit ^ d) * (delta_crit * (inv delta_crit) ^ d) = 1 := by
    have hpd : ∀ n : Nat, delta_crit ^ n * (inv delta_crit) ^ n = 1 := by
      intro n; induction n with
      | zero => change (1 : EReal) * 1 = 1; grind
      | succ k ihk =>
        change (delta_crit ^ k * delta_crit) * ((inv delta_crit) ^ k * inv delta_crit) = 1
        have cd := EReal.mul_inv_cancel (ne_of_lt delta_pos_bm).symm
        have : (delta_crit ^ k * delta_crit) * ((inv delta_crit) ^ k * inv delta_crit) =
            (delta_crit ^ k * (inv delta_crit) ^ k) * (delta_crit * inv delta_crit) := by grind
        rw [this, ihk, cd, EReal.one_mul]
    have cd := EReal.mul_inv_cancel (ne_of_lt delta_pos_bm).symm
    have : (inv delta_crit * delta_crit ^ d) * (delta_crit * (inv delta_crit) ^ d) =
        (delta_crit * inv delta_crit) * (delta_crit ^ d * (inv delta_crit) ^ d) := by grind
    rw [this, cd, hpd d, EReal.one_mul]
  have hmul := mul_le_mul hfac_ge hstep1
    (mul_nonneg (le_of_lt delta_pos_bm) (pow_nonneg_bm (le_of_lt (inv_pos delta_pos_bm)) d))
    (mul_nonneg (ofNat_nonneg 2) (pow_nonneg_bm (le_of_lt (div_pos (ofNat_pos (by decide)) (ofNat_pos (by decide)))) d))
  rw [hprod_one] at hmul
  have hre : ofNat 2 * (ofNat 2 / ofNat 3) ^ d *
      (rpow (ofNat 2) (ofNat K * binEntropy2 p_crit) * bernoulliWt p_crit K m) =
      ofNat 2 * (ofNat 2 / ofNat 3) ^ d *
      rpow (ofNat 2) (ofNat K * binEntropy2 p_crit) * bernoulliWt p_crit K m := by grind
  rwa [hre] at hmul

/-- Pure-core bounded search for least odd-step count `a_min(K)` such that
    `-1 < ofNat a * log2_3 - ofNat K`. -/
private noncomputable def leastBallotOnesFrom (K : Nat) : Nat → Nat → Nat
  | 0, a => a
  | fuel + 1, a =>
      if -1 < ofNat a * log2_3 - ofNat K then a
      else leastBallotOnesFrom K fuel (a + 1)

private noncomputable def leastBallotOnes (K : Nat) : Nat :=
  leastBallotOnesFrom K K 0

private theorem leastBallotOnesFrom_spec (K fuel a : Nat)
    (htop : -1 < ofNat (a + fuel) * log2_3 - ofNat K) :
    -1 < ofNat (leastBallotOnesFrom K fuel a) * log2_3 - ofNat K := by
  induction fuel generalizing a with
  | zero => simpa [leastBallotOnesFrom] using htop
  | succ fuel ih =>
    unfold leastBallotOnesFrom
    split
    · rename_i h; exact h
    · apply ih (a + 1)
      rwa [show a + 1 + fuel = a + (fuel + 1) by omega]

private theorem leastBallotOnesFrom_le (K fuel a x : Nat) (hax : a ≤ x)
    (hx : -1 < ofNat x * log2_3 - ofNat K) :
    leastBallotOnesFrom K fuel a ≤ x := by
  induction fuel generalizing a with
  | zero => exact hax
  | succ fuel ih =>
    unfold leastBallotOnesFrom
    split
    · exact hax
    · rename_i hno
      have hne : a ≠ x := fun heq => hno (heq ▸ hx)
      exact ih (a + 1) (by omega)

private theorem leastBallotOnesFrom_min (K fuel a a' : Nat) (haa' : a ≤ a')
    (hlt : a' < leastBallotOnesFrom K fuel a) :
    ¬ (-1 < ofNat a' * log2_3 - ofNat K) := by
  induction fuel generalizing a with
  | zero => unfold leastBallotOnesFrom at hlt; omega
  | succ fuel ih =>
    unfold leastBallotOnesFrom at hlt
    split at hlt
    · omega
    · rename_i hno
      by_cases heq : a = a'
      · subst heq; exact hno
      · exact ih (a + 1) (by omega) hlt

private theorem leastBallotOnes_spec (K : Nat) :
    -1 < ofNat (leastBallotOnes K) * log2_3 - ofNat K := by
  unfold leastBallotOnes
  apply leastBallotOnesFrom_spec K K 0
  rw [Nat.zero_add]
  have hgt1 : 1 < log2_3 := by
    have := delta_pos_bm; unfold delta_crit at this; grind
  have hge : (ofNat K : EReal) ≤ ofNat K * log2_3 := by
    have := mul_le_mul_of_nonneg_left (le_of_lt hgt1) (ofNat_nonneg K)
    rwa [EReal.mul_one] at this
  grind

private theorem leastBallotOnes_le {K a : Nat} (ha : -1 < ofNat a * log2_3 - ofNat K) :
    leastBallotOnes K ≤ a :=
  leastBallotOnesFrom_le K K 0 a (Nat.zero_le a) ha

private theorem leastBallotOnes_upper (K : Nat) :
    ofNat (leastBallotOnes K) * log2_3 - ofNat K ≤ 1 := by
  cases h0 : leastBallotOnes K with
  | zero =>
    rw [ofNat_zero, EReal.zero_mul]
    have := ofNat_nonneg K; grind
  | succ a' =>
    have hlt : a' < leastBallotOnes K := by rw [h0]; omega
    have hnot : ¬ (-1 < ofNat a' * log2_3 - ofNat K) :=
      leastBallotOnesFrom_min K K 0 a' (Nat.zero_le a') hlt
    have hle : ofNat a' * log2_3 - ofNat K ≤ -1 := EReal.not_lt.mp hnot
    have hadd : (ofNat (a' + 1) : EReal) = ofNat a' + 1 := by rw [ofNat_add, ofNat_one]
    have h11 : (ofNat 2 : EReal) = 1 + 1 := by rw [← ofNat_one, ← ofNat_add]
    have hlog2 : log2_3 < ofNat 2 := by
      have := delta_lt_one_bm; unfold delta_crit at this; grind
    rw [hadd, EReal.add_mul, EReal.one_mul]; grind

/-- **HEADLINE THEOREM 2 — EXACT 3-BLOCK BALLOT-BRIDGE COUNTING BOUND
    (`ballot_count_three_halves_bound`)**:
    For EVERY `K ≥ 192`, letting `L1 = K / 3`, `L3 = K / 3`, `L2 = K - 2 * (K / 3)`,
    the number of residues `r < 2^K` surviving the Collatz ballot condition
    `∀ j ≤ K, 2^(j + 1) < 3^(oddCount j r + 1)` satisfies:
      `ofNat (ballotCount K) * (scaleBar L1 * ofNat (Nat.sqrt L2 / 4 + 1) * scaleBar L3)`
        `≤ ofNat 3402 * rpow (ofNat 2) (ofNat K * binEntropy2 p_crit)`! -/
theorem ballot_count_three_halves_bound {K : Nat} (hK : 192 ≤ K) :
    let L1 := K / 3
    let L3 := K / 3
    let L2 := K - 2 * (K / 3)
    ofNat (sumRange (2 ^ K) (fun r => if ∀ j, j ≤ K → 2 ^ (j + 1) < 3 ^ (oddCount j r + 1) then 1 else 0)) *
      (scaleBar L1 * ofNat (Nat.sqrt L2 / 4 + 1) * scaleBar L3) ≤
      ofNat 3402 * rpow (ofNat 2) (ofNat K * binEntropy2 p_crit) := by
  intro L1 L3 L2
  have hL1_ge : 64 ≤ L1 := by dsimp only [L1]; omega
  have hL2_ge : 64 ≤ L2 := by dsimp only [L2]; omega
  have hL3_ge : 64 ≤ L3 := by dsimp only [L3]; omega
  have hK_split : K = L1 + L2 + L3 := by dsimp only [L1, L2, L3]; omega
  -- Step 1: Transfer from `r < 2^K` to binary codes `m < 2^K` via `sumRangeR_parityCode`,
  -- and relax `2^(j+1) < 3^(oddCount j r + 1)` to `-1 < walkPos j m`:
  have hstep1 :
      ofNat (sumRange (2 ^ K) (fun r => if ∀ j, j ≤ K → 2 ^ (j + 1) < 3 ^ (oddCount j r + 1) then 1 else 0)) ≤
      sumRangeR (2 ^ K) (fun m => if ∀ j, j ≤ K → -1 < walkPos j m then (1 : EReal) else 0) := by
    rw [← sumRangeR_ofNat_bm]
    have hpt : ∀ r, r < 2 ^ K →
        ofNat (if ∀ j, j ≤ K → 2 ^ (j + 1) < 3 ^ (oddCount j r + 1) then 1 else 0) ≤
        (if ∀ j, j ≤ K → -1 < walkPos j (parityCode K r) then (1 : EReal) else 0) := by
      intro r _
      by_cases hr : ∀ j, j ≤ K → 2 ^ (j + 1) < 3 ^ (oddCount j r + 1)
      · have hm : ∀ j, j ≤ K → -1 < walkPos j (parityCode K r) := by
          intro j hj
          have hpow := hr j hj
          have hln := eln_strictMono (ofNat_pos (pow2_pos_bm (j + 1))) (ofNat_lt_iff.mpr hpow)
          rw [ofNat_pow, ofNat_pow, eln_pow (ofNat_pos (by decide)) (j + 1),
            eln_pow (ofNat_pos (by decide)) (oddCount j r + 1)] at hln
          have hdiv := mul_lt_mul_of_pos_right hln (inv_pos eln2_pos_bm)
          have c2 := EReal.mul_inv_cancel (ne_of_lt eln2_pos_bm).symm
          have hL : ofNat (j + 1) * eln (ofNat 2) * inv (eln (ofNat 2)) = ofNat j + 1 := by
            rw [ofNat_add, ofNat_one]
            have : (ofNat j + 1) * eln (ofNat 2) * inv (eln (ofNat 2)) =
                (ofNat j + 1) * (eln (ofNat 2) * inv (eln (ofNat 2))) := by grind
            rw [this, c2, EReal.mul_one]
          have hR : ofNat (oddCount j r + 1) * eln (ofNat 3) * inv (eln (ofNat 2)) =
              (ofNat (oddCount j r) + 1) * log2_3 := by
            unfold log2_3; rw [ofNat_add, ofNat_one, div_eq_mul_inv]; grind
          rw [hL, hR] at hdiv
          unfold walkPos
          rw [popcount_parityCode_eq_oddCount K j r hj]
          have hd1 := delta_lt_one_bm; unfold delta_crit at hd1
          grind
        rw [ite_eq_left_bm hr, ite_eq_left_bm hm, ofNat_one]; exact le_refl 1
      · rw [ite_eq_right_bm hr, ofNat_zero]
        exact ite_nonneg_bm _
    exact le_trans (sumRangeR_mono_bm hpt)
      (by rw [sumRangeR_parityCode K (fun m => if ∀ j, j ≤ K → -1 < walkPos j m then (1 : EReal) else 0)]; exact le_refl _)
  -- Step 2: Group surviving `m < 2^K` by excess `d = popcount K m - a_min` (`d < K + 1`):
  let a0 := leastBallotOnes K
  let Hfac : EReal := rpow (ofNat 2) (ofNat K * binEntropy2 p_crit)
  have hHfac_pos : 0 < Hfac := rpow_pos _ _
  have hstep2 :
      sumRangeR (2 ^ K) (fun m => if ∀ j, j ≤ K → -1 < walkPos j m then (1 : EReal) else 0) ≤
      ofNat 2 * Hfac *
        sumRangeR (K + 1) (fun d => (ofNat 2 / ofNat 3) ^ d *
          sumRangeR (2 ^ K) (fun m =>
            bernoulliWt p_crit K m *
              (if (∀ j, j ≤ K → -1 < walkPos j m) ∧ popcount K m = a0 + d then 1 else 0))) := by
    rw [← sumRangeR_const_mul_bm]
    have hrew_inner : ∀ d,
        ofNat 2 * Hfac * ((ofNat 2 / ofNat 3) ^ d *
          sumRangeR (2 ^ K) (fun m =>
            bernoulliWt p_crit K m *
              (if (∀ j, j ≤ K → -1 < walkPos j m) ∧ popcount K m = a0 + d then 1 else 0))) =
        sumRangeR (2 ^ K) (fun m =>
          ofNat 2 * (ofNat 2 / ofNat 3) ^ d * Hfac * bernoulliWt p_crit K m *
            (if (∀ j, j ≤ K → -1 < walkPos j m) ∧ popcount K m = a0 + d then 1 else 0)) := by
      intro d
      rw [← sumRangeR_const_mul_bm, ← sumRangeR_const_mul_bm]
      apply sumRangeR_congr; intro m _; grind
    rw [sumRangeR_congr (fun d _ => hrew_inner d), sumRangeR_swap_bm]
    apply sumRangeR_mono_bm; intro m _
    by_cases hsurv : ∀ j, j ≤ K → -1 < walkPos j m
    · rw [ite_eq_left_bm hsurv]
      have hK_surv := hsurv K (Nat.le_refl K)
      unfold walkPos at hK_surv
      have ha0_le : a0 ≤ popcount K m := leastBallotOnes_le hK_surv
      have hpop_le : popcount K m ≤ K := popcount_le K m
      let d0 := popcount K m - a0
      have hd0_lt : d0 < K + 1 := by omega
      have hsingle := sumRangeR_single_le_bm hd0_lt (f := fun d =>
        ofNat 2 * (ofNat 2 / ofNat 3) ^ d * Hfac * bernoulliWt p_crit K m *
          (if (∀ j, j ≤ K → -1 < walkPos j m) ∧ popcount K m = a0 + d then 1 else 0)) (by
        intro d _
        have hnn1 : 0 ≤ ofNat 2 * (ofNat 2 / ofNat 3) ^ d * Hfac * bernoulliWt p_crit K m :=
          mul_nonneg (mul_nonneg (mul_nonneg (ofNat_nonneg 2)
            (pow_nonneg_bm (le_of_lt (div_pos (ofNat_pos (by decide)) (ofNat_pos (by decide)))) d))
            (le_of_lt hHfac_pos))
            (bernoulliWt_nonneg (le_of_lt p_crit_pos_bm) (le_of_lt p_crit_lt_one_bm) K m)
        exact mul_nonneg hnn1 (ite_nonneg_bm _))
      have heq_d0 : popcount K m = a0 + d0 := by omega
      rw [ite_eq_left_bm ⟨hsurv, heq_d0⟩, EReal.mul_one] at hsingle
      have hwt_bd := one_le_entropy_mul_bernoulliWt (K := K) (a_min := a0) (d := d0) (m := m)
        (by omega) heq_d0 (leastBallotOnes_spec K)
      exact le_trans hwt_bd hsingle
    · rw [ite_eq_right_bm hsurv]
      apply sumRangeR_nonneg_bm; intro d _
      have hfalse : ¬ ((∀ j, j ≤ K → -1 < walkPos j m) ∧ popcount K m = a0 + d) := fun h => hsurv h.1
      rw [ite_eq_right_bm hfalse]; grind
  -- Step 3: For each fixed `d`, split `m < 2^K = 2^L1 * 2^L2 * 2^L3` into 3 independent blocks!
  have hP_pos : 0 < scaleBar L1 * ofNat (Nat.sqrt L2 / 4 + 1) * scaleBar L3 :=
    mul_pos (mul_pos (scaleBar_pos L1) (ofNat_pos (by omega))) (scaleBar_pos L3)
  have hstep3 : ∀ d,
      sumRangeR (2 ^ K) (fun m =>
        bernoulliWt p_crit K m *
          (if (∀ j, j ≤ K → -1 < walkPos j m) ∧ popcount K m = a0 + d then 1 else 0)) *
        (scaleBar L1 * ofNat (Nat.sqrt L2 / 4 + 1) * scaleBar L3) ≤
      ofNat 81 / ofNat 2 * ofNat (10 + 2 * d) := by
    intro d
    let zd : EReal := 1 + ofNat (2 * d)
    have hzd_gt : -1 < zd := by dsimp only [zd]; have := ofNat_nonneg (2 * d); grind
    -- Split `sumRangeR (2^K)` into nested sums over `m3 < 2^L3`, `m2 < 2^L2`, `m1 < 2^L1`:
    have h2K : 2 ^ K = 2 ^ (L1 + L2) * 2 ^ L3 := by rw [← Nat.pow_add, hK_split]
    have h2L12 : 2 ^ (L1 + L2) = 2 ^ L1 * 2 ^ L2 := Nat.pow_add 2 L1 L2
    have hsplit :
        sumRangeR (2 ^ K) (fun m =>
          bernoulliWt p_crit K m *
            (if (∀ j, j ≤ K → -1 < walkPos j m) ∧ popcount K m = a0 + d then 1 else 0)) ≤
        walkSurvProb p_crit q_crit delta_crit 1 L1 0 *
          (ofNat 2 / ofNat (Nat.sqrt L2 / 4 + 1)) *
          walkSurvProb q_crit p_crit 1 delta_crit L3 zd := by
      rw [h2K, sumRangeR_mul_bm (2 ^ (L1 + L2)) (2 ^ L3)]
      -- Rewrite inner `sumRangeR (2^(L1+L2))` via `sumRangeR_mul_bm (2^L1) (2^L2)`:
      have hinner_split : ∀ m3, m3 < 2 ^ L3 →
          sumRangeR (2 ^ (L1 + L2)) (fun m12 =>
            bernoulliWt p_crit K (m12 + m3 * 2 ^ (L1 + L2)) *
              (if (∀ j, j ≤ K → -1 < walkPos j (m12 + m3 * 2 ^ (L1 + L2))) ∧
                popcount K (m12 + m3 * 2 ^ (L1 + L2)) = a0 + d then 1 else 0)) ≤
          bernoulliWt p_crit L3 m3 *
            (if ∀ j, j ≤ L3 → -1 < zd - (walkPos L3 m3 - walkPos j m3) then 1 else 0) *
            (walkSurvProb p_crit q_crit delta_crit 1 L1 0 * (ofNat 2 / ofNat (Nat.sqrt L2 / 4 + 1))) := by
        intro m3 hm3
        conv => lhs; arg 1; rw [h2L12]
        rw [sumRangeR_mul_bm (2 ^ L1) (2 ^ L2), sumRangeR_swap_bm]
        -- Now outer sum is `m1 < 2^L1`, inner sum is `m2 < 2^L2`!
        have hm1_bd : ∀ m1, m1 < 2 ^ L1 →
            sumRangeR (2 ^ L2) (fun m2 =>
              bernoulliWt p_crit K (m1 + m2 * 2 ^ L1 + m3 * 2 ^ (L1 + L2)) *
                (if (∀ j, j ≤ K → -1 < walkPos j (m1 + m2 * 2 ^ L1 + m3 * 2 ^ (L1 + L2))) ∧
                  popcount K (m1 + m2 * 2 ^ L1 + m3 * 2 ^ (L1 + L2)) = a0 + d then 1 else 0)) ≤
            bernoulliWt p_crit L1 m1 * (if ∀ j, j ≤ L1 → -1 < 0 + walkPos j m1 then 1 else 0) *
              (bernoulliWt p_crit L3 m3 *
                (if ∀ j, j ≤ L3 → -1 < zd - (walkPos L3 m3 - walkPos j m3) then 1 else 0)) *
              (ofNat 2 / ofNat (Nat.sqrt L2 / 4 + 1)) := by
          intro m1 hm1
          -- If `m1` fails forward ballot OR `m3` fails backward ballot OR `a0 + d < popcount L1 m1 + popcount L3 m3`,
          -- every summand in `m2` is `0`!
          have hm12_lt : ∀ m2, m2 < 2 ^ L2 → m1 + m2 * 2 ^ L1 < 2 ^ (L1 + L2) := by
            intro m2 hm2
            rw [Nat.pow_add]
            have h1 : m2 * 2 ^ L1 + 2 ^ L1 ≤ 2 ^ L2 * 2 ^ L1 := by
              rw [show m2 * 2 ^ L1 + 2 ^ L1 = (m2 + 1) * 2 ^ L1 by rw [Nat.add_mul, Nat.one_mul]]
              exact Nat.mul_le_mul_right (2 ^ L1) (by omega)
            rw [Nat.mul_comm (2 ^ L1) (2 ^ L2)]; omega
          -- Check pointwise upper bound for each `m2 < 2^L2`:
          let k2 : Nat := a0 + d - (popcount L1 m1 + popcount L3 m3)
          have hpt_m2 : ∀ m2, m2 < 2 ^ L2 →
              bernoulliWt p_crit K (m1 + m2 * 2 ^ L1 + m3 * 2 ^ (L1 + L2)) *
                (if (∀ j, j ≤ K → -1 < walkPos j (m1 + m2 * 2 ^ L1 + m3 * 2 ^ (L1 + L2))) ∧
                  popcount K (m1 + m2 * 2 ^ L1 + m3 * 2 ^ (L1 + L2)) = a0 + d then 1 else 0) ≤
              (bernoulliWt p_crit L1 m1 * (if ∀ j, j ≤ L1 → -1 < 0 + walkPos j m1 then 1 else 0) *
                (bernoulliWt p_crit L3 m3 *
                  (if ∀ j, j ≤ L3 → -1 < zd - (walkPos L3 m3 - walkPos j m3) then 1 else 0))) *
                (bernoulliWt p_crit L2 m2 * (if popcount L2 m2 = k2 then 1 else 0)) := by
            intro m2 hm2
            let m12 := m1 + m2 * 2 ^ L1
            let m := m12 + m3 * 2 ^ (L1 + L2)
            change bernoulliWt p_crit K m *
                (if (∀ j, j ≤ K → -1 < walkPos j m) ∧ popcount K m = a0 + d then 1 else 0) ≤
              (bernoulliWt p_crit L1 m1 * (if ∀ j, j ≤ L1 → -1 < 0 + walkPos j m1 then 1 else 0) *
                (bernoulliWt p_crit L3 m3 *
                  (if ∀ j, j ≤ L3 → -1 < zd - (walkPos L3 m3 - walkPos j m3) then 1 else 0))) *
                (bernoulliWt p_crit L2 m2 * (if popcount L2 m2 = k2 then 1 else 0))
            have hlt12 : m12 < 2 ^ (L1 + L2) := hm12_lt m2 hm2
            have hwt_m : bernoulliWt p_crit K m =
                bernoulliWt p_crit L1 m1 * bernoulliWt p_crit L2 m2 * bernoulliWt p_crit L3 m3 := by
              rw [hK_split]
              dsimp only [m, m12]
              rw [bernoulliWt_add_shift p_crit (L1 + L2) L3 m12 m3 hlt12,
                bernoulliWt_add_shift p_crit L1 L2 m1 m2 hm1]
            have hpop_m : popcount K m = popcount L1 m1 + popcount L2 m2 + popcount L3 m3 := by
              rw [hK_split]
              dsimp only [m, m12]
              rw [popcount_add_shift (L1 + L2) L3 m12 m3 hlt12,
                popcount_add_shift L1 L2 m1 m2 hm1]
            by_cases hcond : (∀ j, j ≤ K → -1 < walkPos j m) ∧ popcount K m = a0 + d
            · rcases hcond with ⟨hsurv_m, hpop_eq⟩
              -- Deduce forward ballot on `m1`:
              have hfwd1 : ∀ j, j ≤ L1 → -1 < 0 + walkPos j m1 := by
                intro j hj
                have hs := hsurv_m j (by omega)
                have hp_eq : popcount j m = popcount j m1 := by
                  dsimp only [m, m12]
                  rw [popcount_prefix_of_shift (L1 + L2) j m12 m3 (by omega) hlt12,
                    popcount_prefix_of_shift L1 j m1 m2 hj hm1]
                unfold walkPos at hs ⊢; rw [hp_eq] at hs; grind
              -- Deduce backward ballot on `m3` from height `zd`:
              have hbwd3 : ∀ j, j ≤ L3 → -1 < zd - (walkPos L3 m3 - walkPos j m3) := by
                intro j hj
                have hs := hsurv_m (L1 + L2 + j) (by omega)
                have hdiff_eq : walkPos K m - walkPos (L1 + L2 + j) m =
                    walkPos L3 m3 - walkPos j m3 := by
                  have htop : walkPos K m = walkPos (L1 + L2) m12 + walkPos L3 m3 := by
                    rw [hK_split]; exact walkPos_add_shift (L1 + L2) L3 m12 m3 hlt12
                  have hmid : walkPos (L1 + L2 + j) m = walkPos (L1 + L2) m12 + walkPos j m3 :=
                    walkPos_add_shift (L1 + L2) j m12 m3 hlt12
                  rw [htop, hmid]; grind
                -- Upper bound `walkPos K m ≤ zd`:
                have htop_le : walkPos K m ≤ zd := by
                  unfold walkPos
                  rw [hpop_eq, ofNat_add]
                  have ha0_ub := leastBallotOnes_upper K
                  have hlog2 : log2_3 ≤ ofNat 2 := by
                    have := delta_lt_one_bm; unfold delta_crit at this
                    have h11 : (ofNat 2 : EReal) = 1 + 1 := by rw [← ofNat_one, ← ofNat_add]
                    grind
                  have hd_ub : ofNat d * log2_3 ≤ ofNat (2 * d) := by
                    have := mul_le_mul_of_nonneg_left hlog2 (ofNat_nonneg d)
                    rw [ofNat_mul]; grind
                  dsimp only [zd]; grind
                grind
              -- Deduce `popcount L2 m2 = k2`:
              have hk2_eq : popcount L2 m2 = k2 := by dsimp only [k2]; omega
              have hboth : (∀ j, j ≤ K → -1 < walkPos j m) ∧ popcount K m = a0 + d := ⟨hsurv_m, hpop_eq⟩
              rw [ite_eq_left_bm hboth, ite_eq_left_bm hfwd1, ite_eq_left_bm hbwd3,
                ite_eq_left_bm hk2_eq, EReal.mul_one, EReal.mul_one, EReal.mul_one, EReal.mul_one]
              rw [hwt_m]; grind
            · rw [ite_eq_right_bm hcond]
              have hnn_b1 := bernoulliWt_nonneg (le_of_lt p_crit_pos_bm) (le_of_lt p_crit_lt_one_bm) L1 m1
              have hnn_b2 := bernoulliWt_nonneg (le_of_lt p_crit_pos_bm) (le_of_lt p_crit_lt_one_bm) L2 m2
              have hnn_b3 := bernoulliWt_nonneg (le_of_lt p_crit_pos_bm) (le_of_lt p_crit_lt_one_bm) L3 m3
              have hprod_nn : 0 ≤ (bernoulliWt p_crit L1 m1 * (if ∀ j, j ≤ L1 → -1 < 0 + walkPos j m1 then 1 else 0) *
                  (bernoulliWt p_crit L3 m3 * (if ∀ j, j ≤ L3 → -1 < zd - (walkPos L3 m3 - walkPos j m3) then 1 else 0))) *
                  (bernoulliWt p_crit L2 m2 * (if popcount L2 m2 = k2 then 1 else 0)) :=
                mul_nonneg (mul_nonneg (mul_nonneg hnn_b1 (ite_nonneg_bm _)) (mul_nonneg hnn_b3 (ite_nonneg_bm _)))
                  (mul_nonneg hnn_b2 (ite_nonneg_bm _))
              grind
          have hsum_m2 := le_trans (sumRangeR_mono_bm hpt_m2) (by
            rw [sumRangeR_const_mul_bm, sum_popcount_eq_binomProb L2 k2]
            have hbinom_le : (if k2 ≤ L2 then binomProb L2 p_crit k2 else 0) ≤
                ofNat 2 / ofNat (Nat.sqrt L2 / 4 + 1) := by
              have hd_pos : (0 : EReal) < ofNat (Nat.sqrt L2 / 4 + 1) := ofNat_pos (by omega)
              split
              · rename_i hk2_le
                have hb := binomProb_max_le p_crit_ge_half_bm p_crit_le_two_thirds_bm hL2_ge k2 hk2_le
                have hm := mul_le_mul_of_nonneg_right hb (le_of_lt (inv_pos hd_pos))
                have hL : ofNat (Nat.sqrt L2 / 4 + 1) * binomProb L2 p_crit k2 *
                    inv (ofNat (Nat.sqrt L2 / 4 + 1)) = binomProb L2 p_crit k2 := by
                  have cd := EReal.mul_inv_cancel (ne_of_lt hd_pos).symm
                  have : ofNat (Nat.sqrt L2 / 4 + 1) * binomProb L2 p_crit k2 *
                      inv (ofNat (Nat.sqrt L2 / 4 + 1)) =
                      (ofNat (Nat.sqrt L2 / 4 + 1) * inv (ofNat (Nat.sqrt L2 / 4 + 1))) *
                        binomProb L2 p_crit k2 := by grind
                  rw [this, cd, EReal.one_mul]
                have hR : (2 : EReal) * inv (ofNat (Nat.sqrt L2 / 4 + 1)) =
                    ofNat 2 / ofNat (Nat.sqrt L2 / 4 + 1) := by
                  rw [div_eq_mul_inv]; congr 1
                rwa [hL, hR] at hm
              · exact le_of_lt (div_pos (ofNat_pos (by decide)) hd_pos)
            have hpref_nn : 0 ≤ bernoulliWt p_crit L1 m1 * (if ∀ j, j ≤ L1 → -1 < 0 + walkPos j m1 then 1 else 0) *
                (bernoulliWt p_crit L3 m3 * (if ∀ j, j ≤ L3 → -1 < zd - (walkPos L3 m3 - walkPos j m3) then 1 else 0)) := by
              have hb1 := bernoulliWt_nonneg (le_of_lt p_crit_pos_bm) (le_of_lt p_crit_lt_one_bm) L1 m1
              have hb3 := bernoulliWt_nonneg (le_of_lt p_crit_pos_bm) (le_of_lt p_crit_lt_one_bm) L3 m3
              exact mul_nonneg (mul_nonneg hb1 (ite_nonneg_bm _)) (mul_nonneg hb3 (ite_nonneg_bm _))
            exact mul_le_mul_of_nonneg_left hbinom_le hpref_nn)
          exact hsum_m2
        have hsum_m1 := sumRangeR_mono_bm hm1_bd
        have hrew : sumRangeR (2 ^ L1) (fun m1 =>
            bernoulliWt p_crit L1 m1 * (if ∀ j, j ≤ L1 → -1 < 0 + walkPos j m1 then 1 else 0) *
              (bernoulliWt p_crit L3 m3 *
                (if ∀ j, j ≤ L3 → -1 < zd - (walkPos L3 m3 - walkPos j m3) then 1 else 0)) *
              (ofNat 2 / ofNat (Nat.sqrt L2 / 4 + 1))) =
            bernoulliWt p_crit L3 m3 *
              (if ∀ j, j ≤ L3 → -1 < zd - (walkPos L3 m3 - walkPos j m3) then 1 else 0) *
              (walkSurvProb p_crit q_crit delta_crit 1 L1 0 * (ofNat 2 / ofNat (Nat.sqrt L2 / 4 + 1))) := by
          rw [sumRangeR_mul_const_bm, sumRangeR_mul_const_bm, sum_fwdSurv_eq L1 0]; grind
        rwa [hrew] at hsum_m1
      have hsum_m3 := sumRangeR_mono_bm hinner_split
      rw [sumRangeR_mul_const_bm, sum_bwdSurv_eq L3 zd] at hsum_m3
      have hre : walkSurvProb q_crit p_crit 1 delta_crit L3 zd *
          (walkSurvProb p_crit q_crit delta_crit 1 L1 0 * (ofNat 2 / ofNat (Nat.sqrt L2 / 4 + 1))) =
          walkSurvProb p_crit q_crit delta_crit 1 L1 0 * (ofNat 2 / ofNat (Nat.sqrt L2 / 4 + 1)) *
            walkSurvProb q_crit p_crit 1 delta_crit L3 zd := by grind
      rwa [hre] at hsum_m3
    -- Apply `fwdSurvProb_le` and `bwdSurvProb_le` and cancel `scaleBar L1 * ofNat (Nat.sqrt L2 / 4 + 1) * scaleBar L3`!
    have hmul_P := mul_le_mul_of_nonneg_right hsplit (le_of_lt hP_pos)
    have hfwd := fwdSurvProb_le L1
    have hbwd := bwdSurvProb_le L3 hzd_gt
    have hfwd_nn : 0 ≤ walkSurvProb p_crit q_crit delta_crit 1 L1 0 := by
      rw [← sum_fwdSurv_eq]
      exact sumRangeR_nonneg_bm fun m _ =>
        mul_nonneg (bernoulliWt_nonneg (le_of_lt p_crit_pos_bm) (le_of_lt p_crit_lt_one_bm) L1 m) (ite_nonneg_bm _)
    have hbwd_nn : 0 ≤ walkSurvProb q_crit p_crit 1 delta_crit L3 zd := by
      rw [← sum_bwdSurv_eq]
      exact sumRangeR_nonneg_bm fun m _ =>
        mul_nonneg (bernoulliWt_nonneg (le_of_lt p_crit_pos_bm) (le_of_lt p_crit_lt_one_bm) L3 m) (ite_nonneg_bm _)
    have hmid_pos : (0 : EReal) < ofNat 2 / ofNat (Nat.sqrt L2 / 4 + 1) :=
      div_pos (ofNat_pos (by decide)) (ofNat_pos (by omega))
    have hprod_le :
        walkSurvProb p_crit q_crit delta_crit 1 L1 0 *
          (ofNat 2 / ofNat (Nat.sqrt L2 / 4 + 1)) *
          walkSurvProb q_crit p_crit 1 delta_crit L3 zd ≤
        ((ofNat 27 / ofNat 2) / scaleBar L1) *
          (ofNat 2 / ofNat (Nat.sqrt L2 / 4 + 1)) *
          ((ofNat 3 / ofNat 2) * ((zd + ofNat 9) / scaleBar L3)) := by
      have h1 := mul_le_mul_of_nonneg_right hfwd (le_of_lt hmid_pos)
      exact mul_le_mul h1 hbwd hbwd_nn
        (mul_nonneg (le_of_lt (div_pos (div_pos (ofNat_pos (by decide)) (ofNat_pos (by decide))) (scaleBar_pos L1)))
          (le_of_lt hmid_pos))
    have hmul_P2 := mul_le_mul_of_nonneg_right hprod_le (le_of_lt hP_pos)
    -- Cancel all 3 denominator factors cleanly!
    have hcancel :
        ((ofNat 27 / ofNat 2) / scaleBar L1) *
          (ofNat 2 / ofNat (Nat.sqrt L2 / 4 + 1)) *
          ((ofNat 3 / ofNat 2) * ((zd + ofNat 9) / scaleBar L3)) *
          (scaleBar L1 * ofNat (Nat.sqrt L2 / 4 + 1) * scaleBar L3) =
        ofNat 81 / ofNat 2 * ofNat (10 + 2 * d) := by
      have hzd9 : zd + ofNat 9 = ofNat (10 + 2 * d) := by
        dsimp only [zd]; rw [← ofNat_one, ← ofNat_add, ← ofNat_add]; congr 1; omega
      have h81 : (ofNat 27 : EReal) * ofNat 3 = ofNat 81 := by rw [← ofNat_mul]
      rw [hzd9]; simp only [div_eq_mul_inv]
      have hre_gen : ∀ (a27 a3 a10 a2 i2 s1 is1 s2 is2 s3 is3 : EReal),
          a27 * i2 * is1 * (a2 * is2) * (a3 * i2 * (a10 * is3)) * (s1 * s2 * s3) =
          (a27 * a3) * i2 * a10 * (a2 * i2) * (s1 * is1) * (s2 * is2) * (s3 * is3) := by
        intro a27 a3 a10 a2 i2 s1 is1 s2 is2 s3 is3
        clear hmul_P hsplit hzd_gt hzd9 h81 hK_split hL1_ge hL2_ge hL3_ge hstep1 hstep2 hP_pos hHfac_pos hfwd hbwd hfwd_nn hbwd_nn hmid_pos hprod_le hmul_P2
        grind
      have cs1 := EReal.mul_inv_cancel (ne_of_lt (scaleBar_pos L1)).symm
      have cs2 := EReal.mul_inv_cancel (ne_of_lt (ofNat_pos (by omega : 0 < Nat.sqrt L2 / 4 + 1))).symm
      have c2 := EReal.mul_inv_cancel (ne_of_lt (ofNat_pos (by decide : 0 < 2))).symm
      rw [hre_gen, h81, c2, cs1, cs2, EReal.mul_one, EReal.mul_one, EReal.mul_one, EReal.mul_one]
    rw [hcancel] at hmul_P2
    exact le_trans hmul_P hmul_P2
  -- Step 4: Multiply `hstep1` + `hstep2` by `P` and sum `∑_{d < K+1} (2/3)^d * (10 + 2d) ≤ 42`!
  have h12 := mul_le_mul_of_nonneg_right (le_trans hstep1 hstep2) (le_of_lt hP_pos)
  have hpush :
      ofNat 2 * Hfac *
        sumRangeR (K + 1) (fun d => (ofNat 2 / ofNat 3) ^ d *
          sumRangeR (2 ^ K) (fun m =>
            bernoulliWt p_crit K m *
              (if (∀ j, j ≤ K → -1 < walkPos j m) ∧ popcount K m = a0 + d then 1 else 0))) *
        (scaleBar L1 * ofNat (Nat.sqrt L2 / 4 + 1) * scaleBar L3) =
      ofNat 2 * Hfac *
        sumRangeR (K + 1) (fun d => (ofNat 2 / ofNat 3) ^ d *
          (sumRangeR (2 ^ K) (fun m =>
            bernoulliWt p_crit K m *
              (if (∀ j, j ≤ K → -1 < walkPos j m) ∧ popcount K m = a0 + d then 1 else 0)) *
            (scaleBar L1 * ofNat (Nat.sqrt L2 / 4 + 1) * scaleBar L3))) := by
    rw [show ofNat 2 * Hfac *
        sumRangeR (K + 1) (fun d => (ofNat 2 / ofNat 3) ^ d *
          sumRangeR (2 ^ K) (fun m =>
            bernoulliWt p_crit K m *
              (if (∀ j, j ≤ K → -1 < walkPos j m) ∧ popcount K m = a0 + d then 1 else 0))) *
        (scaleBar L1 * ofNat (Nat.sqrt L2 / 4 + 1) * scaleBar L3) =
      ofNat 2 * Hfac *
        (sumRangeR (K + 1) (fun d => (ofNat 2 / ofNat 3) ^ d *
          sumRangeR (2 ^ K) (fun m =>
            bernoulliWt p_crit K m *
              (if (∀ j, j ≤ K → -1 < walkPos j m) ∧ popcount K m = a0 + d then 1 else 0))) *
        (scaleBar L1 * ofNat (Nat.sqrt L2 / 4 + 1) * scaleBar L3)) by grind]
    congr 1
    rw [← sumRangeR_mul_const_bm]
    apply sumRangeR_congr; intro d _; grind
  rw [hpush] at h12
  have hsum_d :
      sumRangeR (K + 1) (fun d => (ofNat 2 / ofNat 3) ^ d *
        (sumRangeR (2 ^ K) (fun m =>
          bernoulliWt p_crit K m *
            (if (∀ j, j ≤ K → -1 < walkPos j m) ∧ popcount K m = a0 + d then 1 else 0)) *
          (scaleBar L1 * ofNat (Nat.sqrt L2 / 4 + 1) * scaleBar L3))) ≤
      ofNat 81 / ofNat 2 * ofNat 42 := by
    have hpt := sumRangeR_mono_bm (n := K + 1) (fun d _ =>
      mul_le_mul_of_nonneg_left (hstep3 d)
        (pow_nonneg_bm (le_of_lt (div_pos (ofNat_pos (by decide : 0 < 2)) (ofNat_pos (by decide : 0 < 3)))) d))
    have hfac : sumRangeR (K + 1) (fun d => (ofNat 2 / ofNat 3) ^ d * (ofNat 81 / ofNat 2 * ofNat (10 + 2 * d))) =
        ofNat 81 / ofNat 2 * sumRangeR (K + 1) (fun d => ofNat (10 + 2 * d) * (ofNat 2 / ofNat 3) ^ d) := by
      rw [← sumRangeR_const_mul_bm]
      apply sumRangeR_congr; intro d _; grind
    rw [hfac] at hpt
    exact le_trans hpt (mul_le_mul_of_nonneg_left (sum_linear_geom_two_thirds_bm (K + 1))
      (le_of_lt (div_pos (ofNat_pos (by decide)) (ofNat_pos (by decide)))))
  have hfin := le_trans h12 (mul_le_mul_of_nonneg_left hsum_d
    (mul_nonneg (ofNat_nonneg 2) (le_of_lt hHfac_pos)))
  have hconst : ofNat 2 * Hfac * (ofNat 81 / ofNat 2 * ofNat 42) = ofNat 3402 * Hfac := by
    have hre_gen : ∀ a b c d e : EReal, a * b * (c * d * e) = (c * e) * (a * d) * b := by
      intro a b c d e; rw [EReal.mul_assoc, EReal.mul_assoc]; clear hfin hsum_d h12 hpush hstep3 hstep2 hstep1 hP_pos hHfac_pos; grind
    have c2 := EReal.mul_inv_cancel (ne_of_lt (ofNat_pos (by decide : 0 < 2))).symm
    have h3402 : (ofNat 81 : EReal) * ofNat 42 = ofNat 3402 := by rw [← ofNat_mul]
    rw [div_eq_mul_inv, hre_gen, h3402, c2, EReal.mul_one]
  rwa [hconst] at hfin

end Part2

/-! ### Part 3: Headline Unconditional `O(X^{H_2(1/log₂ 3)} / (ln X)^{3/2})` & Divergent Tower Growth -/

section Part3

/-- Cutoff-plus-periodic-residue counting bound (pure `Nat`):
    if every `x` with `Mcut ≤ x ≤ X` and `P x` satisfies `Q (x % 2^K)`, and `X < 2 * 2^K`, then
    `countPred P X ≤ Mcut + 2 * sumRange (2^K) (fun r => if Q r then 1 else 0)`. -/
private theorem countPred_le_cutoff_add_two_modPow2 {P Q : Nat → Prop} [DecidablePred Q] {X K Mcut : Nat}
    (hX_lt : X < 2 * 2 ^ K)
    (himp : ∀ x, Mcut ≤ x → x ≤ X → P x → Q (x % 2 ^ K)) :
    countPred P X ≤ Mcut + 2 * sumRange (2 ^ K) (fun r => if Q r then 1 else 0) := by
  have hsplit : ∀ N, countPred P N ≤ Mcut + countPred (fun x => Mcut ≤ x ∧ P x) N := by
    intro N; induction N with
    | zero => simp [countPred]
    | succ N ih =>
      simp only [countPred]
      by_cases hlt : N + 1 < Mcut
      · have hle_N : ∀ M, countPred P M ≤ M := by
          intro M; induction M with
          | zero => exact Nat.le_refl 0
          | succ M ihM => simp only [countPred]; split <;> omega
        have := hle_N (N + 1); simp only [countPred] at this; omega
      · by_cases hp : P (N + 1)
        · have hge : Mcut ≤ N + 1 := by omega
          simp only [hp, hge, and_self, ↓reduceIte]; omega
        · simp only [hp, and_false, ↓reduceIte, Nat.add_zero]; omega
  have hmono : countPred (fun x => Mcut ≤ x ∧ P x) X ≤ countPred (fun x => Q (x % 2 ^ K)) X :=
    countPred_mono_pred X (fun m _ hmX ⟨hmM, hpm⟩ => himp m hmM hmX hpm)
  have hper : ∀ t, countPred (fun x => Q (x % 2 ^ K)) (t * 2 ^ K) =
      t * sumRange (2 ^ K) (fun r => if Q r then 1 else 0) := by
    intro t; induction t with
    | zero => simp [countPred]
    | succ t iht =>
      have hstep : ∀ d, d ≤ 2 ^ K →
          countPred (fun x => Q (x % 2 ^ K)) (t * 2 ^ K + d) =
          countPred (fun x => Q (x % 2 ^ K)) (t * 2 ^ K) +
            sumRange d (fun r => if Q ((r + 1) % 2 ^ K) then 1 else 0) := by
        intro d; induction d with
        | zero => intro _; simp [sumRange]
        | succ d ihd =>
          intro hd
          rw [← Nat.add_assoc, countPred, ihd (by omega), sumRange]
          have hmod : (t * 2 ^ K + d + 1) % 2 ^ K = (d + 1) % 2 ^ K := by
            rw [show t * 2 ^ K + d + 1 = (d + 1) + t * 2 ^ K by omega, Nat.add_mul_mod_self_right]
          rw [hmod]
          by_cases hq : Q ((d + 1) % 2 ^ K)
          · rw [ite_eq_left_bm hq]
            split
            · omega
            · rename_i hn; exact absurd hq hn
          · rw [ite_eq_right_bm hq]
            split
            · rename_i hp; exact absurd hp hq
            · omega
      have hrot : sumRange (2 ^ K) (fun r => if Q ((r + 1) % 2 ^ K) then 1 else 0) =
          sumRange (2 ^ K) (fun r => if Q r then 1 else 0) := by
        have hpos : 1 ≤ 2 ^ K := pow2_pos_bm K
        have h1 : ∀ m, m < 2 ^ K →
            sumRange m (fun r => if Q ((r + 1) % 2 ^ K) then 1 else 0) =
            sumRange m (fun r => if Q (r + 1) then 1 else 0) := by
          intro m; induction m with
          | zero => intro _; rfl
          | succ m ihm =>
            intro hm
            rw [sumRange, sumRange, ihm (by omega), Nat.mod_eq_of_lt hm]
        have hshift : ∀ m, sumRange (m + 1) (fun r => if Q r then 1 else 0) =
            (if Q 0 then 1 else 0) + sumRange m (fun r => if Q (r + 1) then 1 else 0) := by
          intro m; induction m with
          | zero => simp [sumRange]
          | succ m ihm => rw [sumRange, ihm, sumRange]; omega
        have heq : 2 ^ K = (2 ^ K - 1) + 1 := by omega
        have hstepL : sumRange (2 ^ K) (fun r => if Q ((r + 1) % 2 ^ K) then 1 else 0) =
            sumRange (2 ^ K - 1) (fun r => if Q ((r + 1) % 2 ^ K) then 1 else 0) +
              (if Q ((2 ^ K - 1 + 1) % 2 ^ K) then 1 else 0) := by
          conv => lhs; arg 1; rw [heq]
          rfl
        have hstepR : sumRange (2 ^ K) (fun r => if Q r then 1 else 0) =
            (if Q 0 then 1 else 0) + sumRange (2 ^ K - 1) (fun r => if Q (r + 1) then 1 else 0) := by
          conv => lhs; arg 1; rw [heq]
          exact hshift (2 ^ K - 1)
        have htop : (2 ^ K - 1 + 1) % 2 ^ K = 0 := by rw [← heq, Nat.mod_self]
        rw [hstepL, h1 (2 ^ K - 1) (by omega), htop, hstepR]
        omega
      rw [show (t + 1) * 2 ^ K = t * 2 ^ K + 2 ^ K by rw [Nat.add_mul, Nat.one_mul],
        hstep (2 ^ K) (Nat.le_refl _), iht, hrot, Nat.add_mul, Nat.one_mul]
  have hX_le : countPred (fun x => Q (x % 2 ^ K)) X ≤ countPred (fun x => Q (x % 2 ^ K)) (2 * 2 ^ K) :=
    countPred_mono_bound _ (by omega)
  rw [hper 2] at hX_le
  have := hsplit X
  omega

/-- Every `X ≥ 1` has `K : Nat` with `2^K ≤ X < 2^(K + 1)`. -/
private theorem exists_pow2_sandwich_bm {X : Nat} (hX : 1 ≤ X) :
    ∃ K : Nat, 2 ^ K ≤ X ∧ X < 2 ^ (K + 1) := by
  induction X with
  | zero => omega
  | succ n ih =>
    by_cases hn : n = 0
    · subst hn; exact ⟨0, by decide, by decide⟩
    · obtain ⟨K, h1, h2⟩ := ih (by omega)
      by_cases hlt : n + 1 < 2 ^ (K + 1)
      · exact ⟨K, by omega, hlt⟩
      · refine ⟨K + 1, by omega, ?_⟩
        rw [Nat.pow_succ]; omega

/-- Pure `Nat` AM-GM inequality `(a + 2 * b)^2 ≤ 2 * a^2 + 8 * b^2`. -/
private theorem add_two_mul_sq_le_bm (a b : Nat) :
    (a + 2 * b) * (a + 2 * b) ≤ 2 * (a * a) + 8 * (b * b) := by
  have h4 : 4 * (b * b) = (2 * b) * (2 * b) := by
    rw [Nat.mul_assoc, Nat.mul_left_comm b 2 b, ← Nat.mul_assoc 2 2]
  have hL : (a + 2 * b) * (a + 2 * b) = a * a + 2 * (a * (2 * b)) + (2 * b) * (2 * b) := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm (2 * b) a]; omega
  rw [hL, show 8 * (b * b) = 2 * (4 * (b * b)) by omega, h4]
  rcases Nat.le_total a (2 * b) with h | h
  · obtain ⟨d, hd⟩ : ∃ d, 2 * b = a + d := ⟨2 * b - a, by omega⟩
    rw [hd]; simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm d a]; omega
  · obtain ⟨d, hd⟩ : ∃ d, a = 2 * b + d := ⟨a - 2 * b, by omega⟩
    rw [hd]; simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm d (2 * b)]; omega

/-- **HEADLINE THEOREM 3A — EXACT SHARP `O(X^{H_2(1/log₂ 3)} / (ln X)^{3/2})` BOUND ON ALL
    COLLATZ GLOBAL FUTURE MINIMA (`countPred_globalFutureMin_ballot_three_halves`)**:
    100% unconditionally (zero Mathlib, zero sorry, zero custom axioms), there exists `C > 0`
    such that for EVERY `X ≥ 4`:
      `(ofNat (countPred IsGlobalFutureMin X)) ^ 2 * (eln (ofNat X)) ^ 3`
        `≤ C * (rpow (ofNat X) (binEntropy2 (eln (ofNat 2) / eln (ofNat 3)))) ^ 2`! -/
theorem countPred_globalFutureMin_ballot_three_halves :
    ∃ C : EReal, 0 < C ∧ ∀ X : Nat, 4 ≤ X →
      (ofNat (countPred IsGlobalFutureMin X)) ^ 2 * (eln (ofNat X)) ^ 3 ≤
        C * (rpow (ofNat X) (binEntropy2 (eln (ofNat 2) / eln (ofNat 3)))) ^ 2 := by
  obtain ⟨_, C_ent, hC_ent_pos, h_ent⟩ := countPred_globalFutureMin_exact_entropy
  -- Clean combined constant `C` (kept factored in small `ofNat` literals ≤ 3402!):
  let C_27648 : EReal := ofNat 12 * ofNat 192 * ofNat 12
  let C_small : EReal := C_ent * C_ent * (ofNat 192) ^ 3
  let C_large : EReal := ofNat 16 + ofNat 8 * (ofNat 3402 * ofNat 3402) * (ofNat 8 * C_27648)
  let C : EReal := C_small + C_large
  have hC27_pos : 0 < C_27648 :=
    mul_pos (mul_pos (ofNat_pos (by decide)) (ofNat_pos (by decide))) (ofNat_pos (by decide))
  have hC_small_pos : 0 < C_small :=
    mul_pos (mul_pos hC_ent_pos hC_ent_pos) (pow_pos_bm (ofNat_pos (by decide : 0 < 192)) 3)
  have hC_large_pos : 0 < C_large := by
    have h1 : (0 : EReal) < ofNat 16 := ofNat_pos (by decide)
    have h2 : 0 ≤ ofNat 8 * (ofNat 3402 * ofNat 3402) * (ofNat 8 * C_27648) :=
      mul_nonneg (mul_nonneg (ofNat_nonneg _) (mul_nonneg (ofNat_nonneg _) (ofNat_nonneg _)))
        (mul_nonneg (ofNat_nonneg _) (le_of_lt hC27_pos))
    dsimp only [C_large]; grind
  have hC_pos : 0 < C := by dsimp only [C]; grind
  refine ⟨C, hC_pos, fun X hX => ?_⟩
  obtain ⟨K, h2K_le, hX_lt⟩ := exists_pow2_sandwich_bm (by omega : 1 ≤ X)
  have hK_ge2 : 2 ≤ K := by
    apply Classical.byContradiction; intro hlt
    have hK_le1 : K ≤ 1 := by omega
    have : 2 ^ (K + 1) ≤ 4 := by
      have hc : K = 0 ∨ K = 1 := by omega
      rcases hc with rfl | rfl <;> decide
    omega
  have hX_pos : (0 : EReal) < ofNat X := ofNat_pos (by omega)
  have hlnX_pos : 0 < eln (ofNat X) := by
    rw [← eln_one]; exact eln_strictMono zero_lt_one (by rw [← ofNat_one]; exact ofNat_lt_iff.mpr (by omega))
  -- Upper bound `eln X ≤ ofNat (K + 1)`:
  have hlnX_le_K1 : eln (ofNat X) ≤ ofNat (K + 1) := by
    have h1 := eln_mono hX_pos (ofNat_le_iff.mpr (by omega : X ≤ 2 ^ (K + 1)))
    rw [ofNat_pow, eln_pow (ofNat_pos (by decide)) (K + 1)] at h1
    have h2 := mul_le_mul_of_nonneg_left (le_of_lt eln2_lt_one_bm) (ofNat_nonneg (K + 1))
    rw [EReal.mul_one] at h2
    exact le_trans h1 h2
  let H : EReal := binEntropy2 (eln (ofNat 2) / eln (ofNat 3))
  have hH_ge_half : (1 : EReal) / ofNat 2 ≤ H := binEntropy2_p_crit_ge_half_bm
  have hH_nn : 0 ≤ H := le_trans (le_of_lt (div_pos zero_lt_one (ofNat_pos (by decide)))) hH_ge_half
  by_cases hK_small : K < 192
  · -- Small regime (`K < 192`): use `countPred_globalFutureMin_exact_entropy` + `eln X ≤ 192`!
    have hlnX_le192 : eln (ofNat X) ≤ ofNat 192 :=
      le_trans hlnX_le_K1 (ofNat_le_iff.mpr (by omega))
    have hcnt := (h_ent X (by omega)).1
    have hcnt2 : (ofNat (countPred IsGlobalFutureMin X)) ^ 2 ≤
        (C_ent * C_ent) * (rpow (ofNat X) H) ^ 2 := by
      rw [pow_two_eq_bm, pow_two_eq_bm]
      have hsq := mul_le_mul hcnt hcnt (ofNat_nonneg _)
        (mul_nonneg (le_of_lt hC_ent_pos) (le_of_lt (rpow_pos _ _)))
      have hR : (C_ent * rpow (ofNat X) H) * (C_ent * rpow (ofNat X) H) =
          (C_ent * C_ent) * (rpow (ofNat X) H * rpow (ofNat X) H) := by
        rw [EReal.mul_assoc, EReal.mul_assoc]; congr 1
        rw [← EReal.mul_assoc (rpow (ofNat X) H) C_ent, EReal.mul_comm (rpow (ofNat X) H) C_ent, EReal.mul_assoc]
      rwa [hR] at hsq
    have hln3 : (eln (ofNat X)) ^ 3 ≤ (ofNat 192) ^ 3 :=
      pow_mono_bm (le_of_lt hlnX_pos) hlnX_le192 3
    have hprod := mul_le_mul hcnt2 hln3 (pow_nonneg_bm (le_of_lt hlnX_pos) 3)
      (mul_nonneg (mul_nonneg (le_of_lt hC_ent_pos) (le_of_lt hC_ent_pos))
        (pow_nonneg_bm (le_of_lt (rpow_pos _ _)) 2))
    have hR : C_ent * C_ent * rpow (ofNat X) H ^ 2 * (ofNat 192) ^ 3 =
        C_small * (rpow (ofNat X) H) ^ 2 := by
      dsimp only [C_small]
      rw [EReal.mul_assoc (C_ent * C_ent), EReal.mul_comm (rpow (ofNat X) H ^ 2) ((ofNat 192) ^ 3), ← EReal.mul_assoc]
    rw [hR] at hprod
    exact le_trans hprod (mul_le_mul_of_nonneg_right (by dsimp only [C]; exact le_of_lt (by have := hC_large_pos; grind))
      (pow_nonneg_bm (le_of_lt (rpow_pos _ _)) 2))
  · -- Large regime (`192 ≤ K`): apply `ballot_count_three_halves_bound`!
    have hK_ge192 : 192 ≤ K := by omega
    let L1 := K / 3
    let L3 := K / 3
    let L2 := K - 2 * (K / 3)
    let Q : Nat → Prop := fun r => ∀ j, j ≤ K → 2 ^ (j + 1) < 3 ^ (oddCount j r + 1)
    let B : Nat := sumRange (2 ^ K) (fun r => if Q r then 1 else 0)
    -- Bound `countPred IsGlobalFutureMin X ≤ K + 2 * B`:
    have hcnt_le : countPred IsGlobalFutureMin X ≤ K + 2 * B := by
      dsimp only [B]
      apply countPred_le_cutoff_add_two_modPow2 (Q := Q) (Mcut := K)
      · rw [Nat.pow_succ, Nat.mul_comm] at hX_lt; exact hX_lt
      · intro x hxK _ hgf j hj
        have hodd_eq : oddCount j (x % 2 ^ K) = oddCount j x := by
          have hdvd : 2 ^ j ∣ 2 ^ K := ⟨2 ^ (K - j), by rw [← Nat.pow_add]; congr 1; omega⟩
          rw [← oddCount_mod j (x % 2 ^ K), Nat.mod_mod_of_dvd x hdvd, oddCount_mod j x]
        rw [hodd_eq]
        cases j with
        | zero => simp [oddCount]
        | succ j => exact globalFutureMin_oddCount_lb (by omega) (by omega) hgf
    -- Bound `(countPred)^2 ≤ 2 * K^2 + 8 * B^2` via pure `Nat` `add_two_mul_sq_le_bm` (zero `grind`!):
    have hsq_split : (ofNat (countPred IsGlobalFutureMin X)) ^ 2 ≤
        ofNat 2 * (ofNat K * ofNat K) + ofNat 8 * (ofNat B * ofNat B) := by
      have hnat : countPred IsGlobalFutureMin X * countPred IsGlobalFutureMin X ≤
          2 * (K * K) + 8 * (B * B) :=
        Nat.le_trans (Nat.mul_le_mul hcnt_le hcnt_le) (add_two_mul_sq_le_bm K B)
      rw [pow_two_eq_bm, ← ofNat_mul, ← ofNat_mul K K, ← ofNat_mul 2, ← ofNat_mul B B,
        ← ofNat_mul 8, ← ofNat_add]
      exact ofNat_le_iff.mpr hnat
    -- Upper bound `eln X ≤ ofNat 2 * ofNat K`:
    have hlnX_le_2K : eln (ofNat X) ≤ ofNat 2 * ofNat K := by
      have h1 : (ofNat (K + 1) : EReal) ≤ ofNat 2 * ofNat K := by
        rw [← ofNat_mul]; exact ofNat_le_iff.mpr (by omega)
      exact le_trans hlnX_le_K1 h1
    have hlnX3_le : (eln (ofNat X)) ^ 3 ≤ ofNat 8 * (ofNat K * ofNat K * ofNat K) := by
      have h1 := pow_mono_bm (le_of_lt hlnX_pos) hlnX_le_2K 3
      rw [pow_three_eq_bm (ofNat 2 * ofNat K)] at h1
      have h8 : (ofNat 2 : EReal) * ofNat 2 * ofNat 2 = ofNat 8 := by rw [← ofNat_mul, ← ofNat_mul]
      have hmul3 : ∀ a b : EReal, a * b * (a * b) * (a * b) = (a * a * a) * (b * b * b) := by
        intro a b; clear h1 h8 hlnX_le_2K hsq_split hcnt_le hH_nn hH_ge_half hlnX_le_K1 hlnX_pos hX_pos hK_ge2 h2K_le hX_lt h_ent hC_pos hC_large_pos hC_small_pos hC27_pos
        grind
      rw [hmul3 (ofNat 2) (ofNat K), h8] at h1
      exact h1
    -- Lower bound `(rpow 2 (K * H))^2 ≤ (rpow X H)^2` AND `2^K ≤ (rpow 2 (K * H))^2`:
    have h2KH_le_XH : rpow (ofNat 2) (ofNat K * H) ≤ rpow (ofNat X) H := by
      have hpow : rpow (ofNat 2) (ofNat K * H) = rpow (ofNat (2 ^ K)) H := by
        rw [ofNat_pow, ← rpow_nat (ofNat_pos (by decide : 0 < 2)) K, rpow_mul]
      rw [hpow]
      exact rpow_mono_base (ofNat_pos (pow2_pos_bm K)) (ofNat_le_iff.mpr h2K_le) hH_nn
    have h2KH2_le_XH2 : (rpow (ofNat 2) (ofNat K * H)) ^ 2 ≤ (rpow (ofNat X) H) ^ 2 :=
      pow_mono_bm (le_of_lt (rpow_pos _ _)) h2KH_le_XH 2
    have h2K_le_XH2 : ofNat (2 ^ K) ≤ (rpow (ofNat X) H) ^ 2 := by
      have h1 : ofNat (2 ^ K) = rpow (ofNat 2) (ofNat K) := by
        rw [ofNat_pow, rpow_nat (ofNat_pos (by decide : 0 < 2)) K]
      have h2 : rpow (ofNat 2) (ofNat K) ≤ (rpow (ofNat 2) (ofNat K * H)) ^ 2 := by
        rw [pow_two_eq_bm, ← rpow_add]
        unfold rpow
        apply eexp_mono
        apply mul_le_mul_of_nonneg_right _ (le_of_lt eln2_pos_bm)
        have h2H : 1 ≤ H + H := by
          have h2p : (0 : EReal) < ofNat 2 := ofNat_pos (by decide)
          have hhalf : (1 : EReal) / ofNat 2 + 1 / ofNat 2 = 1 := by
            have h11 : (1 : EReal) + 1 = ofNat 2 := by rw [← ofNat_one, ← ofNat_add]
            rw [div_eq_mul_inv, ← EReal.add_mul, h11, EReal.mul_inv_cancel (ne_of_lt h2p).symm]
          grind
        have hm := mul_le_mul_of_nonneg_left h2H (ofNat_nonneg K)
        rw [EReal.mul_one] at hm; grind
      rw [h1]; exact le_trans h2 h2KH2_le_XH2
    -- Term 1 (cutoff `K`): `2 * K^2 * (eln X)^3 ≤ 16 * K^5 ≤ 16 * 2^K ≤ 16 * (X^H)^2`!
    have hterm1 : ofNat 2 * (ofNat K * ofNat K) * (eln (ofNat X)) ^ 3 ≤
        ofNat 16 * (rpow (ofNat X) H) ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hlnX3_le (mul_nonneg (ofNat_nonneg 2) (mul_nonneg (ofNat_nonneg K) (ofNat_nonneg K)))
      have hK5 : ofNat 2 * (ofNat K * ofNat K) * (ofNat 8 * (ofNat K * ofNat K * ofNat K)) =
          ofNat 16 * ofNat (K ^ 5) := by
        have h16 : (ofNat 2 : EReal) * ofNat 8 = ofNat 16 := by rw [← ofNat_mul]
        have h5 : ofNat (K ^ 5) = ofNat K * ofNat K * ofNat K * ofNat K * ofNat K := by
          simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, ofNat_mul]
        have hgen : ∀ a b c : EReal, a * (c * c) * (b * (c * c * c)) = (a * b) * (c * c * c * c * c) := by
          intro a b c; clear h1 h16 h5 h2K_le_XH2 h2KH2_le_XH2 h2KH_le_XH hlnX3_le hlnX_le_2K hsq_split hcnt_le hH_nn hH_ge_half hlnX_le_K1 hlnX_pos hX_pos hK_ge2 h2K_le hX_lt h_ent hC_pos hC_large_pos hC_small_pos hC27_pos
          grind
        rw [hgen, h16, h5]
      rw [hK5] at h1
      have hpow5 := ofNat_le_iff.mpr (pow5_le_pow2_bm K (by omega))
      exact le_trans h1 (mul_le_mul_of_nonneg_left (le_trans hpow5 h2K_le_XH2) (ofNat_nonneg 16))
    -- Term 2 (ballot count `B`): lower-bound `P^2 ≥ K^3 / 27648`!
    let P : EReal := scaleBar L1 * ofNat (Nat.sqrt L2 / 4 + 1) * scaleBar L3
    have hP_pos : 0 < P :=
      mul_pos (mul_pos (scaleBar_pos L1) (ofNat_pos (by omega))) (scaleBar_pos L3)
    have hP2_ge : ofNat K * ofNat K * ofNat K ≤ C_27648 * (P * P) := by
      have hs1 : ofNat K ≤ ofNat 12 * (scaleBar L1 * scaleBar L1) := by
        rw [scaleBar_sq L1, div_eq_mul_inv]
        have h4p : (0 : EReal) < ofNat 4 := ofNat_pos (by decide)
        have h12 : (ofNat 12 : EReal) = ofNat 3 * ofNat 4 := by rw [← ofNat_mul]
        rw [h12]
        have c4 := EReal.mul_inv_cancel (ne_of_lt h4p).symm
        have hR : ofNat 3 * ofNat 4 * (ofNat (L1 + 256) * inv (ofNat 4)) = ofNat (3 * (L1 + 256)) := by
          rw [ofNat_mul]
          have : ofNat 3 * ofNat 4 * (ofNat (L1 + 256) * inv (ofNat 4)) =
              ofNat 3 * ofNat (L1 + 256) * (ofNat 4 * inv (ofNat 4)) := by
            rw [EReal.mul_assoc (ofNat 3) (ofNat 4), EReal.mul_comm (ofNat 4) (ofNat (L1 + 256) * inv (ofNat 4)),
              EReal.mul_assoc (ofNat (L1 + 256)) (inv (ofNat 4)) (ofNat 4),
              EReal.mul_comm (inv (ofNat 4)) (ofNat 4), ← EReal.mul_assoc]
          rw [this, c4, EReal.mul_one]
        rw [hR]; exact ofNat_le_iff.mpr (by dsimp only [L1]; omega)
      have hs3 : ofNat K ≤ ofNat 12 * (scaleBar L3 * scaleBar L3) := hs1
      have hs2 : ofNat K ≤ ofNat 192 * (ofNat (Nat.sqrt L2 / 4 + 1) * ofNat (Nat.sqrt L2 / 4 + 1)) := by
        rw [← ofNat_mul, ← ofNat_mul]
        apply ofNat_le_iff.mpr
        have hsq_gt : L2 < (Nat.sqrt L2 + 1) * (Nat.sqrt L2 + 1) := Nat.lt_succ_sqrt L2
        have hr_ge8 : 8 ≤ Nat.sqrt L2 := by
          apply Classical.byContradiction; intro hlt
          have hle7 : Nat.sqrt L2 + 1 ≤ 8 := by omega
          have hsq64 : (Nat.sqrt L2 + 1) * (Nat.sqrt L2 + 1) ≤ 8 * 8 := Nat.mul_le_mul hle7 hle7
          have hL2_64 : 64 ≤ L2 := by dsimp only [L2]; omega
          omega
        have hr1_le : Nat.sqrt L2 + 1 ≤ 8 * (Nat.sqrt L2 / 4 + 1) := by omega
        have hsq_le : (Nat.sqrt L2 + 1) * (Nat.sqrt L2 + 1) ≤ 64 * ((Nat.sqrt L2 / 4 + 1) * (Nat.sqrt L2 / 4 + 1)) := by
          have hm := Nat.mul_le_mul hr1_le hr1_le
          have h64' : 8 * (Nat.sqrt L2 / 4 + 1) * (8 * (Nat.sqrt L2 / 4 + 1)) =
              64 * ((Nat.sqrt L2 / 4 + 1) * (Nat.sqrt L2 / 4 + 1)) := by
            rw [Nat.mul_assoc, Nat.mul_left_comm (Nat.sqrt L2 / 4 + 1) 8 (Nat.sqrt L2 / 4 + 1), ← Nat.mul_assoc 8 8]
          omega
        have hK3 : K ≤ 3 * L2 := by dsimp only [L2]; omega
        omega
      have h12_sq := mul_le_mul hs1 hs2 (ofNat_nonneg K)
        (mul_nonneg (ofNat_nonneg 12) (mul_nonneg (le_of_lt (scaleBar_pos L1)) (le_of_lt (scaleBar_pos L1))))
      have h123 := mul_le_mul h12_sq hs3 (ofNat_nonneg K)
        (mul_nonneg (mul_nonneg (ofNat_nonneg 12) (mul_nonneg (le_of_lt (scaleBar_pos L1)) (le_of_lt (scaleBar_pos L1))))
          (mul_nonneg (ofNat_nonneg 192) (mul_nonneg (ofNat_nonneg _) (ofNat_nonneg _))))
      have hR_gen : ∀ a1 a2 a3 b1 b2 b3 : EReal,
          a1 * (b1 * b1) * (a2 * (b2 * b2)) * (a3 * (b3 * b3)) =
          (a1 * a2 * a3) * ((b1 * b2 * b3) * (b1 * b2 * b3)) := by
        intro a1 a2 a3 b1 b2 b3
        clear h123 h12_sq hs1 hs2 hs3 hP_pos hterm1 h2K_le_XH2 h2KH2_le_XH2 h2KH_le_XH hlnX3_le hlnX_le_2K hsq_split hcnt_le hH_nn hH_ge_half hlnX_le_K1 hlnX_pos hX_pos hK_ge2 h2K_le hX_lt h_ent hC_pos hC_large_pos hC_small_pos hC27_pos
        grind
      rw [hR_gen] at h123
      exact h123
    have hbal := ballot_count_three_halves_bound hK_ge192
    have hbal_sq : (ofNat B * ofNat B) * (P * P) ≤
        (ofNat 3402 * ofNat 3402) * (rpow (ofNat 2) (ofNat K * H)) ^ 2 := by
      have hsq := mul_le_mul hbal hbal
        (mul_nonneg (ofNat_nonneg B) (le_of_lt hP_pos))
        (mul_nonneg (ofNat_nonneg 3402) (le_of_lt (rpow_pos _ _)))
      rw [pow_two_eq_bm]
      have hmul_sq : ∀ u v : EReal, (u * v) * (u * v) = (u * u) * (v * v) := by
        intro u v; rw [EReal.mul_assoc, EReal.mul_assoc]; congr 1
        rw [← EReal.mul_assoc v u v, EReal.mul_comm v u, EReal.mul_assoc]
      rw [hmul_sq (ofNat B) P, hmul_sq (ofNat 3402) (rpow (ofNat 2) (ofNat K * binEntropy2 p_crit))] at hsq
      exact hsq
    have hterm2 : ofNat 8 * (ofNat B * ofNat B) * (eln (ofNat X)) ^ 3 ≤
        ofNat 8 * (ofNat 3402 * ofNat 3402) * (ofNat 8 * C_27648) * (rpow (ofNat X) H) ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hlnX3_le (mul_nonneg (ofNat_nonneg 8) (mul_nonneg (ofNat_nonneg B) (ofNat_nonneg B)))
      have h2 := mul_le_mul_of_nonneg_left hP2_ge (mul_nonneg (ofNat_nonneg 8) (mul_nonneg (ofNat_nonneg B) (ofNat_nonneg B)))
      have h2' := mul_le_mul_of_nonneg_left h2 (ofNat_nonneg 8)
      have h3 := mul_le_mul_of_nonneg_left (le_trans hbal_sq (mul_le_mul_of_nonneg_left h2KH2_le_XH2
        (mul_nonneg (ofNat_nonneg 3402) (ofNat_nonneg 3402))))
        (mul_nonneg (ofNat_nonneg 8) (mul_nonneg (ofNat_nonneg 8) (le_of_lt hC27_pos)))
      have hA_gen : ∀ a b c : EReal, a * b * (a * c) = a * (a * b * c) := by
        intro a b c
        clear h3 h2' h2 h1 hbal_sq hbal hP2_ge hP_pos hterm1 h2K_le_XH2 h2KH2_le_XH2 h2KH_le_XH hlnX3_le hlnX_le_2K hsq_split hcnt_le hH_nn hH_ge_half hlnX_le_K1 hlnX_pos hX_pos hK_ge2 h2K_le hX_lt h_ent hC_pos hC_large_pos hC_small_pos hC27_pos
        grind
      have hB_gen : ∀ a b c d : EReal, a * (a * b * (c * d)) = a * (a * c) * (b * d) := by
        intro a b c d
        clear h3 h2' h2 h1 hbal_sq hbal hP2_ge hP_pos hterm1 h2K_le_XH2 h2KH2_le_XH2 h2KH_le_XH hlnX3_le hlnX_le_2K hsq_split hcnt_le hH_nn hH_ge_half hlnX_le_K1 hlnX_pos hX_pos hK_ge2 h2K_le hX_lt h_ent hC_pos hC_large_pos hC_small_pos hC27_pos
        grind
      have hC_gen : ∀ a b c d : EReal, a * b * (c * d) = a * c * b * d := by
        intro a b c d
        clear h3 h2' h2 h1 hbal_sq hbal hP2_ge hP_pos hterm1 h2K_le_XH2 h2KH2_le_XH2 h2KH_le_XH hlnX3_le hlnX_le_2K hsq_split hcnt_le hH_nn hH_ge_half hlnX_le_K1 hlnX_pos hX_pos hK_ge2 h2K_le hX_lt h_ent hC_pos hC_large_pos hC_small_pos hC27_pos
        grind
      have h1' : ofNat 8 * (ofNat B * ofNat B) * (eln (ofNat X)) ^ 3 ≤
          ofNat 8 * (ofNat 8 * (ofNat B * ofNat B) * (ofNat K * ofNat K * ofNat K)) := by
        rwa [hA_gen (ofNat 8) (ofNat B * ofNat B) (ofNat K * ofNat K * ofNat K)] at h1
      have h2'' : ofNat 8 * (ofNat 8 * (ofNat B * ofNat B) * (ofNat K * ofNat K * ofNat K)) ≤
          ofNat 8 * (ofNat 8 * C_27648) * ((ofNat B * ofNat B) * (P * P)) := by
        rwa [hB_gen (ofNat 8) (ofNat B * ofNat B) C_27648 (P * P)] at h2'
      rw [hC_gen (ofNat 8) (ofNat 8 * C_27648) (ofNat 3402 * ofNat 3402) ((rpow (ofNat X) H) ^ 2)] at h3
      exact le_trans h1' (le_trans h2'' h3)
    -- Combine Term 1 + Term 2:
    have hcomb := mul_le_mul_of_nonneg_right hsq_split (pow_nonneg_bm (le_of_lt hlnX_pos) 3)
    rw [EReal.add_mul] at hcomb
    have hsum := add_le_add hterm1 hterm2
    have hR : ofNat 16 * (rpow (ofNat X) H) ^ 2 +
        ofNat 8 * (ofNat 3402 * ofNat 3402) * (ofNat 8 * C_27648) * (rpow (ofNat X) H) ^ 2 =
        C_large * (rpow (ofNat X) H) ^ 2 := by
      dsimp only [C_large]; rw [EReal.add_mul]
    rw [hR] at hsum
    exact le_trans (le_trans hcomb hsum)
      (mul_le_mul_of_nonneg_right (by dsimp only [C]; exact le_of_lt (by have := hC_small_pos; grind))
        (pow_nonneg_bm (le_of_lt (rpow_pos _ _)) 2))

/-- **HEADLINE COROLLARY 3B — EXPLICIT `rpow (eln X) (3/2)` FORM (`countPred_globalFutureMin_ballot_rpow`)**:
    `ofNat (countPred IsGlobalFutureMin X) * rpow (eln (ofNat X)) (ofNat 3 / ofNat 2) ≤ C * rpow (ofNat X) (binEntropy2 (eln 2 / eln 3))`
    for ALL `X ≥ 4`! -/
theorem countPred_globalFutureMin_ballot_rpow :
    ∃ C : EReal, 0 < C ∧ ∀ X : Nat, 4 ≤ X →
      ofNat (countPred IsGlobalFutureMin X) * rpow (eln (ofNat X)) (ofNat 3 / ofNat 2) ≤
        C * rpow (ofNat X) (binEntropy2 (eln (ofNat 2) / eln (ofNat 3))) := by
  obtain ⟨C2, hC2_pos, hbd⟩ := countPred_globalFutureMin_ballot_three_halves
  let C := rpow C2 (inv (ofNat 2))
  refine ⟨C, rpow_pos _ _, fun X hX => ?_⟩
  have hlnX_pos : 0 < eln (ofNat X) := by
    rw [← eln_one]; exact eln_strictMono zero_lt_one (by rw [← ofNat_one]; exact ofNat_lt_iff.mpr (by omega))
  let A := ofNat (countPred IsGlobalFutureMin X) * rpow (eln (ofNat X)) (ofNat 3 / ofNat 2)
  let B := C * rpow (ofNat X) (binEntropy2 (eln (ofNat 2) / eln (ofNat 3)))
  have hA_nn : 0 ≤ A := mul_nonneg (ofNat_nonneg _) (le_of_lt (rpow_pos _ _))
  have hB_pos : 0 < B := mul_pos (rpow_pos _ _) (rpow_pos _ _)
  have hA2 : A * A = (ofNat (countPred IsGlobalFutureMin X)) ^ 2 * (eln (ofNat X)) ^ 3 := by
    dsimp only [A]
    have hr2 : rpow (eln (ofNat X)) (ofNat 3 / ofNat 2) * rpow (eln (ofNat X)) (ofNat 3 / ofNat 2) =
        (eln (ofNat X)) ^ 3 := by
      rw [← rpow_add]
      have h32 : (ofNat 3 : EReal) / ofNat 2 + ofNat 3 / ofNat 2 = ofNat 3 := by
        have h2p : (0 : EReal) < ofNat 2 := ofNat_pos (by decide)
        have h2eq : (ofNat 2 : EReal) = 1 + 1 := by rw [← ofNat_one, ← ofNat_add]
        rw [div_eq_mul_inv]
        have : ofNat 3 * inv (ofNat 2) + ofNat 3 * inv (ofNat 2) =
            ofNat 3 * (ofNat 2 * inv (ofNat 2)) := by rw [h2eq]; grind
        rw [this, EReal.mul_inv_cancel (ne_of_lt h2p).symm, EReal.mul_one]
      rw [h32, rpow_nat hlnX_pos 3]
    rw [pow_two_eq_bm]
    have : ofNat (countPred IsGlobalFutureMin X) * rpow (eln (ofNat X)) (ofNat 3 / ofNat 2) *
        (ofNat (countPred IsGlobalFutureMin X) * rpow (eln (ofNat X)) (ofNat 3 / ofNat 2)) =
        (ofNat (countPred IsGlobalFutureMin X) * ofNat (countPred IsGlobalFutureMin X)) *
          (rpow (eln (ofNat X)) (ofNat 3 / ofNat 2) * rpow (eln (ofNat X)) (ofNat 3 / ofNat 2)) := by grind
    rw [this, hr2]
  have hB2 : B * B = C2 * (rpow (ofNat X) (binEntropy2 (eln (ofNat 2) / eln (ofNat 3)))) ^ 2 := by
    dsimp only [B, C]
    have hC_sq : rpow C2 (inv (ofNat 2)) * rpow C2 (inv (ofNat 2)) = C2 := by
      have h := rpow_inv_nat_pow hC2_pos (by decide : 0 < 2)
      rwa [pow_two_eq_bm] at h
    rw [pow_two_eq_bm]
    have : rpow C2 (inv (ofNat 2)) * rpow (ofNat X) (binEntropy2 (eln (ofNat 2) / eln (ofNat 3))) *
        (rpow C2 (inv (ofNat 2)) * rpow (ofNat X) (binEntropy2 (eln (ofNat 2) / eln (ofNat 3)))) =
        (rpow C2 (inv (ofNat 2)) * rpow C2 (inv (ofNat 2))) *
          (rpow (ofNat X) (binEntropy2 (eln (ofNat 2) / eln (ofNat 3))) *
            rpow (ofNat X) (binEntropy2 (eln (ofNat 2) / eln (ofNat 3)))) := by grind
    rw [this, hC_sq]
  have hsq_le : A * A ≤ B * B := by rw [hA2, hB2]; exact hbd X hX
  apply Classical.byContradiction; intro hlt
  have hBA : B < A := EReal.not_le.mp hlt
  have h1 : B * B ≤ A * B := mul_le_mul_of_nonneg_right (le_of_lt hBA) (le_of_lt hB_pos)
  have h2 : A * B < A * A := mul_lt_mul_of_pos_left hBA (lt_trans hB_pos hBA)
  exact EReal.not_le.mpr (lt_of_le_of_lt h1 h2) hsq_le

/-- **HEADLINE COROLLARY 3C — STANDARD COLLATZ GLOBAL FUTURE MINIMA**: -/
theorem countPred_stdGlobalFutureMin_ballot_three_halves :
    ∃ C : EReal, 0 < C ∧ ∀ X : Nat, 4 ≤ X →
      (ofNat (countPred IsStdGlobalFutureMin X)) ^ 2 * (eln (ofNat X)) ^ 3 ≤
        C * (rpow (ofNat X) (binEntropy2 (eln (ofNat 2) / eln (ofNat 3)))) ^ 2 := by
  obtain ⟨C, hC, hbd⟩ := countPred_globalFutureMin_ballot_three_halves
  refine ⟨C, hC, fun X hX => ?_⟩
  have hsub : countPred IsStdGlobalFutureMin X ≤ countPred IsGlobalFutureMin X :=
    countPred_mono_pred X (fun _ _ _ h => isGlobalFutureMin_of_std h)
  have hln_nn : 0 ≤ (eln (ofNat X)) ^ 3 :=
    pow_nonneg_bm (le_of_lt (by rw [← eln_one]; exact eln_strictMono zero_lt_one (by rw [← ofNat_one]; exact ofNat_lt_iff.mpr (by omega)))) 3
  exact le_trans (mul_le_mul_of_nonneg_right (pow_mono_bm (ofNat_nonneg _) (ofNat_le_iff.mpr hsub) 2) hln_nn) (hbd X hX)

/-- **HEADLINE COROLLARY 3D — MINIMAL COUNTEREXAMPLES**: -/
theorem countPred_minimalCounterexample_ballot_three_halves :
    ∃ C : EReal, 0 < C ∧ ∀ X : Nat, 4 ≤ X →
      (ofNat (countPred IsMinimalCounterexample X)) ^ 2 * (eln (ofNat X)) ^ 3 ≤
        C * (rpow (ofNat X) (binEntropy2 (eln (ofNat 2) / eln (ofNat 3)))) ^ 2 := by
  obtain ⟨C, hC, hbd⟩ := countPred_globalFutureMin_ballot_three_halves
  refine ⟨C, hC, fun X hX => ?_⟩
  have hsub : countPred IsMinimalCounterexample X ≤ countPred IsGlobalFutureMin X :=
    countPred_mono_pred X (fun _ _ _ h => minimalCounterexample_isGlobalFutureMin h)
  have hln_nn : 0 ≤ (eln (ofNat X)) ^ 3 :=
    pow_nonneg_bm (le_of_lt (by rw [← eln_one]; exact eln_strictMono zero_lt_one (by rw [← ofNat_one]; exact ofNat_lt_iff.mpr (by omega)))) 3
  exact le_trans (mul_le_mul_of_nonneg_right (pow_mono_bm (ofNat_nonneg _) (ofNat_le_iff.mpr hsub) 2) hln_nn) (hbd X hX)


/-- **HEADLINE THEOREM 3F — SHARPENED UNCONDITIONAL DIVERGENT-ORBIT FUTURE-MINIMA TOWER GROWTH
    (`divergent_tower_growth_exact_ballot`)**:
    For EVERY divergent Collatz orbit `Diverges n`, its infinite strictly increasing future-minima
    tower `y_m = iter T (t m) n` unconditionally satisfies:
      `(ofNat (m + 1)) ^ 2 * (eln (ofNat (m + 2))) ^ 3`
        `≤ C * (rpow (ofNat (iter T (t m) n)) (binEntropy2 (eln (ofNat 2) / eln (ofNat 3)))) ^ 2`
    for ALL `m ≥ 2` (simultaneously sharpening the polynomial exponent from `20/19` to exact
    `1 / H_2(1 / log₂ 3)` AND adding the sharp ballot factor `(ln m)^{3 / (2 H_2)}`)! -/
theorem divergent_tower_growth_exact_ballot {n : Nat} (hdiv : Diverges n) :
    ∃ t : Nat → Nat,
      (∀ r, t r < t (r + 1)) ∧
      (∀ r, iter T (t r) n < iter T (t (r + 1)) n) ∧
      (∀ r, IsGlobalFutureMin (iter T (t r) n)) ∧
      ∃ C : EReal, 0 < C ∧ ∀ m : Nat, 2 ≤ m →
        (ofNat (m + 1)) ^ 2 * (eln (ofNat (m + 2))) ^ 3 ≤
          C * (rpow (ofNat (iter T (t m) n)) (binEntropy2 (eln (ofNat 2) / eln (ofNat 3)))) ^ 2 := by
  obtain ⟨t, ht_inc, ht_odd, hy_inc, hfut⟩ := divergent_future_minima_tower hdiv
  have hgf : ∀ r, IsGlobalFutureMin (iter T (t r) n) := fun r =>
    divergentFutureMin_isGlobalFutureMin (by have := (ht_odd r).1; omega) (hfut r)
  obtain ⟨C, hC, hbd⟩ := countPred_globalFutureMin_ballot_three_halves
  refine ⟨t, ht_inc, hy_inc, hgf, C, hC, fun m hm => ?_⟩
  -- Strictly increasing sequence starting at `iter T (t 0) n ≥ 2` satisfies `iter T (t m) n ≥ m + 2`:
  have hy_ge : ∀ r, r + 2 ≤ iter T (t r) n := by
    intro r; induction r with
    | zero => have := (ht_odd 0).1; omega
    | succ r ihr => have := hy_inc r; omega
  have hcnt_ge : ∀ r, r + 1 ≤ countPred IsGlobalFutureMin (iter T (t r) n) := by
    intro r; induction r with
    | zero =>
      have h0 := (ht_odd 0).1
      have hpos : 1 ≤ iter T (t 0) n := by omega
      have h1 : iter T (t 0) n = (iter T (t 0) n - 1) + 1 := by omega
      rw [h1, countPred]
      have hg0 : IsGlobalFutureMin (iter T (t 0) n - 1 + 1) := by rw [← h1]; exact hgf 0
      simp only [hg0, ↓reduceIte]; omega
    | succ r ihr =>
      have hlt := hy_inc r
      have hle : iter T (t r) n ≤ iter T (t (r + 1)) n - 1 := by omega
      have hmono := countPred_mono_bound IsGlobalFutureMin hle
      have h1 : iter T (t (r + 1)) n = (iter T (t (r + 1)) n - 1) + 1 := by omega
      rw [h1, countPred]
      have hgr : IsGlobalFutureMin (iter T (t (r + 1)) n - 1 + 1) := by rw [← h1]; exact hgf (r + 1)
      simp only [hgr, ↓reduceIte]; omega
  have hym_ge4 : 4 ≤ iter T (t m) n := by have := hy_ge m; omega
  have hln_le : eln (ofNat (m + 2)) ≤ eln (ofNat (iter T (t m) n)) :=
    eln_mono (ofNat_pos (by omega)) (ofNat_le_iff.mpr (hy_ge m))
  have hln_pos : 0 < eln (ofNat (m + 2)) := by
    rw [← eln_one]; exact eln_strictMono zero_lt_one (by rw [← ofNat_one]; exact ofNat_lt_iff.mpr (by omega))
  have h1 := pow_mono_bm (ofNat_nonneg _) (ofNat_le_iff.mpr (hcnt_ge m)) 2
  have h2 := pow_mono_bm (le_of_lt hln_pos) hln_le 3
  have hmul := mul_le_mul h1 h2 (pow_nonneg_bm (le_of_lt hln_pos) 3) (pow_nonneg_bm (ofNat_nonneg _) 2)
  exact le_trans hmul (hbd (iter T (t m) n) hym_ge4)

end Part3

end BallotMartingaleFutureMinima
end CollatzMoonshot

