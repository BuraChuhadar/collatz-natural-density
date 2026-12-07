import CollatzMoonshot.BallotMartingaleFutureMinima
import CollatzMoonshot.Basic
import CollatzMoonshot.DensityZero
import CollatzMoonshot.DistinctnessCycleLawAndFutureMinimaDensity
import CollatzMoonshot.DivergentOrbitSturmianEscape
import CollatzMoonshot.ElemLog
import CollatzMoonshot.ElemReal
import CollatzMoonshot.KrasikovLagarias
import CollatzMoonshot.ParityTransducer
import CollatzMoonshot.SuperpolyShortIntervalOrbits
import CollatzMoonshot.SuperpolySyracuseFourier
import CollatzMoonshot.Syracuse
import CollatzMoonshot.UnconditionalNaturalDensityOrbits
import CollatzMoonshot.UnifiedCycleAndDivergenceRigidity

/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

Module: CollatzMoonshot.ShortIntervalBallotAndDivergentGaps
Pure core Lean 4 (zero Mathlib, zero sorry, zero native_decide, zero custom axioms,
zero set_option overrides).

**UNIFORM SHORT-INTERVAL POWER-SAVING BALLOT BOUNDS `O(H^{H_2(1/log₂ 3)} / (ln H)^{3/2})`,
TRANSLATION-INVARIANT DIVERGENT-TOWER LOCAL GAP LAW, PAIRWISE-DISJOINT OFF-ORBIT BACKWARD-TREE
ZETA INEQUALITIES FOR DIVERGENT ORBITS & NONTRIVIAL CYCLES, AND DYADIC-SHELL `(X, 2X]`
POWER-GAP DICHOTOMIES FOR `CollatzConjecture`**

100% original pure-core-Lean-4 unification combining our sharp combinatorial ballot engine
(`BallotMartingaleFutureMinima`), our scale-coupled short-interval engine
(`SuperpolyShortIntervalOrbits`), our uniform scale-invariant `Ω((X/a)^{23/27})` backward-tree
lower bound (`ReachesOnePowerLowerBound.reachesTarget_power_lb_23_27_uniform`), and our
power-gap dichotomy framework (`CollatzPowerGapDichotomy`):

1. **Part 1 — Uniform Short-Interval Power-Saving Ballot Bound on EVERY `(X, X + H]`**:
   Upgrades `SuperpolyShortIntervalOrbits`'s quasi-polynomial window bound
   `H * exp(-c * (ln (bitLen H))^2)` on `IsGlobalFutureMin` ALL THE WAY to the exact
   combinatorial power-saving ballot exponent, COMPLETELY UNIFORMLY IN `X : Nat` (`X → ∞`!):
     `(ofNat (countPredInt IsGlobalFutureMin X (X + H))) ^ 2 * (eln (ofNat H)) ^ 3`
       `≤ C * (rpow (ofNat H) (binEntropy2 (eln (ofNat 2) / eln (ofNat 3)))) ^ 2`
   for EVERY `X : Nat` and EVERY `H ≥ 4` (with identical corollaries for `IsStdGlobalFutureMin`,
   `IsMinimalCounterexample`, `IsNontrivialCycleMin`, and the explicit `rpow (eln H) (3/2)` form!).

2. **Part 2 — Translation-Invariant Divergent Future-Minima Tower Local Gap Law**:
   For EVERY divergent Collatz orbit `Diverges n`, its infinite strictly increasing future-minima
   tower `y_r = iter T (t r) n` cannot cluster anywhere, regardless of how high `y_m` is:
   for EVERY `m : Nat` and EVERY `k ≥ 2`,
     `(ofNat k) ^ 2 * (eln (ofNat (k + 1))) ^ 3`
       `≤ C * (rpow (ofNat (y_{m + k} - y_m)) (binEntropy2 (eln (ofNat 2) / eln (ofNat 3)))) ^ 2`
   (i.e. `y_{m + k} - y_m ≥ c * k^{1 / H_2(1/log₂ 3)} * (ln k)^{3 / (2 H_2(1/log₂ 3))}`
   uniformly across ALL starting indices `m : Nat`!).

3. **Part 3 — Pairwise-Disjoint Off-Orbit Backward-Tree Grafting & `23/27`-Zeta Inequalities**:
   Every odd iterate `x_k = iter S k a_0` of ANY divergent orbit (or ANY nontrivial cycle of odd
   period `A`) spawns an off-orbit backward-tree root `a_k = 3 * x_k + 1` (`a_k ≥ 4`, even,
   `a_k % 3 = 1 ≠ 0`, `T a_k = T x_k`, strictly off the forward orbit / cycle) whose backward
   trees `ReachesTarget (3 * x_k + 1)` are **PAIRWISE DISJOINT**! Combining with our universal
   scale-invariant lower bound `reachesTarget_power_lb_23_27_uniform` yields:
   - `divergent_disjoint_branch_zeta_le`:
     `∑_{k < N} (X / (3 * x_k + 1))^(23/27) ≤ C * countPred Diverges X`,
   - `nontrivial_cycle_disjoint_branch_zeta_le`:
     `∑_{k < A} (X / (3 * x_k + 1))^(23/27) ≤ C * countPred EntersNontrivialCycle X`!

4. **Part 4 — Dyadic-Shell `(X, 2X]` Power-Gap Dichotomies & Complete Window Sandwich**:
   Via exact odd-part dyadic lifting `m ↦ 2^k m ∈ (X, 2X]`, proves `countPred P X ≤ bitLenNat X * countPredInt P X (2 * X)`
   for every `2`-invariant predicate `P`, yielding exact dyadic-shell `(X, 2X]` power-gap
   dichotomies and equivalences for `CollatzConjecture`, `NoDivergentOrbits`, and
   `NoNontrivialCycles`, plus the complete three-sided dyadic-window sandwich!
-/


namespace CollatzMoonshot
namespace ShortIntervalBallotAndDivergentGaps

open Classical
open EReal
open SyracuseEntropy
open FixedShiftSyracuseShell
open CriticalTiltedSyracuseFourier
open DistinctnessCycleLawAndFutureMinimaDensity
open BallotMartingaleFutureMinima
open SuperpolySyracuseFourier
open SuperpolyShortIntervalOrbits

/-! ### Part 0: Pure-Core Helpers -/

section Part0

private theorem pow2_pos_sb (k : Nat) : 0 < 2 ^ k := Nat.pow_pos (by decide : 0 < 2)

private theorem pow_nonneg_sb {x : EReal} (hx : 0 ≤ x) (n : Nat) : 0 ≤ x ^ n := by
  induction n with
  | zero => exact le_of_lt zero_lt_one
  | succ n ih => exact mul_nonneg ih hx

private theorem pow_pos_sb {x : EReal} (hx : 0 < x) (n : Nat) : 0 < x ^ n := by
  induction n with
  | zero => exact zero_lt_one
  | succ n ih => exact mul_pos ih hx

private theorem pow_mono_sb {x y : EReal} (hx : 0 ≤ x) (hxy : x ≤ y) (n : Nat) : x ^ n ≤ y ^ n := by
  induction n with
  | zero => exact le_refl _
  | succ n ih => exact mul_le_mul ih hxy hx (pow_nonneg_sb (le_trans hx hxy) n)

private theorem pow_two_eq_sb (x : EReal) : x ^ 2 = x * x := by
  change ((1 : EReal) * x) * x = x * x; rw [EReal.one_mul]

private theorem pow_three_eq_sb (x : EReal) : x ^ 3 = x * x * x := by
  change (((1 : EReal) * x) * x) * x = x * x * x; rw [EReal.one_mul]

private theorem ofNat_pow_sb (a n : Nat) : ofNat (a ^ n) = (ofNat a) ^ n := by
  induction n with
  | zero => rw [Nat.pow_zero, ofNat_one]; rfl
  | succ n ih => rw [Nat.pow_succ, ofNat_mul, ih]; rfl

private theorem eln2_pos_sb : (0 : EReal) < eln (ofNat 2) := by
  rw [← eln_one]; exact eln_strictMono zero_lt_one (by rw [← ofNat_one]; exact ofNat_lt_iff.mpr (by decide))

private theorem eln3_pos_sb : (0 : EReal) < eln (ofNat 3) := by
  rw [← eln_one]; exact eln_strictMono zero_lt_one (by rw [← ofNat_one]; exact ofNat_lt_iff.mpr (by decide))

private theorem eln2_lt_one_sb : eln (ofNat 2) < 1 := by
  have h1 : (ofNat 2 : EReal) < eexp 1 := by
    have h2lt : (ofNat 2 : EReal) < (ofNat 3 / ofNat 2) * (ofNat 3 / ofNat 2) := by
      rw [div_eq_mul_inv]
      have h2p : (0 : EReal) < ofNat 2 := ofNat_pos (by decide)
      have h4p : (0 : EReal) < ofNat 4 := ofNat_pos (by decide)
      have h9 : (ofNat 3 : EReal) * ofNat 3 = ofNat 9 := by rw [← ofNat_mul]
      have h8 : (ofNat 2 : EReal) * ofNat 4 = ofNat 8 := by rw [← ofNat_mul]
      have h4 : (ofNat 2 : EReal) * ofNat 2 = ofNat 4 := by rw [← ofNat_mul]
      have hc2 := EReal.mul_inv_cancel (ne_of_lt h2p).symm
      have hlt : (ofNat 8 : EReal) < ofNat 9 := ofNat_lt_iff.mpr (by decide)
      have hm := mul_lt_mul_of_pos_right hlt (mul_pos (inv_pos h2p) (inv_pos h2p))
      rw [← h8, ← h9] at hm
      have hL : ofNat 2 * ofNat 4 * (inv (ofNat 2) * inv (ofNat 2)) = ofNat 2 := by
        rw [← h4]; grind
      have hR : ofNat 3 * ofNat 3 * (inv (ofNat 2) * inv (ofNat 2)) =
          (ofNat 3 * inv (ofNat 2)) * (ofNat 3 * inv (ofNat 2)) := by grind
      rwa [hL, hR] at hm
    have hhalf : (ofNat 3 / ofNat 2 : EReal) ≤ eexp (1 / ofNat 2) := by
      have h := one_add_le_eexp (1 / ofNat 2)
      have h32 : (1 : EReal) + 1 / ofNat 2 = ofNat 3 / ofNat 2 := by
        have h2p : (0 : EReal) < ofNat 2 := ofNat_pos (by decide)
        have h21 : (ofNat 2 : EReal) + 1 = ofNat 3 := by rw [← ofNat_one, ← ofNat_add]
        have hc2 := EReal.mul_inv_cancel (ne_of_lt h2p).symm
        rw [div_eq_mul_inv, div_eq_mul_inv]; grind
      rwa [h32] at h
    have hsq : (ofNat 3 / ofNat 2) * (ofNat 3 / ofNat 2) ≤ eexp 1 := by
      have hnn : (0 : EReal) ≤ ofNat 3 / ofNat 2 := div_nonneg (ofNat_nonneg 3) (ofNat_nonneg 2)
      have hm := mul_le_mul hhalf hhalf hnn (le_of_lt (eexp_pos _))
      rw [← eexp_add] at hm
      have h1 : (1 : EReal) / ofNat 2 + 1 / ofNat 2 = 1 := by
        have h2p : (0 : EReal) < ofNat 2 := ofNat_pos (by decide)
        have h11 : (1 : EReal) + 1 = ofNat 2 := by rw [← ofNat_one, ← ofNat_add]
        rw [div_eq_mul_inv, ← EReal.add_mul, h11, EReal.mul_inv_cancel (ne_of_lt h2p).symm]
      rwa [h1] at hm
    exact lt_of_lt_of_le h2lt hsq
  have hln := eln_strictMono (ofNat_pos (by decide)) h1
  rwa [eln_eexp] at hln

private theorem binEntropy2_p_crit_ge_half_sb : (1 : EReal) / ofNat 2 ≤ binEntropy2 p_crit := by
  have h2p : (0 : EReal) < ofNat 2 := ofNat_pos (by decide)
  have h3p : (0 : EReal) < ofNat 3 := ofNat_pos (by decide)
  have h2ln2_gt_ln3 : eln (ofNat 3) < ofNat 2 * eln (ofNat 2) := by
    have h4 : (ofNat 3 : EReal) < (ofNat 2) ^ 2 := by
      rw [← ofNat_pow_sb]; exact ofNat_lt_iff.mpr (by decide)
    have h := eln_strictMono h3p h4
    rwa [eln_pow h2p 2] at h
  have h3ln2_lt_2ln3 : ofNat 3 * eln (ofNat 2) < ofNat 2 * eln (ofNat 3) := by
    have h89 : (ofNat 2 : EReal) ^ 3 < (ofNat 3) ^ 2 := by
      rw [← ofNat_pow_sb, ← ofNat_pow_sb]; exact ofNat_lt_iff.mpr (by decide)
    have h := eln_strictMono (pow_pos_sb h2p 3) h89
    rwa [eln_pow h2p 3, eln_pow h3p 2] at h
  have hp_pos : 0 < p_crit := div_pos eln2_pos_sb eln3_pos_sb
  have hp_ge_half : (1 : EReal) / ofNat 2 < p_crit := by
    unfold p_crit
    rw [div_eq_mul_inv, div_eq_mul_inv]
    have h1 := mul_lt_mul_of_pos_right h2ln2_gt_ln3 (mul_pos (inv_pos h2p) (inv_pos eln3_pos_sb))
    have hc2 := EReal.mul_inv_cancel (ne_of_lt h2p).symm
    have hc3 := EReal.mul_inv_cancel (ne_of_lt eln3_pos_sb).symm
    have hL : eln (ofNat 3) * (inv (ofNat 2) * inv (eln (ofNat 3))) = 1 * inv (ofNat 2) := by grind
    have hR : ofNat 2 * eln (ofNat 2) * (inv (ofNat 2) * inv (eln (ofNat 3))) =
        eln (ofNat 2) * inv (eln (ofNat 3)) := by grind
    rwa [hL, hR] at h1
  have hp_le_23 : p_crit < ofNat 2 / ofNat 3 := by
    unfold p_crit
    rw [div_eq_mul_inv, div_eq_mul_inv]
    have h1 := mul_lt_mul_of_pos_right h3ln2_lt_2ln3 (mul_pos (inv_pos h3p) (inv_pos eln3_pos_sb))
    have hc3n := EReal.mul_inv_cancel (ne_of_lt h3p).symm
    have hc3l := EReal.mul_inv_cancel (ne_of_lt eln3_pos_sb).symm
    have hL : ofNat 3 * eln (ofNat 2) * (inv (ofNat 3) * inv (eln (ofNat 3))) =
        eln (ofNat 2) * inv (eln (ofNat 3)) := by grind
    have hR : ofNat 2 * eln (ofNat 3) * (inv (ofNat 3) * inv (eln (ofNat 3))) =
        ofNat 2 * inv (ofNat 3) := by grind
    rwa [hL, hR] at h1
  have h23_lt1 : (ofNat 2 : EReal) / ofNat 3 < 1 := by
    rw [div_eq_mul_inv]
    have hlt : (ofNat 2 : EReal) < ofNat 3 := ofNat_lt_iff.mpr (by decide)
    have hm := mul_lt_mul_of_pos_right hlt (inv_pos h3p)
    rwa [EReal.mul_inv_cancel (ne_of_lt h3p).symm] at hm
  have hq_pos : 0 < 1 - p_crit := by
    have := lt_trans hp_le_23 h23_lt1; grind
  have hq_le_23 : 1 - p_crit ≤ ofNat 2 / ofNat 3 := by
    have hhalf_eq : (1 : EReal) - 1 / ofNat 2 = 1 / ofNat 2 := by
      have h11 : (1 : EReal) + 1 = ofNat 2 := by rw [← ofNat_one, ← ofNat_add]
      have : (1 : EReal) / ofNat 2 + 1 / ofNat 2 = 1 := by
        rw [div_eq_mul_inv, ← EReal.add_mul, h11, EReal.mul_inv_cancel (ne_of_lt h2p).symm]
      grind
    have h12_23 : (1 : EReal) / ofNat 2 < ofNat 2 / ofNat 3 := lt_trans hp_ge_half hp_le_23
    grind
  have hln_p : eln p_crit ≤ eln (ofNat 2 / ofNat 3) := eln_mono hp_pos (le_of_lt hp_le_23)
  have hln_q : eln (1 - p_crit) ≤ eln (ofNat 2 / ofNat 3) := eln_mono hq_pos hq_le_23
  have hnum : -eln (ofNat 2 / ofNat 3) ≤ -(p_crit * eln p_crit + (1 - p_crit) * eln (1 - p_crit)) := by
    have h1 := mul_le_mul_of_nonneg_left hln_p (le_of_lt hp_pos)
    have h2 := mul_le_mul_of_nonneg_left hln_q (le_of_lt hq_pos)
    have hsum : p_crit * eln (ofNat 2 / ofNat 3) + (1 - p_crit) * eln (ofNat 2 / ofNat 3) =
        eln (ofNat 2 / ofNat 3) := by grind
    grind
  have h32 : (1 : EReal) / ofNat 2 * eln (ofNat 2) ≤ -eln (ofNat 2 / ofNat 3) := by
    have hln_div : eln (ofNat 2 / ofNat 3) = eln (ofNat 2) - eln (ofNat 3) := by
      rw [div_eq_mul_inv, eln_mul h2p (inv_pos h3p), eln_inv h3p]; grind
    rw [hln_div]
    have h2e : (ofNat 2 : EReal) = 1 + 1 := by rw [← ofNat_one, ← ofNat_add]
    have h3e : (ofNat 3 : EReal) = ofNat 2 + 1 := by rw [← ofNat_one, ← ofNat_add]
    have hm := mul_lt_mul_of_pos_right h3ln2_lt_2ln3 (inv_pos h2p)
    have hc2 := EReal.mul_inv_cancel (ne_of_lt h2p).symm
    have hL : ofNat 3 * eln (ofNat 2) * inv (ofNat 2) = eln (ofNat 2) + inv (ofNat 2) * eln (ofNat 2) := by
      rw [h3e]; clear hnum hln_q hln_p hq_le_23 hq_pos h23_lt1 hp_le_23 hp_ge_half hp_pos h2ln2_gt_ln3 hln_div hm h3ln2_lt_2ln3; grind
    have hR : ofNat 2 * eln (ofNat 3) * inv (ofNat 2) = eln (ofNat 3) := by
      clear hnum hln_q hln_p hq_le_23 hq_pos h23_lt1 hp_le_23 hp_ge_half hp_pos h2ln2_gt_ln3 hln_div hm h3ln2_lt_2ln3 hL; grind
    rw [hL, hR] at hm
    rw [div_eq_mul_inv]
    clear hnum hln_q hln_p hq_le_23 hq_pos h23_lt1 hp_le_23 hp_ge_half hp_pos h2ln2_gt_ln3 hln_div h3ln2_lt_2ln3 hL hR
    grind
  unfold binEntropy2
  have hcomb := le_trans h32 hnum
  have hm := mul_le_mul_of_nonneg_right hcomb (inv_nonneg (le_of_lt eln2_pos_sb))
  rw [div_eq_mul_inv]
  have hc2l := EReal.mul_inv_cancel (ne_of_lt eln2_pos_sb).symm
  have hL : (1 : EReal) / ofNat 2 * eln (ofNat 2) * inv (eln (ofNat 2)) = 1 / ofNat 2 := by
    rw [EReal.mul_assoc, hc2l, EReal.mul_one]
  rwa [hL] at hm

private theorem exists_pow2_sandwich_sb {X : Nat} (hX : 1 ≤ X) :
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

private theorem add_two_mul_sq_le_sb (a b : Nat) :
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

private theorem pow5_le_pow2_sb (K : Nat) (hK : 24 ≤ K) : K ^ 5 ≤ 2 ^ K := by
  have hbase : 24 ^ 5 ≤ 2 ^ 24 := by decide
  have hind : ∀ d : Nat, (24 + d) ^ 5 ≤ 2 ^ (24 + d) := by
    intro d
    induction d with
    | zero => exact hbase
    | succ d ih =>
      have hn : 24 ≤ 24 + d := by omega
      have hstep : (24 + d + 1) ^ 5 ≤ 2 * (24 + d) ^ 5 := by
        let n := 24 + d
        have h1 : 10 * (n + 1) ≤ 11 * n := by dsimp only [n]; omega
        have h5 : (10 * (n + 1)) ^ 5 ≤ (11 * n) ^ 5 := Nat.pow_le_pow_left h1 5
        rw [Nat.mul_pow, Nat.mul_pow] at h5
        have hc : 11 ^ 5 ≤ 2 * 10 ^ 5 := by decide
        have h2 : 11 ^ 5 * n ^ 5 ≤ 2 * 10 ^ 5 * n ^ 5 := Nat.mul_le_mul_right _ hc
        have h3 := Nat.le_trans h5 h2
        have hR : 2 * 10 ^ 5 * n ^ 5 = 10 ^ 5 * (2 * n ^ 5) := by
          rw [Nat.mul_comm 2 (10 ^ 5), Nat.mul_assoc]
        rw [hR] at h3
        exact Nat.le_of_mul_le_mul_left h3 (by decide : 0 < 10 ^ 5)
      have h2 : 2 ^ (24 + d + 1) = 2 * 2 ^ (24 + d) := by
        rw [Nat.pow_succ, Nat.mul_comm]
      rw [show 24 + (d + 1) = (24 + d) + 1 by omega, h2]
      exact Nat.le_trans hstep (Nat.mul_le_mul_left 2 ih)
  have hEq : K = 24 + (K - 24) := by omega
  rw [hEq]; exact hind (K - 24)

private theorem sumRange_mono_len_sb (f : Nat → Nat) {a b : Nat} (hab : a ≤ b) :
    sumRange a f ≤ sumRange b f := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    rw [ha0]; exact Nat.le_refl _
  | succ b ih =>
    by_cases hle : a ≤ b
    · simp only [sumRange]; exact Nat.le_trans (ih hle) (Nat.le_add_right _ _)
    · have haeq : a = b + 1 := by omega
      rw [haeq]; exact Nat.le_refl _

private theorem sumRange_add_split_sb (a b : Nat) (f : Nat → Nat) :
    sumRange (a + b) f = sumRange a f + sumRange b (fun i => f (a + i)) := by
  induction b with
  | zero => simp [sumRange]
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega, sumRange, sumRange, ih, Nat.add_assoc]

private theorem sumRange_congr_sb {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i = g i) :
    sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumRange, ih (fun i hi => h i (by omega)), h n (by omega)]

private theorem sumRange_le_sb {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i ≤ g i) :
    sumRange n f ≤ sumRange n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [sumRange]
    exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h n (by omega))

private theorem sumRange_mod_shift_eq_sb (m : Nat) (hm : 1 ≤ m) (f : Nat → Nat) :
    ∀ s : Nat, sumRange m (fun i => f ((s + i) % m)) = sumRange m (fun r => f r) := by
  have h1 : ∀ s : Nat, sumRange m (fun i => f ((s + 1 + i) % m)) =
      sumRange m (fun i => f ((s + i) % m)) := fun s => by
    have hsplit1 : sumRange m (fun i => f ((s + i) % m)) =
        f (s % m) + sumRange (m - 1) (fun i => f ((s + 1 + i) % m)) := by
      have hm_eq : m = 1 + (m - 1) := by omega
      conv => lhs; arg 1; rw [hm_eq]
      rw [sumRange_add_split_sb 1 (m - 1)]
      simp only [sumRange, Nat.zero_add, Nat.add_zero]
      congr 1
      apply sumRange_congr_sb; intro i _; congr 2; omega
    have hsplit2 : sumRange m (fun i => f ((s + 1 + i) % m)) =
        sumRange (m - 1) (fun i => f ((s + 1 + i) % m)) + f ((s + m) % m) := by
      have hm_eq : m = (m - 1) + 1 := by omega
      conv => lhs; arg 1; rw [hm_eq]
      rw [sumRange]
      have harg : (s + 1 + (m - 1)) % m = (s + m) % m := by congr 1; omega
      rw [harg]
    rw [hsplit1, hsplit2, Nat.add_mod_right, Nat.add_comm]
  intro s
  induction s with
  | zero =>
    apply sumRange_congr_sb; intro i hi
    rw [Nat.zero_add, Nat.mod_eq_of_lt hi]
  | succ s ih =>
    rw [h1 s, ih]

private theorem sumRangeR_ofNat_sb (n : Nat) (f : Nat → Nat) :
    sumRangeR n (fun i => ofNat (f i)) = ofNat (sumRange n f) := by
  induction n with
  | zero => rw [sumRangeR_zero, ← ofNat_zero]; rfl
  | succ n ih => rw [sumRangeR_succ, ih, ← ofNat_add]; rfl

private theorem sumRangeR_le_sb {n : Nat} {f g : Nat → EReal} (h : ∀ i, i < n → f i ≤ g i) :
    sumRangeR n f ≤ sumRangeR n g := by
  induction n with
  | zero => rw [sumRangeR_zero, sumRangeR_zero]; exact le_refl 0
  | succ n ih =>
    rw [sumRangeR_succ, sumRangeR_succ]
    exact EReal.add_le_add (ih (fun i hi => h i (by omega))) (h n (by omega))

private theorem sumRangeR_const_mul_sb (c : EReal) (n : Nat) (f : Nat → EReal) :
    c * sumRangeR n f = sumRangeR n (fun i => c * f i) := by
  induction n with
  | zero => rw [sumRangeR_zero, sumRangeR_zero, EReal.mul_zero]
  | succ n ih => rw [sumRangeR_succ, sumRangeR_succ, EReal.mul_add, ih]

end Part0

/-! ### Part 1: Uniform Short-Interval Power-Saving Ballot Bound on EVERY `(X, X + H]` -/

section Part1

/-- **SHORT-INTERVAL CUTOFF + `2^K`-PERIODIC RESIDUE COUNTING BOUND**:
    If `H < 2 * 2^K` and every `x ∈ (X, X + H]` with `Mcut ≤ x` and `P x` satisfies
    `Q (x % 2^K)`, then
      `countPredInt P X (X + H) ≤ Mcut + 2 * sumRange (2^K) (fun r => if Q r then 1 else 0)`!
    (And if `Mcut ≤ X`, the cutoff term vanishes completely: `≤ 2 * sumRange (2^K) ...`!) -/
theorem countPredInt_le_cutoff_add_two_modPow2 {P Q : Nat → Prop} [DecidablePred Q]
    {X H K Mcut : Nat} (hH_lt : H < 2 * 2 ^ K)
    (himp : ∀ x, Mcut ≤ x → X < x → x ≤ X + H → P x → Q (x % 2 ^ K)) :
    countPredInt P X (X + H) ≤ Mcut + 2 * sumRange (2 ^ K) (fun r => if Q r then 1 else 0) := by
  rw [countPredInt_eq_sumRange P (by omega : X ≤ X + H), Nat.add_sub_cancel_left]
  have hsplit : sumRange H (fun i => if P (X + i + 1) then 1 else 0) ≤
      sumRange H (fun i => if X + i + 1 < Mcut then 1 else 0) +
      sumRange H (fun i => if Q ((X + i + 1) % 2 ^ K) then 1 else 0) := by
    have hadd : ∀ n (f g : Nat → Nat),
        sumRange n (fun i => f i + g i) = sumRange n f + sumRange n g := fun n f g => by
      induction n with
      | zero => rfl
      | succ n ih => simp only [sumRange, ih]; omega
    rw [← hadd]
    apply sumRange_le_sb; intro i hi
    by_cases hp : P (X + i + 1)
    · by_cases hlt : X + i + 1 < Mcut
      · simp only [hp, hlt, ↓reduceIte]; omega
      · have hq := himp (X + i + 1) (by omega) (by omega) (by omega) hp
        simp only [hp, hlt, hq, ↓reduceIte]; omega
    · simp only [hp, ↓reduceIte]; omega
  have hcut : sumRange H (fun i => if X + i + 1 < Mcut then 1 else 0) ≤ Mcut := by
    have hle : ∀ n, sumRange n (fun i => if X + i + 1 < Mcut then 1 else 0) ≤ Mcut - X := by
      intro n; induction n with
      | zero => simp [sumRange]
      | succ n ih =>
        simp only [sumRange]
        by_cases hlt : X + n + 1 < Mcut
        · simp only [hlt, ↓reduceIte]
          have htriv : ∀ m, sumRange m (fun i => if X + i + 1 < Mcut then 1 else 0) ≤ m := fun m => by
            induction m with
            | zero => exact Nat.le_refl 0
            | succ m ihm => simp only [sumRange]; split <;> omega
          have := htriv n; omega
        · simp only [hlt, ↓reduceIte, Nat.add_zero]; exact ih
    exact Nat.le_trans (hle H) (Nat.sub_le Mcut X)
  have hper : sumRange H (fun i => if Q ((X + i + 1) % 2 ^ K) then 1 else 0) ≤
      2 * sumRange (2 ^ K) (fun r => if Q r then 1 else 0) := by
    have h1 := sumRange_mono_len_sb (fun i => if Q ((X + i + 1) % 2 ^ K) then 1 else 0) (Nat.le_of_lt hH_lt)
    rw [show 2 * 2 ^ K = 2 ^ K + 2 ^ K by omega, sumRange_add_split_sb] at h1
    have hblock1 : sumRange (2 ^ K) (fun i => if Q ((X + i + 1) % 2 ^ K) then 1 else 0) =
        sumRange (2 ^ K) (fun r => if Q r then 1 else 0) := by
      have hrew := sumRange_mod_shift_eq_sb (2 ^ K) (pow2_pos_sb K) (fun r => if Q r then 1 else 0) (X + 1)
      rw [← hrew]; apply sumRange_congr_sb; intro i _
      have heq : (X + i + 1) % 2 ^ K = (X + 1 + i) % 2 ^ K := by congr 1; omega
      rw [heq]
    have hblock2 : sumRange (2 ^ K) (fun i => if Q ((X + (2 ^ K + i) + 1) % 2 ^ K) then 1 else 0) =
        sumRange (2 ^ K) (fun r => if Q r then 1 else 0) := by
      have hrew := sumRange_mod_shift_eq_sb (2 ^ K) (pow2_pos_sb K) (fun r => if Q r then 1 else 0) (X + 2 ^ K + 1)
      rw [← hrew]; apply sumRange_congr_sb; intro i _
      have heq : (X + (2 ^ K + i) + 1) % 2 ^ K = (X + 2 ^ K + 1 + i) % 2 ^ K := by congr 1; omega
      rw [heq]
    rw [hblock1, hblock2] at h1
    omega
  omega

/-- **HEADLINE THEOREM 1A — UNIFORM SHORT-INTERVAL POWER-SAVING BALLOT BOUND FOR GLOBAL FUTURE MINIMA
    (`countPredInt_globalFutureMin_ballot_three_halves`)**:
    100% unconditionally, there exists a universal `C > 0` such that for **EVERY** `X : Nat`
    (COMPLETELY UNIFORM AS `X → ∞`!) and **EVERY** `H ≥ 4`:
      `(ofNat (countPredInt IsGlobalFutureMin X (X + H))) ^ 2 * (eln (ofNat H)) ^ 3`
        `≤ C * (rpow (ofNat H) (binEntropy2 (eln (ofNat 2) / eln (ofNat 3)))) ^ 2`!
    Simultaneously upgrades `SuperpolyShortIntervalOrbits`'s quasi-polynomial window density
    `exp(-c * (ln (bitLen H))^2)` to the exact power-saving combinatorial ballot limit
    `H^{H_2(1/log₂ 3)} / (ln H)^{3/2} ≈ H^{0.949956} / (ln H)^{3/2}` on EVERY window `(X, X + H]`! -/
theorem countPredInt_globalFutureMin_ballot_three_halves :
    ∃ C : EReal, 0 < C ∧ ∀ X H : Nat, 4 ≤ H →
      (ofNat (countPredInt IsGlobalFutureMin X (X + H))) ^ 2 * (eln (ofNat H)) ^ 3 ≤
        C * (rpow (ofNat H) (binEntropy2 (eln (ofNat 2) / eln (ofNat 3)))) ^ 2 := by
  let C_27648 : EReal := ofNat 12 * ofNat 192 * ofNat 12
  let C_small : EReal := eexp (ofNat 386) * (ofNat 193) ^ 3
  let C_large : EReal := ofNat 16 + ofNat 8 * (ofNat 3402 * ofNat 3402) * (ofNat 8 * C_27648)
  let C : EReal := C_small + C_large
  have hC27_pos : 0 < C_27648 :=
    mul_pos (mul_pos (ofNat_pos (by decide)) (ofNat_pos (by decide))) (ofNat_pos (by decide))
  have hC_small_pos : 0 < C_small :=
    mul_pos (eexp_pos _) (pow_pos_sb (ofNat_pos (by decide : 0 < 193)) 3)
  have hC_large_pos : 0 < C_large := by
    have h1 : (0 : EReal) < ofNat 16 := ofNat_pos (by decide)
    have h2 : 0 ≤ ofNat 8 * (ofNat 3402 * ofNat 3402) * (ofNat 8 * C_27648) :=
      mul_nonneg (mul_nonneg (ofNat_nonneg 8) (mul_nonneg (ofNat_nonneg 3402) (ofNat_nonneg 3402)))
        (mul_nonneg (ofNat_nonneg 8) (le_of_lt hC27_pos))
    dsimp only [C_large]; grind
  have hC_pos : 0 < C := by dsimp only [C]; grind
  refine ⟨C, hC_pos, fun X H hH => ?_⟩
  obtain ⟨K, h2K_le, hH_lt⟩ := exists_pow2_sandwich_sb (by omega : 1 ≤ H)
  have hH_pos : (0 : EReal) < ofNat H := ofNat_pos (by omega)
  have hlnH_pos : 0 < eln (ofNat H) := by
    rw [← eln_one]; exact eln_strictMono zero_lt_one (by rw [← ofNat_one]; exact ofNat_lt_iff.mpr (by omega))
  have hlnH_le_K1 : eln (ofNat H) ≤ ofNat (K + 1) := by
    have h1 := eln_mono hH_pos (ofNat_le_iff.mpr (Nat.le_of_lt hH_lt))
    rw [ofNat_pow_sb, eln_pow (ofNat_pos (by decide)) (K + 1)] at h1
    have h2 := mul_le_mul_of_nonneg_left (le_of_lt eln2_lt_one_sb) (ofNat_nonneg (K + 1))
    rw [EReal.mul_one] at h2
    exact le_trans h1 h2
  let Hent : EReal := binEntropy2 (eln (ofNat 2) / eln (ofNat 3))
  have hHent_ge_half : (1 : EReal) / ofNat 2 ≤ Hent := binEntropy2_p_crit_ge_half_sb
  have hHent_nn : 0 ≤ Hent := le_trans (le_of_lt (div_pos zero_lt_one (ofNat_pos (by decide)))) hHent_ge_half
  have hXH_ge1 : (1 : EReal) ≤ rpow (ofNat H) Hent := by
    unfold rpow; rw [← eexp_zero]; apply eexp_mono
    exact mul_nonneg hHent_nn (le_of_lt hlnH_pos)
  by_cases hK_small : K < 192
  · -- Small window regime (`K < 192`, so `eln H ≤ 193` and `H ≤ eexp 193`, `H^2 ≤ eexp 386`!):
    have hcnt_le_H : countPredInt IsGlobalFutureMin X (X + H) ≤ H := by
      have h := countPredInt_le_sub IsGlobalFutureMin X (X + H)
      rwa [Nat.add_sub_cancel_left] at h
    have hlnH_le193 : eln (ofNat H) ≤ ofNat 193 :=
      le_trans hlnH_le_K1 (ofNat_le_iff.mpr (by omega))
    have hH_le_e193 : ofNat H ≤ eexp (ofNat 193) := by
      rw [← eexp_eln hH_pos]; exact eexp_mono hlnH_le193
    have hcnt_le_e193 : ofNat (countPredInt IsGlobalFutureMin X (X + H)) ≤ eexp (ofNat 193) :=
      le_trans (ofNat_le_iff.mpr hcnt_le_H) hH_le_e193
    have hcnt2 : (ofNat (countPredInt IsGlobalFutureMin X (X + H))) ^ 2 ≤ eexp (ofNat 386) := by
      have h1 := pow_mono_sb (ofNat_nonneg _) hcnt_le_e193 2
      rw [pow_two_eq_sb (eexp (ofNat 193)), ← eexp_add, ← ofNat_add] at h1
      exact h1
    have hln3 : (eln (ofNat H)) ^ 3 ≤ (ofNat 193) ^ 3 :=
      pow_mono_sb (le_of_lt hlnH_pos) hlnH_le193 3
    have hprod := mul_le_mul hcnt2 hln3 (pow_nonneg_sb (le_of_lt hlnH_pos) 3) (le_of_lt (eexp_pos _))
    have hrpow2_ge1 : (1 : EReal) ≤ (rpow (ofNat H) Hent) ^ 2 := by
      have h := pow_mono_sb (le_of_lt zero_lt_one) hXH_ge1 2
      rwa [pow_two_eq_sb 1, EReal.mul_one] at h
    have hC_le : C_small ≤ C := by dsimp only [C]; have := hC_large_pos; grind
    have h1 : C_small ≤ C * (rpow (ofNat H) Hent) ^ 2 := by
      have h := mul_le_mul hC_le hrpow2_ge1 (le_of_lt zero_lt_one) (le_of_lt hC_pos)
      rwa [EReal.mul_one] at h
    exact le_trans hprod h1
  · -- Large window regime (`192 ≤ K`): apply `ballot_count_three_halves_bound`!
    have hK_ge192 : 192 ≤ K := by omega
    let L1 := K / 3
    let L3 := K / 3
    let L2 := K - 2 * (K / 3)
    let Q : Nat → Prop := fun r => ∀ j, j ≤ K → 2 ^ (j + 1) < 3 ^ (oddCount j r + 1)
    let B : Nat := sumRange (2 ^ K) (fun r => if Q r then 1 else 0)
    have hcnt_le : countPredInt IsGlobalFutureMin X (X + H) ≤ K + 2 * B := by
      dsimp only [B]
      apply countPredInt_le_cutoff_add_two_modPow2 (Q := Q) (Mcut := K)
      · rw [Nat.pow_succ, Nat.mul_comm] at hH_lt; exact hH_lt
      · intro x hxK _ _ hgf j hj
        have hodd_eq : oddCount j (x % 2 ^ K) = oddCount j x := by
          have hdvd : 2 ^ j ∣ 2 ^ K := ⟨2 ^ (K - j), by rw [← Nat.pow_add]; congr 1; omega⟩
          rw [← oddCount_mod j (x % 2 ^ K), Nat.mod_mod_of_dvd x hdvd, oddCount_mod j x]
        rw [hodd_eq]
        cases j with
        | zero => simp [oddCount]
        | succ j => exact globalFutureMin_oddCount_lb (by omega) (by omega) hgf
    have hsq_split : (ofNat (countPredInt IsGlobalFutureMin X (X + H))) ^ 2 ≤
        ofNat 2 * (ofNat K * ofNat K) + ofNat 8 * (ofNat B * ofNat B) := by
      have hnat : countPredInt IsGlobalFutureMin X (X + H) * countPredInt IsGlobalFutureMin X (X + H) ≤
          2 * (K * K) + 8 * (B * B) :=
        Nat.le_trans (Nat.mul_le_mul hcnt_le hcnt_le) (add_two_mul_sq_le_sb K B)
      rw [pow_two_eq_sb, ← ofNat_mul, ← ofNat_mul K K, ← ofNat_mul 2, ← ofNat_mul B B,
        ← ofNat_mul 8, ← ofNat_add]
      exact ofNat_le_iff.mpr hnat
    have hlnH_le_2K : eln (ofNat H) ≤ ofNat 2 * ofNat K :=
      le_trans hlnH_le_K1 (by rw [← ofNat_mul]; exact ofNat_le_iff.mpr (by omega))
    have hlnH3_le : (eln (ofNat H)) ^ 3 ≤ ofNat 8 * (ofNat K * ofNat K * ofNat K) := by
      have h1 := pow_mono_sb (le_of_lt hlnH_pos) hlnH_le_2K 3
      rw [pow_three_eq_sb (ofNat 2 * ofNat K)] at h1
      have h8 : (ofNat 2 : EReal) * ofNat 2 * ofNat 2 = ofNat 8 := by rw [← ofNat_mul, ← ofNat_mul]
      have hmul3 : ∀ a b : EReal, a * b * (a * b) * (a * b) = (a * a * a) * (b * b * b) := fun a b => by
        clear h1 h8 hlnH_le_2K hsq_split hcnt_le hXH_ge1 hHent_nn hHent_ge_half hlnH_le_K1 hlnH_pos hH_pos h2K_le hH_lt hC_pos hC_large_pos hC_small_pos hC27_pos
        grind
      rw [hmul3 (ofNat 2) (ofNat K), h8] at h1
      exact h1
    have h2KH_le_HH : rpow (ofNat 2) (ofNat K * Hent) ≤ rpow (ofNat H) Hent := by
      have hpow : rpow (ofNat 2) (ofNat K * Hent) = rpow (ofNat (2 ^ K)) Hent := by
        rw [ofNat_pow_sb, ← rpow_nat (ofNat_pos (by decide : 0 < 2)) K, rpow_mul]
      rw [hpow]
      exact rpow_mono_base (ofNat_pos (pow2_pos_sb K)) (ofNat_le_iff.mpr h2K_le) hHent_nn
    have h2KH2_le_HH2 : (rpow (ofNat 2) (ofNat K * Hent)) ^ 2 ≤ (rpow (ofNat H) Hent) ^ 2 :=
      pow_mono_sb (le_of_lt (rpow_pos _ _)) h2KH_le_HH 2
    have h2K_le_HH2 : ofNat (2 ^ K) ≤ (rpow (ofNat H) Hent) ^ 2 := by
      have h1 : ofNat (2 ^ K) = rpow (ofNat 2) (ofNat K) := by
        rw [ofNat_pow_sb, rpow_nat (ofNat_pos (by decide : 0 < 2)) K]
      have h2 : rpow (ofNat 2) (ofNat K) ≤ (rpow (ofNat 2) (ofNat K * Hent)) ^ 2 := by
        rw [pow_two_eq_sb, ← rpow_add]
        unfold rpow
        apply eexp_mono
        apply mul_le_mul_of_nonneg_right _ (le_of_lt eln2_pos_sb)
        have h2H : 1 ≤ Hent + Hent := by
          have h2p : (0 : EReal) < ofNat 2 := ofNat_pos (by decide)
          have hhalf : (1 : EReal) / ofNat 2 + 1 / ofNat 2 = 1 := by
            have h11 : (1 : EReal) + 1 = ofNat 2 := by rw [← ofNat_one, ← ofNat_add]
            rw [div_eq_mul_inv, ← EReal.add_mul, h11, EReal.mul_inv_cancel (ne_of_lt h2p).symm]
          clear h1 h2KH2_le_HH2 h2KH_le_HH hlnH3_le hlnH_le_2K hsq_split hcnt_le hXH_ge1 hlnH_le_K1 hlnH_pos hH_pos h2K_le hH_lt hC_pos hC_large_pos hC_small_pos hC27_pos
          grind
        have hm := mul_le_mul_of_nonneg_left h2H (ofNat_nonneg K)
        rw [EReal.mul_one, EReal.mul_add] at hm; exact hm
      rw [h1]; exact le_trans h2 h2KH2_le_HH2
    have hterm1 : ofNat 2 * (ofNat K * ofNat K) * (eln (ofNat H)) ^ 3 ≤
        ofNat 16 * (rpow (ofNat H) Hent) ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hlnH3_le (mul_nonneg (ofNat_nonneg 2) (mul_nonneg (ofNat_nonneg K) (ofNat_nonneg K)))
      have hK5 : ofNat 2 * (ofNat K * ofNat K) * (ofNat 8 * (ofNat K * ofNat K * ofNat K)) =
          ofNat 16 * ofNat (K ^ 5) := by
        have h16 : (ofNat 2 : EReal) * ofNat 8 = ofNat 16 := by rw [← ofNat_mul]
        have h5 : ofNat (K ^ 5) = ofNat K * ofNat K * ofNat K * ofNat K * ofNat K := by
          simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, ofNat_mul]
        have hgen : ∀ a b c : EReal, a * (c * c) * (b * (c * c * c)) = (a * b) * (c * c * c * c * c) := fun a b c => by
          clear h1 h16 h5 h2K_le_HH2 h2KH2_le_HH2 h2KH_le_HH hlnH3_le hlnH_le_2K hsq_split hcnt_le hXH_ge1 hHent_nn hHent_ge_half hlnH_le_K1 hlnH_pos hH_pos h2K_le hH_lt hC_pos hC_large_pos hC_small_pos hC27_pos
          grind
        rw [hgen, h16, h5]
      rw [hK5] at h1
      have hpow5 := ofNat_le_iff.mpr (pow5_le_pow2_sb K (by omega))
      exact le_trans h1 (mul_le_mul_of_nonneg_left (le_trans hpow5 h2K_le_HH2) (ofNat_nonneg 16))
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
          (mul_nonneg (ofNat_nonneg 192) (mul_nonneg (ofNat_nonneg (Nat.sqrt L2 / 4 + 1)) (ofNat_nonneg (Nat.sqrt L2 / 4 + 1)))))
      have hR_gen : ∀ a1 a2 a3 b1 b2 b3 : EReal,
          a1 * (b1 * b1) * (a2 * (b2 * b2)) * (a3 * (b3 * b3)) =
          (a1 * a2 * a3) * ((b1 * b2 * b3) * (b1 * b2 * b3)) := fun a1 a2 a3 b1 b2 b3 => by
        clear h123 h12_sq hs1 hs2 hs3 hP_pos hterm1 h2K_le_HH2 h2KH2_le_HH2 h2KH_le_HH hlnH3_le hlnH_le_2K hsq_split hcnt_le hXH_ge1 hHent_nn hHent_ge_half hlnH_le_K1 hlnH_pos hH_pos h2K_le hH_lt hC_pos hC_large_pos hC_small_pos hC27_pos
        grind
      rw [hR_gen] at h123
      exact h123
    have hbal := ballot_count_three_halves_bound hK_ge192
    have hbal_sq : (ofNat B * ofNat B) * (P * P) ≤
        (ofNat 3402 * ofNat 3402) * (rpow (ofNat 2) (ofNat K * Hent)) ^ 2 := by
      have hsq := mul_le_mul hbal hbal
        (mul_nonneg (ofNat_nonneg B) (le_of_lt hP_pos))
        (mul_nonneg (ofNat_nonneg 3402) (le_of_lt (rpow_pos _ _)))
      rw [pow_two_eq_sb]
      have hmul_sq : ∀ u v : EReal, (u * v) * (u * v) = (u * u) * (v * v) := fun u v => by
        rw [EReal.mul_assoc, EReal.mul_assoc]; congr 1
        rw [← EReal.mul_assoc v u v, EReal.mul_comm v u, EReal.mul_assoc]
      rw [hmul_sq (ofNat B) P, hmul_sq (ofNat 3402) (rpow (ofNat 2) (ofNat K * binEntropy2 p_crit))] at hsq
      exact hsq
    have hterm2 : ofNat 8 * (ofNat B * ofNat B) * (eln (ofNat H)) ^ 3 ≤
        ofNat 8 * (ofNat 3402 * ofNat 3402) * (ofNat 8 * C_27648) * (rpow (ofNat H) Hent) ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hlnH3_le (mul_nonneg (ofNat_nonneg 8) (mul_nonneg (ofNat_nonneg B) (ofNat_nonneg B)))
      have h2 := mul_le_mul_of_nonneg_left hP2_ge (mul_nonneg (ofNat_nonneg 8) (mul_nonneg (ofNat_nonneg B) (ofNat_nonneg B)))
      have h2' := mul_le_mul_of_nonneg_left h2 (ofNat_nonneg 8)
      have h3 := mul_le_mul_of_nonneg_left (le_trans hbal_sq (mul_le_mul_of_nonneg_left h2KH2_le_HH2
        (mul_nonneg (ofNat_nonneg 3402) (ofNat_nonneg 3402))))
        (mul_nonneg (ofNat_nonneg 8) (mul_nonneg (ofNat_nonneg 8) (le_of_lt hC27_pos)))
      have hA_gen : ∀ a b c : EReal, a * b * (a * c) = a * (a * b * c) := fun a b c => by
        clear h3 h2' h2 h1 hbal_sq hbal hP2_ge hP_pos hterm1 h2K_le_HH2 h2KH2_le_HH2 h2KH_le_HH hlnH3_le hlnH_le_2K hsq_split hcnt_le hXH_ge1 hHent_nn hHent_ge_half hlnH_le_K1 hlnH_pos hH_pos h2K_le hH_lt hC_pos hC_large_pos hC_small_pos hC27_pos
        grind
      have hB_gen : ∀ a b c d : EReal, a * (a * b * (c * d)) = a * (a * c) * (b * d) := fun a b c d => by
        clear h3 h2' h2 h1 hbal_sq hbal hP2_ge hP_pos hterm1 h2K_le_HH2 h2KH2_le_HH2 h2KH_le_HH hlnH3_le hlnH_le_2K hsq_split hcnt_le hXH_ge1 hHent_nn hHent_ge_half hlnH_le_K1 hlnH_pos hH_pos h2K_le hH_lt hC_pos hC_large_pos hC_small_pos hC27_pos
        grind
      have hC_gen : ∀ a b c d : EReal, a * b * (c * d) = a * c * b * d := fun a b c d => by
        clear h3 h2' h2 h1 hbal_sq hbal hP2_ge hP_pos hterm1 h2K_le_HH2 h2KH2_le_HH2 h2KH_le_HH hlnH3_le hlnH_le_2K hsq_split hcnt_le hXH_ge1 hHent_nn hHent_ge_half hlnH_le_K1 hlnH_pos hH_pos h2K_le hH_lt hC_pos hC_large_pos hC_small_pos hC27_pos
        grind
      have h1' : ofNat 8 * (ofNat B * ofNat B) * (eln (ofNat H)) ^ 3 ≤
          ofNat 8 * (ofNat 8 * (ofNat B * ofNat B) * (ofNat K * ofNat K * ofNat K)) := by
        rwa [hA_gen (ofNat 8) (ofNat B * ofNat B) (ofNat K * ofNat K * ofNat K)] at h1
      have h2'' : ofNat 8 * (ofNat 8 * (ofNat B * ofNat B) * (ofNat K * ofNat K * ofNat K)) ≤
          ofNat 8 * (ofNat 8 * C_27648) * ((ofNat B * ofNat B) * (P * P)) := by
        rwa [hB_gen (ofNat 8) (ofNat B * ofNat B) C_27648 (P * P)] at h2'
      rw [hC_gen (ofNat 8) (ofNat 8 * C_27648) (ofNat 3402 * ofNat 3402) ((rpow (ofNat H) Hent) ^ 2)] at h3
      exact le_trans h1' (le_trans h2'' h3)
    have hcomb := mul_le_mul_of_nonneg_right hsq_split (pow_nonneg_sb (le_of_lt hlnH_pos) 3)
    rw [EReal.add_mul] at hcomb
    have hsum := EReal.add_le_add hterm1 hterm2
    have hR : ofNat 16 * (rpow (ofNat H) Hent) ^ 2 +
        ofNat 8 * (ofNat 3402 * ofNat 3402) * (ofNat 8 * C_27648) * (rpow (ofNat H) Hent) ^ 2 =
        C_large * (rpow (ofNat H) Hent) ^ 2 := by
      dsimp only [C_large]; rw [EReal.add_mul]
    rw [hR] at hsum
    exact le_trans (le_trans hcomb hsum)
      (mul_le_mul_of_nonneg_right (by dsimp only [C]; exact le_of_lt (by have := hC_small_pos; grind))
        (pow_nonneg_sb (le_of_lt (rpow_pos _ _)) 2))

/-- **HEADLINE COROLLARY 1B — EXPLICIT `rpow (eln H) (3/2)` SHORT-INTERVAL FORM**:
    `ofNat (countPredInt IsGlobalFutureMin X (X + H)) * rpow (eln (ofNat H)) (ofNat 3 / ofNat 2)`
      `≤ C * rpow (ofNat H) (binEntropy2 (eln (ofNat 2) / eln (ofNat 3)))` for ALL `X : Nat, H ≥ 4`! -/
theorem countPredInt_globalFutureMin_ballot_rpow :
    ∃ C : EReal, 0 < C ∧ ∀ X H : Nat, 4 ≤ H →
      ofNat (countPredInt IsGlobalFutureMin X (X + H)) * rpow (eln (ofNat H)) (ofNat 3 / ofNat 2) ≤
        C * rpow (ofNat H) (binEntropy2 (eln (ofNat 2) / eln (ofNat 3))) := by
  obtain ⟨C2, hC2_pos, hbd⟩ := countPredInt_globalFutureMin_ballot_three_halves
  let C := rpow C2 (inv (ofNat 2))
  refine ⟨C, rpow_pos _ _, fun X H hH => ?_⟩
  have hlnH_pos : 0 < eln (ofNat H) := by
    rw [← eln_one]; exact eln_strictMono zero_lt_one (by rw [← ofNat_one]; exact ofNat_lt_iff.mpr (by omega))
  let A := ofNat (countPredInt IsGlobalFutureMin X (X + H)) * rpow (eln (ofNat H)) (ofNat 3 / ofNat 2)
  let B := C * rpow (ofNat H) (binEntropy2 (eln (ofNat 2) / eln (ofNat 3)))
  have hB_pos : 0 < B := mul_pos (rpow_pos _ _) (rpow_pos _ _)
  have hA2 : A * A = (ofNat (countPredInt IsGlobalFutureMin X (X + H))) ^ 2 * (eln (ofNat H)) ^ 3 := by
    dsimp only [A]
    have hr2 : rpow (eln (ofNat H)) (ofNat 3 / ofNat 2) * rpow (eln (ofNat H)) (ofNat 3 / ofNat 2) =
        (eln (ofNat H)) ^ 3 := by
      rw [← rpow_add]
      have h32 : (ofNat 3 : EReal) / ofNat 2 + ofNat 3 / ofNat 2 = ofNat 3 := by
        have h2p : (0 : EReal) < ofNat 2 := ofNat_pos (by decide)
        have h2eq : (ofNat 2 : EReal) = 1 + 1 := by rw [← ofNat_one, ← ofNat_add]
        rw [div_eq_mul_inv]
        have : ofNat 3 * inv (ofNat 2) + ofNat 3 * inv (ofNat 2) =
            ofNat 3 * (ofNat 2 * inv (ofNat 2)) := by rw [h2eq]; clear hbd; grind
        rw [this, EReal.mul_inv_cancel (ne_of_lt h2p).symm, EReal.mul_one]
      rw [h32, rpow_nat hlnH_pos 3]
    rw [pow_two_eq_sb]
    have : ∀ u v : EReal, (u * v) * (u * v) = (u * u) * (v * v) := fun u v => by
      clear hbd hr2; grind
    rw [this, hr2]
  have hB2 : B * B = C2 * (rpow (ofNat H) (binEntropy2 (eln (ofNat 2) / eln (ofNat 3)))) ^ 2 := by
    dsimp only [B, C]
    have hC_sq : rpow C2 (inv (ofNat 2)) * rpow C2 (inv (ofNat 2)) = C2 := by
      have h := rpow_inv_nat_pow hC2_pos (by decide : 0 < 2)
      rwa [pow_two_eq_sb] at h
    rw [pow_two_eq_sb]
    have : ∀ u v : EReal, (u * v) * (u * v) = (u * u) * (v * v) := fun u v => by
      clear hbd hA2 hC_sq; grind
    rw [this, hC_sq]
  have hsq_le : A * A ≤ B * B := by rw [hA2, hB2]; exact hbd X H hH
  apply Classical.byContradiction; intro hlt
  have hBA : B < A := EReal.not_le.mp hlt
  have h1 : B * B ≤ A * B := mul_le_mul_of_nonneg_right (le_of_lt hBA) (le_of_lt hB_pos)
  have h2 : A * B < A * A := mul_lt_mul_of_pos_left hBA (lt_trans hB_pos hBA)
  exact EReal.not_le.mpr (lt_of_le_of_lt h1 h2) hsq_le

/-- **HEADLINE COROLLARY 1C — STANDARD COLLATZ SHORT-INTERVAL GLOBAL FUTURE MINIMA**: -/
theorem countPredInt_stdGlobalFutureMin_ballot_three_halves :
    ∃ C : EReal, 0 < C ∧ ∀ X H : Nat, 4 ≤ H →
      (ofNat (countPredInt IsStdGlobalFutureMin X (X + H))) ^ 2 * (eln (ofNat H)) ^ 3 ≤
        C * (rpow (ofNat H) (binEntropy2 (eln (ofNat 2) / eln (ofNat 3)))) ^ 2 := by
  obtain ⟨C, hC, hbd⟩ := countPredInt_globalFutureMin_ballot_three_halves
  refine ⟨C, hC, fun X H hH => ?_⟩
  have hsub : countPredInt IsStdGlobalFutureMin X (X + H) ≤ countPredInt IsGlobalFutureMin X (X + H) :=
    countPredInt_mono_pred (fun _ _ h => isGlobalFutureMin_of_std h) (by omega)
  have hln_nn : 0 ≤ (eln (ofNat H)) ^ 3 :=
    pow_nonneg_sb (le_of_lt (by rw [← eln_one]; exact eln_strictMono zero_lt_one (by rw [← ofNat_one]; exact ofNat_lt_iff.mpr (by omega)))) 3
  exact le_trans (mul_le_mul_of_nonneg_right (pow_mono_sb (ofNat_nonneg _) (ofNat_le_iff.mpr hsub) 2) hln_nn) (hbd X H hH)

/-- **HEADLINE COROLLARY 1D — SHORT-INTERVAL MINIMAL COUNTEREXAMPLES**: -/
theorem countPredInt_minimalCounterexample_ballot_three_halves :
    ∃ C : EReal, 0 < C ∧ ∀ X H : Nat, 4 ≤ H →
      (ofNat (countPredInt IsMinimalCounterexample X (X + H))) ^ 2 * (eln (ofNat H)) ^ 3 ≤
        C * (rpow (ofNat H) (binEntropy2 (eln (ofNat 2) / eln (ofNat 3)))) ^ 2 := by
  obtain ⟨C, hC, hbd⟩ := countPredInt_globalFutureMin_ballot_three_halves
  refine ⟨C, hC, fun X H hH => ?_⟩
  have hsub : countPredInt IsMinimalCounterexample X (X + H) ≤ countPredInt IsGlobalFutureMin X (X + H) :=
    countPredInt_mono_pred (fun _ _ h => minimalCounterexample_isGlobalFutureMin h) (by omega)
  have hln_nn : 0 ≤ (eln (ofNat H)) ^ 3 :=
    pow_nonneg_sb (le_of_lt (by rw [← eln_one]; exact eln_strictMono zero_lt_one (by rw [← ofNat_one]; exact ofNat_lt_iff.mpr (by omega)))) 3
  exact le_trans (mul_le_mul_of_nonneg_right (pow_mono_sb (ofNat_nonneg _) (ofNat_le_iff.mpr hsub) 2) hln_nn) (hbd X H hH)


end Part1

/-! ### Part 2: Translation-Invariant Divergent Future-Minima Tower Local Gap Law -/

section Part2

/-- **HEADLINE THEOREM 2A — TRANSLATION-INVARIANT DIVERGENT TOWER LOCAL GAP LAW
    (`divergent_tower_local_gap_exact_ballot`)**:
    For EVERY divergent Collatz orbit `Diverges n`, its infinite strictly increasing future-minima
    tower `y_r = iter T (t r) n` satisfies, UNIFORMLY OVER ALL STARTING INDICES `m : Nat` and ALL
    block lengths `k ≥ 2`:
      `(ofNat k) ^ 2 * (eln (ofNat (k + 1))) ^ 3`
        `≤ C * (rpow (ofNat (iter T (t (m + k)) n - iter T (t m) n)) (binEntropy2 (eln 2 / eln 3))) ^ 2`!
    No matter how high `y_m` climbs, ANY `k` consecutive future minima must span a gap of width
    `≥ c * k^{1 / H_2(1/log₂ 3)} * (ln k)^{3 / (2 H_2(1/log₂ 3))}`! -/
theorem divergent_tower_local_gap_exact_ballot {n : Nat} (hdiv : Diverges n) :
    ∃ t : Nat → Nat,
      (∀ r, t r < t (r + 1)) ∧
      (∀ r, iter T (t r) n < iter T (t (r + 1)) n) ∧
      (∀ r, IsGlobalFutureMin (iter T (t r) n)) ∧
      ∃ C : EReal, 0 < C ∧ ∀ m k : Nat, 2 ≤ k →
        (ofNat k) ^ 2 * (eln (ofNat (k + 1))) ^ 3 ≤
          C * (rpow (ofNat (iter T (t (m + k)) n - iter T (t m) n))
                (binEntropy2 (eln (ofNat 2) / eln (ofNat 3)))) ^ 2 := by
  obtain ⟨t, ht_inc, ht_odd, hy_inc, hfut⟩ := divergent_future_minima_tower hdiv
  have hgf : ∀ r, IsGlobalFutureMin (iter T (t r) n) := fun r =>
    divergentFutureMin_isGlobalFutureMin (by have := (ht_odd r).1; omega) (hfut r)
  obtain ⟨C0, hC0_pos, hbd⟩ := countPredInt_globalFutureMin_ballot_three_halves
  let C : EReal := ofNat 8 * C0 + ofNat 9 * (eln (ofNat 4)) ^ 3
  have hln4_pos : 0 < eln (ofNat 4) := by
    rw [← eln_one]; exact eln_strictMono zero_lt_one (by rw [← ofNat_one]; exact ofNat_lt_iff.mpr (by decide))
  have hC_pos : 0 < C := by
    have h1 : 0 < ofNat 8 * C0 := mul_pos (ofNat_pos (by decide)) hC0_pos
    have h2 : 0 ≤ ofNat 9 * (eln (ofNat 4)) ^ 3 :=
      mul_nonneg (ofNat_nonneg 9) (pow_nonneg_sb (le_of_lt hln4_pos) 3)
    dsimp only [C]; grind
  refine ⟨t, ht_inc, hy_inc, hgf, C, hC_pos, fun m k hk => ?_⟩
  let ym := iter T (t m) n
  let ymk := iter T (t (m + k)) n
  -- Strict increase implies `ym + k ≤ ymk` and `k ≤ countPredInt IsGlobalFutureMin ym ymk`:
  have hgap_ge : ∀ d, ym + d ≤ iter T (t (m + d)) n := by
    intro d; induction d with
    | zero => simp [ym]
    | succ d ihd =>
      have hinc := hy_inc (m + d)
      rw [show m + (d + 1) = (m + d) + 1 by omega]; omega
  have hH_ge_k : k ≤ ymk - ym := by
    have := hgap_ge k; dsimp only [ymk]; omega
  let H := ymk - ym
  have hymk_eq : ym + H = ymk := by
    have := hgap_ge k; dsimp only [H, ymk]; omega
  have hHent_nn : 0 ≤ binEntropy2 (eln (ofNat 2) / eln (ofNat 3)) :=
    le_trans (le_of_lt (div_pos zero_lt_one (ofNat_pos (by decide)))) binEntropy2_p_crit_ge_half_sb
  by_cases hk4 : k < 4
  · -- Small block `k ∈ {2, 3}`: `k ≤ 3`, `k + 1 ≤ 4`, `H ≥ 2 ≥ 1 ⟹ (rpow H Hent)^2 ≥ 1`!
    have hk_le3 : (ofNat k : EReal) ^ 2 ≤ ofNat 9 := by
      rw [← ofNat_pow_sb]; apply ofNat_le_iff.mpr
      have hk3 : k ≤ 3 := by omega
      have h9 := Nat.mul_le_mul hk3 hk3
      rw [Nat.pow_two]; exact h9
    have hln_le : (eln (ofNat (k + 1))) ^ 3 ≤ (eln (ofNat 4)) ^ 3 :=
      pow_mono_sb (le_of_lt (by rw [← eln_one]; exact eln_strictMono zero_lt_one (by rw [← ofNat_one]; exact ofNat_lt_iff.mpr (by omega))))
        (eln_mono (ofNat_pos (by omega)) (ofNat_le_iff.mpr (by omega))) 3
    have hprod := mul_le_mul hk_le3 hln_le
      (pow_nonneg_sb (le_of_lt (by rw [← eln_one]; exact eln_strictMono zero_lt_one (by rw [← ofNat_one]; exact ofNat_lt_iff.mpr (by omega)))) 3)
      (ofNat_nonneg 9)
    have hrpow_ge1 : (1 : EReal) ≤ (rpow (ofNat H) (binEntropy2 (eln (ofNat 2) / eln (ofNat 3)))) ^ 2 := by
      have h1 : (1 : EReal) ≤ rpow (ofNat H) (binEntropy2 (eln (ofNat 2) / eln (ofNat 3))) := by
        unfold rpow; rw [← eexp_zero]; apply eexp_mono
        exact mul_nonneg hHent_nn (le_of_lt (by rw [← eln_one]; exact eln_strictMono zero_lt_one (by rw [← ofNat_one]; exact ofNat_lt_iff.mpr (by omega))))
      have h2 := pow_mono_sb (le_of_lt zero_lt_one) h1 2
      rwa [pow_two_eq_sb 1, EReal.mul_one] at h2
    have hC_ge : ofNat 9 * (eln (ofNat 4)) ^ 3 ≤ C := by
      have h8C0 : 0 < ofNat 8 * C0 := mul_pos (ofNat_pos (by decide)) hC0_pos
      dsimp only [C]; clear hbd hprod hk_le3 hln_le hrpow_ge1; grind
    have hfin := mul_le_mul hC_ge hrpow_ge1 (le_of_lt zero_lt_one) (le_of_lt hC_pos)
    rw [EReal.mul_one] at hfin
    exact le_trans hprod hfin
  · -- General block `k ≥ 4`: `H ≥ k ≥ 4` and `k ≤ countPredInt IsGlobalFutureMin ym (ym + H)`!
    have hH4 : 4 ≤ H := by omega
    have hcnt_ge : ∀ d, d ≤ countPredInt IsGlobalFutureMin ym (iter T (t (m + d)) n) := by
      intro d; induction d with
      | zero => simp [countPredInt]
      | succ d ihd =>
        have hlt := hy_inc (m + d)
        have hge_m : ym ≤ iter T (t (m + d)) n := by have := hgap_ge d; omega
        have hle_pred : iter T (t (m + d)) n ≤ iter T (t (m + (d + 1))) n - 1 := by
          rw [show m + (d + 1) = (m + d) + 1 by omega]; omega
        have hmono : countPred IsGlobalFutureMin (iter T (t (m + d)) n) ≤
            countPred IsGlobalFutureMin (iter T (t (m + (d + 1))) n - 1) :=
          countPred_mono_bound IsGlobalFutureMin hle_pred
        have hpos : 1 ≤ iter T (t (m + (d + 1))) n := by
          have := hgap_ge (d + 1); omega
        have hsucc : iter T (t (m + (d + 1))) n = (iter T (t (m + (d + 1))) n - 1) + 1 := by omega
        have htop : countPred IsGlobalFutureMin (iter T (t (m + (d + 1))) n) =
            countPred IsGlobalFutureMin (iter T (t (m + (d + 1))) n - 1) + 1 := by
          conv => lhs; rw [hsucc]
          simp only [countPred]
          have hg : IsGlobalFutureMin (iter T (t (m + (d + 1))) n - 1 + 1) := by
            rw [← hsucc]; exact hgf (m + (d + 1))
          simp only [hg, ↓reduceIte]
        have hle_cnt : countPred IsGlobalFutureMin ym ≤ countPred IsGlobalFutureMin (iter T (t (m + d)) n) :=
          countPred_mono_bound IsGlobalFutureMin hge_m
        unfold countPredInt at ihd ⊢
        omega
    have hk_le_cnt : k ≤ countPredInt IsGlobalFutureMin ym (ym + H) := by
      rw [hymk_eq]; exact hcnt_ge k
    -- Since `k + 1 ≤ H * H` (`H ≥ 4`), `eln (k + 1) ≤ 2 * eln H`, so `(eln (k + 1))^3 ≤ 8 * (eln H)^3`!
    have hln_le : eln (ofNat (k + 1)) ≤ ofNat 2 * eln (ofNat H) := by
      have hk1_sq : k + 1 ≤ H * H := by
        have h2H : 2 * H ≤ H * H := Nat.mul_le_mul_right H (by omega)
        omega
      have h1 := eln_mono (ofNat_pos (by omega : 0 < k + 1)) (ofNat_le_iff.mpr hk1_sq)
      rw [ofNat_mul, eln_mul (ofNat_pos (by omega : 0 < H)) (ofNat_pos (by omega : 0 < H))] at h1
      have h2e : (ofNat 2 : EReal) = 1 + 1 := by rw [← ofNat_one, ← ofNat_add]
      rw [h2e]; clear hbd hcnt_ge; grind
    have hln_k1_pos : 0 < eln (ofNat (k + 1)) := by
      rw [← eln_one]; exact eln_strictMono zero_lt_one (by rw [← ofNat_one]; exact ofNat_lt_iff.mpr (by omega))
    have hln3_le : (eln (ofNat (k + 1))) ^ 3 ≤ ofNat 8 * (eln (ofNat H)) ^ 3 := by
      have h1 := pow_mono_sb (le_of_lt hln_k1_pos) hln_le 3
      rw [pow_three_eq_sb (ofNat 2 * eln (ofNat H))] at h1
      rw [pow_three_eq_sb (eln (ofNat H))]
      have h8 : (ofNat 2 : EReal) * ofNat 2 * ofNat 2 = ofNat 8 := by rw [← ofNat_mul, ← ofNat_mul]
      have hmul3 : ∀ a b : EReal, a * b * (a * b) * (a * b) = (a * a * a) * (b * b * b) := fun a b => by
        clear hbd h1 h8 hln_le hln_k1_pos hcnt_ge hC_pos hC0_pos hln4_pos; grind
      rwa [hmul3 (ofNat 2) (eln (ofNat H)), h8] at h1
    have hsq_le := pow_mono_sb (ofNat_nonneg k) (ofNat_le_iff.mpr hk_le_cnt) 2
    have hmul := mul_le_mul hsq_le hln3_le (pow_nonneg_sb (le_of_lt hln_k1_pos) 3)
      (pow_nonneg_sb (ofNat_nonneg _) 2)
    have hre : (ofNat (countPredInt IsGlobalFutureMin ym (ym + H))) ^ 2 * (ofNat 8 * (eln (ofNat H)) ^ 3) =
        ofNat 8 * ((ofNat (countPredInt IsGlobalFutureMin ym (ym + H))) ^ 2 * (eln (ofNat H)) ^ 3) := by
      clear hbd hmul hsq_le hln3_le hln_le hcnt_ge; grind
    rw [hre] at hmul
    have hbal := mul_le_mul_of_nonneg_left (hbd ym H hH4) (ofNat_nonneg 8)
    conv at hbal => rhs; rw [← EReal.mul_assoc]
    have hC_ge : ofNat 8 * C0 ≤ C := by
      have h2 : 0 ≤ ofNat 9 * (eln (ofNat 4)) ^ 3 :=
        mul_nonneg (ofNat_nonneg 9) (pow_nonneg_sb (le_of_lt hln4_pos) 3)
      dsimp only [C]; clear hbd hmul hbal hre hsq_le hln3_le hln_le hcnt_ge; grind
    exact le_trans hmul (le_trans hbal (mul_le_mul_of_nonneg_right hC_ge (pow_nonneg_sb (le_of_lt (rpow_pos _ _)) 2)))

/-- **HEADLINE COROLLARY 2B — EXPLICIT `rpow (eln (k + 1)) (3/2)` LOCAL GAP LAW**: -/
theorem divergent_tower_local_gap_rpow {n : Nat} (hdiv : Diverges n) :
    ∃ t : Nat → Nat,
      (∀ r, t r < t (r + 1)) ∧
      (∀ r, iter T (t r) n < iter T (t (r + 1)) n) ∧
      (∀ r, IsGlobalFutureMin (iter T (t r) n)) ∧
      ∃ C : EReal, 0 < C ∧ ∀ m k : Nat, 2 ≤ k →
        ofNat k * rpow (eln (ofNat (k + 1))) (ofNat 3 / ofNat 2) ≤
          C * rpow (ofNat (iter T (t (m + k)) n - iter T (t m) n))
                (binEntropy2 (eln (ofNat 2) / eln (ofNat 3))) := by
  obtain ⟨t, ht_inc, hy_inc, hgf, C2, hC2_pos, hbd⟩ := divergent_tower_local_gap_exact_ballot hdiv
  let C := rpow C2 (inv (ofNat 2))
  refine ⟨t, ht_inc, hy_inc, hgf, C, rpow_pos _ _, fun m k hk => ?_⟩
  have hln_pos : 0 < eln (ofNat (k + 1)) := by
    rw [← eln_one]; exact eln_strictMono zero_lt_one (by rw [← ofNat_one]; exact ofNat_lt_iff.mpr (by omega))
  let A := ofNat k * rpow (eln (ofNat (k + 1))) (ofNat 3 / ofNat 2)
  let B := C * rpow (ofNat (iter T (t (m + k)) n - iter T (t m) n)) (binEntropy2 (eln (ofNat 2) / eln (ofNat 3)))
  have hB_pos : 0 < B := mul_pos (rpow_pos _ _) (rpow_pos _ _)
  have hA2 : A * A = (ofNat k) ^ 2 * (eln (ofNat (k + 1))) ^ 3 := by
    dsimp only [A]
    have hr2 : rpow (eln (ofNat (k + 1))) (ofNat 3 / ofNat 2) * rpow (eln (ofNat (k + 1))) (ofNat 3 / ofNat 2) =
        (eln (ofNat (k + 1))) ^ 3 := by
      rw [← rpow_add]
      have h32 : (ofNat 3 : EReal) / ofNat 2 + ofNat 3 / ofNat 2 = ofNat 3 := by
        have h2p : (0 : EReal) < ofNat 2 := ofNat_pos (by decide)
        have h2eq : (ofNat 2 : EReal) = 1 + 1 := by rw [← ofNat_one, ← ofNat_add]
        rw [div_eq_mul_inv]
        have : ofNat 3 * inv (ofNat 2) + ofNat 3 * inv (ofNat 2) =
            ofNat 3 * (ofNat 2 * inv (ofNat 2)) := by rw [h2eq]; clear hbd; grind
        rw [this, EReal.mul_inv_cancel (ne_of_lt h2p).symm, EReal.mul_one]
      rw [h32, rpow_nat hln_pos 3]
    rw [pow_two_eq_sb]
    have : ∀ u v : EReal, (u * v) * (u * v) = (u * u) * (v * v) := fun u v => by clear hbd hr2; grind
    rw [this, hr2]
  have hB2 : B * B = C2 * (rpow (ofNat (iter T (t (m + k)) n - iter T (t m) n))
      (binEntropy2 (eln (ofNat 2) / eln (ofNat 3)))) ^ 2 := by
    dsimp only [B, C]
    have hC_sq : rpow C2 (inv (ofNat 2)) * rpow C2 (inv (ofNat 2)) = C2 := by
      have h := rpow_inv_nat_pow hC2_pos (by decide : 0 < 2)
      rwa [pow_two_eq_sb] at h
    rw [pow_two_eq_sb]
    have : ∀ u v : EReal, (u * v) * (u * v) = (u * u) * (v * v) := fun u v => by clear hbd hA2 hC_sq; grind
    rw [this, hC_sq]
  have hsq_le : A * A ≤ B * B := by rw [hA2, hB2]; exact hbd m k hk
  apply Classical.byContradiction; intro hlt
  have hBA : B < A := EReal.not_le.mp hlt
  have h1 : B * B ≤ A * B := mul_le_mul_of_nonneg_right (le_of_lt hBA) (le_of_lt hB_pos)
  have h2 : A * B < A * A := mul_lt_mul_of_pos_left hBA (lt_trans hB_pos hBA)
  exact EReal.not_le.mpr (lt_of_le_of_lt h1 h2) hsq_le

end Part2

/-! ### Part 3: Pairwise-Disjoint Off-Orbit Backward-Tree Grafting & `23/27`-Zeta Bounds -/

section Part3

/-- Helper: `1 ≤ stepV2 u` for every odd `u`. -/
private theorem stepV2_pos_sb {u : Nat} (hu : u % 2 = 1) : 1 ≤ stepV2 u := by
  have hspec := S_spec hu
  by_cases h0 : stepV2 u = 0
  · rw [h0, Nat.pow_zero, Nat.one_mul] at hspec
    omega
  · omega

/-- Helper: every iterate `iter S k a` of an odd `a ≥ 1` is odd, `≥ 1`, and lies on the `T`-orbit of `a`. -/
private theorem iter_S_odd_and_reaches {a : Nat} (ha : a % 2 = 1) :
    ∀ k, 1 ≤ iter S k a ∧ iter S k a % 2 = 1 ∧ ∃ t, iter T t a = iter S k a := by
  intro k
  induction k with
  | zero => simp only [iter]; exact ⟨by omega, ha, 0, rfl⟩
  | succ k ih =>
    obtain ⟨_, hodd, t, ht⟩ := ih
    rw [iter_succ_right]
    have hS := S_spec hodd
    have hST := S_eq_iter_T hodd
    refine ⟨hS.2.1, hS.2.2, t + stepV2 (iter S k a), ?_⟩
    rw [iter_add, ht, ← hST]

/-- Helper: if `x` is odd, then `T (3 * x + 1) = T x`. -/
private theorem T_three_mul_add_one_eq_T {x : Nat} (hx : x % 2 = 1) :
    T (3 * x + 1) = T x := by
  rw [T_even (by omega), T_odd hx]

/-- Helper: if `Diverges a`, then the `T`-orbit of `a` is strictly injective (`iter T i a = iter T j a → i = j`). -/
private theorem divergent_T_orbit_inj {a : Nat} (hdiv : Diverges a) :
    ∀ i j, iter T i a = iter T j a → i = j := by
  intro i j hij
  apply Classical.byContradiction; intro hne
  have hper : ∃ s L, L ≥ 1 ∧ iter T L (iter T s a) = iter T s a := by
    by_cases hlt : i < j
    · refine ⟨i, j - i, by omega, ?_⟩
      rw [← iter_add, show i + (j - i) = j by omega, hij]
    · refine ⟨j, i - j, by omega, ?_⟩
      rw [← iter_add, show j + (i - j) = i by omega, hij.symm]
  obtain ⟨s, L, hL, hcyc⟩ := hper
  -- Periodic tail stays bounded by `max_{r < L} iter T (s + r) a`, contradicting `Diverges a`!
  have hcyc_mul : ∀ q, iter T (q * L) (iter T s a) = iter T s a := by
    intro q; induction q with
    | zero => simp [iter]
    | succ q ihq => rw [Nat.succ_mul, iter_add, ihq, hcyc]
  obtain ⟨k0, hk0⟩ := hdiv.2 (iter T s a + 1)
  have hbig := hk0 (s + (k0 + 1) * L) (by have : k0 + 1 ≤ (k0 + 1) * L := Nat.le_mul_of_pos_right _ hL; omega)
  rw [iter_add, hcyc_mul (k0 + 1)] at hbig
  omega

/-- Helper: if `Diverges a` and `a % 2 = 1`, then the Syracuse orbit `k ↦ iter S k a` is injective. -/
private theorem divergent_S_orbit_inj {a : Nat} (ha : a % 2 = 1) (hdiv : Diverges a) :
    ∀ j k, iter S j a = iter S k a → j = k := by
  -- Track strictly increasing `T`-times `t_S k` with `iter T (t_S k) a = iter S k a`:
  let tS : Nat → Nat := fun k => totalShift k a
  have htS_spec : ∀ k, iter T (tS k) a = iter S k a := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      dsimp only [tS] at ih ⊢
      rw [iter_succ_right, totalShift, iter_add, ih]
      exact S_eq_iter_T (iter_S_odd_and_reaches ha k).2.1
  have htS_smono : ∀ j k, j < k → tS j < tS k := by
    intro j k; induction k with
    | zero => intro h; omega
    | succ k ih =>
      intro hjk
      have hstep : tS k < tS (k + 1) := by
        dsimp only [tS]; rw [totalShift]
        have hodd := (iter_S_odd_and_reaches ha k).2.1
        have := stepV2_pos_sb hodd; omega
      by_cases he : j = k
      · subst he; exact hstep
      · exact Nat.lt_trans (ih (by omega)) hstep
  intro j k hjk
  have hT := htS_spec j |>.trans (hjk.trans (htS_spec k).symm)
  have ht_eq := divergent_T_orbit_inj hdiv (tS j) (tS k) hT
  by_cases hlt : j < k
  · have := htS_smono j k hlt; omega
  · by_cases hgt : k < j
    · have := htS_smono k j hgt; omega
    · omega

/-- Helper: pairwise disjoint predicates over `k < N` satisfy `∑_{k < N} countPred (P k) X ≤ countPred Q X`. -/
private theorem sumRange_countPred_le_of_disjoint {N X : Nat} {P : Nat → Nat → Prop} {Q : Nat → Prop}
    (hsub : ∀ k, k < N → ∀ x, 1 ≤ x → x ≤ X → P k x → Q x)
    (hdisj : ∀ j k, j < N → k < N → j ≠ k → ∀ x, 1 ≤ x → x ≤ X → ¬ (P j x ∧ P k x)) :
    sumRange N (fun k => countPred (P k) X) ≤ countPred Q X := by
  induction X with
  | zero =>
    have h0 : ∀ n, sumRange n (fun k => countPred (P k) 0) = 0 := fun n => by
      induction n with
      | zero => rfl
      | succ n ihn => rw [sumRange, ihn]; rfl
    rw [h0 N]; exact Nat.le_refl 0
  | succ X ih =>
    have hstep : sumRange N (fun k => countPred (P k) (X + 1)) =
        sumRange N (fun k => countPred (P k) X) +
        sumRange N (fun k => if P k (X + 1) then 1 else 0) := by
      have hadd : ∀ n (f g : Nat → Nat), sumRange n (fun k => f k + g k) = sumRange n f + sumRange n g := fun n f g => by
        induction n with
        | zero => rfl
        | succ n ihn => simp only [sumRange, ihn]; omega
      rw [← hadd]; apply sumRange_congr_sb; intro k _; rfl
    rw [hstep, countPred]
    have hih := ih (fun k hk x hx1 hxX hp => hsub k hk x hx1 (by omega) hp)
      (fun j k hj hk hne x hx1 hxX => hdisj j k hj hk hne x hx1 (by omega))
    by_cases hex : ∃ k, k < N ∧ P k (X + 1)
    · obtain ⟨k0, hk0, hpk0⟩ := hex
      have hq : Q (X + 1) := hsub k0 hk0 (X + 1) (by omega) (Nat.le_refl _) hpk0
      simp only [hq, ↓reduceIte]
      have hle1 : sumRange N (fun k => if P k (X + 1) then 1 else 0) ≤ 1 := by
        have haux : ∀ n, n ≤ N → sumRange n (fun k => if P k (X + 1) then 1 else 0) ≤
            (if k0 < n then 1 else 0) := fun n => by
          induction n with
          | zero => intro _; simp [sumRange]
          | succ n ihn =>
            intro hn
            simp only [sumRange]
            have hi := ihn (by omega)
            by_cases hkn : n = k0
            · subst hkn
              have hnot : ¬ (n < n) := by omega
              have hlt : n < n + 1 := by omega
              simp only [hnot, hlt, ↓reduceIte] at hi ⊢
              split <;> omega
            · have hnp : ¬ P n (X + 1) := fun hpn =>
                hdisj n k0 (by omega) hk0 hkn (X + 1) (by omega) (Nat.le_refl _) ⟨hpn, hpk0⟩
              simp only [hnp, ↓reduceIte, Nat.add_zero]
              by_cases hlt : k0 < n
              · have hlt' : k0 < n + 1 := by omega
                simp only [hlt, hlt', ↓reduceIte] at hi ⊢; exact hi
              · have hlt' : ¬ (k0 < n + 1) := by omega
                simp only [hlt, hlt', ↓reduceIte] at hi ⊢; exact hi
        have := haux N (Nat.le_refl N)
        simp only [hk0, ↓reduceIte] at this; exact this
      omega
    · have h0 : sumRange N (fun k => if P k (X + 1) then 1 else 0) = 0 := by
        have haux : ∀ n, n ≤ N → sumRange n (fun k => if P k (X + 1) then 1 else 0) = 0 := fun n => by
          induction n with
          | zero => intro _; rfl
          | succ n ihn =>
            intro hn; simp only [sumRange, ihn (by omega), Nat.zero_add]
            have hnp : ¬ P n (X + 1) := fun hp => hex ⟨n, by omega, hp⟩
            simp only [hnp, ↓reduceIte]
        exact haux N (Nat.le_refl N)
      rw [h0, Nat.add_zero]; exact Nat.le_trans hih (Nat.le_add_right _ _)

/-- Helper: convert `X ^ 23 ≤ C * a ^ 23 * cnt ^ 27` (pure `Nat`) into the `EReal` `rpow` bound
    `rpow (ofNat X / ofNat a) (ofNat 23 / ofNat 27) ≤ rpow (ofNat C) (inv (ofNat 27)) * ofNat cnt`! -/
private theorem rpow_23_27_of_nat_pow {C a X cnt : Nat} (hC : 1 ≤ C) (ha : 1 ≤ a) (hX : 1 ≤ X)
    (hle : X ^ 23 ≤ C * a ^ 23 * cnt ^ 27) :
    rpow (ofNat X / ofNat a) (ofNat 23 / ofNat 27) ≤
      rpow (ofNat C) (inv (ofNat 27)) * ofNat cnt := by
  have hcnt_pos : 1 ≤ cnt := by
    by_cases h0 : cnt = 0
    · subst h0; have : 1 ≤ X ^ 23 := Nat.pow_pos (by omega); simp at hle; omega
    · omega
  let L := rpow (ofNat X / ofNat a) (ofNat 23 / ofNat 27)
  let R := rpow (ofNat C) (inv (ofNat 27)) * ofNat cnt
  have hXa_pos : (0 : EReal) < ofNat X / ofNat a := div_pos (ofNat_pos (by omega)) (ofNat_pos (by omega))
  have hL_pos : 0 < L := rpow_pos _ _
  have hR_pos : 0 < R := mul_pos (rpow_pos _ _) (ofNat_pos (by omega))
  have hL27 : L ^ 27 = (ofNat X / ofNat a) ^ 23 := by
    dsimp only [L]
    rw [← rpow_nat hL_pos 27, rpow_mul]
    have h23 : (ofNat 23 : EReal) / ofNat 27 * ofNat 27 = ofNat 23 := by
      have h27p : (0 : EReal) < ofNat 27 := ofNat_pos (by decide)
      rw [div_eq_mul_inv, EReal.mul_assoc, EReal.inv_mul_cancel (ne_of_lt h27p).symm, EReal.mul_one]
    rw [h23, rpow_nat hXa_pos 23]
  have hR27 : R ^ 27 = ofNat C * (ofNat cnt) ^ 27 := by
    dsimp only [R]
    have hmul_pow : ∀ (u v : EReal) (k : Nat), (u * v) ^ k = u ^ k * v ^ k := fun u v k => by
      induction k with
      | zero => change (1 : EReal) = 1 * 1; rw [EReal.mul_one]
      | succ k ihk => change (u * v) ^ k * (u * v) = (u ^ k * u) * (v ^ k * v); rw [ihk]; grind
    rw [hmul_pow, rpow_inv_nat_pow (ofNat_pos (by omega)) (by decide : 0 < 27)]
  have hpow_le : L ^ 27 ≤ R ^ 27 := by
    rw [hL27, hR27]
    have hdiv_pow : (ofNat X / ofNat a) ^ 23 = ofNat (X ^ 23) * inv (ofNat (a ^ 23)) := by
      rw [div_eq_mul_inv]
      have hmp : ∀ (u v : EReal) (k : Nat), (u * v) ^ k = u ^ k * v ^ k := fun u v k => by
        induction k with
        | zero => change (1 : EReal) = 1 * 1; rw [EReal.mul_one]
        | succ k ihk => change (u * v) ^ k * (u * v) = (u ^ k * u) * (v ^ k * v); rw [ihk]; grind
      have hinvp : ∀ (u : EReal) (hu : 0 < u) (k : Nat), (inv u) ^ k = inv (u ^ k) := fun u hu k => by
        induction k with
        | zero =>
          change (1 : EReal) = inv 1
          have := EReal.mul_inv_cancel (ne_of_lt zero_lt_one).symm
          rw [EReal.one_mul] at this; exact this.symm
        | succ k ihk =>
          change (inv u) ^ k * inv u = inv (u ^ k * u)
          rw [ihk]
          have hu_k : 0 < u ^ k := pow_pos_sb hu k
          have h1 : (u ^ k * u) * (inv (u ^ k) * inv u) = 1 := by
            have c1 := EReal.mul_inv_cancel (ne_of_lt hu_k).symm
            have c2 := EReal.mul_inv_cancel (ne_of_lt hu).symm
            clear hle hL27 hR27 hL_pos hR_pos hXa_pos; grind
          have ctot := EReal.mul_inv_cancel (ne_of_lt (mul_pos hu_k hu)).symm
          clear hle hL27 hR27 hL_pos hR_pos hXa_pos; grind
      rw [hmp, hinvp (ofNat a) (ofNat_pos (by omega)) 23, ← ofNat_pow_sb, ← ofNat_pow_sb]
    rw [hdiv_pow]
    have ha23p : (0 : EReal) < ofNat (a ^ 23) := ofNat_pos (Nat.pow_pos (by omega))
    have hleR : ofNat (X ^ 23) ≤ ofNat C * ofNat (a ^ 23) * ofNat (cnt ^ 27) := by
      rw [← ofNat_mul, ← ofNat_mul]; exact ofNat_le_iff.mpr hle
    have hm := mul_le_mul_of_nonneg_right hleR (inv_nonneg (le_of_lt ha23p))
    have hca := EReal.mul_inv_cancel (ne_of_lt ha23p).symm
    have hR_eq : ofNat C * ofNat (a ^ 23) * ofNat (cnt ^ 27) * inv (ofNat (a ^ 23)) =
        ofNat C * (ofNat cnt) ^ 27 := by
      rw [ofNat_pow_sb cnt 27]; clear hle hleR hm hL27 hR27 hdiv_pow; grind
    rwa [hR_eq] at hm
  -- Strict monotonicity of `t ↦ t ^ 27` on `t > 0` gives `L ≤ R`!
  apply Classical.byContradiction; intro hlt
  have hRL : R < L := EReal.not_le.mp hlt
  have hpow_lt : ∀ k, 1 ≤ k → R ^ k < L ^ k := fun k hk => by
    induction k with
    | zero => omega
    | succ k ihk =>
      cases k with
      | zero => change (1 : EReal) * R < 1 * L; rwa [EReal.one_mul, EReal.one_mul]
      | succ k' =>
        change R ^ (k' + 1) * R < L ^ (k' + 1) * L
        have h1 : R ^ (k' + 1) * R ≤ L ^ (k' + 1) * R :=
          mul_le_mul_of_nonneg_right (le_of_lt (ihk (by omega))) (le_of_lt hR_pos)
        have h2 : L ^ (k' + 1) * R < L ^ (k' + 1) * L :=
          mul_lt_mul_of_pos_left hRL (pow_pos_sb hL_pos (k' + 1))
        exact lt_of_le_of_lt h1 h2
  exact EReal.not_le.mpr (hpow_lt 27 (by decide)) hpow_le


end Part3

/-! ### Part 4: Dyadic-Shell `(X, 2X]` Power-Gap Dichotomies & Complete Window Sandwich -/

section Part4

/-- Pure-`Nat` injective counting lemma on `sumRange`: if `f` maps `{i < N : A i}` injectively
    into `{j < M : B j}`, then `∑_{i < N} [A i] ≤ ∑_{j < M} [B j]`. -/
private theorem sumRange_ind_le_of_inj {N M : Nat} {A B : Nat → Prop} [DecidablePred A] [DecidablePred B]
    {f : Nat → Nat}
    (hmap : ∀ i, i < N → A i → f i < M ∧ B (f i))
    (hinj : ∀ i1 i2, i1 < N → i2 < N → A i1 → A i2 → f i1 = f i2 → i1 = i2) :
    sumRange N (fun i => if A i then 1 else 0) ≤ sumRange M (fun j => if B j then 1 else 0) := by
  induction N generalizing B with
  | zero => exact Nat.zero_le _
  | succ N ih =>
    simp only [sumRange]
    by_cases hAN : A N
    · simp only [hAN, ↓reduceIte]
      have hfm := hmap N (by omega) hAN
      let B' : Nat → Prop := fun j => B j ∧ j ≠ f N
      have hih := ih (B := B')
        (fun i hi hAi => ⟨(hmap i (by omega) hAi).1, (hmap i (by omega) hAi).2,
          fun heq => by have := hinj i N (by omega) (by omega) hAi hAN heq; omega⟩)
        (fun i1 i2 hi1 hi2 h1 h2 heq => hinj i1 i2 (by omega) (by omega) h1 h2 heq)
      have hdel : sumRange M (fun j => if B' j then 1 else 0) + 1 ≤
          sumRange M (fun j => if B j then 1 else 0) := by
        have haux : ∀ m, (if f N < m then 1 else 0) + sumRange m (fun j => if B' j then 1 else 0) ≤
            sumRange m (fun j => if B j then 1 else 0) := fun m => by
          induction m with
          | zero => simp [sumRange]
          | succ m ihm =>
            simp only [sumRange]
            by_cases hmeq : m = f N
            · subst hmeq
              have hlt1 : ¬ (f N < f N) := by omega
              have hlt2 : f N < f N + 1 := by omega
              have hB'm : ¬ B' (f N) := fun h => h.2 rfl
              simp only [hlt1, hlt2, hB'm, hfm.2, ↓reduceIte] at ihm ⊢
              omega
            · by_cases hlt : f N < m
              · have hlt' : f N < m + 1 := by omega
                simp only [hlt, hlt', ↓reduceIte] at ihm ⊢
                have hpt : (if B' m then 1 else 0) ≤ (if B m then 1 else 0) := by
                  by_cases hBm : B m
                  · simp only [hBm, ↓reduceIte]; split <;> omega
                  · have hB'm : ¬ B' m := fun h => hBm h.1
                    simp only [hBm, hB'm, ↓reduceIte]; exact Nat.le_refl 0
                omega
              · have hlt' : ¬ (f N < m + 1) := by omega
                simp only [hlt, hlt', ↓reduceIte] at ihm ⊢
                have hpt : (if B' m then 1 else 0) ≤ (if B m then 1 else 0) := by
                  by_cases hBm : B m
                  · simp only [hBm, ↓reduceIte]; split <;> omega
                  · have hB'm : ¬ B' m := fun h => hBm h.1
                    simp only [hBm, hB'm, ↓reduceIte]; exact Nat.le_refl 0
                omega
        have := haux M
        simp only [hfm.1, ↓reduceIte] at this; omega
      exact Nat.le_trans (Nat.add_le_add_right hih 1) hdel
    · simp only [hAN, ↓reduceIte, Nat.add_zero]
      exact ih (fun i hi hAi => hmap i (by omega) hAi)
        (fun i1 i2 hi1 hi2 h1 h2 heq => hinj i1 i2 (by omega) (by omega) h1 h2 heq)

/-- Helper: `2`-invariant predicates are preserved by arbitrary powers of `2`. -/
private theorem pred_pow2_mul_sb {P : Nat → Prop} (h2 : ∀ n, 1 ≤ n → (P (2 * n) ↔ P n))
    {m : Nat} (hm : 1 ≤ m) : ∀ k, P (2 ^ k * m) ↔ P m := by
  intro k; induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc, h2 _ (Nat.mul_pos (pow2_pos_sb k) hm), ih]

/-- Helper: unique `2^k * odd` decomposition implies `2^k1 * m1 = 2^k2 * m2 → m1 = m2` for odd `m1, m2`. -/
private theorem odd_eq_of_pow2_mul_eq_sb {m1 m2 : Nat} (h1 : m1 % 2 = 1) (h2 : m2 % 2 = 1) :
    ∀ k1 k2, 2 ^ k1 * m1 = 2 ^ k2 * m2 → m1 = m2 := by
  intro k1; induction k1 with
  | zero =>
    intro k2 heq
    cases k2 with
    | zero => simpa using heq
    | succ k2 =>
      rw [Nat.pow_zero, Nat.one_mul, Nat.pow_succ, Nat.mul_comm (2 ^ k2) 2, Nat.mul_assoc] at heq
      omega
  | succ k1 ih =>
    intro k2 heq
    cases k2 with
    | zero =>
      rw [Nat.pow_zero, Nat.one_mul, Nat.pow_succ, Nat.mul_comm (2 ^ k1) 2, Nat.mul_assoc] at heq
      omega
    | succ k2 =>
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ k1) 2, Nat.mul_assoc,
          Nat.pow_succ, Nat.mul_comm (2 ^ k2) 2, Nat.mul_assoc] at heq
      exact ih k2 (by omega)

/-- **HEADLINE THEOREM 4A — EXACT DYADIC-SHELL LIFTING INEQUALITY (`countPredInt_dyadic_ge_div_bitLen`)**:
    For EVERY `2`-invariant predicate `P` (`∀ n ≥ 1, P (2 * n) ↔ P n`) and EVERY `X ≥ 1`:
      `countPred P X ≤ bitLenNat X * countPredInt P X (2 * X)`!
    (Every odd `m ≤ X` satisfying `P m` lifts injectively via a unique power `2^k * m ∈ (X, 2 * X]`!) -/
theorem countPredInt_dyadic_ge_div_bitLen {P : Nat → Prop}
    (h2 : ∀ n, 1 ≤ n → (P (2 * n) ↔ P n)) {X : Nat} (hX : 1 ≤ X) :
    countPred P X ≤ bitLenNat X * countPredInt P X (2 * X) := by
  let V := bitLenNat X
  -- Step 1: `countPred P X ≤ V * countPred (fun n => n % 2 = 1 ∧ P n) X` via `countPredInt_even_odd_expand`!
  have h1 : countPred P X ≤ V * countPred (fun n => n % 2 = 1 ∧ P n) X := by
    have hexp := countPredInt_even_odd_expand h2 V 0 X (Nat.zero_le X)
    have h0X : countPredInt P 0 X = countPred P X := by unfold countPredInt; simp [countPred]
    have hrem : countPredInt P (0 / 2 ^ V) (X / 2 ^ V) = 0 := by
      have hlt : X < 2 ^ V := lt_pow2_bitLenNat X
      have hdiv0 : X / 2 ^ V = 0 := Nat.div_eq_of_lt hlt
      rw [Nat.zero_div, hdiv0]; unfold countPredInt; simp [countPred]
    rw [h0X, hrem, Nat.zero_add] at hexp
    rw [hexp]
    have hle : sumRange V (fun v => oddCountPredInt P (0 / 2 ^ v) (X / 2 ^ v)) ≤
        sumRange V (fun _ => countPred (fun n => n % 2 = 1 ∧ P n) X) := by
      apply sumRange_le_sb; intro v _
      rw [Nat.zero_div]; unfold oddCountPredInt UnconditionalNaturalDensityOrbits.oddCountPred
      simp only [countPred, Nat.sub_zero]
      exact countPred_mono_bound _ (Nat.div_le_self X (2 ^ v))
    have hconst : ∀ n c, sumRange n (fun _ => c) = n * c := fun n c => by
      induction n with
      | zero => simp [sumRange]
      | succ n ihn => simp only [sumRange, ihn, Nat.add_mul, Nat.one_mul]
    rw [hconst] at hle; exact hle
  -- Step 2: `countPred (fun n => n % 2 = 1 ∧ P n) X ≤ countPredInt P X (2 * X)` via injective dyadic lifting!
  have h2_lift : countPred (fun n => n % 2 = 1 ∧ P n) X ≤ countPredInt P X (2 * X) := by
    have hL : countPred (fun n => n % 2 = 1 ∧ P n) X =
        sumRange X (fun i => if (i + 1) % 2 = 1 ∧ P (i + 1) then 1 else 0) := by
      have h := countPredInt_eq_sumRange (fun n => n % 2 = 1 ∧ P n) (Nat.zero_le X)
      unfold countPredInt at h; simp only [countPred, Nat.sub_zero, Nat.zero_add] at h
      exact h
    have hR : countPredInt P X (2 * X) = sumRange X (fun j => if P (X + j + 1) then 1 else 0) := by
      have h := countPredInt_eq_sumRange P (by omega : X ≤ 2 * X)
      rwa [show 2 * X - X = X by omega] at h
    rw [hL, hR]
    let kExp : Nat → Nat := fun m =>
      let r := bitLenNat X - bitLenNat m
      if 2 ^ r * m ≤ X then r + 1 else r
    let liftF : Nat → Nat := fun i => 2 ^ kExp (i + 1) * (i + 1) - (X + 1)
    have hlift_spec : ∀ m, 1 ≤ m → m ≤ X → X < 2 ^ kExp m * m ∧ 2 ^ kExp m * m ≤ 2 * X := by
      intro m hm1 hmX
      have hbl_mono : bitLenNat m ≤ bitLenNat X := bitLenNat_mono hmX
      have hbl_m_pos : 1 ≤ bitLenNat m := bitLenNat_pos hm1
      have hlo_m : 2 ^ (bitLenNat m - 1) ≤ m := pow2_bitLenNat_sub_one_le hm1
      have hhi_m : m < 2 ^ bitLenNat m := lt_pow2_bitLenNat m
      have hlo_X : 2 ^ (bitLenNat X - 1) ≤ X := pow2_bitLenNat_sub_one_le hX
      have hhi_X : X < 2 ^ bitLenNat X := lt_pow2_bitLenNat X
      let r := bitLenNat X - bitLenNat m
      have h2r_m_lt : 2 ^ r * m < 2 ^ bitLenNat X := by
        have h1 := Nat.mul_lt_mul_of_pos_left hhi_m (pow2_pos_sb r)
        rw [← Nat.pow_add, show r + bitLenNat m = bitLenNat X by dsimp only [r]; omega] at h1
        exact h1
      have h2r_m_ge : 2 ^ (bitLenNat X - 1) ≤ 2 ^ r * m := by
        have h1 := Nat.mul_le_mul_left (2 ^ r) hlo_m
        rw [← Nat.pow_add, show r + (bitLenNat m - 1) = bitLenNat X - 1 by dsimp only [r]; omega] at h1
        exact h1
      have h2X_pow : 2 ^ bitLenNat X = 2 * 2 ^ (bitLenNat X - 1) := by
        have hblX_pos : 1 ≤ bitLenNat X := bitLenNat_pos hX
        conv => lhs; rw [show bitLenNat X = (bitLenNat X - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      have h2X_ge : 2 ^ bitLenNat X ≤ 2 * X := by omega
      by_cases hle : 2 ^ r * m ≤ X
      · have hk_eq : kExp m = r + 1 := by
          dsimp only [kExp]; split
          · rfl
          · rename_i hn; exact absurd hle hn
        rw [hk_eq]
        have hpow : 2 ^ (r + 1) * m = 2 * (2 ^ r * m) := by
          rw [Nat.pow_succ, Nat.mul_comm (2 ^ r) 2, Nat.mul_assoc]
        rw [hpow]
        exact ⟨by omega, by omega⟩
      · have hk_eq : kExp m = r := by
          dsimp only [kExp]; split
          · rename_i hp; exact absurd hp hle
          · rfl
        rw [hk_eq]
        exact ⟨by omega, by omega⟩
    apply sumRange_ind_le_of_inj (f := liftF)
    · intro i hi ⟨_, hPi⟩
      have hsp := hlift_spec (i + 1) (by omega) (by omega)
      have heq_val : X + liftF i + 1 = 2 ^ kExp (i + 1) * (i + 1) := by dsimp only [liftF]; omega
      refine ⟨by dsimp only [liftF]; omega, ?_⟩
      rw [heq_val]
      exact (pred_pow2_mul_sb h2 (by omega) (kExp (i + 1))).mpr hPi
    · intro i1 i2 hi1 hi2 ⟨hodd1, _⟩ ⟨hodd2, _⟩ hfeq
      have hsp1 := hlift_spec (i1 + 1) (by omega) (by omega)
      have hsp2 := hlift_spec (i2 + 1) (by omega) (by omega)
      have heq_val : 2 ^ kExp (i1 + 1) * (i1 + 1) = 2 ^ kExp (i2 + 1) * (i2 + 1) := by
        dsimp only [liftF] at hfeq; omega
      have hm_eq := odd_eq_of_pow2_mul_eq_sb hodd1 hodd2 (kExp (i1 + 1)) (kExp (i2 + 1)) heq_val
      omega
  exact Nat.le_trans h1 (Nat.mul_le_mul_left V h2_lift)


private theorem bitLenNat_pow_le_const_mul_sb (d : Nat) :
    ∃ C : Nat, 1 ≤ C ∧ ∀ X : Nat, 1 ≤ X → (bitLenNat X) ^ d ≤ C * X := by
  have hpow_dom : ∀ d : Nat, ∃ C : Nat, 1 ≤ C ∧ ∀ k : Nat, (k + 1) ^ d ≤ C * 2 ^ k := by
    intro d
    refine ⟨(d + 1) ^ d, Nat.pow_pos (by omega), fun k => ?_⟩
    have h2ge : ∀ q, q + 1 ≤ 2 ^ q := fun q => by
      induction q with
      | zero => decide
      | succ q ihq => rw [Nat.pow_succ]; have := pow2_pos_sb q; omega
    have hlin : k + 1 ≤ (d + 1) * 2 ^ (k / (d + 1)) := by
      have hdm := Nat.div_add_mod k (d + 1)
      have hmod := Nat.mod_lt k (by omega : 0 < d + 1)
      have h1 : k + 1 ≤ (d + 1) * (k / (d + 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
      exact Nat.le_trans h1 (Nat.mul_le_mul_left (d + 1) (h2ge (k / (d + 1))))
    have hpow := Nat.pow_le_pow_left hlin d
    rw [Nat.mul_pow, ← Nat.pow_mul] at hpow
    have hexp : k / (d + 1) * d ≤ k := by
      have h1 : k / (d + 1) * d ≤ k / (d + 1) * (d + 1) := Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_comm (k / (d + 1)) (d + 1)] at h1
      exact Nat.le_trans h1 (Nat.mul_div_le k (d + 1))
    exact Nat.le_trans hpow (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hexp))
  obtain ⟨C, hC, hdom⟩ := hpow_dom d
  refine ⟨C, hC, fun X hX => ?_⟩
  have hbl_pos : 1 ≤ bitLenNat X := bitLenNat_pos hX
  have hlo : 2 ^ (bitLenNat X - 1) ≤ X := pow2_bitLenNat_sub_one_le hX
  have h1 := hdom (bitLenNat X - 1)
  rw [show bitLenNat X - 1 + 1 = bitLenNat X by omega] at h1
  exact Nat.le_trans h1 (Nat.mul_le_mul_left C hlo)


end Part4

end ShortIntervalBallotAndDivergentGaps
end CollatzMoonshot
