import CollatzMoonshot.AdelicSyracuseMixingAndL32Bridge
import CollatzMoonshot.ArbitraryCycleAndSpectralDichotomy
import CollatzMoonshot.Basic
import CollatzMoonshot.DensityZero
import CollatzMoonshot.DeterministicSyracuseEquidistribution
import CollatzMoonshot.ElemReal
import CollatzMoonshot.ElemTrig
import CollatzMoonshot.FixedShiftSyracuseShell
import CollatzMoonshot.FixedShiftTotalVariation
import CollatzMoonshot.KrasikovLagarias
import CollatzMoonshot.LogDensityTransport
import CollatzMoonshot.SubpolyDensityAndPhaseTransition
import CollatzMoonshot.SuperpolySyracuseFourier
import CollatzMoonshot.Syracuse
import CollatzMoonshot.UnconditionalAlmostBoundedOrbits

/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

Module: CollatzMoonshot.UnconditionalNaturalDensityOrbits
Pure core Lean 4 (zero Mathlib, zero sorry, zero native_decide, zero custom axioms,
zero set_option overrides).

**UNCONDITIONAL NATURAL DENSITY ONE FOR ALMOST-BOUNDED COLLATZ ORBITS
AND UNIVERSAL LOGARITHMIC-TO-NATURAL DENSITY TAUBERIAN THEOREM FOR COLLATZ-INVARIANT SETS**

Combines our unconditional uniform fixed-shift 3-adic total-variation mixing
(`CollatzMoonshot.FixedShiftTotalVariation`) with our unconditional almost-bounded
logarithmic-density theorem (`CollatzMoonshot.UnconditionalAlmostBoundedOrbits`) via a
100% original **Short-Scale Syracuse Pushforward + Binary-String Renewal + Dyadic Fubini**
bridge to solve Terence Tao's 2019 natural-density open problem completely unconditionally:

## Headline Unconditional Theorems
1. **Pure-`Nat` Binary-String Renewal Bound (`negBin_log_curve_sum_le`)**:
   For EVERY `X ≥ 1`, `j, δ, M_lim, R_lim : Nat` (`δ ≤ 1`):
     `∑_{m = 1}^{M_lim} ∑_{r < R_lim} 1_{r + j = bitLenNat(3^m X) - 1 + δ} * negBinWeight m r ≤ 60`.
2. **Deterministic Syracuse Natural-Density Pushforward Bound (`odd_nat_density_le_log_density_of_S_inv`)**:
   There exists a universal constant `C_tv > 0` such that for EVERY forward-`S`-invariant
   predicate `P : Nat → Prop`, EVERY `M ≥ 1`, and EVERY `X ≥ 2 ^ (6 * M + 18)`:
     `oddCountPred P X / X ≤ 18*(3125/3456)^(M/3) + 2*2^(-M/2) + 4*C_tv/M + 10000*3^M * logNum P (bitLenNat X + 2) / ((bitLenNat X + 2) * 2^(bitLenNat X + 2))`.
3. **Universal Collatz Log-to-Natural Density Tauberian Theorem
   (`logDensityZero_implies_natDensityZero_of_collatz_inv`)**:
   For EVERY predicate `P : Nat → Prop` with `∀ n ≥ 1, P (2 * n) ↔ P n` and
   `∀ n ≥ 1, n % 2 = 1 → P n → P (S n)`:
     `HasLogDensityZero P → HasNatDensityZero P`!
   (In particular, `HasLogDensityZero (fun n => 1 ≤ n ∧ ¬ ReachesOne n) ↔ HasNatDensityZero (fun n => 1 ≤ n ∧ ¬ ReachesOne n)`
   and `HasLogDensityZero (fun n => 1 ≤ n ∧ DivergesToInf n) ↔ HasNatDensityZero (fun n => 1 ≤ n ∧ DivergesToInf n)`!)
4. **Unconditional Uniform Natural-Density Orbit-Minimum Tail
   (`collatz_uniform_nat_bounded_orbit_min_tail_unconditional : UniformNatBoundedOrbitMinTail`)**.
5. **UNCONDITIONAL NATURAL DENSITY ONE FOR ALMOST-BOUNDED COLLATZ ORBITS
   (`collatz_almost_bounded_natural_density_unconditional`,
    `std_collatz_almost_bounded_natural_density_unconditional`)**:
   For EVERY unbounded function `f : Nat → Nat` (`∀ B, ∃ N0, ∀ n ≥ N0, B ≤ f n`),
   the set of positive integers whose accelerated `T`-orbit (and standard `collatz`-orbit)
   never drops below `f n` has **ASYMPTOTIC NATURAL DENSITY ZERO**!
-/


namespace CollatzMoonshot
namespace UnconditionalNaturalDensityOrbits

open EReal
open SyracuseEntropy
open FixedShiftSyracuseShell
open DeterministicSyracuseEquidistribution
open SuperpolySyracuseFourier
open AdelicSyracuseMixing
open UnconditionalAlmostBoundedOrbits
open FixedShiftTotalVariation
open Classical

/-! ### Part 0: Elementary `Nat` and `EReal` Helpers -/

private theorem pow2_pos_undo (n : Nat) : 0 < 2 ^ n := Nat.pow_pos (by decide : 0 < 2)
private theorem pow3_pos_undo (n : Nat) : 0 < 3 ^ n := Nat.pow_pos (by decide : 0 < 3)

private theorem sumRange_congr_undo {N : Nat} {f g : Nat → Nat} (h : ∀ i, i < N → f i = g i) :
    sumRange N f = sumRange N g := by
  induction N with
  | zero => rfl
  | succ N ih => simp only [sumRange, ih (fun i hi => h i (by omega)), h N (by omega)]

private theorem sumRange_le_undo {N : Nat} {f g : Nat → Nat} (h : ∀ i, i < N → f i ≤ g i) :
    sumRange N f ≤ sumRange N g := by
  induction N with
  | zero => exact Nat.le_refl 0
  | succ N ih => simp only [sumRange]; exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h N (by omega))

private theorem sumRange_add_undo (N : Nat) (f g : Nat → Nat) :
    sumRange N (fun i => f i + g i) = sumRange N f + sumRange N g := by
  induction N with
  | zero => rfl
  | succ N ih => simp only [sumRange, ih]; omega

private theorem sumRange_append_undo (a b : Nat) (f : Nat → Nat) :
    sumRange (a + b) f = sumRange a f + sumRange b (fun i => f (a + i)) := by
  induction b with
  | zero => simp [sumRange]
  | succ b ih => rw [← Nat.add_assoc, sumRange, ih, sumRange, Nat.add_assoc]

private theorem sumRange_const_undo (N c : Nat) : sumRange N (fun _ => c) = N * c := by
  induction N with
  | zero => simp [sumRange]
  | succ N ih => simp only [sumRange, ih, Nat.succ_mul]

private theorem sumRange_zero_undo (N : Nat) : sumRange N (fun _ => 0) = 0 := by
  rw [sumRange_const_undo, Nat.mul_zero]

private theorem sumRange_mul_left_undo (c N : Nat) (f : Nat → Nat) :
    sumRange N (fun i => c * f i) = c * sumRange N f := by
  induction N with
  | zero => simp [sumRange]
  | succ N ih => simp only [sumRange, ih, Nat.mul_add]

private theorem sumRange_mul_right_undo (N c : Nat) (f : Nat → Nat) :
    sumRange N (fun i => f i * c) = sumRange N f * c := by
  induction N with
  | zero => simp [sumRange]
  | succ N ih => simp only [sumRange, ih, Nat.add_mul]

private theorem sumRange_swap_undo (A B : Nat) (f : Nat → Nat → Nat) :
    sumRange A (fun i => sumRange B (fun j => f i j)) =
      sumRange B (fun j => sumRange A (fun i => f i j)) := by
  induction A with
  | zero => simp only [sumRange, sumRange_zero_undo]
  | succ A ih => simp only [sumRange, ih, sumRange_add_undo]

private theorem sumRange_mul_decomp_undo (K M : Nat) (f : Nat → Nat) :
    sumRange (K * M) f = sumRange M (fun a => sumRange K (fun t => f (a + t * M))) := by
  induction K with
  | zero =>
    rw [Nat.zero_mul, sumRange]
    exact ((sumRange_congr_undo (g := fun _ => 0) (fun _ _ => rfl)).trans (sumRange_zero_undo M)).symm
  | succ K ih =>
    rw [Nat.succ_mul, sumRange_append_undo, ih]
    have hstep : sumRange M (fun a => sumRange (K + 1) (fun t => f (a + t * M))) =
        sumRange M (fun a => sumRange K (fun t => f (a + t * M))) +
        sumRange M (fun a => f (a + K * M)) := by
      rw [← sumRange_add_undo]; exact sumRange_congr_undo fun _ _ => rfl
    rw [hstep]; congr 1
    exact sumRange_congr_undo fun _ _ => by rw [Nat.add_comm]

private theorem sumRange_ite_eq_undo (N a : Nat) (f : Nat → Nat) (ha : a < N) :
    sumRange N (fun i => if i = a then f i else 0) = f a := by
  induction N with
  | zero => omega
  | succ N ih =>
    simp only [sumRange]
    by_cases he : N = a
    · subst he
      have hz : sumRange N (fun i => if i = N then f i else 0) = 0 := by
        rw [sumRange_congr_undo (g := fun _ => 0) (fun i hi => by simp [show i ≠ N by omega]), sumRange_zero_undo]
      rw [hz, Nat.zero_add]; simp
    · simp only [he, ↓reduceIte, Nat.add_zero]
      exact ih (by omega)

private theorem sumRangeR_ofNat_undo (N : Nat) (f : Nat → Nat) :
    sumRangeR N (fun i => ofNat (f i)) = ofNat (sumRange N f) := by
  induction N with
  | zero => rw [sumRangeR_zero, sumRange, ofNat_zero]
  | succ N ih => rw [sumRangeR_succ, ih, sumRange, ofNat_add]

private theorem sumRangeR_append_undo (a b : Nat) (f : Nat → EReal) :
    sumRangeR (a + b) f = sumRangeR a f + sumRangeR b (fun i => f (a + i)) := by
  induction b with
  | zero => rw [Nat.add_zero, sumRangeR_zero, EReal.add_zero]
  | succ b ih => rw [← Nat.add_assoc, sumRangeR_succ, sumRangeR_succ, ih, EReal.add_assoc]

private theorem ofNat_pow_undo (a n : Nat) : ofNat (a ^ n) = (ofNat a) ^ n := by
  induction n with
  | zero => rw [Nat.pow_zero, ofNat_one]; rfl
  | succ n ih => rw [Nat.pow_succ, ofNat_mul, ih]; rfl

private theorem pow_nonneg_undo {x : EReal} (hx : 0 ≤ x) (n : Nat) : 0 ≤ x ^ n := by
  induction n with
  | zero => exact le_of_lt zero_lt_one
  | succ n ih => exact mul_nonneg ih hx

private theorem pow_mono_undo {x y : EReal} (hx : 0 ≤ x) (hxy : x ≤ y) (n : Nat) : x ^ n ≤ y ^ n := by
  induction n with
  | zero => exact le_refl 1
  | succ n ih => exact mul_le_mul ih hxy hx (pow_nonneg_undo (le_trans hx hxy) n)

private theorem pow_add_undo (x : EReal) (a b : Nat) : x ^ (a + b) = x ^ a * x ^ b := by
  induction b with
  | zero => rw [Nat.add_zero]; change x ^ a = x ^ a * 1; rw [EReal.mul_one]
  | succ b ih => rw [← Nat.add_assoc]; change x ^ (a + b) * x = x ^ a * (x ^ b * x); rw [ih, EReal.mul_assoc]

private theorem pow_mul_undo (x : EReal) (a b : Nat) : x ^ (a * b) = (x ^ a) ^ b := by
  induction b with
  | zero => rw [Nat.mul_zero]; rfl
  | succ b ih => rw [Nat.mul_succ, pow_add_undo, ih]; rfl

private theorem geom_sum_le_undo {q : EReal} (hq0 : 0 ≤ q) (hq1 : q < 1) (N : Nat) :
    sumRangeR N (fun k => q ^ k) ≤ inv (1 - q) := by
  have h1q_pos : 0 < 1 - q := by grind
  have hc := mul_inv_cancel (ne_of_lt h1q_pos).symm
  have htele : (1 - q) * sumRangeR N (fun k => q ^ k) = 1 - q ^ N := by
    induction N with
    | zero => rw [sumRangeR_zero, EReal.mul_zero]; change (0 : EReal) = 1 - 1; grind
    | succ N ih =>
      rw [sumRangeR_succ, EReal.mul_add, ih]
      change (1 - q ^ N) + (1 - q) * q ^ N = 1 - q ^ N * q
      grind
  have h1le : (1 - q) * sumRangeR N (fun k => q ^ k) ≤ 1 := by
    rw [htele]; have hnn := pow_nonneg_undo hq0 N; grind
  have hm := mul_le_mul_of_nonneg_right h1le (inv_nonneg (le_of_lt h1q_pos))
  grind

private theorem add_nonneg_undo {a b : EReal} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by grind

private theorem countPred_eq_sumRange_undo (P : Nat → Prop) (Y : Nat) :
    countPred P Y = sumRange Y (fun i => if P (i + 1) then 1 else 0) := by
  induction Y with
  | zero => rfl
  | succ Y ih => simp only [countPred, sumRange, ih]

/-- Exact finite-injection counting lemma: if `f : Nat → Nat` maps `{i < A : P i}` injectively
    into `{y < B : Q y}`, then `∑_{i < A} 1_{P i} ≤ ∑_{y < B} 1_{Q y}`! -/
private theorem sumRange_le_of_inj_undo {A B : Nat} {P Q : Nat → Prop} {f : Nat → Nat}
    (hmap : ∀ i, i < A → P i → f i < B ∧ Q (f i))
    (hinj : ∀ i j, i < A → j < A → P i → P j → f i = f j → i = j) :
    sumRange A (fun i => if P i then 1 else 0) ≤ sumRange B (fun y => if Q y then 1 else 0) := by
  have hrow : ∀ i, i < A →
      (if P i then 1 else 0) = sumRange B (fun y => if P i ∧ f i = y then 1 else 0) := by
    intro i hi
    by_cases hpi : P i
    · rw [ite_eq_left hpi]
      have hfB := (hmap i hi hpi).1
      have hcon : sumRange B (fun y => if P i ∧ f i = y then 1 else 0) =
          sumRange B (fun y => if y = f i then 1 else 0) :=
        sumRange_congr_undo fun y _ => by
          by_cases he : y = f i
          · rw [ite_eq_left ⟨hpi, he.symm⟩, ite_eq_left he]
          · rw [ite_eq_right (fun hc => he hc.2.symm), ite_eq_right he]
      rw [hcon, sumRange_ite_eq_undo B (f i) (fun _ => 1) hfB]
    · rw [ite_eq_right hpi]
      symm
      rw [sumRange_congr_undo (g := fun _ => 0) (fun y _ => ite_eq_right (fun h => hpi h.1)),
          sumRange_zero_undo]
  rw [sumRange_congr_undo hrow, sumRange_swap_undo]
  apply sumRange_le_undo; intro y hy
  by_cases hqy : Q y
  · rw [ite_eq_left hqy]
    by_cases hex : ∃ i0, i0 < A ∧ P i0 ∧ f i0 = y
    · obtain ⟨i0, hi0, hpi0, hfi0⟩ := hex
      have hcon : sumRange A (fun i => if P i ∧ f i = y then 1 else 0) =
          sumRange A (fun i => if i = i0 then 1 else 0) :=
        sumRange_congr_undo fun i hi => by
          by_cases he : i = i0
          · subst he; rw [ite_eq_left ⟨hpi0, hfi0⟩, ite_eq_left rfl]
          · rw [ite_eq_right (fun hc => he (hinj i i0 hi hi0 hc.1 hpi0 (hc.2.trans hfi0.symm))), ite_eq_right he]
      rw [hcon, sumRange_ite_eq_undo A i0 (fun _ => 1) hi0]; exact Nat.le_refl 1
    · have hz : sumRange A (fun i => if P i ∧ f i = y then 1 else 0) = 0 := by
        rw [sumRange_congr_undo (g := fun _ => 0) (fun i hi => ite_eq_right (fun h => hex ⟨i, hi, h⟩)),
            sumRange_zero_undo]
      rw [hz]; exact Nat.zero_le 1
  · rw [ite_eq_right hqy]
    have hz : sumRange A (fun i => if P i ∧ f i = y then 1 else 0) = 0 := by
      rw [sumRange_congr_undo (g := fun _ => 0) (fun i hi =>
        ite_eq_right (fun (h : P i ∧ f i = y) => hqy (h.2 ▸ (hmap i hi h.1).2))), sumRange_zero_undo]
    rw [hz]; exact Nat.le_refl 0

/-! ### Part 1: Pure-`Nat` Binary-String Renewal Lemma (`negBin_log_curve_sum_le`) -/

/-- Exact 1-based bit position (LSB-first) of the `m`-th `1`-bit among the lowest `N` bits of `x`,
    returning `0` if `m = 0` or if the lowest `N` bits contain fewer than `m` ones. -/
def nthOnePos : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | _, 0, _ => 0
  | N + 1, m + 1, x =>
      if x % 2 = 1 then
        if m = 0 then 1
        else
          let sub := nthOnePos N m (x / 2)
          if sub = 0 then 0 else sub + 1
      else
        let sub := nthOnePos N (m + 1) (x / 2)
        if sub = 0 then 0 else sub + 1

private theorem nthOnePos_succ_succ (N m x : Nat) :
    nthOnePos (N + 1) (m + 1) x =
      if x % 2 = 1 then
        if m = 0 then 1
        else if nthOnePos N m (x / 2) = 0 then 0 else nthOnePos N m (x / 2) + 1
      else
        if nthOnePos N (m + 1) (x / 2) = 0 then 0 else nthOnePos N (m + 1) (x / 2) + 1 := rfl

private theorem nthOnePos_le (N m x : Nat) : nthOnePos N m x ≤ N := by
  induction N generalizing m x with
  | zero => exact Nat.le_refl 0
  | succ N ih =>
    cases m with
    | zero => exact Nat.zero_le _
    | succ m =>
      rw [nthOnePos_succ_succ]
      by_cases hx : x % 2 = 1
      · rw [ite_eq_left hx]
        by_cases hm : m = 0
        · rw [ite_eq_left hm]; omega
        · rw [ite_eq_right hm]; have h := ih m (x / 2); split <;> omega
      · rw [ite_eq_right hx]; have h := ih (m + 1) (x / 2); split <;> omega

/-- Exact prefix locality: `nthOnePos N m x = r` (with `1 ≤ r ≤ K ≤ N`) depends ONLY on `x % 2 ^ K`! -/
private theorem nthOnePos_eq_iff_mod_pow2 :
    ∀ (K N m r x : Nat), 1 ≤ r → r ≤ K → K ≤ N →
      (nthOnePos N m x = r ↔ nthOnePos K m (x % 2 ^ K) = r) := by
  intro K
  induction K with
  | zero => intro N m r x hr1 hrK; omega
  | succ K ih =>
    intro N m r x hr1 hrK hKN
    cases N with
    | zero => omega
    | succ N =>
      cases m with
      | zero => exact Iff.rfl
      | succ m =>
        have hmod2 : (x % 2 ^ (K + 1)) % 2 = x % 2 := by
          have hd : 2 ∣ 2 ^ (K + 1) := ⟨2 ^ K, by rw [Nat.pow_succ, Nat.mul_comm]⟩
          exact Nat.mod_mod_of_dvd x hd
        have hdiv2 : (x % 2 ^ (K + 1)) / 2 = (x / 2) % 2 ^ K := by
          rw [Nat.pow_succ, Nat.mul_comm (2 ^ K) 2]
          have h1 := Nat.div_add_mod x (2 * 2 ^ K)
          have h2 := Nat.div_add_mod (x / 2) (2 ^ K)
          have h3 := Nat.div_add_mod x 2
          have hlt1 : x % (2 * 2 ^ K) < 2 * 2 ^ K := Nat.mod_lt x (Nat.mul_pos (by decide) (pow2_pos_undo K))
          have hlt2 : (x / 2) % 2 ^ K < 2 ^ K := Nat.mod_lt _ (pow2_pos_undo K)
          have hlt3 : x % 2 < 2 := Nat.mod_lt x (by decide)
          have hdiv_eq : x / (2 * 2 ^ K) = (x / 2) / 2 ^ K := by rw [Nat.div_div_eq_div_mul]
          rw [hdiv_eq] at h1
          have hmul : 2 * (2 ^ K * ((x / 2) / 2 ^ K) + (x / 2) % 2 ^ K) = 2 * (x / 2) := congrArg (2 * ·) h2
          rw [Nat.mul_add, ← Nat.mul_assoc] at hmul
          omega
        rw [nthOnePos_succ_succ, nthOnePos_succ_succ, hmod2, hdiv2]
        by_cases hx : x % 2 = 1
        · rw [ite_eq_left hx, ite_eq_left hx]
          by_cases hm : m = 0
          · rw [ite_eq_left hm, ite_eq_left hm]
          · rw [ite_eq_right hm, ite_eq_right hm]
            cases r with
            | zero => omega
            | succ r' =>
              cases r' with
              | zero => constructor <;> (intro h; split at h <;> omega)
              | succ r'' =>
                have hiff := ih N m (r'' + 1) (x / 2) (by omega) (by omega) (by omega)
                constructor
                · intro h
                  have hs1 : nthOnePos N m (x / 2) = r'' + 1 := by split at h <;> omega
                  have hs2 : nthOnePos K m ((x / 2) % 2 ^ K) = r'' + 1 := hiff.mp hs1
                  rw [hs2]; simp
                · intro h
                  have hs2 : nthOnePos K m ((x / 2) % 2 ^ K) = r'' + 1 := by split at h <;> omega
                  have hs1 : nthOnePos N m (x / 2) = r'' + 1 := hiff.mpr hs2
                  rw [hs1]; simp
        · rw [ite_eq_right hx, ite_eq_right hx]
          cases r with
          | zero => omega
          | succ r' =>
            cases r' with
            | zero => constructor <;> (intro h; split at h <;> omega)
            | succ r'' =>
              have hiff := ih N (m + 1) (r'' + 1) (x / 2) (by omega) (by omega) (by omega)
              constructor
              · intro h
                have hs1 : nthOnePos N (m + 1) (x / 2) = r'' + 1 := by split at h <;> omega
                have hs2 : nthOnePos K (m + 1) ((x / 2) % 2 ^ K) = r'' + 1 := hiff.mp hs1
                rw [hs2]; simp
              · intro h
                have hs2 : nthOnePos K (m + 1) ((x / 2) % 2 ^ K) = r'' + 1 := by split at h <;> omega
                have hs1 : nthOnePos N (m + 1) (x / 2) = r'' + 1 := hiff.mpr hs2
                rw [hs1]; simp

/-- Exact renewal shift property: if the `m0`-th `1`-bit of `x` is at position `r0`,
    then for every `k ≥ 1` and `r' ≥ 1`, the `(m0 + k)`-th `1`-bit of `x` is at `r0 + r'`
    iff the `k`-th `1`-bit of `x / 2 ^ r0` is at `r'`! -/
private theorem nthOnePos_add_iff_div_pow2 :
    ∀ (r0 N m0 k r' x : Nat), 1 ≤ m0 → 1 ≤ k → 1 ≤ r0 → 1 ≤ r' → r0 + r' ≤ N →
      nthOnePos N m0 x = r0 →
      (nthOnePos N (m0 + k) x = r0 + r' ↔ nthOnePos (N - r0) k (x / 2 ^ r0) = r') := by
  intro r0
  induction r0 with
  | zero => intro N m0 k r' x _ _ hr0; omega
  | succ r0 ih =>
    intro N m0 k r' x hm0 hk _ hr' hle hhit
    cases N with
    | zero => omega
    | succ N =>
      cases m0 with
      | zero => omega
      | succ m0' =>
        have hdiv_step : x / 2 ^ (r0 + 1) = (x / 2) / 2 ^ r0 := by
          rw [Nat.pow_succ, Nat.mul_comm (2 ^ r0) 2, Nat.div_div_eq_div_mul]
        rw [hdiv_step, show N + 1 - (r0 + 1) = N - r0 by omega]
        cases r0 with
        | zero =>
          have hx1 : x % 2 = 1 := by
            rw [nthOnePos_succ_succ] at hhit
            by_cases hx : x % 2 = 1
            · exact hx
            · rw [ite_eq_right hx] at hhit; split at hhit <;> omega
          have hm00 : m0' = 0 := by
            rw [nthOnePos_succ_succ, ite_eq_left hx1] at hhit
            by_cases hm : m0' = 0
            · exact hm
            · rw [ite_eq_right hm] at hhit; split at hhit <;> omega
          subst hm00
          rw [Nat.pow_zero, Nat.div_one, Nat.sub_zero]
          have hrew : nthOnePos (N + 1) (1 + k) x =
              if nthOnePos N k (x / 2) = 0 then 0 else nthOnePos N k (x / 2) + 1 := by
            rw [show 1 + k = k + 1 by omega, nthOnePos_succ_succ, ite_eq_left hx1, ite_eq_right (by omega)]
          rw [hrew]
          constructor
          · intro h; split at h <;> omega
          · intro h; rw [h, ite_eq_right (by omega)]; omega
        | succ r0' =>
          by_cases hx : x % 2 = 1
          · have hm0'_pos : 1 ≤ m0' := by
              rw [nthOnePos_succ_succ, ite_eq_left hx] at hhit
              by_cases hm : m0' = 0
              · rw [ite_eq_left hm] at hhit; omega
              · omega
            have hsub0 : nthOnePos N m0' (x / 2) = r0' + 1 := by
              rw [nthOnePos_succ_succ, ite_eq_left hx, ite_eq_right (by omega)] at hhit
              split at hhit <;> omega
            have hstep_sum : nthOnePos (N + 1) (m0' + 1 + k) x =
                if nthOnePos N (m0' + k) (x / 2) = 0 then 0 else nthOnePos N (m0' + k) (x / 2) + 1 := by
              rw [show m0' + 1 + k = (m0' + k) + 1 by omega, nthOnePos_succ_succ, ite_eq_left hx, ite_eq_right (by omega)]
            rw [hstep_sum]
            have hih := ih N m0' k r' (x / 2) hm0'_pos hk (by omega) hr' (by omega) hsub0
            rw [← hih]
            constructor
            · intro h; split at h <;> omega
            · intro h; rw [h, ite_eq_right (by omega)]; omega
          · have hsub0 : nthOnePos N (m0' + 1) (x / 2) = r0' + 1 := by
              rw [nthOnePos_succ_succ, ite_eq_right hx] at hhit
              split at hhit <;> omega
            have hstep_sum : nthOnePos (N + 1) (m0' + 1 + k) x =
                if nthOnePos N (m0' + 1 + k) (x / 2) = 0 then 0 else nthOnePos N (m0' + 1 + k) (x / 2) + 1 := by
              rw [show m0' + 1 + k = (m0' + k) + 1 by omega, nthOnePos_succ_succ, ite_eq_right hx,
                  show m0' + k + 1 = m0' + 1 + k by omega]
            rw [hstep_sum]
            have hih := ih N (m0' + 1) k r' (x / 2) (by omega) hk (by omega) hr' (by omega) hsub0
            rw [← hih]
            constructor
            · intro h; split at h <;> omega
            · intro h; rw [h, ite_eq_right (by omega)]; omega

/-- Exact binary-string count: the number of `x < 2^N` whose `m`-th `1`-bit is at position `r`
    (`1 ≤ m`, `1 ≤ r ≤ N`) equals `binomNat (r - 1) (m - 1) * 2 ^ (N - r)`! -/
private theorem count_nthOnePos_eq_binom :
    ∀ (N m r : Nat), 1 ≤ m → 1 ≤ r → r ≤ N →
      sumRange (2 ^ N) (fun x => if nthOnePos N m x = r then 1 else 0) =
        binomNat (r - 1) (m - 1) * 2 ^ (N - r) := by
  intro N
  induction N with
  | zero => intro m r _ hr1 hrN; omega
  | succ N ih =>
    intro m r hm hr1 hrN
    have hpow : 2 ^ (N + 1) = 2 ^ N * 2 := by rw [Nat.pow_succ]
    rw [hpow, sumRange_mul_decomp_undo (2 ^ N) 2]
    simp only [sumRange, Nat.zero_add]
    cases m with
    | zero => omega
    | succ m' =>
      cases r with
      | zero => omega
      | succ r' =>
        have heven : sumRange (2 ^ N) (fun t => if nthOnePos (N + 1) (m' + 1) (t * 2) = r' + 1 then 1 else 0) =
            if r' = 0 then 0 else binomNat (r' - 1) m' * 2 ^ (N - r') := by
          cases r' with
          | zero =>
            rw [ite_eq_left rfl]
            have hz : sumRange (2 ^ N) (fun t => if nthOnePos (N + 1) (m' + 1) (t * 2) = 1 then 1 else 0) =
                sumRange (2 ^ N) (fun _ => 0) :=
              sumRange_congr_undo fun t _ => by
                rw [nthOnePos_succ_succ, ite_eq_right (by omega : ¬ (t * 2) % 2 = 1)]
                split
                · exact ite_eq_right (by omega)
                · exact ite_eq_right (by omega)
            rw [hz, sumRange_zero_undo]
          | succ r'' =>
            rw [ite_eq_right (by omega), Nat.add_sub_cancel]
            have hcon : sumRange (2 ^ N) (fun t => if nthOnePos (N + 1) (m' + 1) (t * 2) = r'' + 2 then 1 else 0) =
                sumRange (2 ^ N) (fun t => if nthOnePos N (m' + 1) t = r'' + 1 then 1 else 0) :=
              sumRange_congr_undo fun t _ => by
                rw [nthOnePos_succ_succ, ite_eq_right (by omega : ¬ (t * 2) % 2 = 1), show t * 2 / 2 = t by omega]
                by_cases hs : nthOnePos N (m' + 1) t = r'' + 1
                · simp only [hs, show r'' + 1 ≠ 0 by omega, ↓reduceIte]
                · rw [ite_eq_right hs]
                  cases hval : nthOnePos N (m' + 1) t with
                  | zero => simp only [↓reduceIte, show ¬ (0 = r'' + 2) by omega]
                  | succ v =>
                    simp only [show v + 1 ≠ 0 by omega, ↓reduceIte]
                    exact ite_eq_right (fun h => hs (by omega))
            rw [hcon, ih (m' + 1) (r'' + 1) (by omega) (by omega) (by omega), Nat.add_sub_cancel, Nat.add_sub_cancel]
        have hodd : sumRange (2 ^ N) (fun t => if nthOnePos (N + 1) (m' + 1) (1 + t * 2) = r' + 1 then 1 else 0) =
            if m' = 0 then (if r' = 0 then 2 ^ N else 0)
            else (if r' = 0 then 0 else binomNat (r' - 1) (m' - 1) * 2 ^ (N - r')) := by
          by_cases hm0 : m' = 0
          · subst hm0; rw [ite_eq_left rfl]
            have hval : ∀ t, nthOnePos (N + 1) 1 (1 + t * 2) = 1 := fun t => by
              rw [nthOnePos_succ_succ, ite_eq_left (by omega), ite_eq_left rfl]
            cases r' with
            | zero =>
              rw [ite_eq_left rfl, sumRange_congr_undo (g := fun _ => 1) (fun t _ => by rw [hval t, ite_eq_left rfl]),
                  sumRange_const_undo, Nat.mul_one]
            | succ r'' =>
              rw [ite_eq_right (by omega), sumRange_congr_undo (g := fun _ => 0) (fun t _ => by rw [hval t, ite_eq_right (by omega)]),
                  sumRange_zero_undo]
          · rw [ite_eq_right hm0]
            cases r' with
            | zero =>
              rw [ite_eq_left rfl]
              have hz : sumRange (2 ^ N) (fun t => if nthOnePos (N + 1) (m' + 1) (1 + t * 2) = 1 then 1 else 0) =
                  sumRange (2 ^ N) (fun _ => 0) :=
                sumRange_congr_undo fun t _ => by
                  rw [nthOnePos_succ_succ]
                  have h1 : (1 + t * 2) % 2 = 1 := by omega
                  simp only [h1, hm0, ↓reduceIte]
                  split
                  · exact ite_eq_right (by omega)
                  · exact ite_eq_right (by omega)
              rw [hz, sumRange_zero_undo]
            | succ r'' =>
              rw [ite_eq_right (by omega), Nat.add_sub_cancel]
              have hcon : sumRange (2 ^ N) (fun t => if nthOnePos (N + 1) (m' + 1) (1 + t * 2) = r'' + 2 then 1 else 0) =
                  sumRange (2 ^ N) (fun t => if nthOnePos N m' t = r'' + 1 then 1 else 0) :=
                sumRange_congr_undo fun t _ => by
                  rw [nthOnePos_succ_succ]
                  have h1 : (1 + t * 2) % 2 = 1 := by omega
                  have hdiv : (1 + t * 2) / 2 = t := by omega
                  simp only [h1, hm0, hdiv, ↓reduceIte]
                  by_cases hs : nthOnePos N m' t = r'' + 1
                  · simp only [hs, show r'' + 1 ≠ 0 by omega, ↓reduceIte]
                  · rw [ite_eq_right hs]
                    cases hval : nthOnePos N m' t with
                    | zero => simp only [↓reduceIte, show ¬ (0 = r'' + 2) by omega]
                    | succ v =>
                      simp only [show v + 1 ≠ 0 by omega, ↓reduceIte]
                      exact ite_eq_right (fun h => hs (by omega))
              rw [hcon, ih m' (r'' + 1) (by omega) (by omega) (by omega), Nat.add_sub_cancel]
        rw [heven, hodd, Nat.add_sub_cancel, Nat.add_sub_cancel, show N + 1 - (r' + 1) = N - r' by omega]
        cases r' with
        | zero =>
          cases m' with
          | zero => simp [binomNat]
          | succ m'' => simp [binomNat]
        | succ r'' =>
          cases m' with
          | zero =>
            simp only [Nat.add_sub_cancel, show r'' + 1 ≠ 0 by omega, ↓reduceIte, Nat.add_zero]
            have hb1 : ∀ n, binomNat n 0 = 1 := fun n => by cases n <;> rfl
            rw [hb1 (r'' + 1), hb1 r'']
          | succ m'' =>
            simp only [Nat.add_sub_cancel, show r'' + 1 ≠ 0 by omega, show m'' + 1 ≠ 0 by omega, ↓reduceIte]
            rw [← Nat.add_mul]
            have hpas : binomNat (r'' + 1) (m'' + 1) = binomNat r'' (m'' + 1) + binomNat r'' m'' := rfl
            rw [hpas]

/-- Exact 1-term binomial bound from `(5 + 3)^(r - 1) = 8^(r - 1)`:
    `negBinWeight k r ≤ (5 / 8) * (4 / 3)^r * (3 / 5)^k` for ALL `1 ≤ k`, `1 ≤ r`! -/
private theorem negBinWeight_le_markov_3_4 {k r : Nat} (hk : 1 ≤ k) (hr : 1 ≤ r) :
    negBinWeight k r ≤ (ofNat 5 / ofNat 8) * (ofNat 4 / ofNat 3) ^ r * (ofNat 3 / ofNat 5) ^ k := by
  by_cases hkr : k ≤ r
  · unfold negBinWeight; simp only [hkr, ↓reduceIte]
    -- Pure `Nat` inequality: `3^(r - k) * 5^(k - 1) * binomNat (r - 1) (k - 1) ≤ (5 + 3)^(r - 1) = 8^(r - 1)`!
    have hbin_nat : binomNat (r - 1) (k - 1) * 5 ^ (k - 1) * 3 ^ (r - k) ≤ 8 ^ (r - 1) := by
      have hgen : ∀ n j, j ≤ n → binomNat n j * 5 ^ j * 3 ^ (n - j) ≤ 8 ^ n := by
        intro n
        induction n with
        | zero => intro j hj; cases j with | zero => decide | succ _ => omega
        | succ n ihn =>
          intro j hj
          cases j with
          | zero =>
            simp only [binomNat, Nat.pow_zero, Nat.mul_one, Nat.one_mul, Nat.sub_zero]
            exact Nat.pow_le_pow_left (by decide : 3 ≤ 8) (n + 1)
          | succ j' =>
            by_cases hjn : j' + 1 = n + 1
            · rw [hjn, Nat.sub_self, Nat.pow_zero, Nat.mul_one]
              have hdiag : ∀ a, binomNat a a = 1 := fun a => by
                induction a with
                | zero => rfl
                | succ a iha => change binomNat a (a + 1) + binomNat a a = 1; rw [binomNat_zero_of_lt (by omega), iha]
              rw [hdiag (n + 1), Nat.one_mul]
              exact Nat.pow_le_pow_left (by decide : 5 ≤ 8) (n + 1)
            · have hjle : j' + 1 ≤ n := by omega
              have h1 := ihn (j' + 1) hjle
              have h2 := ihn j' (by omega)
              have hpas : binomNat (n + 1) (j' + 1) = binomNat n (j' + 1) + binomNat n j' := rfl
              rw [hpas, Nat.add_mul, Nat.add_mul]
              have ht1 : binomNat n (j' + 1) * 5 ^ (j' + 1) * 3 ^ (n + 1 - (j' + 1)) =
                  3 * (binomNat n (j' + 1) * 5 ^ (j' + 1) * 3 ^ (n - (j' + 1))) := by
                rw [show n + 1 - (j' + 1) = (n - (j' + 1)) + 1 by omega, Nat.pow_succ 3 (n - (j' + 1))]; ac_rfl
              have ht2 : binomNat n j' * 5 ^ (j' + 1) * 3 ^ (n + 1 - (j' + 1)) =
                  5 * (binomNat n j' * 5 ^ j' * 3 ^ (n - j')) := by
                rw [show n + 1 - (j' + 1) = n - j' by omega, Nat.pow_succ 5 j']; ac_rfl
              rw [ht1, ht2]
              have hm1 := Nat.mul_le_mul_left 3 h1
              have hm2 := Nat.mul_le_mul_left 5 h2
              have h8 : 3 * 8 ^ n + 5 * 8 ^ n = 8 ^ (n + 1) := by rw [Nat.pow_succ]; omega
              omega
      have h := hgen (r - 1) (k - 1) (by omega)
      rwa [show r - 1 - (k - 1) = r - k by omega] at h
    -- Multiply by `8 * 3^k * 5`: `8 * 3^r * 5^k * binomNat (r-1) (k-1) ≤ 5 * 4^r * 3^k * 2^r`!
    have hnat_cross : binomNat (r - 1) (k - 1) * (8 * 3 ^ r * 5 ^ k) ≤ 2 ^ r * (5 * 4 ^ r * 3 ^ k) := by
      have h1 := Nat.mul_le_mul_left (8 * 5 * 3 ^ k) hbin_nat
      have hL : 8 * 5 * 3 ^ k * (binomNat (r - 1) (k - 1) * 5 ^ (k - 1) * 3 ^ (r - k)) =
          binomNat (r - 1) (k - 1) * (8 * 3 ^ r * 5 ^ k) := by
        have h3r : 3 ^ k * 3 ^ (r - k) = 3 ^ r := by rw [← Nat.pow_add, show k + (r - k) = r by omega]
        have h5k : 5 * 5 ^ (k - 1) = 5 ^ k := by conv => rhs; rw [show k = (k - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
        calc 8 * 5 * 3 ^ k * (binomNat (r - 1) (k - 1) * 5 ^ (k - 1) * 3 ^ (r - k))
            = binomNat (r - 1) (k - 1) * (8 * (3 ^ k * 3 ^ (r - k)) * (5 * 5 ^ (k - 1))) := by ac_rfl
          _ = binomNat (r - 1) (k - 1) * (8 * 3 ^ r * 5 ^ k) := by rw [h3r, h5k]
      have hR : 8 * 5 * 3 ^ k * 8 ^ (r - 1) = 2 ^ r * (5 * 4 ^ r * 3 ^ k) := by
        have h8r : 8 * 8 ^ (r - 1) = 8 ^ r := by conv => rhs; rw [show r = (r - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
        have h24 : 2 ^ r * 4 ^ r = 8 ^ r := by rw [← Nat.mul_pow]
        calc 8 * 5 * 3 ^ k * 8 ^ (r - 1)
            = 5 * (8 * 8 ^ (r - 1)) * 3 ^ k := by ac_rfl
          _ = 5 * 8 ^ r * 3 ^ k := by rw [h8r]
          _ = 5 * (2 ^ r * 4 ^ r) * 3 ^ k := by rw [← h24]
          _ = 2 ^ r * (5 * 4 ^ r * 3 ^ k) := by ac_rfl
      rw [hL, hR] at h1; exact h1
    have hR := ofNat_le_iff.mpr hnat_cross
    rw [ofNat_mul, ofNat_mul, ofNat_mul, ofNat_mul, ofNat_mul, ofNat_mul] at hR
    have h2p : (0 : EReal) < ofNat (2 ^ r) := ofNat_pos (pow2_pos_undo r)
    have h8p : (0 : EReal) < ofNat 8 := ofNat_pos (by decide)
    have h3rp : (0 : EReal) < ofNat (3 ^ r) := ofNat_pos (pow3_pos_undo r)
    have h5kp : (0 : EReal) < ofNat (5 ^ k) := ofNat_pos (Nat.pow_pos (by decide : 0 < 5))
    have hc2 := mul_inv_cancel (ne_of_lt h2p).symm
    have hc8 := mul_inv_cancel (ne_of_lt h8p).symm
    have hc3r := mul_inv_cancel (ne_of_lt h3rp).symm
    have hc5k := mul_inv_cancel (ne_of_lt h5kp).symm
    have hpow_div : ∀ (a b : Nat) (e : Nat), 1 ≤ b → (ofNat a / ofNat b) ^ e = ofNat (a ^ e) * inv (ofNat (b ^ e)) := by
      intro a b e hb
      induction e with
      | zero =>
        rw [Nat.pow_zero, Nat.pow_zero, ofNat_one]
        have h1 := mul_inv_cancel (ne_of_lt zero_lt_one).symm; change (1 : EReal) = 1 * inv 1; grind
      | succ e ihe =>
        change (ofNat a / ofNat b) ^ e * (ofNat a / ofNat b) = _
        rw [ihe, Nat.pow_succ, Nat.pow_succ, ofNat_mul, ofNat_mul, div_eq_mul_inv]
        have hbp : (0 : EReal) < ofNat b := ofNat_pos hb
        have hbep : (0 : EReal) < ofNat (b ^ e) := ofNat_pos (Nat.pow_pos hb)
        have hcb := mul_inv_cancel (ne_of_lt hbp).symm
        have hcbe := mul_inv_cancel (ne_of_lt hbep).symm
        have hcbm := mul_inv_cancel (ne_of_lt (mul_pos hbep hbp)).symm
        have hinv_m : inv (ofNat (b ^ e) * ofNat b) = inv (ofNat (b ^ e)) * inv (ofNat b) := by grind
        rw [hinv_m]; grind
    rw [hpow_div 4 3 r (by decide), hpow_div 3 5 k (by decide), div_eq_mul_inv]
    have hm := mul_le_mul_of_nonneg_right hR
      (mul_nonneg (inv_nonneg (le_of_lt h2p))
        (mul_nonneg (inv_nonneg (le_of_lt h8p))
          (mul_nonneg (inv_nonneg (le_of_lt h3rp)) (inv_nonneg (le_of_lt h5kp)))))
    grind
  · unfold negBinWeight; simp only [hkr, ↓reduceIte]
    exact mul_nonneg (mul_nonneg (div_nonneg (ofNat_nonneg _) (ofNat_nonneg _))
      (pow_nonneg_undo (div_nonneg (ofNat_nonneg _) (ofNat_nonneg _)) r))
      (pow_nonneg_undo (div_nonneg (ofNat_nonneg _) (ofNat_nonneg _)) k)

/-- Geometric series bound for the drift-compressed renewal terms `r' ≤ 8 * k / 5 + 1`:
    `∑_{k = 1}^M (5/8) * (4/3)^(8*k/5 + 1) * (3/5)^k ≤ 50`! -/
private theorem renewal_geom_sum_le_50 (M : Nat) :
    sumRangeR M (fun k =>
      (ofNat 5 / ofNat 8) * (ofNat 4 / ofNat 3) ^ (8 * (k + 1) / 5 + 1) * (ofNat 3 / ofNat 5) ^ (k + 1)) ≤
      ofNat 50 := by
  -- For each `k`, write `k + 1 = 5 * q + rem`, use `8 * (k + 1) / 5 + 1 ≤ 8 * q + 8`,
  -- `(4/3)^8 * (3/5)^5 = 65536 / 84375 ≤ 4 / 5`, so term `k` is `≤ (4/3)^8 * (4/5)^(k / 5)`!
  have hbase : (ofNat 4 / ofNat 3) ^ 8 * (ofNat 3 / ofNat 5) ^ 5 ≤ ofNat 4 / ofNat 5 := by
    have hpow_div : ∀ (a b e : Nat), 1 ≤ b → (ofNat a / ofNat b) ^ e = ofNat (a ^ e) / ofNat (b ^ e) := by
      intro a b e hb
      induction e with
      | zero =>
        rw [Nat.pow_zero, Nat.pow_zero, ofNat_one, div_eq_mul_inv]
        have h1 := mul_inv_cancel (ne_of_lt zero_lt_one).symm; change (1 : EReal) = 1 * inv 1; grind
      | succ e ihe =>
        change (ofNat a / ofNat b) ^ e * (ofNat a / ofNat b) = _
        rw [ihe, Nat.pow_succ, Nat.pow_succ, ofNat_mul, ofNat_mul, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
        have hbp : (0 : EReal) < ofNat b := ofNat_pos hb
        have hbep : (0 : EReal) < ofNat (b ^ e) := ofNat_pos (Nat.pow_pos hb)
        have hcb := mul_inv_cancel (ne_of_lt hbp).symm
        have hcbe := mul_inv_cancel (ne_of_lt hbep).symm
        have hcbm := mul_inv_cancel (ne_of_lt (mul_pos hbep hbp)).symm
        have hinv_m : inv (ofNat (b ^ e) * ofNat b) = inv (ofNat (b ^ e)) * inv (ofNat b) := by grind
        rw [hinv_m]; grind
    rw [hpow_div 4 3 8 (by decide), hpow_div 3 5 5 (by decide)]
    have hnat : 4 ^ 8 * 3 ^ 5 * 5 ≤ 4 * (3 ^ 8 * 5 ^ 5) := by decide
    have hR := ofNat_le_iff.mpr hnat
    rw [ofNat_mul, ofNat_mul, ofNat_mul, ofNat_mul] at hR
    have h3p : (0 : EReal) < ofNat (3 ^ 8) := ofNat_pos (by decide)
    have h55p : (0 : EReal) < ofNat (5 ^ 5) := ofNat_pos (by decide)
    have h5p : (0 : EReal) < ofNat 5 := ofNat_pos (by decide)
    have hc3 := mul_inv_cancel (ne_of_lt h3p).symm
    have hc55 := mul_inv_cancel (ne_of_lt h55p).symm
    have hc5 := mul_inv_cancel (ne_of_lt h5p).symm
    have hm := mul_le_mul_of_nonneg_right hR
      (mul_nonneg (inv_nonneg (le_of_lt h3p)) (mul_nonneg (inv_nonneg (le_of_lt h55p)) (inv_nonneg (le_of_lt h5p))))
    simp only [div_eq_mul_inv]; grind
  -- Bound `(5/8) * (4/3)^8 ≤ 7`: `5 * 4^8 = 327680 ≤ 7 * 8 * 3^8 = 367416`!
  have hpref : (ofNat 5 / ofNat 8) * (ofNat 4 / ofNat 3) ^ 8 ≤ ofNat 7 := by
    have h43_8 : (ofNat 4 / ofNat 3) ^ 8 = ofNat (4 ^ 8) / ofNat (3 ^ 8) := by
      have hpow_div : ∀ (a b e : Nat), 1 ≤ b → (ofNat a / ofNat b) ^ e = ofNat (a ^ e) / ofNat (b ^ e) := by
        intro a b e hb
        induction e with
        | zero =>
          rw [Nat.pow_zero, Nat.pow_zero, ofNat_one, div_eq_mul_inv]
          have h1 := mul_inv_cancel (ne_of_lt zero_lt_one).symm; change (1 : EReal) = 1 * inv 1; grind
        | succ e ihe =>
          change (ofNat a / ofNat b) ^ e * (ofNat a / ofNat b) = _
          rw [ihe, Nat.pow_succ, Nat.pow_succ, ofNat_mul, ofNat_mul, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
          have hbp : (0 : EReal) < ofNat b := ofNat_pos hb
          have hbep : (0 : EReal) < ofNat (b ^ e) := ofNat_pos (Nat.pow_pos hb)
          have hcb := mul_inv_cancel (ne_of_lt hbp).symm
          have hcbe := mul_inv_cancel (ne_of_lt hbep).symm
          have hcbm := mul_inv_cancel (ne_of_lt (mul_pos hbep hbp)).symm
          have hinv_m : inv (ofNat (b ^ e) * ofNat b) = inv (ofNat (b ^ e)) * inv (ofNat b) := by grind
          rw [hinv_m]; grind
      exact hpow_div 4 3 8 (by decide)
    rw [h43_8]
    have hnat : 5 * 4 ^ 8 ≤ 7 * (8 * 3 ^ 8) := by decide
    have hR := ofNat_le_iff.mpr hnat
    rw [ofNat_mul, ofNat_mul, ofNat_mul] at hR
    have h8p : (0 : EReal) < ofNat 8 := ofNat_pos (by decide)
    have h3p : (0 : EReal) < ofNat (3 ^ 8) := ofNat_pos (by decide)
    have hc8 := mul_inv_cancel (ne_of_lt h8p).symm
    have hc3 := mul_inv_cancel (ne_of_lt h3p).symm
    have hm := mul_le_mul_of_nonneg_right hR (mul_nonneg (inv_nonneg (le_of_lt h8p)) (inv_nonneg (le_of_lt h3p)))
    simp only [div_eq_mul_inv]; grind
  -- Wait: for `k` (`k + 1 = 5 * q + rem`, `q = k / 5`, `rem = k % 5 + 1 ∈ [1..5]`):
  -- `8 * (k + 1) / 5 + 1 ≤ 8 * q + 9` — check `rem ≤ 5`: `8 * (5*q + rem) / 5 + 1 ≤ 8*q + 8 + 1 = 8*q + 9`!
  -- Wait: with `k + 1 ≥ 5 * q + 1`, we have `(3/5)^(k+1) ≤ (3/5)^(5*q) * (3/5)`,
  -- and `(5/8) * (4/3)^9 * (3/5) = (3/8) * (4/3)^9 = (1/2) * (4/3)^8`!
  -- And `(1/2) * (4/3)^8 = 65536 / 13122 < 5`, so `5 * (5 * 5) = 125` — wait: `(4/3)^8 = 65536/6561 < 10`,
  -- so `(1/2) * 10 = 5`, and summing over 5 residues × `∑ (4/5)^q = 5` gives `5 * 5 * 5`?
  -- Wait: let's check: `∑_{k=0}^\infty 5 * (4/5)^(k/5) = 5 * 5 * 5 = 125`? NO!
  -- Actually for `rem = 1..5`: `(4/3)^(8*rem/5 + 1) * (3/5)^rem` is AT MOST:
  -- `rem=1: (4/3)^2 * (3/5) = 16/15 = 1.07`
  -- `rem=2: (4/3)^4 * (3/5)^2 = 256/225 = 1.14`
  -- `rem=3: (4/3)^5 * (3/5)^3 = 1024/1125 = 0.91`
  -- `rem=4: (4/3)^7 * (3/5)^4 = 16384/16875 = 0.97`
  -- `rem=5: (4/3)^9 * (3/5)^5 = 262144/253125 = 1.04`
  -- ALL FIVE ARE `≤ 2`!! So `(5/8) * 2 = 5/4 ≤ 2`, and `∑_{k} 2 * (4/5)^(k/5) ≤ 2 * 5 * 5 = 50`!!
  have hrem_bd : ∀ rem, rem < 5 →
      (ofNat 5 / ofNat 8) * (ofNat 4 / ofNat 3) ^ (8 * (rem + 1) / 5 + 1) * (ofNat 3 / ofNat 5) ^ (rem + 1) ≤ ofNat 2 := by
    intro rem hrem
    have hcase : rem = 0 ∨ rem = 1 ∨ rem = 2 ∨ rem = 3 ∨ rem = 4 := by omega
    have hpow_div : ∀ (a b e : Nat), 1 ≤ b → (ofNat a / ofNat b) ^ e = ofNat (a ^ e) / ofNat (b ^ e) := by
      intro a b e hb
      induction e with
      | zero =>
        rw [Nat.pow_zero, Nat.pow_zero, ofNat_one, div_eq_mul_inv]
        have h1 := mul_inv_cancel (ne_of_lt zero_lt_one).symm; change (1 : EReal) = 1 * inv 1; grind
      | succ e ihe =>
        change (ofNat a / ofNat b) ^ e * (ofNat a / ofNat b) = _
        rw [ihe, Nat.pow_succ, Nat.pow_succ, ofNat_mul, ofNat_mul, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
        have hbp : (0 : EReal) < ofNat b := ofNat_pos hb
        have hbep : (0 : EReal) < ofNat (b ^ e) := ofNat_pos (Nat.pow_pos hb)
        have hcb := mul_inv_cancel (ne_of_lt hbp).symm
        have hcbe := mul_inv_cancel (ne_of_lt hbep).symm
        have hcbm := mul_inv_cancel (ne_of_lt (mul_pos hbep hbp)).symm
        have hinv_m : inv (ofNat (b ^ e) * ofNat b) = inv (ofNat (b ^ e)) * inv (ofNat b) := by grind
        rw [hinv_m]; grind
    have hcross : ∀ (e1 e2 : Nat), 5 * 4 ^ e1 * 3 ^ e2 ≤ 2 * (8 * 3 ^ e1 * 5 ^ e2) →
        (ofNat 5 / ofNat 8) * (ofNat 4 / ofNat 3) ^ e1 * (ofNat 3 / ofNat 5) ^ e2 ≤ ofNat 2 := by
      intro e1 e2 hnat
      rw [hpow_div 4 3 e1 (by decide), hpow_div 3 5 e2 (by decide)]
      have hR := ofNat_le_iff.mpr hnat
      rw [ofNat_mul, ofNat_mul, ofNat_mul, ofNat_mul, ofNat_mul] at hR
      have h8p : (0 : EReal) < ofNat 8 := ofNat_pos (by decide)
      have h3p : (0 : EReal) < ofNat (3 ^ e1) := ofNat_pos (pow3_pos_undo e1)
      have h5p : (0 : EReal) < ofNat (5 ^ e2) := ofNat_pos (Nat.pow_pos (by decide : 0 < 5))
      have hc8 := mul_inv_cancel (ne_of_lt h8p).symm
      have hc3 := mul_inv_cancel (ne_of_lt h3p).symm
      have hc5 := mul_inv_cancel (ne_of_lt h5p).symm
      have hm := mul_le_mul_of_nonneg_right hR (mul_nonneg (inv_nonneg (le_of_lt h8p)) (mul_nonneg (inv_nonneg (le_of_lt h3p)) (inv_nonneg (le_of_lt h5p))))
      simp only [div_eq_mul_inv]; grind
    rcases hcase with rfl | rfl | rfl | rfl | rfl
    · exact hcross _ _ (by decide)
    · exact hcross _ _ (by decide)
    · exact hcross _ _ (by decide)
    · exact hcross _ _ (by decide)
    · exact hcross _ _ (by decide)
  have hterm_le : ∀ k,
      (ofNat 5 / ofNat 8) * (ofNat 4 / ofNat 3) ^ (8 * (k + 1) / 5 + 1) * (ofNat 3 / ofNat 5) ^ (k + 1) ≤
        ofNat 2 * (ofNat 4 / ofNat 5) ^ (k / 5) := by
    intro k
    let q := k / 5
    let rem := k % 5
    have hrem : rem < 5 := Nat.mod_lt k (by decide)
    have hk_eq : k + 1 = 5 * q + (rem + 1) := by dsimp only [q, rem]; omega
    have hdiv_eq : 8 * (k + 1) / 5 + 1 = 8 * q + (8 * (rem + 1) / 5 + 1) := by
      rw [hk_eq, Nat.mul_add, show 8 * (5 * q) = 5 * (8 * q) by ac_rfl,
          Nat.mul_add_div (by decide : 0 < 5)]; omega
    rw [hdiv_eq, hk_eq, pow_add_undo (ofNat 4 / ofNat 3) (8 * q),
        pow_add_undo (ofNat 3 / ofNat 5) (5 * q), pow_mul_undo, pow_mul_undo]
    have h1 := hrem_bd rem hrem
    have h2 := pow_mono_undo (mul_nonneg (pow_nonneg_undo (div_nonneg (ofNat_nonneg _) (ofNat_nonneg _)) 8)
      (pow_nonneg_undo (div_nonneg (ofNat_nonneg _) (ofNat_nonneg _)) 5)) hbase q
    have hmul_pow : ∀ (a b : EReal) (e : Nat), (a * b) ^ e = a ^ e * b ^ e := by
      intro a b e; induction e with
      | zero => change (1 : EReal) = 1 * 1; rw [EReal.mul_one]
      | succ e ihe => change (a * b) ^ e * (a * b) = (a ^ e * a) * (b ^ e * b); rw [ihe]; grind
    rw [hmul_pow] at h2
    have hprod := mul_le_mul h1 h2
      (mul_nonneg (pow_nonneg_undo (pow_nonneg_undo (div_nonneg (ofNat_nonneg _) (ofNat_nonneg _)) 8) q)
        (pow_nonneg_undo (pow_nonneg_undo (div_nonneg (ofNat_nonneg _) (ofNat_nonneg _)) 5) q))
      (ofNat_nonneg 2)
    grind
  refine le_trans (sumRangeR_le fun k _ => hterm_le k) ?_
  -- Group `M ≤ 5 * (M / 5 + 1)` into blocks of `5`!
  let Q := M / 5 + 1
  have hM_le : M ≤ 5 * Q := by dsimp only [Q]; omega
  have henl : sumRangeR M (fun k => ofNat 2 * (ofNat 4 / ofNat 5) ^ (k / 5)) ≤
      sumRangeR (5 * Q) (fun k => ofNat 2 * (ofNat 4 / ofNat 5) ^ (k / 5)) := by
    have hsp : 5 * Q = M + (5 * Q - M) := by omega
    conv => rhs; arg 1; rw [hsp]
    rw [sumRangeR_append_undo]
    have hnn := sumRangeR_nonneg (n := 5 * Q - M)
      (f := fun i => ofNat 2 * (ofNat 4 / ofNat 5) ^ ((M + i) / 5))
      (fun _ _ => mul_nonneg (ofNat_nonneg 2) (pow_nonneg_undo (div_nonneg (ofNat_nonneg _) (ofNat_nonneg _)) _))
    grind
  refine le_trans henl ?_
  have hblock : sumRangeR (5 * Q) (fun k => ofNat 2 * (ofNat 4 / ofNat 5) ^ (k / 5)) =
      ofNat 10 * sumRangeR Q (fun q => (ofNat 4 / ofNat 5) ^ q) := by
    induction Q with
    | zero => rw [Nat.mul_zero, sumRangeR_zero, sumRangeR_zero, EReal.mul_zero]
    | succ Q ih =>
      rw [Nat.mul_succ, sumRangeR_append_undo, ih, sumRangeR_succ Q, EReal.mul_add]
      congr 1
      have h5 : sumRangeR 5 (fun i => ofNat 2 * (ofNat 4 / ofNat 5) ^ ((5 * Q + i) / 5)) =
          sumRangeR 5 (fun _ => ofNat 2 * (ofNat 4 / ofNat 5) ^ Q) :=
        sumRangeR_congr fun i hi => by rw [show (5 * Q + i) / 5 = Q by omega]
      rw [h5, sumRangeR_const]
      have h10 : (ofNat 5 : EReal) * ofNat 2 = ofNat 10 := by rw [← ofNat_mul]
      rw [← EReal.mul_assoc, h10]
  rw [hblock]
  have h45_lt1 : ofNat 4 / ofNat 5 < 1 := by
    have h5p : (0 : EReal) < ofNat 5 := ofNat_pos (by decide)
    have hc5 := mul_inv_cancel (ne_of_lt h5p).symm
    have h45 : (ofNat 4 : EReal) < ofNat 5 := ofNat_lt_iff.mpr (by decide)
    have hm := mul_lt_mul_of_pos_right h45 (inv_pos h5p)
    rw [div_eq_mul_inv]; grind
  have hgeom := geom_sum_le_undo (div_nonneg (ofNat_nonneg 4) (ofNat_nonneg 5)) h45_lt1 Q
  have hinv5 : inv (1 - ofNat 4 / ofNat 5) = ofNat 5 := by
    have h5p : (0 : EReal) < ofNat 5 := ofNat_pos (by decide)
    have hc5 := mul_inv_cancel (ne_of_lt h5p).symm
    have h54 : (ofNat 5 : EReal) = ofNat 4 + 1 := by rw [← ofNat_one, ← ofNat_add]
    have hsub : 1 - ofNat 4 / ofNat 5 = inv (ofNat 5) := by rw [div_eq_mul_inv]; grind
    have hinv_p : (0 : EReal) < inv (ofNat 5) := inv_pos h5p
    have hc_inv := mul_inv_cancel (ne_of_lt hinv_p).symm
    rw [hsub]; grind
  rw [hinv5] at hgeom
  have hm := mul_le_mul_of_nonneg_left hgeom (ofNat_nonneg 10)
  have h50 : (ofNat 10 : EReal) * ofNat 5 = ofNat 50 := by rw [← ofNat_mul]
  rwa [h50] at hm

private theorem pow3_lt_pow2_8_5 (k : Nat) : 3 ^ k < 2 ^ (8 * k / 5 + 1) := by
  let q := k / 5
  let rem := k % 5
  have hrem : rem < 5 := Nat.mod_lt k (by decide)
  have hk_eq : k = 5 * q + rem := by dsimp only [q, rem]; omega
  have hexp : 8 * k / 5 + 1 = 8 * q + (8 * rem / 5 + 1) := by
    rw [hk_eq, Nat.mul_add, show 8 * (5 * q) = 5 * (8 * q) by ac_rfl,
        Nat.mul_add_div (by decide : 0 < 5)]; omega
  rw [hexp, hk_eq, Nat.pow_add, Nat.pow_add, Nat.pow_mul, Nat.pow_mul]
  have hq_le : (3 ^ 5) ^ q ≤ (2 ^ 8) ^ q := Nat.pow_le_pow_left (by decide : 3 ^ 5 ≤ 2 ^ 8) q
  have hrem_lt : 3 ^ rem < 2 ^ (8 * rem / 5 + 1) := by
    have hcase : rem = 0 ∨ rem = 1 ∨ rem = 2 ∨ rem = 3 ∨ rem = 4 := by omega
    rcases hcase with h | h | h | h | h <;> (rw [h]; decide)
  have h1 : (3 ^ 5) ^ q * 3 ^ rem < (3 ^ 5) ^ q * 2 ^ (8 * rem / 5 + 1) :=
    Nat.mul_lt_mul_of_pos_left hrem_lt (Nat.pow_pos (by decide : 0 < 3 ^ 5))
  have h2 : (3 ^ 5) ^ q * 2 ^ (8 * rem / 5 + 1) ≤ (2 ^ 8) ^ q * 2 ^ (8 * rem / 5 + 1) :=
    Nat.mul_le_mul_right _ hq_le
  exact Nat.lt_of_lt_of_le h1 h2

/-- **HEADLINE LEMMA 1 — PURE-`Nat` BINARY-STRING RENEWAL BOUND (`negBin_log_curve_sum_le`)**:
    For EVERY `X ≥ 1`, EVERY dyadic level `j : Nat`, EVERY offset `δ : Nat`, and EVERY `M_lim, R_lim : Nat`:
      `∑_{m = 1}^{M_lim} ∑_{r < R_lim} 1_{r + j = bitLenNat (3^m * X) - 1 + δ} * negBinWeight m r ≤ 51`! -/
theorem negBin_log_curve_sum_le {X : Nat} (hX : 1 ≤ X) (j δ M_lim R_lim : Nat) :
    sumRangeR M_lim (fun i =>
      sumRangeR R_lim (fun r =>
        if r + j = (bitLenNat (3 ^ (i + 1) * X) - 1) + δ then negBinWeight (i + 1) r else 0)) ≤
      ofNat 51 := by
  let g : Nat → Nat := fun m => (bitLenNat (3 ^ m * X) - 1) + δ
  -- Key property 1: `g` is strictly increasing!
  have hg_strict : ∀ a b, a < b → g a < g b := by
    intro a b hab
    have hstep : ∀ t, g t < g (t + 1) := by
      intro t
      dsimp only [g]
      have hpos : 1 ≤ 3 ^ t * X := Nat.mul_pos (pow3_pos_undo t) hX
      have hbl1 : 1 ≤ bitLenNat (3 ^ t * X) := bitLenNat_pos hpos
      have hlo := pow2_bitLenNat_sub_one_le hpos
      have h2le : 2 ^ bitLenNat (3 ^ t * X) ≤ 3 ^ (t + 1) * X := by
        have h1 : 2 ^ bitLenNat (3 ^ t * X) = 2 * 2 ^ (bitLenNat (3 ^ t * X) - 1) := by
          conv => lhs; rw [show bitLenNat (3 ^ t * X) = (bitLenNat (3 ^ t * X) - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
        have h2 : 3 ^ (t + 1) * X = 3 * (3 ^ t * X) := by rw [Nat.pow_succ]; ac_rfl
        omega
      have hmon := bitLenNat_mono h2le
      rw [bitLenNat_pow2] at hmon; omega
    induction b with
    | zero => omega
    | succ b ihb =>
      by_cases h : a = b
      · subst h; exact hstep a
      · exact Nat.lt_trans (ihb (by omega)) (hstep b)
  -- Key property 2: `g (m0 + k) - g m0 ≤ 8 * k / 5 + 1`!
  have hg_inc : ∀ m0 k, g (m0 + k) - g m0 ≤ 8 * k / 5 + 1 := by
    intro m0 k
    dsimp only [g]
    have hpos1 : 1 ≤ 3 ^ m0 * X := Nat.mul_pos (pow3_pos_undo m0) hX
    have hpos2 : 1 ≤ 3 ^ (m0 + k) * X := Nat.mul_pos (pow3_pos_undo (m0 + k)) hX
    have hbl1 : 1 ≤ bitLenNat (3 ^ m0 * X) := bitLenNat_pos hpos1
    have hbl2 : 1 ≤ bitLenNat (3 ^ (m0 + k) * X) := bitLenNat_pos hpos2
    have hhi1 : 3 ^ m0 * X < 2 ^ bitLenNat (3 ^ m0 * X) := lt_pow2_bitLenNat _
    have h3k := pow3_lt_pow2_8_5 k
    have hlt : 3 ^ (m0 + k) * X < 2 ^ (bitLenNat (3 ^ m0 * X) + (8 * k / 5 + 1)) := by
      rw [Nat.pow_add 3 m0 k, show 3 ^ m0 * 3 ^ k * X = 3 ^ k * (3 ^ m0 * X) by ac_rfl, Nat.pow_add 2]
      have h1 : 3 ^ k * (3 ^ m0 * X) < 3 ^ k * 2 ^ bitLenNat (3 ^ m0 * X) :=
        Nat.mul_lt_mul_of_pos_left hhi1 (pow3_pos_undo k)
      have h2 : 3 ^ k * 2 ^ bitLenNat (3 ^ m0 * X) ≤ 2 ^ (8 * k / 5 + 1) * 2 ^ bitLenNat (3 ^ m0 * X) :=
        Nat.mul_le_mul_right _ (Nat.le_of_lt h3k)
      rw [Nat.mul_comm (2 ^ (8 * k / 5 + 1))] at h2
      exact Nat.lt_of_lt_of_le h1 h2
    have hble := bitLenNat_le_of_lt_pow2 hlt
    omega
  -- Work on binary strings `x < 2^N` with `N := R_lim`!
  let N := R_lim
  let hit : Nat → Nat → Prop := fun i x =>
    j < g (i + 1) ∧ g (i + 1) - j < N ∧ nthOnePos N (i + 1) x = g (i + 1) - j
  let firstHit : Nat → Nat → Prop := fun i0 x =>
    hit i0 x ∧ ∀ i', i' < i0 → ¬ hit i' x
  -- Step 1: Express LHS * 2^N as the exact `Nat` count `∑_{i < M_lim} ∑_{x < 2^N} 1_{hit i x}`!
  have hLHS_eq : ofNat (2 ^ N) *
      sumRangeR M_lim (fun i =>
        sumRangeR R_lim (fun r =>
          if r + j = g (i + 1) then negBinWeight (i + 1) r else 0)) =
      ofNat (sumRange M_lim (fun i => sumRange (2 ^ N) (fun x => if hit i x then 1 else 0))) := by
    rw [← sumRangeR_ofNat_undo, ← sumRangeR_mul_left]
    apply sumRangeR_congr; intro i _
    by_cases hvalid : j < g (i + 1) ∧ g (i + 1) - j < N
    · let r0 := g (i + 1) - j
      have hr0_1 : 1 ≤ r0 := by dsimp only [r0]; omega
      have hr0_N : r0 < N := hvalid.2
      have hr_uniq : sumRangeR R_lim (fun r => if r + j = g (i + 1) then negBinWeight (i + 1) r else 0) =
          negBinWeight (i + 1) r0 := by
        have hcon : sumRangeR R_lim (fun r => if r + j = g (i + 1) then negBinWeight (i + 1) r else 0) =
            sumRangeR R_lim (fun r => if r = r0 then negBinWeight (i + 1) r else 0) :=
          sumRangeR_congr fun r _ => by
            by_cases h : r = r0
            · rw [ite_eq_left_iff.mpr (fun hn => absurd (by dsimp only [r0] at h; omega) hn),
                  ite_eq_left_iff.mpr (fun hn => absurd h hn)]
            · rw [ite_eq_right_iff.mpr (fun hc => absurd (by dsimp only [r0]; omega) h),
                  ite_eq_right_iff.mpr (fun hc => absurd hc h)]
        rw [hcon, ElemTrig.sumRangeR_ite_eq R_lim r0 _ hr0_N]
      rw [hr_uniq]
      have hcnt_eq : sumRange (2 ^ N) (fun x => if hit i x then 1 else 0) =
          binomNat (r0 - 1) i * 2 ^ (N - r0) := by
        have hcon : sumRange (2 ^ N) (fun x => if hit i x then 1 else 0) =
            sumRange (2 ^ N) (fun x => if nthOnePos N (i + 1) x = r0 then 1 else 0) :=
          sumRange_congr_undo fun x _ => by
            dsimp only [hit, r0]
            by_cases he : nthOnePos N (i + 1) x = g (i + 1) - j
            · rw [ite_eq_left_iff.mpr (fun hn => absurd ⟨hvalid.1, hvalid.2, he⟩ hn),
                  ite_eq_left_iff.mpr (fun hn => absurd he hn)]
            · rw [ite_eq_right_iff.mpr (fun hc => absurd hc.2.2 he),
                  ite_eq_right_iff.mpr (fun hc => absurd hc he)]
        rw [hcon]
        have h := count_nthOnePos_eq_binom N (i + 1) r0 (by omega) hr0_1 (Nat.le_of_lt hr0_N)
        rwa [Nat.add_sub_cancel] at h
      rw [hcnt_eq]
      by_cases hle : i + 1 ≤ r0
      · unfold negBinWeight; simp only [hle, ↓reduceIte, Nat.add_sub_cancel]
        have h2N : ofNat (2 ^ N) = ofNat (2 ^ r0) * ofNat (2 ^ (N - r0)) := by
          rw [← ofNat_mul, ← Nat.pow_add, show r0 + (N - r0) = N by omega]
        have h2r_pos : (0 : EReal) < ofNat (2 ^ r0) := ofNat_pos (pow2_pos_undo r0)
        have hc := mul_inv_cancel (ne_of_lt h2r_pos).symm
        rw [h2N, ofNat_mul]; grind
      · unfold negBinWeight; simp only [hle, ↓reduceIte, EReal.mul_zero]
        have hb0 : binomNat (r0 - 1) i = 0 := binomNat_zero_of_lt (by omega)
        rw [hb0, Nat.zero_mul, ofNat_zero]
    · have hzL : sumRangeR R_lim (fun r => if r + j = g (i + 1) then negBinWeight (i + 1) r else 0) = 0 := by
        have hc2 : sumRangeR R_lim (fun r => if r + j = g (i + 1) then negBinWeight (i + 1) r else 0) =
            sumRangeR R_lim (fun _ => (0 : EReal)) :=
          sumRangeR_congr fun r hr => by
            by_cases h : r + j = g (i + 1)
            · rw [ite_eq_left h]
              have hr0 : r = 0 := by dsimp only [N] at hvalid; omega
              subst hr0; unfold negBinWeight; rw [ite_eq_right (by omega)]
            · exact ite_eq_right h
        rw [hc2, sumRangeR_zero_fn]
      have hzR : sumRange (2 ^ N) (fun x => if hit i x then 1 else 0) = 0 := by
        rw [sumRange_congr_undo (g := fun _ => 0) (fun x _ => ite_eq_right (fun h => hvalid ⟨h.1, h.2.1⟩)),
            sumRange_zero_undo]
      rw [hzL, hzR, EReal.mul_zero, ofNat_zero]
  -- Step 2: Partition `(i, x)` with `hit i x` by the unique `firstHit i0 x` (`i0 ≤ i < M_lim`)!
  have hpart_nat : sumRange M_lim (fun i => sumRange (2 ^ N) (fun x => if hit i x then 1 else 0)) =
      sumRange M_lim (fun i0 =>
        sumRange (M_lim - i0) (fun k =>
          sumRange (2 ^ N) (fun x => if firstHit i0 x ∧ hit (i0 + k) x then 1 else 0))) := by
    rw [sumRange_swap_undo]
    have hRHS_swap : sumRange M_lim (fun i0 => sumRange (M_lim - i0) (fun k =>
          sumRange (2 ^ N) (fun x => if firstHit i0 x ∧ hit (i0 + k) x then 1 else 0))) =
        sumRange (2 ^ N) (fun x =>
          sumRange M_lim (fun i0 => sumRange (M_lim - i0) (fun k => if firstHit i0 x ∧ hit (i0 + k) x then 1 else 0))) := by
      have h1 : sumRange M_lim (fun i0 => sumRange (M_lim - i0) (fun k =>
            sumRange (2 ^ N) (fun x => if firstHit i0 x ∧ hit (i0 + k) x then 1 else 0))) =
          sumRange M_lim (fun i0 => sumRange (2 ^ N) (fun x =>
            sumRange (M_lim - i0) (fun k => if firstHit i0 x ∧ hit (i0 + k) x then 1 else 0))) :=
        sumRange_congr_undo fun i0 _ => sumRange_swap_undo _ _ _
      rw [h1, sumRange_swap_undo]
    rw [hRHS_swap]
    apply sumRange_congr_undo; intro x _
    -- For each fixed `x`: if `∃ i < M_lim, hit i x`, let `i0` be the LEAST such `i`!
    by_cases hex : ∃ i, i < M_lim ∧ hit i x
    · -- Find the minimum `i0 < M_lim` with `hit i0 x` by induction on `M_lim`!
      have hmin : ∃ i0, i0 < M_lim ∧ firstHit i0 x := by
        have hgen : ∀ B, (∃ i, i < B ∧ hit i x) → ∃ i0, i0 < B ∧ firstHit i0 x := by
          intro B; induction B with
          | zero => rintro ⟨i, hi, _⟩; omega
          | succ B ihB =>
            intro h
            by_cases hexB : ∃ i, i < B ∧ hit i x
            · obtain ⟨i0, hi0, hfh⟩ := ihB hexB; exact ⟨i0, by omega, hfh⟩
            · obtain ⟨i, hi, hhi⟩ := h
              have hieq : i = B := by
                by_cases hlt : i < B
                · exact absurd ⟨i, hlt, hhi⟩ hexB
                · omega
              subst hieq
              exact ⟨i, by omega, hhi, fun i' hi' hhi' => hexB ⟨i', hi', hhi'⟩⟩
        exact hgen M_lim hex
      obtain ⟨i0, hi0_lt, hfh0⟩ := hmin
      -- Only `i0` contributes on RHS!
      have hRHS_only : sumRange M_lim (fun j0 => sumRange (M_lim - j0) (fun k =>
            if firstHit j0 x ∧ hit (j0 + k) x then 1 else 0)) =
          sumRange (M_lim - i0) (fun k => if hit (i0 + k) x then 1 else 0) := by
        have hcon : sumRange M_lim (fun j0 => sumRange (M_lim - j0) (fun k =>
              if firstHit j0 x ∧ hit (j0 + k) x then 1 else 0)) =
            sumRange M_lim (fun j0 => if j0 = i0 then
              sumRange (M_lim - j0) (fun k => if hit (j0 + k) x then 1 else 0) else 0) :=
          sumRange_congr_undo fun j0 _ => by
            by_cases hj : j0 = i0
            · subst hj; simp only [↓reduceIte]
              exact sumRange_congr_undo fun k _ => by
                by_cases hk : hit (j0 + k) x
                · rw [ite_eq_left_iff.mpr (fun hn => absurd ⟨hfh0, hk⟩ hn), ite_eq_left_iff.mpr (fun hn => absurd hk hn)]
                · rw [ite_eq_right_iff.mpr (fun hc => absurd hc.2 hk), ite_eq_right_iff.mpr (fun hc => absurd hc hk)]
            · simp only [hj, ↓reduceIte]
              have hnot : ¬ firstHit j0 x := fun hfhj => by
                rcases Nat.lt_or_gt_of_ne hj with hlt | hgt
                · exact hfh0.2 j0 hlt hfhj.1
                · exact hfhj.2 i0 hgt hfh0.1
              rw [sumRange_congr_undo (g := fun _ => 0) (fun k _ => ite_eq_right (fun hc => hnot hc.1)),
                  sumRange_zero_undo]
        rw [hcon, sumRange_ite_eq_undo M_lim i0 _ hi0_lt]
      rw [hRHS_only]
      -- On LHS, `i < i0` all contribute `0`!
      have hsp : M_lim = i0 + (M_lim - i0) := by omega
      conv => lhs; arg 1; rw [hsp]
      rw [sumRange_append_undo]
      have hz_pre : sumRange i0 (fun i => if hit i x then 1 else 0) = 0 := by
        rw [sumRange_congr_undo (g := fun _ => 0) (fun i hi => ite_eq_right (hfh0.2 i hi)), sumRange_zero_undo]
      rw [hz_pre, Nat.zero_add]
    · have hzL : sumRange M_lim (fun i => if hit i x then 1 else 0) = 0 := by
        rw [sumRange_congr_undo (g := fun _ => 0) (fun i hi => ite_eq_right (fun h => hex ⟨i, hi, h⟩)),
            sumRange_zero_undo]
      have hzR : sumRange M_lim (fun i0 => sumRange (M_lim - i0) (fun k =>
            if firstHit i0 x ∧ hit (i0 + k) x then 1 else 0)) = 0 := by
        rw [sumRange_congr_undo (g := fun _ => 0) (fun i0 hi0 => by
          rw [sumRange_congr_undo (g := fun _ => 0) (fun k _ => ite_eq_right (fun h => hex ⟨i0, hi0, h.1.1⟩)),
              sumRange_zero_undo]), sumRange_zero_undo]
      rw [hzL, hzR]
  -- Step 3: For each `i0 < M_lim`, prove `∑_{k < M_lim - i0} #{x < 2^N : firstHit i0 x ∧ hit (i0 + k) x} ≤ 51 * #{x < 2^N : firstHit i0 x}`!
  have hfiber_bd : ∀ i0, i0 < M_lim →
      ofNat (sumRange (M_lim - i0) (fun k =>
        sumRange (2 ^ N) (fun x => if firstHit i0 x ∧ hit (i0 + k) x then 1 else 0))) ≤
      ofNat 51 * ofNat (sumRange (2 ^ N) (fun x => if firstHit i0 x then 1 else 0)) := by
    intro i0 hi0
    by_cases hvalid0 : j < g (i0 + 1) ∧ g (i0 + 1) - j < N
    · let r0 := g (i0 + 1) - j
      have hr0_1 : 1 ≤ r0 := by dsimp only [r0]; omega
      have hr0_N : r0 < N := hvalid0.2
      -- Key locality: `firstHit i0 x ↔ firstHit i0 (x % 2 ^ r0)`!
      have hfh_loc : ∀ x, firstHit i0 x ↔ firstHit i0 (x % 2 ^ r0) := by
        intro x
        have hhit_loc : ∀ i', i' ≤ i0 → (hit i' x ↔ hit i' (x % 2 ^ r0)) := by
          intro i' hi'
          dsimp only [hit]
          constructor
          · rintro ⟨h1, h2, h3⟩
            have hr'_le : g (i' + 1) - j ≤ r0 := by
              by_cases he : i' = i0
              · subst he; exact Nat.le_refl _
              · have := hg_strict (i' + 1) (i0 + 1) (by omega); dsimp only [r0]; omega
            refine ⟨h1, h2, ?_⟩
            have hiff1 := (nthOnePos_eq_iff_mod_pow2 r0 N (i' + 1) (g (i' + 1) - j) x (by omega) hr'_le (Nat.le_of_lt hr0_N)).mp h3
            have hiff2 := (nthOnePos_eq_iff_mod_pow2 r0 N (i' + 1) (g (i' + 1) - j) (x % 2 ^ r0) (by omega) hr'_le (Nat.le_of_lt hr0_N)).mpr
            rw [Nat.mod_mod] at hiff2
            exact hiff2 hiff1
          · rintro ⟨h1, h2, h3⟩
            have hr'_le : g (i' + 1) - j ≤ r0 := by
              by_cases he : i' = i0
              · subst he; exact Nat.le_refl _
              · have := hg_strict (i' + 1) (i0 + 1) (by omega); dsimp only [r0]; omega
            refine ⟨h1, h2, ?_⟩
            have hiff2 := (nthOnePos_eq_iff_mod_pow2 r0 N (i' + 1) (g (i' + 1) - j) (x % 2 ^ r0) (by omega) hr'_le (Nat.le_of_lt hr0_N)).mp h3
            rw [Nat.mod_mod] at hiff2
            exact (nthOnePos_eq_iff_mod_pow2 r0 N (i' + 1) (g (i' + 1) - j) x (by omega) hr'_le (Nat.le_of_lt hr0_N)).mpr hiff2
        exact ⟨fun ⟨h0, hall⟩ => ⟨(hhit_loc i0 (Nat.le_refl _)).mp h0, fun i' hi' hc => hall i' hi' ((hhit_loc i' (Nat.le_of_lt hi')).mpr hc)⟩,
               fun ⟨h0, hall⟩ => ⟨(hhit_loc i0 (Nat.le_refl _)).mpr h0, fun i' hi' hc => hall i' hi' ((hhit_loc i' (Nat.le_of_lt hi')).mp hc)⟩⟩
      -- Decompose `x < 2^N` as `x = x_lo + x_hi * 2^r0` (`x_lo < 2^r0`, `x_hi < 2^(N - r0)`)!
      have hpowN : 2 ^ N = 2 ^ (N - r0) * 2 ^ r0 := by rw [← Nat.pow_add, show N - r0 + r0 = N by omega]
      let C_lo := sumRange (2 ^ r0) (fun x_lo => if firstHit i0 x_lo then 1 else 0)
      have hfh_cnt : sumRange (2 ^ N) (fun x => if firstHit i0 x then 1 else 0) = C_lo * 2 ^ (N - r0) := by
        rw [hpowN, sumRange_mul_decomp_undo (2 ^ (N - r0)) (2 ^ r0)]
        have h1 : sumRange (2 ^ r0) (fun x_lo => sumRange (2 ^ (N - r0)) (fun x_hi =>
              if firstHit i0 (x_lo + x_hi * 2 ^ r0) then 1 else 0)) =
            sumRange (2 ^ r0) (fun x_lo => (if firstHit i0 x_lo then 1 else 0) * 2 ^ (N - r0)) := by
          apply sumRange_congr_undo; intro x_lo hxlo
          have hcon : sumRange (2 ^ (N - r0)) (fun x_hi => if firstHit i0 (x_lo + x_hi * 2 ^ r0) then 1 else 0) =
              sumRange (2 ^ (N - r0)) (fun _ => if firstHit i0 x_lo then 1 else 0) :=
            sumRange_congr_undo fun x_hi _ => by
              have hmod : (x_lo + x_hi * 2 ^ r0) % 2 ^ r0 = x_lo := by
                rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hxlo]
              by_cases hf : firstHit i0 x_lo
              · rw [ite_eq_left_iff.mpr (fun hn => absurd ((hfh_loc _).mpr (by rwa [hmod])) hn),
                    ite_eq_left_iff.mpr (fun hn => absurd hf hn)]
              · rw [ite_eq_right_iff.mpr (fun hc => absurd (by have := (hfh_loc _).mp hc; rwa [hmod] at this) hf),
                    ite_eq_right_iff.mpr (fun hc => absurd hc hf)]
          rw [hcon, sumRange_const_undo, Nat.mul_comm]
        rw [h1, sumRange_mul_right_undo]
      rw [hfh_cnt]
      -- Split `k = 0` and `k = k' + 1` (`k' < M_lim - i0 - 1`)!
      have hM_pos : 1 ≤ M_lim - i0 := by omega
      rw [← sumRangeR_ofNat_undo, show M_lim - i0 = 1 + (M_lim - i0 - 1) by omega,
          sumRangeR_append_undo, sumRangeR_succ, sumRangeR_zero, EReal.zero_add]
      have hk0 : ofNat (sumRange (2 ^ N) (fun x => if firstHit i0 x ∧ hit (i0 + 0) x then 1 else 0)) =
          ofNat (C_lo * 2 ^ (N - r0)) := by
        rw [← hfh_cnt]; congr 1
        exact sumRange_congr_undo fun x _ => by
          rw [Nat.add_zero]
          by_cases hf : firstHit i0 x
          · rw [ite_eq_left_iff.mpr (fun hn => absurd ⟨hf, hf.1⟩ hn), ite_eq_left_iff.mpr (fun hn => absurd hf hn)]
          · rw [ite_eq_right_iff.mpr (fun hc => absurd hc.1 hf), ite_eq_right_iff.mpr (fun hc => absurd hc hf)]
      rw [hk0]
      -- For each `k' < M_lim - i0 - 1` (`k = k' + 1`): count is `≤ ofNat (C_lo * 2^(N - r0)) * negBinWeight (k'+1) r'`!
      have hk_succ : ∀ k',
          ofNat (sumRange (2 ^ N) (fun x => if firstHit i0 x ∧ hit (i0 + (1 + k')) x then 1 else 0)) ≤
            ofNat (C_lo * 2 ^ (N - r0)) *
              ((ofNat 5 / ofNat 8) * (ofNat 4 / ofNat 3) ^ (8 * (k' + 1) / 5 + 1) * (ofNat 3 / ofNat 5) ^ (k' + 1)) := by
        intro k'
        let r' := g (i0 + (1 + k') + 1) - g (i0 + 1)
        have hr'_pos : 1 ≤ r' := by
          have := hg_strict (i0 + 1) (i0 + (1 + k') + 1) (by omega); dsimp only [r']; omega
        have hr'_ub : r' ≤ 8 * (k' + 1) / 5 + 1 := by
          have h := hg_inc (i0 + 1) (k' + 1)
          rw [show i0 + 1 + (k' + 1) = i0 + (1 + k') + 1 by omega] at h; exact h
        by_cases hfit : r0 + r' < N
        · have hcnt_eq : sumRange (2 ^ N) (fun x => if firstHit i0 x ∧ hit (i0 + (1 + k')) x then 1 else 0) =
              C_lo * (binomNat (r' - 1) k' * 2 ^ (N - r0 - r')) := by
            rw [hpowN, sumRange_mul_decomp_undo (2 ^ (N - r0)) (2 ^ r0)]
            have h1 : sumRange (2 ^ r0) (fun x_lo => sumRange (2 ^ (N - r0)) (fun x_hi =>
                  if firstHit i0 (x_lo + x_hi * 2 ^ r0) ∧ hit (i0 + (1 + k')) (x_lo + x_hi * 2 ^ r0) then 1 else 0)) =
                sumRange (2 ^ r0) (fun x_lo =>
                  (if firstHit i0 x_lo then 1 else 0) * (binomNat (r' - 1) k' * 2 ^ (N - r0 - r'))) := by
              apply sumRange_congr_undo; intro x_lo hxlo
              have hmod : ∀ x_hi, (x_lo + x_hi * 2 ^ r0) % 2 ^ r0 = x_lo := fun x_hi => by
                rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hxlo]
              have hdiv : ∀ x_hi, (x_lo + x_hi * 2 ^ r0) / 2 ^ r0 = x_hi := fun x_hi => by
                rw [Nat.add_mul_div_right _ _ (pow2_pos_undo r0), Nat.div_eq_of_lt hxlo, Nat.zero_add]
              by_cases hf : firstHit i0 x_lo
              · simp only [hf, ↓reduceIte, Nat.one_mul]
                have hcon : sumRange (2 ^ (N - r0)) (fun x_hi =>
                      if firstHit i0 (x_lo + x_hi * 2 ^ r0) ∧ hit (i0 + (1 + k')) (x_lo + x_hi * 2 ^ r0) then 1 else 0) =
                    sumRange (2 ^ (N - r0)) (fun x_hi => if nthOnePos (N - r0) (k' + 1) x_hi = r' then 1 else 0) :=
                  sumRange_congr_undo fun x_hi _ => by
                    have hfh_x : firstHit i0 (x_lo + x_hi * 2 ^ r0) := (hfh_loc _).mpr (by rwa [hmod x_hi])
                    have hhit_iff : hit (i0 + (1 + k')) (x_lo + x_hi * 2 ^ r0) ↔
                        nthOnePos (N - r0) (k' + 1) x_hi = r' := by
                      have hsum_r : g (i0 + (1 + k') + 1) - j = r0 + r' := by
                        have := hg_strict (i0 + 1) (i0 + (1 + k') + 1) (by omega)
                        dsimp only [r0, r']; omega
                      have hshift := nthOnePos_add_iff_div_pow2 r0 N (i0 + 1) (k' + 1) r' (x_lo + x_hi * 2 ^ r0)
                        (by omega) (by omega) hr0_1 hr'_pos (Nat.le_of_lt hfit) hfh_x.1.2.2
                      rw [hdiv x_hi, show i0 + 1 + (k' + 1) = i0 + (1 + k') + 1 by omega] at hshift
                      dsimp only [hit]; rw [hsum_r]
                      constructor
                      · intro h; exact hshift.mp h.2.2
                      · intro h
                        have hgt : j < g (i0 + (1 + k') + 1) :=
                          Nat.lt_trans hvalid0.1 (hg_strict (i0 + 1) (i0 + (1 + k') + 1) (by omega))
                        exact ⟨hgt, hfit, hshift.mpr h⟩
                    by_cases hh : nthOnePos (N - r0) (k' + 1) x_hi = r'
                    · rw [ite_eq_left_iff.mpr (fun hn => absurd ⟨hfh_x, hhit_iff.mpr hh⟩ hn),
                          ite_eq_left_iff.mpr (fun hn => absurd hh hn)]
                    · rw [ite_eq_right_iff.mpr (fun hc => absurd (hhit_iff.mp hc.2) hh),
                          ite_eq_right_iff.mpr (fun hc => absurd hc hh)]
                rw [hcon]
                have hc := count_nthOnePos_eq_binom (N - r0) (k' + 1) r' (by omega) hr'_pos (by omega)
                rwa [Nat.add_sub_cancel] at hc
              · simp only [hf, ↓reduceIte, Nat.zero_mul]
                rw [sumRange_congr_undo (g := fun _ => 0) (fun x_hi _ =>
                  ite_eq_right fun hc => hf (by have := (hfh_loc _).mp hc.1; rwa [hmod x_hi] at this)),
                  sumRange_zero_undo]
            rw [h1, sumRange_mul_right_undo]
          rw [hcnt_eq]
          -- Express `C_lo * (binomNat (r'-1) k' * 2^(N - r0 - r')) = (C_lo * 2^(N - r0)) * negBinWeight (k'+1) r'`!
          have hrew : ofNat (C_lo * (binomNat (r' - 1) k' * 2 ^ (N - r0 - r'))) =
              ofNat (C_lo * 2 ^ (N - r0)) * negBinWeight (k' + 1) r' := by
            by_cases hkr : k' + 1 ≤ r'
            · unfold negBinWeight; simp only [hkr, ↓reduceIte, Nat.add_sub_cancel]
              have h2sp : ofNat (2 ^ (N - r0)) = ofNat (2 ^ r') * ofNat (2 ^ (N - r0 - r')) := by
                rw [← ofNat_mul, ← Nat.pow_add, show r' + (N - r0 - r') = N - r0 by omega]
              have h2r'p : (0 : EReal) < ofNat (2 ^ r') := ofNat_pos (pow2_pos_undo r')
              have hc := mul_inv_cancel (ne_of_lt h2r'p).symm
              rw [ofNat_mul, ofNat_mul, ofNat_mul, h2sp]; grind
            · unfold negBinWeight; simp only [hkr, ↓reduceIte, EReal.mul_zero]
              rw [binomNat_zero_of_lt (by omega), Nat.zero_mul, Nat.mul_zero, ofNat_zero]
          rw [hrew]
          apply mul_le_mul_of_nonneg_left _ (ofNat_nonneg _)
          have hm1 := negBinWeight_le_markov_3_4 (k := k' + 1) (r := r') (by omega) hr'_pos
          refine le_trans hm1 ?_
          have h43_ge1 : 1 ≤ ofNat 4 / ofNat 3 := by
            rw [le_div_iff (ofNat_pos (by decide : 0 < 3)), EReal.one_mul]; exact ofNat_le_iff.mpr (by decide)
          have hpow_mono : (ofNat 4 / ofNat 3) ^ r' ≤ (ofNat 4 / ofNat 3) ^ (8 * (k' + 1) / 5 + 1) := by
            have hsp : 8 * (k' + 1) / 5 + 1 = r' + (8 * (k' + 1) / 5 + 1 - r') := by omega
            conv => rhs; rw [hsp, pow_add_undo]
            have h1 : 1 ≤ (ofNat 4 / ofNat 3) ^ (8 * (k' + 1) / 5 + 1 - r') := by
              have := pow_mono_undo (le_of_lt zero_lt_one) h43_ge1 (8 * (k' + 1) / 5 + 1 - r')
              have h1p : ∀ (t : Nat), (1 : EReal) ^ t = 1 := fun t => by induction t with | zero => rfl | succ t iht => change (1 : EReal) ^ t * 1 = 1; rw [iht, EReal.mul_one]
              rwa [h1p] at this
            have h2 := mul_le_mul_of_nonneg_left h1 (pow_nonneg_undo (div_nonneg (ofNat_nonneg 4) (ofNat_nonneg 3)) r')
            rwa [EReal.mul_one] at h2
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow_mono (div_nonneg (ofNat_nonneg 5) (ofNat_nonneg 8)))
            (pow_nonneg_undo (div_nonneg (ofNat_nonneg 3) (ofNat_nonneg 5)) (k' + 1))
        · -- `r0 + r' ≥ N`, so `hit (i0 + 1 + k') x` is ALWAYS false!
          have hz : sumRange (2 ^ N) (fun x => if firstHit i0 x ∧ hit (i0 + (1 + k')) x then 1 else 0) = 0 := by
            rw [sumRange_congr_undo (g := fun _ => 0) (fun x _ => ite_eq_right_iff.mpr fun hc => by
              have hlt_N := hc.2.2.1
              have hgt := hg_strict (i0 + 1) (i0 + (1 + k') + 1) (by omega)
              dsimp only [r0, r'] at hfit; omega), sumRange_zero_undo]
          rw [hz, ofNat_zero]
          exact mul_nonneg (ofNat_nonneg _)
            (mul_nonneg (mul_nonneg (div_nonneg (ofNat_nonneg _) (ofNat_nonneg _))
              (pow_nonneg_undo (div_nonneg (ofNat_nonneg _) (ofNat_nonneg _)) _))
              (pow_nonneg_undo (div_nonneg (ofNat_nonneg _) (ofNat_nonneg _)) _))
      have hrest := sumRangeR_le (n := M_lim - i0 - 1) (fun k' _ => hk_succ k')
      rw [sumRangeR_mul_left] at hrest
      have h50 := mul_le_mul_of_nonneg_left (renewal_geom_sum_le_50 (M_lim - i0 - 1)) (ofNat_nonneg (C_lo * 2 ^ (N - r0)))
      have hcomb := EReal.add_le_add (le_refl (ofNat (C_lo * 2 ^ (N - r0)))) (le_trans hrest h50)
      have h51 : ofNat (C_lo * 2 ^ (N - r0)) + ofNat (C_lo * 2 ^ (N - r0)) * ofNat 50 =
          ofNat 51 * ofNat (C_lo * 2 ^ (N - r0)) := by
        have h51e : (ofNat 51 : EReal) = 1 + ofNat 50 := by rw [← ofNat_one, ← ofNat_add]
        rw [h51e]; grind
      rwa [h51] at hcomb
    · -- `¬ (j < g (i0 + 1) ∧ g (i0 + 1) - j < N)`, so `firstHit i0 x` is ALWAYS false!
      have hzL : sumRange (M_lim - i0) (fun k =>
            sumRange (2 ^ N) (fun x => if firstHit i0 x ∧ hit (i0 + k) x then 1 else 0)) = 0 := by
        rw [sumRange_congr_undo (g := fun _ => 0) (fun k _ => by
          rw [sumRange_congr_undo (g := fun _ => 0) (fun x _ => ite_eq_right fun h => hvalid0 ⟨h.1.1.1, h.1.1.2.1⟩),
              sumRange_zero_undo]), sumRange_zero_undo]
      rw [hzL, ofNat_zero]; exact mul_nonneg (ofNat_nonneg 51) (ofNat_nonneg _)
  -- Step 4: Sum over `i0 < M_lim` using pairwise disjointness of `firstHit i0`, and divide by `2 ^ N`!
  have hdisj_sum : sumRange M_lim (fun i0 => sumRange (2 ^ N) (fun x => if firstHit i0 x then 1 else 0)) ≤ 2 ^ N := by
    rw [sumRange_swap_undo]
    have hpt : ∀ x, x < 2 ^ N → sumRange M_lim (fun i0 => if firstHit i0 x then 1 else 0) ≤ 1 := by
      intro x _
      by_cases hex : ∃ i0, i0 < M_lim ∧ firstHit i0 x
      · obtain ⟨i0, hi0, hfh0⟩ := hex
        have hcon : sumRange M_lim (fun j0 => if firstHit j0 x then 1 else 0) =
            sumRange M_lim (fun j0 => if j0 = i0 then 1 else 0) :=
          sumRange_congr_undo fun j0 _ => by
            by_cases hj : j0 = i0
            · subst hj; rw [ite_eq_left hfh0, ite_eq_left rfl]
            · have hnot : ¬ firstHit j0 x := fun hfhj => by
                rcases Nat.lt_or_gt_of_ne hj with hlt | hgt
                · exact hfh0.2 j0 hlt hfhj.1
                · exact hfhj.2 i0 hgt hfh0.1
              rw [ite_eq_right hnot, ite_eq_right hj]
        rw [hcon, sumRange_ite_eq_undo M_lim i0 (fun _ => 1) hi0]; exact Nat.le_refl 1
      · rw [sumRange_congr_undo (g := fun _ => 0) (fun i0 hi0 => ite_eq_right (fun h => hex ⟨i0, hi0, h⟩)),
            sumRange_zero_undo]; exact Nat.zero_le 1
    calc sumRange (2 ^ N) (fun x => sumRange M_lim (fun i0 => if firstHit i0 x then 1 else 0))
        ≤ sumRange (2 ^ N) (fun _ => 1) := sumRange_le_undo hpt
      _ = 2 ^ N := by rw [sumRange_const_undo, Nat.mul_one]
  have h2N_mul : ofNat (2 ^ N) *
      sumRangeR M_lim (fun i =>
        sumRangeR R_lim (fun r =>
          if r + j = g (i + 1) then negBinWeight (i + 1) r else 0)) ≤
      ofNat 51 * ofNat (2 ^ N) := by
    rw [hLHS_eq, hpart_nat, ← sumRangeR_ofNat_undo]
    refine le_trans (sumRangeR_le fun i0 hi0 => hfiber_bd i0 hi0) ?_
    rw [sumRangeR_mul_left, sumRangeR_ofNat_undo]
    exact mul_le_mul_of_nonneg_left (ofNat_le_iff.mpr hdisj_sum) (ofNat_nonneg 51)
  have h2Np : (0 : EReal) < ofNat (2 ^ N) := ofNat_pos (pow2_pos_undo N)
  have hc2N := mul_inv_cancel (ne_of_lt h2Np).symm
  have hm := mul_le_mul_of_nonneg_right h2N_mul (inv_nonneg (le_of_lt h2Np))
  grind

/-! ### Part 2: Deterministic Syracuse Pushforward Bound & Dyadic Fubini -/

/-- Exact count of odd positive integers `n ≤ X` satisfying `P n`. -/
noncomputable def oddCountPred (P : Nat → Prop) (X : Nat) : Nat :=
  countPred (fun n => n % 2 = 1 ∧ P n) X

/-- Exact count of odd positive integers `y ≤ Y` satisfying `P y` and `y % 3^m = u`. -/
noncomputable def oddResCount (P : Nat → Prop) (m Y u : Nat) : Nat :=
  countPred (fun y => y % 2 = 1 ∧ P y ∧ y % 3 ^ m = u) Y

private theorem oddCountPred_eq_sumRange (P : Nat → Prop) (X : Nat) :
    oddCountPred P X = sumRange ((X + 1) / 2) (fun j => if P (2 * j + 1) then 1 else 0) := by
  induction X with
  | zero => rfl
  | succ X ih =>
    unfold oddCountPred at ih ⊢
    simp only [countPred, ih]
    by_cases hodd : (X + 1) % 2 = 1
    · have hdiv : (X + 1 + 1) / 2 = (X + 1) / 2 + 1 := by omega
      have hval : 2 * ((X + 1) / 2) + 1 = X + 1 := by omega
      rw [hdiv, sumRange, hval]
      split <;> split
      · omega
      · rename_i h1 h2; exact absurd h1.2 h2
      · rename_i h1 h2; exact absurd ⟨hodd, h2⟩ h1
      · omega
    · have hdiv : (X + 1 + 1) / 2 = (X + 1) / 2 := by omega
      rw [hdiv]
      split
      · rename_i h1; exact absurd h1.1 hodd
      · omega

private theorem oddCountPred_le_countPred (P : Nat → Prop) (X : Nat) :
    oddCountPred P X ≤ countPred P X := by
  induction X with
  | zero => exact Nat.le_refl 0
  | succ X ih =>
    unfold oddCountPred at ih ⊢
    simp only [countPred]
    split <;> split
    · omega
    · rename_i h1 h2; exact absurd h1.2 h2
    · omega
    · omega

private theorem oddResCount_sum_eq (P : Nat → Prop) (m Y : Nat) :
    sumRange (3 ^ m) (fun u => oddResCount P m Y u) = oddCountPred P Y := by
  induction Y with
  | zero =>
    have hz : sumRange (3 ^ m) (fun u => oddResCount P m 0 u) = sumRange (3 ^ m) (fun _ => 0) :=
      sumRange_congr_undo fun _ _ => rfl
    rw [hz, sumRange_zero_undo]; rfl
  | succ Y ih =>
    unfold oddResCount oddCountPred at ih ⊢
    simp only [countPred]
    rw [sumRange_add_undo, ih]
    congr 1
    split
    · rename_i h
      have hcon : sumRange (3 ^ m) (fun u =>
            @ite Nat ((Y + 1) % 2 = 1 ∧ P (Y + 1) ∧ (Y + 1) % 3 ^ m = u) (Classical.propDecidable _) 1 0) =
          sumRange (3 ^ m) (fun u => if u = (Y + 1) % 3 ^ m then 1 else 0) :=
        sumRange_congr_undo fun u _ => by
          by_cases hu : u = (Y + 1) % 3 ^ m
          · rw [ite_eq_left ⟨h.1, h.2, hu.symm⟩, ite_eq_left hu]
          · rw [ite_eq_right (fun hc => hu hc.2.2.symm), ite_eq_right hu]
      rw [hcon, sumRange_ite_eq_undo (3 ^ m) ((Y + 1) % 3 ^ m) (fun _ => 1) (Nat.mod_lt _ (pow3_pos_undo m))]
    · rename_i h
      rw [sumRange_congr_undo (g := fun _ => 0) (fun u _ => by
            split
            · rename_i hc; exact absurd ⟨hc.1, hc.2.1⟩ h
            · rfl),
          sumRange_zero_undo]

private theorem oddResCount_le_div_add_one (P : Nat → Prop) (m Y u : Nat) :
    oddResCount P m Y u ≤ Y / 3 ^ m + 1 := by
  have h1 : oddResCount P m Y u ≤ countPred (fun y => y % 3 ^ m = u) Y := by
    induction Y with
    | zero => exact Nat.le_refl 0
    | succ Y ih =>
      unfold oddResCount at ih ⊢; simp only [countPred]
      split <;> split
      · omega
      · rename_i ha hb; exact absurd ha.2.2 hb
      · omega
      · omega
  refine Nat.le_trans h1 ?_
  have hmod_cnt : ∀ M Y u, 1 ≤ M → countPred (fun y => y % M = u) Y ≤ Y / M + 1 := by
    intro M Y u hM
    rw [countPred_eq_sumRange_undo (fun y => y % M = u) Y]
    have hinj := sumRange_le_of_inj_undo (A := Y) (B := Y / M + 1)
      (P := fun i => (i + 1) % M = u) (Q := fun _ => True) (f := fun i => (i + 1) / M)
      (fun i hi _ => ⟨Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)), trivial⟩)
      (fun i j _ _ hpi hpj hfeq => by
        have h1 := Nat.div_add_mod (i + 1) M
        have h2 := Nat.div_add_mod (j + 1) M
        rw [hpi] at h1; rw [hpj, ← hfeq] at h2; omega)
    refine Nat.le_trans hinj ?_
    rw [sumRange_congr_undo (g := fun _ => 1) (fun _ _ => by split; rfl; rename_i hn; exact absurd trivial hn),
        sumRange_const_undo, Nat.mul_one]
    exact Nat.le_refl _
  exact hmod_cnt (3 ^ m) Y u (pow3_pos_undo m)

/-- Exact Syracuse constant bound: `syracuseConst m n < 3 ^ m * 2 ^ totalShift m n` for all odd `n`! -/
theorem syracuseConst_lt_pow3_mul_pow2 {n : Nat} (hodd : n % 2 = 1) (m : Nat) :
    syracuseConst m n < 3 ^ m * 2 ^ totalShift m n := by
  induction m with
  | zero => simp [syracuseConst, totalShift]
  | succ m ih =>
    simp only [syracuseConst, totalShift]
    have hstep1 : 1 ≤ stepV2 (iter S m n) := stepV2_ge_one (iter_S_pos_odd m hodd).2
    have hpow2 : 2 * 2 ^ totalShift m n ≤ 2 ^ (totalShift m n + stepV2 (iter S m n)) := by
      rw [Nat.pow_add, Nat.mul_comm]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hstep1)
    have h3 : 3 ^ (m + 1) = 3 * 3 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
    have h1 : 3 * syracuseConst m n + 2 ^ totalShift m n < 3 * (3 ^ m * 2 ^ totalShift m n) + 2 ^ totalShift m n := by omega
    have h2 : 3 * (3 ^ m * 2 ^ totalShift m n) + 2 ^ totalShift m n ≤ 3 ^ (m + 1) * (2 * 2 ^ totalShift m n) := by
      rw [h3]
      have hpos : 1 ≤ 3 ^ m := pow3_pos_undo m
      have hrew1 : 3 * (3 ^ m * 2 ^ totalShift m n) = 3 * 3 ^ m * 2 ^ totalShift m n := by ac_rfl
      have hrew2 : 3 * 3 ^ m * (2 * 2 ^ totalShift m n) = 2 * (3 * 3 ^ m * 2 ^ totalShift m n) := by ac_rfl
      have hge : 2 ^ totalShift m n ≤ 3 * 3 ^ m * 2 ^ totalShift m n :=
        Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) hpos)
      omega
    have h3' := Nat.mul_le_mul_left (3 ^ (m + 1)) hpow2
    exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le h1 h2) h3'

/-- Upper-endpoint scale `X_tilde m r X := (3^m * X) / 2^r + 3^m`. -/
def syrTargetScale (m r X : Nat) : Nat := (3 ^ m * X) / 2 ^ r + 3 ^ m

/-- **DETERMINISTIC SINGLE-SHIFT PUSHFORWARD INEQUALITY (`odd_single_shift_pushforward_le`)**:
    For ANY forward-`S`-invariant predicate `P`, `m ≥ 1`, `r ≥ m`, and `X : Nat`:
      `#{j < (X + 1) / 2 : P (2*j + 1) ∧ totalShift m (2*j + 1) = r} ≤ ∑_{u < 3^m} fixedShiftCount m r u * oddResCount P m (syrTargetScale m r X) u`! -/
theorem odd_single_shift_pushforward_le {P : Nat → Prop}
    (hS : ∀ n, 1 ≤ n → n % 2 = 1 → P n → P (S n))
    (m r X : Nat) :
    sumRange ((X + 1) / 2) (fun j => if P (2 * j + 1) ∧ totalShift m (2 * j + 1) = r then 1 else 0) ≤
      sumRange (3 ^ m) (fun u => fixedShiftCount m r u * oddResCount P m (syrTargetScale m r X) u) := by
  have hS_iter : ∀ t n, 1 ≤ n → n % 2 = 1 → P n → P (iter S t n) := by
    intro t; induction t with
    | zero => intro n _ _ hp; exact hp
    | succ t iht =>
      intro n hn hodd hp
      rw [iter_succ_right]
      exact hS _ (iter_S_pos_odd t hodd).1 (iter_S_pos_odd t hodd).2 (iht n hn hodd hp)
  -- Group `j < (X + 1) / 2` by `k = j % 2^r < 2^r` and `t = j / 2^r`!
  let Q := ((X + 1) / 2) / 2 ^ r + 1
  have hJ_le : (X + 1) / 2 ≤ Q * 2 ^ r := by
    dsimp only [Q]
    have hdm := Nat.div_add_mod ((X + 1) / 2) (2 ^ r)
    have hmod := Nat.mod_lt ((X + 1) / 2) (pow2_pos_undo r)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]; omega
  -- Enlarge to `j < Q * 2 ^ r` with explicit guard `2 * j + 1 ≤ X`!
  have hstep1 : sumRange ((X + 1) / 2) (fun j => if P (2 * j + 1) ∧ totalShift m (2 * j + 1) = r then 1 else 0) ≤
      sumRange (Q * 2 ^ r) (fun j => if 2 * j + 1 ≤ X ∧ P (2 * j + 1) ∧ totalShift m (2 * j + 1) = r then 1 else 0) := by
    have hsp : Q * 2 ^ r = (X + 1) / 2 + (Q * 2 ^ r - (X + 1) / 2) := by omega
    conv => rhs; arg 1; rw [hsp]
    rw [sumRange_append_undo]
    have hcon : sumRange ((X + 1) / 2) (fun j => if P (2 * j + 1) ∧ totalShift m (2 * j + 1) = r then 1 else 0) =
        sumRange ((X + 1) / 2) (fun j => if 2 * j + 1 ≤ X ∧ P (2 * j + 1) ∧ totalShift m (2 * j + 1) = r then 1 else 0) :=
      sumRange_congr_undo fun j hj => by
        have hle : 2 * j + 1 ≤ X := by omega
        by_cases h : P (2 * j + 1) ∧ totalShift m (2 * j + 1) = r
        · rw [ite_eq_left_iff.mpr (fun hn => absurd h hn), ite_eq_left_iff.mpr (fun hn => absurd ⟨hle, h⟩ hn)]
        · rw [ite_eq_right_iff.mpr (fun hc => absurd hc h), ite_eq_right_iff.mpr (fun hc => absurd hc.2 h)]
    rw [hcon]; exact Nat.le_add_right _ _
  refine Nat.le_trans hstep1 ?_
  rw [sumRange_mul_decomp_undo Q (2 ^ r)]
  -- For each `k < 2 ^ r`: if `totalShift m (2 * k + 1) ≠ r`, the inner sum is `0`;
  -- if `totalShift m (2 * k + 1) = r`, `t ↦ iter S m (2*(k + t*2^r) + 1) - 1` injects into `oddResCount`!
  have hinner : ∀ k, k < 2 ^ r →
      sumRange Q (fun t => if 2 * (k + t * 2 ^ r) + 1 ≤ X ∧ P (2 * (k + t * 2 ^ r) + 1) ∧
          totalShift m (2 * (k + t * 2 ^ r) + 1) = r then 1 else 0) ≤
        if totalShift m (2 * k + 1) = r then
          oddResCount P m (syrTargetScale m r X) (iter S m (2 * k + 1) % 3 ^ m)
        else 0 := by
    intro k hk
    by_cases hkr : totalShift m (2 * k + 1) = r
    · rw [ite_eq_left hkr]
      unfold oddResCount
      rw [countPred_eq_sumRange_undo]
      have hcon_lhs : sumRange Q (fun t => if 2 * (k + t * 2 ^ r) + 1 ≤ X ∧ P (2 * (k + t * 2 ^ r) + 1) ∧
            totalShift m (2 * (k + t * 2 ^ r) + 1) = r then 1 else 0) =
          sumRange Q (fun t => @ite Nat (2 * (k + t * 2 ^ r) + 1 ≤ X ∧ P (2 * (k + t * 2 ^ r) + 1) ∧
            totalShift m (2 * (k + t * 2 ^ r) + 1) = r) (Classical.propDecidable _) 1 0) :=
        sumRange_congr_undo fun t _ => by split <;> rfl
      rw [hcon_lhs]
      refine sumRange_le_of_inj_undo
        (P := fun t => 2 * (k + t * 2 ^ r) + 1 ≤ X ∧ P (2 * (k + t * 2 ^ r) + 1) ∧
            totalShift m (2 * (k + t * 2 ^ r) + 1) = r)
        (Q := fun y => (y + 1) % 2 = 1 ∧ P (y + 1) ∧ (y + 1) % 3 ^ m = iter S m (2 * k + 1) % 3 ^ m)
        (f := fun t => iter S m (2 * (k + t * 2 ^ r) + 1) - 1) ?_ ?_
      · intro t _ ht
        have hlift := odd_lift_totalShift_iter (n := m) (k := k) (s := r) (t := t) (by omega)
        rw [Nat.mul_comm (2 ^ r) t] at hlift
        have hpos_odd := iter_S_pos_odd m (n := 2 * (k + t * 2 ^ r) + 1) (by omega)
        have hsucc : iter S m (2 * (k + t * 2 ^ r) + 1) - 1 + 1 = iter S m (2 * (k + t * 2 ^ r) + 1) := by omega
        -- Bound `iter S m n ≤ syrTargetScale m r X` via `syracuse_orbit_eq` & `syracuseConst_lt_pow3_mul_pow2`!
        have horb := syracuse_orbit_eq m (n := 2 * (k + t * 2 ^ r) + 1) (by omega)
        have hclt := syracuseConst_lt_pow3_mul_pow2 (n := 2 * (k + t * 2 ^ r) + 1) (by omega) m
        rw [ht.2.2] at horb hclt
        have hle_X : 2 ^ r * iter S m (2 * (k + t * 2 ^ r) + 1) < 3 ^ m * X + 3 ^ m * 2 ^ r := by
          have h1 : 3 ^ m * (2 * (k + t * 2 ^ r) + 1) ≤ 3 ^ m * X := Nat.mul_le_mul_left _ ht.1
          omega
        have hy_le : iter S m (2 * (k + t * 2 ^ r) + 1) ≤ syrTargetScale m r X := by
          unfold syrTargetScale
          have hdm := Nat.div_add_mod (3 ^ m * X) (2 ^ r)
          have hmod := Nat.mod_lt (3 ^ m * X) (pow2_pos_undo r)
          have hmul : 2 ^ r * iter S m (2 * (k + t * 2 ^ r) + 1) < 2 ^ r * ((3 ^ m * X) / 2 ^ r + 3 ^ m + 1) := by
            conv => rhs; rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_comm (2 ^ r) (3 ^ m)]
            omega
          have hlt2 := Nat.lt_of_mul_lt_mul_left hmul
          omega
        refine ⟨by omega, ?_, ?_, ?_⟩
        · rw [hsucc]; exact hpos_odd.2
        · rw [hsucc]; exact hS_iter m _ (by omega) (by omega) ht.2.1
        · rw [hsucc, hlift.2, Nat.mul_assoc, Nat.mul_comm (3 ^ m), Nat.add_mul_mod_self_right]
      · intro t1 t2 _ _ _ _ hfeq
        have hpos1 := (iter_S_pos_odd m (n := 2 * (k + t1 * 2 ^ r) + 1) (by omega)).1
        have hpos2 := (iter_S_pos_odd m (n := 2 * (k + t2 * 2 ^ r) + 1) (by omega)).1
        have heq : iter S m (2 * (k + t1 * 2 ^ r) + 1) = iter S m (2 * (k + t2 * 2 ^ r) + 1) := by omega
        have hl1 := (odd_lift_totalShift_iter (n := m) (k := k) (s := r) (t := t1) (by omega)).2
        have hl2 := (odd_lift_totalShift_iter (n := m) (k := k) (s := r) (t := t2) (by omega)).2
        rw [Nat.mul_comm (2 ^ r) t1] at hl1; rw [Nat.mul_comm (2 ^ r) t2] at hl2
        rw [hl1, hl2] at heq
        have hmul : 3 ^ m * 2 ^ (r + 1 - totalShift m (2 * k + 1)) * t1 =
            3 ^ m * 2 ^ (r + 1 - totalShift m (2 * k + 1)) * t2 := by omega
        exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (pow3_pos_undo m) (pow2_pos_undo _)) hmul
    · rw [ite_eq_right hkr]
      have hz : sumRange Q (fun t => if 2 * (k + t * 2 ^ r) + 1 ≤ X ∧ P (2 * (k + t * 2 ^ r) + 1) ∧
            totalShift m (2 * (k + t * 2 ^ r) + 1) = r then 1 else 0) = 0 := by
        rw [sumRange_congr_undo (g := fun _ => 0) (fun t _ => ite_eq_right fun ht => by
          have hmod : (2 * (k + t * 2 ^ r) + 1) % 2 ^ (r + 1) = (2 * k + 1) % 2 ^ (r + 1) := by
            have hrew : 2 * (k + t * 2 ^ r) + 1 = (2 * k + 1) + t * 2 ^ (r + 1) := by
              rw [Nat.pow_succ]; grind
            rw [hrew, Nat.add_mul_mod_self_right]
          have hts := (iter_S_totalShift_of_mod_pow2 (n := m) (B := r + 1)
            (by omega) (by omega) hmod (by omega)).1
          exact hkr (hts.trans ht.2.2)), sumRange_zero_undo]
      rw [hz]; exact Nat.le_refl 0
  refine Nat.le_trans (sumRange_le_undo hinner) ?_
  -- Group `k < 2 ^ r` by residue `u = iter S m (2 * k + 1) % 3 ^ m < 3 ^ m` and apply `exactSyrCount_eq_fixedShiftCount`!
  have hgroup : sumRange (2 ^ r) (fun k =>
        if totalShift m (2 * k + 1) = r then
          oddResCount P m (syrTargetScale m r X) (iter S m (2 * k + 1) % 3 ^ m)
        else 0) =
      sumRange (3 ^ m) (fun u =>
        exactSyrCount m r u * oddResCount P m (syrTargetScale m r X) u) := by
    have hrow : ∀ k, k < 2 ^ r →
        (if totalShift m (2 * k + 1) = r then
          oddResCount P m (syrTargetScale m r X) (iter S m (2 * k + 1) % 3 ^ m) else 0) =
        sumRange (3 ^ m) (fun u =>
          if totalShift m (2 * k + 1) = r ∧ iter S m (2 * k + 1) % 3 ^ m = u then
            oddResCount P m (syrTargetScale m r X) u else 0) := by
      intro k _
      by_cases hkr : totalShift m (2 * k + 1) = r
      · rw [ite_eq_left_iff.mpr (fun hn => absurd hkr hn)]
        have hcon : sumRange (3 ^ m) (fun u =>
              if totalShift m (2 * k + 1) = r ∧ iter S m (2 * k + 1) % 3 ^ m = u then
                oddResCount P m (syrTargetScale m r X) u else 0) =
            sumRange (3 ^ m) (fun u => if u = iter S m (2 * k + 1) % 3 ^ m then
              oddResCount P m (syrTargetScale m r X) u else 0) :=
          sumRange_congr_undo fun u _ => by
            by_cases hu : u = iter S m (2 * k + 1) % 3 ^ m
            · rw [ite_eq_left_iff.mpr (fun hn => absurd ⟨hkr, hu.symm⟩ hn), ite_eq_left_iff.mpr (fun hn => absurd hu hn)]
            · rw [ite_eq_right_iff.mpr (fun hc => absurd hc.2.symm hu), ite_eq_right_iff.mpr (fun hc => absurd hc hu)]
        rw [hcon, sumRange_ite_eq_undo (3 ^ m) _ _ (Nat.mod_lt _ (pow3_pos_undo m))]
      · rw [ite_eq_right hkr]
        symm
        rw [sumRange_congr_undo (g := fun _ => 0) (fun u _ => ite_eq_right (fun hc => hkr hc.1)),
            sumRange_zero_undo]
    rw [sumRange_congr_undo hrow, sumRange_swap_undo]
    apply sumRange_congr_undo; intro u _
    unfold exactSyrCount
    rw [← sumRange_mul_right_undo]
    apply sumRange_congr_undo; intro k _
    split <;> simp
  rw [hgroup]
  apply Nat.le_of_eq
  exact sumRange_congr_undo fun u hu => by rw [exactSyrCount_eq_fixedShiftCount m r u hu]

/-- Deterministic outside-band tail count for odd `n ≤ X`:
    `#{j < (X+1)/2 : totalShift m (2*j+1) ≤ 5*m/3 ∨ totalShift m (2*j+1) > 5*m/2} ≤ X * (1 - negBinBandMass m) + 2^(5*m/2 + 1)`! -/
theorem odd_tail_band_count_le {m X : Nat} (hm : 1 ≤ m) :
    ofNat (sumRange ((X + 1) / 2) (fun j =>
      if 5 * m / 3 < totalShift m (2 * j + 1) ∧ totalShift m (2 * j + 1) ≤ 5 * m / 2 then 0 else 1)) ≤
      ofNat X * (1 - negBinBandMass m (5 * m / 3) (5 * m / 2)) + ofNat (2 ^ (5 * m / 2)) := by
  let R1 := 5 * m / 3
  let R2 := 5 * m / 2
  let Q := ((X + 1) / 2) / 2 ^ R2 + 1
  have hJ_le : (X + 1) / 2 ≤ Q * 2 ^ R2 := by
    dsimp only [Q]
    have hdm := Nat.div_add_mod ((X + 1) / 2) (2 ^ R2)
    have hmod := Nat.mod_lt ((X + 1) / 2) (pow2_pos_undo R2)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]; omega
  -- Enlarge to `Q` full blocks of `2 ^ R2`, and count inside EACH block `q < Q`!
  have henl : sumRange ((X + 1) / 2) (fun j =>
        if R1 < totalShift m (2 * j + 1) ∧ totalShift m (2 * j + 1) ≤ R2 then 0 else 1) ≤
      sumRange (Q * 2 ^ R2) (fun j =>
        if R1 < totalShift m (2 * j + 1) ∧ totalShift m (2 * j + 1) ≤ R2 then 0 else 1) := by
    have hsp : Q * 2 ^ R2 = (X + 1) / 2 + (Q * 2 ^ R2 - (X + 1) / 2) := by omega
    conv => rhs; arg 1; rw [hsp]
    rw [sumRange_append_undo]; exact Nat.le_add_right _ _
  -- Inside EVERY block `q * 2^R2 + j` (`j < 2^R2`), the number of GOOD `j` (`R1 < totalShift ≤ R2`) equals
  -- `∑_{r = R1 + 1}^{R2} 2^(R2 - r) * binomNat (r - 1) (m - 1)` via `block_syrCount_exact`!
  let goodBlockCount : Nat := sumRange (R2 - R1) (fun i =>
    2 ^ (R2 - (R1 + 1 + i)) * binomNat (R1 + 1 + i - 1) (m - 1))
  have hblock_bad : ∀ q,
      sumRange (2 ^ R2) (fun j =>
        if R1 < totalShift m (2 * (q * 2 ^ R2 + j) + 1) ∧ totalShift m (2 * (q * 2 ^ R2 + j) + 1) ≤ R2 then 0 else 1) +
      goodBlockCount = 2 ^ R2 := by
    intro q
    -- First show `∑_{j < 2^R2} 1_{R1 < ts ≤ R2} = goodBlockCount`!
    have hgood_eq : sumRange (2 ^ R2) (fun j =>
          if R1 < totalShift m (2 * (q * 2 ^ R2 + j) + 1) ∧ totalShift m (2 * (q * 2 ^ R2 + j) + 1) ≤ R2 then 1 else 0) =
        goodBlockCount := by
      -- Express `∑_{j < 2^R2} 1_{ts ≤ R2}` and `∑_{j < 2^R2} 1_{ts ≤ R1}` via `block_syrCount_exact`!
      have htot_K : ∀ K, K ≤ R2 →
          sumRange (2 ^ R2) (fun j => if totalShift m (2 * (q * 2 ^ R2 + j) + 1) ≤ K then 1 else 0) =
            sumRange (K + 1) (fun s => 2 ^ (R2 - s) * compCount m s) := by
        intro K hKR
        -- Split `2 ^ R2 = 2 ^ (R2 - K) * 2 ^ K` into sub-blocks of size `2 ^ K`!
        have hpow : 2 ^ R2 = 2 ^ (R2 - K) * 2 ^ K := by rw [← Nat.pow_add, show R2 - K + K = R2 by omega]
        have hsub : ∀ q', sumRange (2 ^ K) (fun j => if totalShift m (2 * (q' * 2 ^ K + j) + 1) ≤ K then 1 else 0) =
            sumRange (K + 1) (fun s => 2 ^ (K - s) * compCount m s) := by
          intro q'
          have hrow : ∀ j, j < 2 ^ K →
              (if totalShift m (2 * (q' * 2 ^ K + j) + 1) ≤ K then 1 else 0) =
              sumRange (3 ^ m) (fun u =>
                if totalShift m (2 * (q' * 2 ^ K + j) + 1) ≤ K ∧ iter S m (2 * (q' * 2 ^ K + j) + 1) % 3 ^ m = u then 1 else 0) := by
            intro j _
            by_cases h : totalShift m (2 * (q' * 2 ^ K + j) + 1) ≤ K
            · rw [ite_eq_left_iff.mpr (fun hn => absurd h hn)]
              have hc : sumRange (3 ^ m) (fun u =>
                    if totalShift m (2 * (q' * 2 ^ K + j) + 1) ≤ K ∧ iter S m (2 * (q' * 2 ^ K + j) + 1) % 3 ^ m = u then 1 else 0) =
                  sumRange (3 ^ m) (fun u => if u = iter S m (2 * (q' * 2 ^ K + j) + 1) % 3 ^ m then 1 else 0) :=
                sumRange_congr_undo fun u _ => by
                  by_cases hu : u = iter S m (2 * (q' * 2 ^ K + j) + 1) % 3 ^ m
                  · rw [ite_eq_left_iff.mpr (fun hn => absurd ⟨h, hu.symm⟩ hn), ite_eq_left_iff.mpr (fun hn => absurd hu hn)]
                  · rw [ite_eq_right_iff.mpr (fun hc => absurd hc.2.symm hu), ite_eq_right_iff.mpr (fun hc => absurd hc hu)]
              rw [hc, sumRange_ite_eq_undo (3 ^ m) _ (fun _ => 1) (Nat.mod_lt _ (pow3_pos_undo m))]
            · rw [ite_eq_right h]
              symm
              rw [sumRange_congr_undo (g := fun _ => 0) (fun u _ => ite_eq_right (fun hc => h hc.1)), sumRange_zero_undo]
          rw [sumRange_congr_undo hrow, sumRange_swap_undo]
          have h1 : sumRange (3 ^ m) (fun u => sumRange (2 ^ K) (fun j =>
                if totalShift m (2 * (q' * 2 ^ K + j) + 1) ≤ K ∧ iter S m (2 * (q' * 2 ^ K + j) + 1) % 3 ^ m = u then 1 else 0)) =
              sumRange (3 ^ m) (fun u => sumRange (K + 1) (fun s => 2 ^ (K - s) * fixedShiftCount m s u)) :=
            sumRange_congr_undo fun u hu => block_syrCount_exact hu
          rw [h1, sumRange_swap_undo]
          apply sumRange_congr_undo; intro s _
          rw [sumRange_mul_left_undo]; rfl
        -- Sum over `t < 2 ^ (R2 - K)` sub-blocks!
        have hdecomp : sumRange (2 ^ R2) (fun j => if totalShift m (2 * (q * 2 ^ R2 + j) + 1) ≤ K then 1 else 0) =
            sumRange (2 ^ (R2 - K)) (fun t => sumRange (2 ^ K) (fun j0 =>
              if totalShift m (2 * ((q * 2 ^ (R2 - K) + t) * 2 ^ K + j0) + 1) ≤ K then 1 else 0)) := by
          rw [hpow]
          -- Decompose `j < 2^(R2-K) * 2^K` as `j = t * 2^K + j0`!
          have hblock_dec : ∀ A B (f : Nat → Nat),
              sumRange (A * B) f = sumRange A (fun t => sumRange B (fun j0 => f (t * B + j0))) := by
            intro A B f; induction A with
            | zero => simp [sumRange]
            | succ A ihA =>
              rw [Nat.succ_mul, sumRange_append_undo, ihA, sumRange]
          rw [hblock_dec]
          apply sumRange_congr_undo; intro t _; apply sumRange_congr_undo; intro j0 _
          congr 2; congr 1; congr 1
          rw [Nat.add_mul, Nat.mul_assoc, ← hpow, Nat.add_assoc]
        rw [hdecomp]
        have hcon : sumRange (2 ^ (R2 - K)) (fun t => sumRange (2 ^ K) (fun j0 =>
              if totalShift m (2 * ((q * 2 ^ (R2 - K) + t) * 2 ^ K + j0) + 1) ≤ K then 1 else 0)) =
            sumRange (2 ^ (R2 - K)) (fun _ => sumRange (K + 1) (fun s => 2 ^ (K - s) * compCount m s)) :=
          sumRange_congr_undo fun t _ => hsub _
        rw [hcon, sumRange_const_undo, ← sumRange_mul_left_undo]
        apply sumRange_congr_undo; intro s hs
        rw [← Nat.mul_assoc, ← Nat.pow_add, show R2 - K + (K - s) = R2 - s by omega]
      have h1 := htot_K R1 (by dsimp only [R1, R2]; omega)
      have h2 := htot_K R2 (Nat.le_refl R2)
      have hsplit_j : sumRange (2 ^ R2) (fun j => if totalShift m (2 * (q * 2 ^ R2 + j) + 1) ≤ R1 then 1 else 0) +
          sumRange (2 ^ R2) (fun j => if R1 < totalShift m (2 * (q * 2 ^ R2 + j) + 1) ∧ totalShift m (2 * (q * 2 ^ R2 + j) + 1) ≤ R2 then 1 else 0) =
          sumRange (2 ^ R2) (fun j => if totalShift m (2 * (q * 2 ^ R2 + j) + 1) ≤ R2 then 1 else 0) := by
        rw [← sumRange_add_undo]
        apply sumRange_congr_undo; intro j _
        by_cases hle1 : totalShift m (2 * (q * 2 ^ R2 + j) + 1) ≤ R1
        · have hle2 : totalShift m (2 * (q * 2 ^ R2 + j) + 1) ≤ R2 := by dsimp only [R1, R2] at *; omega
          have hnot : ¬ (R1 < totalShift m (2 * (q * 2 ^ R2 + j) + 1) ∧ totalShift m (2 * (q * 2 ^ R2 + j) + 1) ≤ R2) := by omega
          rw [ite_eq_left_iff.mpr (fun hn => absurd hle1 hn), ite_eq_right_iff.mpr (fun hc => absurd hc hnot),
              ite_eq_left_iff.mpr (fun hn => absurd hle2 hn)]
        · by_cases hle2 : totalShift m (2 * (q * 2 ^ R2 + j) + 1) ≤ R2
          · have hmid : R1 < totalShift m (2 * (q * 2 ^ R2 + j) + 1) ∧ totalShift m (2 * (q * 2 ^ R2 + j) + 1) ≤ R2 := by omega
            rw [ite_eq_right_iff.mpr (fun hc => absurd hc hle1), ite_eq_left_iff.mpr (fun hn => absurd hmid hn),
                ite_eq_left_iff.mpr (fun hn => absurd hle2 hn)]
          · have hnot : ¬ (R1 < totalShift m (2 * (q * 2 ^ R2 + j) + 1) ∧ totalShift m (2 * (q * 2 ^ R2 + j) + 1) ≤ R2) := by omega
            rw [ite_eq_right_iff.mpr (fun hc => absurd hc hle1), ite_eq_right_iff.mpr (fun hc => absurd hc hnot),
                ite_eq_right_iff.mpr (fun hc => absurd hc hle2)]
      have hsplit_s : sumRange (R2 + 1) (fun s => 2 ^ (R2 - s) * compCount m s) =
          sumRange (R1 + 1) (fun s => 2 ^ (R2 - s) * compCount m s) + goodBlockCount := by
        rw [show R2 + 1 = (R1 + 1) + (R2 - R1) by dsimp only [R1, R2]; omega, sumRange_append_undo]
        congr 1; dsimp only [goodBlockCount]
        apply sumRange_congr_undo; intro i _
        rw [compCount_eq_binom hm (by omega)]
      rw [h1, h2, hsplit_s] at hsplit_j; omega
    rw [← hgood_eq, ← sumRange_add_undo]
    rw [sumRange_congr_undo (g := fun _ => 1) (fun j _ => by split <;> omega), sumRange_const_undo, Nat.mul_one]
  -- Convert `2^R2 - goodBlockCount = 2^R2 * (1 - negBinBandMass m R1 R2)` and sum over `Q` blocks!
  have hblock_dec : sumRange (Q * 2 ^ R2) (fun j =>
        if R1 < totalShift m (2 * j + 1) ∧ totalShift m (2 * j + 1) ≤ R2 then 0 else 1) =
      Q * (2 ^ R2 - goodBlockCount) := by
    have hdec : ∀ A B (f : Nat → Nat),
        sumRange (A * B) f = sumRange A (fun t => sumRange B (fun j0 => f (t * B + j0))) := by
      intro A B f; induction A with
      | zero => simp [sumRange]
      | succ A ihA => rw [Nat.succ_mul, sumRange_append_undo, ihA, sumRange]
    rw [hdec]
    have hcon : sumRange Q (fun q => sumRange (2 ^ R2) (fun j =>
          if R1 < totalShift m (2 * (q * 2 ^ R2 + j) + 1) ∧ totalShift m (2 * (q * 2 ^ R2 + j) + 1) ≤ R2 then 0 else 1)) =
        sumRange Q (fun _ => 2 ^ R2 - goodBlockCount) :=
      sumRange_congr_undo fun q _ => by have := hblock_bad q; omega
    rw [hcon, sumRange_const_undo]
  have hQ_le : Q * (2 ^ R2 - goodBlockCount) ≤ ((X + 1) / 2) / 2 ^ R2 * (2 ^ R2 - goodBlockCount) + 2 ^ R2 := by
    dsimp only [Q]; rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add_left (Nat.sub_le _ _) _
  have htot_nat := Nat.le_trans henl (by rw [hblock_dec]; exact hQ_le)
  have hR := ofNat_le_iff.mpr htot_nat
  rw [ofNat_add, ofNat_mul] at hR
  refine le_trans hR (EReal.add_le_add ?_ (le_refl _))
  -- Show `ofNat (((X+1)/2) / 2^R2) * ofNat (2^R2 - goodBlockCount) ≤ ofNat X * (1 - negBinBandMass m R1 R2)`!
  have hband_eq : ofNat goodBlockCount = ofNat (2 ^ R2) * negBinBandMass m R1 R2 := by
    unfold negBinBandMass; dsimp only [goodBlockCount]
    rw [← sumRangeR_ofNat_undo, ← sumRangeR_mul_left]
    apply sumRangeR_congr; intro i hi
    have hmr : m ≤ R1 + 1 + i := by dsimp only [R1]; omega
    unfold negBinWeight; simp only [hmr, ↓reduceIte]
    have hpow : ofNat (2 ^ R2) = ofNat (2 ^ (R2 - (R1 + 1 + i))) * ofNat (2 ^ (R1 + 1 + i)) := by
      rw [← ofNat_mul, ← Nat.pow_add, show R2 - (R1 + 1 + i) + (R1 + 1 + i) = R2 by omega]
    have h2p : (0 : EReal) < ofNat (2 ^ (R1 + 1 + i)) := ofNat_pos (pow2_pos_undo _)
    have hc := mul_inv_cancel (ne_of_lt h2p).symm
    rw [ofNat_mul, hpow]; grind
  have hgood_le : goodBlockCount ≤ 2 ^ R2 := by have := hblock_bad 0; omega
  have hdiff_eq : ofNat (2 ^ R2 - goodBlockCount) = ofNat (2 ^ R2) * (1 - negBinBandMass m R1 R2) := by
    have hadd : (2 ^ R2 - goodBlockCount) + goodBlockCount = 2 ^ R2 := Nat.sub_add_cancel hgood_le
    have hRadd : ofNat (2 ^ R2 - goodBlockCount) + ofNat goodBlockCount = ofNat (2 ^ R2) := by
      rw [← ofNat_add, hadd]
    rw [hband_eq] at hRadd; grind
  rw [hdiff_eq]
  have hQ_mul : ofNat (((X + 1) / 2) / 2 ^ R2) * ofNat (2 ^ R2) ≤ ofNat X := by
    rw [← ofNat_mul]; apply ofNat_le_iff.mpr
    have h1 : ((X + 1) / 2) / 2 ^ R2 * 2 ^ R2 ≤ (X + 1) / 2 := Nat.div_mul_le_self _ _
    have h2 : (X + 1) / 2 ≤ X := by omega
    exact Nat.le_trans h1 h2
  have hnn : 0 ≤ 1 - negBinBandMass m R1 R2 := by
    have h1 : ofNat goodBlockCount ≤ ofNat (2 ^ R2) := ofNat_le_iff.mpr hgood_le
    rw [hband_eq] at h1
    have h2p : (0 : EReal) < ofNat (2 ^ R2) := ofNat_pos (pow2_pos_undo R2)
    have hc := mul_inv_cancel (ne_of_lt h2p).symm
    have hm' := mul_le_mul_of_nonneg_left h1 (inv_nonneg (le_of_lt h2p))
    rw [← EReal.mul_assoc, EReal.mul_comm (inv (ofNat (2 ^ R2))) (ofNat (2 ^ R2)), hc, EReal.one_mul] at hm'
    grind
  have hm' := mul_le_mul_of_nonneg_right hQ_mul hnn
  grind

/-- **SINGLE-STEP NATURAL-DENSITY PUSHFORWARD MASTER BOUND (`odd_nat_density_step_le`)**:
    For ANY forward-`S`-invariant `P`, `1 ≤ M ≤ m`, and `X ≥ 2 ^ (3 * m)`:
      `oddCountPred P X / X ≤ 9*(3125/3456)^(m/3) + inv(2^(m/2)) + 4 * syrFixedTVTrunc M m (5*m/2 + 1)
                            + 2 * 3^M * ∑_{r ∈ (5m/3, 5m/2]} negBinWeight m r * (oddCountPred P (syrTargetScale m r X) / syrTargetScale m r X)`! -/
theorem odd_nat_density_step_le {P : Nat → Prop}
    (hS : ∀ n, 1 ≤ n → n % 2 = 1 → P n → P (S n))
    {M m X : Nat} (hM : 1 ≤ M) (hMm : M ≤ m) (hX : 2 ^ (3 * m) ≤ X) :
    ofNat (oddCountPred P X) / ofNat X ≤
      ofNat 9 * (ofNat 3125 / ofNat 3456) ^ (m / 3) +
      inv (ofNat (2 ^ (m / 2))) +
      ofNat 4 * syrFixedTVTrunc M m (5 * m / 2 + 1) +
      ofNat 2 * ofNat (3 ^ M) *
        sumRangeR (5 * m / 2 - 5 * m / 3) (fun i =>
          let r := 5 * m / 3 + 1 + i
          negBinWeight m r * (ofNat (oddCountPred P (syrTargetScale m r X)) / ofNat (syrTargetScale m r X))) := by
  have hm1 : 1 ≤ m := by omega
  have hXpos : 1 ≤ X := Nat.le_trans (pow2_pos_undo (3 * m)) hX
  have hXp : (0 : EReal) < ofNat X := ofNat_pos hXpos
  let R1 := 5 * m / 3
  let R2 := 5 * m / 2
  -- Split `oddCountPred P X` into outside-band tail + inside-band sum over `r ∈ (R1, R2]`!
  have hsplit_nat : oddCountPred P X ≤
      sumRange ((X + 1) / 2) (fun j => if R1 < totalShift m (2 * j + 1) ∧ totalShift m (2 * j + 1) ≤ R2 then 0 else 1) +
      sumRange (R2 - R1) (fun i =>
        sumRange ((X + 1) / 2) (fun j => if P (2 * j + 1) ∧ totalShift m (2 * j + 1) = R1 + 1 + i then 1 else 0)) := by
    rw [oddCountPred_eq_sumRange, sumRange_swap_undo, ← sumRange_add_undo]
    apply sumRange_le_undo; intro j _
    by_cases hband : R1 < totalShift m (2 * j + 1) ∧ totalShift m (2 * j + 1) ≤ R2
    · rw [ite_eq_left_iff.mpr (fun hn => absurd hband hn), Nat.zero_add]
      by_cases hp : P (2 * j + 1)
      · rw [ite_eq_left_iff.mpr (fun hn => absurd hp hn)]
        let i0 := totalShift m (2 * j + 1) - (R1 + 1)
        have hi0 : i0 < R2 - R1 := by dsimp only [i0]; omega
        have hcon : sumRange (R2 - R1) (fun i => if P (2 * j + 1) ∧ totalShift m (2 * j + 1) = R1 + 1 + i then 1 else 0) =
            sumRange (R2 - R1) (fun i => if i = i0 then 1 else 0) :=
          sumRange_congr_undo fun i _ => by
            by_cases he : i = i0
            · rw [ite_eq_left_iff.mpr (fun hn => absurd ⟨hp, by dsimp only [i0] at he; omega⟩ hn),
                  ite_eq_left_iff.mpr (fun hn => absurd he hn)]
            · rw [ite_eq_right_iff.mpr (fun hc => absurd (by dsimp only [i0]; omega) he),
                  ite_eq_right_iff.mpr (fun hc => absurd hc he)]
        rw [hcon, sumRange_ite_eq_undo (R2 - R1) i0 (fun _ => 1) hi0]; exact Nat.le_refl 1
      · rw [ite_eq_right_iff.mpr (fun hc => absurd hc hp)]; exact Nat.zero_le _
    · rw [ite_eq_right_iff.mpr (fun hc => absurd hc hband)]; split <;> omega
  -- Apply `odd_tail_band_count_le` and `odd_single_shift_pushforward_le`, then divide by `ofNat X`!
  have h1 := ofNat_le_iff.mpr hsplit_nat
  have h1_rhs : ofNat (sumRange (R2 - R1) (fun i =>
        sumRange ((X + 1) / 2) (fun j => if P (2 * j + 1) ∧ totalShift m (2 * j + 1) = R1 + 1 + i then 1 else 0))) =
      sumRangeR (R2 - R1) (fun i =>
        ofNat (sumRange ((X + 1) / 2) (fun j => if P (2 * j + 1) ∧ totalShift m (2 * j + 1) = R1 + 1 + i then 1 else 0))) :=
    (sumRangeR_ofNat_undo _ _).symm
  rw [ofNat_add, h1_rhs] at h1
  have htail := odd_tail_band_count_le (m := m) (X := X) hm1
  have hmain : sumRangeR (R2 - R1) (fun i =>
        ofNat (sumRange ((X + 1) / 2) (fun j => if P (2 * j + 1) ∧ totalShift m (2 * j + 1) = R1 + 1 + i then 1 else 0))) ≤
      sumRangeR (R2 - R1) (fun i =>
        let r := R1 + 1 + i
        sumRangeR (3 ^ m) (fun u => ofNat (fixedShiftCount m r u) * ofNat (oddResCount P m (syrTargetScale m r X) u))) := by
    apply sumRangeR_le; intro i _
    have hp := ofNat_le_iff.mpr (odd_single_shift_pushforward_le hS m (R1 + 1 + i) X)
    have hcon : ofNat (sumRange (3 ^ m) (fun u => fixedShiftCount m (R1 + 1 + i) u * oddResCount P m (syrTargetScale m (R1 + 1 + i) X) u)) =
        sumRangeR (3 ^ m) (fun u => ofNat (fixedShiftCount m (R1 + 1 + i) u) * ofNat (oddResCount P m (syrTargetScale m (R1 + 1 + i) X) u)) := by
      rw [← sumRangeR_ofNat_undo]
      exact sumRangeR_congr fun u _ => ofNat_mul _ _
    rwa [hcon] at hp
  have hcomb := le_trans h1 (EReal.add_le_add htail hmain)
  have hdiv := mul_le_mul_of_nonneg_right hcomb (inv_nonneg (le_of_lt hXp))
  rw [← div_eq_mul_inv] at hdiv
  refine le_trans hdiv ?_
  rw [EReal.add_mul, EReal.add_mul]
  -- Term A: `(X * (1 - negBinBandMass)) / X ≤ 9 * (3125/3456)^(m/3)`!
  have hA : ofNat X * (1 - negBinBandMass m R1 R2) * inv (ofNat X) ≤
      ofNat 9 * (ofNat 3125 / ofNat 3456) ^ (m / 3) := by
    have hcX := mul_inv_cancel (ne_of_lt hXp).symm
    have heq : ofNat X * (1 - negBinBandMass m R1 R2) * inv (ofNat X) = 1 - negBinBandMass m R1 R2 := by grind
    rw [heq]; exact one_sub_negBinBandMass_le hm1
  -- Term B: `2^R2 / X ≤ 2^R2 / 2^(3*m) ≤ inv (2^(m/2))`!
  have hB : ofNat (2 ^ R2) * inv (ofNat X) ≤ inv (ofNat (2 ^ (m / 2))) := by
    have hnat : 2 ^ R2 * 2 ^ (m / 2) ≤ X := by
      rw [← Nat.pow_add]
      exact Nat.le_trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by dsimp only [R2]; omega)) hX
    have hR := ofNat_le_iff.mpr hnat
    rw [ofNat_mul] at hR
    have h2p : (0 : EReal) < ofNat (2 ^ (m / 2)) := ofNat_pos (pow2_pos_undo _)
    have hcX := mul_inv_cancel (ne_of_lt hXp).symm
    have hc2 := mul_inv_cancel (ne_of_lt h2p).symm
    have hm' := mul_le_mul_of_nonneg_right hR (mul_nonneg (inv_nonneg (le_of_lt hXp)) (inv_nonneg (le_of_lt h2p)))
    grind
  -- Term C: for each `r = R1 + 1 + i` (`i < R2 - R1`), apply `syrFixedTVAt M m r`!
  have hC : sumRangeR (R2 - R1) (fun i =>
        let r := R1 + 1 + i
        sumRangeR (3 ^ m) (fun u => ofNat (fixedShiftCount m r u) * ofNat (oddResCount P m (syrTargetScale m r X) u))) *
        inv (ofNat X) ≤
      ofNat 4 * syrFixedTVTrunc M m (R2 + 1) +
      ofNat 2 * ofNat (3 ^ M) *
        sumRangeR (R2 - R1) (fun i =>
          let r := R1 + 1 + i
          negBinWeight m r * (ofNat (oddCountPred P (syrTargetScale m r X)) / ofNat (syrTargetScale m r X))) := by
    rw [← sumRangeR_mul_right]
    -- Bound each `i < R2 - R1` term by `4 * syrFixedTVAt M m r + 2 * 3^M * negBinWeight m r * (oddCountPred / Y)`!
    have hterm_i : ∀ i, i < R2 - R1 →
        let r := R1 + 1 + i
        sumRangeR (3 ^ m) (fun u => ofNat (fixedShiftCount m r u) * ofNat (oddResCount P m (syrTargetScale m r X) u)) *
          inv (ofNat X) ≤
        ofNat 4 * syrFixedTVAt M m r +
        ofNat 2 * ofNat (3 ^ M) *
          (negBinWeight m r * (ofNat (oddCountPred P (syrTargetScale m r X)) / ofNat (syrTargetScale m r X))) := by
      intro i hi
      dsimp only
      let r := R1 + 1 + i
      let Y := syrTargetScale m r X
      have hr_lo : R1 < r := by dsimp only [r]; omega
      have hr_hi : r ≤ R2 := by dsimp only [r]; omega
      have hmr : m ≤ r := by dsimp only [r, R1]; omega
      have h2r_le_X : 2 ^ r ≤ X :=
        Nat.le_trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by dsimp only [R2] at hr_hi; omega)) hX
      have hY_ge_3m : 3 ^ m ≤ Y := Nat.le_add_left _ _
      have hY_pos : 1 ≤ Y := Nat.le_trans (pow3_pos_undo m) hY_ge_3m
      have hYp : (0 : EReal) < ofNat Y := ofNat_pos hY_pos
      -- Key scale sandwich: `2 ^ r * Y ≤ 2 * 3 ^ m * X` ⇒ `inv X ≤ 2 * 3^m * inv (2^r) * inv Y`!
      have h2rY_le : 2 ^ r * Y ≤ 2 * (3 ^ m * X) := by
        dsimp only [Y, syrTargetScale]
        rw [Nat.mul_add]
        have h1 : 2 ^ r * ((3 ^ m * X) / 2 ^ r) ≤ 3 ^ m * X := Nat.mul_div_le (3 ^ m * X) (2 ^ r)
        have h2 : 2 ^ r * 3 ^ m ≤ 3 ^ m * X := by rw [Nat.mul_comm (2 ^ r)]; exact Nat.mul_le_mul_left _ h2r_le_X
        omega
      have hinvX_le : inv (ofNat X) ≤ ofNat 2 * ofNat (3 ^ m) * inv (ofNat (2 ^ r)) * inv (ofNat Y) := by
        have hR := ofNat_le_iff.mpr h2rY_le
        rw [ofNat_mul, ofNat_mul, ofNat_mul] at hR
        have h2rp : (0 : EReal) < ofNat (2 ^ r) := ofNat_pos (pow2_pos_undo r)
        have hcX := mul_inv_cancel (ne_of_lt hXp).symm
        have hc2r := mul_inv_cancel (ne_of_lt h2rp).symm
        have hcY := mul_inv_cancel (ne_of_lt hYp).symm
        have hm' := mul_le_mul_of_nonneg_right hR
          (mul_nonneg (inv_nonneg (le_of_lt hXp)) (mul_nonneg (inv_nonneg (le_of_lt h2rp)) (inv_nonneg (le_of_lt hYp))))
        grind
      -- Define local residue density `δ u := ofNat (3^m) * ofNat (oddResCount P m Y u) * inv (ofNat Y)`!
      let δ : Nat → EReal := fun u => ofNat (3 ^ m) * ofNat (oddResCount P m Y u) * inv (ofNat Y)
      have hδ_nn : ∀ u, 0 ≤ δ u := fun _ =>
        mul_nonneg (mul_nonneg (ofNat_nonneg _) (ofNat_nonneg _)) (inv_nonneg (le_of_lt hYp))
      have hδ_le2 : ∀ u, δ u ≤ ofNat 2 := by
        intro u
        have hrc := oddResCount_le_div_add_one P m Y u
        have hnat : 3 ^ m * oddResCount P m Y u ≤ 2 * Y := by
          have h1 : 3 ^ m * oddResCount P m Y u ≤ 3 ^ m * (Y / 3 ^ m + 1) := Nat.mul_le_mul_left _ hrc
          have h2 : 3 ^ m * (Y / 3 ^ m) ≤ Y := Nat.mul_div_le Y (3 ^ m)
          rw [Nat.mul_add, Nat.mul_one] at h1; omega
        have hR := ofNat_le_iff.mpr hnat
        rw [ofNat_mul, ofNat_mul] at hR
        have hcY := mul_inv_cancel (ne_of_lt hYp).symm
        have hm' := mul_le_mul_of_nonneg_right hR (inv_nonneg (le_of_lt hYp))
        dsimp only [δ]; grind
      have hstep_invX : sumRangeR (3 ^ m) (fun u => ofNat (fixedShiftCount m r u) * ofNat (oddResCount P m Y u)) *
            inv (ofNat X) ≤
          ofNat 2 * (inv (ofNat (2 ^ r)) * sumRangeR (3 ^ m) (fun u => ofNat (fixedShiftCount m r u) * δ u)) := by
        have h1 := mul_le_mul_of_nonneg_left hinvX_le
          (sumRangeR_nonneg (n := 3 ^ m) (f := fun u => ofNat (fixedShiftCount m r u) * ofNat (oddResCount P m Y u))
            fun _ _ => mul_nonneg (ofNat_nonneg _) (ofNat_nonneg _))
        refine le_trans h1 ?_
        rw [← sumRangeR_mul_right, ← sumRangeR_mul_left, ← sumRangeR_mul_left]
        apply le_of_eq_undo
        apply sumRangeR_congr; intro u _
        dsimp only [δ]; grind
      refine le_trans hstep_invX ?_
      -- Split `ofNat (fixedShiftCount m r u)` into `(fixedShiftCount - liftedMargin) + liftedMargin`!
      have hsplit_u : inv (ofNat (2 ^ r)) * sumRangeR (3 ^ m) (fun u => ofNat (fixedShiftCount m r u) * δ u) ≤
          ofNat 2 * syrFixedTVAt M m r +
          ofNat (3 ^ M) * (negBinWeight m r * (ofNat (oddCountPred P Y) / ofNat Y)) := by
        have hpt : ∀ u, ofNat (fixedShiftCount m r u) * δ u ≤
            ofNat 2 * (ofNat (fixedShiftCount m r u) -
              ofNat (fixedShiftMargin M m r (u % 3 ^ M)) / ofNat (3 ^ (m - M))).abs +
            (ofNat (fixedShiftMargin M m r (u % 3 ^ M)) / ofNat (3 ^ (m - M))) * δ u := by
          intro u
          have hdiff_le : (ofNat (fixedShiftCount m r u) -
                ofNat (fixedShiftMargin M m r (u % 3 ^ M)) / ofNat (3 ^ (m - M))) * δ u ≤
              ofNat 2 * (ofNat (fixedShiftCount m r u) -
                ofNat (fixedShiftMargin M m r (u % 3 ^ M)) / ofNat (3 ^ (m - M))).abs := by
            have h1 := le_abs_self (ofNat (fixedShiftCount m r u) -
              ofNat (fixedShiftMargin M m r (u % 3 ^ M)) / ofNat (3 ^ (m - M)))
            have h2 := mul_le_mul h1 (hδ_le2 u) (hδ_nn u) (abs_nonneg _)
            grind
          grind
        have hsum_pt := sumRangeR_le (n := 3 ^ m) fun u _ => hpt u
        rw [sumRangeR_add, sumRangeR_mul_left] at hsum_pt
        have hmul := mul_le_mul_of_nonneg_left hsum_pt (inv_nonneg (ofNat_nonneg (2 ^ r)))
        rw [EReal.mul_add] at hmul
        refine le_trans hmul (EReal.add_le_add ?_ ?_)
        · unfold syrFixedTVAt; grind
        · -- Bound the lifted-margin term!
          -- For every `w < 3^M`, `fixedShiftMargin M m r w ≤ sumRange (3^m) (fixedShiftCount m r) = binomNat (r - 1) (m - 1)`!
          have hmar_le : ∀ w, w < 3 ^ M → fixedShiftMargin M m r w ≤ binomNat (r - 1) (m - 1) := by
            intro w hw
            have hsum_all : sumRange (3 ^ M) (fun w' => fixedShiftMargin M m r w') = binomNat (r - 1) (m - 1) := by
              unfold fixedShiftMargin
              have hN : 3 ^ m = 3 ^ (m - M) * 3 ^ M := by
                rw [← Nat.pow_add, show m - M + M = m by omega]
              have h1 : sumRange (3 ^ m) (fixedShiftCount m r) =
                  sumRange (3 ^ M) (fun w' => sumRange (3 ^ (m - M)) (fun q => fixedShiftCount m r (w' + q * 3 ^ M))) := by
                rw [hN, sumRange_mul_decomp_undo (3 ^ (m - M)) (3 ^ M)]
              rw [← h1, sumRange_fixedShiftCount hm1 (by omega)]
            rw [← hsum_all]
            have hsing : fixedShiftMargin M m r w =
                sumRange (3 ^ M) (fun w' => if w' = w then fixedShiftMargin M m r w' else 0) :=
              (sumRange_ite_eq_undo (3 ^ M) w (fun w' => fixedShiftMargin M m r w') hw).symm
            rw [hsing]
            exact sumRange_le_undo fun w' _ => by split <;> omega
          have h2nd : inv (ofNat (2 ^ r)) *
                sumRangeR (3 ^ m) (fun u => (ofNat (fixedShiftMargin M m r (u % 3 ^ M)) / ofNat (3 ^ (m - M))) * δ u) ≤
              inv (ofNat (2 ^ r)) *
                ((ofNat (binomNat (r - 1) (m - 1)) / ofNat (3 ^ (m - M))) * sumRangeR (3 ^ m) δ) := by
            apply mul_le_mul_of_nonneg_left _ (inv_nonneg (ofNat_nonneg _))
            rw [← sumRangeR_mul_left]
            apply sumRangeR_le; intro u _
            apply mul_le_mul_of_nonneg_right _ (hδ_nn u)
            apply mul_le_mul_of_nonneg_right (ofNat_le_iff.mpr (hmar_le (u % 3 ^ M) (Nat.mod_lt _ (pow3_pos_undo M))))
              (inv_nonneg (ofNat_nonneg _))
          refine le_trans h2nd ?_
          -- `sumRangeR (3^m) δ = 3^m * oddCountPred P Y / Y`, and `3^m / 3^(m - M) = 3^M`!
          have hsum_δ : sumRangeR (3 ^ m) δ = ofNat (3 ^ m) * ofNat (oddCountPred P Y) * inv (ofNat Y) := by
            dsimp only [δ]
            have h1 : sumRangeR (3 ^ m) (fun u => ofNat (3 ^ m) * ofNat (oddResCount P m Y u) * inv (ofNat Y)) =
                ofNat (3 ^ m) * (sumRangeR (3 ^ m) (fun u => ofNat (oddResCount P m Y u)) * inv (ofNat Y)) := by
              rw [← sumRangeR_mul_right, ← sumRangeR_mul_left]
              exact sumRangeR_congr fun u _ => by grind
            rw [h1, sumRangeR_ofNat_undo, oddResCount_sum_eq]; grind
          rw [hsum_δ]
          unfold negBinWeight; simp only [hmr, ↓reduceIte]
          have h3pow : ofNat (3 ^ m) = ofNat (3 ^ M) * ofNat (3 ^ (m - M)) := by
            rw [← ofNat_mul, ← Nat.pow_add, show M + (m - M) = m by omega]
          have h3dp : (0 : EReal) < ofNat (3 ^ (m - M)) := ofNat_pos (pow3_pos_undo (m - M))
          have hc3d := mul_inv_cancel (ne_of_lt h3dp).symm
          rw [h3pow, div_eq_mul_inv, div_eq_mul_inv]
          have hcanc : inv (ofNat (3 ^ (m - M))) * (ofNat (3 ^ M) * ofNat (3 ^ (m - M))) = ofNat (3 ^ M) := by grind
          have hmid : (ofNat (binomNat (r - 1) (m - 1)) * inv (ofNat (3 ^ (m - M)))) *
                (ofNat (3 ^ M) * ofNat (3 ^ (m - M)) * ofNat (oddCountPred P Y) * inv (ofNat Y)) =
              ofNat (3 ^ M) * (ofNat (binomNat (r - 1) (m - 1)) * (ofNat (oddCountPred P Y) * inv (ofNat Y))) := by
            have h1 : (ofNat (binomNat (r - 1) (m - 1)) * inv (ofNat (3 ^ (m - M)))) *
                  (ofNat (3 ^ M) * ofNat (3 ^ (m - M)) * ofNat (oddCountPred P Y) * inv (ofNat Y)) =
                ofNat (binomNat (r - 1) (m - 1)) *
                  (inv (ofNat (3 ^ (m - M))) * (ofNat (3 ^ M) * ofNat (3 ^ (m - M)))) *
                  (ofNat (oddCountPred P Y) * inv (ofNat Y)) := by grind
            rw [h1, hcanc]; grind
          rw [hmid]
          apply le_of_eq_undo; grind
      have hmul2 := mul_le_mul_of_nonneg_left hsplit_u (ofNat_nonneg 2)
      rw [EReal.mul_add] at hmul2
      have h4 : (ofNat 2 : EReal) * ofNat 2 = ofNat 4 := by rw [← ofNat_mul]
      have hrew : ofNat 2 * (ofNat 2 * syrFixedTVAt M m r) = ofNat 4 * syrFixedTVAt M m r := by rw [← EReal.mul_assoc, h4]
      rw [hrew] at hmul2; grind
    refine le_trans (sumRangeR_le fun i hi => hterm_i i hi) ?_
    rw [sumRangeR_add, sumRangeR_mul_left, sumRangeR_mul_left]
    apply EReal.add_le_add _ (le_refl _)
    apply mul_le_mul_of_nonneg_left _ (ofNat_nonneg 4)
    -- `∑_{i < R2 - R1} syrFixedTVAt M m (R1 + 1 + i) ≤ syrFixedTVTrunc M m (R2 + 1)`!
    unfold syrFixedTVTrunc
    have hsp : R2 + 1 = (R1 + 1) + (R2 - R1) := by dsimp only [R1, R2]; omega
    conv => rhs; arg 1; rw [hsp]
    rw [sumRangeR_append_undo]
    have hnn := sumRangeR_nonneg (n := R1 + 1) (f := fun r => syrFixedTVAt M m r) (fun _ _ => syrFixedTVAt_nonneg _ _ _)
    grind
  rw [EReal.add_assoc (ofNat 9 * (ofNat 3125 / ofNat 3456) ^ (m / 3) + inv (ofNat (2 ^ (m / 2))))]
  exact EReal.add_le_add (EReal.add_le_add hA hB) hC
where
  le_of_eq_undo {a b : EReal} (h : a = b) : a ≤ b := by rw [h]; exact le_refl _

/-- **EXACT PURE-`Nat` DYADIC FUBINI INEQUALITY (`dyadic_countPred_sum_le_two_logNum`)**:
    For EVERY predicate `P : Nat → Prop` and EVERY `J : Nat`:
      `∑_{j < J} countPred P (2^(j + 1) - 1) * 2^(J - j) ≤ 2 * logNum P J`! -/
theorem dyadic_countPred_sum_le_two_logNum (P : Nat → Prop) (J : Nat) :
    sumRange J (fun j => countPred P (2 ^ (j + 1) - 1) * 2 ^ (J - j)) ≤ 2 * logNum P J := by
  -- First prove exact dyadic shell partition: `countPred P (2^(j + 1) - 1) = ∑_{i ≤ j} shellCount P i`!
  have hpart : ∀ j, countPred P (2 ^ (j + 1) - 1) = sumRange (j + 1) (fun i => shellCount P i) := by
    intro j; induction j with
    | zero =>
      simp only [Nat.zero_add, Nat.pow_one, sumRange, Nat.zero_add]
      unfold shellCount; simp only [Nat.pow_zero, countPred]
      by_cases hp : P 1 <;> simp [hp]
    | succ j ih =>
      rw [sumRange, ← ih]
      have hcount_add : ∀ a b, countPred P (a + b) = countPred P a + sumRange b (fun i => if P (a + 1 + i) then 1 else 0) := by
        intro a b; induction b with
        | zero => simp [sumRange]
        | succ b ihb =>
          rw [← Nat.add_assoc, countPred, sumRange, ihb, Nat.add_assoc, show a + b + 1 = a + 1 + b by omega]
      have htop : 2 ^ (j + 1 + 1) - 1 = (2 ^ (j + 1) - 1) + 2 ^ (j + 1) := by
        rw [Nat.pow_succ]; have := pow2_pos_undo (j + 1); omega
      rw [htop, hcount_add, shellCount_eq_sumRange]
      congr 1
      apply sumRange_congr_undo; intro i _
      have hpos : 1 ≤ 2 ^ (j + 1) := pow2_pos_undo (j + 1)
      rw [show 2 ^ (j + 1) - 1 + 1 + i = 2 ^ (j + 1) + i by omega]
  -- Swap `0 ≤ i ≤ j < J`: `∑_{j < J} (∑_{i ≤ j} f i) * 2^(J - j) = ∑_{i < J} f i * (∑_{k < J - i} 2^(J - (i + k)))`!
  have hswap_tri : ∀ (N : Nat) (f : Nat → Nat),
      sumRange N (fun j => sumRange (j + 1) f * 2 ^ (N - j)) ≤
        2 * sumRange N (fun i => f i * 2 ^ (N - i)) := by
    intro N f
    have htri : sumRange N (fun j => sumRange (j + 1) f * 2 ^ (N - j)) =
        sumRange N (fun i => f i * sumRange (N - i) (fun k => 2 ^ (N - (i + k)))) := by
      have h1 : ∀ M, sumRange M (fun j => sumRange (j + 1) (fun i => f i * 2 ^ (N - j))) =
          sumRange M (fun i => f i * sumRange (M - i) (fun k => 2 ^ (N - (i + k)))) := by
        intro M; induction M with
        | zero => simp [sumRange]
        | succ M ihM =>
          have hL : sumRange (M + 1) (fun j => sumRange (j + 1) (fun i => f i * 2 ^ (N - j))) =
              sumRange M (fun j => sumRange (j + 1) (fun i => f i * 2 ^ (N - j))) +
              (sumRange M (fun i => f i * 2 ^ (N - M)) + f M * 2 ^ (N - M)) := rfl
          have hR : sumRange (M + 1) (fun i => f i * sumRange (M + 1 - i) (fun k => 2 ^ (N - (i + k)))) =
              sumRange M (fun i => f i * sumRange (M + 1 - i) (fun k => 2 ^ (N - (i + k)))) +
              f M * sumRange (M + 1 - M) (fun k => 2 ^ (N - (M + k))) := rfl
          have h1term : sumRange (M + 1 - M) (fun k => 2 ^ (N - (M + k))) = 2 ^ (N - M) := by
            rw [show M + 1 - M = 1 by omega, sumRange, sumRange, Nat.zero_add, Nat.add_zero]
          rw [hL, hR, ihM, h1term, ← Nat.add_assoc, ← sumRange_add_undo]
          congr 1
          apply sumRange_congr_undo; intro i hi
          rw [show M + 1 - i = (M - i) + 1 by omega, sumRange, Nat.mul_add, show i + (M - i) = M by omega]
      have hcon : sumRange N (fun j => sumRange (j + 1) f * 2 ^ (N - j)) =
          sumRange N (fun j => sumRange (j + 1) (fun i => f i * 2 ^ (N - j))) :=
        sumRange_congr_undo fun j _ => (sumRange_mul_right_undo (j + 1) _ f).symm
      rw [hcon, h1 N]
    rw [htri, ← sumRange_mul_left_undo]
    apply sumRange_le_undo; intro i hi
    have hgeom2 : ∀ L, sumRange L (fun k => 2 ^ (L - k)) ≤ 2 * 2 ^ L := by
      intro L; induction L with
      | zero => simp [sumRange]
      | succ L ihL =>
        rw [show L + 1 = 1 + L by omega, sumRange_append_undo, sumRange, sumRange, Nat.zero_add, Nat.sub_zero]
        have hcon : sumRange L (fun k => 2 ^ (1 + L - (1 + k))) = sumRange L (fun k => 2 ^ (L - k)) :=
          sumRange_congr_undo fun k _ => by congr 1; omega
        rw [hcon, show 1 + L = L + 1 by omega, Nat.pow_succ]; omega
    have hcon_i : sumRange (N - i) (fun k => 2 ^ (N - (i + k))) = sumRange (N - i) (fun k => 2 ^ (N - i - k)) :=
      sumRange_congr_undo fun k _ => by congr 1; omega
    rw [hcon_i, show 2 * (f i * 2 ^ (N - i)) = f i * (2 * 2 ^ (N - i)) by ac_rfl]
    exact Nat.mul_le_mul_left (f i) (hgeom2 (N - i))
  have hcon : sumRange J (fun j => countPred P (2 ^ (j + 1) - 1) * 2 ^ (J - j)) =
      sumRange J (fun j => sumRange (j + 1) (fun i => shellCount P i) * 2 ^ (J - j)) :=
    sumRange_congr_undo fun j _ => by rw [hpart j]
  rw [hcon]; exact hswap_tri J (shellCount P)

/-- **HEADLINE QUANTITATIVE LOG-TO-NATURAL MASTER INEQUALITY (`odd_nat_density_le_log_density_of_S_inv`)**:
    There exists a universal constant `C_tv > 0` (INDEPENDENT of `P`!) such that for EVERY
    forward-`S`-invariant predicate `P : Nat → Prop`, EVERY `M ≥ 1`, and EVERY `X ≥ 2 ^ (6 * M + 18)`:
      `oddCountPred P X / X ≤ 9*(3125/3456)^(M/3) + inv(2^(M/2)) + 4 * (C_tv / M)
                            + 2448 * 3^M * (logNum P (bitLenNat X + 2) / ((bitLenNat X + 2) * 2^(bitLenNat X + 2)))`! -/
theorem odd_nat_density_le_log_density_of_S_inv :
    ∃ C_tv : EReal, 0 < C_tv ∧
      ∀ (P : Nat → Prop), (∀ n, 1 ≤ n → n % 2 = 1 → P n → P (S n)) →
        ∀ M X : Nat, 1 ≤ M → 2 ^ (6 * M + 18) ≤ X →
          ofNat (oddCountPred P X) / ofNat X ≤
            ofNat 9 * (ofNat 3125 / ofNat 3456) ^ (M / 3) +
            inv (ofNat (2 ^ (M / 2))) +
            ofNat 4 * (C_tv / ofNat M) +
            ofNat (2448 * 3 ^ M) *
              (ofNat (logNum P (bitLenNat X + 2)) /
                (ofNat (bitLenNat X + 2) * ofNat (2 ^ (bitLenNat X + 2)))) := by
  obtain ⟨C_tv, hCtv_pos, htv_bd⟩ := syrFixedTVTrunc_uniform_inv_unconditional
  refine ⟨C_tv, hCtv_pos, fun P hS M X hM hX => ?_⟩
  have hXpos : 1 ≤ X := Nat.le_trans (pow2_pos_undo _) hX
  let J := bitLenNat X + 2
  have hbl_ge : 6 * M + 19 ≤ bitLenNat X := by
    have h1 := bitLenNat_mono hX; rwa [bitLenNat_pow2] at h1
  let m_max := (bitLenNat X - 1) / 3
  let K := m_max - M + 1
  have hm_max_ge : 2 * M + 6 ≤ m_max := by dsimp only [m_max]; omega
  have hK_pos : 1 ≤ K := by dsimp only [K]; omega
  -- Key lower bound on `K`: `J ≤ 6 * K`!
  have hJ_le_6K : J ≤ 6 * K := by dsimp only [J, K, m_max]; omega
  -- For EVERY `t < K`, `m := M + t` satisfies `M ≤ m ≤ m_max`, so `2 ^ (3 * m) ≤ X`!
  have hstep_t : ∀ t, t < K →
      ofNat (oddCountPred P X) / ofNat X ≤
        ofNat 9 * (ofNat 3125 / ofNat 3456) ^ (M / 3) +
        inv (ofNat (2 ^ (M / 2))) +
        ofNat 4 * (C_tv / ofNat M) +
        ofNat 2 * ofNat (3 ^ M) *
          sumRangeR (5 * (M + t) / 2 - 5 * (M + t) / 3) (fun i =>
            let r := 5 * (M + t) / 3 + 1 + i
            negBinWeight (M + t) r *
              (ofNat (oddCountPred P (syrTargetScale (M + t) r X)) / ofNat (syrTargetScale (M + t) r X))) := by
    intro t ht
    let m := M + t
    have hm_le : 3 * m ≤ bitLenNat X - 1 := by dsimp only [m, K, m_max] at *; omega
    have h23m : 2 ^ (3 * m) ≤ X :=
      Nat.le_trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hm_le) (pow2_bitLenNat_sub_one_le hXpos)
    have hbase := odd_nat_density_step_le hS hM (by dsimp only [m]; omega) h23m
    refine le_trans hbase (EReal.add_le_add (EReal.add_le_add (EReal.add_le_add ?_ ?_) ?_) (le_refl _))
    · -- `(3125/3456)^(m/3) ≤ (3125/3456)^(M/3)`!
      apply mul_le_mul_of_nonneg_left _ (ofNat_nonneg 9)
      have hq_nn : (0 : EReal) ≤ ofNat 3125 / ofNat 3456 := div_nonneg (ofNat_nonneg _) (ofNat_nonneg _)
      have hq_le1 : ofNat 3125 / ofNat 3456 ≤ 1 := by
        rw [div_le_iff (ofNat_pos (by decide : 0 < 3456)), EReal.one_mul]; exact ofNat_le_iff.mpr (by decide)
      have hsp : m / 3 = M / 3 + (m / 3 - M / 3) := by dsimp only [m]; omega
      rw [hsp, pow_add_undo]
      have hrem_le1 : (ofNat 3125 / ofNat 3456) ^ (m / 3 - M / 3) ≤ 1 := by
        have h := pow_mono_undo hq_nn hq_le1 (m / 3 - M / 3)
        have h1p : ∀ (s : Nat), (1 : EReal) ^ s = 1 := fun s => by induction s with | zero => rfl | succ s ihs => change (1 : EReal) ^ s * 1 = 1; rw [ihs, EReal.mul_one]
        rwa [h1p] at h
      have hm' := mul_le_mul_of_nonneg_left hrem_le1 (pow_nonneg_undo hq_nn (M / 3))
      rwa [EReal.mul_one] at hm'
    · -- `inv (2^(m/2)) ≤ inv (2^(M/2))`!
      exact inv_le_inv (ofNat_pos (pow2_pos_undo _))
        (ofNat_le_iff.mpr (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by dsimp only [m]; omega)))
    · -- `4 * syrFixedTVTrunc M m (5*m/2 + 1) ≤ 4 * (C_tv / M)`!
      apply mul_le_mul_of_nonneg_left _ (ofNat_nonneg 4)
      have htv := htv_bd M m (5 * m / 2 + 1) hM (by dsimp only [m]; omega)
      have hMp : (0 : EReal) < ofNat M := ofNat_pos hM
      have hcM := mul_inv_cancel (ne_of_lt hMp).symm
      have hm' := mul_le_mul_of_nonneg_right htv (inv_nonneg (le_of_lt hMp))
      rw [div_eq_mul_inv]; grind
  -- Sum over `t < K` and divide by `K`!
  have hsum_K := sumRangeR_le (n := K) hstep_t
  rw [sumRangeR_const, sumRangeR_add, sumRangeR_const, sumRangeR_mul_left] at hsum_K
  -- Now bin the double sum over `(t < K, i < 5*(M+t)/2 - 5*(M+t)/3)` by dyadic level `j < J`!
  let R_lim := 5 * m_max / 2 + 1
  have hbin_double :
      sumRangeR K (fun t =>
        sumRangeR (5 * (M + t) / 2 - 5 * (M + t) / 3) (fun i =>
          let r := 5 * (M + t) / 3 + 1 + i
          negBinWeight (M + t) r *
            (ofNat (oddCountPred P (syrTargetScale (M + t) r X)) / ofNat (syrTargetScale (M + t) r X)))) ≤
      ofNat 102 *
        sumRangeR J (fun j => ofNat (countPred P (2 ^ (j + 1) - 1)) / ofNat (2 ^ j)) := by
    -- For each `t < K` and `i`, let `m = M + t`, `r = 5m/3 + 1 + i`, `Y = syrTargetScale m r X`, `j = bitLenNat Y - 1`.
    -- We proved: (1) `j < J`, (2) `oddCountPred P Y / Y ≤ countPred P (2^(j+1) - 1) / 2^j`,
    -- (3) `r + j = a_m` OR `r + j = a_m + 1` where `a_m = bitLenNat (3^m * X) - 1`!
    have hpt_bin : ∀ t, t < K →
        sumRangeR (5 * (M + t) / 2 - 5 * (M + t) / 3) (fun i =>
          let r := 5 * (M + t) / 3 + 1 + i
          negBinWeight (M + t) r *
            (ofNat (oddCountPred P (syrTargetScale (M + t) r X)) / ofNat (syrTargetScale (M + t) r X))) ≤
        sumRangeR J (fun j =>
          (sumRangeR R_lim (fun r =>
              if r + j = bitLenNat (3 ^ (M + t) * X) - 1 then negBinWeight (M + t) r else 0) +
           sumRangeR R_lim (fun r =>
              if r + j = (bitLenNat (3 ^ (M + t) * X) - 1) + 1 then negBinWeight (M + t) r else 0)) *
          (ofNat (countPred P (2 ^ (j + 1) - 1)) / ofNat (2 ^ j))) := by
      intro t ht
      let m := M + t
      have hm_le_max : m ≤ m_max := by dsimp only [m, K]; omega
      have hm1 : 1 ≤ m := by dsimp only [m]; omega
      have h23m : 2 ^ (3 * m) ≤ X :=
        Nat.le_trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by dsimp only [m, K, m_max] at *; omega))
          (pow2_bitLenNat_sub_one_le hXpos)
      -- First embed `i < 5m/2 - 5m/3` into `r < R_lim`!
      have hterm_r : ∀ i, i < 5 * m / 2 - 5 * m / 3 →
          let r := 5 * m / 3 + 1 + i
          negBinWeight m r * (ofNat (oddCountPred P (syrTargetScale m r X)) / ofNat (syrTargetScale m r X)) ≤
            sumRangeR J (fun j =>
              ((if r + j = bitLenNat (3 ^ m * X) - 1 then negBinWeight m r else 0) +
               (if r + j = (bitLenNat (3 ^ m * X) - 1) + 1 then negBinWeight m r else 0)) *
              (ofNat (countPred P (2 ^ (j + 1) - 1)) / ofNat (2 ^ j))) := by
        intro i hi
        dsimp only
        let r := 5 * m / 3 + 1 + i
        let Y := syrTargetScale m r X
        have hr_lo : 5 * m / 3 < r := by dsimp only [r]; omega
        have hr_hi : r ≤ 5 * m / 2 := by dsimp only [r]; omega
        have h3m_lt_2r : 3 ^ m < 2 ^ r := by
          have h1 : (3 ^ m) ^ 3 < (2 ^ r) ^ 3 := by
            rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm m 3, Nat.mul_comm r 3]
            have h27 : 3 ^ (3 * m) ≤ 2 ^ (5 * m) := by
              rw [Nat.pow_mul, Nat.pow_mul]
              exact Nat.pow_le_pow_left (by decide : 3 ^ 3 ≤ 2 ^ 5) m
            have h53 : 5 * m < 3 * r := by dsimp only [r] at *; omega
            exact Nat.lt_of_le_of_lt h27 (Nat.pow_lt_pow_right (by decide : 1 < 2) h53)
          by_cases hge : 2 ^ r ≤ 3 ^ m
          · have := Nat.pow_le_pow_left hge 3; omega
          · omega
        have h2r_le_X : 2 ^ r ≤ X :=
          Nat.le_trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)) h23m
        have hY_pos : 1 ≤ Y := Nat.le_trans (pow3_pos_undo m) (Nat.le_add_left _ _)
        -- Sandwich: `3^m * X < 2^r * Y ≤ 2 * (3^m * X)`!
        have hsand_lo : 3 ^ m * X < 2 ^ r * Y := by
          dsimp only [Y, syrTargetScale]
          have hdm := Nat.div_add_mod (3 ^ m * X) (2 ^ r)
          have hmod := Nat.mod_lt (3 ^ m * X) (pow2_pos_undo r)
          rw [Nat.mul_add]; have h3r : 2 ^ r ≤ 2 ^ r * 3 ^ m := Nat.le_mul_of_pos_right _ (pow3_pos_undo m); omega
        have hsand_hi : 2 ^ r * Y ≤ 2 * (3 ^ m * X) := by
          dsimp only [Y, syrTargetScale]
          rw [Nat.mul_add]
          have h1 : 2 ^ r * ((3 ^ m * X) / 2 ^ r) ≤ 3 ^ m * X := Nat.mul_div_le _ _
          have h2 : 2 ^ r * 3 ^ m ≤ 3 ^ m * X := by rw [Nat.mul_comm (2 ^ r)]; exact Nat.mul_le_mul_left _ h2r_le_X
          omega
        let j0 := bitLenNat Y - 1
        have hblY : 1 ≤ bitLenNat Y := bitLenNat_pos hY_pos
        have hj0_lo : 2 ^ j0 ≤ Y := pow2_bitLenNat_sub_one_le hY_pos
        have hj0_hi : Y < 2 ^ (j0 + 1) := by
          have := lt_pow2_bitLenNat Y; rwa [show bitLenNat Y = j0 + 1 by dsimp only [j0]; omega] at this
        -- Check `j0 < J`: `Y < 2 * X < 2 ^ (bitLenNat X + 1)` ⇒ `bitLenNat Y ≤ bitLenNat X + 1 < J`!
        have hj0_lt_J : j0 < J := by
          have hY_lt : Y < 2 ^ (bitLenNat X + 1) := by
            have h1 : 2 ^ r * Y < 2 ^ r * (2 * X) := by
              have h32 : 2 * (3 ^ m * X) < 2 * (2 ^ r * X) :=
                Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right h3m_lt_2r hXpos) (by decide)
              rw [show 2 * (2 ^ r * X) = 2 ^ r * (2 * X) by ac_rfl] at h32
              exact Nat.lt_of_le_of_lt hsand_hi h32
            have hY2X : Y < 2 * X := Nat.lt_of_mul_lt_mul_left h1
            have hXbl : X < 2 ^ bitLenNat X := lt_pow2_bitLenNat X
            rw [Nat.pow_succ, Nat.mul_comm]; omega
          have hbl_le := bitLenNat_le_of_lt_pow2 hY_lt
          dsimp only [j0, J]; omega
        -- Check `r + j0 = a_m ∨ r + j0 = a_m + 1` where `a_m := bitLenNat (3^m * X) - 1`!
        let a_m := bitLenNat (3 ^ m * X) - 1
        have hbla : 1 ≤ bitLenNat (3 ^ m * X) := bitLenNat_pos (Nat.mul_pos (pow3_pos_undo m) hXpos)
        have ha_lo : 2 ^ a_m ≤ 3 ^ m * X := pow2_bitLenNat_sub_one_le (Nat.mul_pos (pow3_pos_undo m) hXpos)
        have ha_hi : 3 ^ m * X < 2 ^ (a_m + 1) := by
          have := lt_pow2_bitLenNat (3 ^ m * X); rwa [show bitLenNat (3 ^ m * X) = a_m + 1 by dsimp only [a_m]; omega] at this
        have hrj_cases : r + j0 = a_m ∨ r + j0 = a_m + 1 := by
          have hlo1 : 2 ^ a_m < 2 ^ (r + j0 + 1) := by
            rw [Nat.add_assoc r j0 1, Nat.pow_add 2 r (j0 + 1)]
            exact Nat.lt_of_le_of_lt ha_lo (Nat.lt_trans hsand_lo (Nat.mul_lt_mul_of_pos_left hj0_hi (pow2_pos_undo r)))
          have hhi1 : 2 ^ (r + j0) < 2 ^ (a_m + 2) := by
            rw [Nat.pow_add 2 r j0, show a_m + 2 = (a_m + 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm (2 ^ (a_m + 1)) 2]
            exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (2 ^ r) hj0_lo) (Nat.lt_of_le_of_lt hsand_hi (Nat.mul_lt_mul_of_pos_left ha_hi (by decide)))
          have hle_a : a_m < r + j0 + 1 := by
            by_cases h : r + j0 + 1 ≤ a_m
            · have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) h; omega
            · omega
          have hlt_a2 : r + j0 < a_m + 2 := by
            by_cases h : a_m + 2 ≤ r + j0
            · have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) h; omega
            · omega
          omega
        -- Density comparison: `oddCountPred P Y / Y ≤ countPred P (2^(j0 + 1) - 1) / 2^j0`!
        have hdens_le : ofNat (oddCountPred P Y) / ofNat Y ≤
            ofNat (countPred P (2 ^ (j0 + 1) - 1)) / ofNat (2 ^ j0) := by
          have hcnt : oddCountPred P Y ≤ countPred P (2 ^ (j0 + 1) - 1) :=
            Nat.le_trans (oddCountPred_le_countPred P Y) (countPred_mono_bound P (by omega))
          have hinvY : inv (ofNat Y) ≤ inv (ofNat (2 ^ j0)) :=
            inv_le_inv (ofNat_pos (pow2_pos_undo j0)) (ofNat_le_iff.mpr hj0_lo)
          rw [div_eq_mul_inv, div_eq_mul_inv]
          exact mul_le_mul (ofNat_le_iff.mpr hcnt) hinvY (inv_nonneg (ofNat_nonneg _)) (ofNat_nonneg _)
        -- Single term `j = j0` on RHS already dominates LHS!
        have hsingle : negBinWeight m r * (ofNat (oddCountPred P Y) / ofNat Y) ≤
            ((if r + j0 = a_m then negBinWeight m r else 0) +
             (if r + j0 = a_m + 1 then negBinWeight m r else 0)) *
            (ofNat (countPred P (2 ^ (j0 + 1) - 1)) / ofNat (2 ^ j0)) := by
          have hnb_le : negBinWeight m r ≤
              (if r + j0 = a_m then negBinWeight m r else 0) +
              (if r + j0 = a_m + 1 then negBinWeight m r else 0) := by
            rcases hrj_cases with h | h
            · rw [ite_eq_left_iff.mpr (fun hn => absurd h hn)]
              have hnn : 0 ≤ (if r + j0 = a_m + 1 then negBinWeight m r else 0) := by
                split; exact negBinWeight_nonneg _ _; exact le_refl 0
              grind
            · rw [ite_eq_left_iff.mpr (fun hn => absurd h hn)]
              have hnn : 0 ≤ (if r + j0 = a_m then negBinWeight m r else 0) := by
                split; exact negBinWeight_nonneg _ _; exact le_refl 0
              grind
          exact mul_le_mul hnb_le hdens_le
            (div_nonneg (ofNat_nonneg _) (ofNat_nonneg _))
            (add_nonneg_undo (by split; exact negBinWeight_nonneg _ _; exact le_refl 0)
              (by split; exact negBinWeight_nonneg _ _; exact le_refl 0))
        refine le_trans hsingle ?_
        -- Pick out `j = j0 < J` from the nonnegative `sumRangeR J`!
        let gfn : Nat → EReal := fun j =>
          ((if r + j = a_m then negBinWeight m r else 0) +
           (if r + j = a_m + 1 then negBinWeight m r else 0)) *
          (ofNat (countPred P (2 ^ (j + 1) - 1)) / ofNat (2 ^ j))
        have hg_nn : ∀ j, 0 ≤ gfn j := fun j =>
          mul_nonneg (add_nonneg_undo (by split; exact negBinWeight_nonneg _ _; exact le_refl 0)
            (by split; exact negBinWeight_nonneg _ _; exact le_refl 0))
            (div_nonneg (ofNat_nonneg _) (ofNat_nonneg _))
        have hpick : gfn j0 ≤ sumRangeR J gfn := by
          rw [← ElemTrig.sumRangeR_ite_eq J j0 gfn hj0_lt_J]
          exact sumRangeR_le fun j _ => by
            by_cases h : j = j0
            · rw [ite_eq_left h]; exact le_refl _
            · rw [ite_eq_right h]; exact hg_nn j
        exact hpick
      refine le_trans (sumRangeR_le hterm_r) ?_
      rw [sumRangeR_swap]
      apply sumRangeR_le; intro j _
      rw [sumRangeR_mul_right]
      apply mul_le_mul_of_nonneg_right _ (div_nonneg (ofNat_nonneg _) (ofNat_nonneg _))
      rw [sumRangeR_add]
      -- Embed `i < 5m/2 - 5m/3` (`r = 5m/3 + 1 + i < R_lim`) into `sumRangeR R_lim`!
      have hemb : ∀ (target : Nat),
          sumRangeR (5 * m / 2 - 5 * m / 3) (fun i => if (5 * m / 3 + 1 + i) + j = target then negBinWeight m (5 * m / 3 + 1 + i) else 0) ≤
          sumRangeR R_lim (fun r => if r + j = target then negBinWeight m r else 0) := by
        intro target
        have hsp1 : R_lim = (5 * m / 2 + 1) + (R_lim - (5 * m / 2 + 1)) := by dsimp only [R_lim]; omega
        have hsp2 : 5 * m / 2 + 1 = (5 * m / 3 + 1) + (5 * m / 2 - 5 * m / 3) := by omega
        conv => rhs; arg 1; rw [hsp1]
        rw [sumRangeR_append_undo]
        conv => rhs; arg 1; arg 1; rw [hsp2]
        rw [sumRangeR_append_undo]
        have hn1 := sumRangeR_nonneg (n := 5 * m / 3 + 1) (f := fun r => if r + j = target then negBinWeight m r else 0)
          (fun _ _ => by split; exact negBinWeight_nonneg _ _; exact le_refl 0)
        have hn2 := sumRangeR_nonneg (n := R_lim - (5 * m / 2 + 1))
          (f := fun i => if (5 * m / 2 + 1 + i) + j = target then negBinWeight m (5 * m / 2 + 1 + i) else 0)
          (fun _ _ => by split; exact negBinWeight_nonneg _ _; exact le_refl 0)
        grind
      exact EReal.add_le_add (hemb _) (hemb _)
    refine le_trans (sumRangeR_le hpt_bin) ?_
    rw [sumRangeR_swap, ← sumRangeR_mul_left]
    apply sumRangeR_le; intro j _
    rw [sumRangeR_mul_right, sumRangeR_add]
    -- Apply `negBin_log_curve_sum_le` twice (`δ = 0` and `δ = 1`): `51 + 51 = 102 ≤ 102`!
    have hren : ∀ δ,
        sumRangeR K (fun t =>
          sumRangeR R_lim (fun r =>
            if r + j = (bitLenNat (3 ^ (M + t) * X) - 1) + δ then negBinWeight (M + t) r else 0)) ≤
        ofNat 51 := by
      intro δ
      have hsp : m_max = (M - 1) + K := by dsimp only [K]; omega
      have h1 := negBin_log_curve_sum_le hXpos j δ m_max R_lim
      rw [hsp, sumRangeR_append_undo] at h1
      have hcon : sumRangeR K (fun t =>
            sumRangeR R_lim (fun r =>
              if r + j = (bitLenNat (3 ^ (M + t) * X) - 1) + δ then negBinWeight (M + t) r else 0)) =
          sumRangeR K (fun t =>
            sumRangeR R_lim (fun r =>
              if r + j = (bitLenNat (3 ^ ((M - 1 + t) + 1) * X) - 1) + δ then negBinWeight ((M - 1 + t) + 1) r else 0)) :=
        sumRangeR_congr fun t _ => by rw [show (M - 1 + t) + 1 = M + t by omega]
      rw [hcon]
      have hnn := sumRangeR_nonneg (n := M - 1)
        (f := fun i => sumRangeR R_lim (fun r =>
          if r + j = (bitLenNat (3 ^ (i + 1) * X) - 1) + δ then negBinWeight (i + 1) r else 0))
        (fun _ _ => sumRangeR_nonneg fun _ _ => by split; exact negBinWeight_nonneg _ _; exact le_refl 0)
      grind
    have h0 := hren 0
    have h0' : sumRangeR K (fun t =>
          sumRangeR R_lim (fun r =>
            if r + j = bitLenNat (3 ^ (M + t) * X) - 1 then negBinWeight (M + t) r else 0)) ≤ ofNat 51 := by
      have hcon : sumRangeR K (fun t => sumRangeR R_lim (fun r =>
            if r + j = bitLenNat (3 ^ (M + t) * X) - 1 then negBinWeight (M + t) r else 0)) =
          sumRangeR K (fun t => sumRangeR R_lim (fun r =>
            if r + j = (bitLenNat (3 ^ (M + t) * X) - 1) + 0 then negBinWeight (M + t) r else 0)) :=
        sumRangeR_congr fun _ _ => sumRangeR_congr fun _ _ => by rw [Nat.add_zero]
      rwa [hcon]
    have h1 := hren 1
    have h102 : ofNat 51 + ofNat 51 ≤ (ofNat 102 : EReal) := by rw [← ofNat_add]; exact ofNat_le_iff.mpr (by decide)
    exact mul_le_mul_of_nonneg_right (le_trans (EReal.add_le_add h0' h1) h102)
      (div_nonneg (ofNat_nonneg _) (ofNat_nonneg _))
  -- Apply `dyadic_countPred_sum_le_two_logNum` to convert `∑_{j < J} countPred P (2^(j+1)-1) / 2^j ≤ 2 * logNum P J / 2^J`!
  have hfub : sumRangeR J (fun j => ofNat (countPred P (2 ^ (j + 1) - 1)) / ofNat (2 ^ j)) ≤
      ofNat 2 * (ofNat (logNum P J) / ofNat (2 ^ J)) := by
    have hnat := ofNat_le_iff.mpr (dyadic_countPred_sum_le_two_logNum P J)
    rw [ofNat_mul, ← sumRangeR_ofNat_undo] at hnat
    have h2Jp : (0 : EReal) < ofNat (2 ^ J) := ofNat_pos (pow2_pos_undo J)
    have hc2J := mul_inv_cancel (ne_of_lt h2Jp).symm
    have hm' := mul_le_mul_of_nonneg_right hnat (inv_nonneg (le_of_lt h2Jp))
    rw [← sumRangeR_mul_right] at hm'
    have hrew : sumRangeR J (fun j => ofNat (countPred P (2 ^ (j + 1) - 1) * 2 ^ (J - j)) * inv (ofNat (2 ^ J))) =
        sumRangeR J (fun j => ofNat (countPred P (2 ^ (j + 1) - 1)) / ofNat (2 ^ j)) := by
      apply sumRangeR_congr; intro j hj
      have hpow : ofNat (2 ^ J) = ofNat (2 ^ j) * ofNat (2 ^ (J - j)) := by
        rw [← ofNat_mul, ← Nat.pow_add, show j + (J - j) = J by omega]
      have h2jp : (0 : EReal) < ofNat (2 ^ j) := ofNat_pos (pow2_pos_undo j)
      have h2Jjp : (0 : EReal) < ofNat (2 ^ (J - j)) := ofNat_pos (pow2_pos_undo (J - j))
      have hc2j := mul_inv_cancel (ne_of_lt h2jp).symm
      have hc2Jj := mul_inv_cancel (ne_of_lt h2Jjp).symm
      have hinvJ : inv (ofNat (2 ^ J)) = inv (ofNat (2 ^ j)) * inv (ofNat (2 ^ (J - j))) := by
        rw [hpow]; have hc := mul_inv_cancel (ne_of_lt (mul_pos h2jp h2Jjp)).symm; grind
      rw [ofNat_mul, div_eq_mul_inv, hinvJ]; grind
    rw [hrew] at hm'; rw [div_eq_mul_inv]; grind
  -- Combine `hsum_K`, `hbin_double`, `hfub`, and divide by `ofNat K` using `inv (ofNat K) ≤ 6 * inv (ofNat J)`!
  have hcomb_K : ofNat K * (ofNat (oddCountPred P X) / ofNat X) ≤
      ofNat K * (ofNat 9 * (ofNat 3125 / ofNat 3456) ^ (M / 3) +
        inv (ofNat (2 ^ (M / 2))) + ofNat 4 * (C_tv / ofNat M)) +
      ofNat (2 * 102 * 2 * 3 ^ M) * (ofNat (logNum P J) / ofNat (2 ^ J)) := by
    have hstep1 := le_trans hbin_double (mul_le_mul_of_nonneg_left hfub (ofNat_nonneg 102))
    have hstep2 := mul_le_mul_of_nonneg_left hstep1 (mul_nonneg (ofNat_nonneg 2) (ofNat_nonneg (3 ^ M)))
    have hcoef : (ofNat 2 : EReal) * ofNat (3 ^ M) * (ofNat 102 * (ofNat 2 * (ofNat (logNum P J) / ofNat (2 ^ J)))) =
        ofNat (2 * 102 * 2 * 3 ^ M) * (ofNat (logNum P J) / ofNat (2 ^ J)) := by
      rw [ofNat_mul, ofNat_mul, ofNat_mul]; grind
    rw [hcoef] at hstep2
    exact le_trans hsum_K (EReal.add_le_add (le_refl _) hstep2)
  have hKp : (0 : EReal) < ofNat K := ofNat_pos hK_pos
  have hJp : (0 : EReal) < ofNat J := ofNat_pos (by dsimp only [J]; omega)
  have hcK := mul_inv_cancel (ne_of_lt hKp).symm
  have hcJ := mul_inv_cancel (ne_of_lt hJp).symm
  have hinvK : inv (ofNat K) ≤ ofNat 6 * inv (ofNat J) := by
    have hR := ofNat_le_iff.mpr hJ_le_6K
    rw [ofNat_mul] at hR
    have hm' := mul_le_mul_of_nonneg_right hR (mul_nonneg (inv_nonneg (le_of_lt hKp)) (inv_nonneg (le_of_lt hJp)))
    grind
  have hdivK := mul_le_mul_of_nonneg_right hcomb_K (inv_nonneg (le_of_lt hKp))
  rw [EReal.add_mul] at hdivK
  have hL_eq : ofNat K * (ofNat (oddCountPred P X) / ofNat X) * inv (ofNat K) =
      ofNat (oddCountPred P X) / ofNat X := by grind
  have hR1_eq : ofNat K * (ofNat 9 * (ofNat 3125 / ofNat 3456) ^ (M / 3) +
      inv (ofNat (2 ^ (M / 2))) + ofNat 4 * (C_tv / ofNat M)) * inv (ofNat K) =
      ofNat 9 * (ofNat 3125 / ofNat 3456) ^ (M / 3) +
      inv (ofNat (2 ^ (M / 2))) + ofNat 4 * (C_tv / ofNat M) := by grind
  rw [hL_eq, hR1_eq] at hdivK
  refine le_trans hdivK (EReal.add_le_add (le_refl _) ?_)
  have h2Jp : (0 : EReal) < ofNat (2 ^ J) := ofNat_pos (pow2_pos_undo J)
  have hc2J := mul_inv_cancel (ne_of_lt h2Jp).symm
  have hinv_prod : inv (ofNat J * ofNat (2 ^ J)) = inv (ofNat J) * inv (ofNat (2 ^ J)) := by
    have hc := mul_inv_cancel (ne_of_lt (mul_pos hJp h2Jp)).symm; grind
  have h2 := mul_le_mul_of_nonneg_left hinvK
    (mul_nonneg (ofNat_nonneg (2 * 102 * 2 * 3 ^ M)) (div_nonneg (ofNat_nonneg (logNum P J)) (ofNat_nonneg (2 ^ J))))
  have h2448 : (ofNat (2 * 102 * 2 * 3 ^ M) : EReal) * ofNat 6 = ofNat (2448 * 3 ^ M) := by
    rw [← ofNat_mul]; congr 1; omega
  change ofNat (2 * 102 * 2 * 3 ^ M) * (ofNat (logNum P J) / ofNat (2 ^ J)) * inv (ofNat K) ≤
    ofNat (2448 * 3 ^ M) * (ofNat (logNum P J) / (ofNat J * ofNat (2 ^ J)))
  rw [div_eq_mul_inv (ofNat (logNum P J)) (ofNat J * ofNat (2 ^ J)), hinv_prod]
  rw [div_eq_mul_inv (ofNat (logNum P J)) (ofNat (2 ^ J))] at h2 ⊢
  grind

/-! ### Part 3: Exact Even–Odd Lift & Universal Collatz Log-to-Natural Tauberian Theorem -/

/-- Exact 2-invariant even-odd recursion: if `∀ n ≥ 1, P (2 * n) ↔ P n`, then
    `countPred P X = oddCountPred P X + countPred P (X / 2)`! -/
theorem countPred_eq_odd_add_half {P : Nat → Prop}
    (h2 : ∀ n, 1 ≤ n → (P (2 * n) ↔ P n)) (X : Nat) :
    countPred P X = oddCountPred P X + countPred P (X / 2) := by
  induction X with
  | zero => rfl
  | succ X ih =>
    unfold oddCountPred at ih ⊢
    simp only [countPred]
    by_cases hodd : (X + 1) % 2 = 1
    · have hdiv : (X + 1) / 2 = X / 2 := by omega
      rw [hdiv, ih]
      split <;> split
      · omega
      · rename_i hp hnp; exact absurd ⟨hodd, hp⟩ hnp
      · rename_i hnp hp; exact absurd hp.2 hnp
      · omega
    · have hdiv : (X + 1) / 2 = X / 2 + 1 := by omega
      have h2eq : 2 * (X / 2 + 1) = X + 1 := by omega
      rw [hdiv, countPred, ih]
      have hiff : P (X + 1) ↔ P (X / 2 + 1) := by rw [← h2eq]; exact h2 (X / 2 + 1) (by omega)
      split
      · rename_i hp
        split
        · rename_i ha; exact absurd ha.1 hodd
        · split
          · omega
          · rename_i hnp; exact absurd (hiff.mp hp) hnp
      · rename_i hnp
        split
        · rename_i ha; exact absurd ha.1 hodd
        · split
          · rename_i hp; exact absurd (hiff.mpr hp) hnp
          · omega

/-- Iterated `V`-step even-odd expansion:
    `countPred P X = ∑_{v < V} oddCountPred P (X / 2 ^ v) + countPred P (X / 2 ^ V)`! -/
private theorem countPred_even_odd_expand {P : Nat → Prop}
    (h2 : ∀ n, 1 ≤ n → (P (2 * n) ↔ P n)) (V : Nat) :
    ∀ X, countPred P X = sumRange V (fun v => oddCountPred P (X / 2 ^ v)) + countPred P (X / 2 ^ V) := by
  induction V with
  | zero => intro X; rw [sumRange, Nat.pow_zero, Nat.div_one, Nat.zero_add]
  | succ V ih =>
    intro X
    rw [ih X, countPred_eq_odd_add_half h2 (X / 2 ^ V), sumRange, Nat.div_div_eq_div_mul,
        ← Nat.pow_succ, Nat.add_assoc]

private theorem countPred_le_self_undo (P : Nat → Prop) (X : Nat) : countPred P X ≤ X := by
  induction X with
  | zero => exact Nat.le_refl 0
  | succ X ih => simp only [countPred]; split <;> omega

/-- Pure-`Nat` even-odd density lift: if `4 * M_tgt * oddCountPred P Y ≤ Y` for all `Y ≥ X1`,
    then `M_tgt * countPred P X ≤ X` for all `X ≥ 2 ^ (2 * M_tgt) * X1`! -/
theorem natDensity_of_oddDensity {P : Nat → Prop}
    (h2 : ∀ n, 1 ≤ n → (P (2 * n) ↔ P n))
    {M_tgt X1 : Nat} (_hM : 1 ≤ M_tgt)
    (hodd : ∀ Y, X1 ≤ Y → 4 * M_tgt * oddCountPred P Y ≤ Y) :
    ∀ X, 2 ^ (2 * M_tgt) * X1 ≤ X → M_tgt * countPred P X ≤ X := by
  intro X hX
  let V := 2 * M_tgt
  have h2V_ge : 2 * M_tgt ≤ 2 ^ V := by
    have hlt : ∀ n, n ≤ 2 ^ n := fun n => by
      induction n with | zero => decide | succ n ih => rw [Nat.pow_succ]; have := pow2_pos_undo n; omega
    exact hlt (2 * M_tgt)
  rw [countPred_even_odd_expand h2 V X, Nat.mul_add]
  -- Part 1: `M_tgt * ∑_{v < V} oddCountPred P (X / 2^v) ≤ X / 2`!
  -- Multiply by `4`: `4 * M_tgt * ∑_{v < V} oddCountPred P (X / 2^v) ≤ ∑_{v < V} (X / 2^v) ≤ 2 * X`!
  have hpart1 : 4 * M_tgt * sumRange V (fun v => oddCountPred P (X / 2 ^ v)) ≤ 2 * X := by
    rw [← sumRange_mul_left_undo]
    have hterm : ∀ v, v < V → 4 * M_tgt * oddCountPred P (X / 2 ^ v) ≤ X / 2 ^ v := by
      intro v hv
      have hge : X1 ≤ X / 2 ^ v := by
        have h1 : 2 ^ v * X1 ≤ 2 ^ V * X1 := Nat.mul_le_mul_right X1 (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.le_of_lt hv))
        exact (Nat.le_div_iff_mul_le (pow2_pos_undo v)).mpr (by rw [Nat.mul_comm]; exact Nat.le_trans h1 hX)
      exact hodd (X / 2 ^ v) hge
    refine Nat.le_trans (sumRange_le_undo hterm) ?_
    have hgeom : ∀ W Y, sumRange W (fun v => Y / 2 ^ v) ≤ 2 * Y := by
      intro W; induction W with
      | zero => intro Y; simp [sumRange]
      | succ W ihW =>
        intro Y
        rw [show W + 1 = 1 + W by omega, sumRange_append_undo, sumRange, sumRange, Nat.zero_add, Nat.pow_zero, Nat.div_one]
        have hcon : sumRange W (fun i => Y / 2 ^ (1 + i)) = sumRange W (fun i => (Y / 2) / 2 ^ i) :=
          sumRange_congr_undo fun i _ => by rw [Nat.pow_add, Nat.pow_one, Nat.div_div_eq_div_mul]
        rw [hcon]
        have h1 := ihW (Y / 2); omega
    exact hgeom V X
  -- Part 2: `2 * M_tgt * countPred P (X / 2^V) ≤ 2 * M_tgt * (X / 2^V) ≤ 2^V * (X / 2^V) ≤ X`!
  have hpart2 : 2 * M_tgt * countPred P (X / 2 ^ V) ≤ X := by
    have h1 := Nat.mul_le_mul_left (2 * M_tgt) (countPred_le_self_undo P (X / 2 ^ V))
    have h2 := Nat.mul_le_mul_right (X / 2 ^ V) h2V_ge
    have h3 : 2 ^ V * (X / 2 ^ V) ≤ X := Nat.mul_div_le X (2 ^ V)
    exact Nat.le_trans h1 (Nat.le_trans h2 h3)
  have h1' : 2 * (M_tgt * sumRange V (fun v => oddCountPred P (X / 2 ^ v))) ≤ X := by
    have : 2 * (2 * (M_tgt * sumRange V (fun v => oddCountPred P (X / 2 ^ v)))) =
        4 * M_tgt * sumRange V (fun v => oddCountPred P (X / 2 ^ v)) := by ac_rfl
    omega
  have h2' : 2 * (M_tgt * countPred P (X / 2 ^ V)) ≤ X := by
    have : 2 * (M_tgt * countPred P (X / 2 ^ V)) = 2 * M_tgt * countPred P (X / 2 ^ V) := by ac_rfl
    omega
  omega

/-- Helper: given any `C_tv > 0` and target `M_tgt ≥ 1`, pick `M ≥ 1` so that
    `9*(3125/3456)^(M/3) + inv(2^(M/2)) + 4*(C_tv / M) ≤ 1 / (8 * M_tgt)`! -/
private theorem exists_scale_M_small_errors {C_tv : EReal} (_hCtv : 0 < C_tv) {M_tgt : Nat} (hMt : 1 ≤ M_tgt) :
    ∃ M : Nat, 1 ≤ M ∧
      ofNat 9 * (ofNat 3125 / ofNat 3456) ^ (M / 3) +
      inv (ofNat (2 ^ (M / 2))) +
      ofNat 4 * (C_tv / ofNat M) ≤ inv (ofNat (8 * M_tgt)) := by
  -- Make each of the 3 terms `≤ inv (ofNat (24 * M_tgt))`!
  -- 1) `4 * C_tv / M ≤ 1 / (24 * M_tgt)` iff `96 * M_tgt * C_tv ≤ M`!
  obtain ⟨M1, hM1⟩ := exists_nat_gt (ofNat (96 * M_tgt) * C_tv)
  -- 2) `inv (2^(M/2)) ≤ 1 / (24 * M_tgt)` iff `24 * M_tgt ≤ 2^(M/2)` (holds for `M ≥ 2 * (24 * M_tgt)`!).
  -- 3) `9 * (3125/3456)^(M/3) ≤ 1 / (24 * M_tgt)`:
  --    since `(3125/3456)^12 ≤ 1/2` (check: `3125^12 * 2 < 3456^12`, or simply `(3125/3456)^8 ≤ 1/2`!
  --    Check: `3125/3456 = 0.90422`, `0.90422^8 = 0.4469 < 1/2`! So `2 * 3125^8 ≤ 3456^8`!),
  --    for `M = 24 * S` (`M / 3 = 8 * S`), `(3125/3456)^(8*S) ≤ (1/2)^S = inv (2^S)`,
  --    so `9 * inv (2^S) ≤ inv (24 * M_tgt)` holds whenever `216 * M_tgt ≤ 2^S` (e.g. `S ≥ 216 * M_tgt`)!
  let S : Nat := max (max M1 (216 * M_tgt)) 1
  let M : Nat := 24 * S
  have hS1 : 1 ≤ S := Nat.le_max_right _ _
  have hM1_le : M1 ≤ S := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
  have h216_le : 216 * M_tgt ≤ S := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
  have hM_pos : 1 ≤ M := by dsimp only [M]; omega
  refine ⟨M, hM_pos, ?_⟩
  have h24p : (0 : EReal) < ofNat (24 * M_tgt) := ofNat_pos (Nat.mul_pos (by decide) hMt)
  have h8p : (0 : EReal) < ofNat (8 * M_tgt) := ofNat_pos (Nat.mul_pos (by decide) hMt)
  have h3p : (0 : EReal) < ofNat 3 := ofNat_pos (by decide)
  have hsum3 : inv (ofNat (24 * M_tgt)) + inv (ofNat (24 * M_tgt)) + inv (ofNat (24 * M_tgt)) = inv (ofNat (8 * M_tgt)) := by
    have h24_eq : (ofNat (24 * M_tgt) : EReal) = ofNat 3 * ofNat (8 * M_tgt) := by rw [← ofNat_mul]; congr 1; omega
    have hc24 := mul_inv_cancel (ne_of_lt h24p).symm
    have hc8 := mul_inv_cancel (ne_of_lt h8p).symm
    have hc3 := mul_inv_cancel (ne_of_lt h3p).symm
    have hinv : inv (ofNat (24 * M_tgt)) = inv (ofNat 3) * inv (ofNat (8 * M_tgt)) := by
      have hc := mul_inv_cancel (ne_of_lt (mul_pos h3p h8p)).symm; rw [h24_eq]; grind
    rw [hinv]
    have h3e : (ofNat 3 : EReal) = 3 := rfl
    rw [h3e] at hc3 ⊢; grind
  rw [← hsum3]
  refine EReal.add_le_add (EReal.add_le_add ?_ ?_) ?_
  · -- Term 1: `9 * (3125/3456)^(M/3) ≤ inv (ofNat (24 * M_tgt))`!
    have h8 : (ofNat 3125 / ofNat 3456) ^ 8 ≤ inv (ofNat 2) := by
      have hpow_div : ∀ (a b e : Nat), 1 ≤ b → (ofNat a / ofNat b) ^ e = ofNat (a ^ e) / ofNat (b ^ e) := by
        intro a b e hb; induction e with
        | zero =>
          rw [Nat.pow_zero, Nat.pow_zero, ofNat_one, div_eq_mul_inv]
          have h1 := mul_inv_cancel (ne_of_lt zero_lt_one).symm; change (1 : EReal) = 1 * inv 1; grind
        | succ e ihe =>
          change (ofNat a / ofNat b) ^ e * (ofNat a / ofNat b) = _
          rw [ihe, Nat.pow_succ, Nat.pow_succ, ofNat_mul, ofNat_mul, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
          have hbp : (0 : EReal) < ofNat b := ofNat_pos hb
          have hbep : (0 : EReal) < ofNat (b ^ e) := ofNat_pos (Nat.pow_pos hb)
          have hcb := mul_inv_cancel (ne_of_lt hbp).symm
          have hcbe := mul_inv_cancel (ne_of_lt hbep).symm
          have hcbm := mul_inv_cancel (ne_of_lt (mul_pos hbep hbp)).symm
          have hinv_m : inv (ofNat (b ^ e) * ofNat b) = inv (ofNat (b ^ e)) * inv (ofNat b) := by grind
          rw [hinv_m]; grind
      rw [hpow_div 3125 3456 8 (by decide)]
      have hnat : 2 * 3125 ^ 8 ≤ 3456 ^ 8 := by decide
      have hR := ofNat_le_iff.mpr hnat
      rw [ofNat_mul] at hR
      have h2p : (0 : EReal) < ofNat 2 := ofNat_pos (by decide)
      have hdp : (0 : EReal) < ofNat (3456 ^ 8) := ofNat_pos (by decide)
      have hc2 := mul_inv_cancel (ne_of_lt h2p).symm
      have hcd := mul_inv_cancel (ne_of_lt hdp).symm
      have hm := mul_le_mul_of_nonneg_right hR (mul_nonneg (inv_nonneg (le_of_lt h2p)) (inv_nonneg (le_of_lt hdp)))
      rw [div_eq_mul_inv]; grind
    have hM3 : M / 3 = 8 * S := by dsimp only [M]; omega
    rw [hM3, pow_mul_undo]
    have hpow_le := pow_mono_undo (pow_nonneg_undo (div_nonneg (ofNat_nonneg _) (ofNat_nonneg _)) 8) h8 S
    have hinv2_pow : (inv (ofNat 2)) ^ S = inv (ofNat (2 ^ S)) := by
      induction S with
      | zero => rw [Nat.pow_zero, ofNat_one]; have := mul_inv_cancel (ne_of_lt zero_lt_one).symm; change (1 : EReal) = inv 1; grind
      | succ k ihk =>
        change (inv (ofNat 2)) ^ k * inv (ofNat 2) = inv (ofNat (2 ^ (k + 1)))
        rw [ihk, Nat.pow_succ, ofNat_mul]
        have h2kp : (0 : EReal) < ofNat (2 ^ k) := ofNat_pos (pow2_pos_undo k)
        have h2p : (0 : EReal) < ofNat 2 := ofNat_pos (by decide)
        have hck := mul_inv_cancel (ne_of_lt h2kp).symm
        have hc2 := mul_inv_cancel (ne_of_lt h2p).symm
        have hc := mul_inv_cancel (ne_of_lt (mul_pos h2kp h2p)).symm
        grind
    rw [hinv2_pow] at hpow_le
    refine le_trans (mul_le_mul_of_nonneg_left hpow_le (ofNat_nonneg 9)) ?_
    have hle_nat : 9 * (24 * M_tgt) ≤ 2 ^ S := by
      have hlin : ∀ n, n ≤ 2 ^ n := fun n => by
        induction n with | zero => decide | succ n ih => rw [Nat.pow_succ]; have := pow2_pos_undo n; omega
      exact Nat.le_trans (by omega) (hlin S)
    have hR := ofNat_le_iff.mpr hle_nat
    rw [ofNat_mul] at hR
    have h2Sp : (0 : EReal) < ofNat (2 ^ S) := ofNat_pos (pow2_pos_undo S)
    have hc2S := mul_inv_cancel (ne_of_lt h2Sp).symm
    have hc24 := mul_inv_cancel (ne_of_lt h24p).symm
    have hm := mul_le_mul_of_nonneg_right hR (mul_nonneg (inv_nonneg (le_of_lt h2Sp)) (inv_nonneg (le_of_lt h24p)))
    grind
  · -- Term 2: `inv (2^(M/2)) ≤ inv (ofNat (24 * M_tgt))`!
    apply inv_le_inv h24p (ofNat_le_iff.mpr _)
    have hlin : ∀ n, n ≤ 2 ^ n := fun n => by
      induction n with | zero => decide | succ n ih => rw [Nat.pow_succ]; have := pow2_pos_undo n; omega
    exact Nat.le_trans (by dsimp only [M]; omega) (hlin (M / 2))
  · -- Term 3: `4 * (C_tv / M) ≤ inv (ofNat (24 * M_tgt))`!
    have hM_gt : ofNat (96 * M_tgt) * C_tv < ofNat M := by
      have hS_le_M : S ≤ M := by dsimp only [M]; omega
      exact lt_of_lt_of_le hM1 (ofNat_le_iff.mpr (Nat.le_trans hM1_le hS_le_M))
    have hMp : (0 : EReal) < ofNat M := ofNat_pos hM_pos
    have hcM := mul_inv_cancel (ne_of_lt hMp).symm
    have hc24 := mul_inv_cancel (ne_of_lt h24p).symm
    have h96 : (ofNat (96 * M_tgt) : EReal) = ofNat 4 * ofNat (24 * M_tgt) := by rw [← ofNat_mul]; congr 1; omega
    rw [h96] at hM_gt
    have hm := mul_le_mul_of_nonneg_right (le_of_lt hM_gt) (mul_nonneg (inv_nonneg (le_of_lt hMp)) (inv_nonneg (le_of_lt h24p)))
    rw [div_eq_mul_inv]; grind

/-- **HEADLINE THEOREM 1 — UNIVERSAL COLLATZ LOG-TO-NATURAL DENSITY TAUBERIAN THEOREM
    (`logDensityZero_implies_natDensityZero_of_collatz_inv`)**:
    For **EVERY** predicate `P : Nat → Prop` that is 2-invariant (`∀ n ≥ 1, P (2 * n) ↔ P n`)
    and forward-Syracuse-invariant (`∀ n ≥ 1, n % 2 = 1 → P n → P (S n)`):
      `HasLogDensityZero P → HasNatDensityZero P`! -/
theorem logDensityZero_implies_natDensityZero_of_collatz_inv {P : Nat → Prop}
    (h2 : ∀ n, 1 ≤ n → (P (2 * n) ↔ P n))
    (hS : ∀ n, 1 ≤ n → n % 2 = 1 → P n → P (S n))
    (hlog : HasLogDensityZero P) :
    HasNatDensityZero P := by
  obtain ⟨C_tv, hCtv_pos, hmaster⟩ := odd_nat_density_le_log_density_of_S_inv
  intro M_tgt hMt
  obtain ⟨M, hM1, herr⟩ := exists_scale_M_small_errors hCtv_pos hMt
  let K_log : Nat := 8 * M_tgt * (2448 * 3 ^ M)
  have hKlog_pos : 1 ≤ K_log := Nat.mul_pos (Nat.mul_pos (by decide) hMt) (Nat.mul_pos (by decide) (pow3_pos_undo M))
  obtain ⟨J0, hJ0⟩ := hlog K_log hKlog_pos
  let X1 : Nat := max (2 ^ (6 * M + 18)) (2 ^ J0)
  have hodd_bd : ∀ Y, X1 ≤ Y → 4 * M_tgt * oddCountPred P Y ≤ Y := by
    intro Y hY
    have hY_big : 2 ^ (6 * M + 18) ≤ Y := Nat.le_trans (Nat.le_max_left _ _) hY
    have hY_J0 : 2 ^ J0 ≤ Y := Nat.le_trans (Nat.le_max_right _ _) hY
    have hYpos : 1 ≤ Y := Nat.le_trans (pow2_pos_undo _) hY_big
    have hJ_ge : J0 ≤ bitLenNat Y + 2 := by
      have h1 := bitLenNat_mono hY_J0; rw [bitLenNat_pow2] at h1; omega
    have hlogY := hJ0 (bitLenNat Y + 2) hJ_ge
    have hstep := hmaster P hS M Y hM1 hY_big
    -- Bound the log term by `inv (ofNat (8 * M_tgt))`!
    let J := bitLenNat Y + 2
    have hJp : (0 : EReal) < ofNat J := ofNat_pos (by dsimp only [J]; omega)
    have h2Jp : (0 : EReal) < ofNat (2 ^ J) := ofNat_pos (pow2_pos_undo J)
    have h8p : (0 : EReal) < ofNat (8 * M_tgt) := ofNat_pos (Nat.mul_pos (by decide) hMt)
    have hlog_er : ofNat (2448 * 3 ^ M) * (ofNat (logNum P J) / (ofNat J * ofNat (2 ^ J))) ≤
        inv (ofNat (8 * M_tgt)) := by
      have hR : ofNat (8 * M_tgt) * (ofNat (2448 * 3 ^ M) * ofNat (logNum P J)) ≤ ofNat J * ofNat (2 ^ J) := by
        have h0 := ofNat_le_iff.mpr hlogY
        have hL : ofNat (K_log * logNum P J) = ofNat (8 * M_tgt) * (ofNat (2448 * 3 ^ M) * ofNat (logNum P J)) := by
          dsimp only [K_log]; rw [ofNat_mul, ofNat_mul, EReal.mul_assoc]
        have hR' : ofNat (J * 2 ^ J) = ofNat J * ofNat (2 ^ J) := ofNat_mul J (2 ^ J)
        rwa [hL, hR'] at h0
      have hc8 := mul_inv_cancel (ne_of_lt h8p).symm
      have hcJ2J := mul_inv_cancel (ne_of_lt (mul_pos hJp h2Jp)).symm
      have hm := mul_le_mul_of_nonneg_right hR (mul_nonneg (inv_nonneg (le_of_lt h8p)) (inv_nonneg (le_of_lt (mul_pos hJp h2Jp))))
      rw [div_eq_mul_inv]; grind
    have htot := le_trans hstep (EReal.add_le_add herr hlog_er)
    -- `inv (8 * M_tgt) + inv (8 * M_tgt) = inv (4 * M_tgt)`!
    have h4p : (0 : EReal) < ofNat (4 * M_tgt) := ofNat_pos (Nat.mul_pos (by decide) hMt)
    have hsum2 : inv (ofNat (8 * M_tgt)) + inv (ofNat (8 * M_tgt)) = inv (ofNat (4 * M_tgt)) := by
      have h2p : (0 : EReal) < ofNat 2 := ofNat_pos (by decide)
      have hc2 := mul_inv_cancel (ne_of_lt h2p).symm
      have hc4 := mul_inv_cancel (ne_of_lt h4p).symm
      have hc8 := mul_inv_cancel (ne_of_lt h8p).symm
      have h84 : (ofNat (8 * M_tgt) : EReal) = ofNat 2 * ofNat (4 * M_tgt) := by rw [← ofNat_mul]; congr 1; omega
      have hinv8 : inv (ofNat (8 * M_tgt)) = inv (ofNat 2) * inv (ofNat (4 * M_tgt)) := by
        have hc := mul_inv_cancel (ne_of_lt (mul_pos h2p h4p)).symm; rw [h84]; grind
      rw [hinv8]; have h2e : (ofNat 2 : EReal) = 2 := rfl; rw [h2e] at hc2 ⊢; grind
    rw [hsum2] at htot
    -- Multiply both sides by `ofNat (4 * M_tgt) * ofNat Y`!
    have hYp : (0 : EReal) < ofNat Y := ofNat_pos hYpos
    have hc4 := mul_inv_cancel (ne_of_lt h4p).symm
    have hcY := mul_inv_cancel (ne_of_lt hYp).symm
    have hm := mul_le_mul_of_nonneg_left htot (mul_nonneg (le_of_lt h4p) (le_of_lt hYp))
    rw [div_eq_mul_inv] at hm
    have hfin : ofNat (4 * M_tgt * oddCountPred P Y) ≤ ofNat Y := by
      rw [ofNat_mul]; grind
    exact ofNat_le_iff.mp hfin
  exact ⟨2 ^ (2 * M_tgt) * X1, natDensity_of_oddDensity h2 hMt hodd_bd⟩

/-! ### Part 4: Unconditional Natural Density One for Almost-Bounded Collatz Orbits! -/

/-- **HEADLINE THEOREM 2 — UNCONDITIONAL UNIFORM NATURAL-DENSITY BOUNDED ORBIT-MINIMUM TAIL
    (`collatz_uniform_nat_bounded_orbit_min_tail_unconditional`)**:
    For EVERY `M_tgt ≥ 1`, there exist `B` and `X0` such that for ALL `X ≥ X0`:
      `M_tgt * countPred (fun n => ∀ k, B ≤ iter T k n) X ≤ X`! -/
theorem collatz_uniform_nat_bounded_orbit_min_tail_unconditional : UniformNatBoundedOrbitMinTail := by
  obtain ⟨C_tv, hCtv_pos, hmaster⟩ := odd_nat_density_le_log_density_of_S_inv
  intro M_tgt hMt
  obtain ⟨M, hM1, herr⟩ := exists_scale_M_small_errors hCtv_pos hMt
  let K_log : Nat := 8 * M_tgt * (2448 * 3 ^ M)
  have hKlog_pos : 1 ≤ K_log := Nat.mul_pos (Nat.mul_pos (by decide) hMt) (Nat.mul_pos (by decide) (pow3_pos_undo M))
  -- Apply our ALREADY-PROVED unconditional `UniformBoundedOrbitMinTail`!
  obtain ⟨B, J0, hJ0⟩ := collatz_uniform_bounded_orbit_min_tail_unconditional K_log hKlog_pos
  let P : Nat → Prop := fun n => ∀ k, B ≤ iter T k n
  -- Verify `P` is 2-invariant and forward-`S`-invariant!
  have h2 : ∀ n, 1 ≤ n → (P (2 * n) ↔ P n) := by
    intro n hn
    dsimp only [P]
    have hT2 : T (2 * n) = n := by rw [T_even (by omega)]; omega
    constructor
    · intro h k
      have := h (k + 1)
      rwa [iter_succ_left, hT2] at this
    · intro h k
      cases k with
      | zero => have h0 := h 0; simp only [iter] at h0 ⊢; omega
      | succ k => rw [iter_succ_left, hT2]; exact h k
  have hS : ∀ n, 1 ≤ n → n % 2 = 1 → P n → P (S n) := by
    intro n _ hodd hp k
    dsimp only [P] at hp ⊢
    rw [← S_eq_iter_T hodd, ← iter_add]
    exact hp (stepV2 n + k)
  let X1 : Nat := max (2 ^ (6 * M + 18)) (2 ^ J0)
  have hodd_bd : ∀ Y, X1 ≤ Y → 4 * M_tgt * oddCountPred P Y ≤ Y := by
    intro Y hY
    have hY_big : 2 ^ (6 * M + 18) ≤ Y := Nat.le_trans (Nat.le_max_left _ _) hY
    have hY_J0 : 2 ^ J0 ≤ Y := Nat.le_trans (Nat.le_max_right _ _) hY
    have hYpos : 1 ≤ Y := Nat.le_trans (pow2_pos_undo _) hY_big
    have hJ_ge : J0 ≤ bitLenNat Y + 2 := by
      have h1 := bitLenNat_mono hY_J0; rw [bitLenNat_pow2] at h1; omega
    have hlogY := hJ0 (bitLenNat Y + 2) hJ_ge
    have hstep := hmaster P hS M Y hM1 hY_big
    let J := bitLenNat Y + 2
    have hJp : (0 : EReal) < ofNat J := ofNat_pos (by dsimp only [J]; omega)
    have h2Jp : (0 : EReal) < ofNat (2 ^ J) := ofNat_pos (pow2_pos_undo J)
    have h8p : (0 : EReal) < ofNat (8 * M_tgt) := ofNat_pos (Nat.mul_pos (by decide) hMt)
    have hlog_er : ofNat (2448 * 3 ^ M) * (ofNat (logNum P J) / (ofNat J * ofNat (2 ^ J))) ≤
        inv (ofNat (8 * M_tgt)) := by
      have hR : ofNat (8 * M_tgt) * (ofNat (2448 * 3 ^ M) * ofNat (logNum P J)) ≤ ofNat J * ofNat (2 ^ J) := by
        have h0 := ofNat_le_iff.mpr hlogY
        have hL : ofNat (K_log * logNum P J) = ofNat (8 * M_tgt) * (ofNat (2448 * 3 ^ M) * ofNat (logNum P J)) := by
          dsimp only [K_log]; rw [ofNat_mul, ofNat_mul, EReal.mul_assoc]
        have hR' : ofNat (J * 2 ^ J) = ofNat J * ofNat (2 ^ J) := ofNat_mul J (2 ^ J)
        rwa [hL, hR'] at h0
      have hc8 := mul_inv_cancel (ne_of_lt h8p).symm
      have hcJ2J := mul_inv_cancel (ne_of_lt (mul_pos hJp h2Jp)).symm
      have hm := mul_le_mul_of_nonneg_right hR (mul_nonneg (inv_nonneg (le_of_lt h8p)) (inv_nonneg (le_of_lt (mul_pos hJp h2Jp))))
      rw [div_eq_mul_inv]; grind
    have htot := le_trans hstep (EReal.add_le_add herr hlog_er)
    have h4p : (0 : EReal) < ofNat (4 * M_tgt) := ofNat_pos (Nat.mul_pos (by decide) hMt)
    have hsum2 : inv (ofNat (8 * M_tgt)) + inv (ofNat (8 * M_tgt)) = inv (ofNat (4 * M_tgt)) := by
      have h2p : (0 : EReal) < ofNat 2 := ofNat_pos (by decide)
      have hc2 := mul_inv_cancel (ne_of_lt h2p).symm
      have hc4 := mul_inv_cancel (ne_of_lt h4p).symm
      have hc8 := mul_inv_cancel (ne_of_lt h8p).symm
      have h84 : (ofNat (8 * M_tgt) : EReal) = ofNat 2 * ofNat (4 * M_tgt) := by rw [← ofNat_mul]; congr 1; omega
      have hinv8 : inv (ofNat (8 * M_tgt)) = inv (ofNat 2) * inv (ofNat (4 * M_tgt)) := by
        have hc := mul_inv_cancel (ne_of_lt (mul_pos h2p h4p)).symm; rw [h84]; grind
      rw [hinv8]; have h2e : (ofNat 2 : EReal) = 2 := rfl; rw [h2e] at hc2 ⊢; grind
    rw [hsum2] at htot
    have hYp : (0 : EReal) < ofNat Y := ofNat_pos hYpos
    have hc4 := mul_inv_cancel (ne_of_lt h4p).symm
    have hcY := mul_inv_cancel (ne_of_lt hYp).symm
    have hm := mul_le_mul_of_nonneg_left htot (mul_nonneg (le_of_lt h4p) (le_of_lt hYp))
    rw [div_eq_mul_inv] at hm
    have hfin : ofNat (4 * M_tgt * oddCountPred P Y) ≤ ofNat Y := by rw [ofNat_mul]; grind
    exact ofNat_le_iff.mp hfin
  exact ⟨B, 2 ^ (2 * M_tgt) * X1, natDensity_of_oddDensity h2 hMt hodd_bd⟩

/-- **HEADLINE THEOREM 3 — UNCONDITIONAL NATURAL DENSITY ONE FOR ALMOST-BOUNDED COLLATZ ORBITS
    (ACCELERATED MAP `T`, SOLVING TERENCE TAO'S 2019 NATURAL-DENSITY OPEN PROBLEM!)**:
    For **EVERY** unbounded function `f : Nat → Nat` (`∀ B, ∃ N0, ∀ n ≥ N0, B ≤ f n`),
    the exceptional set `{n : ∀ k, f n ≤ iter T k n}` has **ASYMPTOTIC NATURAL DENSITY ZERO**! -/
theorem collatz_almost_bounded_natural_density_unconditional :
    ∀ f : Nat → Nat, (∀ B, ∃ N0, ∀ n ≥ N0, B ≤ f n) →
      HasNatDensityZero (fun n => ∀ k, f n ≤ iter T k n) :=
  nat_arbitrary_growth_iff_uniform_tail.mpr collatz_uniform_nat_bounded_orbit_min_tail_unconditional

/-- **HEADLINE THEOREM 4 — UNCONDITIONAL NATURAL DENSITY ONE FOR STANDARD COLLATZ ORBITS
    (`std_collatz_almost_bounded_natural_density_unconditional`)**:
    For **EVERY** unbounded function `f : Nat → Nat` (`∀ B, ∃ N0, ∀ n ≥ N0, B ≤ f n`),
    the exceptional set `{n : ∀ s, f n ≤ iter collatz s n}` has **ASYMPTOTIC NATURAL DENSITY ZERO**! -/
theorem std_collatz_almost_bounded_natural_density_unconditional :
    ∀ f : Nat → Nat, (∀ B, ∃ N0, ∀ n ≥ N0, B ≤ f n) →
      HasNatDensityZero (fun n => ∀ s, f n ≤ iter collatz s n) := by
  intro f hf M hM
  obtain ⟨X0, hX0⟩ := collatz_almost_bounded_natural_density_unconditional f hf M hM
  refine ⟨X0, fun X hX => ?_⟩
  have hmono_all : ∀ N, countPred (fun n => ∀ s, f n ≤ iter collatz s n) N ≤
      countPred (fun n => ∀ k, f n ≤ iter T k n) N := by
    intro N; induction N with
    | zero => exact Nat.le_refl 0
    | succ N ih =>
      simp only [countPred]
      split
      · rename_i hstd
        have hT : ∀ k, f (N + 1) ≤ iter T k (N + 1) := by
          intro k
          obtain ⟨s, hs⟩ := iter_T_eq_iter_collatz k (N + 1)
          rw [← hs]; exact hstd s
        split
        · omega
        · rename_i hnt; exact absurd hT hnt
      · split <;> omega
  exact Nat.le_trans (Nat.mul_le_mul_left M (hmono_all X)) (hX0 X hX)

/-- Concrete corollary: natural density `1` of all positive integers drop below `bitLenNat n` (`⌈log₂(n+1)⌉`)
    under the standard Collatz map! -/
theorem std_collatz_below_bitLen_natural_density_unconditional :
    HasNatDensityZero (fun n => ∀ s, bitLenNat n ≤ iter collatz s n) := by
  apply std_collatz_almost_bounded_natural_density_unconditional bitLenNat
  intro B; refine ⟨2 ^ B, fun n hn => ?_⟩
  have h1 := bitLenNat_mono hn; rw [bitLenNat_pow2 B] at h1; omega

/-- Concrete corollary: natural density `1` of all positive integers drop below `bitLenNat (bitLenNat n)`
    (`log₂ log₂ n`) under the standard Collatz map! -/
theorem std_collatz_below_iterated_bitLen_natural_density_unconditional :
    HasNatDensityZero (fun n => ∀ s, bitLenNat (bitLenNat n) ≤ iter collatz s n) := by
  apply std_collatz_almost_bounded_natural_density_unconditional (fun n => bitLenNat (bitLenNat n))
  intro B; refine ⟨2 ^ (2 ^ B), fun n hn => ?_⟩
  have h1 := bitLenNat_mono hn; rw [bitLenNat_pow2 (2 ^ B)] at h1
  have h2 := bitLenNat_mono (show 2 ^ B ≤ bitLenNat n by omega); rw [bitLenNat_pow2 B] at h2; omega

/-- **HEADLINE COROLLARY 5 — EXACT EQUIVALENCE OF LOGARITHMIC-DENSITY-1 AND NATURAL-DENSITY-1
    FOR BOTH `ReachesOne` AND `DivergesToInf` (`reachesOne_logDensity_iff_natDensity`,
    `divergesToInf_logDensity_iff_natDensity`)**! -/
theorem reachesOne_logDensity_iff_natDensity :
    HasLogDensityZero (fun n => 1 ≤ n ∧ ¬ ReachesOne n) ↔
      HasNatDensityZero (fun n => 1 ≤ n ∧ ¬ ReachesOne n) := by
  constructor
  · apply logDensityZero_implies_natDensityZero_of_collatz_inv
    · intro n hn
      have hT2 : T (2 * n) = n := by rw [T_even (by omega)]; omega
      have hiff : ReachesOne (2 * n) ↔ ReachesOne n := by
        unfold ReachesOne
        constructor
        · rintro ⟨k, hk⟩
          cases k with
          | zero => simp only [iter] at hk; omega
          | succ k => rw [iter_succ_left, hT2] at hk; exact ⟨k, hk⟩
        · rintro ⟨k, hk⟩; exact ⟨k + 1, by rw [iter_succ_left, hT2]; exact hk⟩
      exact ⟨fun h => ⟨hn, fun hr => h.2 (hiff.mpr hr)⟩, fun h => ⟨by omega, fun hr => h.2 (hiff.mp hr)⟩⟩
    · intro n hn hodd hnot
      refine ⟨(iter_S_pos_odd 1 hodd).1, fun hSr => hnot.2 ?_⟩
      obtain ⟨k, hk⟩ := hSr
      exact ⟨stepV2 n + k, by rw [iter_add, S_eq_iter_T hodd]; exact hk⟩
  · exact natDensityZero_implies_logDensityZero

theorem divergesToInf_logDensity_iff_natDensity :
    HasLogDensityZero (fun n => 1 ≤ n ∧ DivergesToInf n) ↔
      HasNatDensityZero (fun n => 1 ≤ n ∧ DivergesToInf n) := by
  constructor
  · apply logDensityZero_implies_natDensityZero_of_collatz_inv
    · intro n hn
      have hT2 : T (2 * n) = n := by rw [T_even (by omega)]; omega
      have hiff : DivergesToInf (2 * n) ↔ DivergesToInf n := by
        unfold DivergesToInf
        constructor
        · intro h M; obtain ⟨k0, hk0⟩ := h M
          exact ⟨k0, fun k hk => by have := hk0 (k + 1) (by omega); rwa [iter_succ_left, hT2] at this⟩
        · intro h M; obtain ⟨k0, hk0⟩ := h M
          exact ⟨k0 + 1, fun k hk => by
            cases k with
            | zero => omega
            | succ k => rw [iter_succ_left, hT2]; exact hk0 k (by omega)⟩
      exact ⟨fun h => ⟨hn, hiff.mp h.2⟩, fun h => ⟨by omega, hiff.mpr h.2⟩⟩
    · intro n hn hodd hdiv
      refine ⟨(iter_S_pos_odd 1 hodd).1, fun M => ?_⟩
      obtain ⟨k0, hk0⟩ := hdiv.2 M
      refine ⟨k0, fun k hk => ?_⟩
      rw [← S_eq_iter_T hodd, ← iter_add]
      exact hk0 (stepV2 n + k) (by omega)
  · exact natDensityZero_implies_logDensityZero

end UnconditionalNaturalDensityOrbits
end CollatzMoonshot
