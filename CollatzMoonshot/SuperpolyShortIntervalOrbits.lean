import CollatzMoonshot.AdelicSyracuseMixingAndL32Bridge
import CollatzMoonshot.Basic
import CollatzMoonshot.DensityZero
import CollatzMoonshot.DeterministicSyracuseEquidistribution
import CollatzMoonshot.DistinctnessCycleLawAndFutureMinimaDensity
import CollatzMoonshot.ElemLog
import CollatzMoonshot.ElemReal
import CollatzMoonshot.ElemTrig
import CollatzMoonshot.FixedShiftSyracuseShell
import CollatzMoonshot.FixedShiftTotalVariation
import CollatzMoonshot.KrasikovLagarias
import CollatzMoonshot.PureTvTaoBridge
import CollatzMoonshot.SuperpolyNaturalDensityOrbits
import CollatzMoonshot.SuperpolySyracuseFourier
import CollatzMoonshot.Syracuse
import CollatzMoonshot.UnconditionalNaturalDensityOrbits

/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

Module: CollatzMoonshot.SuperpolyShortIntervalOrbits
Pure core Lean 4 (zero Mathlib, zero sorry, zero native_decide, zero custom axioms,
zero set_option overrides).

**UNCONDITIONAL QUASI-POLYNOMIAL (`exp(-c (ln ln B)^2)`) AND ALL-`A` SUPER-POLYNOMIAL
(`O_A((log B)^{-A})`) SHORT-INTERVAL COLLATZ ORBIT CONTRACTION ON EVERY `(X, X + H]`**

Establishes a completely original short-interval generalization of `SuperpolyNaturalDensityOrbits`
using the **truncated scale-coupled interval natural-density functional**:

  `syrShortNatDens P M Z_lo Z_hi :=`
  `  (1 / (Z_hi - Z_lo)) * ∑_{r ≤ 5*M/2} ∑_{w < 3^M} fixedShiftCount M r w *`
  `    oddResCountInt P M ⌊3^M Z_lo / 2^r⌋ ⌊3^M Z_hi / 2^r⌋ w`.

## Core Original Mechanisms (100% Pure Elementary Core Lean 4)
1. **Zero-Drift Lower Endpoint & Exact Aspect-Ratio Preservation**:
   Under `m ≥ 1` Syracuse steps with `totalShift m n = r`, `syracuseConst m n ≥ 1` guarantees
   that `n > ⌊x_lo⌋ ⟹ S^m(n) > ⌊3^m x_lo / 2^r⌋` with **ZERO lower-endpoint drift** (`Z_lo' = Z_lo`),
   while the upper endpoint shifts only by `+ 2^{-m} W` (`W = Z_hi - Z_lo`, `W' = (1 + 2^{-m}) W`).
   Consequently, the aspect ratio `Z_hi / W` **NEVER INCREASES** (`Z_hi' / W' ≤ Z_hi / W`), and
   under marginalization `M + m → M_1`, both endpoints scale by the exact same factor `3^k / 2^s`,
   preserving the invariant `Z_hi ≤ ρ * W` down the entire `2^{2^j}` descent ladder!
2. **Truncated-`5M/2` Scale-Uniform Contraction (Zero `Z_hi` Error Dependence!)**:
   Truncating the functional at `R_0 = 5*M/2` ensures `2^r ≤ 2^{8*(M+m)} ≤ W` for EVERY active shift,
   completely eliminating the `W < 2^r` regime and giving a one-step contraction whose TV and Chernoff
   error terms are **100% INDEPENDENT of `X` and `Z_hi / W`**!
3. **Zero-Remainder Dyadic Odd-Part Decomposition**:
   On `(X, X + H]`, `countPredInt (BadOrbit B_eff) X (X + H)` expands exactly as
   `∑_{v < bitLenNat H} oddCountPredInt (BadOrbit B_eff) (X / 2^v) ((X + H) / 2^v)` with
   **ZERO remainder at `V = bitLenNat H`** (every `n ≤ (X + H) / 2^V` already satisfies `n < B_eff`!),
   yielding completely uniform quasi-polynomial and all-`A` super-polynomial bounds over EVERY
   `X : Nat`, EVERY `H ≥ 1`, and EVERY `B ≥ 4`.
4. **Headline Unconditional Results (Both Accelerated `T` and Standard `collatz`)**:
   - **Universal Short-Interval Contraction**: On EVERY `(X, X + H]`, the fraction of integers whose
     Collatz orbit stays `≥ (2 * (X / H) + 4) * B` is `≤ C * exp(-c * (ln (bitLenNat B))^2) ≪_A (bitLenNat B)^{-A}`.
   - **Uniform Fixed-Width Windows at Infinity**: For EVERY contraction ratio `K ≥ 1`, EVERY `B ≥ 4`,
     EVERY window width `H ≥ 8 * K * B`, and EVERY arbitrarily large `X ≥ H` (`X → ∞`), at most
     `C * exp(-c * (ln (bitLenNat B))^2)` of integers in `(X, X + H]` fail to drop below `X / K`!
   - **Uniform Short-Interval Sparsity of Global Future Minima & Counterexamples**: On EVERY window
     `(X, X + H]` with `X ≥ H ≥ 32` (uniformly as `X → ∞`), the density of `IsGlobalFutureMin`,
     `IsStdGlobalFutureMin`, and `IsMinimalCounterexample` is `≤ C * exp(-c * (ln (bitLenNat H))^2) ≪_A (bitLenNat H)^{-A}`
     (massively strengthening Terras's `O(1 / √(log H))` barrier to quasi- and super-polynomial!).
   - **Power-Short Intervals `(X, X + X^θ]`**: On `(X, X + H]` with `H ≥ X^{p/q}` (e.g., `H = ⌈√X⌉`),
     almost all integers drop below `(2 * (X / H) + 4) * B` (`X^{1 - θ} * B`), beating Terras/Korec's
     `X^{1 - 0.2075 θ}` by nearly 5× in the exponent!
-/


namespace CollatzMoonshot
namespace SuperpolyShortIntervalOrbits

open EReal
open SyracuseEntropy
open SyracuseFourierDecay
open FixedShiftSyracuseShell
open DeterministicSyracuseEquidistribution
open SuperpolySyracuseFourier
open AdelicSyracuseMixing
open LiftedTiltedCLT
open UnconditionalAlmostBoundedOrbits
open FixedShiftTotalVariation
open UnconditionalNaturalDensityOrbits
open SuperpolyNaturalDensityOrbits
open DistinctnessCycleLawAndFutureMinimaDensity
open Classical

/-! ### Part 0: Elementary Helpers & Interval Counting Functions -/

section Part0

private theorem pow2_pos_si (n : Nat) : 0 < 2 ^ n := Nat.pow_pos (by decide : 0 < 2)
private theorem pow3_pos_si (n : Nat) : 0 < 3 ^ n := Nat.pow_pos (by decide : 0 < 3)

private theorem add_nonneg_si {a b : EReal} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by grind
private theorem add_pos_si {a b : EReal} (ha : 0 < a) (hb : 0 < b) : 0 < a + b := by grind
private theorem le_of_eq_si {a b : EReal} (h : a = b) : a ≤ b := by rw [h]; exact le_refl _
private theorem le_add_of_nonneg_right_si {a b : EReal} (hb : 0 ≤ b) : a ≤ a + b := by
  have h := EReal.add_le_add (le_refl a) hb; rwa [EReal.add_zero] at h
private theorem le_abs_si (x : EReal) : x ≤ x.abs := by
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx]; exact le_refl _
  · rw [abs_of_nonpos (le_of_lt (EReal.not_le.mp hx))]; grind

private theorem pow_nonneg_si {x : EReal} (hx : 0 ≤ x) (n : Nat) : 0 ≤ x ^ n := by
  induction n with
  | zero => exact le_of_lt zero_lt_one
  | succ n ih => exact mul_nonneg ih hx

private theorem pow_mono_si {x y : EReal} (hx : 0 ≤ x) (hxy : x ≤ y) (n : Nat) : x ^ n ≤ y ^ n := by
  induction n with
  | zero => exact le_refl 1
  | succ n ih => exact mul_le_mul ih hxy hx (pow_nonneg_si (le_trans hx hxy) n)

private theorem pow_add_si (x : EReal) (a b : Nat) : x ^ (a + b) = x ^ a * x ^ b := by
  induction b with
  | zero => rw [Nat.add_zero]; change x ^ a = x ^ a * 1; rw [EReal.mul_one]
  | succ b ih => rw [← Nat.add_assoc]; change x ^ (a + b) * x = x ^ a * (x ^ b * x); rw [ih, EReal.mul_assoc]

private theorem pow_mul_si (x : EReal) (a b : Nat) : x ^ (a * b) = (x ^ a) ^ b := by
  induction b with
  | zero => rw [Nat.mul_zero]; rfl
  | succ b ih => rw [Nat.mul_succ, pow_add_si, ih]; rfl

private theorem ofNat_pow_si (a n : Nat) : ofNat (a ^ n) = (ofNat a) ^ n := by
  induction n with
  | zero => rw [Nat.pow_zero, ofNat_one]; rfl
  | succ n ih => rw [Nat.pow_succ, ofNat_mul, ih]; rfl

private theorem one_pow_si (n : Nat) : (1 : EReal) ^ n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => change (1 : EReal) ^ n * 1 = 1; rw [ih, EReal.mul_one]

private theorem pow_ge_one_si {x : EReal} (hx : 1 ≤ x) (n : Nat) : (1 : EReal) ≤ x ^ n := by
  have h := pow_mono_si (le_of_lt zero_lt_one) hx n
  rwa [one_pow_si] at h

private theorem ite_eq_left_si {α : Type} {P : Prop} [Decidable P] {a b : α} (h : P) :
    (if P then a else b) = a := by simp only [h, ↓reduceIte]
private theorem ite_eq_right_si {α : Type} {P : Prop} [Decidable P] {a b : α} (h : ¬ P) :
    (if P then a else b) = b := by simp only [h, ↓reduceIte]

private theorem sumRange_zero_si (N : Nat) : sumRange N (fun _ => 0) = 0 := by
  induction N with | zero => rfl | succ N ih => simp [sumRange, ih]

private theorem sumRange_add_si (N : Nat) (f g : Nat → Nat) :
    sumRange N (fun i => f i + g i) = sumRange N f + sumRange N g := by
  induction N with | zero => rfl | succ N ih => simp only [sumRange, ih]; omega

private theorem sumRange_const_si (N c : Nat) : sumRange N (fun _ => c) = N * c := by
  induction N with | zero => simp [sumRange] | succ N ih => simp only [sumRange, ih, Nat.succ_mul]

private theorem sumRange_congr_si {N : Nat} {f g : Nat → Nat} (h : ∀ i, i < N → f i = g i) :
    sumRange N f = sumRange N g := by
  induction N with
  | zero => rfl
  | succ N ih => simp only [sumRange, ih (fun i hi => h i (by omega)), h N (by omega)]

private theorem sumRange_le_si {N : Nat} {f g : Nat → Nat} (h : ∀ i, i < N → f i ≤ g i) :
    sumRange N f ≤ sumRange N g := by
  induction N with
  | zero => exact Nat.le_refl 0
  | succ N ih =>
    simp only [sumRange]
    exact Nat.add_le_add (ih fun i hi => h i (by omega)) (h N (by omega))

private theorem sumRange_append_si (A B : Nat) (f : Nat → Nat) :
    sumRange (A + B) f = sumRange A f + sumRange B (fun i => f (A + i)) := by
  induction B with
  | zero => rw [Nat.add_zero]; rfl
  | succ B ih =>
    rw [← Nat.add_assoc]; simp only [sumRange, ih]; omega

private theorem sumRange_swap_si (A B : Nat) (f : Nat → Nat → Nat) :
    sumRange A (fun i => sumRange B (fun j => f i j)) =
      sumRange B (fun j => sumRange A (fun i => f i j)) := by
  induction A with
  | zero => simp [sumRange, sumRange_zero_si]
  | succ A ih => simp only [sumRange, ih, sumRange_add_si]

private theorem sumRange_mul_left_si (N c : Nat) (f : Nat → Nat) :
    c * sumRange N f = sumRange N (fun i => c * f i) := by
  induction N with
  | zero => simp [sumRange]
  | succ N ih => simp only [sumRange, Nat.mul_add, ih]

private theorem sumRange_mul_right_si (N c : Nat) (f : Nat → Nat) :
    sumRange N f * c = sumRange N (fun i => f i * c) := by
  induction N with
  | zero => simp [sumRange]
  | succ N ih => simp only [sumRange, Nat.add_mul, ih]

private theorem sumRange_mul_decomp_si (Q M : Nat) (f : Nat → Nat) :
    sumRange (Q * M) f = sumRange M (fun r => sumRange Q (fun q => f (r + q * M))) := by
  induction Q with
  | zero => simp [sumRange, sumRange_zero_si]
  | succ Q ih =>
    rw [Nat.succ_mul, sumRange_append_si, ih]
    have h1 : sumRange M (fun r => sumRange Q (fun q => f (r + q * M))) + sumRange M (fun r => f (Q * M + r)) =
        sumRange M (fun r => sumRange Q (fun q => f (r + q * M)) + f (r + Q * M)) := by
      rw [← sumRange_add_si]
      exact sumRange_congr_si fun r _ => by rw [Nat.add_comm (Q * M) r]
    rw [h1]; rfl

private theorem sumRange_ite_eq_si (N a : Nat) (f : Nat → Nat) (ha : a < N) :
    sumRange N (fun i => if i = a then f i else 0) = f a := by
  induction N with
  | zero => omega
  | succ N ih =>
    simp only [sumRange]
    by_cases h : N = a
    · subst h
      have h0 : sumRange N (fun i => if i = N then f i else 0) = 0 := by
        rw [sumRange_congr_si (g := fun _ => 0) (fun i hi => ite_eq_right_si (by omega)), sumRange_zero_si]
      rw [h0, ite_eq_left_si rfl, Nat.zero_add]
    · rw [ite_eq_right_si h, Nat.add_zero, ih (by omega)]

private theorem sumRange_bij_si (N : Nat) (g gInv : Nat → Nat) (f : Nat → Nat)
    (hg : ∀ i, i < N → g i < N) (hgi : ∀ j, j < N → gInv j < N)
    (hl : ∀ i, i < N → gInv (g i) = i) (hr : ∀ j, j < N → g (gInv j) = j) :
    sumRange N (fun i => f (g i)) = sumRange N f := by
  have h1 : sumRange N (fun i => f (g i)) =
      sumRange N (fun i => sumRange N (fun j => if j = g i then f j else 0)) :=
    sumRange_congr_si fun i hi => (sumRange_ite_eq_si N (g i) f (hg i hi)).symm
  rw [h1, sumRange_swap_si]
  apply sumRange_congr_si; intro j hj
  have h2 : sumRange N (fun i => if j = g i then f j else 0) =
      sumRange N (fun i => if i = gInv j then f j else 0) :=
    sumRange_congr_si fun i hi => by
      by_cases he : i = gInv j
      · subst he; rw [ite_eq_left_si (hr j hj).symm, ite_eq_left_si rfl]
      · rw [ite_eq_right_si (fun hc => he (by rw [← hl i hi, ← hc])), ite_eq_right_si he]
  rw [h2, sumRange_ite_eq_si N (gInv j) (fun _ => f j) (hgi j hj)]

private theorem sumRange_le_of_inj_si {A B : Nat} {P Q : Nat → Prop} {f : Nat → Nat}
    (hf_mem : ∀ i, i < A → P i → f i < B ∧ Q (f i))
    (hf_inj : ∀ i1 i2, i1 < A → i2 < A → P i1 → P i2 → f i1 = f i2 → i1 = i2) :
    sumRange A (fun i => if P i then 1 else 0) ≤ sumRange B (fun j => if Q j then 1 else 0) := by
  have hrow : ∀ i, i < A → (if P i then 1 else 0) =
      sumRange B (fun j => if P i ∧ f i = j then 1 else 0) := by
    intro i hi
    by_cases hp : P i
    · rw [ite_eq_left_si hp]
      have hfb := (hf_mem i hi hp).1
      have hcon : sumRange B (fun j => if P i ∧ f i = j then 1 else 0) =
          sumRange B (fun j => if j = f i then 1 else 0) :=
        sumRange_congr_si fun j _ => by
          by_cases hj : j = f i
          · rw [ite_eq_left_si ⟨hp, hj.symm⟩, ite_eq_left_si hj]
          · rw [ite_eq_right_si (fun hc => hj hc.2.symm), ite_eq_right_si hj]
      rw [hcon, sumRange_ite_eq_si B (f i) (fun _ => 1) hfb]
    · rw [ite_eq_right_si hp]
      symm
      rw [sumRange_congr_si (g := fun _ => 0) (fun j _ => ite_eq_right_si (fun hc => hp hc.1)),
          sumRange_zero_si]
  rw [sumRange_congr_si hrow, sumRange_swap_si]
  apply sumRange_le_si; intro j _
  by_cases hex : ∃ i0, i0 < A ∧ P i0 ∧ f i0 = j
  · obtain ⟨i0, hi0, hp0, hf0⟩ := hex
    have hq := (hf_mem i0 hi0 hp0).2
    rw [hf0] at hq
    rw [ite_eq_left_si hq]
    have hcon : sumRange A (fun i => if P i ∧ f i = j then 1 else 0) =
        sumRange A (fun i => if i = i0 then 1 else 0) :=
      sumRange_congr_si fun i hi => by
        by_cases he : i = i0
        · subst he; rw [ite_eq_left_si ⟨hp0, hf0⟩, ite_eq_left_si rfl]
        · rw [ite_eq_right_si (fun hc => he (hf_inj i i0 hi hi0 hc.1 hp0 (hc.2.trans hf0.symm))),
              ite_eq_right_si he]
    rw [hcon, sumRange_ite_eq_si A i0 (fun _ => 1) hi0]; exact Nat.le_refl 1
  · rw [sumRange_congr_si (g := fun _ => 0) (fun i hi => ite_eq_right_si (fun hc => hex ⟨i, hi, hc⟩)),
        sumRange_zero_si]
    exact Nat.zero_le _

private theorem sumRangeR_ofNat_si (N : Nat) (f : Nat → Nat) :
    sumRangeR N (fun i => ofNat (f i)) = ofNat (sumRange N f) := by
  induction N with
  | zero => rw [sumRangeR_zero]; rfl
  | succ N ih => rw [sumRangeR_succ, ih]; simp only [sumRange, ofNat_add]

private theorem sumRangeR_append_si (A B : Nat) (f : Nat → EReal) :
    sumRangeR (A + B) f = sumRangeR A f + sumRangeR B (fun i => f (A + i)) := by
  induction B with
  | zero => rw [Nat.add_zero, sumRangeR_zero, EReal.add_zero]
  | succ B ih => rw [← Nat.add_assoc, sumRangeR_succ, ih, sumRangeR_succ, EReal.add_assoc]

private theorem sumRangeR_mul_decomp_si (Q M : Nat) (f : Nat → EReal) :
    sumRangeR (Q * M) f = sumRangeR M (fun r => sumRangeR Q (fun q => f (r + q * M))) := by
  induction Q with
  | zero =>
    rw [Nat.zero_mul, sumRangeR_zero]
    symm
    rw [sumRangeR_congr (g := fun _ => (0 : EReal)) (fun _ _ => sumRangeR_zero _), sumRangeR_zero_fn]
  | succ Q ih =>
    rw [Nat.succ_mul, sumRangeR_append_si, ih]
    have h1 : sumRangeR M (fun r => sumRangeR Q (fun q => f (r + q * M))) + sumRangeR M (fun r => f (Q * M + r)) =
        sumRangeR M (fun r => sumRangeR Q (fun q => f (r + q * M)) + f (r + Q * M)) := by
      rw [← sumRangeR_add]
      exact sumRangeR_congr fun r _ => by rw [Nat.add_comm (Q * M) r]
    rw [h1]
    exact sumRangeR_congr fun r _ => (sumRangeR_succ _ _).symm

/-- `countPredInt P L U`: exact count of integers `n ∈ (L, U]` (`L < n ≤ U`) satisfying `P`. -/
noncomputable def countPredInt (P : Nat → Prop) (L U : Nat) : Nat :=
  countPred P U - countPred P L

/-- `oddCountPredInt P L U`: exact count of odd integers `n ∈ (L, U]` satisfying `P`. -/
noncomputable def oddCountPredInt (P : Nat → Prop) (L U : Nat) : Nat :=
  oddCountPred P U - oddCountPred P L

/-- `oddResCountInt P M L U w`: exact count of odd `n ∈ (L, U]` with `P n ∧ n % 3^M = w`. -/
noncomputable def oddResCountInt (P : Nat → Prop) (M L U w : Nat) : Nat :=
  oddResCount P M U w - oddResCount P M L w

private theorem countPred_mono_N_si (P : Nat → Prop) {L U : Nat} (hLU : L ≤ U) :
    countPred P L ≤ countPred P U := by
  induction U with
  | zero =>
    have hL0 : L = 0 := by omega
    subst hL0; exact Nat.le_refl 0
  | succ U ih =>
    by_cases h : L ≤ U
    · have := ih h; simp only [countPred]; split <;> omega
    · have heq : L = U + 1 := by omega
      subst heq; exact Nat.le_refl _

private theorem countPred_eq_sumRange_si (P : Nat → Prop) (N : Nat) :
    countPred P N = sumRange N (fun i => if P (i + 1) then 1 else 0) := by
  induction N with
  | zero => rfl
  | succ N ih => simp only [countPred, sumRange, ih]

theorem countPredInt_eq_sumRange (P : Nat → Prop) {L U : Nat} (hLU : L ≤ U) :
    countPredInt P L U = sumRange (U - L) (fun i => if P (L + i + 1) then 1 else 0) := by
  unfold countPredInt
  rw [countPred_eq_sumRange_si P U, countPred_eq_sumRange_si P L]
  conv => lhs; arg 1; arg 1; rw [show U = L + (U - L) by omega]
  rw [sumRange_append_si, Nat.add_sub_cancel_left]

theorem countPredInt_le_sub (P : Nat → Prop) (L U : Nat) :
    countPredInt P L U ≤ U - L := by
  by_cases hLU : L ≤ U
  · rw [countPredInt_eq_sumRange P hLU]
    have h1 := sumRange_le_si (N := U - L) (f := fun i => if P (L + i + 1) then 1 else 0)
      (g := fun _ => 1) (fun i _ => by split <;> omega)
    rwa [sumRange_const_si, Nat.mul_one] at h1
  · unfold countPredInt
    have := countPred_mono_N_si P (by omega : U ≤ L)
    omega

theorem countPredInt_mono_pred {P Q : Nat → Prop} (h : ∀ n, 1 ≤ n → P n → Q n)
    {L U : Nat} (hLU : L ≤ U) :
    countPredInt P L U ≤ countPredInt Q L U := by
  rw [countPredInt_eq_sumRange P hLU, countPredInt_eq_sumRange Q hLU]
  apply sumRange_le_si; intro i _
  by_cases hp : P (L + i + 1)
  · simp only [hp, h (L + i + 1) (by omega) hp, ↓reduceIte]; exact Nat.le_refl 1
  · simp only [hp, ↓reduceIte]; exact Nat.zero_le _

theorem countPredInt_zero_of_false {P : Nat → Prop} {L U : Nat} (hLU : L ≤ U)
    (hfalse : ∀ n, L < n → n ≤ U → ¬ P n) :
    countPredInt P L U = 0 := by
  rw [countPredInt_eq_sumRange P hLU]
  rw [sumRange_congr_si (g := fun _ => 0) (fun i hi => by
        have hf := hfalse (L + i + 1) (by omega) (by omega); simp only [hf, ↓reduceIte]),
      sumRange_zero_si]

private theorem oddResCount_eq_sumRange_si (P : Nat → Prop) (M N w : Nat) :
    oddResCount P M N w =
      sumRange ((N + 1) / 2) (fun j => if P (2 * j + 1) ∧ (2 * j + 1) % 3 ^ M = w then 1 else 0) := by
  induction N with
  | zero => rfl
  | succ N ih =>
    unfold oddResCount at ih ⊢
    simp only [countPred, ih]
    by_cases hodd : (N + 1) % 2 = 1
    · have hdiv : (N + 1 + 1) / 2 = (N + 1) / 2 + 1 := by omega
      have h2j : 2 * ((N + 1) / 2) + 1 = N + 1 := by omega
      rw [hdiv]; simp only [sumRange, h2j]
      by_cases h : P (N + 1) ∧ (N + 1) % 3 ^ M = w
      · simp only [hodd, h.1, h.2, and_self, ↓reduceIte]
      · simp only [hodd, h, true_and, ↓reduceIte]
    · have hdiv : (N + 1 + 1) / 2 = (N + 1) / 2 := by omega
      rw [hdiv]; simp only [hodd, false_and, ↓reduceIte, Nat.add_zero]

private theorem oddResCount_mono_N_si (P : Nat → Prop) (M : Nat) {L U : Nat} (hLU : L ≤ U) (w : Nat) :
    oddResCount P M L w ≤ oddResCount P M U w :=
  countPred_mono_N_si _ hLU

theorem oddResCountInt_eq_sumRange (P : Nat → Prop) (M : Nat) {L U : Nat} (hLU : L ≤ U) (w : Nat) :
    oddResCountInt P M L U w =
      sumRange ((U + 1) / 2 - (L + 1) / 2) (fun d =>
        let j := (L + 1) / 2 + d
        if P (2 * j + 1) ∧ (2 * j + 1) % 3 ^ M = w then 1 else 0) := by
  unfold oddResCountInt
  rw [oddResCount_eq_sumRange_si P M U w, oddResCount_eq_sumRange_si P M L w]
  have hdiv : (L + 1) / 2 ≤ (U + 1) / 2 := by omega
  conv => lhs; arg 1; arg 1; rw [show (U + 1) / 2 = (L + 1) / 2 + ((U + 1) / 2 - (L + 1) / 2) by omega]
  rw [sumRange_append_si, Nat.add_sub_cancel_left]

theorem oddResCountInt_mono_LU (P : Nat → Prop) (M : Nat) {L1 L2 U1 U2 : Nat}
    (hL : L1 ≤ L2) (hU : U1 ≤ U2) (w : Nat) :
    oddResCountInt P M L2 U1 w ≤ oddResCountInt P M L1 U2 w := by
  unfold oddResCountInt
  have h1 := oddResCount_mono_N_si P M hL w
  have h2 := oddResCount_mono_N_si P M hU w
  omega

theorem oddResCountInt_le_div_add_one (P : Nat → Prop) (M : Nat) {L U : Nat} (hLU : L ≤ U) (w : Nat) :
    oddResCountInt P M L U w ≤ (U - L) / 3 ^ M + 1 := by
  have hM : 0 < 3 ^ M := pow3_pos_si M
  have hcnt : oddResCountInt P M L U w ≤ sumRange (U - L) (fun i => if (L + i + 1) % 3 ^ M = w then 1 else 0) := by
    have h1 : oddResCountInt P M L U w ≤ countPredInt (fun n => n % 3 ^ M = w) L U := by
      unfold oddResCountInt countPredInt oddResCount
      have hstep : ∀ A B, A ≤ B →
          countPred (fun n => n % 2 = 1 ∧ P n ∧ n % 3 ^ M = w) B -
          countPred (fun n => n % 2 = 1 ∧ P n ∧ n % 3 ^ M = w) A ≤
          countPred (fun n => n % 3 ^ M = w) B - countPred (fun n => n % 3 ^ M = w) A := fun A B hAB => by
        rw [← countPredInt, ← countPredInt]
        exact countPredInt_mono_pred (fun _ _ h => h.2.2) hAB
      exact hstep L U hLU
    rw [countPredInt_eq_sumRange _ hLU] at h1
    exact Nat.le_trans h1 (Nat.le_of_eq (sumRange_congr_si fun i _ => by
      by_cases h : (L + i + 1) % 3 ^ M = w <;> simp [h]))
  refine Nat.le_trans hcnt ?_
  let Q := (U - L) / 3 ^ M + 1
  have hQ_ge : U - L ≤ Q * 3 ^ M := by
    dsimp only [Q]
    have hdm := Nat.div_add_mod (U - L) (3 ^ M)
    have hmod := Nat.mod_lt (U - L) hM
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]; omega
  have henl : sumRange (U - L) (fun i => if (L + i + 1) % 3 ^ M = w then 1 else 0) ≤
      sumRange (Q * 3 ^ M) (fun i => if (L + i + 1) % 3 ^ M = w then 1 else 0) := by
    conv => rhs; arg 1; rw [show Q * 3 ^ M = (U - L) + (Q * 3 ^ M - (U - L)) by omega]
    rw [sumRange_append_si]; exact Nat.le_add_right _ _
  refine Nat.le_trans henl ?_
  have hblk : ∀ q, sumRange (3 ^ M) (fun r => if (L + (q * 3 ^ M + r) + 1) % 3 ^ M = w then 1 else 0) ≤ 1 := by
    intro q
    by_cases hw : w < 3 ^ M
    · have hmod : ∀ r, (L + (q * 3 ^ M + r) + 1) % 3 ^ M = ((L + 1) % 3 ^ M + r) % 3 ^ M := fun r => by
        have hrew : L + (q * 3 ^ M + r) + 1 = (L + 1 + r) + q * 3 ^ M := by omega
        conv => lhs; rw [hrew, Nat.add_mul_mod_self_right, Nat.add_mod (L + 1) r]
        conv => rhs; rw [Nat.add_mod ((L + 1) % 3 ^ M) r, Nat.mod_mod]
      let a0 := (w + (3 ^ M - (L + 1) % 3 ^ M)) % 3 ^ M
      have ha0_lt : a0 < 3 ^ M := Nat.mod_lt _ hM
      have hcon : sumRange (3 ^ M) (fun r => if (L + (q * 3 ^ M + r) + 1) % 3 ^ M = w then 1 else 0) =
          sumRange (3 ^ M) (fun r => if r = a0 then 1 else 0) :=
        sumRange_congr_si fun r hr => by
          rw [hmod r]
          have hb_lt : (L + 1) % 3 ^ M < 3 ^ M := Nat.mod_lt _ hM
          have hiff : ((L + 1) % 3 ^ M + r) % 3 ^ M = w ↔ r = a0 := by
            constructor
            · intro heq
              have h1 : (((L + 1) % 3 ^ M + r) + (3 ^ M - (L + 1) % 3 ^ M)) % 3 ^ M =
                  (w + (3 ^ M - (L + 1) % 3 ^ M)) % 3 ^ M := by
                rw [Nat.add_mod ((L + 1) % 3 ^ M + r), heq, ← Nat.mod_eq_of_lt hw, ← Nat.add_mod, Nat.mod_eq_of_lt hw]
              have h2 : ((L + 1) % 3 ^ M + r) + (3 ^ M - (L + 1) % 3 ^ M) = r + 1 * 3 ^ M := by omega
              rw [h2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr] at h1
              exact h1
            · intro hre; subst hre
              dsimp only [a0]
              rw [Nat.add_mod_mod]
              have hrew : (L + 1) % 3 ^ M + (w + (3 ^ M - (L + 1) % 3 ^ M)) = w + 1 * 3 ^ M := by omega
              rw [hrew, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hw]
          by_cases h : r = a0
          · rw [ite_eq_left_si (hiff.mpr h), ite_eq_left_si h]
          · rw [ite_eq_right_si (fun hc => h (hiff.mp hc)), ite_eq_right_si h]
      rw [hcon, sumRange_ite_eq_si (3 ^ M) a0 (fun _ => 1) ha0_lt]; exact Nat.le_refl 1
    · rw [sumRange_congr_si (g := fun _ => 0) (fun r _ => ite_eq_right_si (by
        have := Nat.mod_lt (L + (q * 3 ^ M + r) + 1) hM; omega)), sumRange_zero_si]
      exact Nat.zero_le 1
  have hQ_le : ∀ T, sumRange (T * 3 ^ M) (fun i => if (L + i + 1) % 3 ^ M = w then 1 else 0) ≤ T := fun T => by
    induction T with
    | zero => rw [Nat.zero_mul]; exact Nat.le_refl 0
    | succ T ihT =>
      rw [Nat.succ_mul, sumRange_append_si]
      have h1 := hblk T
      omega
  exact hQ_le Q

private theorem oddResCount_marginal_si (P : Nat → Prop) (M1 k N w : Nat) (hw : w < 3 ^ M1) :
    sumRange (3 ^ k) (fun q => oddResCount P (M1 + k) N (w + q * 3 ^ M1)) = oddResCount P M1 N w := by
  induction N with
  | zero => exact sumRange_zero_si (3 ^ k)
  | succ N ih =>
    unfold oddResCount at ih ⊢
    simp only [countPred]
    rw [sumRange_add_si, ih]
    congr 1
    by_cases h1 : (N + 1) % 2 = 1 ∧ P (N + 1)
    · by_cases hmod : (N + 1) % 3 ^ M1 = w
      · conv => rhs; simp only [h1.1, h1.2, hmod, and_self, ↓reduceIte]
        let q0 := ((N + 1) % 3 ^ (M1 + k)) / 3 ^ M1
        have hq0_lt : q0 < 3 ^ k := by
          dsimp only [q0]
          have hlt : (N + 1) % 3 ^ (M1 + k) < 3 ^ M1 * 3 ^ k := by
            rw [← Nat.pow_add]; exact Nat.mod_lt (N + 1) (pow3_pos_si (M1 + k))
          exact Nat.div_lt_of_lt_mul hlt
        have hdm := Nat.div_add_mod ((N + 1) % 3 ^ (M1 + k)) (3 ^ M1)
        have hmod_low : ((N + 1) % 3 ^ (M1 + k)) % 3 ^ M1 = w := by
          have hdvd : 3 ^ M1 ∣ 3 ^ (M1 + k) := ⟨3 ^ k, Nat.pow_add 3 M1 k⟩
          rw [Nat.mod_mod_of_dvd _ hdvd, hmod]
        have hfull : (N + 1) % 3 ^ (M1 + k) = w + q0 * 3 ^ M1 := by
          dsimp only [q0]; rw [hmod_low] at hdm; rw [Nat.mul_comm] at hdm; omega
        refine Eq.trans (sumRange_congr_si (g := fun q => if q = q0 then 1 else 0) fun q _ => ?_)
          (sumRange_ite_eq_si (3 ^ k) q0 (fun _ => 1) hq0_lt)
        by_cases hq : q = q0
        · subst hq; simp only [h1.1, h1.2, hfull, and_self, ↓reduceIte]
        · have hne : ¬ ((N + 1) % 3 ^ (M1 + k) = w + q * 3 ^ M1) := fun h2 => hq (by
            have h3 : q0 * 3 ^ M1 = q * 3 ^ M1 := by omega
            exact (Nat.eq_of_mul_eq_mul_right (pow3_pos_si M1) h3).symm)
          simp only [h1.1, h1.2, hne, hq, and_false, ↓reduceIte]
      · simp only [h1.1, h1.2, hmod, and_false, ↓reduceIte]
        rw [sumRange_congr_si (g := fun _ => 0) (fun q _ => by
          have hne : ¬ ((N + 1) % 3 ^ (M1 + k) = w + q * 3 ^ M1) := fun h2 => by
            have hdvd : 3 ^ M1 ∣ 3 ^ (M1 + k) := ⟨3 ^ k, Nat.pow_add 3 M1 k⟩
            have h3 := congrArg (· % 3 ^ M1) h2
            rw [Nat.mod_mod_of_dvd _ hdvd, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hw] at h3
            exact hmod h3
          simp only [hne, and_false, ↓reduceIte]), sumRange_zero_si]
    · have hnot : ¬ ((N + 1) % 2 = 1 ∧ P (N + 1) ∧ (N + 1) % 3 ^ M1 = w) := fun hc => h1 ⟨hc.1, hc.2.1⟩
      simp only [hnot, ↓reduceIte]
      rw [sumRange_congr_si (g := fun _ => 0) (fun q _ => by
        have hnotq : ¬ ((N + 1) % 2 = 1 ∧ P (N + 1) ∧ (N + 1) % 3 ^ (M1 + k) = w + q * 3 ^ M1) :=
          fun hc => h1 ⟨hc.1, hc.2.1⟩
        simp only [hnotq, ↓reduceIte]), sumRange_zero_si]

theorem oddResCountInt_marginal (P : Nat → Prop) (M1 k : Nat) {L U : Nat} (hLU : L ≤ U)
    {w : Nat} (hw : w < 3 ^ M1) :
    sumRange (3 ^ k) (fun q => oddResCountInt P (M1 + k) L U (w + q * 3 ^ M1)) =
      oddResCountInt P M1 L U w := by
  have hsub : ∀ (N : Nat) (f g : Nat → Nat), (∀ i, i < N → g i ≤ f i) →
      sumRange N (fun i => f i - g i) + sumRange N g = sumRange N f := fun N f g hle => by
    rw [← sumRange_add_si]
    exact sumRange_congr_si fun i hi => Nat.sub_add_cancel (hle i hi)
  have h1 := hsub (3 ^ k) (fun q => oddResCount P (M1 + k) U (w + q * 3 ^ M1))
    (fun q => oddResCount P (M1 + k) L (w + q * 3 ^ M1))
    (fun q _ => oddResCount_mono_N_si P (M1 + k) hLU _)
  rw [oddResCount_marginal_si P M1 k U w hw, oddResCount_marginal_si P M1 k L w hw] at h1
  unfold oddResCountInt
  have h2 := oddResCount_mono_N_si P M1 hLU w
  omega

/-- For `m ≥ 1` and any odd `n ≥ 1`, `syracuseConst m n ≥ 1` (gives zero-drift lower endpoint!). -/
theorem syracuseConst_pos_of_pos {m n : Nat} (hm : 1 ≤ m) :
    1 ≤ syracuseConst m n := by
  cases m with
  | zero => omega
  | succ m' =>
    simp only [syracuseConst]
    have h2 := pow2_pos_si (totalShift m' n)
    omega

/-- Exact dyadic even-odd expansion on any interval `(L, U]` (`L ≤ U`) for any `2`-invariant `P`! -/
theorem countPredInt_even_odd_expand {P : Nat → Prop} (h2 : ∀ n, 1 ≤ n → (P (2 * n) ↔ P n)) :
    ∀ V L U : Nat, L ≤ U →
      countPredInt P L U =
        countPredInt P (L / 2 ^ V) (U / 2 ^ V) +
        sumRange V (fun v => oddCountPredInt P (L / 2 ^ v) (U / 2 ^ v)) := by
  have hstep : ∀ Y, countPred P Y = countPred P (Y / 2) + oddCountPred P Y := fun Y => by
    induction Y with
    | zero => rfl
    | succ Y ihY =>
      unfold oddCountPred at ihY ⊢
      simp only [countPred]
      by_cases hodd : (Y + 1) % 2 = 1
      · have hdiv : (Y + 1) / 2 = Y / 2 := by omega
        rw [hdiv]
        by_cases hp : P (Y + 1)
        · simp only [hodd, hp, and_self, ↓reduceIte]; omega
        · simp only [hodd, hp, true_and, ↓reduceIte]; omega
      · have heven : Y + 1 = 2 * ((Y + 1) / 2) := by omega
        have hdiv : (Y + 1) / 2 = Y / 2 + 1 := by omega
        rw [hdiv]; simp only [countPred, hodd, false_and, ↓reduceIte, Nat.add_zero]
        have hiff : P (Y + 1) ↔ P (Y / 2 + 1) := by
          rw [← hdiv]; conv => lhs; rw [heven]
          exact h2 ((Y + 1) / 2) (by omega)
        by_cases hp : P (Y / 2 + 1)
        · have hp1 : P (Y + 1) := hiff.mpr hp
          simp only [hp, hp1, ↓reduceIte]; omega
        · have hp1 : ¬ P (Y + 1) := fun hc => hp (hiff.mp hc)
          simp only [hp, hp1, ↓reduceIte]; omega
  have hstepInt : ∀ A B, A ≤ B → countPredInt P A B = countPredInt P (A / 2) (B / 2) + oddCountPredInt P A B := by
    intro A B hAB
    unfold countPredInt oddCountPredInt
    have hA := hstep A
    have hB := hstep B
    unfold oddCountPred at hA hB ⊢
    have h1 := countPred_mono_N_si P (Nat.div_le_div_right (c := 2) hAB)
    have h2' := countPred_mono_N_si (fun n => n % 2 = 1 ∧ P n) hAB
    omega
  intro V
  induction V with
  | zero => intro L U _; rw [Nat.pow_zero, Nat.div_one, Nat.div_one, sumRange, Nat.add_zero]
  | succ V ih =>
    intro L U hLU
    rw [ih L U hLU, sumRange, hstepInt (L / 2 ^ V) (U / 2 ^ V) (Nat.div_le_div_right hLU)]
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, show 2 ^ V * 2 = 2 ^ (V + 1) from (Nat.pow_succ 2 V).symm]
    omega

end Part0

/-! ### Part 1: Interval-Refined Single-Shift Pushforward & Shifted CRT Tail Bound -/

section Part1

private theorem pow2_mul_pow_inv2ModPow3_mod_si (M r : Nat) :
    (2 ^ r * (inv2ModPow3 M) ^ r) % 3 ^ M = 1 % 3 ^ M :=
  pow2_mul_pow_inv2ModPow3_mod M r

private theorem syracuseConst_lift_eq_si {m k r t : Nat} (hts : totalShift m (2 * k + 1) = r) :
    syracuseConst m (2 * (k + t * 2 ^ r) + 1) = syracuseConst m (2 * k + 1) := by
  have hlift := odd_lift_totalShift_iter (n := m) (k := k) (s := r) (t := t) (by omega)
  rw [Nat.mul_comm (2 ^ r) t, hts, show r + 1 - r = 1 by omega, Nat.pow_one] at hlift
  have horb1 := syracuse_orbit_eq m (n := 2 * (k + t * 2 ^ r) + 1) (by omega)
  have horb2 := syracuse_orbit_eq m (n := 2 * k + 1) (by omega)
  rw [hlift.1] at horb1
  rw [hts] at horb2
  rw [hlift.2, Nat.mul_add] at horb1
  have hrew : 2 ^ r * (3 ^ m * 2 * t) = 3 ^ m * (2 * (t * 2 ^ r)) := by ac_rfl
  rw [horb2, hrew] at horb1
  have hrew2 : 3 ^ m * (2 * (k + t * 2 ^ r) + 1) = 3 ^ m * (2 * k + 1) + 3 ^ m * (2 * (t * 2 ^ r)) := by grind
  rw [hrew2] at horb1
  omega

/-- **EXACT INTERVAL-REFINED SINGLE-SHIFT PUSHFORWARD (`odd_res_int_weighted_single_shift_pushforward_le`)**:
    For ANY forward-`S`-invariant `P`, ANY `m ≥ 1`, `M, r, L, U : Nat` (`L ≤ U`), and ANY nonnegative `q`:
      `∑_{w < 3^M} q w * #{n odd ∈ (L, U] : P n ∧ n % 3^M = w ∧ totalShift m n = r}`
      `≤ ∑_{u < 3^(m+M)} liftMeasureConv q M m r u * oddResCountInt P (m + M) ((3^m * (L + 1)) / 2^r) (syrTargetScale m r U) u`! -/
theorem odd_res_int_weighted_single_shift_pushforward_le {P : Nat → Prop}
    (hS : ∀ n, 1 ≤ n → n % 2 = 1 → P n → P (S n))
    {q : Nat → EReal} (hq : ∀ w, 0 ≤ q w)
    (M : Nat) {m : Nat} (hm : 1 ≤ m) (r : Nat) {L U : Nat} (hLU : L ≤ U) :
    sumRangeR (3 ^ M) (fun w =>
      q w * ofNat (sumRange ((U + 1) / 2 - (L + 1) / 2) (fun d =>
        let j := (L + 1) / 2 + d
        if P (2 * j + 1) ∧ (2 * j + 1) % 3 ^ M = w ∧ totalShift m (2 * j + 1) = r then 1 else 0))) ≤
      sumRangeR (3 ^ (m + M)) (fun u =>
        liftMeasureConv q M m r u *
          ofNat (oddResCountInt P (m + M) ((3 ^ m * (L + 1)) / 2 ^ r) (syrTargetScale m r U) u)) := by
  have hS_iter : ∀ t n, 1 ≤ n → n % 2 = 1 → P n → P (iter S t n) := by
    intro t; induction t with
    | zero => intro n _ _ hp; exact hp
    | succ t iht =>
      intro n hn hodd hp; rw [iter_succ_right]
      exact hS _ (iter_S_pos_odd t hodd).1 (iter_S_pos_odd t hodd).2 (iht n hn hodd hp)
  let N := 3 ^ (m + M)
  have hN_pos : 0 < N := pow3_pos_si (m + M)
  have hM_pos : 0 < 3 ^ M := pow3_pos_si M
  have hpow_eq : N = 3 ^ m * 3 ^ M := Nat.pow_add 3 m M
  let L_tgt := (3 ^ m * (L + 1)) / 2 ^ r
  let U_tgt := syrTargetScale m r U
  have hL_le_U_tgt : L_tgt ≤ U_tgt := by
    dsimp only [L_tgt, U_tgt]; unfold syrTargetScale
    have h1 : 3 ^ m * (L + 1) ≤ 3 ^ m * U + 3 ^ m := by
      rw [Nat.mul_add, Nat.mul_one]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hLU) _
    have h2 : (3 ^ m * U + 3 ^ m) / 2 ^ r ≤ (3 ^ m * U) / 2 ^ r + 3 ^ m := by
      have hdm := Nat.div_add_mod (3 ^ m * U) (2 ^ r)
      have hmod := Nat.mod_lt (3 ^ m * U) (pow2_pos_si r)
      have h2r : 1 ≤ 2 ^ r := pow2_pos_si r
      have hmul : 3 ^ m * U + 3 ^ m < 2 ^ r * ((3 ^ m * U) / 2 ^ r + 3 ^ m + 1) := by
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
        have : 3 ^ m ≤ 2 ^ r * 3 ^ m := Nat.le_mul_of_pos_left _ h2r
        omega
      have := Nat.div_lt_of_lt_mul hmul
      omega
    exact Nat.le_trans (Nat.div_le_div_right h1) h2
  let zw : Nat → Nat := fun w => (((inv2ModPow3 M) ^ r * w) % 3 ^ M) * 3 ^ m
  let J_lo := (L + 1) / 2
  let J_hi := (U + 1) / 2
  have hJ_le : J_lo ≤ J_hi := by dsimp only [J_lo, J_hi]; omega
  -- Per-`w` deterministic counting bound!
  have hper_w : ∀ w, w < 3 ^ M →
      sumRange (J_hi - J_lo) (fun d =>
        if P (2 * (J_lo + d) + 1) ∧ (2 * (J_lo + d) + 1) % 3 ^ M = w ∧ totalShift m (2 * (J_lo + d) + 1) = r
        then 1 else 0) ≤
      sumRange N (fun u => sumRange N (fun v =>
        if (v + zw w) % N = u then liftCount M m r v * oddResCountInt P (m + M) L_tgt U_tgt u else 0)) := by
    intro w hw
    let Q := J_hi / 2 ^ r + 1
    have hJhi_le : J_hi ≤ Q * 2 ^ r := by
      dsimp only [Q]
      have hdm := Nat.div_add_mod J_hi (2 ^ r)
      have hmod := Nat.mod_lt J_hi (pow2_pos_si r)
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]; omega
    -- Enlarge `(J_lo, J_hi]` to `[0, Q * 2^r)` with explicit `L < 2*j + 1 ∧ 2*j + 1 ≤ U` guard!
    have hstep1 : sumRange (J_hi - J_lo) (fun d =>
          if P (2 * (J_lo + d) + 1) ∧ (2 * (J_lo + d) + 1) % 3 ^ M = w ∧ totalShift m (2 * (J_lo + d) + 1) = r
          then 1 else 0) ≤
        sumRange (Q * 2 ^ r) (fun j =>
          if L < 2 * j + 1 ∧ 2 * j + 1 ≤ U ∧ P (2 * j + 1) ∧ (2 * j + 1) % 3 ^ M = w ∧ totalShift m (2 * j + 1) = r
          then 1 else 0) := by
      have hsp1 : Q * 2 ^ r = J_hi + (Q * 2 ^ r - J_hi) := by omega
      have hsp2 : J_hi = J_lo + (J_hi - J_lo) := by omega
      conv => rhs; arg 1; rw [hsp1]
      rw [sumRange_append_si]
      refine Nat.le_trans ?_ (Nat.le_add_right _ _)
      conv => rhs; arg 1; rw [hsp2]
      rw [sumRange_append_si]
      refine Nat.le_trans ?_ (Nat.le_add_left _ _)
      apply sumRange_le_si; intro d hd
      have hbounds : L < 2 * (J_lo + d) + 1 ∧ 2 * (J_lo + d) + 1 ≤ U := by
        dsimp only [J_lo, J_hi] at *; omega
      by_cases h : P (2 * (J_lo + d) + 1) ∧ (2 * (J_lo + d) + 1) % 3 ^ M = w ∧ totalShift m (2 * (J_lo + d) + 1) = r
      · rw [ite_eq_left_si h, ite_eq_left_si ⟨hbounds.1, hbounds.2, h⟩]; exact Nat.le_refl 1
      · rw [ite_eq_right_si h]; exact Nat.zero_le _
    refine Nat.le_trans hstep1 ?_
    rw [sumRange_mul_decomp_si Q (2 ^ r)]
    let vk : Nat → Nat := fun k => ((inv2ModPow3 (m + M)) ^ r * syracuseConst m (2 * k + 1)) % N
    have hinner : ∀ k, k < 2 ^ r →
        sumRange Q (fun t =>
          if L < 2 * (k + t * 2 ^ r) + 1 ∧ 2 * (k + t * 2 ^ r) + 1 ≤ U ∧ P (2 * (k + t * 2 ^ r) + 1) ∧
             (2 * (k + t * 2 ^ r) + 1) % 3 ^ M = w ∧ totalShift m (2 * (k + t * 2 ^ r) + 1) = r
          then 1 else 0) ≤
        if totalShift m (2 * k + 1) = r then
          oddResCountInt P (m + M) L_tgt U_tgt ((vk k + zw w) % N)
        else 0 := by
      intro k hk
      by_cases hkr : totalShift m (2 * k + 1) = r
      · rw [ite_eq_left_si hkr]
        have hint_eq : oddResCountInt P (m + M) L_tgt U_tgt ((vk k + zw w) % N) =
            sumRange (U_tgt - L_tgt) (fun i =>
              @ite Nat ((L_tgt + i + 1) % 2 = 1 ∧ P (L_tgt + i + 1) ∧ (L_tgt + i + 1) % N = (vk k + zw w) % N)
                (Classical.propDecidable _) 1 0) := by
          unfold oddResCountInt oddResCount
          exact countPredInt_eq_sumRange (fun n => n % 2 = 1 ∧ P n ∧ n % N = (vk k + zw w) % N) hL_le_U_tgt
        rw [hint_eq]
        have hcon_lhs : sumRange Q (fun t =>
              if L < 2 * (k + t * 2 ^ r) + 1 ∧ 2 * (k + t * 2 ^ r) + 1 ≤ U ∧ P (2 * (k + t * 2 ^ r) + 1) ∧
                 (2 * (k + t * 2 ^ r) + 1) % 3 ^ M = w ∧ totalShift m (2 * (k + t * 2 ^ r) + 1) = r
              then 1 else 0) =
            sumRange Q (fun t =>
              @ite Nat (L < 2 * (k + t * 2 ^ r) + 1 ∧ 2 * (k + t * 2 ^ r) + 1 ≤ U ∧ P (2 * (k + t * 2 ^ r) + 1) ∧
                 (2 * (k + t * 2 ^ r) + 1) % 3 ^ M = w ∧ totalShift m (2 * (k + t * 2 ^ r) + 1) = r)
                (Classical.propDecidable _) 1 0) :=
          sumRange_congr_si fun t _ => by
            by_cases hc : L < 2 * (k + t * 2 ^ r) + 1 ∧ 2 * (k + t * 2 ^ r) + 1 ≤ U ∧ P (2 * (k + t * 2 ^ r) + 1) ∧
               (2 * (k + t * 2 ^ r) + 1) % 3 ^ M = w ∧ totalShift m (2 * (k + t * 2 ^ r) + 1) = r <;> simp [hc]
        rw [hcon_lhs]
        refine sumRange_le_of_inj_si
          (P := fun t => L < 2 * (k + t * 2 ^ r) + 1 ∧ 2 * (k + t * 2 ^ r) + 1 ≤ U ∧
              P (2 * (k + t * 2 ^ r) + 1) ∧ (2 * (k + t * 2 ^ r) + 1) % 3 ^ M = w ∧
              totalShift m (2 * (k + t * 2 ^ r) + 1) = r)
          (Q := fun i => (L_tgt + i + 1) % 2 = 1 ∧ P (L_tgt + i + 1) ∧ (L_tgt + i + 1) % N = (vk k + zw w) % N)
          (f := fun t => iter S m (2 * (k + t * 2 ^ r) + 1) - (L_tgt + 1)) ?_ ?_
        · intro t _ ht
          let x := 2 * (k + t * 2 ^ r) + 1
          have hx_odd : x % 2 = 1 := by dsimp only [x]; omega
          have hpos_odd := iter_S_pos_odd m hx_odd
          have horb := syracuse_orbit_eq m hx_odd
          have hclt := syracuseConst_lt_pow3_mul_pow2 hx_odd m
          have hcpos := syracuseConst_pos_of_pos (n := x) hm
          have hts_x : totalShift m x = r := ht.2.2.2.2
          rw [hts_x] at horb hclt
          -- Strict lower bound: `L_tgt < iter S m x`!
          have hy_gt_L : L_tgt < iter S m x := by
            have h1 : 3 ^ m * (L + 1) < 2 ^ r * iter S m x := by
              have hle : 3 ^ m * (L + 1) ≤ 3 ^ m * x := Nat.mul_le_mul_left _ (by dsimp only [x]; omega)
              omega
            have h2 : 2 ^ r * L_tgt ≤ 3 ^ m * (L + 1) := Nat.mul_div_le _ _
            have h3 : 2 ^ r * L_tgt < 2 ^ r * iter S m x := by omega
            exact Nat.lt_of_mul_lt_mul_left h3
          -- Upper bound: `iter S m x ≤ U_tgt`!
          have hy_le_U : iter S m x ≤ U_tgt := by
            dsimp only [U_tgt]; unfold syrTargetScale
            have hle_X : 2 ^ r * iter S m x < 3 ^ m * U + 3 ^ m * 2 ^ r := by
              have h1 : 3 ^ m * x ≤ 3 ^ m * U := Nat.mul_le_mul_left _ ht.2.1
              omega
            have hdm := Nat.div_add_mod (3 ^ m * U) (2 ^ r)
            have hmod := Nat.mod_lt (3 ^ m * U) (pow2_pos_si r)
            have hmul : 2 ^ r * iter S m x < 2 ^ r * ((3 ^ m * U) / 2 ^ r + 3 ^ m + 1) := by
              conv => rhs; rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_comm (2 ^ r) (3 ^ m)]
              omega
            have hlt2 := Nat.lt_of_mul_lt_mul_left hmul
            omega
          have hsucc : L_tgt + (iter S m x - (L_tgt + 1)) + 1 = iter S m x := by omega
          -- Key congruence: `iter S m x % N = (vk k + zw w) % N`!
          have hres : iter S m x % N = (vk k + zw w) % N := by
            have h2vk : (2 ^ r * vk k) % N = syracuseConst m (2 * k + 1) % N := by
              dsimp only [vk]
              rw [Nat.mul_mod (2 ^ r), Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc,
                  Nat.mul_mod (2 ^ r * (inv2ModPow3 (m + M)) ^ r),
                  pow2_mul_pow_inv2ModPow3_mod_si (m + M) r, ← Nat.mul_mod, Nat.one_mul]
            have h2zw : (2 ^ r * zw w) % N = (3 ^ m * w) % N := by
              dsimp only [zw]
              rw [show 2 ^ r * (((inv2ModPow3 M) ^ r * w) % 3 ^ M * 3 ^ m) =
                    3 ^ m * (2 ^ r * (((inv2ModPow3 M) ^ r * w) % 3 ^ M)) by ac_rfl,
                  hpow_eq, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left]
              congr 1
              rw [Nat.mul_mod (2 ^ r), Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc,
                  Nat.mul_mod (2 ^ r * (inv2ModPow3 M) ^ r),
                  pow2_mul_pow_inv2ModPow3_mod_si M r, ← Nat.mul_mod, Nat.one_mul]
            have h3x : (3 ^ m * x) % N = (3 ^ m * w) % N := by
              rw [hpow_eq, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, ht.2.2.2.1, Nat.mod_eq_of_lt hw]
            have hsc : syracuseConst m x = syracuseConst m (2 * k + 1) := syracuseConst_lift_eq_si (t := t) hkr
            have h2y : (2 ^ r * iter S m x) % N = (2 ^ r * (vk k + zw w)) % N := by
              rw [horb, hsc, Nat.add_mod (3 ^ m * x), h3x, Nat.mul_add, Nat.add_mod (2 ^ r * vk k), h2vk, h2zw, Nat.add_comm]
            have hmul := congrArg (fun y => ((inv2ModPow3 (m + M)) ^ r * y) % N) h2y
            simp only [Nat.mul_mod ((inv2ModPow3 (m + M)) ^ r), Nat.mod_mod] at hmul
            rw [← Nat.mul_mod, ← Nat.mul_mod, ← Nat.mul_assoc, ← Nat.mul_assoc,
                Nat.mul_comm ((inv2ModPow3 (m + M)) ^ r) (2 ^ r),
                Nat.mul_mod (2 ^ r * (inv2ModPow3 (m + M)) ^ r),
                Nat.mul_mod (2 ^ r * (inv2ModPow3 (m + M)) ^ r),
                pow2_mul_pow_inv2ModPow3_mod_si (m + M) r, ← Nat.mul_mod, ← Nat.mul_mod,
                Nat.one_mul, Nat.one_mul] at hmul
            exact hmul
          refine ⟨by dsimp only [x] at hy_gt_L hy_le_U; omega, ?_, ?_, ?_⟩
          · rw [hsucc]; exact hpos_odd.2
          · rw [hsucc]; exact hS_iter m x (by dsimp only [x]; omega) hx_odd ht.2.2.1
          · rw [hsucc]; exact hres
        · intro t1 t2 _ _ ht1 ht2 hfeq
          have hy1 : L_tgt < iter S m (2 * (k + t1 * 2 ^ r) + 1) := by
            have horb := syracuse_orbit_eq m (n := 2 * (k + t1 * 2 ^ r) + 1) (by omega)
            have hcpos := syracuseConst_pos_of_pos (n := 2 * (k + t1 * 2 ^ r) + 1) hm
            rw [ht1.2.2.2.2] at horb
            have h1 : 3 ^ m * (L + 1) ≤ 3 ^ m * (2 * (k + t1 * 2 ^ r) + 1) := Nat.mul_le_mul_left _ (by omega)
            have h2 : 2 ^ r * L_tgt ≤ 3 ^ m * (L + 1) := Nat.mul_div_le _ _
            exact Nat.lt_of_mul_lt_mul_left (by omega : 2 ^ r * L_tgt < 2 ^ r * iter S m (2 * (k + t1 * 2 ^ r) + 1))
          have hy2 : L_tgt < iter S m (2 * (k + t2 * 2 ^ r) + 1) := by
            have horb := syracuse_orbit_eq m (n := 2 * (k + t2 * 2 ^ r) + 1) (by omega)
            have hcpos := syracuseConst_pos_of_pos (n := 2 * (k + t2 * 2 ^ r) + 1) hm
            rw [ht2.2.2.2.2] at horb
            have h1 : 3 ^ m * (L + 1) ≤ 3 ^ m * (2 * (k + t2 * 2 ^ r) + 1) := Nat.mul_le_mul_left _ (by omega)
            have h2 : 2 ^ r * L_tgt ≤ 3 ^ m * (L + 1) := Nat.mul_div_le _ _
            exact Nat.lt_of_mul_lt_mul_left (by omega : 2 ^ r * L_tgt < 2 ^ r * iter S m (2 * (k + t2 * 2 ^ r) + 1))
          have heq : iter S m (2 * (k + t1 * 2 ^ r) + 1) = iter S m (2 * (k + t2 * 2 ^ r) + 1) := by omega
          have hl1 := (odd_lift_totalShift_iter (n := m) (k := k) (s := r) (t := t1) (by omega)).2
          have hl2 := (odd_lift_totalShift_iter (n := m) (k := k) (s := r) (t := t2) (by omega)).2
          rw [Nat.mul_comm (2 ^ r) t1] at hl1; rw [Nat.mul_comm (2 ^ r) t2] at hl2
          rw [hl1, hl2] at heq
          have hmul : 3 ^ m * 2 ^ (r + 1 - totalShift m (2 * k + 1)) * t1 =
              3 ^ m * 2 ^ (r + 1 - totalShift m (2 * k + 1)) * t2 := by omega
          exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (pow3_pos_si m) (pow2_pos_si _)) hmul
      · rw [ite_eq_right_si hkr]
        rw [sumRange_congr_si (g := fun _ => 0) (fun t _ => ite_eq_right_si fun ht => by
          have hmod : (2 * (k + t * 2 ^ r) + 1) % 2 ^ (r + 1) = (2 * k + 1) % 2 ^ (r + 1) := by
            have hrew : 2 * (k + t * 2 ^ r) + 1 = (2 * k + 1) + t * 2 ^ (r + 1) := by rw [Nat.pow_succ]; grind
            rw [hrew, Nat.add_mul_mod_self_right]
          have hts := (iter_S_totalShift_of_mod_pow2 (n := m) (B := r + 1)
            (by omega) (by omega) hmod (by omega)).1
          exact hkr (hts.trans ht.2.2.2.2)), sumRange_zero_si]
        exact Nat.le_refl 0
    refine Nat.le_trans (sumRange_le_si hinner) ?_
    -- Group `k < 2^r` by `v = vk k < N` and `u = (v + zw w) % N < N`!
    have hgroup : sumRange (2 ^ r) (fun k =>
          if totalShift m (2 * k + 1) = r then
            oddResCountInt P (m + M) L_tgt U_tgt ((vk k + zw w) % N)
          else 0) =
        sumRange N (fun u => sumRange N (fun v =>
          if (v + zw w) % N = u then
            sumRange (2 ^ r) (fun k => if totalShift m (2 * k + 1) = r ∧ vk k = v then 1 else 0) *
              oddResCountInt P (m + M) L_tgt U_tgt u
          else 0)) := by
      have hrow : ∀ k, k < 2 ^ r →
          (if totalShift m (2 * k + 1) = r then
            oddResCountInt P (m + M) L_tgt U_tgt ((vk k + zw w) % N) else 0) =
          sumRange N (fun u => sumRange N (fun v =>
            if (v + zw w) % N = u ∧ totalShift m (2 * k + 1) = r ∧ vk k = v then
              oddResCountInt P (m + M) L_tgt U_tgt u else 0)) := by
        intro k _
        by_cases hkr : totalShift m (2 * k + 1) = r
        · rw [ite_eq_left_si hkr]
          have hvk_lt : vk k < N := Nat.mod_lt _ hN_pos
          have hu_lt : (vk k + zw w) % N < N := Nat.mod_lt _ hN_pos
          have hinner_v : ∀ u, u < N →
              sumRange N (fun v =>
                if (v + zw w) % N = u ∧ totalShift m (2 * k + 1) = r ∧ vk k = v then
                  oddResCountInt P (m + M) L_tgt U_tgt u else 0) =
              if u = (vk k + zw w) % N then oddResCountInt P (m + M) L_tgt U_tgt u else 0 := by
            intro u _
            by_cases hu : u = (vk k + zw w) % N
            · rw [ite_eq_left_si hu]
              have hc : sumRange N (fun v =>
                    if (v + zw w) % N = u ∧ totalShift m (2 * k + 1) = r ∧ vk k = v then
                      oddResCountInt P (m + M) L_tgt U_tgt u else 0) =
                  sumRange N (fun v => if v = vk k then oddResCountInt P (m + M) L_tgt U_tgt u else 0) :=
                sumRange_congr_si fun v _ => by
                  by_cases hv : v = vk k
                  · rw [ite_eq_left_si ⟨by rw [hv, hu], hkr, hv.symm⟩, ite_eq_left_si hv]
                  · rw [ite_eq_right_si (fun hc => hv hc.2.2.symm), ite_eq_right_si hv]
              rw [hc, sumRange_ite_eq_si N (vk k) _ hvk_lt]
            · rw [ite_eq_right_si hu]
              rw [sumRange_congr_si (g := fun _ => 0) (fun v _ => ite_eq_right_si fun hc => by
                have hv := hc.2.2; rw [← hv] at hc; exact hu hc.1.symm), sumRange_zero_si]
          rw [sumRange_congr_si hinner_v, sumRange_ite_eq_si N ((vk k + zw w) % N) _ hu_lt]
        · rw [ite_eq_right_si hkr]
          symm
          rw [sumRange_congr_si (g := fun _ => 0) (fun u _ => by
            rw [sumRange_congr_si (g := fun _ => 0) (fun v _ => ite_eq_right_si fun hc => hkr hc.2.1),
                sumRange_zero_si]), sumRange_zero_si]
      rw [sumRange_congr_si hrow, sumRange_swap_si]
      apply sumRange_congr_si; intro u _
      rw [sumRange_swap_si]
      apply sumRange_congr_si; intro v _
      by_cases huv : (v + zw w) % N = u
      · rw [ite_eq_left_si huv, sumRange_mul_right_si]
        apply sumRange_congr_si; intro k _
        by_cases h : totalShift m (2 * k + 1) = r ∧ vk k = v
        · rw [ite_eq_left_si ⟨huv, h⟩, ite_eq_left_si h, Nat.one_mul]
        · rw [ite_eq_right_si (fun hc => h hc.2), ite_eq_right_si h, Nat.zero_mul]
      · rw [ite_eq_right_si huv]
        rw [sumRange_congr_si (g := fun _ => 0) (fun k _ => ite_eq_right_si fun hc => huv hc.1), sumRange_zero_si]
    rw [hgroup]
    apply sumRange_le_si; intro u _
    apply sumRange_le_si; intro v hv
    by_cases huv : (v + zw w) % N = u
    · rw [ite_eq_left_si huv, ite_eq_left_si huv]
      apply Nat.mul_le_mul_right
      have hiff : ∀ k, (totalShift m (2 * k + 1) = r ∧ vk k = v) ↔
          (totalShift m (2 * k + 1) = r ∧ (2 ^ r * v) % N = syracuseConst m (2 * k + 1) % N) := fun k => by
        constructor
        · intro ⟨h1, h2⟩; refine ⟨h1, ?_⟩
          rw [← h2]; dsimp only [vk]
          rw [Nat.mul_mod (2 ^ r), Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc,
              Nat.mul_mod (2 ^ r * (inv2ModPow3 (m + M)) ^ r),
              pow2_mul_pow_inv2ModPow3_mod_si (m + M) r, ← Nat.mul_mod, Nat.one_mul]
        · intro ⟨h1, h2⟩; refine ⟨h1, ?_⟩
          dsimp only [vk]
          rw [Nat.mul_mod ((inv2ModPow3 (m + M)) ^ r), ← h2, ← Nat.mul_mod, ← Nat.mul_assoc,
              Nat.mul_comm ((inv2ModPow3 (m + M)) ^ r) (2 ^ r),
              Nat.mul_mod (2 ^ r * (inv2ModPow3 (m + M)) ^ r),
              pow2_mul_pow_inv2ModPow3_mod_si (m + M) r, ← Nat.mul_mod, Nat.one_mul, Nat.mod_eq_of_lt hv]
      have hcon : sumRange (2 ^ r) (fun k => if totalShift m (2 * k + 1) = r ∧ vk k = v then 1 else 0) =
          sumRange (2 ^ r) (fun k =>
            if totalShift m (2 * k + 1) = r ∧ (2 ^ r * v) % N = syracuseConst m (2 * k + 1) % N then 1 else 0) :=
        sumRange_congr_si fun k _ => by
          by_cases h : totalShift m (2 * k + 1) = r ∧ vk k = v
          · rw [ite_eq_left_si h, ite_eq_left_si ((hiff k).mp h)]
          · rw [ite_eq_right_si h, ite_eq_right_si (fun hc => h ((hiff k).mpr hc))]
      rw [hcon]; exact exactLiftCount_le_liftCount M m r v
    · rw [ite_eq_right_si huv, ite_eq_right_si huv]; exact Nat.le_refl 0
  -- Multiply by `q w`, sum over `w < 3^M`, and collapse to `liftMeasureConv q M m r u`!
  have h1 : sumRangeR (3 ^ M) (fun w =>
        q w * ofNat (sumRange (J_hi - J_lo) (fun d =>
          if P (2 * (J_lo + d) + 1) ∧ (2 * (J_lo + d) + 1) % 3 ^ M = w ∧ totalShift m (2 * (J_lo + d) + 1) = r
          then 1 else 0))) ≤
      sumRangeR (3 ^ M) (fun w =>
        q w * sumRangeR N (fun u => sumRangeR N (fun v =>
          if (v + zw w) % N = u then
            ofNat (liftCount M m r v) * ofNat (oddResCountInt P (m + M) L_tgt U_tgt u)
          else 0))) := by
    apply sumRangeR_le; intro w hw
    have hle := ofNat_le_iff.mpr (hper_w w hw)
    have hcast : ofNat (sumRange N (fun u => sumRange N (fun v =>
          if (v + zw w) % N = u then liftCount M m r v * oddResCountInt P (m + M) L_tgt U_tgt u else 0))) =
        sumRangeR N (fun u => sumRangeR N (fun v =>
          if (v + zw w) % N = u then
            ofNat (liftCount M m r v) * ofNat (oddResCountInt P (m + M) L_tgt U_tgt u)
          else 0)) := by
      rw [← sumRangeR_ofNat_si]
      apply sumRangeR_congr; intro u _
      rw [← sumRangeR_ofNat_si]
      apply sumRangeR_congr; intro v _
      split <;> simp [ofNat_mul, ofNat_zero]
    rw [hcast] at hle
    exact mul_le_mul_of_nonneg_left hle (hq w)
  refine le_trans h1 ?_
  have hpush_q : sumRangeR (3 ^ M) (fun w =>
        q w * sumRangeR N (fun u => sumRangeR N (fun v =>
          if (v + zw w) % N = u then
            ofNat (liftCount M m r v) * ofNat (oddResCountInt P (m + M) L_tgt U_tgt u)
          else 0))) =
      sumRangeR N (fun u =>
        (sumRangeR N (fun v => sumRangeR (3 ^ M) (fun w =>
          if (v + zw w) % N = u then ofNat (liftCount M m r v) * q w else 0))) *
        ofNat (oddResCountInt P (m + M) L_tgt U_tgt u)) := by
    have hstepA : sumRangeR (3 ^ M) (fun w =>
          q w * sumRangeR N (fun u => sumRangeR N (fun v =>
            if (v + zw w) % N = u then
              ofNat (liftCount M m r v) * ofNat (oddResCountInt P (m + M) L_tgt U_tgt u)
            else 0))) =
        sumRangeR (3 ^ M) (fun w => sumRangeR N (fun u => sumRangeR N (fun v =>
          if (v + zw w) % N = u then
            (ofNat (liftCount M m r v) * q w) * ofNat (oddResCountInt P (m + M) L_tgt U_tgt u)
          else 0))) := by
      apply sumRangeR_congr; intro w _
      rw [← sumRangeR_mul_left]
      apply sumRangeR_congr; intro u _
      rw [← sumRangeR_mul_left]
      apply sumRangeR_congr; intro v _
      by_cases h : (v + zw w) % N = u
      · rw [ite_eq_left_si h, ite_eq_left_si h, ← EReal.mul_assoc, EReal.mul_comm (q w)]
      · rw [ite_eq_right_si h, ite_eq_right_si h, EReal.mul_zero]
    rw [hstepA, sumRangeR_swap]
    apply sumRangeR_congr; intro u _
    rw [sumRangeR_swap, ← sumRangeR_mul_right]
    apply sumRangeR_congr; intro v _
    rw [← sumRangeR_mul_right]
    apply sumRangeR_congr; intro w _
    by_cases h : (v + zw w) % N = u
    · rw [ite_eq_left_si h, ite_eq_left_si h]
    · rw [ite_eq_right_si h, ite_eq_right_si h, EReal.zero_mul]
  rw [hpush_q]
  apply le_of_eq_si
  apply sumRangeR_congr; intro u hu
  congr 1
  unfold liftMeasureConv
  apply sumRangeR_congr; intro v _
  rw [Nat.mod_eq_of_lt hu]
  have hN_sp : 3 ^ (m + M) = 3 ^ M * 3 ^ m := by rw [Nat.pow_add, Nat.mul_comm]
  conv => rhs; arg 1; rw [hN_sp]
  rw [sumRangeR_mul_decomp_si (3 ^ M) (3 ^ m)]
  have houter : sumRangeR (3 ^ m) (fun a => sumRangeR (3 ^ M) (fun t =>
        if (v + (a + t * 3 ^ m)) % N = u then
          ofNat (liftCount M m r v) * shiftedMeasure q M m r (a + t * 3 ^ m)
        else 0)) =
      sumRangeR (3 ^ m) (fun a => if a = 0 then
        sumRangeR (3 ^ M) (fun t =>
          if (v + t * 3 ^ m) % N = u then
            ofNat (liftCount M m r v) * q ((2 ^ r * t) % 3 ^ M)
          else 0)
        else 0) := by
    apply sumRangeR_congr; intro a ha
    by_cases ha0 : a = 0
    · subst ha0; rw [ite_eq_left_si rfl]
      apply sumRangeR_congr; intro t _
      rw [Nat.zero_add]
      unfold shiftedMeasure
      rw [Nat.mul_mod_left, ite_eq_left_si rfl, Nat.mul_div_cancel _ (pow3_pos_si m)]
    · rw [ite_eq_right_si ha0]
      rw [sumRangeR_congr (g := fun _ => (0 : EReal)) (fun t _ => by
        unfold shiftedMeasure
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha, ite_eq_right_si ha0, EReal.mul_zero]
        split <;> rfl), sumRangeR_zero_fn]
  rw [houter, ElemTrig.sumRangeR_ite_eq (3 ^ m) 0 _ (pow3_pos_si m)]
  have hcon_w : sumRangeR (3 ^ M) (fun w =>
        if (v + zw w) % N = u then ofNat (liftCount M m r v) * q w else 0) =
      sumRangeR (3 ^ M) (fun w =>
        if (v + (((inv2ModPow3 M) ^ r * w) % 3 ^ M) * 3 ^ m) % N = u then
          ofNat (liftCount M m r v) * q ((2 ^ r * (((inv2ModPow3 M) ^ r * w) % 3 ^ M)) % 3 ^ M)
        else 0) :=
    sumRangeR_congr fun w hw => by
      have hinv : (2 ^ r * (((inv2ModPow3 M) ^ r * w) % 3 ^ M)) % 3 ^ M = w := by
        rw [Nat.mul_mod (2 ^ r), Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc,
            Nat.mul_mod (2 ^ r * (inv2ModPow3 M) ^ r), pow2_mul_pow_inv2ModPow3_mod_si M r,
            ← Nat.mul_mod, Nat.one_mul, Nat.mod_eq_of_lt hw]
      rw [hinv]
  rw [hcon_w]
  refine ElemTrig.sumRangeR_bij (3 ^ M)
    (fun w => ((inv2ModPow3 M) ^ r * w) % 3 ^ M)
    (fun t => (2 ^ r * t) % 3 ^ M)
    (fun t => if (v + t * 3 ^ m) % N = u then ofNat (liftCount M m r v) * q ((2 ^ r * t) % 3 ^ M) else 0)
    (fun _ _ => Nat.mod_lt _ hM_pos)
    (fun _ _ => Nat.mod_lt _ hM_pos) ?_ ?_
  · intro w hw
    rw [Nat.mul_mod (2 ^ r), Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc,
        Nat.mul_mod (2 ^ r * (inv2ModPow3 M) ^ r), pow2_mul_pow_inv2ModPow3_mod_si M r,
        ← Nat.mul_mod, Nat.one_mul, Nat.mod_eq_of_lt hw]
  · intro t ht
    rw [Nat.mul_mod ((inv2ModPow3 M) ^ r), Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc,
        Nat.mul_comm ((inv2ModPow3 M) ^ r) (2 ^ r),
        Nat.mul_mod (2 ^ r * (inv2ModPow3 M) ^ r), pow2_mul_pow_inv2ModPow3_mod_si M r,
        ← Nat.mul_mod, Nat.one_mul, Nat.mod_eq_of_lt ht]

/-- **SHIFTED CRT INTERVAL TAIL-BAND BOUND (`odd_res_int_tail_band_count_le`)**:
    For ANY `1 ≤ m`, ANY `M, L, U, w : Nat` (`L ≤ U`, `w < 3^M`):
      `#{odd n ∈ (L, U] : n % 3^M = w ∧ 5*m/2 < totalShift m n}`
      `≤ ((U - L + 1) / (2 * 3^M) + 2^(5*m/2)) * (9 * (3125 / 3456)^(m / 3))`! -/
theorem odd_res_int_tail_band_count_le {m : Nat} (hm : 1 ≤ m) (M : Nat) {L U : Nat} (hLU : L ≤ U)
    {w : Nat} (hw : w < 3 ^ M) :
    ofNat (sumRange ((U + 1) / 2 - (L + 1) / 2) (fun d =>
      let j := (L + 1) / 2 + d
      if (2 * j + 1) % 3 ^ M = w ∧ 5 * m / 2 < totalShift m (2 * j + 1) then 1 else 0)) ≤
      (ofNat (U - L + 1) * inv (ofNat (2 * 3 ^ M)) + ofNat (2 ^ (5 * m / 2))) *
        (ofNat 9 * (ofNat 3125 / ofNat 3456) ^ (m / 3)) := by
  let R2 := 5 * m / 2
  let K := 2 ^ R2 * 3 ^ M
  have hK_pos : 0 < K := Nat.mul_pos (pow2_pos_si R2) (pow3_pos_si M)
  let J_lo := (L + 1) / 2
  let J_hi := (U + 1) / 2
  let D := J_hi - J_lo
  let Q := (D + K - 1) / K
  have hD_le : D ≤ Q * K := by
    dsimp only [Q]
    have hdm := Nat.div_add_mod (D + K - 1) K
    have hmod := Nat.mod_lt (D + K - 1) hK_pos
    rw [Nat.mul_comm] at hdm; omega
  have henl : sumRange D (fun d =>
        if (2 * (J_lo + d) + 1) % 3 ^ M = w ∧ R2 < totalShift m (2 * (J_lo + d) + 1) then 1 else 0) ≤
      sumRange (Q * K) (fun d =>
        if (2 * (J_lo + d) + 1) % 3 ^ M = w ∧ R2 < totalShift m (2 * (J_lo + d) + 1) then 1 else 0) := by
    conv => rhs; arg 1; rw [show Q * K = D + (Q * K - D) by omega]
    rw [sumRange_append_si]; exact Nat.le_add_right _ _
  let C_bad := sumRange (2 ^ R2) (fun a => if R2 < totalShift m (2 * a + 1) then 1 else 0)
  -- Every shifted CRT block of length `K = 2^R2 * 3^M` has count EXACTLY `C_bad`!
  have hblock : ∀ q, sumRange K (fun j0 =>
        if (2 * (J_lo + (q * K + j0)) + 1) % 3 ^ M = w ∧ R2 < totalShift m (2 * (J_lo + (q * K + j0)) + 1)
        then 1 else 0) = C_bad := by
    intro q
    have hK_swap : K = 3 ^ M * 2 ^ R2 := Nat.mul_comm _ _
    rw [hK_swap, sumRange_mul_decomp_si (3 ^ M) (2 ^ R2)]
    dsimp only [C_bad]
    -- Reindex `a ↦ (J_lo + a) % 2^R2` via cyclic shift bijection!
    have hrow : ∀ a, a < 2 ^ R2 →
        sumRange (3 ^ M) (fun t =>
          if (2 * (J_lo + (q * (3 ^ M * 2 ^ R2) + (a + t * 2 ^ R2))) + 1) % 3 ^ M = w ∧
             R2 < totalShift m (2 * (J_lo + (q * (3 ^ M * 2 ^ R2) + (a + t * 2 ^ R2))) + 1)
          then 1 else 0) =
        if R2 < totalShift m (2 * ((J_lo + a) % 2 ^ R2) + 1) then 1 else 0 := by
      intro a _
      let a' := (J_lo + a) % 2 ^ R2
      have hts_iff : ∀ t, R2 < totalShift m (2 * (J_lo + (q * (3 ^ M * 2 ^ R2) + (a + t * 2 ^ R2))) + 1) ↔
          R2 < totalShift m (2 * a' + 1) := by
        intro t
        have hdm := Nat.div_add_mod (J_lo + a) (2 ^ R2)
        have hmod : (2 * (J_lo + (q * (3 ^ M * 2 ^ R2) + (a + t * 2 ^ R2))) + 1) % 2 ^ (R2 + 1) =
            (2 * a' + 1) % 2 ^ (R2 + 1) := by
          have hrew : 2 * (J_lo + (q * (3 ^ M * 2 ^ R2) + (a + t * 2 ^ R2))) + 1 =
              (2 * a' + 1) + ((J_lo + a) / 2 ^ R2 + q * 3 ^ M + t) * 2 ^ (R2 + 1) := by
            dsimp only [a']; rw [Nat.pow_succ]; grind
          rw [hrew, Nat.add_mul_mod_self_right]
        constructor
        · intro hgt; exact Classical.byContradiction fun hle => by
            have hts := (iter_S_totalShift_of_mod_pow2 (n := m) (B := R2 + 1)
              (by omega) (by omega) hmod.symm (by omega)).1
            omega
        · intro hgt; exact Classical.byContradiction fun hle => by
            have hts := (iter_S_totalShift_of_mod_pow2 (n := m) (B := R2 + 1)
              (by omega) (by omega) hmod (by omega)).1
            omega
      have hres_uniq : sumRange (3 ^ M) (fun t =>
            if (2 * (J_lo + (q * (3 ^ M * 2 ^ R2) + (a + t * 2 ^ R2))) + 1) % 3 ^ M = w then 1 else 0) = 1 := by
        have hM_pos : 0 < 3 ^ M := pow3_pos_si M
        have hmod_simp : ∀ t, (2 * (J_lo + (q * (3 ^ M * 2 ^ R2) + (a + t * 2 ^ R2))) + 1) % 3 ^ M =
            ((2 * (J_lo + a) + 1) + t * 2 ^ (R2 + 1)) % 3 ^ M := fun t => by
          have hrew : 2 * (J_lo + (q * (3 ^ M * 2 ^ R2) + (a + t * 2 ^ R2))) + 1 =
              ((2 * (J_lo + a) + 1) + t * 2 ^ (R2 + 1)) + (2 * q * 2 ^ R2) * 3 ^ M := by
            rw [Nat.pow_succ]; grind
          rw [hrew, Nat.add_mul_mod_self_right]
        let base := (2 * (J_lo + a) + 1) % 3 ^ M
        let t0 := ((inv2ModPow3 M) ^ (R2 + 1) * (w + (3 ^ M - base))) % 3 ^ M
        have ht0_lt : t0 < 3 ^ M := Nat.mod_lt _ hM_pos
        have ht_iff : ∀ t, t < 3 ^ M → (((2 * (J_lo + a) + 1) + t * 2 ^ (R2 + 1)) % 3 ^ M = w ↔ t = t0) := fun t ht => by
          constructor
          · intro heq
            have h1 : (t * 2 ^ (R2 + 1)) % 3 ^ M = (w + (3 ^ M - base)) % 3 ^ M := by
              have hb_lt : base < 3 ^ M := Nat.mod_lt _ hM_pos
              have hadd : ((2 * (J_lo + a) + 1) + t * 2 ^ (R2 + 1) + (3 ^ M - base)) % 3 ^ M = (w + (3 ^ M - base)) % 3 ^ M := by
                rw [Nat.add_mod ((2 * (J_lo + a) + 1) + t * 2 ^ (R2 + 1)), heq, ← Nat.mod_eq_of_lt hw, ← Nat.add_mod, Nat.mod_eq_of_lt hw]
              have hcancel : ((2 * (J_lo + a) + 1) + t * 2 ^ (R2 + 1) + (3 ^ M - base)) % 3 ^ M = (t * 2 ^ (R2 + 1)) % 3 ^ M := by
                have hdm := Nat.div_add_mod (2 * (J_lo + a) + 1) (3 ^ M)
                rw [Nat.mul_comm (3 ^ M) ((2 * (J_lo + a) + 1) / 3 ^ M)] at hdm
                have hrew : (2 * (J_lo + a) + 1) + t * 2 ^ (R2 + 1) + (3 ^ M - base) =
                    t * 2 ^ (R2 + 1) + ((2 * (J_lo + a) + 1) / 3 ^ M + 1) * 3 ^ M := by
                  dsimp only [base]; rw [Nat.add_mul, Nat.one_mul]; omega
                rw [hrew, Nat.add_mul_mod_self_right]
              rwa [hcancel] at hadd
            dsimp only [t0]
            rw [Nat.mul_mod ((inv2ModPow3 M) ^ (R2 + 1)), ← h1, ← Nat.mul_mod,
                show (inv2ModPow3 M) ^ (R2 + 1) * (t * 2 ^ (R2 + 1)) =
                     (2 ^ (R2 + 1) * (inv2ModPow3 M) ^ (R2 + 1)) * t by ac_rfl,
                Nat.mul_mod (2 ^ (R2 + 1) * (inv2ModPow3 M) ^ (R2 + 1)),
                pow2_mul_pow_inv2ModPow3_mod_si M (R2 + 1), ← Nat.mul_mod, Nat.one_mul, Nat.mod_eq_of_lt ht]
          · intro hte; subst hte
            have hb_lt : base < 3 ^ M := Nat.mod_lt _ hM_pos
            have h2t0 : (t0 * 2 ^ (R2 + 1)) % 3 ^ M = (w + (3 ^ M - base)) % 3 ^ M := by
              dsimp only [t0]
              rw [Nat.mul_mod _ (2 ^ (R2 + 1)), Nat.mod_mod, ← Nat.mul_mod,
                  show (inv2ModPow3 M) ^ (R2 + 1) * (w + (3 ^ M - base)) * 2 ^ (R2 + 1) =
                       (2 ^ (R2 + 1) * (inv2ModPow3 M) ^ (R2 + 1)) * (w + (3 ^ M - base)) by ac_rfl,
                  Nat.mul_mod (2 ^ (R2 + 1) * (inv2ModPow3 M) ^ (R2 + 1)),
                  pow2_mul_pow_inv2ModPow3_mod_si M (R2 + 1), ← Nat.mul_mod, Nat.one_mul]
            rw [Nat.add_mod (2 * (J_lo + a) + 1), h2t0]
            change (base + (w + (3 ^ M - base)) % 3 ^ M) % 3 ^ M = w
            have hbase_mod : base % 3 ^ M = base := Nat.mod_eq_of_lt hb_lt
            rw [← hbase_mod, ← Nat.add_mod, hbase_mod]
            have hrew : base + (w + (3 ^ M - base)) = w + 1 * 3 ^ M := by omega
            rw [hrew, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hw]
        have hcon : sumRange (3 ^ M) (fun t =>
              if (2 * (J_lo + (q * (3 ^ M * 2 ^ R2) + (a + t * 2 ^ R2))) + 1) % 3 ^ M = w then 1 else 0) =
            sumRange (3 ^ M) (fun t => if t = t0 then 1 else 0) :=
          sumRange_congr_si fun t ht => by
            rw [hmod_simp t]
            by_cases h : t = t0
            · rw [ite_eq_left_si ((ht_iff t ht).mpr h), ite_eq_left_si h]
            · rw [ite_eq_right_si (fun hc => h ((ht_iff t ht).mp hc)), ite_eq_right_si h]
        rw [hcon, sumRange_ite_eq_si (3 ^ M) t0 (fun _ => 1) ht0_lt]
      by_cases ha : R2 < totalShift m (2 * a' + 1)
      · rw [ite_eq_left_si ha]
        conv => rhs; rw [← hres_uniq]
        apply sumRange_congr_si; intro t _
        have ht := (hts_iff t).mpr ha
        by_cases hw' : (2 * (J_lo + (q * (3 ^ M * 2 ^ R2) + (a + t * 2 ^ R2))) + 1) % 3 ^ M = w
        · rw [ite_eq_left_si ⟨hw', ht⟩, ite_eq_left_si hw']
        · rw [ite_eq_right_si (fun hc => hw' hc.1), ite_eq_right_si hw']
      · rw [ite_eq_right_si ha]
        rw [sumRange_congr_si (g := fun _ => 0) (fun t _ => ite_eq_right_si fun hc => ha ((hts_iff t).mp hc.2)),
            sumRange_zero_si]
    rw [sumRange_congr_si hrow]
    let sh := J_lo % 2 ^ R2
    have hsh_lt : sh < 2 ^ R2 := Nat.mod_lt _ (pow2_pos_si R2)
    have hshift_eq : ∀ a, (J_lo + a) % 2 ^ R2 = (sh + a) % 2 ^ R2 := fun a => by
      conv => lhs; rw [Nat.add_mod J_lo a]
      conv => rhs; dsimp only [sh]; rw [Nat.add_mod (J_lo % 2 ^ R2) a, Nat.mod_mod]
    rw [sumRange_congr_si (fun a _ => by rw [hshift_eq a])]
    refine sumRange_bij_si (2 ^ R2) (fun a => (sh + a) % 2 ^ R2)
      (fun b => (b + (2 ^ R2 - sh)) % 2 ^ R2)
      (fun b => if R2 < totalShift m (2 * b + 1) then 1 else 0)
      (fun _ _ => Nat.mod_lt _ (pow2_pos_si R2)) (fun _ _ => Nat.mod_lt _ (pow2_pos_si R2)) ?_ ?_
    · intro a ha
      rw [Nat.add_mod ((sh + a) % 2 ^ R2), Nat.mod_mod, ← Nat.add_mod]
      have hrew : sh + a + (2 ^ R2 - sh) = a + 1 * 2 ^ R2 := by omega
      rw [hrew, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]
    · intro b hb
      rw [Nat.add_mod_mod]
      have hrew : sh + (b + (2 ^ R2 - sh)) = b + 1 * 2 ^ R2 := by omega
      rw [hrew, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
  have hQ_sum : sumRange (Q * K) (fun d =>
        if (2 * (J_lo + d) + 1) % 3 ^ M = w ∧ R2 < totalShift m (2 * (J_lo + d) + 1) then 1 else 0) = Q * C_bad := by
    induction Q with
    | zero => rw [Nat.zero_mul, Nat.zero_mul]; rfl
    | succ q ihq =>
      rw [Nat.succ_mul, sumRange_append_si, ihq, hblock q, Nat.succ_mul]
  -- Reuse `odd_res_tail_band_count_le` at `M = 0, X = 2 * 2^R2 - 1`? Even better: direct exact count!
  have hCbad_le : ofNat C_bad ≤ ofNat (2 ^ R2) * (ofNat 9 * (ofNat 3125 / ofNat 3456) ^ (m / 3)) := by
    -- Exact count at `M = 0` via `odd_res_tail_band_count_le` gives `2^R2 + 2^R2 = 2*2^R2`; instead compute `C_bad` directly via `block_syrCount_exact`!
    have hle_tail : C_bad ≤ sumRange (2 ^ R2) (fun a =>
          if 5 * m / 3 < totalShift m (2 * a + 1) ∧ totalShift m (2 * a + 1) ≤ R2 then 0 else 1) :=
      sumRange_le_si fun a _ => by
        by_cases h : R2 < totalShift m (2 * a + 1)
        · rw [ite_eq_left_si h, ite_eq_right_si (by omega)]; exact Nat.le_refl 1
        · rw [ite_eq_right_si h]; exact Nat.zero_le _
    have htot_K : ∀ L0, L0 ≤ R2 →
        sumRange (2 ^ R2) (fun a => if totalShift m (2 * a + 1) ≤ L0 then 1 else 0) =
          sumRange (L0 + 1) (fun s => 2 ^ (R2 - s) * compCount m s) := by
      intro L0 hLR
      have hpow : 2 ^ R2 = 2 ^ (R2 - L0) * 2 ^ L0 := by rw [← Nat.pow_add, show R2 - L0 + L0 = R2 by omega]
      have hsub : ∀ q', sumRange (2 ^ L0) (fun a => if totalShift m (2 * (q' * 2 ^ L0 + a) + 1) ≤ L0 then 1 else 0) =
          sumRange (L0 + 1) (fun s => 2 ^ (L0 - s) * compCount m s) := by
        intro q'
        have hrow : ∀ a, a < 2 ^ L0 →
            (if totalShift m (2 * (q' * 2 ^ L0 + a) + 1) ≤ L0 then 1 else 0) =
            sumRange (3 ^ m) (fun u =>
              if totalShift m (2 * (q' * 2 ^ L0 + a) + 1) ≤ L0 ∧ iter S m (2 * (q' * 2 ^ L0 + a) + 1) % 3 ^ m = u
              then 1 else 0) := by
          intro a _
          by_cases hle : totalShift m (2 * (q' * 2 ^ L0 + a) + 1) ≤ L0
          · rw [ite_eq_left_si hle]
            have hc : sumRange (3 ^ m) (fun u =>
                  if totalShift m (2 * (q' * 2 ^ L0 + a) + 1) ≤ L0 ∧ iter S m (2 * (q' * 2 ^ L0 + a) + 1) % 3 ^ m = u
                  then 1 else 0) =
                sumRange (3 ^ m) (fun u => if u = iter S m (2 * (q' * 2 ^ L0 + a) + 1) % 3 ^ m then 1 else 0) :=
              sumRange_congr_si fun u _ => by
                by_cases hu : u = iter S m (2 * (q' * 2 ^ L0 + a) + 1) % 3 ^ m
                · rw [ite_eq_left_si ⟨hle, hu.symm⟩, ite_eq_left_si hu]
                · rw [ite_eq_right_si (fun h => hu h.2.symm), ite_eq_right_si hu]
            rw [hc, sumRange_ite_eq_si (3 ^ m) _ (fun _ => 1) (Nat.mod_lt _ (pow3_pos_si m))]
          · rw [ite_eq_right_si hle]; symm
            rw [sumRange_congr_si (g := fun _ => 0) (fun u _ => ite_eq_right_si fun h => hle h.1),
                sumRange_zero_si]
        rw [sumRange_congr_si hrow, sumRange_swap_si]
        have hblk_sum : sumRange (3 ^ m) (fun u => sumRange (2 ^ L0) (fun a =>
              if totalShift m (2 * (q' * 2 ^ L0 + a) + 1) ≤ L0 ∧ iter S m (2 * (q' * 2 ^ L0 + a) + 1) % 3 ^ m = u
              then 1 else 0)) =
            sumRange (3 ^ m) (fun u => sumRange (L0 + 1) (fun s => 2 ^ (L0 - s) * fixedShiftCount m s u)) :=
          sumRange_congr_si fun u hu => block_syrCount_exact (n := m) (K := L0) (q := q') (r := u) hu
        rw [hblk_sum, sumRange_swap_si]
        apply sumRange_congr_si; intro s _
        rw [← sumRange_mul_left_si]; rfl
      have hloop : ∀ T, sumRange (T * 2 ^ L0) (fun a => if totalShift m (2 * a + 1) ≤ L0 then 1 else 0) =
          T * sumRange (L0 + 1) (fun s => 2 ^ (L0 - s) * compCount m s) := by
        intro T; induction T with
        | zero => simp [sumRange]
        | succ T ihT => rw [Nat.succ_mul, sumRange_append_si, ihT, hsub T, Nat.succ_mul]
      rw [hpow, hloop (2 ^ (R2 - L0)), sumRange_mul_left_si]
      apply sumRange_congr_si; intro s hs
      rw [← Nat.mul_assoc, ← Nat.pow_add, show R2 - L0 + (L0 - s) = R2 - s by omega]
    have hgood_exact : sumRange (2 ^ R2) (fun a =>
          if 5 * m / 3 < totalShift m (2 * a + 1) ∧ totalShift m (2 * a + 1) ≤ R2 then 1 else 0) =
        sumRange (R2 - 5 * m / 3) (fun i =>
          2 ^ (R2 - (5 * m / 3 + 1 + i)) * compCount m (5 * m / 3 + 1 + i)) := by
      have hdiff : sumRange (2 ^ R2) (fun a => if totalShift m (2 * a + 1) ≤ 5 * m / 3 then 1 else 0) +
            sumRange (2 ^ R2) (fun a => if 5 * m / 3 < totalShift m (2 * a + 1) ∧ totalShift m (2 * a + 1) ≤ R2 then 1 else 0) =
          sumRange (2 ^ R2) (fun a => if totalShift m (2 * a + 1) ≤ R2 then 1 else 0) := by
        rw [← sumRange_add_si]
        apply sumRange_congr_si; intro a _
        by_cases h1 : totalShift m (2 * a + 1) ≤ 5 * m / 3
        · rw [ite_eq_left_si h1, ite_eq_right_si (by omega), ite_eq_left_si (by dsimp only [R2]; omega)]
        · by_cases h2 : totalShift m (2 * a + 1) ≤ R2
          · rw [ite_eq_right_si h1, ite_eq_left_si ⟨by omega, h2⟩, ite_eq_left_si h2]
          · rw [ite_eq_right_si h1, ite_eq_right_si (fun h => h2 h.2), ite_eq_right_si h2]
      rw [htot_K (5 * m / 3) (by dsimp only [R2]; omega), htot_K R2 (Nat.le_refl R2)] at hdiff
      have hsp : R2 + 1 = (5 * m / 3 + 1) + (R2 - 5 * m / 3) := by dsimp only [R2]; omega
      have hsplit_rhs : sumRange (R2 + 1) (fun s => 2 ^ (R2 - s) * compCount m s) =
          sumRange (5 * m / 3 + 1) (fun s => 2 ^ (R2 - s) * compCount m s) +
          sumRange (R2 - 5 * m / 3) (fun i => 2 ^ (R2 - (5 * m / 3 + 1 + i)) * compCount m (5 * m / 3 + 1 + i)) := by
        rw [hsp, sumRange_append_si]
      rw [hsplit_rhs] at hdiff; omega
    have hcomp : sumRange (2 ^ R2) (fun a =>
          if 5 * m / 3 < totalShift m (2 * a + 1) ∧ totalShift m (2 * a + 1) ≤ R2 then 0 else 1) +
        sumRange (2 ^ R2) (fun a =>
          if 5 * m / 3 < totalShift m (2 * a + 1) ∧ totalShift m (2 * a + 1) ≤ R2 then 1 else 0) = 2 ^ R2 := by
      rw [← sumRange_add_si, sumRange_congr_si (g := fun _ => 1) (fun a _ => by split <;> omega),
          sumRange_const_si, Nat.mul_one]
    have hgood_R : ofNat (sumRange (R2 - 5 * m / 3) (fun i =>
          2 ^ (R2 - (5 * m / 3 + 1 + i)) * compCount m (5 * m / 3 + 1 + i))) =
        ofNat (2 ^ R2) * negBinBandMass m (5 * m / 3) R2 := by
      rw [← sumRangeR_ofNat_si]; unfold negBinBandMass; rw [← sumRangeR_mul_left]
      apply sumRangeR_congr; intro i hi
      have hle_r : 5 * m / 3 + 1 + i ≤ R2 := by dsimp only [R2]; omega
      have hge_m : m ≤ 5 * m / 3 + 1 + i := by omega
      rw [compCount_eq_binom hm (by omega), ofNat_mul]
      unfold negBinWeight; rw [ite_eq_left_si hge_m]
      have h2sp : ofNat (2 ^ R2) = ofNat (2 ^ (R2 - (5 * m / 3 + 1 + i))) * ofNat (2 ^ (5 * m / 3 + 1 + i)) := by
        rw [← ofNat_mul, ← Nat.pow_add, show R2 - (5 * m / 3 + 1 + i) + (5 * m / 3 + 1 + i) = R2 by omega]
      have hp : (0 : EReal) < ofNat (2 ^ (5 * m / 3 + 1 + i)) := ofNat_pos (pow2_pos_si _)
      have hc := mul_inv_cancel (ne_of_lt hp).symm
      rw [h2sp]; clear hblock htot_K; grind
    have hC_sub : ofNat C_bad ≤ ofNat (2 ^ R2) * (1 - negBinBandMass m (5 * m / 3) R2) := by
      have h1 := ofNat_le_iff.mpr hle_tail
      have h2 : ofNat (sumRange (2 ^ R2) (fun a =>
            if 5 * m / 3 < totalShift m (2 * a + 1) ∧ totalShift m (2 * a + 1) ≤ R2 then 0 else 1)) +
          ofNat (2 ^ R2) * negBinBandMass m (5 * m / 3) R2 = ofNat (2 ^ R2) := by
        rw [← hgood_R, ← hgood_exact, ← ofNat_add, hcomp]
      clear hblock htot_K; grind
    exact le_trans hC_sub (mul_le_mul_of_nonneg_left (one_sub_negBinBandMass_le hm) (ofNat_nonneg _))
  -- Combine `Q * C_bad` with `ofNat Q * ofNat (2^R2) ≤ ofNat (U - L + 1) * inv (ofNat (2 * 3^M)) + ofNat (2^R2)`!
  have hQ_bound : ofNat Q * ofNat (2 ^ R2) ≤ ofNat (U - L + 1) * inv (ofNat (2 * 3 ^ M)) + ofNat (2 ^ R2) := by
    have hQK_le : Q * K ≤ D + K - 1 := by
      dsimp only [Q]
      have hdm := Nat.div_add_mod (D + K - 1) K
      rw [Nat.mul_comm] at hdm; omega
    have h2D : 2 * D ≤ U - L + 1 := by dsimp only [D, J_hi, J_lo]; omega
    have h2QK : 2 * 3 ^ M * (Q * 2 ^ R2) ≤ (U - L + 1) + 2 * 3 ^ M * 2 ^ R2 := by
      have hrew : 2 * 3 ^ M * (Q * 2 ^ R2) = 2 * (Q * K) := by dsimp only [K]; ac_rfl
      have hrew2 : 2 * 3 ^ M * 2 ^ R2 = 2 * K := by dsimp only [K]; ac_rfl
      rw [hrew, hrew2]; omega
    have hR := ofNat_le_iff.mpr h2QK
    rw [ofNat_mul, ofNat_mul, ofNat_add, ofNat_mul] at hR
    have h2Mp : (0 : EReal) < ofNat (2 * 3 ^ M) := ofNat_pos (Nat.mul_pos (by decide) (pow3_pos_si M))
    have hc2M := mul_inv_cancel (ne_of_lt h2Mp).symm
    have hm' := mul_le_mul_of_nonneg_right hR (inv_nonneg (le_of_lt h2Mp))
    rw [← ofNat_mul 2 (3 ^ M), ofNat_mul (2 * 3 ^ M) (2 ^ R2)] at hm'
    have hL : ofNat (2 * 3 ^ M) * (ofNat Q * ofNat (2 ^ R2)) * inv (ofNat (2 * 3 ^ M)) =
        ofNat Q * ofNat (2 ^ R2) := by
      rw [EReal.mul_comm (ofNat (2 * 3 ^ M)), EReal.mul_assoc, hc2M, EReal.mul_one]
    have hRt : (ofNat (U - L + 1) + ofNat (2 * 3 ^ M) * ofNat (2 ^ R2)) * inv (ofNat (2 * 3 ^ M)) =
        ofNat (U - L + 1) * inv (ofNat (2 * 3 ^ M)) + ofNat (2 ^ R2) := by
      rw [EReal.add_mul, EReal.mul_comm (ofNat (2 * 3 ^ M)), EReal.mul_assoc, hc2M, EReal.mul_one]
    rwa [hL, hRt] at hm'
  have h1 : ofNat (sumRange D (fun d =>
        if (2 * (J_lo + d) + 1) % 3 ^ M = w ∧ R2 < totalShift m (2 * (J_lo + d) + 1) then 1 else 0)) ≤
      ofNat Q * ofNat C_bad := by
    rw [← ofNat_mul, ← hQ_sum]; exact ofNat_le_iff.mpr henl
  have h2 := mul_le_mul_of_nonneg_left hCbad_le (ofNat_nonneg Q)
  have h3 := mul_le_mul_of_nonneg_right hQ_bound
    (mul_nonneg (ofNat_nonneg 9) (pow_nonneg_si (div_nonneg (ofNat_nonneg 3125) (ofNat_nonneg 3456)) (m / 3)))
  rw [← EReal.mul_assoc] at h2
  exact le_trans h1 (le_trans h2 h3)

end Part1

/-! ### Part 2: Truncated Short-Interval Functional `syrShortNatDens` & One-Step Contraction -/

section Part2

/-- **TRUNCATED SCALE-COUPLED SHORT-INTERVAL NATURAL-DENSITY FUNCTIONAL (`syrShortNatDens`)**:
    Truncated at `R_0 = 5 * M / 2` so that whenever `2^(8*M) ≤ Z_hi - Z_lo`, EVERY active shift
    satisfies `2^r ≤ Z_hi - Z_lo`, completely eliminating `W < 2^r` and making EVERY error term
    100% independent of `Z_hi / (Z_hi - Z_lo)`! -/
noncomputable def syrShortNatDens (P : Nat → Prop) (M : Nat) (Z_lo Z_hi : EReal) : EReal :=
  inv (Z_hi - Z_lo) * sumRangeR (5 * M / 2 + 1) (fun r =>
    sumRangeR (3 ^ M) (fun w =>
      ofNat (fixedShiftCount M r w) *
        ofNat (oddResCountInt P M
          (natFloor (ofNat (3 ^ M) * Z_lo * inv (ofNat (2 ^ r))))
          (natFloor (ofNat (3 ^ M) * Z_hi * inv (ofNat (2 ^ r)))) w)))

theorem syrShortNatDens_nonneg (P : Nat → Prop) (M : Nat) {Z_lo Z_hi : EReal} (hW : Z_lo ≤ Z_hi) :
    0 ≤ syrShortNatDens P M Z_lo Z_hi := by
  unfold syrShortNatDens
  exact mul_nonneg (inv_nonneg (by grind : 0 ≤ Z_hi - Z_lo))
    (sumRangeR_nonneg fun _ _ => sumRangeR_nonneg fun _ _ => mul_nonneg (ofNat_nonneg _) (ofNat_nonneg _))

/-- At `M = 0`, `syrShortNatDens P 0 X (X + H) = oddCountPredInt P X (X + H) / H`! -/
theorem syrShortNatDens_zero (P : Nat → Prop) (X H : Nat) :
    syrShortNatDens P 0 (ofNat X) (ofNat (X + H)) =
      ofNat (oddCountPredInt P X (X + H)) / ofNat H := by
  unfold syrShortNatDens
  rw [Nat.mul_zero, Nat.zero_div, Nat.zero_add, sumRangeR_succ, sumRangeR_zero, EReal.zero_add,
      Nat.pow_zero, sumRangeR_succ, sumRangeR_zero, EReal.zero_add]
  have hf00 : fixedShiftCount 0 0 0 = 1 := rfl
  have hi1 : inv (1 : EReal) = 1 := by
    have := mul_inv_cancel (ne_of_lt zero_lt_one).symm; rwa [EReal.one_mul] at this
  have hsub : ofNat (X + H) - ofNat X = ofNat H := by rw [ofNat_add]; grind
  rw [hsub, hf00, ofNat_one, EReal.one_mul, EReal.one_mul, EReal.one_mul, hi1, EReal.mul_one, EReal.mul_one,
      natFloor_ofNat, natFloor_ofNat]
  have hodd_eq : ∀ N : Nat, oddResCount P 0 N 0 = oddCountPred P N := fun N => by
    induction N with
    | zero => rfl
    | succ N ih =>
      unfold oddResCount oddCountPred at ih ⊢
      simp only [countPred, ih]
      by_cases h : (N + 1) % 2 = 1 ∧ P (N + 1)
      · simp only [h.1, h.2, Nat.pow_zero, Nat.mod_one, and_self, ↓reduceIte]
      · have hnot : ¬ ((N + 1) % 2 = 1 ∧ P (N + 1) ∧ (N + 1) % 3 ^ 0 = 0) := fun hc => h ⟨hc.1, hc.2.1⟩
        simp only [h, hnot, ↓reduceIte]
  have hint_eq : oddResCountInt P 0 X (X + H) 0 = oddCountPredInt P X (X + H) := by
    unfold oddResCountInt oddCountPredInt
    rw [hodd_eq (X + H), hodd_eq X]
  rw [hint_eq, div_eq_mul_inv, EReal.mul_comm]

/-- Helper: whenever `0 ≤ Z_lo ≤ Z_hi` and `2^r ≤ Z_hi - Z_lo`,
    `ofNat (oddResCountInt P M ⌊3^M Z_lo / 2^r⌋ ⌊3^M Z_hi / 2^r⌋ w) ≤ 3 * ((Z_hi - Z_lo) / 2^r)`! -/
private theorem oddResCountInt_floor_le_three (P : Nat → Prop) (M r : Nat) {Z_lo Z_hi : EReal}
    (hlo : 0 ≤ Z_lo) (h2r : ofNat (2 ^ r) ≤ Z_hi - Z_lo) (w : Nat) :
    ofNat (oddResCountInt P M
      (natFloor (ofNat (3 ^ M) * Z_lo * inv (ofNat (2 ^ r))))
      (natFloor (ofNat (3 ^ M) * Z_hi * inv (ofNat (2 ^ r)))) w) ≤
      ofNat 3 * ((Z_hi - Z_lo) * inv (ofNat (2 ^ r))) := by
  let W := Z_hi - Z_lo
  have h2rp : (0 : EReal) < ofNat (2 ^ r) := ofNat_pos (pow2_pos_si r)
  have hc2r := mul_inv_cancel (ne_of_lt h2rp).symm
  have h3Mp : (0 : EReal) < ofNat (3 ^ M) := ofNat_pos (pow3_pos_si M)
  have hc3M := mul_inv_cancel (ne_of_lt h3Mp).symm
  have hW_pos : 0 < W := lt_of_lt_of_le (ofNat_pos (pow2_pos_si r)) h2r
  have hlo_le_hi : Z_lo ≤ Z_hi := by dsimp only [W] at hW_pos; grind
  let x_lo := ofNat (3 ^ M) * Z_lo * inv (ofNat (2 ^ r))
  let x_hi := ofNat (3 ^ M) * Z_hi * inv (ofNat (2 ^ r))
  have hxlo_nn : 0 ≤ x_lo := mul_nonneg (mul_nonneg (ofNat_nonneg _) hlo) (inv_nonneg (le_of_lt h2rp))
  have hx_le : x_lo ≤ x_hi :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlo_le_hi (ofNat_nonneg _)) (inv_nonneg (le_of_lt h2rp))
  have hLU : natFloor x_lo ≤ natFloor x_hi := natFloor_mono hxlo_nn hx_le
  have hcnt := ofNat_le_iff.mpr (oddResCountInt_le_div_add_one P M hLU w)
  rw [ofNat_add, ofNat_one] at hcnt
  -- `natFloor x_hi - natFloor x_lo ≤ x_hi - x_lo + 1 = 3^M * W / 2^r + 1`!
  have hdiff : ofNat (natFloor x_hi - natFloor x_lo) ≤ ofNat (3 ^ M) * W * inv (ofNat (2 ^ r)) + 1 := by
    have hU := ofNat_natFloor_le (le_trans hxlo_nn hx_le)
    have hL := lt_ofNat_natFloor_succ hxlo_nn
    rw [ofNat_add, ofNat_one] at hL
    have hsub : ofNat (natFloor x_hi - natFloor x_lo) + ofNat (natFloor x_lo) = ofNat (natFloor x_hi) := by
      rw [← ofNat_add, Nat.sub_add_cancel hLU]
    have hx_diff : x_hi - x_lo = ofNat (3 ^ M) * W * inv (ofNat (2 ^ r)) := by
      dsimp only [x_hi, x_lo, W]; grind
    grind
  have hdiv : ofNat ((natFloor x_hi - natFloor x_lo) / 3 ^ M) ≤ W * inv (ofNat (2 ^ r)) + 1 := by
    have hnat : 3 ^ M * ((natFloor x_hi - natFloor x_lo) / 3 ^ M) ≤ natFloor x_hi - natFloor x_lo := Nat.mul_div_le _ _
    have hR := le_trans (ofNat_le_iff.mpr hnat) hdiff
    rw [ofNat_mul] at hR
    have hm := mul_le_mul_of_nonneg_right hR (inv_nonneg (le_of_lt h3Mp))
    have hinv_le1 : inv (ofNat (3 ^ M)) ≤ 1 := by
      have h1 := inv_le_inv zero_lt_one (by rw [← ofNat_one]; exact ofNat_le_iff.mpr (pow3_pos_si M))
      have hi1 : inv (1 : EReal) = 1 := by have := mul_inv_cancel (ne_of_lt zero_lt_one).symm; rwa [EReal.one_mul] at this
      rwa [hi1] at h1
    have hL : ofNat (3 ^ M) * ofNat ((natFloor x_hi - natFloor x_lo) / 3 ^ M) * inv (ofNat (3 ^ M)) =
        ofNat ((natFloor x_hi - natFloor x_lo) / 3 ^ M) := by grind
    have hRt : (ofNat (3 ^ M) * W * inv (ofNat (2 ^ r)) + 1) * inv (ofNat (3 ^ M)) =
        W * inv (ofNat (2 ^ r)) + inv (ofNat (3 ^ M)) := by grind
    rw [hL, hRt] at hm
    grind
  have h1le : (1 : EReal) ≤ W * inv (ofNat (2 ^ r)) := by
    have hm := mul_le_mul_of_nonneg_right h2r (inv_nonneg (le_of_lt h2rp))
    rwa [hc2r] at hm
  have h3e : (ofNat 3 : EReal) = 1 + 1 + 1 := by rw [← ofNat_one, ← ofNat_add, ← ofNat_add]
  refine le_trans hcnt ?_
  rw [h3e]; grind

/-- **UNIVERSAL TRIVIAL BOUND (`syrShortNatDens_le_three`)**:
    Whenever `0 ≤ Z_lo` and `2^(5*M/2) ≤ Z_hi - Z_lo`, `syrShortNatDens P M Z_lo Z_hi ≤ 3`! -/
theorem syrShortNatDens_le_three (P : Nat → Prop) (M : Nat) {Z_lo Z_hi : EReal}
    (hlo : 0 ≤ Z_lo) (hW : ofNat (2 ^ (5 * M / 2)) ≤ Z_hi - Z_lo) :
    syrShortNatDens P M Z_lo Z_hi ≤ ofNat 3 := by
  let W := Z_hi - Z_lo
  have hW_pos : 0 < W := lt_of_lt_of_le (ofNat_pos (pow2_pos_si (5 * M / 2))) hW
  have hcW := mul_inv_cancel (ne_of_lt hW_pos).symm
  unfold syrShortNatDens
  rw [← sumRangeR_mul_left]
  have hpt : ∀ r, r < 5 * M / 2 + 1 →
      inv W * sumRangeR (3 ^ M) (fun w =>
        ofNat (fixedShiftCount M r w) *
          ofNat (oddResCountInt P M
            (natFloor (ofNat (3 ^ M) * Z_lo * inv (ofNat (2 ^ r))))
            (natFloor (ofNat (3 ^ M) * Z_hi * inv (ofNat (2 ^ r)))) w)) ≤
      ofNat 3 * (inv (ofNat (2 ^ r)) * ofNat (compCount M r)) := by
    intro r hr
    have h2r : ofNat (2 ^ r) ≤ W :=
      le_trans (ofNat_le_iff.mpr (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : r ≤ 5 * M / 2))) hW
    have hsum_w : sumRangeR (3 ^ M) (fun w =>
          ofNat (fixedShiftCount M r w) *
            ofNat (oddResCountInt P M
              (natFloor (ofNat (3 ^ M) * Z_lo * inv (ofNat (2 ^ r))))
              (natFloor (ofNat (3 ^ M) * Z_hi * inv (ofNat (2 ^ r)))) w)) ≤
        ofNat (compCount M r) * (ofNat 3 * (W * inv (ofNat (2 ^ r)))) := by
      have h1 := sumRangeR_le (n := 3 ^ M) fun w _ =>
        mul_le_mul_of_nonneg_left (oddResCountInt_floor_le_three P M r hlo h2r w)
          (ofNat_nonneg (fixedShiftCount M r w))
      rwa [sumRangeR_mul_right, sumRangeR_ofNat_si] at h1
    have hmul := mul_le_mul_of_nonneg_left hsum_w (inv_nonneg (le_of_lt hW_pos))
    have hsimpl : inv W * (ofNat (compCount M r) * (ofNat 3 * (W * inv (ofNat (2 ^ r))))) =
        ofNat 3 * (inv (ofNat (2 ^ r)) * ofNat (compCount M r)) := by grind
    rwa [hsimpl] at hmul
  refine le_trans (sumRangeR_le hpt) ?_
  rw [sumRangeR_mul_left]
  have hm := mul_le_mul_of_nonneg_left (compCount_prob_sum_le_one M (5 * M / 2 + 1)) (ofNat_nonneg 3)
  rwa [EReal.mul_one] at hm

/-- **MASTER ONE-STEP SHORT-INTERVAL CONTRACTION (`syrShortNatDens_step_contraction`)**:
    For ANY forward-`S`-invariant `P`, ANY `M, m, M1` with `1 ≤ m`, `1 ≤ M1 ≤ M + m`, `1 ≤ k = M + m - M1`,
    ANY `0 ≤ Z_lo < Z_hi` with `2^(8*(M+m)) ≤ W := Z_hi - Z_lo`, and ANY `Φ ≥ 0` bounding
    `syrShortNatDens P M1 (λ_s * Z_lo) (λ_s * (Z_hi + 2^{-m} W))` on the good band `5*k/3 < s ≤ 5*k/2`
    (`λ_s = 3^k / 2^s`):
      `syrShortNatDens P M Z_lo Z_hi ≤ (1 + 2^(-m)) * Φ`
      `  + 6 * syrFixedTVTrunc M1 (M + m) (5 * (M + m) / 2 + 1)`
      `  + 27 * (3125/3456)^(m/3) + 54 * (3125/3456)^(M1/3) + 54 * (3125/3456)^(k/3)`!
    Notice: **ZERO dependence on `Z_hi / W` in ANY error term, and ZERO lower-endpoint drift!** -/
theorem syrShortNatDens_step_contraction {P : Nat → Prop}
    (hS : ∀ n, 1 ≤ n → n % 2 = 1 → P n → P (S n))
    {M m M1 : Nat} (hm : 1 ≤ m) (hM1 : 1 ≤ M1) (hM1_le : M1 ≤ M + m)
    (hk1 : 1 ≤ M + m - M1)
    {Z_lo Z_hi Φ : EReal} (hlo : 0 ≤ Z_lo) (hΦ_nn : 0 ≤ Φ)
    (hW_ge : ofNat (2 ^ (8 * (M + m))) ≤ Z_hi - Z_lo)
    (hΦ_bd : ∀ s, 5 * (M + m - M1) / 3 < s → s ≤ 5 * (M + m - M1) / 2 →
      let k := M + m - M1
      let W := Z_hi - Z_lo
      let Z_hi' := Z_hi + inv (ofNat (2 ^ m)) * W
      syrShortNatDens P M1
        (ofNat (3 ^ k) * Z_lo * inv (ofNat (2 ^ s)))
        (ofNat (3 ^ k) * Z_hi' * inv (ofNat (2 ^ s))) ≤ Φ) :
    syrShortNatDens P M Z_lo Z_hi ≤
      (1 + inv (ofNat (2 ^ m))) * Φ +
      ofNat 6 * syrFixedTVTrunc M1 (M + m) (5 * (M + m) / 2 + 1) +
      ofNat 27 * (ofNat 3125 / ofNat 3456) ^ (m / 3) +
      ofNat 54 * (ofNat 3125 / ofNat 3456) ^ (M1 / 3) +
      ofNat 54 * (ofNat 3125 / ofNat 3456) ^ ((M + m - M1) / 3) := by
  let k := M + m - M1
  let R0 := 5 * M / 2
  let R1 := 5 * m / 2
  let Rmax := R0 + R1
  have hRmax_le : Rmax ≤ 5 * (M + m) / 2 := by dsimp only [Rmax, R0, R1]; omega
  let W : EReal := Z_hi - Z_lo
  have hW_pos : 0 < W := lt_of_lt_of_le (ofNat_pos (pow2_pos_si (8 * (M + m)))) hW_ge
  have hW_nn : 0 ≤ W := le_of_lt hW_pos
  have hcW := mul_inv_cancel (ne_of_lt hW_pos).symm
  have hlo_le_hi : Z_lo ≤ Z_hi := by dsimp only [W] at hW_pos; grind
  let Z_hi' : EReal := Z_hi + inv (ofNat (2 ^ m)) * W
  let W' : EReal := (1 + inv (ofNat (2 ^ m))) * W
  have hW'_eq : Z_hi' - Z_lo = W' := by dsimp only [Z_hi', W', W]; grind
  have h1m_ge1 : (1 : EReal) ≤ 1 + inv (ofNat (2 ^ m)) := le_add_of_nonneg_right_si (inv_nonneg (ofNat_nonneg _))
  have h1m_le2 : 1 + inv (ofNat (2 ^ m)) ≤ ofNat 2 := by
    have hi : inv (ofNat (2 ^ m)) ≤ 1 := by
      have h1 := inv_le_inv zero_lt_one (by rw [← ofNat_one]; exact ofNat_le_iff.mpr (pow2_pos_si m))
      have hi1 : inv (1 : EReal) = 1 := by have := mul_inv_cancel (ne_of_lt zero_lt_one).symm; rwa [EReal.one_mul] at this
      rwa [hi1] at h1
    have h2e : (ofNat 2 : EReal) = 1 + 1 := by rw [← ofNat_one, ← ofNat_add]
    rw [h2e]; grind
  have hW'_pos : 0 < W' := mul_pos (lt_of_lt_of_le zero_lt_one h1m_ge1) hW_pos
  have hW'_nn : 0 ≤ W' := le_of_lt hW'_pos
  have hW_le_W' : W ≤ W' := by
    have hm' := mul_le_mul_of_nonneg_right h1m_ge1 hW_nn; rwa [EReal.one_mul] at hm'
  have hcW' := mul_inv_cancel (ne_of_lt hW'_pos).symm
  -- **STEP 1**: Push `syrShortNatDens P M Z_lo Z_hi` forward by `m` steps (`r ≤ R1` vs `r > R1`)!
  have hpush_main : syrShortNatDens P M Z_lo Z_hi ≤
      ofNat 27 * (ofNat 3125 / ofNat 3456) ^ (m / 3) +
      inv W * sumRangeR (Rmax + 1) (fun R =>
        sumRangeR (3 ^ (m + M)) (fun u =>
          ofNat (fixedShiftCount (m + M) R u) *
            ofNat (oddResCountInt P (m + M)
              (natFloor (ofNat (3 ^ (m + M)) * Z_lo * inv (ofNat (2 ^ R))))
              (natFloor (ofNat (3 ^ (m + M)) * Z_hi' * inv (ofNat (2 ^ R)))) u))) := by
    unfold syrShortNatDens
    have hrow_r0 : ∀ r0, r0 < R0 + 1 →
        sumRangeR (3 ^ M) (fun w =>
          ofNat (fixedShiftCount M r0 w) *
            ofNat (oddResCountInt P M
              (natFloor (ofNat (3 ^ M) * Z_lo * inv (ofNat (2 ^ r0))))
              (natFloor (ofNat (3 ^ M) * Z_hi * inv (ofNat (2 ^ r0)))) w)) ≤
        (W * (inv (ofNat (2 ^ r0)) * ofNat (compCount M r0))) *
          (ofNat 27 * (ofNat 3125 / ofNat 3456) ^ (m / 3)) +
        sumRangeR (R1 + 1) (fun r =>
          sumRangeR (3 ^ (m + M)) (fun u =>
            liftMeasureConv (fun w => ofNat (fixedShiftCount M r0 w)) M m r u *
              ofNat (oddResCountInt P (m + M)
                (natFloor (ofNat (3 ^ (m + M)) * Z_lo * inv (ofNat (2 ^ (r0 + r)))))
                (natFloor (ofNat (3 ^ (m + M)) * Z_hi' * inv (ofNat (2 ^ (r0 + r))))) u))) := by
      intro r0 hr0
      let L0 := natFloor (ofNat (3 ^ M) * Z_lo * inv (ofNat (2 ^ r0)))
      let U0 := natFloor (ofNat (3 ^ M) * Z_hi * inv (ofNat (2 ^ r0)))
      have h2r0p : (0 : EReal) < ofNat (2 ^ r0) := ofNat_pos (pow2_pos_si r0)
      have hxlo_nn : 0 ≤ ofNat (3 ^ M) * Z_lo * inv (ofNat (2 ^ r0)) :=
        mul_nonneg (mul_nonneg (ofNat_nonneg _) hlo) (inv_nonneg (le_of_lt h2r0p))
      have hL0U0 : L0 ≤ U0 :=
        natFloor_mono hxlo_nn
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlo_le_hi (ofNat_nonneg _)) (inv_nonneg (le_of_lt h2r0p)))
      let J_lo := (L0 + 1) / 2
      let J_hi := (U0 + 1) / 2
      have hX0_split : ∀ w, w < 3 ^ M →
          ofNat (oddResCountInt P M L0 U0 w) ≤
          (ofNat (U0 - L0 + 1) * inv (ofNat (2 * 3 ^ M)) + ofNat (2 ^ R1)) *
            (ofNat 9 * (ofNat 3125 / ofNat 3456) ^ (m / 3)) +
          sumRangeR (R1 + 1) (fun r =>
            ofNat (sumRange (J_hi - J_lo) (fun d =>
              if P (2 * (J_lo + d) + 1) ∧ (2 * (J_lo + d) + 1) % 3 ^ M = w ∧ totalShift m (2 * (J_lo + d) + 1) = r
              then 1 else 0))) := by
        intro w hw
        have hnat_sp : oddResCountInt P M L0 U0 w ≤
            sumRange (J_hi - J_lo) (fun d =>
              if (2 * (J_lo + d) + 1) % 3 ^ M = w ∧ R1 < totalShift m (2 * (J_lo + d) + 1) then 1 else 0) +
            sumRange (R1 + 1) (fun r => sumRange (J_hi - J_lo) (fun d =>
              if P (2 * (J_lo + d) + 1) ∧ (2 * (J_lo + d) + 1) % 3 ^ M = w ∧ totalShift m (2 * (J_lo + d) + 1) = r
              then 1 else 0)) := by
          rw [oddResCountInt_eq_sumRange P M hL0U0 w, sumRange_swap_si, ← sumRange_add_si]
          apply sumRange_le_si; intro d _
          by_cases hgood : P (2 * (J_lo + d) + 1) ∧ (2 * (J_lo + d) + 1) % 3 ^ M = w
          · rw [ite_eq_left_si hgood]
            by_cases hgt : R1 < totalShift m (2 * (J_lo + d) + 1)
            · rw [ite_eq_left_si ⟨hgood.2, hgt⟩]; omega
            · have hle : totalShift m (2 * (J_lo + d) + 1) < R1 + 1 := by omega
              have hcon : sumRange (R1 + 1) (fun r =>
                    if P (2 * (J_lo + d) + 1) ∧ (2 * (J_lo + d) + 1) % 3 ^ M = w ∧ totalShift m (2 * (J_lo + d) + 1) = r
                    then 1 else 0) =
                  sumRange (R1 + 1) (fun r => if r = totalShift m (2 * (J_lo + d) + 1) then 1 else 0) :=
                sumRange_congr_si fun r _ => by
                  by_cases hr : r = totalShift m (2 * (J_lo + d) + 1)
                  · rw [ite_eq_left_si ⟨hgood.1, hgood.2, hr.symm⟩, ite_eq_left_si hr]
                  · rw [ite_eq_right_si (fun hc => hr hc.2.2.symm), ite_eq_right_si hr]
              rw [hcon, sumRange_ite_eq_si (R1 + 1) _ (fun _ => 1) hle]; omega
          · rw [ite_eq_right_si hgood]; exact Nat.zero_le _
        have hR := ofNat_le_iff.mpr hnat_sp
        rw [ofNat_add] at hR
        conv at hR => rhs; arg 2; rw [← sumRangeR_ofNat_si]
        exact le_trans hR (EReal.add_le_add (odd_res_int_tail_band_count_le hm M hL0U0 hw) (le_refl _))
      have hstep1 := sumRangeR_le (n := 3 ^ M) fun w hw =>
        mul_le_mul_of_nonneg_left (hX0_split w hw) (ofNat_nonneg (fixedShiftCount M r0 w))
      have hstep2 : sumRangeR (3 ^ M) (fun w =>
            ofNat (fixedShiftCount M r0 w) *
              ((ofNat (U0 - L0 + 1) * inv (ofNat (2 * 3 ^ M)) + ofNat (2 ^ R1)) *
                (ofNat 9 * (ofNat 3125 / ofNat 3456) ^ (m / 3)) +
              sumRangeR (R1 + 1) (fun r =>
                ofNat (sumRange (J_hi - J_lo) (fun d =>
                  if P (2 * (J_lo + d) + 1) ∧ (2 * (J_lo + d) + 1) % 3 ^ M = w ∧ totalShift m (2 * (J_lo + d) + 1) = r
                  then 1 else 0))))) =
          ofNat (compCount M r0) * ((ofNat (U0 - L0 + 1) * inv (ofNat (2 * 3 ^ M)) + ofNat (2 ^ R1)) *
            (ofNat 9 * (ofNat 3125 / ofNat 3456) ^ (m / 3))) +
          sumRangeR (R1 + 1) (fun r => sumRangeR (3 ^ M) (fun w =>
            ofNat (fixedShiftCount M r0 w) *
              ofNat (sumRange (J_hi - J_lo) (fun d =>
                if P (2 * (J_lo + d) + 1) ∧ (2 * (J_lo + d) + 1) % 3 ^ M = w ∧ totalShift m (2 * (J_lo + d) + 1) = r
                then 1 else 0)))) := by
        have h1 : sumRangeR (3 ^ M) (fun w =>
              ofNat (fixedShiftCount M r0 w) *
                ((ofNat (U0 - L0 + 1) * inv (ofNat (2 * 3 ^ M)) + ofNat (2 ^ R1)) *
                  (ofNat 9 * (ofNat 3125 / ofNat 3456) ^ (m / 3)) +
                sumRangeR (R1 + 1) (fun r =>
                  ofNat (sumRange (J_hi - J_lo) (fun d =>
                    if P (2 * (J_lo + d) + 1) ∧ (2 * (J_lo + d) + 1) % 3 ^ M = w ∧ totalShift m (2 * (J_lo + d) + 1) = r
                    then 1 else 0))))) =
            sumRangeR (3 ^ M) (fun w =>
              ofNat (fixedShiftCount M r0 w) * ((ofNat (U0 - L0 + 1) * inv (ofNat (2 * 3 ^ M)) + ofNat (2 ^ R1)) *
                (ofNat 9 * (ofNat 3125 / ofNat 3456) ^ (m / 3)))) +
            sumRangeR (3 ^ M) (fun w => sumRangeR (R1 + 1) (fun r =>
              ofNat (fixedShiftCount M r0 w) *
                ofNat (sumRange (J_hi - J_lo) (fun d =>
                  if P (2 * (J_lo + d) + 1) ∧ (2 * (J_lo + d) + 1) % 3 ^ M = w ∧ totalShift m (2 * (J_lo + d) + 1) = r
                  then 1 else 0)))) := by
          rw [← sumRangeR_add]
          exact sumRangeR_congr fun w _ => by rw [EReal.mul_add, sumRangeR_mul_left]
        rw [h1, sumRangeR_mul_right, sumRangeR_ofNat_si, sumRangeR_swap]; rfl
      rw [hstep2] at hstep1
      refine le_trans hstep1 (EReal.add_le_add ?_ ?_)
      · -- Bound `ofNat (U0 - L0 + 1) * inv (ofNat (2 * 3^M)) + ofNat (2^R1) ≤ 3 * (W * inv (ofNat (2^r0)))`!
        have hc2r0 := mul_inv_cancel (ne_of_lt h2r0p).symm
        have h3Mp : (0 : EReal) < ofNat (3 ^ M) := ofNat_pos (pow3_pos_si M)
        have h23Mp : (0 : EReal) < ofNat (2 * 3 ^ M) := ofNat_pos (Nat.mul_pos (by decide) (pow3_pos_si M))
        have hc3M := mul_inv_cancel (ne_of_lt h3Mp).symm
        have hUL_le : ofNat (U0 - L0 + 1) * inv (ofNat (2 * 3 ^ M)) ≤ W * inv (ofNat (2 ^ r0)) + 1 := by
          have hU := ofNat_natFloor_le (mul_nonneg (mul_nonneg (ofNat_nonneg (3 ^ M)) (le_trans hlo hlo_le_hi)) (inv_nonneg (le_of_lt h2r0p)))
          have hL := lt_ofNat_natFloor_succ hxlo_nn
          rw [ofNat_add, ofNat_one] at hL
          have hsub : ofNat (U0 - L0) + ofNat L0 = ofNat U0 := by rw [← ofNat_add, Nat.sub_add_cancel hL0U0]
          have hdiff : ofNat (U0 - L0 + 1) ≤ ofNat (3 ^ M) * W * inv (ofNat (2 ^ r0)) + ofNat 2 := by
            rw [ofNat_add, ofNat_one]
            have h2e : (ofNat 2 : EReal) = 1 + 1 := by rw [← ofNat_one, ← ofNat_add]
            dsimp only [W]; rw [h2e]; clear hΦ_bd hstep1 hstep2 hX0_split; grind
          have h23_ge2 : (ofNat 2 : EReal) ≤ ofNat (2 * 3 ^ M) :=
            ofNat_le_iff.mpr (by have := pow3_pos_si M; omega)
          have h23_ge3 : ofNat (3 ^ M) ≤ ofNat (2 * 3 ^ M) :=
            ofNat_le_iff.mpr (by have := pow3_pos_si M; omega)
          have hinv2 : ofNat 2 * inv (ofNat (2 * 3 ^ M)) ≤ 1 := by
            have h1 := mul_le_mul_of_nonneg_right h23_ge2 (inv_nonneg (le_of_lt h23Mp))
            rwa [mul_inv_cancel (ne_of_lt h23Mp).symm] at h1
          have hinv3 : inv (ofNat (2 * 3 ^ M)) ≤ inv (ofNat (3 ^ M)) := inv_le_inv h3Mp h23_ge3
          have hm1 := mul_le_mul_of_nonneg_right hdiff (inv_nonneg (le_of_lt h23Mp))
          rw [EReal.add_mul] at hm1
          have hA : ofNat (3 ^ M) * W * inv (ofNat (2 ^ r0)) * inv (ofNat (2 * 3 ^ M)) ≤ W * inv (ofNat (2 ^ r0)) := by
            have h1 := mul_le_mul_of_nonneg_left hinv3
              (mul_nonneg (mul_nonneg (ofNat_nonneg (3 ^ M)) hW_nn) (inv_nonneg (le_of_lt h2r0p)))
            have h2 : ofNat (3 ^ M) * W * inv (ofNat (2 ^ r0)) * inv (ofNat (3 ^ M)) = W * inv (ofNat (2 ^ r0)) := by
              clear hΦ_bd hstep1 hstep2 hX0_split hdiff hm1; grind
            rwa [h2] at h1
          exact le_trans hm1 (EReal.add_le_add hA hinv2)
        have h2R1_le : ofNat (2 ^ R1) ≤ W * inv (ofNat (2 ^ r0)) := by
          have hpow : 2 ^ (r0 + R1) ≤ 2 ^ (8 * (M + m)) :=
            Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by dsimp only [R0, R1] at *; omega)
          have h1 : ofNat (2 ^ r0) * ofNat (2 ^ R1) ≤ W := by
            rw [← ofNat_mul, ← Nat.pow_add]; exact le_trans (ofNat_le_iff.mpr hpow) hW_ge
          have hm' := mul_le_mul_of_nonneg_right h1 (inv_nonneg (le_of_lt h2r0p))
          have hL : ofNat (2 ^ r0) * ofNat (2 ^ R1) * inv (ofNat (2 ^ r0)) = ofNat (2 ^ R1) := by
            clear hΦ_bd hstep1 hstep2 hX0_split hUL_le hm'; grind
          rwa [hL] at hm'
        have h1le : (1 : EReal) ≤ W * inv (ofNat (2 ^ r0)) := by
          have h2r0_le_W : ofNat (2 ^ r0) ≤ W :=
            le_trans (ofNat_le_iff.mpr (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by dsimp only [R0] at *; omega))) hW_ge
          have hm' := mul_le_mul_of_nonneg_right h2r0_le_W (inv_nonneg (le_of_lt h2r0p))
          rwa [hc2r0] at hm'
        have hsum3 : ofNat (U0 - L0 + 1) * inv (ofNat (2 * 3 ^ M)) + ofNat (2 ^ R1) ≤ ofNat 3 * (W * inv (ofNat (2 ^ r0))) := by
          have h3e : (ofNat 3 : EReal) = 1 + 1 + 1 := by rw [← ofNat_one, ← ofNat_add, ← ofNat_add]
          rw [h3e]; clear hΦ_bd hstep1 hstep2 hX0_split; grind
        have hmul1 := mul_le_mul_of_nonneg_right hsum3
          (mul_nonneg (ofNat_nonneg 9) (pow_nonneg_si (div_nonneg (ofNat_nonneg 3125) (ofNat_nonneg 3456)) (m / 3)))
        have hmul2 := mul_le_mul_of_nonneg_left hmul1 (ofNat_nonneg (compCount M r0))
        have h27 : (ofNat 27 : EReal) = ofNat 3 * ofNat 9 := by rw [← ofNat_mul]
        have hrew : ofNat (compCount M r0) * (ofNat 3 * (W * inv (ofNat (2 ^ r0))) *
              (ofNat 9 * (ofNat 3125 / ofNat 3456) ^ (m / 3))) =
            (W * (inv (ofNat (2 ^ r0)) * ofNat (compCount M r0))) *
              (ofNat 27 * (ofNat 3125 / ofNat 3456) ^ (m / 3)) := by
          rw [h27]; clear hΦ_bd hstep1 hstep2 hX0_split hUL_le h2R1_le h1le hsum3 hmul1 hmul2; grind
        rwa [hrew] at hmul2
      · -- Apply `odd_res_int_weighted_single_shift_pushforward_le` and verify BOTH endpoints!
        apply sumRangeR_le; intro r hr
        refine le_trans (odd_res_int_weighted_single_shift_pushforward_le hS (fun _ => ofNat_nonneg _) M hm r hL0U0) ?_
        apply sumRangeR_le; intro u _
        apply mul_le_mul_of_nonneg_left _ (liftMeasureConv_nonneg (fun _ => ofNat_nonneg _) M m r u)
        apply ofNat_le_iff.mpr
        have h2rp : (0 : EReal) < ofNat (2 ^ r) := ofNat_pos (pow2_pos_si r)
        have h2rrp : (0 : EReal) < ofNat (2 ^ (r0 + r)) := ofNat_pos (pow2_pos_si (r0 + r))
        have h2mp : (0 : EReal) < ofNat (2 ^ m) := ofNat_pos (pow2_pos_si m)
        have hc2r := mul_inv_cancel (ne_of_lt h2rp).symm
        have hc2r0 := mul_inv_cancel (ne_of_lt h2r0p).symm
        have hc2rr := mul_inv_cancel (ne_of_lt h2rrp).symm
        have hc2m := mul_inv_cancel (ne_of_lt h2mp).symm
        have hinv_add : inv (ofNat (2 ^ (r0 + r))) = inv (ofNat (2 ^ r0)) * inv (ofNat (2 ^ r)) := by
          have hp : ofNat (2 ^ (r0 + r)) = ofNat (2 ^ r0) * ofNat (2 ^ r) := by rw [Nat.pow_add, ofNat_mul]
          rw [hp] at hc2rr ⊢; clear hΦ_bd hstep1 hstep2 hX0_split; grind
        have h3sp : ofNat (3 ^ (m + M)) = ofNat (3 ^ m) * ofNat (3 ^ M) := by rw [Nat.pow_add, ofNat_mul]
        -- **ZERO-DRIFT LOWER ENDPOINT**: `natFloor (3^(m+M) * Z_lo / 2^(r0 + r)) ≤ (3^m * (L0 + 1)) / 2^r`!
        have hL_le : natFloor (ofNat (3 ^ (m + M)) * Z_lo * inv (ofNat (2 ^ (r0 + r)))) ≤ (3 ^ m * (L0 + 1)) / 2 ^ r := by
          have h1 : ofNat (3 ^ M) * Z_lo * inv (ofNat (2 ^ r0)) < ofNat (L0 + 1) := lt_ofNat_natFloor_succ hxlo_nn
          have h2 : ofNat (3 ^ (m + M)) * Z_lo * inv (ofNat (2 ^ (r0 + r))) < ofNat (3 ^ m * (L0 + 1)) * inv (ofNat (2 ^ r)) := by
            have hm1 := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h1 (ofNat_pos (pow3_pos_si m))) (inv_pos h2rp)
            rw [ofNat_mul (3 ^ m) (L0 + 1)]
            have hL_eq : ofNat (3 ^ m) * (ofNat (3 ^ M) * Z_lo * inv (ofNat (2 ^ r0))) * inv (ofNat (2 ^ r)) =
                ofNat (3 ^ (m + M)) * Z_lo * inv (ofNat (2 ^ (r0 + r))) := by
              rw [h3sp, hinv_add]; clear hΦ_bd hstep1 hstep2 hX0_split h1 hm1; grind
            rwa [hL_eq] at hm1
          have h3 : ofNat (natFloor (ofNat (3 ^ (m + M)) * Z_lo * inv (ofNat (2 ^ (r0 + r))))) <
              ofNat (3 ^ m * (L0 + 1)) * inv (ofNat (2 ^ r)) :=
            lt_of_le_of_lt (ofNat_natFloor_le (mul_nonneg (mul_nonneg (ofNat_nonneg _) hlo) (inv_nonneg (le_of_lt h2rrp)))) h2
          have h4 := mul_lt_mul_of_pos_right h3 h2rp
          rw [EReal.mul_assoc (ofNat (3 ^ m * (L0 + 1))), inv_mul_cancel (ne_of_lt h2rp).symm, EReal.mul_one, ← ofNat_mul] at h4
          have hnat_lt : natFloor (ofNat (3 ^ (m + M)) * Z_lo * inv (ofNat (2 ^ (r0 + r)))) * 2 ^ r < 3 ^ m * (L0 + 1) :=
            Classical.byContradiction fun hge => by
              exact EReal.not_le.mpr h4 (ofNat_le_iff.mpr (by omega))
          have hdiv_lt : natFloor (ofNat (3 ^ (m + M)) * Z_lo * inv (ofNat (2 ^ (r0 + r)))) <
              (3 ^ m * (L0 + 1)) / 2 ^ r + 1 := by
            have hdm := Nat.div_add_mod (3 ^ m * (L0 + 1)) (2 ^ r)
            have hmod := Nat.mod_lt (3 ^ m * (L0 + 1)) (pow2_pos_si r)
            have hmul : natFloor (ofNat (3 ^ (m + M)) * Z_lo * inv (ofNat (2 ^ (r0 + r)))) * 2 ^ r <
                ((3 ^ m * (L0 + 1)) / 2 ^ r + 1) * 2 ^ r := by
              rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm ((3 ^ m * (L0 + 1)) / 2 ^ r) (2 ^ r)]; omega
            exact Nat.lt_of_mul_lt_mul_right hmul
          omega
        -- **UPPER ENDPOINT**: `syrTargetScale m r U0 ≤ natFloor (3^(m+M) * Z_hi' / 2^(r0 + r))`!
        have hU_le : syrTargetScale m r U0 ≤ natFloor (ofNat (3 ^ (m + M)) * Z_hi' * inv (ofNat (2 ^ (r0 + r)))) := by
          have hZhi'_nn : 0 ≤ Z_hi' := by
            dsimp only [Z_hi']; exact add_nonneg_si (le_trans hlo hlo_le_hi) (mul_nonneg (inv_nonneg (ofNat_nonneg _)) hW_nn)
          have hY'_nn : 0 ≤ ofNat (3 ^ (m + M)) * Z_hi' * inv (ofNat (2 ^ (r0 + r))) :=
            mul_nonneg (mul_nonneg (ofNat_nonneg _) hZhi'_nn) (inv_nonneg (le_of_lt h2rrp))
          refine (ofNat_le_iff_le_natFloor hY'_nn _).mp ?_
          unfold syrTargetScale; rw [ofNat_add]
          -- Term A: `(3^m * U0) / 2^r ≤ 3^(m+M) * Z_hi / 2^(r0 + r)`!
          have hA : ofNat ((3 ^ m * U0) / 2 ^ r) ≤ ofNat (3 ^ (m + M)) * Z_hi * inv (ofNat (2 ^ (r0 + r))) := by
            have hdiv : 2 ^ r * ((3 ^ m * U0) / 2 ^ r) ≤ 3 ^ m * U0 := Nat.mul_div_le _ _
            have h1 : ofNat ((3 ^ m * U0) / 2 ^ r) ≤ ofNat (3 ^ m) * ofNat U0 * inv (ofNat (2 ^ r)) := by
              have hR1 := ofNat_le_iff.mpr hdiv; rw [ofNat_mul, ofNat_mul] at hR1
              have hm' := mul_le_mul_of_nonneg_right hR1 (inv_nonneg (le_of_lt h2rp))
              clear hΦ_bd hstep1 hstep2 hX0_split hL_le hdiv hR1; grind
            have hU0_ub : ofNat U0 ≤ ofNat (3 ^ M) * Z_hi * inv (ofNat (2 ^ r0)) :=
              ofNat_natFloor_le (mul_nonneg (mul_nonneg (ofNat_nonneg _) (le_trans hlo hlo_le_hi)) (inv_nonneg (le_of_lt h2r0p)))
            have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hU0_ub (ofNat_nonneg (3 ^ m))) (inv_nonneg (le_of_lt h2rp))
            refine le_trans (le_trans h1 h2) (le_of_eq_si ?_)
            rw [h3sp, hinv_add]; clear hΦ_bd hstep1 hstep2 hX0_split hL_le h1 h2 hU0_ub; grind
          -- Term B: `3^m ≤ 3^(m+M) * (2^(-m) * W) / 2^(r0 + r)`!
          have hB : ofNat (3 ^ m) ≤ ofNat (3 ^ (m + M)) * (inv (ofNat (2 ^ m)) * W) * inv (ofNat (2 ^ (r0 + r))) := by
            have hpow : 2 ^ (r0 + r + m) ≤ 2 ^ (8 * (M + m)) :=
              Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by dsimp only [R0, R1] at *; omega)
            have hleW : ofNat (2 ^ (r0 + r)) * ofNat (2 ^ m) ≤ ofNat (3 ^ M) * W := by
              rw [← ofNat_mul, ← Nat.pow_add]
              have h1 : ofNat (2 ^ (r0 + r + m)) ≤ W := le_trans (ofNat_le_iff.mpr hpow) hW_ge
              have h3ge1 : (1 : EReal) ≤ ofNat (3 ^ M) := by rw [← ofNat_one]; exact ofNat_le_iff.mpr (pow3_pos_si M)
              have h2 := mul_le_mul_of_nonneg_right h3ge1 hW_nn; rw [EReal.one_mul] at h2
              exact le_trans h1 h2
            have hm1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hleW (ofNat_nonneg (3 ^ m)))
              (mul_nonneg (inv_nonneg (le_of_lt h2mp)) (inv_nonneg (le_of_lt h2rrp)))
            have hL : ofNat (3 ^ m) * (ofNat (2 ^ (r0 + r)) * ofNat (2 ^ m)) * (inv (ofNat (2 ^ m)) * inv (ofNat (2 ^ (r0 + r)))) =
                ofNat (3 ^ m) := by clear hΦ_bd hstep1 hstep2 hX0_split hL_le hA hleW hm1; grind
            have hR : ofNat (3 ^ m) * (ofNat (3 ^ M) * W) * (inv (ofNat (2 ^ m)) * inv (ofNat (2 ^ (r0 + r)))) =
                ofNat (3 ^ (m + M)) * (inv (ofNat (2 ^ m)) * W) * inv (ofNat (2 ^ (r0 + r))) := by
              rw [h3sp]; clear hΦ_bd hstep1 hstep2 hX0_split hL_le hA hleW hm1 hL; grind
            rwa [hL, hR] at hm1
          have hcomb := EReal.add_le_add hA hB
          have hZhi'_exp : ofNat (3 ^ (m + M)) * Z_hi * inv (ofNat (2 ^ (r0 + r))) +
              ofNat (3 ^ (m + M)) * (inv (ofNat (2 ^ m)) * W) * inv (ofNat (2 ^ (r0 + r))) =
              ofNat (3 ^ (m + M)) * Z_hi' * inv (ofNat (2 ^ (r0 + r))) := by
            dsimp only [Z_hi']; clear hΦ_bd hstep1 hstep2 hX0_split hL_le hA hB hcomb; grind
          rwa [hZhi'_exp] at hcomb
        exact oddResCountInt_mono_LU P (m + M) hL_le hU_le u
    -- Sum `hrow_r0` over `r0 < R0 + 1` and multiply by `inv W`!
    have hsum1 := mul_le_mul_of_nonneg_left (sumRangeR_le hrow_r0) (inv_nonneg hW_nn)
    rw [sumRangeR_add, EReal.mul_add] at hsum1
    refine le_trans hsum1 (EReal.add_le_add ?_ ?_)
    · rw [sumRangeR_mul_right, sumRangeR_mul_left]
      have hsimpl : inv W * (W * sumRangeR (R0 + 1) (fun r0 => inv (ofNat (2 ^ r0)) * ofNat (compCount M r0)) *
            (ofNat 27 * (ofNat 3125 / ofNat 3456) ^ (m / 3))) =
          sumRangeR (R0 + 1) (fun r0 => inv (ofNat (2 ^ r0)) * ofNat (compCount M r0)) *
            (ofNat 27 * (ofNat 3125 / ofNat 3456) ^ (m / 3)) := by
        clear hΦ_bd hrow_r0 hsum1; grind
      rw [hsimpl]
      have hm' := mul_le_mul_of_nonneg_right (compCount_prob_sum_le_one M (R0 + 1))
        (mul_nonneg (ofNat_nonneg 27) (pow_nonneg_si (div_nonneg (ofNat_nonneg 3125) (ofNat_nonneg 3456)) (m / 3)))
      rwa [EReal.one_mul] at hm'
    · apply mul_le_mul_of_nonneg_left _ (inv_nonneg hW_nn)
      let F : Nat → Nat → EReal := fun r0 r =>
        sumRangeR (3 ^ (m + M)) (fun u =>
          liftMeasureConv (fun w => ofNat (fixedShiftCount M r0 w)) M m r u *
            ofNat (oddResCountInt P (m + M)
              (natFloor (ofNat (3 ^ (m + M)) * Z_lo * inv (ofNat (2 ^ (r0 + r)))))
              (natFloor (ofNat (3 ^ (m + M)) * Z_hi' * inv (ofNat (2 ^ (r0 + r))))) u))
      have hF_nn : ∀ r0 r, 0 ≤ F r0 r := fun r0 r =>
        sumRangeR_nonneg fun _ _ => mul_nonneg (liftMeasureConv_nonneg (fun _ => ofNat_nonneg _) _ _ _ _) (ofNat_nonneg _)
      have hrect_tri : sumRangeR (R0 + 1) (fun r0 => sumRangeR (R1 + 1) (fun r => F r0 r)) ≤
          sumRangeR (Rmax + 1) (fun R => sumRangeR (R + 1) (fun r => F (R - r) r)) := by
        have h1 : sumRangeR (R0 + 1) (fun r0 => sumRangeR (R1 + 1) (fun r => F r0 r)) =
            sumRangeR (R0 + 1) (fun r0 => sumRangeR (R1 + 1) (fun r =>
              sumRangeR (Rmax + 1) (fun R => if R = r0 + r then F r0 r else 0))) :=
          sumRangeR_congr fun r0 hr0 => sumRangeR_congr fun r hr =>
            (ElemTrig.sumRangeR_ite_eq (Rmax + 1) (r0 + r) (fun _ => F r0 r) (by dsimp only [Rmax]; omega)).symm
        rw [h1]
        have hswap : sumRangeR (R0 + 1) (fun r0 => sumRangeR (R1 + 1) (fun r =>
              sumRangeR (Rmax + 1) (fun R => if R = r0 + r then F r0 r else 0))) =
            sumRangeR (Rmax + 1) (fun R => sumRangeR (R1 + 1) (fun r =>
              sumRangeR (R0 + 1) (fun r0 => if R = r0 + r then F r0 r else 0))) := by
          rw [sumRangeR_swap]
          have h2 : sumRangeR (R1 + 1) (fun r => sumRangeR (R0 + 1) (fun r0 =>
                sumRangeR (Rmax + 1) (fun R => if R = r0 + r then F r0 r else 0))) =
              sumRangeR (R1 + 1) (fun r => sumRangeR (Rmax + 1) (fun R =>
                sumRangeR (R0 + 1) (fun r0 => if R = r0 + r then F r0 r else 0))) :=
            sumRangeR_congr fun _ _ => sumRangeR_swap _ _ _
          rw [h2, sumRangeR_swap]
        rw [hswap]
        apply sumRangeR_le; intro R hR
        have hr_bd : ∀ r, sumRangeR (R0 + 1) (fun r0 => if R = r0 + r then F r0 r else 0) ≤
            if r ≤ R then F (R - r) r else 0 := by
          intro r
          by_cases hrR : r ≤ R
          · rw [ite_eq_left_si hrR]
            by_cases hsub : R - r < R0 + 1
            · have hc : sumRangeR (R0 + 1) (fun r0 => if R = r0 + r then F r0 r else 0) =
                  sumRangeR (R0 + 1) (fun r0 => if r0 = R - r then F r0 r else 0) :=
                sumRangeR_congr fun r0 _ => by
                  by_cases he : r0 = R - r
                  · rw [ite_eq_left_si (by omega), ite_eq_left_si he]
                  · rw [ite_eq_right_si (by omega), ite_eq_right_si he]
              rw [hc, ElemTrig.sumRangeR_ite_eq (R0 + 1) (R - r) (fun r0 => F r0 r) hsub]; exact le_refl _
            · rw [sumRangeR_congr (g := fun _ => (0 : EReal)) (fun r0 hr0 => ite_eq_right_si (by omega)),
                  sumRangeR_zero_fn]; exact hF_nn _ _
          · rw [ite_eq_right_si hrR]
            rw [sumRangeR_congr (g := fun _ => (0 : EReal)) (fun r0 _ => ite_eq_right_si (by omega)),
                sumRangeR_zero_fn]; exact le_refl 0
        refine le_trans (sumRangeR_le fun r _ => hr_bd r) ?_
        by_cases hle : R1 ≤ R
        · conv => rhs; arg 1; rw [show R + 1 = (R1 + 1) + (R - R1) by omega]
          conv => rhs; rw [sumRangeR_append_si]
          have hcon : sumRangeR (R1 + 1) (fun r => if r ≤ R then F (R - r) r else 0) =
              sumRangeR (R1 + 1) (fun r => F (R - r) r) :=
            sumRangeR_congr fun r hr => ite_eq_left_si (by omega)
          rw [hcon]
          exact le_add_of_nonneg_right_si (sumRangeR_nonneg fun _ _ => hF_nn _ _)
        · conv => lhs; arg 1; rw [show R1 + 1 = (R + 1) + (R1 - R) by omega]
          conv => lhs; rw [sumRangeR_append_si]
          have hcon1 : sumRangeR (R + 1) (fun r => if r ≤ R then F (R - r) r else 0) =
              sumRangeR (R + 1) (fun r => F (R - r) r) :=
            sumRangeR_congr fun r hr => ite_eq_left_si (by omega)
          have hcon2 : sumRangeR (R1 - R) (fun i => if R + 1 + i ≤ R then F (R - (R + 1 + i)) (R + 1 + i) else 0) = 0 := by
            rw [sumRangeR_congr (g := fun _ => (0 : EReal)) (fun i _ => ite_eq_right_si (by omega)), sumRangeR_zero_fn]
          rw [hcon1, hcon2, EReal.add_zero]; exact le_refl _
      refine le_trans hrect_tri (le_of_eq_si ?_)
      apply sumRangeR_congr; intro R _
      dsimp only [F]
      rw [sumRangeR_swap]
      apply sumRangeR_congr; intro u hu
      have hcon_r : sumRangeR (R + 1) (fun r =>
            liftMeasureConv (fun w => ofNat (fixedShiftCount M (R - r) w)) M m r u *
              ofNat (oddResCountInt P (m + M)
                (natFloor (ofNat (3 ^ (m + M)) * Z_lo * inv (ofNat (2 ^ (R - r + r)))))
                (natFloor (ofNat (3 ^ (m + M)) * Z_hi' * inv (ofNat (2 ^ (R - r + r))))) u)) =
          sumRangeR (R + 1) (fun r =>
            liftMeasureConv (fun w => ofNat (fixedShiftCount M (R - r) w)) M m r u *
              ofNat (oddResCountInt P (m + M)
                (natFloor (ofNat (3 ^ (m + M)) * Z_lo * inv (ofNat (2 ^ R))))
                (natFloor (ofNat (3 ^ (m + M)) * Z_hi' * inv (ofNat (2 ^ R)))) u)) :=
        sumRangeR_congr fun r hr => by rw [show R - r + r = R by omega]
      rw [hcon_r, sumRangeR_mul_right, ← fixedShiftCount_eq_sum_liftMeasureConv M (m + R) m R u (Nat.le_refl _) hu]
  -- **STEP 2**: Replace `fixedShiftCount (M + m) R u` by its `3^M1`-marginal + TV error + convex combination!
  have hmM_eq : m + M = M + m := Nat.add_comm m M
  have hstep_C : inv W * sumRangeR (Rmax + 1) (fun R =>
        sumRangeR (3 ^ (m + M)) (fun u =>
          ofNat (fixedShiftCount (m + M) R u) *
            ofNat (oddResCountInt P (m + M)
              (natFloor (ofNat (3 ^ (m + M)) * Z_lo * inv (ofNat (2 ^ R))))
              (natFloor (ofNat (3 ^ (m + M)) * Z_hi' * inv (ofNat (2 ^ R)))) u))) ≤
      ofNat 6 * syrFixedTVTrunc M1 (M + m) (5 * (M + m) / 2 + 1) +
      (1 + inv (ofNat (2 ^ m))) * Φ +
      ofNat 54 * (ofNat 3125 / ofNat 3456) ^ (M1 / 3) +
      ofNat 54 * (ofNat 3125 / ofNat 3456) ^ (k / 3) := by
    rw [hmM_eq]
    have hsplit_tv : inv W * sumRangeR (Rmax + 1) (fun R => sumRangeR (3 ^ (M + m)) (fun u =>
          ofNat (fixedShiftCount (M + m) R u) *
            ofNat (oddResCountInt P (M + m)
              (natFloor (ofNat (3 ^ (M + m)) * Z_lo * inv (ofNat (2 ^ R))))
              (natFloor (ofNat (3 ^ (M + m)) * Z_hi' * inv (ofNat (2 ^ R)))) u))) ≤
        ofNat 6 * syrFixedTVTrunc M1 (M + m) (Rmax + 1) +
        inv W * sumRangeR (Rmax + 1) (fun R => sumRangeR (3 ^ (M + m)) (fun u =>
          (ofNat (fixedShiftMargin M1 (M + m) R (u % 3 ^ M1)) / ofNat (3 ^ k)) *
            ofNat (oddResCountInt P (M + m)
              (natFloor (ofNat (3 ^ (M + m)) * Z_lo * inv (ofNat (2 ^ R))))
              (natFloor (ofNat (3 ^ (M + m)) * Z_hi' * inv (ofNat (2 ^ R)))) u))) := by
      have hpoint_R : ∀ R, R < Rmax + 1 →
          inv W * sumRangeR (3 ^ (M + m)) (fun u =>
            ofNat (fixedShiftCount (M + m) R u) *
              ofNat (oddResCountInt P (M + m)
                (natFloor (ofNat (3 ^ (M + m)) * Z_lo * inv (ofNat (2 ^ R))))
                (natFloor (ofNat (3 ^ (M + m)) * Z_hi' * inv (ofNat (2 ^ R)))) u)) ≤
          ofNat 6 * syrFixedTVAt M1 (M + m) R +
          inv W * sumRangeR (3 ^ (M + m)) (fun u =>
            (ofNat (fixedShiftMargin M1 (M + m) R (u % 3 ^ M1)) / ofNat (3 ^ k)) *
              ofNat (oddResCountInt P (M + m)
                (natFloor (ofNat (3 ^ (M + m)) * Z_lo * inv (ofNat (2 ^ R))))
                (natFloor (ofNat (3 ^ (M + m)) * Z_hi' * inv (ofNat (2 ^ R)))) u)) := by
        intro R hR
        have h2R_le_W' : ofNat (2 ^ R) ≤ Z_hi' - Z_lo := by
          rw [hW'_eq]
          exact le_trans (ofNat_le_iff.mpr (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : R ≤ 8 * (M + m))))
            (le_trans hW_ge hW_le_W')
        have hcnt_bd : ∀ u, ofNat (oddResCountInt P (M + m)
              (natFloor (ofNat (3 ^ (M + m)) * Z_lo * inv (ofNat (2 ^ R))))
              (natFloor (ofNat (3 ^ (M + m)) * Z_hi' * inv (ofNat (2 ^ R)))) u) ≤
            ofNat 6 * (W * inv (ofNat (2 ^ R))) := fun u => by
          have h1 := oddResCountInt_floor_le_three P (M + m) R hlo h2R_le_W' u
          rw [hW'_eq] at h1
          have hW'_le_2W : W' ≤ ofNat 2 * W := mul_le_mul_of_nonneg_right h1m_le2 hW_nn
          have h2 := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hW'_le_2W (inv_nonneg (ofNat_nonneg (2 ^ R)))) (ofNat_nonneg 3)
          have h6 : (ofNat 6 : EReal) = ofNat 3 * ofNat 2 := by rw [← ofNat_mul]
          have hrew : ofNat 3 * (ofNat 2 * W * inv (ofNat (2 ^ R))) = ofNat 6 * (W * inv (ofNat (2 ^ R))) := by
            rw [h6]; clear hΦ_bd hpush_main h1 h2; grind
          exact le_trans h1 (by rwa [hrew] at h2)
        have hsum_u : sumRangeR (3 ^ (M + m)) (fun u =>
              ofNat (fixedShiftCount (M + m) R u) *
                ofNat (oddResCountInt P (M + m)
                  (natFloor (ofNat (3 ^ (M + m)) * Z_lo * inv (ofNat (2 ^ R))))
                  (natFloor (ofNat (3 ^ (M + m)) * Z_hi' * inv (ofNat (2 ^ R)))) u)) ≤
            (ofNat 6 * (W * inv (ofNat (2 ^ R)))) *
              sumRangeR (3 ^ (M + m)) (fun u =>
                (ofNat (fixedShiftCount (M + m) R u) -
                 ofNat (fixedShiftMargin M1 (M + m) R (u % 3 ^ M1)) / ofNat (3 ^ k)).abs) +
            sumRangeR (3 ^ (M + m)) (fun u =>
              (ofNat (fixedShiftMargin M1 (M + m) R (u % 3 ^ M1)) / ofNat (3 ^ k)) *
                ofNat (oddResCountInt P (M + m)
                  (natFloor (ofNat (3 ^ (M + m)) * Z_lo * inv (ofNat (2 ^ R))))
                  (natFloor (ofNat (3 ^ (M + m)) * Z_hi' * inv (ofNat (2 ^ R)))) u)) := by
          rw [← sumRangeR_mul_left, ← sumRangeR_add]
          apply sumRangeR_le; intro u _
          have hdiff : ofNat (fixedShiftCount (M + m) R u) ≤
              (ofNat (fixedShiftCount (M + m) R u) -
               ofNat (fixedShiftMargin M1 (M + m) R (u % 3 ^ M1)) / ofNat (3 ^ k)).abs +
              ofNat (fixedShiftMargin M1 (M + m) R (u % 3 ^ M1)) / ofNat (3 ^ k) := by
            have h1 := le_abs_si (ofNat (fixedShiftCount (M + m) R u) -
              ofNat (fixedShiftMargin M1 (M + m) R (u % 3 ^ M1)) / ofNat (3 ^ k))
            clear hΦ_bd hpush_main hcnt_bd; grind
          have hm1 := mul_le_mul_of_nonneg_right hdiff
            (ofNat_nonneg (oddResCountInt P (M + m)
              (natFloor (ofNat (3 ^ (M + m)) * Z_lo * inv (ofNat (2 ^ R))))
              (natFloor (ofNat (3 ^ (M + m)) * Z_hi' * inv (ofNat (2 ^ R)))) u))
          rw [EReal.add_mul] at hm1
          refine le_trans hm1 (EReal.add_le_add ?_ (le_refl _))
          have hm2 := mul_le_mul_of_nonneg_left (hcnt_bd u)
            (abs_nonneg (ofNat (fixedShiftCount (M + m) R u) -
              ofNat (fixedShiftMargin M1 (M + m) R (u % 3 ^ M1)) / ofNat (3 ^ k)))
          exact le_trans hm2 (le_of_eq_si (EReal.mul_comm _ _))
        have hm' := mul_le_mul_of_nonneg_left hsum_u (inv_nonneg hW_nn)
        conv at hm' => rhs; rw [EReal.mul_add]
        refine le_trans hm' (EReal.add_le_add ?_ (le_refl _))
        unfold syrFixedTVAt
        apply le_of_eq_si
        clear hΦ_bd hpush_main hcnt_bd hsum_u hm'
        grind
      have h1 := sumRangeR_le hpoint_R
      rw [sumRangeR_add, sumRangeR_mul_left, sumRangeR_mul_left, sumRangeR_mul_left] at h1
      exact h1
    refine le_trans hsplit_tv ?_
    have htv_mono : syrFixedTVTrunc M1 (M + m) (Rmax + 1) ≤ syrFixedTVTrunc M1 (M + m) (5 * (M + m) / 2 + 1) := by
      unfold syrFixedTVTrunc
      conv => rhs; arg 1; rw [show 5 * (M + m) / 2 + 1 = (Rmax + 1) + (5 * (M + m) / 2 - Rmax) by omega]
      conv => rhs; rw [sumRangeR_append_si]
      exact le_add_of_nonneg_right_si (sumRangeR_nonneg fun _ _ => syrFixedTVAt_nonneg _ _ _)
    -- Evaluate marginalized main term by splitting `r2 ≤ 5*M1/2` (giving `syrShortNatDens P M1`) vs `r2 > 5*M1/2` (Chernoff tail)!
    have hmain_exact : inv W * sumRangeR (Rmax + 1) (fun R => sumRangeR (3 ^ (M + m)) (fun u =>
          (ofNat (fixedShiftMargin M1 (M + m) R (u % 3 ^ M1)) / ofNat (3 ^ k)) *
            ofNat (oddResCountInt P (M + m)
              (natFloor (ofNat (3 ^ (M + m)) * Z_lo * inv (ofNat (2 ^ R))))
              (natFloor (ofNat (3 ^ (M + m)) * Z_hi' * inv (ofNat (2 ^ R)))) u))) ≤
        (1 + inv (ofNat (2 ^ m))) * sumRangeR (Rmax + 1) (fun s =>
          (inv (ofNat (2 ^ s)) * ofNat (compCount k s)) *
            syrShortNatDens P M1
              (ofNat (3 ^ k) * Z_lo * inv (ofNat (2 ^ s)))
              (ofNat (3 ^ k) * Z_hi' * inv (ofNat (2 ^ s)))) +
        ofNat 54 * (ofNat 3125 / ofNat 3456) ^ (M1 / 3) := by
      have hcol : ∀ R, sumRangeR (3 ^ (M + m)) (fun u =>
            (ofNat (fixedShiftMargin M1 (M + m) R (u % 3 ^ M1)) / ofNat (3 ^ k)) *
              ofNat (oddResCountInt P (M + m)
                (natFloor (ofNat (3 ^ (M + m)) * Z_lo * inv (ofNat (2 ^ R))))
                (natFloor (ofNat (3 ^ (M + m)) * Z_hi' * inv (ofNat (2 ^ R)))) u)) =
          inv (ofNat (3 ^ k)) * sumRangeR (3 ^ M1) (fun w =>
            ofNat (fixedShiftMargin M1 (M + m) R w) *
              ofNat (oddResCountInt P M1
                (natFloor (ofNat (3 ^ (M + m)) * Z_lo * inv (ofNat (2 ^ R))))
                (natFloor (ofNat (3 ^ (M + m)) * Z_hi' * inv (ofNat (2 ^ R)))) w)) := by
        intro R
        have hpow_eq : M + m = M1 + k := by dsimp only [k]; omega
        have h3sp : 3 ^ (M + m) = 3 ^ k * 3 ^ M1 := by rw [hpow_eq, Nat.pow_add, Nat.mul_comm]
        have h2Rp : (0 : EReal) < ofNat (2 ^ R) := ofNat_pos (pow2_pos_si R)
        have hLU_R : natFloor (ofNat (3 ^ (M + m)) * Z_lo * inv (ofNat (2 ^ R))) ≤
            natFloor (ofNat (3 ^ (M + m)) * Z_hi' * inv (ofNat (2 ^ R))) :=
          natFloor_mono (mul_nonneg (mul_nonneg (ofNat_nonneg _) hlo) (inv_nonneg (le_of_lt h2Rp)))
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (by dsimp only [Z_hi']; clear hΦ_bd hpush_main hsplit_tv htv_mono; grind) (ofNat_nonneg _))
              (inv_nonneg (le_of_lt h2Rp)))
        conv => lhs; arg 1; rw [h3sp]
        rw [sumRangeR_mul_decomp_si (3 ^ k) (3 ^ M1), ← sumRangeR_mul_left]
        apply sumRangeR_congr; intro w hw
        have hcon : sumRangeR (3 ^ k) (fun q =>
              (ofNat (fixedShiftMargin M1 (M + m) R ((w + q * 3 ^ M1) % 3 ^ M1)) / ofNat (3 ^ k)) *
                ofNat (oddResCountInt P (M + m)
                  (natFloor (ofNat (3 ^ (M + m)) * Z_lo * inv (ofNat (2 ^ R))))
                  (natFloor (ofNat (3 ^ (M + m)) * Z_hi' * inv (ofNat (2 ^ R)))) (w + q * 3 ^ M1))) =
            (ofNat (fixedShiftMargin M1 (M + m) R w) / ofNat (3 ^ k)) *
              sumRangeR (3 ^ k) (fun q =>
                ofNat (oddResCountInt P (M1 + k)
                  (natFloor (ofNat (3 ^ (M + m)) * Z_lo * inv (ofNat (2 ^ R))))
                  (natFloor (ofNat (3 ^ (M + m)) * Z_hi' * inv (ofNat (2 ^ R)))) (w + q * 3 ^ M1))) := by
          rw [← sumRangeR_mul_left]
          apply sumRangeR_congr; intro q _
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hw, hpow_eq]
        rw [hcon, sumRangeR_ofNat_si, oddResCountInt_marginal P M1 k hLU_R hw, div_eq_mul_inv]
        clear hΦ_bd hpush_main hsplit_tv htv_mono hcon hLU_R; grind
      rw [sumRangeR_congr (fun R _ => hcol R), sumRangeR_mul_left]
      have hexp : ∀ R, sumRangeR (3 ^ M1) (fun w =>
            ofNat (fixedShiftMargin M1 (M + m) R w) *
              ofNat (oddResCountInt P M1
                (natFloor (ofNat (3 ^ (M + m)) * Z_lo * inv (ofNat (2 ^ R))))
                (natFloor (ofNat (3 ^ (M + m)) * Z_hi' * inv (ofNat (2 ^ R)))) w)) =
          sumRangeR (R + 1) (fun r2 =>
            ofNat (compCount k (R - r2)) * sumRangeR (3 ^ M1) (fun w =>
              ofNat (fixedShiftCount M1 r2 w) *
                ofNat (oddResCountInt P M1
                  (natFloor (ofNat (3 ^ (M + m)) * Z_lo * inv (ofNat (2 ^ R))))
                  (natFloor (ofNat (3 ^ (M + m)) * Z_hi' * inv (ofNat (2 ^ R)))) w))) := by
        intro R
        have h1 : sumRangeR (3 ^ M1) (fun w =>
              ofNat (fixedShiftMargin M1 (M + m) R w) *
                ofNat (oddResCountInt P M1
                  (natFloor (ofNat (3 ^ (M + m)) * Z_lo * inv (ofNat (2 ^ R))))
                  (natFloor (ofNat (3 ^ (M + m)) * Z_hi' * inv (ofNat (2 ^ R)))) w)) =
            sumRangeR (3 ^ M1) (fun w => sumRangeR (R + 1) (fun r2 =>
              ofNat (compCount k (R - r2)) * (ofNat (fixedShiftCount M1 r2 w) *
                ofNat (oddResCountInt P M1
                  (natFloor (ofNat (3 ^ (M + m)) * Z_lo * inv (ofNat (2 ^ R))))
                  (natFloor (ofNat (3 ^ (M + m)) * Z_hi' * inv (ofNat (2 ^ R)))) w)))) := by
          apply sumRangeR_congr; intro w hw
          rw [fixedShiftMargin_eq_conv hM1_le R w hw, ← sumRangeR_mul_right]
          exact sumRangeR_congr fun _ _ => EReal.mul_assoc _ _ _
        rw [h1, sumRangeR_swap]
        exact sumRangeR_congr fun r2 _ => sumRangeR_mul_left _ _ _
      rw [sumRangeR_congr (fun R _ => hexp R)]
      have htri_swap : ∀ (N : Nat) (G : Nat → Nat → EReal),
          sumRangeR N (fun R => sumRangeR (R + 1) (fun r2 => G (R - r2) r2)) =
            sumRangeR N (fun s => sumRangeR (N - s) (fun r2 => G s r2)) := by
        intro N G
        induction N with
        | zero => rw [sumRangeR_zero, sumRangeR_zero]
        | succ N ih =>
          conv => lhs; rw [sumRangeR_succ, ih]
          conv => rhs; rw [sumRangeR_succ]
          conv => rhs; arg 2; rw [show N + 1 - N = 1 by omega, sumRangeR_succ, sumRangeR_zero, EReal.zero_add]
          have hrev : sumRangeR (N + 1) (fun r2 => G (N - r2) r2) =
              sumRangeR (N + 1) (fun s => G s (N - s)) := by
            have hcon : sumRangeR (N + 1) (fun r2 => G (N - r2) r2) =
                sumRangeR (N + 1) (fun r2 => G (N - r2) (N - (N - r2))) :=
              sumRangeR_congr fun r2 hr2 => by rw [show N - (N - r2) = r2 by omega]
            rw [hcon]
            exact ElemTrig.sumRangeR_bij (N + 1) (fun r2 => N - r2) (fun s => N - s) (fun s => G s (N - s))
              (fun _ _ => by omega) (fun _ _ => by omega) (fun _ h => by omega) (fun _ h => by omega)
          rw [hrev, sumRangeR_succ, Nat.sub_self, ← EReal.add_assoc, ← sumRangeR_add]
          congr 1
          apply sumRangeR_congr; intro s hs
          rw [show N + 1 - s = (N - s) + 1 by omega, sumRangeR_succ]
      let G : Nat → Nat → EReal := fun s r2 =>
        ofNat (compCount k s) * sumRangeR (3 ^ M1) (fun w =>
          ofNat (fixedShiftCount M1 r2 w) *
            ofNat (oddResCountInt P M1
              (natFloor (ofNat (3 ^ (M + m)) * Z_lo * inv (ofNat (2 ^ (s + r2)))))
              (natFloor (ofNat (3 ^ (M + m)) * Z_hi' * inv (ofNat (2 ^ (s + r2))))) w))
      have hG_match : sumRangeR (Rmax + 1) (fun R => sumRangeR (R + 1) (fun r2 =>
            ofNat (compCount k (R - r2)) * sumRangeR (3 ^ M1) (fun w =>
              ofNat (fixedShiftCount M1 r2 w) *
                ofNat (oddResCountInt P M1
                  (natFloor (ofNat (3 ^ (M + m)) * Z_lo * inv (ofNat (2 ^ R))))
                  (natFloor (ofNat (3 ^ (M + m)) * Z_hi' * inv (ofNat (2 ^ R)))) w)))) =
          sumRangeR (Rmax + 1) (fun R => sumRangeR (R + 1) (fun r2 => G (R - r2) r2)) :=
        sumRangeR_congr fun R _ => sumRangeR_congr fun r2 hr2 => by
          dsimp only [G]; rw [show R - r2 + r2 = R by omega]
      rw [hG_match, htri_swap (Rmax + 1) G, ← sumRangeR_mul_left, ← sumRangeR_mul_left]
      -- Bound each `s < Rmax + 1` by `(1 + 2^(-m)) * (2^(-s)*compCount k s) * (syrShortNatDens P M1 ... + 27*(3125/3456)^(M1/3))`!
      have hper_s : ∀ s, s < Rmax + 1 →
          inv W * (inv (ofNat (3 ^ k)) * sumRangeR (Rmax + 1 - s) (fun r2 => G s r2)) ≤
          (1 + inv (ofNat (2 ^ m))) * ((inv (ofNat (2 ^ s)) * ofNat (compCount k s)) *
            syrShortNatDens P M1
              (ofNat (3 ^ k) * Z_lo * inv (ofNat (2 ^ s)))
              (ofNat (3 ^ k) * Z_hi' * inv (ofNat (2 ^ s)))) +
          (inv (ofNat (2 ^ s)) * ofNat (compCount k s)) *
            (ofNat 54 * (ofNat 3125 / ofNat 3456) ^ (M1 / 3)) := by
        intro s hs
        dsimp only [G]
        rw [sumRangeR_mul_left]
        let Z2_lo : EReal := ofNat (3 ^ k) * Z_lo * inv (ofNat (2 ^ s))
        let Z2_hi : EReal := ofNat (3 ^ k) * Z_hi' * inv (ofNat (2 ^ s))
        let W2 : EReal := Z2_hi - Z2_lo
        have h2sp : (0 : EReal) < ofNat (2 ^ s) := ofNat_pos (pow2_pos_si s)
        have h3kp : (0 : EReal) < ofNat (3 ^ k) := ofNat_pos (pow3_pos_si k)
        have hc2s := mul_inv_cancel (ne_of_lt h2sp).symm
        have hc3k := mul_inv_cancel (ne_of_lt h3kp).symm
        have hW2_eq : W2 = ofNat (3 ^ k) * W' * inv (ofNat (2 ^ s)) := by
          dsimp only [W2, Z2_hi, Z2_lo]; rw [← hW'_eq]; clear hΦ_bd hpush_main hsplit_tv htv_mono hcol hexp htri_swap hG_match; grind
        have hW2_pos : 0 < W2 := by rw [hW2_eq]; exact mul_pos (mul_pos h3kp hW'_pos) (inv_pos h2sp)
        have hcW2 := mul_inv_cancel (ne_of_lt hW2_pos).symm
        have hinvW2 : inv W2 = ofNat (2 ^ s) * inv (ofNat (3 ^ k)) * inv W' := by
          have hmul1 : W2 * (ofNat (2 ^ s) * inv (ofNat (3 ^ k)) * inv W') = 1 := by
            rw [hW2_eq]; clear hΦ_bd hpush_main hsplit_tv htv_mono hcol hexp htri_swap hG_match; grind
          have h1 := congrArg (· * inv W2) hmul1
          clear hΦ_bd hpush_main hsplit_tv htv_mono hcol hexp htri_swap hG_match hmul1; grind
        have harg_eq : ∀ (Z : EReal) (r2 : Nat),
            ofNat (3 ^ (M + m)) * Z * inv (ofNat (2 ^ (s + r2))) =
            ofNat (3 ^ M1) * (ofNat (3 ^ k) * Z * inv (ofNat (2 ^ s))) * inv (ofNat (2 ^ r2)) := fun Z r2 => by
          have h3sp : ofNat (3 ^ (M + m)) = ofNat (3 ^ M1) * ofNat (3 ^ k) := by
            rw [← ofNat_mul, ← Nat.pow_add, show M1 + k = M + m by dsimp only [k]; omega]
          have h2r2p : (0 : EReal) < ofNat (2 ^ r2) := ofNat_pos (pow2_pos_si r2)
          have h2srp : (0 : EReal) < ofNat (2 ^ (s + r2)) := ofNat_pos (pow2_pos_si (s + r2))
          have hc2r2 := mul_inv_cancel (ne_of_lt h2r2p).symm
          have hc2sr := mul_inv_cancel (ne_of_lt h2srp).symm
          have hinv2 : inv (ofNat (2 ^ (s + r2))) = inv (ofNat (2 ^ s)) * inv (ofNat (2 ^ r2)) := by
            have hp : ofNat (2 ^ (s + r2)) = ofNat (2 ^ s) * ofNat (2 ^ r2) := by rw [Nat.pow_add, ofNat_mul]
            rw [hp] at hc2sr ⊢; clear hΦ_bd hpush_main hsplit_tv htv_mono hcol hexp htri_swap hG_match; grind
          rw [h3sp, hinv2]; clear hΦ_bd hpush_main hsplit_tv htv_mono hcol hexp htri_swap hG_match; grind
        let H_r2 : Nat → EReal := fun r2 => sumRangeR (3 ^ M1) (fun w =>
          ofNat (fixedShiftCount M1 r2 w) *
            ofNat (oddResCountInt P M1
              (natFloor (ofNat (3 ^ M1) * Z2_lo * inv (ofNat (2 ^ r2))))
              (natFloor (ofNat (3 ^ M1) * Z2_hi * inv (ofNat (2 ^ r2)))) w))
        have hH_nn : ∀ r2, 0 ≤ H_r2 r2 := fun _ =>
          sumRangeR_nonneg fun _ _ => mul_nonneg (ofNat_nonneg _) (ofNat_nonneg _)
        have hcon_H : sumRangeR (Rmax + 1 - s) (fun r2 => sumRangeR (3 ^ M1) (fun w =>
              ofNat (fixedShiftCount M1 r2 w) *
                ofNat (oddResCountInt P M1
                  (natFloor (ofNat (3 ^ (M + m)) * Z_lo * inv (ofNat (2 ^ (s + r2)))))
                  (natFloor (ofNat (3 ^ (M + m)) * Z_hi' * inv (ofNat (2 ^ (s + r2))))) w))) =
            sumRangeR (Rmax + 1 - s) H_r2 :=
          sumRangeR_congr fun r2 _ => by dsimp only [H_r2, Z2_lo, Z2_hi]; rw [harg_eq Z_lo r2, harg_eq Z_hi' r2]
        rw [hcon_H]
        -- Split `r2 < Rmax + 1 - s` into `r2 ≤ 5*M1/2` vs `r2 > 5*M1/2`!
        let RM1 := 5 * M1 / 2
        have hsplit_r2 : sumRangeR (Rmax + 1 - s) H_r2 ≤
            sumRangeR (RM1 + 1) H_r2 +
            sumRangeR (Rmax + 1 - s) (fun r2 => if RM1 < r2 then H_r2 r2 else 0) := by
          by_cases hle : Rmax + 1 - s ≤ RM1 + 1
          · have h1 : sumRangeR (Rmax + 1 - s) H_r2 ≤ sumRangeR (RM1 + 1) H_r2 := by
              conv => rhs; arg 1; rw [show RM1 + 1 = (Rmax + 1 - s) + ((RM1 + 1) - (Rmax + 1 - s)) by omega]
              rw [sumRangeR_append_si]
              exact le_add_of_nonneg_right_si (sumRangeR_nonneg fun _ _ => hH_nn _)
            exact le_trans h1 (le_add_of_nonneg_right_si (sumRangeR_nonneg fun r2 _ => by split; exact hH_nn _; exact le_refl 0))
          · conv => lhs; arg 1; rw [show Rmax + 1 - s = (RM1 + 1) + (Rmax + 1 - s - (RM1 + 1)) by omega]
            rw [sumRangeR_append_si]
            apply EReal.add_le_add (le_refl _)
            conv => rhs; arg 1; rw [show Rmax + 1 - s = (RM1 + 1) + (Rmax + 1 - s - (RM1 + 1)) by omega]
            rw [sumRangeR_append_si]
            have h0 : sumRangeR (RM1 + 1) (fun r2 => if RM1 < r2 then H_r2 r2 else 0) = 0 := by
              rw [sumRangeR_congr (g := fun _ => (0 : EReal)) (fun r2 hr2 => ite_eq_right_si (by omega)), sumRangeR_zero_fn]
            have h1 : sumRangeR (Rmax + 1 - s - (RM1 + 1)) (fun i => if RM1 < RM1 + 1 + i then H_r2 (RM1 + 1 + i) else 0) =
                sumRangeR (Rmax + 1 - s - (RM1 + 1)) (fun i => H_r2 (RM1 + 1 + i)) :=
              sumRangeR_congr fun i _ => ite_eq_left_si (by omega)
            rw [h0, EReal.zero_add, h1]; exact le_refl _
        -- Bound tail `r2 > RM1`: for EVERY `r2 < Rmax + 1 - s`, `s + r2 ≤ Rmax`, so `2^(s + r2) ≤ W'`, hence `2^r2 ≤ W2`!
        have htail_r2 : sumRangeR (Rmax + 1 - s) (fun r2 => if RM1 < r2 then H_r2 r2 else 0) ≤
            W2 * (ofNat 27 * (ofNat 3125 / ofNat 3456) ^ (M1 / 3)) := by
          have hpt_r2 : ∀ r2, r2 < Rmax + 1 - s →
              (if RM1 < r2 then H_r2 r2 else 0) ≤
              (ofNat 3 * W2) * (if RM1 < r2 then inv (ofNat (2 ^ r2)) * ofNat (compCount M1 r2) else 0) := by
            intro r2 hr2
            by_cases hgt : RM1 < r2
            · rw [ite_eq_left_si hgt, ite_eq_left_si hgt]
              have h2r2_le_W2 : ofNat (2 ^ r2) ≤ Z2_hi - Z2_lo := by
                change ofNat (2 ^ r2) ≤ W2
                rw [hW2_eq]
                have h2sr : ofNat (2 ^ (s + r2)) ≤ W' :=
                  le_trans (ofNat_le_iff.mpr (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : s + r2 ≤ 8 * (M + m))))
                    (le_trans hW_ge hW_le_W')
                have h3ge1 : (1 : EReal) ≤ ofNat (3 ^ k) := by rw [← ofNat_one]; exact ofNat_le_iff.mpr (pow3_pos_si k)
                have h1 : ofNat (2 ^ s) * ofNat (2 ^ r2) ≤ ofNat (3 ^ k) * W' := by
                  rw [← ofNat_mul, ← Nat.pow_add]
                  have h2 := mul_le_mul_of_nonneg_right h3ge1 hW'_nn; rw [EReal.one_mul] at h2
                  exact le_trans h2sr h2
                have hm1 := mul_le_mul_of_nonneg_right h1 (inv_nonneg (le_of_lt h2sp))
                have hL : ofNat (2 ^ s) * ofNat (2 ^ r2) * inv (ofNat (2 ^ s)) = ofNat (2 ^ r2) := by
                  clear hΦ_bd hpush_main hsplit_tv htv_mono hcol hexp htri_swap hG_match hsplit_r2 h1 hm1; grind
                rwa [hL] at hm1
              have hZ2lo_nn : 0 ≤ Z2_lo := mul_nonneg (mul_nonneg (ofNat_nonneg _) hlo) (inv_nonneg (le_of_lt h2sp))
              dsimp only [H_r2]
              have h1 := sumRangeR_le (n := 3 ^ M1) fun w _ =>
                mul_le_mul_of_nonneg_left (oddResCountInt_floor_le_three P M1 r2 hZ2lo_nn h2r2_le_W2 w)
                  (ofNat_nonneg (fixedShiftCount M1 r2 w))
              rw [sumRangeR_mul_right, sumRangeR_ofNat_si] at h1
              refine le_trans h1 (le_of_eq_si ?_)
              change ofNat (compCount M1 r2) * (ofNat 3 * (W2 * inv (ofNat (2 ^ r2)))) = _
              clear hΦ_bd hpush_main hsplit_tv htv_mono hcol hexp htri_swap hG_match hsplit_r2 h1; grind
            · rw [ite_eq_right_si hgt, ite_eq_right_si hgt, EReal.mul_zero]; exact le_refl 0
          refine le_trans (sumRangeR_le hpt_r2) ?_
          rw [sumRangeR_mul_left]
          -- Bound `∑_{r2 < Rmax+1-s, r2 > RM1} 2^(-r2) * compCount M1 r2 ≤ 1 - negBinBandMass M1 (5*M1/3) RM1 ≤ 9*(3125/3456)^(M1/3)`!
          have htail_prob : sumRangeR (Rmax + 1 - s) (fun r2 => if RM1 < r2 then inv (ofNat (2 ^ r2)) * ofNat (compCount M1 r2) else 0) ≤
              ofNat 9 * (ofNat 3125 / ofNat 3456) ^ (M1 / 3) := by
            let Ntot := max (Rmax + 1 - s) (RM1 + 1)
            have hband_le : negBinBandMass M1 (5 * M1 / 3) RM1 ≤
                sumRangeR (RM1 + 1) (fun r2 => inv (ofNat (2 ^ r2)) * ofNat (compCount M1 r2)) := by
              unfold negBinBandMass
              have hsp : RM1 + 1 = (5 * M1 / 3 + 1) + (RM1 - 5 * M1 / 3) := by dsimp only [RM1]; omega
              conv => rhs; arg 1; rw [hsp]
              rw [sumRangeR_append_si]
              have hcon : sumRangeR (RM1 - 5 * M1 / 3) (fun i => negBinWeight M1 (5 * M1 / 3 + 1 + i)) =
                  sumRangeR (RM1 - 5 * M1 / 3) (fun i => inv (ofNat (2 ^ (5 * M1 / 3 + 1 + i))) * ofNat (compCount M1 (5 * M1 / 3 + 1 + i))) :=
                sumRangeR_congr fun i _ => by
                  have hge : M1 ≤ 5 * M1 / 3 + 1 + i := by omega
                  unfold negBinWeight; rw [ite_eq_left_si hge, compCount_eq_binom hM1 (by omega), EReal.mul_comm]
              rw [hcon]
              have hnn := sumRangeR_nonneg (n := 5 * M1 / 3 + 1)
                (f := fun r => inv (ofNat (2 ^ r)) * ofNat (compCount M1 r))
                (fun _ _ => mul_nonneg (inv_nonneg (ofNat_nonneg _)) (ofNat_nonneg _))
              clear hΦ_bd hpush_main hsplit_tv htv_mono hcol hexp htri_swap hG_match hsplit_r2; grind
            have hle_N : sumRangeR (Rmax + 1 - s) (fun r2 => if RM1 < r2 then inv (ofNat (2 ^ r2)) * ofNat (compCount M1 r2) else 0) ≤
                sumRangeR (Ntot - (RM1 + 1)) (fun i => inv (ofNat (2 ^ (RM1 + 1 + i))) * ofNat (compCount M1 (RM1 + 1 + i))) := by
              have h1 : sumRangeR (Rmax + 1 - s) (fun r2 => if RM1 < r2 then inv (ofNat (2 ^ r2)) * ofNat (compCount M1 r2) else 0) ≤
                  sumRangeR Ntot (fun r2 => if RM1 < r2 then inv (ofNat (2 ^ r2)) * ofNat (compCount M1 r2) else 0) := by
                conv => rhs; arg 1; rw [show Ntot = (Rmax + 1 - s) + (Ntot - (Rmax + 1 - s)) by have := Nat.le_max_left (Rmax + 1 - s) (RM1 + 1); omega]
                rw [sumRangeR_append_si]
                exact le_add_of_nonneg_right_si (sumRangeR_nonneg fun _ _ => by split; exact mul_nonneg (inv_nonneg (ofNat_nonneg _)) (ofNat_nonneg _); exact le_refl 0)
              refine le_trans h1 ?_
              conv => lhs; arg 1; rw [show Ntot = (RM1 + 1) + (Ntot - (RM1 + 1)) by have := Nat.le_max_right (Rmax + 1 - s) (RM1 + 1); omega]
              rw [sumRangeR_append_si]
              have h0 : sumRangeR (RM1 + 1) (fun r2 => if RM1 < r2 then inv (ofNat (2 ^ r2)) * ofNat (compCount M1 r2) else 0) = 0 := by
                rw [sumRangeR_congr (g := fun _ => (0 : EReal)) (fun r2 hr2 => ite_eq_right_si (by omega)), sumRangeR_zero_fn]
              have h2 : sumRangeR (Ntot - (RM1 + 1)) (fun i => if RM1 < RM1 + 1 + i then inv (ofNat (2 ^ (RM1 + 1 + i))) * ofNat (compCount M1 (RM1 + 1 + i)) else 0) =
                  sumRangeR (Ntot - (RM1 + 1)) (fun i => inv (ofNat (2 ^ (RM1 + 1 + i))) * ofNat (compCount M1 (RM1 + 1 + i))) :=
                sumRangeR_congr fun i _ => ite_eq_left_si (by omega)
              rw [h0, EReal.zero_add, h2]; exact le_refl _
            have htot := compCount_prob_sum_le_one M1 Ntot
            conv at htot => lhs; arg 1; rw [show Ntot = (RM1 + 1) + (Ntot - (RM1 + 1)) by have := Nat.le_max_right (Rmax + 1 - s) (RM1 + 1); omega]
            rw [sumRangeR_append_si] at htot
            have hadd := le_trans (EReal.add_le_add hband_le hle_N) htot
            have hsub : sumRangeR (Rmax + 1 - s) (fun r2 => if RM1 < r2 then inv (ofNat (2 ^ r2)) * ofNat (compCount M1 r2) else 0) ≤
                1 - negBinBandMass M1 (5 * M1 / 3) RM1 := by
              clear hΦ_bd hpush_main hsplit_tv htv_mono hcol hexp htri_swap hG_match hsplit_r2 hband_le hle_N htot; grind
            exact le_trans hsub (one_sub_negBinBandMass_le hM1)
          have hm1 := mul_le_mul_of_nonneg_left htail_prob (mul_nonneg (ofNat_nonneg 3) (le_of_lt hW2_pos))
          have h27 : (ofNat 27 : EReal) = ofNat 3 * ofNat 9 := by rw [← ofNat_mul]
          have hR : ofNat 3 * W2 * (ofNat 9 * (ofNat 3125 / ofNat 3456) ^ (M1 / 3)) =
              W2 * (ofNat 27 * (ofNat 3125 / ofNat 3456) ^ (M1 / 3)) := by
            rw [h27]; clear hΦ_bd hpush_main hsplit_tv htv_mono hcol hexp htri_swap hG_match hsplit_r2 htail_prob hm1; grind
          rwa [hR] at hm1
        -- Multiply `hsplit_r2` + `htail_r2` by `inv W * inv (3^k) * compCount k s`!
        have hcomb := le_trans hsplit_r2 (EReal.add_le_add (le_refl _) htail_r2)
        have hcoef_nn : 0 ≤ inv W * (inv (ofNat (3 ^ k)) * ofNat (compCount k s)) :=
          mul_nonneg (inv_nonneg hW_nn) (mul_nonneg (inv_nonneg (ofNat_nonneg _)) (ofNat_nonneg _))
        have hmul := mul_le_mul_of_nonneg_left hcomb hcoef_nn
        have hL_rew : inv W * (inv (ofNat (3 ^ k)) * (ofNat (compCount k s) * sumRangeR (Rmax + 1 - s) H_r2)) =
            inv W * (inv (ofNat (3 ^ k)) * ofNat (compCount k s)) * sumRangeR (Rmax + 1 - s) H_r2 := by
          clear hΦ_bd hpush_main hsplit_tv htv_mono hcol hexp htri_swap hG_match hsplit_r2 htail_r2 hcomb hmul; grind
        rw [hL_rew]
        refine le_trans hmul ?_
        rw [EReal.mul_add]
        have h1m_W : (1 + inv (ofNat (2 ^ m))) * inv W' = inv W := by
          have h1 : W' * inv W' = 1 := hcW'
          dsimp only [W'] at h1
          have h2 := congrArg (· * inv W) h1
          clear hΦ_bd hpush_main hsplit_tv htv_mono hcol hexp htri_swap hG_match hsplit_r2 htail_r2 hcomb hmul h1; grind
        refine EReal.add_le_add ?_ ?_
        · -- Main term = `(1 + 2^(-m)) * (2^(-s) * compCount k s) * syrShortNatDens P M1 Z2_lo Z2_hi`!
          apply le_of_eq_si
          unfold syrShortNatDens
          change inv W * (inv (ofNat (3 ^ k)) * ofNat (compCount k s)) * sumRangeR (RM1 + 1) H_r2 =
            (1 + inv (ofNat (2 ^ m))) * (inv (ofNat (2 ^ s)) * ofNat (compCount k s) * (inv W2 * sumRangeR (RM1 + 1) H_r2))
          rw [hinvW2, ← h1m_W]
          clear hΦ_bd hpush_main hsplit_tv htv_mono hcol hexp htri_swap hG_match hsplit_r2 htail_r2 hcomb hmul; grind
        · -- Tail term ≤ `(2^(-s) * compCount k s) * (54 * (3125/3456)^(M1/3))`!
          have hT_eq : inv W * (inv (ofNat (3 ^ k)) * ofNat (compCount k s)) *
                (W2 * (ofNat 27 * (ofNat 3125 / ofNat 3456) ^ (M1 / 3))) =
              (1 + inv (ofNat (2 ^ m))) * ((inv (ofNat (2 ^ s)) * ofNat (compCount k s)) *
                (ofNat 27 * (ofNat 3125 / ofNat 3456) ^ (M1 / 3))) := by
            rw [hW2_eq]; dsimp only [W']
            clear hΦ_bd hpush_main hsplit_tv htv_mono hcol hexp htri_swap hG_match hsplit_r2 htail_r2 hcomb hmul; grind
          rw [hT_eq]
          have hm1 := mul_le_mul_of_nonneg_right h1m_le2
            (mul_nonneg (mul_nonneg (inv_nonneg (ofNat_nonneg (2 ^ s))) (ofNat_nonneg (compCount k s)))
              (mul_nonneg (ofNat_nonneg 27) (pow_nonneg_si (div_nonneg (ofNat_nonneg 3125) (ofNat_nonneg 3456)) (M1 / 3))))
          have h54 : (ofNat 54 : EReal) = ofNat 2 * ofNat 27 := by rw [← ofNat_mul]
          refine le_trans hm1 (le_of_eq_si ?_)
          rw [h54]; clear hΦ_bd hpush_main hsplit_tv htv_mono hcol hexp htri_swap hG_match hsplit_r2 htail_r2 hcomb hmul hT_eq hm1; grind
      refine le_trans (sumRangeR_le hper_s) ?_
      rw [sumRangeR_add, sumRangeR_mul_left, sumRangeR_mul_right]
      apply EReal.add_le_add (le_refl _)
      have hm1 := mul_le_mul_of_nonneg_right (compCount_prob_sum_le_one k (Rmax + 1))
        (mul_nonneg (ofNat_nonneg 54) (pow_nonneg_si (div_nonneg (ofNat_nonneg 3125) (ofNat_nonneg 3456)) (M1 / 3)))
      rwa [EReal.one_mul] at hm1
    -- Split the `s < Rmax + 1` convex combination into good band `5*k/3 < s ≤ 5*k/2` (≤ Φ) vs outside band (≤ 3)!
    have hsplit_s : (1 + inv (ofNat (2 ^ m))) * sumRangeR (Rmax + 1) (fun s =>
          (inv (ofNat (2 ^ s)) * ofNat (compCount k s)) *
            syrShortNatDens P M1
              (ofNat (3 ^ k) * Z_lo * inv (ofNat (2 ^ s)))
              (ofNat (3 ^ k) * Z_hi' * inv (ofNat (2 ^ s)))) ≤
        (1 + inv (ofNat (2 ^ m))) * Φ + ofNat 54 * (ofNat 3125 / ofNat 3456) ^ (k / 3) := by
      have hpt_s : ∀ s, s < Rmax + 1 →
          (inv (ofNat (2 ^ s)) * ofNat (compCount k s)) *
            syrShortNatDens P M1
              (ofNat (3 ^ k) * Z_lo * inv (ofNat (2 ^ s)))
              (ofNat (3 ^ k) * Z_hi' * inv (ofNat (2 ^ s))) ≤
          (inv (ofNat (2 ^ s)) * ofNat (compCount k s)) * Φ +
          (if 5 * k / 3 < s ∧ s ≤ 5 * k / 2 then 0
           else ofNat 3 * (inv (ofNat (2 ^ s)) * ofNat (compCount k s))) := by
        intro s hs
        by_cases hband : 5 * k / 3 < s ∧ s ≤ 5 * k / 2
        · rw [ite_eq_left_si hband, EReal.add_zero]
          exact mul_le_mul_of_nonneg_left (hΦ_bd s hband.1 hband.2)
            (mul_nonneg (inv_nonneg (ofNat_nonneg _)) (ofNat_nonneg _))
        · rw [ite_eq_right_si hband]
          have h2sp : (0 : EReal) < ofNat (2 ^ s) := ofNat_pos (pow2_pos_si s)
          have hc2s := mul_inv_cancel (ne_of_lt h2sp).symm
          have hZ2_lo_nn : 0 ≤ ofNat (3 ^ k) * Z_lo * inv (ofNat (2 ^ s)) :=
            mul_nonneg (mul_nonneg (ofNat_nonneg _) hlo) (inv_nonneg (le_of_lt h2sp))
          have hW2_ge : ofNat (2 ^ (5 * M1 / 2)) ≤
              ofNat (3 ^ k) * Z_hi' * inv (ofNat (2 ^ s)) - ofNat (3 ^ k) * Z_lo * inv (ofNat (2 ^ s)) := by
            have hdiff_eq : ofNat (3 ^ k) * Z_hi' * inv (ofNat (2 ^ s)) - ofNat (3 ^ k) * Z_lo * inv (ofNat (2 ^ s)) =
                ofNat (3 ^ k) * W' * inv (ofNat (2 ^ s)) := by
              rw [← hW'_eq]; clear hΦ_bd hpush_main hsplit_tv htv_mono hmain_exact; grind
            rw [hdiff_eq]
            have hpow : 2 ^ (5 * M1 / 2 + s) ≤ 2 ^ (8 * (M + m)) :=
              Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by dsimp only [Rmax, R0, R1] at *; omega)
            have h3ge1 : (1 : EReal) ≤ ofNat (3 ^ k) := by rw [← ofNat_one]; exact ofNat_le_iff.mpr (pow3_pos_si k)
            have h1 : ofNat (2 ^ (5 * M1 / 2)) * ofNat (2 ^ s) ≤ ofNat (3 ^ k) * W' := by
              rw [← ofNat_mul, ← Nat.pow_add]
              have h2 := mul_le_mul_of_nonneg_right h3ge1 hW'_nn; rw [EReal.one_mul] at h2
              exact le_trans (le_trans (ofNat_le_iff.mpr hpow) (le_trans hW_ge hW_le_W')) h2
            have hm1 := mul_le_mul_of_nonneg_right h1 (inv_nonneg (le_of_lt h2sp))
            have hL : ofNat (2 ^ (5 * M1 / 2)) * ofNat (2 ^ s) * inv (ofNat (2 ^ s)) = ofNat (2 ^ (5 * M1 / 2)) := by
              rw [EReal.mul_assoc, hc2s, EReal.mul_one]
            rwa [hL] at hm1
          have h3 := syrShortNatDens_le_three P M1 hZ2_lo_nn hW2_ge
          have hm1 := mul_le_mul_of_nonneg_left h3
            (mul_nonneg (inv_nonneg (ofNat_nonneg (2 ^ s))) (ofNat_nonneg (compCount k s)))
          have hnn1 : 0 ≤ (inv (ofNat (2 ^ s)) * ofNat (compCount k s)) * Φ :=
            mul_nonneg (mul_nonneg (inv_nonneg (ofNat_nonneg (2 ^ s))) (ofNat_nonneg (compCount k s))) hΦ_nn
          have hcomm : (inv (ofNat (2 ^ s)) * ofNat (compCount k s)) * ofNat 3 =
              ofNat 3 * (inv (ofNat (2 ^ s)) * ofNat (compCount k s)) := EReal.mul_comm _ _
          rw [hcomm] at hm1
          have h2 := EReal.add_le_add hnn1 hm1
          rwa [EReal.zero_add] at h2
      refine le_trans (mul_le_mul_of_nonneg_left (sumRangeR_le hpt_s) (le_trans (le_of_lt zero_lt_one) h1m_ge1)) ?_
      rw [sumRangeR_add, EReal.mul_add]
      refine EReal.add_le_add ?_ ?_
      · rw [sumRangeR_mul_right]
        exact mul_le_mul_of_nonneg_left
          (by have := mul_le_mul_of_nonneg_right (compCount_prob_sum_le_one k (Rmax + 1)) hΦ_nn; rwa [EReal.one_mul] at this)
          (le_trans (le_of_lt zero_lt_one) h1m_ge1)
      · -- Tail outside `5*k/3 < s ≤ 5*k/2`: `≤ 2 * 3 * (1 - negBinBandMass k (5*k/3) (5*k/2)) ≤ 54 * (3125/3456)^(k/3)`!
        have hpull : sumRangeR (Rmax + 1) (fun s =>
              if 5 * k / 3 < s ∧ s ≤ 5 * k / 2 then 0
              else ofNat 3 * (inv (ofNat (2 ^ s)) * ofNat (compCount k s))) =
            ofNat 3 * sumRangeR (Rmax + 1) (fun s =>
              if 5 * k / 3 < s ∧ s ≤ 5 * k / 2 then 0
              else inv (ofNat (2 ^ s)) * ofNat (compCount k s)) := by
          rw [← sumRangeR_mul_left]
          exact sumRangeR_congr fun _ _ => by split <;> simp [EReal.mul_zero]
        rw [hpull]
        have hout_le : sumRangeR (Rmax + 1) (fun s =>
              if 5 * k / 3 < s ∧ s ≤ 5 * k / 2 then 0
              else inv (ofNat (2 ^ s)) * ofNat (compCount k s)) ≤
            ofNat 9 * (ofNat 3125 / ofNat 3456) ^ (k / 3) := by
          let Ntot := max (Rmax + 1) (5 * k / 2 + 1)
          have hle_N : sumRangeR (Rmax + 1) (fun s =>
                if 5 * k / 3 < s ∧ s ≤ 5 * k / 2 then 0
                else inv (ofNat (2 ^ s)) * ofNat (compCount k s)) ≤
              sumRangeR Ntot (fun s =>
                if 5 * k / 3 < s ∧ s ≤ 5 * k / 2 then 0
                else inv (ofNat (2 ^ s)) * ofNat (compCount k s)) := by
            conv => rhs; arg 1; rw [show Ntot = (Rmax + 1) + (Ntot - (Rmax + 1)) by have := Nat.le_max_left (Rmax + 1) (5 * k / 2 + 1); omega]
            conv => rhs; rw [sumRangeR_append_si]
            exact le_add_of_nonneg_right_si (sumRangeR_nonneg fun _ _ => by split; exact le_refl 0; exact mul_nonneg (inv_nonneg (ofNat_nonneg _)) (ofNat_nonneg _))
          have hband_eq : sumRangeR Ntot (fun s =>
                if 5 * k / 3 < s ∧ s ≤ 5 * k / 2 then inv (ofNat (2 ^ s)) * ofNat (compCount k s) else 0) =
              negBinBandMass k (5 * k / 3) (5 * k / 2) := by
            have hsp1 : Ntot = (5 * k / 2 + 1) + (Ntot - (5 * k / 2 + 1)) := by
              have := Nat.le_max_right (Rmax + 1) (5 * k / 2 + 1); omega
            conv => lhs; arg 1; rw [hsp1]
            rw [sumRangeR_append_si]
            have hhi0 : sumRangeR (Ntot - (5 * k / 2 + 1)) (fun i =>
                  if 5 * k / 3 < 5 * k / 2 + 1 + i ∧ 5 * k / 2 + 1 + i ≤ 5 * k / 2
                  then inv (ofNat (2 ^ (5 * k / 2 + 1 + i))) * ofNat (compCount k (5 * k / 2 + 1 + i)) else 0) = 0 := by
              rw [sumRangeR_congr (g := fun _ => (0 : EReal)) (fun i _ => ite_eq_right_si (by omega)), sumRangeR_zero_fn]
            rw [hhi0, EReal.add_zero]
            have hsp2 : 5 * k / 2 + 1 = (5 * k / 3 + 1) + (5 * k / 2 - 5 * k / 3) := by omega
            conv => lhs; arg 1; rw [hsp2]
            rw [sumRangeR_append_si]
            have hlo0 : sumRangeR (5 * k / 3 + 1) (fun s =>
                  if 5 * k / 3 < s ∧ s ≤ 5 * k / 2 then inv (ofNat (2 ^ s)) * ofNat (compCount k s) else 0) = 0 := by
              rw [sumRangeR_congr (g := fun _ => (0 : EReal)) (fun s hs => ite_eq_right_si (by omega)), sumRangeR_zero_fn]
            rw [hlo0, EReal.zero_add]
            unfold negBinBandMass
            apply sumRangeR_congr; intro i hi
            rw [ite_eq_left_si (by omega)]
            have hge : k ≤ 5 * k / 3 + 1 + i := by omega
            unfold negBinWeight; rw [ite_eq_left_si hge, compCount_eq_binom hk1 (by omega), EReal.mul_comm]
          have hadd_tot : sumRangeR Ntot (fun s =>
                if 5 * k / 3 < s ∧ s ≤ 5 * k / 2 then 0 else inv (ofNat (2 ^ s)) * ofNat (compCount k s)) +
              negBinBandMass k (5 * k / 3) (5 * k / 2) ≤ 1 := by
            rw [← hband_eq, ← sumRangeR_add]
            have hcon : sumRangeR Ntot (fun s =>
                  (if 5 * k / 3 < s ∧ s ≤ 5 * k / 2 then 0 else inv (ofNat (2 ^ s)) * ofNat (compCount k s)) +
                  (if 5 * k / 3 < s ∧ s ≤ 5 * k / 2 then inv (ofNat (2 ^ s)) * ofNat (compCount k s) else 0)) =
                sumRangeR Ntot (fun s => inv (ofNat (2 ^ s)) * ofNat (compCount k s)) :=
              sumRangeR_congr fun s _ => by
                by_cases hb : 5 * k / 3 < s ∧ s ≤ 5 * k / 2
                · rw [ite_eq_left_si hb, ite_eq_left_si hb, EReal.zero_add]
                · rw [ite_eq_right_si hb, ite_eq_right_si hb, EReal.add_zero]
            rw [hcon]; exact compCount_prob_sum_le_one k Ntot
          have hsub : sumRangeR (Rmax + 1) (fun s =>
                if 5 * k / 3 < s ∧ s ≤ 5 * k / 2 then 0 else inv (ofNat (2 ^ s)) * ofNat (compCount k s)) ≤
              1 - negBinBandMass k (5 * k / 3) (5 * k / 2) := by
            clear hΦ_bd hpush_main hsplit_tv htv_mono hmain_exact hband_eq; grind
          exact le_trans hsub (one_sub_negBinBandMass_le hk1)
        have h1 := mul_le_mul h1m_le2 (mul_le_mul_of_nonneg_left hout_le (ofNat_nonneg 3))
          (mul_nonneg (ofNat_nonneg 3) (sumRangeR_nonneg fun _ _ => by split; exact le_refl 0; exact mul_nonneg (inv_nonneg (ofNat_nonneg _)) (ofNat_nonneg _)))
          (ofNat_nonneg 2)
        have h54 : (ofNat 54 : EReal) = ofNat 2 * (ofNat 3 * ofNat 9) := by rw [← ofNat_mul, ← ofNat_mul]
        refine le_trans h1 (le_of_eq_si ?_)
        rw [h54]; clear hΦ_bd hpush_main hsplit_tv htv_mono hmain_exact hout_le h1; grind
    -- Assemble Step 2:
    have htv_mul := mul_le_mul_of_nonneg_left htv_mono (ofNat_nonneg 6)
    have hcomb := le_trans (EReal.add_le_add htv_mul hmain_exact)
      (EReal.add_le_add (le_refl _) (EReal.add_le_add hsplit_s (le_refl _)))
    refine le_trans hcomb (le_of_eq_si ?_)
    clear hΦ_bd hpush_main hsplit_tv htv_mono hmain_exact hsplit_s htv_mul hcomb
    grind
  -- Combine Step 1 + Step 2!
  have htot := le_trans hpush_main (EReal.add_le_add (le_refl _) hstep_C)
  refine le_trans htot (le_of_eq_si ?_)
  clear hΦ_bd hpush_main hstep_C htot
  grind

end Part2

/-! ### Part 3: Aspect-Ratio-Preserving `2^(2^j)` Short-Interval Descent Ladder -/

section Part3

private theorem pow27_32_mul32_le_si : 27 ^ 32 * 32 ≤ 32 ^ 32 := by decide

/-- Good-band contraction factor: for `k ≥ 32`, `m ≥ 1`, and `5*k/3 < s`:
    `(1 + 2^(-m)) * 3^k / 2^s ≤ 2^(-(k / 32))`! -/
private theorem good_band_scale_upper_si {k m s : Nat} (hk : 32 ≤ k) (_hm : 1 ≤ m) (hs : 5 * k / 3 < s) :
    ofNat (3 ^ k) * (1 + inv (ofNat (2 ^ m))) * inv (ofNat (2 ^ s)) ≤ inv (ofNat (2 ^ (k / 32))) := by
  have h1m_le2 : 1 + inv (ofNat (2 ^ m)) ≤ ofNat 2 := by
    have hi : inv (ofNat (2 ^ m)) ≤ 1 := by
      have h1 := inv_le_inv zero_lt_one (by rw [← ofNat_one]; exact ofNat_le_iff.mpr (pow2_pos_si m))
      have hi1 : inv (1 : EReal) = 1 := by have := mul_inv_cancel (ne_of_lt zero_lt_one).symm; rwa [EReal.one_mul] at this
      rwa [hi1] at h1
    have h2e : (ofNat 2 : EReal) = 1 + 1 := by rw [← ofNat_one, ← ofNat_add]
    rw [h2e]; grind
  have hnat : 2 * 3 ^ k * 2 ^ (k / 32) ≤ 2 ^ s := by
    have h3s : 5 * k + 1 ≤ 3 * s := by omega
    have hcub : (2 * 3 ^ k * 2 ^ (k / 32)) ^ 3 ≤ (2 ^ s) ^ 3 := by
      have hL : (2 * 3 ^ k * 2 ^ (k / 32)) ^ 3 = 2 * (4 * 27 ^ k * 8 ^ (k / 32)) := by
        rw [Nat.mul_pow, Nat.mul_pow,
            show (3 ^ k) ^ 3 = 27 ^ k by rw [← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul],
            show (2 ^ (k / 32)) ^ 3 = 8 ^ (k / 32) by rw [← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]]
        change 8 * 27 ^ k * 8 ^ (k / 32) = 2 * (4 * 27 ^ k * 8 ^ (k / 32))
        rw [show (8 : Nat) = 2 * 4 by decide]; ac_rfl
      have hR : 2 * 32 ^ k ≤ (2 ^ s) ^ 3 := by
        rw [← Nat.pow_mul, show 32 ^ k = 2 ^ (5 * k) by rw [show (32 : Nat) = 2 ^ 5 by decide, ← Nat.pow_mul],
            Nat.mul_comm 2, ← Nat.pow_succ]
        exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
      rw [hL]
      refine Nat.le_trans (Nat.mul_le_mul_left 2 ?_) hR
      let q := k / 32
      let r := k % 32
      have hq1 : 1 ≤ q := by dsimp only [q]; omega
      have hkr : k = 32 * q + r := by have := Nat.div_add_mod k 32; dsimp only [q, r]; omega
      have hq_def : k / 32 = q := rfl
      have h4le : 4 * 8 ^ q ≤ 32 ^ q := by
        have h4q : 4 ≤ 4 ^ q := by
          calc 4 = 4 ^ 1 := (Nat.pow_one 4).symm
            _ ≤ 4 ^ q := Nat.pow_le_pow_right (by decide : 1 ≤ 4) hq1
        have h32 : 32 ^ q = 4 ^ q * 8 ^ q := by rw [show (32 : Nat) = 4 * 8 by decide, Nat.mul_pow]
        rw [h32]; exact Nat.mul_le_mul_right _ h4q
      have hmain : 27 ^ (32 * q) * 32 ^ q ≤ 32 ^ (32 * q) := by
        rw [Nat.pow_mul 27 32 q, Nat.pow_mul 32 32 q, ← Nat.mul_pow]
        exact Nat.pow_le_pow_left pow27_32_mul32_le_si q
      have hrle : 27 ^ r ≤ 32 ^ r := Nat.pow_le_pow_left (by decide) r
      rw [hq_def]
      conv => lhs; arg 1; arg 2; rw [hkr, Nat.pow_add]
      conv => rhs; rw [hkr, Nat.pow_add]
      calc 4 * (27 ^ (32 * q) * 27 ^ r) * 8 ^ q
          = (27 ^ (32 * q) * (4 * 8 ^ q)) * 27 ^ r := by ac_rfl
        _ ≤ (27 ^ (32 * q) * 32 ^ q) * 32 ^ r :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ h4le) hrle
        _ ≤ 32 ^ (32 * q) * 32 ^ r := Nat.mul_le_mul_right _ hmain
    exact Classical.byContradiction fun hgt => by
      have hlt : 2 ^ s < 2 * 3 ^ k * 2 ^ (k / 32) := by omega
      have hpos : 0 < 2 * 3 ^ k * 2 ^ (k / 32) :=
        Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) (pow3_pos_si k)) (pow2_pos_si (k / 32))
      have h1 : (2 ^ s) ^ 3 < (2 * 3 ^ k * 2 ^ (k / 32)) ^ 3 := by
        have ha := Nat.mul_lt_mul_of_pos_right hlt (pow2_pos_si s)
        have hb := Nat.mul_lt_mul_of_pos_left hlt hpos
        have hc := Nat.mul_lt_mul_of_pos_right (Nat.lt_trans ha hb) (pow2_pos_si s)
        have hd := Nat.mul_lt_mul_of_pos_left hlt (Nat.mul_pos hpos hpos)
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul] at hcub ⊢
        omega
      omega
  have h1 : ofNat (3 ^ k) * (1 + inv (ofNat (2 ^ m))) * inv (ofNat (2 ^ s)) ≤
      ofNat (2 * 3 ^ k) * inv (ofNat (2 ^ s)) := by
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1m_le2 (ofNat_nonneg (3 ^ k)))
      (inv_nonneg (ofNat_nonneg (2 ^ s)))
    rw [ofNat_mul, EReal.mul_comm (ofNat 2)]; exact hmul
  refine le_trans h1 ?_
  have h2sp : (0 : EReal) < ofNat (2 ^ s) := ofNat_pos (pow2_pos_si s)
  have h2kp : (0 : EReal) < ofNat (2 ^ (k / 32)) := ofNat_pos (pow2_pos_si (k / 32))
  have hc2s := mul_inv_cancel (ne_of_lt h2sp).symm
  have hc2k := mul_inv_cancel (ne_of_lt h2kp).symm
  have hR := ofNat_le_iff.mpr hnat
  rw [ofNat_mul (2 * 3 ^ k)] at hR
  have hm' := mul_le_mul_of_nonneg_right hR (mul_nonneg (inv_nonneg (le_of_lt h2sp)) (inv_nonneg (le_of_lt h2kp)))
  have hL : ofNat (2 * 3 ^ k) * ofNat (2 ^ (k / 32)) * (inv (ofNat (2 ^ s)) * inv (ofNat (2 ^ (k / 32)))) =
      ofNat (2 * 3 ^ k) * inv (ofNat (2 ^ s)) := by grind
  have hRt : ofNat (2 ^ s) * (inv (ofNat (2 ^ s)) * inv (ofNat (2 ^ (k / 32)))) = inv (ofNat (2 ^ (k / 32))) := by grind
  rwa [hL, hRt] at hm'

/-- Good-band lower scale bound: for `s ≤ 5 * k / 2`, `2^(-k) ≤ (1 + 2^(-m)) * 3^k / 2^s`! -/
private theorem good_band_scale_lower_si {k m s : Nat} (hs : s ≤ 5 * k / 2) :
    inv (ofNat (2 ^ k)) ≤ ofNat (3 ^ k) * (1 + inv (ofNat (2 ^ m))) * inv (ofNat (2 ^ s)) := by
  have hnat : 2 ^ s ≤ 2 ^ k * 3 ^ k := by
    have hsq : (2 ^ s) ^ 2 ≤ (2 ^ k * 3 ^ k) ^ 2 := by
      rw [← Nat.pow_mul, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
      have h1 : 2 ^ (s * 2) ≤ 2 ^ (5 * k) := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
      have h2 : 2 ^ (5 * k) = 32 ^ k := by rw [show (32 : Nat) = 2 ^ 5 by decide, ← Nat.pow_mul]
      have h3 : 2 ^ (k * 2) * 3 ^ (k * 2) = 36 ^ k := by
        rw [Nat.mul_comm k 2, Nat.pow_mul, Nat.pow_mul, ← Nat.mul_pow]
      rw [h2] at h1; rw [h3]
      exact Nat.le_trans h1 (Nat.pow_le_pow_left (by decide : 32 ≤ 36) k)
    exact Classical.byContradiction fun hgt => by
      have hlt : 2 ^ k * 3 ^ k < 2 ^ s := by omega
      have h1 := Nat.mul_lt_mul_of_pos_right hlt (Nat.mul_pos (pow2_pos_si k) (pow3_pos_si k))
      have h2 := Nat.mul_lt_mul_of_pos_left hlt (pow2_pos_si s)
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul] at hsq
      omega
  have h1m_ge1 : (1 : EReal) ≤ 1 + inv (ofNat (2 ^ m)) := le_add_of_nonneg_right_si (inv_nonneg (ofNat_nonneg _))
  have h2sp : (0 : EReal) < ofNat (2 ^ s) := ofNat_pos (pow2_pos_si s)
  have h2kp : (0 : EReal) < ofNat (2 ^ k) := ofNat_pos (pow2_pos_si k)
  have hc2s := mul_inv_cancel (ne_of_lt h2sp).symm
  have hc2k := mul_inv_cancel (ne_of_lt h2kp).symm
  have hR := ofNat_le_iff.mpr hnat
  rw [ofNat_mul] at hR
  have hm' := mul_le_mul_of_nonneg_right hR (mul_nonneg (inv_nonneg (le_of_lt h2sp)) (inv_nonneg (le_of_lt h2kp)))
  have hL : ofNat (2 ^ s) * (inv (ofNat (2 ^ s)) * inv (ofNat (2 ^ k))) = inv (ofNat (2 ^ k)) := by grind
  have hRt : ofNat (2 ^ k) * ofNat (3 ^ k) * (inv (ofNat (2 ^ s)) * inv (ofNat (2 ^ k))) =
      ofNat (3 ^ k) * inv (ofNat (2 ^ s)) := by grind
  rw [hL, hRt] at hm'
  refine le_trans hm' ?_
  have h1 := mul_le_mul_of_nonneg_left h1m_ge1 (ofNat_nonneg (3 ^ k))
  rw [EReal.mul_one] at h1
  exact mul_le_mul_of_nonneg_right h1 (inv_nonneg (le_of_lt h2sp))

/-- **EXACT ASPECT-RATIO PRESERVATION (`short_aspect_preserved`)**:
    If `0 ≤ Z_lo ≤ Z_hi`, `1 ≤ ρ`, and `Z_hi ≤ ρ * (Z_hi - Z_lo)`, then pushing `Z_hi ↦ Z_hi + 2^(-m) * (Z_hi - Z_lo)`
    and scaling both endpoints by `3^k / 2^s` **PRESERVES** `Z2_hi ≤ ρ * (Z2_hi - Z2_lo)`! -/
theorem short_aspect_preserved {Z_lo Z_hi ρ : EReal} (hW : 0 ≤ Z_hi - Z_lo) (hρ : 1 ≤ ρ)
    (hasp : Z_hi ≤ ρ * (Z_hi - Z_lo)) (m k s : Nat) :
    let W := Z_hi - Z_lo
    let Z_hi' := Z_hi + inv (ofNat (2 ^ m)) * W
    ofNat (3 ^ k) * Z_hi' * inv (ofNat (2 ^ s)) ≤
      ρ * (ofNat (3 ^ k) * Z_hi' * inv (ofNat (2 ^ s)) - ofNat (3 ^ k) * Z_lo * inv (ofNat (2 ^ s))) := by
  dsimp only
  let W := Z_hi - Z_lo
  have h1 : inv (ofNat (2 ^ m)) * W ≤ ρ * (inv (ofNat (2 ^ m)) * W) := by
    have hm := mul_le_mul_of_nonneg_right hρ (mul_nonneg (inv_nonneg (ofNat_nonneg (2 ^ m))) hW)
    rwa [EReal.one_mul] at hm
  have h2 : Z_hi + inv (ofNat (2 ^ m)) * W ≤ ρ * (W + inv (ofNat (2 ^ m)) * W) := by
    rw [EReal.mul_add]; exact EReal.add_le_add hasp h1
  have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (ofNat_nonneg (3 ^ k)))
    (inv_nonneg (ofNat_nonneg (2 ^ s)))
  refine le_trans h3 (le_of_eq_si ?_)
  dsimp only [W]; clear h1 h2 h3 hasp hW hρ; grind

private theorem prodRangeR_le_eexp_sum_si {n : Nat} {f g : Nat → EReal}
    (hf_nn : ∀ i, i < n → 0 ≤ f i) (hfg : ∀ i, i < n → f i ≤ eexp (g i)) :
    prodRangeR n f ≤ eexp (sumRangeR n g) := by
  induction n with
  | zero => unfold prodRangeR; rw [sumRangeR_zero, eexp_zero]; exact le_refl 1
  | succ n ih =>
    unfold prodRangeR; rw [sumRangeR_succ, eexp_add]
    exact mul_le_mul (ih (fun i hi => hf_nn i (by omega)) (fun i hi => hfg i (by omega)))
      (hfg n (by omega)) (hf_nn n (by omega)) (le_of_lt (eexp_pos _))

private theorem eln2_ge_half_si : (1 : EReal) / ofNat 2 ≤ eln (ofNat 2) := by
  have h2p : (0 : EReal) < ofNat 2 := ofNat_pos (by decide)
  have hinv := eln_le_sub_one (inv_pos h2p)
  have hc2 := mul_inv_cancel (ne_of_lt h2p).symm
  have h2e : (ofNat 2 : EReal) = 1 + 1 := by rw [← ofNat_one, ← ofNat_add]
  have h12 : (1 : EReal) - inv (ofNat 2) = inv (ofNat 2) := by rw [h2e] at hc2; grind
  have hadd : eln (ofNat 2) + eln (inv (ofNat 2)) = 0 := by
    rw [← eln_mul h2p (inv_pos h2p), hc2, eln_one]
  rw [div_eq_mul_inv]; grind

private theorem one_add_le_eexp_si (x : EReal) : 1 + x ≤ eexp x := by
  have h := eln_le_sub_one (eexp_pos x)
  rw [eln_eexp] at h; grind

private theorem eexp_pow_nat_si (x : EReal) (n : Nat) : (eexp x) ^ n = eexp (ofNat n * x) := by
  induction n with
  | zero => rw [ofNat_zero, EReal.zero_mul, eexp_zero]; rfl
  | succ n ih =>
    change (eexp x) ^ n * eexp x = _
    rw [ih, ← eexp_add, ofNat_add, ofNat_one, EReal.add_mul, EReal.one_mul]

private theorem pow2_ge_sq_of_ge16_si : ∀ j : Nat, 16 ≤ j → j * j ≤ 2 ^ (j - 7) := by
  intro j hj
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases hj16 : j < 16
    · have hj_eq : j = 15 := by omega
      subst hj_eq; decide
    · have hih := ih (by omega)
      have hsub : j + 1 - 7 = (j - 7) + 1 := by omega
      rw [hsub, Nat.pow_succ]
      have hsq : (j + 1) * (j + 1) ≤ j * j * 2 := by
        have h1 : 2 * j + 1 ≤ j * j := by
          have : 3 * j ≤ j * j := Nat.mul_le_mul_right j (by omega : 3 ≤ j)
          omega
        have h2 : (j + 1) * (j + 1) = j * j + (2 * j + 1) := by grind
        omega
      exact Nat.le_trans hsq (Nat.mul_le_mul_right 2 hih)

private theorem ratio_3125_3456_pow8_le_half_si :
    (ofNat 3125 / ofNat 3456) ^ 8 ≤ inv (ofNat 2) := by
  have hnat : 3125 ^ 8 * 2 ≤ 3456 ^ 8 := by decide
  have hdiv_pow : (ofNat 3125 / ofNat 3456) ^ 8 = ofNat (3125 ^ 8) * inv (ofNat (3456 ^ 8)) := by
    have hgen : ∀ (a b : Nat) (n : Nat), 0 < b → (ofNat a / ofNat b) ^ n = ofNat (a ^ n) * inv (ofNat (b ^ n)) := by
      intro a b n hb
      induction n with
      | zero =>
        rw [Nat.pow_zero, Nat.pow_zero, ofNat_one]
        change (1 : EReal) = 1 * inv 1
        have := mul_inv_cancel (ne_of_lt zero_lt_one).symm; grind
      | succ n ihn =>
        have hbp : (0 : EReal) < ofNat b := ofNat_pos hb
        have hbn : (0 : EReal) < ofNat (b ^ n) := ofNat_pos (Nat.pow_pos hb)
        have hc1 := mul_inv_cancel (ne_of_lt hbp).symm
        have hc2 := mul_inv_cancel (ne_of_lt hbn).symm
        have hc12 := mul_inv_cancel (ne_of_lt (mul_pos hbn hbp)).symm
        change (ofNat a / ofNat b) ^ n * (ofNat a / ofNat b) = _
        rw [ihn, Nat.pow_succ, Nat.pow_succ, ofNat_mul, ofNat_mul, div_eq_mul_inv]
        have hinv : inv (ofNat (b ^ n) * ofNat b) = inv (ofNat (b ^ n)) * inv (ofNat b) := by grind
        rw [hinv]; grind
    exact hgen 3125 3456 8 (by decide)
  rw [hdiv_pow]
  have h2p : (0 : EReal) < ofNat 2 := ofNat_pos (by decide)
  have h8p : (0 : EReal) < ofNat (3456 ^ 8) := ofNat_pos (Nat.pow_pos (by decide))
  have hc2 := mul_inv_cancel (ne_of_lt h2p).symm
  have hc8 := mul_inv_cancel (ne_of_lt h8p).symm
  have hR := ofNat_le_iff.mpr hnat
  rw [ofNat_mul] at hR
  have hm := mul_le_mul_of_nonneg_right hR (mul_nonneg (inv_nonneg (le_of_lt h8p)) (inv_nonneg (le_of_lt h2p)))
  have hL : ofNat (3125 ^ 8) * ofNat 2 * (inv (ofNat (3456 ^ 8)) * inv (ofNat 2)) =
      ofNat (3125 ^ 8) * inv (ofNat (3456 ^ 8)) := by grind
  have hRt : ofNat (3456 ^ 8) * (inv (ofNat (3456 ^ 8)) * inv (ofNat 2)) = inv (ofNat 2) := by grind
  rwa [hL, hRt] at hm

private theorem ratio_3125_3456_le_inv_pow2_si (n : Nat) :
    (ofNat 3125 / ofNat 3456) ^ (n / 3) ≤ inv (ofNat (2 ^ (n / 24))) := by
  have hr_nn : (0 : EReal) ≤ ofNat 3125 / ofNat 3456 := div_nonneg (ofNat_nonneg 3125) (ofNat_nonneg 3456)
  have hr_le1 : ofNat 3125 / ofNat 3456 ≤ 1 := by
    rw [div_le_iff (ofNat_pos (by decide : 0 < 3456)), EReal.one_mul]; exact ofNat_le_iff.mpr (by decide)
  have h8q_le : 8 * (n / 24) ≤ n / 3 := by omega
  have h1 : (ofNat 3125 / ofNat 3456) ^ (n / 3) ≤ (ofNat 3125 / ofNat 3456) ^ (8 * (n / 24)) := by
    rw [show n / 3 = 8 * (n / 24) + (n / 3 - 8 * (n / 24)) by omega, pow_add_si]
    have hle := pow_mono_si hr_nn hr_le1 (n / 3 - 8 * (n / 24))
    rw [one_pow_si] at hle
    have hm := mul_le_mul_of_nonneg_left hle (pow_nonneg_si hr_nn (8 * (n / 24)))
    rwa [EReal.mul_one] at hm
  refine le_trans h1 ?_
  rw [pow_mul_si]
  have hp := pow_mono_si (pow_nonneg_si hr_nn 8) ratio_3125_3456_pow8_le_half_si (n / 24)
  have hinv_pow : (inv (ofNat 2)) ^ (n / 24) = inv (ofNat (2 ^ (n / 24))) := by
    have hgen : ∀ t : Nat, (inv (ofNat 2)) ^ t = inv (ofNat (2 ^ t)) := fun t => by
      induction t with
      | zero =>
        rw [Nat.pow_zero, ofNat_one]; change (1 : EReal) = inv 1
        have := mul_inv_cancel (ne_of_lt zero_lt_one).symm; grind
      | succ t iht =>
        have h2p : (0 : EReal) < ofNat 2 := ofNat_pos (by decide)
        have h2tp : (0 : EReal) < ofNat (2 ^ t) := ofNat_pos (pow2_pos_si t)
        have hc1 := mul_inv_cancel (ne_of_lt h2p).symm
        have hc2 := mul_inv_cancel (ne_of_lt h2tp).symm
        have hc12 := mul_inv_cancel (ne_of_lt (mul_pos h2tp h2p)).symm
        change (inv (ofNat 2)) ^ t * inv (ofNat 2) = _
        rw [iht, Nat.pow_succ, ofNat_mul]; grind
    exact hgen (n / 24)
  rwa [hinv_pow] at hp

private theorem badOrbit_S_inv_si (B : Nat) :
    ∀ n, 1 ≤ n → n % 2 = 1 → BadOrbit B n → BadOrbit B (S n) := fun n _ hodd hbad k => by
  have hS_eq : S n = iter T (totalShift 1 n) n := by
    have := (iter_S_eq_iter_T_totalShift 1 hodd).symm; simpa [iter] using this
  rw [hS_eq, ← iter_add]
  exact hbad (totalShift 1 n + k)

private theorem badOrbit_two_inv_si (B : Nat) :
    ∀ n, 1 ≤ n → (BadOrbit B (2 * n) ↔ BadOrbit B n) := fun n _ => by
  have hT2 : T (2 * n) = n := by
    have hev : (2 * n) % 2 = 0 := by omega
    rw [T_even hev]; omega
  constructor
  · intro h k
    have h1 := h (k + 1)
    have hstep : iter T (k + 1) (2 * n) = iter T k (T (2 * n)) := by
      rw [Nat.add_comm k 1, iter_add]; rfl
    rwa [hstep, hT2] at h1
  · intro h k
    cases k with
    | zero =>
      have h0 := h 0; simp only [iter] at h0 ⊢; omega
    | succ k' =>
      have hstep : iter T (k' + 1) (2 * n) = iter T k' (T (2 * n)) := by
        rw [Nat.add_comm k' 1, iter_add]; rfl
      rw [hstep, hT2]; exact h k'

private theorem levelAlpha_ge_one_si (j : Nat) : (1 : EReal) ≤ levelAlpha j :=
  le_add_of_nonneg_right_si (inv_nonneg (ofNat_nonneg _))

private theorem levelAlpha_le_eexp_si (j : Nat) :
    levelAlpha j ≤ eexp (inv (ofNat (2 ^ (2 ^ (j - 5))))) :=
  one_add_le_eexp_si _

private noncomputable def alpha512_si (j : Nat) : EReal := ((levelAlpha j) ^ 16) ^ 32
private noncomputable def levelBeta_si (j : Nat) : EReal := alpha512_si j * levelAlpha j

private theorem alpha512_ge_one_si (j : Nat) : (1 : EReal) ≤ alpha512_si j :=
  pow_ge_one_si (pow_ge_one_si (levelAlpha_ge_one_si j) 16) 32

private theorem levelBeta_ge_one_si (j : Nat) : (1 : EReal) ≤ levelBeta_si j := by
  unfold levelBeta_si
  have h1 := alpha512_ge_one_si j
  have h2 := mul_le_mul h1 (levelAlpha_ge_one_si j) (le_of_lt zero_lt_one) (le_trans (le_of_lt zero_lt_one) h1)
  rwa [EReal.one_mul] at h2

private theorem levelBeta_le_eexp_si (j : Nat) :
    levelBeta_si j ≤ eexp (ofNat 513 * inv (ofNat (2 ^ (2 ^ (j - 5))))) := by
  unfold levelBeta_si alpha512_si
  let u : EReal := inv (ofNat (2 ^ (2 ^ (j - 5))))
  have hα_nn : 0 ≤ levelAlpha j := le_trans (le_of_lt zero_lt_one) (levelAlpha_ge_one_si j)
  have h1 : (levelAlpha j) ^ 16 ≤ eexp (ofNat 16 * u) := by
    have h := pow_mono_si hα_nn (levelAlpha_le_eexp_si j) 16
    rwa [eexp_pow_nat_si] at h
  have h2 : ((levelAlpha j) ^ 16) ^ 32 ≤ eexp (ofNat 32 * (ofNat 16 * u)) := by
    have h := pow_mono_si (pow_nonneg_si hα_nn 16) h1 32
    rwa [eexp_pow_nat_si] at h
  have h3 := mul_le_mul h2 (levelAlpha_le_eexp_si j) hα_nn (le_of_lt (eexp_pos _))
  rw [← eexp_add] at h3
  have h513 : ofNat 32 * (ofNat 16 * u) + u = ofNat 513 * u := by
    have h513n : (ofNat 513 : EReal) = ofNat 32 * ofNat 16 + 1 := by
      rw [← ofNat_mul, ← ofNat_one, ← ofNat_add]
    rw [h513n]; grind
  rwa [h513] at h3

private theorem prodRangeR_levelBeta_le_two_si {j0 : Nat} (hj0 : 10 ≤ j0) (d : Nat) :
    prodRangeR d (fun t => levelBeta_si (j0 + 1 + t)) ≤ ofNat 2 := by
  refine le_trans (prodRangeR_le_eexp_sum_si (fun t _ => le_trans (le_of_lt zero_lt_one) (levelBeta_ge_one_si _))
    (fun t _ => levelBeta_le_eexp_si (j0 + 1 + t))) ?_
  have hsum_le : sumRangeR d (fun t => ofNat 513 * inv (ofNat (2 ^ (2 ^ (j0 + 1 + t - 5))))) ≤ eln (ofNat 2) := by
    rw [sumRangeR_mul_left]
    have hpow_ge : ∀ t, 64 + t ≤ 2 ^ (j0 + 1 + t - 5) := fun t => by
      have h1 : 6 + t ≤ j0 + 1 + t - 5 := by omega
      have h2 : 2 ^ (6 + t) ≤ 2 ^ (j0 + 1 + t - 5) := Nat.pow_le_pow_right (by decide : 1 ≤ 2) h1
      have h3 : ∀ s : Nat, 64 + s ≤ 2 ^ (6 + s) := fun s => by
        induction s with
        | zero => decide
        | succ s ihs =>
          have hp : 1 ≤ 2 ^ (6 + s) := pow2_pos_si (6 + s)
          rw [show 6 + (s + 1) = (6 + s) + 1 by omega, Nat.pow_succ]; omega
      exact Nat.le_trans (h3 t) h2
    have hpt : ∀ t, t < d → inv (ofNat (2 ^ (2 ^ (j0 + 1 + t - 5)))) ≤ inv (ofNat (2 ^ 64)) * (inv (ofNat 2)) ^ t := fun t _ => by
      have h1 : inv (ofNat (2 ^ (2 ^ (j0 + 1 + t - 5)))) ≤ inv (ofNat (2 ^ (64 + t))) :=
        inv_le_inv (ofNat_pos (pow2_pos_si _)) (ofNat_le_iff.mpr (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (hpow_ge t)))
      have h2 : inv (ofNat (2 ^ (64 + t))) = inv (ofNat (2 ^ 64)) * (inv (ofNat 2)) ^ t := by
        have hpow_inv : ∀ s : Nat, inv (ofNat (2 ^ (64 + s))) = inv (ofNat (2 ^ 64)) * (inv (ofNat 2)) ^ s := fun s => by
          induction s with
          | zero => rw [Nat.add_zero]; change _ = _ * 1; rw [EReal.mul_one]
          | succ s ihs =>
            rw [show 64 + (s + 1) = (64 + s) + 1 by omega, Nat.pow_succ, ofNat_mul]
            have hp1 : (0 : EReal) < ofNat (2 ^ (64 + s)) := ofNat_pos (pow2_pos_si _)
            have hp2 : (0 : EReal) < ofNat 2 := ofNat_pos (by decide)
            have hc1 := mul_inv_cancel (ne_of_lt hp1).symm
            have hc2 := mul_inv_cancel (ne_of_lt hp2).symm
            have hc12 := mul_inv_cancel (ne_of_lt (mul_pos hp1 hp2)).symm
            have hinv : inv (ofNat (2 ^ (64 + s)) * ofNat 2) = inv (ofNat (2 ^ (64 + s))) * inv (ofNat 2) := by grind
            change _ = inv (ofNat (2 ^ 64)) * ((inv (ofNat 2)) ^ s * inv (ofNat 2))
            rw [hinv, ihs, EReal.mul_assoc]
        exact hpow_inv t
      rwa [← h2]
    have hgeo : sumRangeR d (fun t => (inv (ofNat 2)) ^ t) ≤ ofNat 2 := by
      have h2p : (0 : EReal) < ofNat 2 := ofNat_pos (by decide)
      have hc2 := mul_inv_cancel (ne_of_lt h2p).symm
      have h1sub : (1 : EReal) - inv (ofNat 2) = inv (ofNat 2) := by
        have h2e : (ofNat 2 : EReal) = 1 + 1 := by rw [← ofNat_one, ← ofNat_add]
        grind
      have htele : ∀ L : Nat, (1 - inv (ofNat 2)) * sumRangeR L (fun t => (inv (ofNat 2)) ^ t) = 1 - (inv (ofNat 2)) ^ L := fun L => by
        induction L with
        | zero => rw [sumRangeR_zero, EReal.mul_zero]; change 0 = 1 - (1 : EReal); grind
        | succ k ihk =>
          rw [sumRangeR_succ, EReal.mul_add, ihk]
          change 1 - (inv (ofNat 2)) ^ k + (1 - inv (ofNat 2)) * (inv (ofNat 2)) ^ k = 1 - (inv (ofNat 2)) ^ k * inv (ofNat 2)
          grind
      have h1 : inv (ofNat 2) * sumRangeR d (fun t => (inv (ofNat 2)) ^ t) ≤ 1 := by
        conv => lhs; arg 1; rw [← h1sub]
        rw [htele d]
        have hnn := pow_nonneg_si (inv_nonneg (ofNat_nonneg 2)) d; grind
      have h2 := mul_le_mul_of_nonneg_left h1 (ofNat_nonneg 2)
      rwa [← EReal.mul_assoc, hc2, EReal.one_mul, EReal.mul_one] at h2
    have h1 := le_trans (sumRangeR_le hpt) (by rw [sumRangeR_mul_left]; exact mul_le_mul_of_nonneg_left hgeo (inv_nonneg (ofNat_nonneg _)))
    have h2 := mul_le_mul_of_nonneg_left h1 (ofNat_nonneg 513)
    refine le_trans h2 (le_trans ?_ eln2_ge_half_si)
    have hnat : 513 * 4 ≤ 2 ^ 64 := by decide
    have hR := ofNat_le_iff.mpr hnat; rw [ofNat_mul] at hR
    have h4e : (ofNat 4 : EReal) = ofNat 2 * ofNat 2 := by rw [← ofNat_mul]
    have h2p : (0 : EReal) < ofNat 2 := ofNat_pos (by decide)
    have h64p : (0 : EReal) < ofNat (2 ^ 64) := ofNat_pos (pow2_pos_si 64)
    have hc2 := mul_inv_cancel (ne_of_lt h2p).symm
    have hc64 := mul_inv_cancel (ne_of_lt h64p).symm
    have hm := mul_le_mul_of_nonneg_right hR (mul_nonneg (inv_nonneg (le_of_lt h64p)) (inv_nonneg (le_of_lt h2p)))
    rw [h4e] at hm; rw [div_eq_mul_inv]; clear hpt hpow_ge; grind
  have he := eexp_mono hsum_le
  rwa [eexp_eln (ofNat_pos (by decide : 0 < 2))] at he

private theorem short_within_level_step {stepErr : Nat → EReal}
    (hstepErr_nn : ∀ j, 0 ≤ stepErr j)
    (herr_bd : ∀ j M1 mTot R n0 : Nat, 11 ≤ j → 2 ^ (j - 7) ≤ M1 → M1 ≤ mTot → 2 ^ (j - 7) ≤ n0 →
      ofNat 6 * syrFixedTVTrunc M1 mTot R + ofNat 135 * (ofNat 3125 / ofNat 3456) ^ (n0 / 3) ≤ stepErr j)
    {j B0 : Nat} (hj : 11 ≤ j) {ρ Φ_base : EReal} (hρ : 1 ≤ ρ) (hΦ_nn : 0 ≤ Φ_base)
    (hbase : ∀ Z_lo Z_hi, 0 ≤ Z_lo → ofNat (2 ^ (2 ^ (j - 1))) ≤ Z_hi - Z_lo →
      Z_hi - Z_lo ≤ ofNat (2 ^ (2 ^ j)) → Z_hi ≤ ρ * (Z_hi - Z_lo) →
      syrShortNatDens (BadOrbit B0) (levelM j) Z_lo Z_hi ≤ Φ_base) :
    ∀ n : Nat, n ≤ 512 → ∀ Z_lo Z_hi, 0 ≤ Z_lo →
      ofNat (2 ^ (2 ^ (j - 1))) ≤ Z_hi - Z_lo →
      Z_hi - Z_lo ≤ ofNat (2 ^ (2 ^ j + n * 2 ^ (j - 9))) →
      Z_hi ≤ ρ * (Z_hi - Z_lo) →
      syrShortNatDens (BadOrbit B0) (levelM j) Z_lo Z_hi ≤
        (levelAlpha j) ^ n * Φ_base + ofNat n * (levelAlpha j) ^ n * stepErr j := by
  intro n
  have hα_ge1 : (1 : EReal) ≤ levelAlpha j := levelAlpha_ge_one_si j
  have hα_nn : 0 ≤ levelAlpha j := le_trans (le_of_lt zero_lt_one) hα_ge1
  induction n with
  | zero =>
    intro _ Z_lo Z_hi hlo hWlo hWhi hasp
    rw [Nat.zero_mul, Nat.add_zero] at hWhi
    rw [ofNat_zero, EReal.zero_mul, EReal.zero_mul, EReal.add_zero]
    change syrShortNatDens (BadOrbit B0) (levelM j) Z_lo Z_hi ≤ 1 * Φ_base
    rw [EReal.one_mul]; exact hbase Z_lo Z_hi hlo hWlo hWhi hasp
  | succ n ih =>
    intro hn512 Z_lo Z_hi hlo hWlo hWhi hasp
    have hα_pow_ge1 : (1 : EReal) ≤ (levelAlpha j) ^ (n + 1) := pow_ge_one_si hα_ge1 (n + 1)
    by_cases hW_small : Z_hi - Z_lo ≤ ofNat (2 ^ (2 ^ j))
    · have h1 := hbase Z_lo Z_hi hlo hWlo hW_small hasp
      have h2 := mul_le_mul_of_nonneg_right hα_pow_ge1 hΦ_nn; rw [EReal.one_mul] at h2
      exact le_trans (le_trans h1 h2) (le_add_of_nonneg_right_si
        (mul_nonneg (mul_nonneg (ofNat_nonneg _) (pow_nonneg_si hα_nn _)) (hstepErr_nn j)))
    · have hW_gt : ofNat (2 ^ (2 ^ j)) ≤ Z_hi - Z_lo := le_of_lt (EReal.not_le.mp hW_small)
      let M := levelM j
      let m := levelm j
      have hM_eq : M = 2 ^ (j - 6) := rfl
      have hm_eq : m = 2 ^ (j - 4) := rfl
      have hM_ge16 : 16 ≤ M := by
        rw [hM_eq]; exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 4 ≤ j - 6)
      have hm_eq4M : m = 4 * M := by
        rw [hm_eq, hM_eq, show j - 4 = (j - 6) + 2 by omega, Nat.pow_add, Nat.mul_comm]
      have h2j_eq64M : 2 ^ j = 64 * M := by
        rw [hM_eq]; conv => lhs; rw [show j = (j - 6) + 6 by omega, Nat.pow_add, Nat.mul_comm]
      have h2j1_eq32M : 2 ^ (j - 1) = 32 * M := by
        rw [hM_eq]; conv => lhs; rw [show j - 1 = (j - 6) + 5 by omega, Nat.pow_add, Nat.mul_comm]
      have hstep_drop : m / 32 = 2 ^ (j - 9) := by
        rw [hm_eq, show j - 4 = (j - 9) + 5 by omega, Nat.pow_add, Nat.mul_div_cancel _ (by decide : 0 < 32)]
      have hW_8 : ofNat (2 ^ (8 * (M + m))) ≤ Z_hi - Z_lo :=
        le_trans (ofNat_le_iff.mpr (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega))) hW_gt
      have hW_nn : 0 ≤ Z_hi - Z_lo := le_trans (ofNat_nonneg _) hW_gt
      have hΦn_nn : 0 ≤ (levelAlpha j) ^ n * Φ_base + ofNat n * (levelAlpha j) ^ n * stepErr j :=
        add_nonneg_si (mul_nonneg (pow_nonneg_si hα_nn n) hΦ_nn)
          (mul_nonneg (mul_nonneg (ofNat_nonneg n) (pow_nonneg_si hα_nn n)) (hstepErr_nn j))
      have hcon := syrShortNatDens_step_contraction (badOrbit_S_inv_si B0)
        (M := M) (m := m) (M1 := M) (by omega) (by omega) (by omega) (by omega)
        hlo hΦn_nn hW_8 (fun s hs_lo hs_hi => by
          dsimp only
          have hk_eq : M + m - M = m := by omega
          rw [hk_eq] at hs_lo hs_hi ⊢
          have hW2_eq : ofNat (3 ^ m) * (Z_hi + inv (ofNat (2 ^ m)) * (Z_hi - Z_lo)) * inv (ofNat (2 ^ s)) -
                ofNat (3 ^ m) * Z_lo * inv (ofNat (2 ^ s)) =
              (Z_hi - Z_lo) * (ofNat (3 ^ m) * (1 + inv (ofNat (2 ^ m))) * inv (ofNat (2 ^ s))) := by
            clear hbase ih herr_bd hstepErr_nn; grind
          apply ih (by omega)
          · exact mul_nonneg (mul_nonneg (ofNat_nonneg _) hlo) (inv_nonneg (ofNat_nonneg _))
          · rw [hW2_eq]
            have h1 := mul_le_mul_of_nonneg_left (good_band_scale_lower_si (k := m) (m := m) (s := s) hs_hi) hW_nn
            refine le_trans ?_ h1
            have h2mp : (0 : EReal) < ofNat (2 ^ m) := ofNat_pos (pow2_pos_si m)
            have hc2m := mul_inv_cancel (ne_of_lt h2mp).symm
            have hpow : 2 ^ (2 ^ (j - 1)) * 2 ^ m ≤ 2 ^ (2 ^ j) := by
              rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
            have h2 := mul_le_mul_of_nonneg_right (le_trans (ofNat_le_iff.mpr hpow) hW_gt) (inv_nonneg (le_of_lt h2mp))
            rw [ofNat_mul, EReal.mul_assoc, hc2m, EReal.mul_one] at h2; exact h2
          · rw [hW2_eq]
            have h1 := mul_le_mul_of_nonneg_left (good_band_scale_upper_si (k := m) (m := m) (s := s) (by omega) (by omega) hs_lo) hW_nn
            rw [hstep_drop] at h1
            refine le_trans h1 ?_
            have h2dp : (0 : EReal) < ofNat (2 ^ (2 ^ (j - 9))) := ofNat_pos (pow2_pos_si _)
            have hc2d := mul_inv_cancel (ne_of_lt h2dp).symm
            have h2 := mul_le_mul_of_nonneg_right hWhi (inv_nonneg (le_of_lt h2dp))
            have hpow : ofNat (2 ^ (2 ^ j + (n + 1) * 2 ^ (j - 9))) =
                ofNat (2 ^ (2 ^ j + n * 2 ^ (j - 9))) * ofNat (2 ^ (2 ^ (j - 9))) := by
              rw [← ofNat_mul, ← Nat.pow_add, Nat.add_mul, Nat.one_mul, Nat.add_assoc]
            rw [hpow, EReal.mul_assoc, hc2d, EReal.mul_one] at h2; exact h2
          · exact short_aspect_preserved hW_nn hρ hasp m m s)
      have h1m_le_α : 1 + inv (ofNat (2 ^ m)) ≤ levelAlpha j := by
        unfold levelAlpha
        have hge : 2 ^ (j - 5) ≤ m := by
          rw [hm_eq]; exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
        have hinv := inv_le_inv (ofNat_pos (pow2_pos_si _))
          (ofNat_le_iff.mpr (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hge))
        clear hbase ih herr_bd hstepErr_nn hcon; grind
      have herr_tot : ofNat 6 * syrFixedTVTrunc M (M + m) (5 * (M + m) / 2 + 1) +
            ofNat 27 * (ofNat 3125 / ofNat 3456) ^ (m / 3) +
            ofNat 54 * (ofNat 3125 / ofNat 3456) ^ (M / 3) +
            ofNat 54 * (ofNat 3125 / ofNat 3456) ^ ((M + m - M) / 3) ≤ stepErr j := by
        have hr_nn : (0 : EReal) ≤ ofNat 3125 / ofNat 3456 := div_nonneg (ofNat_nonneg 3125) (ofNat_nonneg 3456)
        have hr_le1 : ofNat 3125 / ofNat 3456 ≤ 1 := by
          rw [div_le_iff (ofNat_pos (by decide : 0 < 3456)), EReal.one_mul]; exact ofNat_le_iff.mpr (by decide)
        have hmono_r : ∀ a b, a ≤ b → (ofNat 3125 / ofNat 3456) ^ (b / 3) ≤ (ofNat 3125 / ofNat 3456) ^ (a / 3) := fun a b hab => by
          have hdiv : a / 3 ≤ b / 3 := Nat.div_le_div_right hab
          rw [show b / 3 = a / 3 + (b / 3 - a / 3) by omega, pow_add_si]
          have hle := pow_mono_si hr_nn hr_le1 (b / 3 - a / 3); rw [one_pow_si] at hle
          have hm' := mul_le_mul_of_nonneg_left hle (pow_nonneg_si hr_nn (a / 3))
          rwa [EReal.mul_one] at hm'
        have hmM := hmono_r M m (by omega)
        have hkM := hmono_r M (M + m - M) (by omega)
        have h135 : (ofNat 135 : EReal) = ofNat 27 + ofNat 54 + ofNat 54 := by
          rw [← ofNat_add, ← ofNat_add]
        have hcomb : ofNat 27 * (ofNat 3125 / ofNat 3456) ^ (m / 3) +
              ofNat 54 * (ofNat 3125 / ofNat 3456) ^ (M / 3) +
              ofNat 54 * (ofNat 3125 / ofNat 3456) ^ ((M + m - M) / 3) ≤
            ofNat 135 * (ofNat 3125 / ofNat 3456) ^ (M / 3) := by
          have ha := mul_le_mul_of_nonneg_left hmM (ofNat_nonneg 27)
          have hb := mul_le_mul_of_nonneg_left hkM (ofNat_nonneg 54)
          rw [h135]; clear hbase ih herr_bd hstepErr_nn hcon hmono_r hmM hkM; grind
        have hM_ge : 2 ^ (j - 7) ≤ M := by
          rw [hM_eq]; exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
        have hstep := herr_bd j M (M + m) (5 * (M + m) / 2 + 1) M hj hM_ge (by omega) hM_ge
        clear hbase ih herr_bd hstepErr_nn hcon hmono_r hmM hkM; grind
      have hstep2 : (levelAlpha j) * ((levelAlpha j) ^ n * Φ_base + ofNat n * (levelAlpha j) ^ n * stepErr j) + stepErr j ≤
          (levelAlpha j) ^ (n + 1) * Φ_base + ofNat (n + 1) * (levelAlpha j) ^ (n + 1) * stepErr j := by
        have hpow1 : (levelAlpha j) * (levelAlpha j) ^ n = (levelAlpha j) ^ (n + 1) := by
          change levelAlpha j * (levelAlpha j) ^ n = (levelAlpha j) ^ n * levelAlpha j; rw [EReal.mul_comm]
        have hse_le : stepErr j ≤ (levelAlpha j) ^ (n + 1) * stepErr j := by
          have hm' := mul_le_mul_of_nonneg_right hα_pow_ge1 (hstepErr_nn j); rwa [EReal.one_mul] at hm'
        have hn1 : ofNat (n + 1) = ofNat n + 1 := by rw [ofNat_add, ofNat_one]
        rw [EReal.mul_add, ← EReal.mul_assoc, hpow1, hn1]
        have hmid : levelAlpha j * (ofNat n * (levelAlpha j) ^ n * stepErr j) =
            ofNat n * (levelAlpha j) ^ (n + 1) * stepErr j := by
          rw [← hpow1]; clear hbase ih herr_bd hstepErr_nn hcon herr_tot; grind
        rw [hmid]; clear hbase ih herr_bd hstepErr_nn hcon herr_tot; grind
      have hfin : syrShortNatDens (BadOrbit B0) (levelM j) Z_lo Z_hi ≤
          levelAlpha j * ((levelAlpha j) ^ n * Φ_base + ofNat n * (levelAlpha j) ^ n * stepErr j) + stepErr j := by
        have h1 := mul_le_mul_of_nonneg_right h1m_le_α hΦn_nn
        have hassoc : ∀ a b c d e : EReal, a + b + c + d + e = a + (b + c + d + e) := fun _ _ _ _ _ => by grind
        rw [hassoc] at hcon
        exact le_trans hcon (EReal.add_le_add h1 herr_tot)
      exact le_trans hfin hstep2

private theorem short_handoff_step {stepErr : Nat → EReal}
    (herr_bd : ∀ j M1 mTot R n0 : Nat, 11 ≤ j → 2 ^ (j - 7) ≤ M1 → M1 ≤ mTot → 2 ^ (j - 7) ≤ n0 →
      ofNat 6 * syrFixedTVTrunc M1 mTot R + ofNat 135 * (ofNat 3125 / ofNat 3456) ^ (n0 / 3) ≤ stepErr j)
    {j B0 : Nat} (hj : 11 ≤ j) {ρ Ψ : EReal} (hρ : 1 ≤ ρ) (hΨ_nn : 0 ≤ Ψ)
    (hprev : ∀ Z_lo Z_hi, 0 ≤ Z_lo → ofNat (2 ^ (2 ^ (j - 2))) ≤ Z_hi - Z_lo →
      Z_hi - Z_lo ≤ ofNat (2 ^ (2 ^ j)) → Z_hi ≤ ρ * (Z_hi - Z_lo) →
      syrShortNatDens (BadOrbit B0) (levelM (j - 1)) Z_lo Z_hi ≤ Ψ)
    {Z_lo Z_hi : EReal} (hlo : 0 ≤ Z_lo)
    (hWlo : ofNat (2 ^ (2 ^ (j - 1))) ≤ Z_hi - Z_lo) (hWhi : Z_hi - Z_lo ≤ ofNat (2 ^ (2 ^ j)))
    (hasp : Z_hi ≤ ρ * (Z_hi - Z_lo)) :
    syrShortNatDens (BadOrbit B0) (levelM j) Z_lo Z_hi ≤ levelAlpha j * Ψ + stepErr j := by
  let M := levelM j
  let m := 2 ^ (j - 5)
  let M1 := levelM (j - 1)
  have hM1_eq : M1 = 2 ^ (j - 7) := by dsimp only [M1, levelM]; rw [show j - 1 - 6 = j - 7 by omega]
  have hM_eq : M = 2 * M1 := by
    dsimp only [M, levelM]; rw [hM1_eq, show j - 6 = (j - 7) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  have hm_eq : m = 4 * M1 := by
    dsimp only [m]; rw [hM1_eq, show j - 5 = (j - 7) + 2 by omega, Nat.pow_add, Nat.mul_comm]
  have hM1_ge16 : 16 ≤ M1 := by
    rw [hM1_eq]; exact Nat.le_trans (by decide : 16 ≤ 2 ^ 4)
      (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 4 ≤ j - 7))
  have h2j1 : 2 ^ (j - 1) = 64 * M1 := by
    rw [hM1_eq]; conv => lhs; rw [show j - 1 = (j - 7) + 6 by omega, Nat.pow_add, Nat.mul_comm]
  have h2j2 : 2 ^ (j - 2) = 32 * M1 := by
    rw [hM1_eq]; conv => lhs; rw [show j - 2 = (j - 7) + 5 by omega, Nat.pow_add, Nat.mul_comm]
  have hk_eq : M + m - M1 = 5 * M1 := by omega
  have hW_8 : ofNat (2 ^ (8 * (M + m))) ≤ Z_hi - Z_lo :=
    le_trans (ofNat_le_iff.mpr (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega))) hWlo
  have hW_nn : 0 ≤ Z_hi - Z_lo := le_trans (ofNat_nonneg _) hWlo
  have hcon := syrShortNatDens_step_contraction (badOrbit_S_inv_si B0)
    (M := M) (m := m) (M1 := M1) (by omega) (by omega) (by omega) (by omega)
    hlo hΨ_nn hW_8 (fun s hs_lo hs_hi => by
      dsimp only
      rw [hk_eq] at hs_lo hs_hi ⊢
      have hW2_eq : ofNat (3 ^ (5 * M1)) * (Z_hi + inv (ofNat (2 ^ m)) * (Z_hi - Z_lo)) * inv (ofNat (2 ^ s)) -
            ofNat (3 ^ (5 * M1)) * Z_lo * inv (ofNat (2 ^ s)) =
          (Z_hi - Z_lo) * (ofNat (3 ^ (5 * M1)) * (1 + inv (ofNat (2 ^ m))) * inv (ofNat (2 ^ s))) := by
        clear hprev herr_bd; grind
      apply hprev
      · exact mul_nonneg (mul_nonneg (ofNat_nonneg _) hlo) (inv_nonneg (ofNat_nonneg _))
      · rw [hW2_eq]
        have h1 := mul_le_mul_of_nonneg_left (good_band_scale_lower_si (k := 5 * M1) (m := m) (s := s) hs_hi) hW_nn
        refine le_trans ?_ h1
        have h2kp : (0 : EReal) < ofNat (2 ^ (5 * M1)) := ofNat_pos (pow2_pos_si _)
        have hc2k := mul_inv_cancel (ne_of_lt h2kp).symm
        have hpow : 2 ^ (2 ^ (j - 2)) * 2 ^ (5 * M1) ≤ 2 ^ (2 ^ (j - 1)) := by
          rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
        have h2 := mul_le_mul_of_nonneg_right (le_trans (ofNat_le_iff.mpr hpow) hWlo) (inv_nonneg (le_of_lt h2kp))
        rw [ofNat_mul, EReal.mul_assoc, hc2k, EReal.mul_one] at h2; exact h2
      · rw [hW2_eq]
        have h1 := mul_le_mul_of_nonneg_left (good_band_scale_upper_si (k := 5 * M1) (m := m) (s := s) (by omega) (by omega) hs_lo) hW_nn
        have hinv1 : inv (ofNat (2 ^ (5 * M1 / 32))) ≤ 1 := by
          have h := inv_le_inv zero_lt_one (by rw [← ofNat_one]; exact ofNat_le_iff.mpr (pow2_pos_si (5 * M1 / 32)))
          have hi1 : inv (1 : EReal) = 1 := by have := mul_inv_cancel (ne_of_lt zero_lt_one).symm; rwa [EReal.one_mul] at this
          rwa [hi1] at h
        have h2 := mul_le_mul_of_nonneg_left hinv1 hW_nn; rw [EReal.mul_one] at h2
        exact le_trans h1 (le_trans h2 hWhi)
      · exact short_aspect_preserved hW_nn hρ hasp m (5 * M1) s)
  have herr_tot : ofNat 6 * syrFixedTVTrunc M1 (M + m) (5 * (M + m) / 2 + 1) +
        ofNat 27 * (ofNat 3125 / ofNat 3456) ^ (m / 3) +
        ofNat 54 * (ofNat 3125 / ofNat 3456) ^ (M1 / 3) +
        ofNat 54 * (ofNat 3125 / ofNat 3456) ^ ((M + m - M1) / 3) ≤ stepErr j := by
    have hr_nn : (0 : EReal) ≤ ofNat 3125 / ofNat 3456 := div_nonneg (ofNat_nonneg 3125) (ofNat_nonneg 3456)
    have hr_le1 : ofNat 3125 / ofNat 3456 ≤ 1 := by
      rw [div_le_iff (ofNat_pos (by decide : 0 < 3456)), EReal.one_mul]; exact ofNat_le_iff.mpr (by decide)
    have hmono_r : ∀ a b, a ≤ b → (ofNat 3125 / ofNat 3456) ^ (b / 3) ≤ (ofNat 3125 / ofNat 3456) ^ (a / 3) := fun a b hab => by
      have hdiv : a / 3 ≤ b / 3 := Nat.div_le_div_right hab
      rw [show b / 3 = a / 3 + (b / 3 - a / 3) by omega, pow_add_si]
      have hle := pow_mono_si hr_nn hr_le1 (b / 3 - a / 3); rw [one_pow_si] at hle
      have hm' := mul_le_mul_of_nonneg_left hle (pow_nonneg_si hr_nn (a / 3))
      rwa [EReal.mul_one] at hm'
    have hmM1 := hmono_r M1 m (by omega)
    have hkM1 := hmono_r M1 (M + m - M1) (by omega)
    have h135 : (ofNat 135 : EReal) = ofNat 27 + ofNat 54 + ofNat 54 := by rw [← ofNat_add, ← ofNat_add]
    have hcomb : ofNat 27 * (ofNat 3125 / ofNat 3456) ^ (m / 3) +
          ofNat 54 * (ofNat 3125 / ofNat 3456) ^ (M1 / 3) +
          ofNat 54 * (ofNat 3125 / ofNat 3456) ^ ((M + m - M1) / 3) ≤
        ofNat 135 * (ofNat 3125 / ofNat 3456) ^ (M1 / 3) := by
      have ha := mul_le_mul_of_nonneg_left hmM1 (ofNat_nonneg 27)
      have hb := mul_le_mul_of_nonneg_left hkM1 (ofNat_nonneg 54)
      rw [h135]; clear hprev herr_bd hcon hmono_r hmM1 hkM1; grind
    have hstep := herr_bd j M1 (M + m) (5 * (M + m) / 2 + 1) M1 hj (by omega) (by omega) (by omega)
    clear hprev herr_bd hcon hmono_r hmM1 hkM1; grind
  have hα_eq : 1 + inv (ofNat (2 ^ m)) = levelAlpha j := rfl
  rw [hα_eq] at hcon
  have hassoc : ∀ a b c d e : EReal, a + b + c + d + e = a + (b + c + d + e) := fun _ _ _ _ _ => by grind
  rw [hassoc] at hcon
  exact le_trans hcon (EReal.add_le_add (le_refl _) herr_tot)

private theorem short_level_ind {stepErr : Nat → EReal}
    (hstepErr_nn : ∀ j, 0 ≤ stepErr j)
    (herr_bd : ∀ j M1 mTot R n0 : Nat, 11 ≤ j → 2 ^ (j - 7) ≤ M1 → M1 ≤ mTot → 2 ^ (j - 7) ≤ n0 →
      ofNat 6 * syrFixedTVTrunc M1 mTot R + ofNat 135 * (ofNat 3125 / ofNat 3456) ^ (n0 / 3) ≤ stepErr j)
    {j0 u0 ρ_nat : Nat} (hj0 : 10 ≤ j0) (hu0 : 2 ^ (j0 + 1) + levelM j0 ≤ u0) (hρ : 1 ≤ ρ_nat) :
    ∀ d : Nat, ∀ Z_lo Z_hi, 0 ≤ Z_lo →
      ofNat (2 ^ (2 ^ (j0 + d - 1))) ≤ Z_hi - Z_lo →
      Z_hi - Z_lo ≤ ofNat (2 ^ (2 ^ (j0 + d + 1))) →
      Z_hi ≤ ofNat ρ_nat * (Z_hi - Z_lo) →
      syrShortNatDens (BadOrbit (ρ_nat * 2 ^ u0)) (levelM (j0 + d)) Z_lo Z_hi ≤
        prodRangeR d (fun t => levelBeta_si (j0 + 1 + t)) *
          (ofNat 513 * sumRangeR d (fun t => stepErr (j0 + 1 + t))) := by
  have hρ_ge1 : (1 : EReal) ≤ ofNat ρ_nat := by rw [← ofNat_one]; exact ofNat_le_iff.mpr hρ
  intro d
  induction d with
  | zero =>
    intro Z_lo Z_hi hlo hWlo hWhi hasp
    rw [Nat.add_zero] at hWhi ⊢
    have hM_pos : 1 ≤ levelM j0 := pow2_pos_si _
    have hW_nn : 0 ≤ Z_hi - Z_lo := le_trans (ofNat_nonneg _) hWlo
    have hZhi_nn : 0 ≤ Z_hi := by grind
    have hzero : syrShortNatDens (BadOrbit (ρ_nat * 2 ^ u0)) (levelM j0) Z_lo Z_hi = 0 := by
      unfold syrShortNatDens
      suffices hs : sumRangeR (5 * levelM j0 / 2 + 1) (fun r => sumRangeR (3 ^ levelM j0) (fun w =>
          ofNat (fixedShiftCount (levelM j0) r w) *
            ofNat (oddResCountInt (BadOrbit (ρ_nat * 2 ^ u0)) (levelM j0)
              (natFloor (ofNat (3 ^ levelM j0) * Z_lo * inv (ofNat (2 ^ r))))
              (natFloor (ofNat (3 ^ levelM j0) * Z_hi * inv (ofNat (2 ^ r)))) w))) = 0 by
        rw [hs, EReal.mul_zero]
      rw [sumRangeR_congr (g := fun _ => (0 : EReal)) (fun r _ => ?_), sumRangeR_zero_fn]
      by_cases hMr : levelM j0 ≤ r
      · have hY_lt : ofNat (3 ^ levelM j0) * Z_hi * inv (ofNat (2 ^ r)) < ofNat (ρ_nat * 2 ^ u0) := by
          have h2rp : (0 : EReal) < ofNat (2 ^ r) := ofNat_pos (pow2_pos_si r)
          have hc2r := mul_inv_cancel (ne_of_lt h2rp).symm
          have h3lt : 3 ^ levelM j0 < 2 ^ levelM j0 * 2 ^ r := by
            have hlt1 : 3 ^ levelM j0 < 4 ^ levelM j0 := by
              have hgen : ∀ k, 1 ≤ k → 3 ^ k < 4 ^ k := fun k hk => by
                induction k with
                | zero => omega
                | succ k ihk =>
                  cases k with
                  | zero => decide
                  | succ k' =>
                    have h1 := ihk (by omega)
                    rw [Nat.pow_succ 3, Nat.pow_succ 4]
                    have h2 := Nat.mul_lt_mul_of_pos_right h1 (by decide : 0 < 3)
                    have h3 : 4 ^ (k' + 1) * 3 < 4 ^ (k' + 1) * 4 := Nat.mul_lt_mul_of_pos_left (by decide) (Nat.pow_pos (by decide))
                    exact Nat.lt_trans h2 h3
              exact hgen _ hM_pos
            have h2 : 4 ^ levelM j0 = 2 ^ levelM j0 * 2 ^ levelM j0 := by
              rw [show (4 : Nat) = 2 * 2 by decide, Nat.mul_pow]
            have h3 : 2 ^ levelM j0 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hMr
            rw [h2] at hlt1; exact Nat.lt_of_lt_of_le hlt1 (Nat.mul_le_mul_left _ h3)
          have h3ltR : ofNat (3 ^ levelM j0) * inv (ofNat (2 ^ r)) < ofNat (2 ^ levelM j0) := by
            have hR : ofNat (3 ^ levelM j0) < ofNat (2 ^ levelM j0) * ofNat (2 ^ r) := by
              rw [← ofNat_mul]
              exact Classical.byContradiction fun hge => by
                have := ofNat_le_iff.mp (EReal.not_lt.mp hge); omega
            have hm := mul_lt_mul_of_pos_right hR (inv_pos h2rp)
            rwa [EReal.mul_assoc, hc2r, EReal.mul_one] at hm
          have hZhi_le : Z_hi ≤ ofNat (ρ_nat * 2 ^ (2 ^ (j0 + 1))) := by
            rw [ofNat_mul]; exact le_trans hasp (mul_le_mul_of_nonneg_left hWhi (ofNat_nonneg ρ_nat))
          have h1 : ofNat (3 ^ levelM j0) * Z_hi * inv (ofNat (2 ^ r)) =
              (ofNat (3 ^ levelM j0) * inv (ofNat (2 ^ r))) * Z_hi := by
            clear herr_bd hstepErr_nn; grind
          rw [h1]
          have h2 := lt_of_le_of_lt
            (mul_le_mul_of_nonneg_left hZhi_le (mul_nonneg (ofNat_nonneg _) (inv_nonneg (le_of_lt h2rp))))
            (mul_lt_mul_of_pos_right h3ltR (ofNat_pos (Nat.mul_pos (by omega) (pow2_pos_si _))))
          have hpow : ofNat (2 ^ levelM j0) * ofNat (ρ_nat * 2 ^ (2 ^ (j0 + 1))) ≤ ofNat (ρ_nat * 2 ^ u0) := by
            rw [← ofNat_mul]; apply ofNat_le_iff.mpr
            have hrew : 2 ^ levelM j0 * (ρ_nat * 2 ^ (2 ^ (j0 + 1))) = ρ_nat * 2 ^ (2 ^ (j0 + 1) + levelM j0) := by
              rw [Nat.pow_add 2 (2 ^ (j0 + 1)) (levelM j0)]; ac_rfl
            rw [hrew]; exact Nat.mul_le_mul_left ρ_nat (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hu0)
          exact lt_of_lt_of_le h2 hpow
        have hfl_lt : natFloor (ofNat (3 ^ levelM j0) * Z_hi * inv (ofNat (2 ^ r))) < ρ_nat * 2 ^ u0 :=
          Classical.byContradiction fun hge => by
            have hY_nn : 0 ≤ ofNat (3 ^ levelM j0) * Z_hi * inv (ofNat (2 ^ r)) :=
              mul_nonneg (mul_nonneg (ofNat_nonneg _) hZhi_nn) (inv_nonneg (ofNat_nonneg _))
            exact EReal.not_le.mpr hY_lt (le_trans (ofNat_le_iff.mpr (by omega)) (ofNat_natFloor_le hY_nn))
        have hcnt0 : ∀ w, oddResCountInt (BadOrbit (ρ_nat * 2 ^ u0)) (levelM j0)
            (natFloor (ofNat (3 ^ levelM j0) * Z_lo * inv (ofNat (2 ^ r))))
            (natFloor (ofNat (3 ^ levelM j0) * Z_hi * inv (ofNat (2 ^ r)))) w = 0 := fun w => by
          unfold oddResCountInt
          have hU0 : ∀ N, N < ρ_nat * 2 ^ u0 → oddResCount (BadOrbit (ρ_nat * 2 ^ u0)) (levelM j0) N w = 0 := fun N => by
            induction N with
            | zero => intro _; rfl
            | succ N ihN =>
              intro hlt; unfold oddResCount; simp only [countPred]
              have hnot : ¬ ((N + 1) % 2 = 1 ∧ BadOrbit (ρ_nat * 2 ^ u0) (N + 1) ∧ (N + 1) % 3 ^ levelM j0 = w) := fun hc => by
                have h0 := hc.2.1 0; simp only [iter] at h0; omega
              simp only [hnot, ↓reduceIte, Nat.add_zero]; exact ihN (by omega)
          rw [hU0 _ hfl_lt, Nat.zero_sub]
        rw [sumRangeR_congr (g := fun _ => (0 : EReal)) (fun w _ => by rw [hcnt0 w, ofNat_zero, EReal.mul_zero]),
            sumRangeR_zero_fn]
      · have hf0 : ∀ w, fixedShiftCount (levelM j0) r w = 0 := fun w => by
          have hsub : ∀ s m u, s < m → fixedShiftCount m s u = 0 := by
            intro s; induction s with
            | zero => intro m u h; cases m with | zero => omega | succ m' => rfl
            | succ s ihs =>
              intro m u h; cases m with
              | zero => omega
              | succ m' => rw [fixedShiftCount_succ, ihs (m' + 1) _ (by omega), ihs m' _ (by omega)]; simp
          exact hsub r (levelM j0) w (by omega)
        rw [sumRangeR_congr (g := fun _ => (0 : EReal)) (fun w _ => by rw [hf0 w, ofNat_zero, EReal.zero_mul]),
            sumRangeR_zero_fn]
    rw [hzero, sumRangeR_zero, EReal.mul_zero, EReal.mul_zero]; exact le_refl 0
  | succ d ih =>
    intro Z_lo Z_hi hlo hWlo hWhi hasp
    let j := j0 + (d + 1)
    have hj11 : 11 ≤ j := by dsimp only [j]; omega
    let P_prev := prodRangeR d (fun t => levelBeta_si (j0 + 1 + t))
    let S_prev := ofNat 513 * sumRangeR d (fun t => stepErr (j0 + 1 + t))
    have hP_ge1 : (1 : EReal) ≤ P_prev := by
      have hgen : ∀ L : Nat, (1 : EReal) ≤ prodRangeR L (fun t => levelBeta_si (j0 + 1 + t)) := fun L => by
        induction L with
        | zero => exact le_refl 1
        | succ L ihL =>
          unfold prodRangeR
          have h1 := mul_le_mul ihL (levelBeta_ge_one_si (j0 + 1 + L)) (le_of_lt zero_lt_one) (le_trans (le_of_lt zero_lt_one) ihL)
          rwa [EReal.one_mul] at h1
      exact hgen d
    have hP_nn : 0 ≤ P_prev := le_trans (le_of_lt zero_lt_one) hP_ge1
    have hS_nn : 0 ≤ S_prev := mul_nonneg (ofNat_nonneg 513) (sumRangeR_nonneg fun t _ => hstepErr_nn _)
    have hbase_j : ∀ Z0_lo Z0_hi, 0 ≤ Z0_lo → ofNat (2 ^ (2 ^ (j - 1))) ≤ Z0_hi - Z0_lo →
        Z0_hi - Z0_lo ≤ ofNat (2 ^ (2 ^ j)) → Z0_hi ≤ ofNat ρ_nat * (Z0_hi - Z0_lo) →
        syrShortNatDens (BadOrbit (ρ_nat * 2 ^ u0)) (levelM j) Z0_lo Z0_hi ≤
          levelAlpha j * (P_prev * S_prev) + stepErr j := fun Z0_lo Z0_hi hlo0 hWlo0 hWhi0 hasp0 =>
      short_handoff_step herr_bd hj11 hρ_ge1 (mul_nonneg hP_nn hS_nn) (fun Z1_lo Z1_hi hlo1 hWlo1 hWhi1 hasp1 => by
        have hjm1 : j - 1 = j0 + d := by dsimp only [j]; omega
        have hjm2 : j - 2 = j0 + d - 1 := by dsimp only [j]; omega
        have hj_eq : j = j0 + d + 1 := by dsimp only [j]; omega
        rw [hjm1]; rw [hjm2] at hWlo1; rw [hj_eq] at hWhi1
        exact ih Z1_lo Z1_hi hlo1 hWlo1 hWhi1 hasp1) hlo0 hWlo0 hWhi0 hasp0
    have hα_ge1 : (1 : EReal) ≤ levelAlpha j := levelAlpha_ge_one_si j
    have hα_nn : 0 ≤ levelAlpha j := le_trans (le_of_lt zero_lt_one) hα_ge1
    have hWhi_512 : Z_hi - Z_lo ≤ ofNat (2 ^ (2 ^ j + (16 * 32) * 2 ^ (j - 9))) := by
      have hpow : 2 ^ j + (16 * 32) * 2 ^ (j - 9) = 2 ^ (j + 1) := by
        have h1 : (16 * 32) * 2 ^ (j - 9) = 2 ^ j := by
          rw [show (16 * 32 : Nat) = 2 ^ 9 by decide, ← Nat.pow_add, show 9 + (j - 9) = j by omega]
        rw [h1, Nat.pow_succ]; omega
      rwa [hpow]
    have hstep_w := short_within_level_step hstepErr_nn herr_bd hj11 hρ_ge1
      (add_nonneg_si (mul_nonneg hα_nn (mul_nonneg hP_nn hS_nn)) (hstepErr_nn j))
      hbase_j (16 * 32) (by decide) Z_lo Z_hi hlo hWlo hWhi_512 hasp
    have hpow_a512 : (levelAlpha j) ^ (16 * 32) = alpha512_si j := pow_mul_si (levelAlpha j) 16 32
    rw [hpow_a512] at hstep_w
    refine le_trans hstep_w ?_
    unfold prodRangeR; rw [sumRangeR_succ]; dsimp only
    have hjt : j0 + 1 + d = j := by dsimp only [j]; omega
    rw [hjt]
    conv => rhs; arg 2; rw [EReal.mul_add]
    have hα513 : alpha512_si j * levelAlpha j = levelBeta_si j := rfl
    have hα512_nn : 0 ≤ alpha512_si j := le_trans (le_of_lt zero_lt_one) (alpha512_ge_one_si j)
    have hα512_le : alpha512_si j ≤ levelBeta_si j := by
      have h1 := mul_le_mul_of_nonneg_left hα_ge1 hα512_nn
      rwa [EReal.mul_one, hα513] at h1
    have h513e : (ofNat 513 : EReal) = 1 + ofNat (16 * 32) := by rw [← ofNat_one, ← ofNat_add]
    have hterm_err : alpha512_si j * stepErr j + ofNat (16 * 32) * alpha512_si j * stepErr j ≤
        P_prev * levelBeta_si j * (ofNat 513 * stepErr j) := by
      have h1 : alpha512_si j * stepErr j + ofNat (16 * 32) * alpha512_si j * stepErr j =
          alpha512_si j * (ofNat 513 * stepErr j) := by rw [h513e]; clear ih herr_bd hstepErr_nn hbase_j hstep_w; grind
      rw [h1]
      have h2 : alpha512_si j ≤ P_prev * levelBeta_si j := by
        have hm' := mul_le_mul_of_nonneg_right hP_ge1 (le_trans (le_of_lt zero_lt_one) (levelBeta_ge_one_si j))
        rw [EReal.one_mul] at hm'; exact le_trans hα512_le hm'
      exact mul_le_mul_of_nonneg_right h2 (mul_nonneg (ofNat_nonneg 513) (hstepErr_nn j))
    have hmain : alpha512_si j * (levelAlpha j * (P_prev * S_prev)) = P_prev * levelBeta_si j * S_prev := by
      rw [← EReal.mul_assoc, hα513]; clear ih herr_bd hstepErr_nn hbase_j hstep_w hterm_err; grind
    have hR_rew : P_prev * levelBeta_si j * (S_prev + ofNat 513 * stepErr j) =
        P_prev * levelBeta_si j * S_prev + P_prev * levelBeta_si j * (ofNat 513 * stepErr j) :=
      EReal.mul_add _ _ _
    have hL_rew : alpha512_si j * (levelAlpha j * (P_prev * S_prev) + stepErr j) + ofNat (16 * 32) * alpha512_si j * stepErr j =
        P_prev * levelBeta_si j * S_prev + (alpha512_si j * stepErr j + ofNat (16 * 32) * alpha512_si j * stepErr j) := by
      rw [EReal.mul_add, hmain]; clear ih herr_bd hstepErr_nn hbase_j hstep_w hterm_err; grind
    change alpha512_si j * (levelAlpha j * (P_prev * S_prev) + stepErr j) + ofNat (16 * 32) * alpha512_si j * stepErr j ≤
      P_prev * levelBeta_si j * (S_prev + ofNat 513 * stepErr j)
    rw [hL_rew, hR_rew]
    exact EReal.add_le_add (le_refl _) hterm_err

/-- **UNIVERSAL ODD-INTEGER SHORT-INTERVAL QUASI-POLYNOMIAL BOUND (`badOrbit_odd_short_interval_quasipoly_pow2`)**:
    There exist universal `C, c > 0` such that for EVERY `j0 ≥ 10`, `u0 ≥ 2^(j0+1) + levelM j0`,
    `ρ_nat ≥ 1`, `X : Nat`, `H ≥ 1` with `X + H ≤ ρ_nat * H`:
      `oddCountPredInt (BadOrbit (ρ_nat * 2^u0)) X (X + H) / H ≤ C * exp(-c * j0^2)`! -/
theorem badOrbit_odd_short_interval_quasipoly_pow2 :
    ∃ C c : EReal, 0 < C ∧ 0 < c ∧
      ∀ j0 u0 ρ_nat X H : Nat, 10 ≤ j0 → 2 ^ (j0 + 1) + levelM j0 ≤ u0 →
        1 ≤ ρ_nat → 1 ≤ H → X + H ≤ ρ_nat * H →
        ofNat (oddCountPredInt (BadOrbit (ρ_nat * 2 ^ u0)) X (X + H)) / ofNat H ≤
          C * eexp (-(c * ofNat (j0 * j0))) := by
  obtain ⟨C_tv, c_tv, hCtv_pos, hctv_pos, htv_qp⟩ := syrFixedTVTrunc_uniform_quasipoly_unconditional
  let c_q : EReal := if c_tv / ofNat 36 ≤ inv (ofNat 64) then c_tv / ofNat 36 else inv (ofNat 64)
  have hcq_pos : 0 < c_q := by
    dsimp only [c_q]; split
    · exact div_pos hctv_pos (ofNat_pos (by decide : 0 < 36))
    · exact inv_pos (ofNat_pos (by decide : 0 < 64))
  have hcq_le_tv : c_q ≤ c_tv / ofNat 36 := by
    dsimp only [c_q]; split; exact le_refl _; exact le_of_lt (EReal.not_le.mp ‹_›)
  have hcq_le_64 : c_q ≤ inv (ofNat 64) := by
    dsimp only [c_q]; split; assumption; exact le_refl _
  let C_step : EReal := ofNat 6 * C_tv + ofNat 135 * eexp (c_q * ofNat 256)
  have hCstep_pos : 0 < C_step := add_pos_si (mul_pos (ofNat_pos (by decide)) hCtv_pos)
    (mul_pos (ofNat_pos (by decide)) (eexp_pos _))
  let stepErr : Nat → EReal := fun j => C_step * eexp (-(c_q * ofNat (j * j)))
  have hstepErr_nn : ∀ j, 0 ≤ stepErr j := fun j => mul_nonneg (le_of_lt hCstep_pos) (le_of_lt (eexp_pos _))
  have herr_bd : ∀ j M1 mTot R n0 : Nat, 11 ≤ j → 2 ^ (j - 7) ≤ M1 → M1 ≤ mTot → 2 ^ (j - 7) ≤ n0 →
      ofNat 6 * syrFixedTVTrunc M1 mTot R + ofNat 135 * (ofNat 3125 / ofNat 3456) ^ (n0 / 3) ≤ stepErr j := by
    intro j M1 mTot R n0 hj hM1_ge hMm hn0_ge
    have hM1_2 : 2 ≤ M1 := Nat.le_trans (by decide : 2 ≤ 2 ^ 4)
      (Nat.le_trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 4 ≤ j - 7)) hM1_ge)
    have hT1 : ofNat 6 * syrFixedTVTrunc M1 mTot R ≤ ofNat 6 * C_tv * eexp (-(c_q * ofNat (j * j))) := by
      have h1 := htv_qp M1 mTot R hM1_2 hMm
      have hlnM1 : ofNat j * inv (ofNat 6) ≤ eln (ofNat M1) := by
        have h2p : (0 : EReal) < ofNat 2 := ofNat_pos (by decide)
        have h2pow : (ofNat (2 ^ (j - 7)) : EReal) = (ofNat 2) ^ (j - 7) := ofNat_pow_si 2 (j - 7)
        have hln1 : eln (ofNat (2 ^ (j - 7))) ≤ eln (ofNat M1) :=
          eln_mono (ofNat_pos (pow2_pos_si _)) (ofNat_le_iff.mpr hM1_ge)
        rw [h2pow, eln_pow h2p (j - 7)] at hln1
        have hln2 : ofNat (j - 7) * ((1 : EReal) / ofNat 2) ≤ ofNat (j - 7) * eln (ofNat 2) :=
          mul_le_mul_of_nonneg_left eln2_ge_half_si (ofNat_nonneg _)
        have hj3 : ofNat j * inv (ofNat 6) ≤ ofNat (j - 7) * ((1 : EReal) / ofNat 2) := by
          have hnat : j ≤ 3 * (j - 7) := by omega
          have hR := ofNat_le_iff.mpr hnat; rw [ofNat_mul] at hR
          have h6p : (0 : EReal) < ofNat 6 := ofNat_pos (by decide)
          have h2p' : (0 : EReal) < ofNat 2 := ofNat_pos (by decide)
          have hc6 := mul_inv_cancel (ne_of_lt h6p).symm
          have hc2 := mul_inv_cancel (ne_of_lt h2p').symm
          have h6e : (ofNat 6 : EReal) = ofNat 3 * ofNat 2 := by rw [← ofNat_mul]
          have hm := mul_le_mul_of_nonneg_right hR (inv_nonneg (le_of_lt h6p))
          have hR2 : ofNat 3 * ofNat (j - 7) * inv (ofNat 6) = ofNat (j - 7) * ((1 : EReal) / ofNat 2) := by
            rw [div_eq_mul_inv]; rw [h6e] at hc6 ⊢; clear htv_qp h1 hln1 hln2 hm; grind
          rwa [hR2] at hm
        exact le_trans hj3 (le_trans hln2 hln1)
      have hsq : c_q * ofNat (j * j) ≤ c_tv * eln (ofNat M1) * eln (ofNat M1) := by
        have hj6_nn : (0 : EReal) ≤ ofNat j * inv (ofNat 6) := mul_nonneg (ofNat_nonneg j) (inv_nonneg (ofNat_nonneg 6))
        have hsq1 := mul_le_mul hlnM1 hlnM1 hj6_nn (le_trans hj6_nn hlnM1)
        have h36 : (ofNat j * inv (ofNat 6)) * (ofNat j * inv (ofNat 6)) = ofNat (j * j) * inv (ofNat 36) := by
          have h6p : (0 : EReal) < ofNat 6 := ofNat_pos (by decide)
          have h36p : (0 : EReal) < ofNat 36 := ofNat_pos (by decide)
          have hc6 := mul_inv_cancel (ne_of_lt h6p).symm
          have hc36 := mul_inv_cancel (ne_of_lt h36p).symm
          have h36e : (ofNat 36 : EReal) = ofNat 6 * ofNat 6 := by rw [← ofNat_mul]
          rw [ofNat_mul]; rw [h36e] at hc36 ⊢; clear htv_qp h1 hlnM1 hsq1; grind
        rw [h36] at hsq1
        have h2 := mul_le_mul_of_nonneg_left hsq1 (le_of_lt hctv_pos)
        have h3 := mul_le_mul_of_nonneg_right hcq_le_tv (ofNat_nonneg (j * j))
        rw [div_eq_mul_inv] at h3
        have hassoc : c_tv * (ofNat (j * j) * inv (ofNat 36)) = c_tv * inv (ofNat 36) * ofNat (j * j) := by
          clear htv_qp h1 hlnM1 hsq1 h2 h3; grind
        have hassoc2 : c_tv * (eln (ofNat M1) * eln (ofNat M1)) = c_tv * eln (ofNat M1) * eln (ofNat M1) := by
          clear htv_qp h1 hlnM1 hsq1 h2 h3; grind
        rw [hassoc, hassoc2] at h2
        exact le_trans h3 h2
      have hexp : eexp (-(c_tv * eln (ofNat M1) * eln (ofNat M1))) ≤ eexp (-(c_q * ofNat (j * j))) :=
        eexp_mono (by clear htv_qp h1 hlnM1; grind)
      have hcomb := le_trans h1 (mul_le_mul_of_nonneg_left hexp (le_of_lt hCtv_pos))
      have h6 := mul_le_mul_of_nonneg_left hcomb (ofNat_nonneg 6)
      rwa [← EReal.mul_assoc] at h6
    have hT2 : ofNat 135 * (ofNat 3125 / ofNat 3456) ^ (n0 / 3) ≤
        ofNat 135 * eexp (c_q * ofNat 256) * eexp (-(c_q * ofNat (j * j))) := by
      rw [EReal.mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (ofNat_nonneg 135)
      by_cases hj16 : 16 ≤ j
      · have h1 := ratio_3125_3456_le_inv_pow2_si n0
        have hge_sq : j * j ≤ n0 := Nat.le_trans (pow2_ge_sq_of_ge16_si j hj16) hn0_ge
        have h24 : j * j / 24 ≤ n0 / 24 := Nat.div_le_div_right hge_sq
        have h2 : inv (ofNat (2 ^ (n0 / 24))) ≤ inv (ofNat (2 ^ (j * j / 24))) :=
          inv_le_inv (ofNat_pos (pow2_pos_si _)) (ofNat_le_iff.mpr (Nat.pow_le_pow_right (by decide : 1 ≤ 2) h24))
        have he_le : eexp (c_q * ofNat (j * j)) ≤ ofNat (2 ^ (j * j / 24)) := by
          have h2p : (0 : EReal) < ofNat 2 := ofNat_pos (by decide)
          have hln_pow : eln (ofNat (2 ^ (j * j / 24))) = ofNat (j * j / 24) * eln (ofNat 2) := by
            rw [ofNat_pow_si, eln_pow h2p]
          have hln_ge : c_q * ofNat (j * j) ≤ eln (ofNat (2 ^ (j * j / 24))) := by
            rw [hln_pow]
            have ha := mul_le_mul_of_nonneg_right hcq_le_64 (ofNat_nonneg (j * j))
            have hb : inv (ofNat 64) * ofNat (j * j) ≤ ofNat (j * j / 24) * ((1 : EReal) / ofNat 2) := by
              have hnat : j * j ≤ 32 * (j * j / 24) := by
                have hjj : 256 ≤ j * j := Nat.mul_le_mul hj16 hj16
                have hdm := Nat.div_add_mod (j * j) 24
                have hmod := Nat.mod_lt (j * j) (by decide : 0 < 24)
                omega
              have hR := ofNat_le_iff.mpr hnat; rw [ofNat_mul 32] at hR
              have h64p : (0 : EReal) < ofNat 64 := ofNat_pos (by decide)
              have h2p' : (0 : EReal) < ofNat 2 := ofNat_pos (by decide)
              have hc64 := mul_inv_cancel (ne_of_lt h64p).symm
              have hc2 := mul_inv_cancel (ne_of_lt h2p').symm
              have h64e : (ofNat 64 : EReal) = ofNat 32 * ofNat 2 := by rw [← ofNat_mul]
              have hm := mul_le_mul_of_nonneg_right hR (inv_nonneg (le_of_lt h64p))
              have hR2 : ofNat 32 * ofNat (j * j / 24) * inv (ofNat 64) = ofNat (j * j / 24) * ((1 : EReal) / ofNat 2) := by
                rw [div_eq_mul_inv]; rw [h64e] at hc64 ⊢; clear htv_qp hT1 h1 h2 hm; grind
              rw [EReal.mul_comm (inv (ofNat 64))]
              rwa [hR2] at hm
            have hc := mul_le_mul_of_nonneg_left eln2_ge_half_si (ofNat_nonneg (j * j / 24))
            exact le_trans ha (le_trans hb hc)
          have hm := eexp_mono hln_ge
          rwa [eexp_eln (ofNat_pos (pow2_pos_si _))] at hm
        have hinv_e : inv (ofNat (2 ^ (j * j / 24))) ≤ eexp (-(c_q * ofNat (j * j))) := by
          have h1' := inv_le_inv (eexp_pos _) he_le
          have hinv_exp : inv (eexp (c_q * ofNat (j * j))) = eexp (-(c_q * ofNat (j * j))) := by
            have hmul : eexp (c_q * ofNat (j * j)) * eexp (-(c_q * ofNat (j * j))) = 1 := by
              rw [← eexp_add]; have : c_q * ofNat (j * j) + -(c_q * ofNat (j * j)) = 0 := by clear htv_qp hT1; grind
              rw [this, eexp_zero]
            have hc := mul_inv_cancel (ne_of_lt (eexp_pos (c_q * ofNat (j * j)))).symm
            have h2' := congrArg (· * inv (eexp (c_q * ofNat (j * j)))) hmul
            clear htv_qp hT1 h1 h2 he_le h1' hmul; grind
          rwa [hinv_exp] at h1'
        have hge1 : (1 : EReal) ≤ eexp (c_q * ofNat 256) := by
          rw [← eexp_zero]; exact eexp_mono (mul_nonneg (le_of_lt hcq_pos) (ofNat_nonneg 256))
        have h3 := mul_le_mul_of_nonneg_right hge1 (le_of_lt (eexp_pos (-(c_q * ofNat (j * j)))))
        rw [EReal.one_mul] at h3
        exact le_trans h1 (le_trans h2 (le_trans hinv_e h3))
      · have hr_le1 : (ofNat 3125 / ofNat 3456) ^ (n0 / 3) ≤ 1 := by
          have h1 : ofNat 3125 / ofNat 3456 ≤ 1 := by
            rw [div_le_iff (ofNat_pos (by decide : 0 < 3456)), EReal.one_mul]; exact ofNat_le_iff.mpr (by decide)
          have h2 := pow_mono_si (div_nonneg (ofNat_nonneg 3125) (ofNat_nonneg 3456)) h1 (n0 / 3)
          rwa [one_pow_si] at h2
        refine le_trans hr_le1 ?_
        rw [← eexp_add, ← eexp_zero]
        apply eexp_mono
        have hj256 : j * j ≤ 256 := by
          have : j ≤ 15 := by omega
          exact Nat.le_trans (Nat.mul_le_mul this this) (by decide)
        have hmul := mul_le_mul_of_nonneg_left (ofNat_le_iff.mpr hj256) (le_of_lt hcq_pos)
        clear htv_qp hT1 hr_le1; grind
    have hsum := EReal.add_le_add hT1 hT2
    dsimp only [stepErr, C_step]
    rwa [← EReal.add_mul] at hsum
  -- Geometric sum bound on `∑_{t < d} stepErr (j0 + 1 + t) ≤ C_sum * eexp (-(c_q * j0^2))`!
  let q_geo : EReal := eexp (-(ofNat 20 * c_q))
  have hq_pos : 0 < q_geo := eexp_pos _
  have hq_lt1 : q_geo < 1 := by
    have h1 : 0 < ofNat 20 * c_q := mul_pos (ofNat_pos (by decide)) hcq_pos
    have h2 : (1 : EReal) < eexp (ofNat 20 * c_q) :=
      lt_of_lt_of_le (by clear htv_qp herr_bd; grind : (1 : EReal) < 1 + ofNat 20 * c_q) (one_add_le_eexp_si _)
    have hprod : q_geo * eexp (ofNat 20 * c_q) = 1 := by
      dsimp only [q_geo]; rw [← eexp_add]; have : -(ofNat 20 * c_q) + ofNat 20 * c_q = 0 := by clear htv_qp herr_bd; grind
      rw [this, eexp_zero]
    exact Classical.byContradiction fun hge => by
      have hq1 : 1 ≤ q_geo := EReal.not_lt.mp hge
      have h4 := mul_le_mul_of_nonneg_right hq1 (le_of_lt (eexp_pos (ofNat 20 * c_q)))
      rw [EReal.one_mul, hprod] at h4
      exact EReal.not_le.mpr h2 h4
  let C_sum : EReal := C_step * inv (1 - q_geo)
  have hCsum_pos : 0 < C_sum := mul_pos hCstep_pos (inv_pos (by clear htv_qp herr_bd; grind : 0 < 1 - q_geo))
  have hsum_err_le : ∀ j0 d : Nat, 10 ≤ j0 →
      sumRangeR d (fun t => stepErr (j0 + 1 + t)) ≤ C_sum * eexp (-(c_q * ofNat (j0 * j0))) := by
    intro j0 d hj0
    have hpt : ∀ t, t < d → stepErr (j0 + 1 + t) ≤ (C_step * eexp (-(c_q * ofNat (j0 * j0)))) * q_geo ^ t := fun t _ => by
      dsimp only [stepErr, q_geo]
      rw [eexp_pow_nat_si, EReal.mul_assoc, ← eexp_add]
      apply mul_le_mul_of_nonneg_left _ (le_of_lt hCstep_pos)
      apply eexp_mono
      have hsq : j0 * j0 + 20 * t ≤ (j0 + 1 + t) * (j0 + 1 + t) := by
        have h1 : 20 * t ≤ 2 * j0 * t := Nat.mul_le_mul_right t (by omega)
        have h2 : (j0 + 1 + t) * (j0 + 1 + t) = j0 * j0 + 2 * j0 * (1 + t) + (1 + t) * (1 + t) := by grind
        have h3 : 2 * j0 * t ≤ 2 * j0 * (1 + t) := Nat.mul_le_mul_left (2 * j0) (by omega)
        omega
      have hR := mul_le_mul_of_nonneg_left (ofNat_le_iff.mpr hsq) (le_of_lt hcq_pos)
      rw [ofNat_add, ofNat_mul 20 t] at hR; clear htv_qp herr_bd; grind
    refine le_trans (sumRangeR_le hpt) ?_
    rw [sumRangeR_mul_left]
    have hgeo : sumRangeR d (fun t => q_geo ^ t) ≤ inv (1 - q_geo) := by
      have h1q_pos : 0 < 1 - q_geo := by clear htv_qp herr_bd hpt; grind
      have hc := mul_inv_cancel (ne_of_lt h1q_pos).symm
      have htele : ∀ L : Nat, (1 - q_geo) * sumRangeR L (fun t => q_geo ^ t) = 1 - q_geo ^ L := fun L => by
        clear htv_qp herr_bd hpt
        induction L with
        | zero => rw [sumRangeR_zero, EReal.mul_zero]; change 0 = 1 - (1 : EReal); grind
        | succ k ihk =>
          rw [sumRangeR_succ, EReal.mul_add, ihk]
          change 1 - q_geo ^ k + (1 - q_geo) * q_geo ^ k = 1 - q_geo ^ k * q_geo; grind
      have h1 : (1 - q_geo) * sumRangeR d (fun t => q_geo ^ t) ≤ 1 := by
        rw [htele d]; have hnn := pow_nonneg_si (le_of_lt hq_pos) d; clear htv_qp herr_bd hpt htele; grind
      have hm := mul_le_mul_of_nonneg_right h1 (inv_nonneg (le_of_lt h1q_pos))
      clear htv_qp herr_bd hpt htele h1; grind
    have hm := mul_le_mul_of_nonneg_left hgeo (mul_nonneg (le_of_lt hCstep_pos) (le_of_lt (eexp_pos (-(c_q * ofNat (j0 * j0))))))
    dsimp only [C_sum]; clear htv_qp herr_bd hpt hgeo; grind
  -- Assemble the FINAL TOP STEP (`M = 0 → M1 = levelM j_top`)!
  let C_odd : EReal := ofNat 2 * (ofNat 2 * (ofNat 513 * C_sum)) + C_step
  have hCodd_pos : 0 < C_odd := add_pos_si
    (mul_pos (ofNat_pos (by decide)) (mul_pos (ofNat_pos (by decide)) (mul_pos (ofNat_pos (by decide)) hCsum_pos)))
    hCstep_pos
  refine ⟨C_odd, c_q, hCodd_pos, hcq_pos, fun j0 u0 ρ_nat X H hj0 hu0 hρ hH hasp_nat => ?_⟩
  rw [← syrShortNatDens_zero (BadOrbit (ρ_nat * 2 ^ u0)) X H]
  by_cases hH_small : H < 2 ^ (2 ^ (j0 + 1))
  · -- Every `n ≤ X + H` satisfies `n ≤ ρ_nat * H < ρ_nat * 2^u0`, so `oddCountPredInt = 0`!
    have hXH_lt : X + H < ρ_nat * 2 ^ u0 := by
      have h1 : H < 2 ^ u0 := Nat.lt_of_lt_of_le hH_small (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega))
      exact Nat.lt_of_le_of_lt hasp_nat (Nat.mul_lt_mul_of_pos_left h1 (by omega))
    have hzero : oddCountPredInt (BadOrbit (ρ_nat * 2 ^ u0)) X (X + H) = 0 := by
      unfold oddCountPredInt
      have hU0 : ∀ N, N < ρ_nat * 2 ^ u0 → oddCountPred (BadOrbit (ρ_nat * 2 ^ u0)) N = 0 := fun N => by
        induction N with
        | zero => intro _; rfl
        | succ N ihN =>
          intro hlt; unfold oddCountPred; simp only [countPred]
          have hnot : ¬ ((N + 1) % 2 = 1 ∧ BadOrbit (ρ_nat * 2 ^ u0) (N + 1)) := fun hc => by
            have h0 := hc.2 0; simp only [iter] at h0; omega
          simp only [hnot, ↓reduceIte, Nat.add_zero]; exact ihN (by omega)
      rw [hU0 (X + H) hXH_lt, Nat.zero_sub]
    rw [syrShortNatDens_zero, hzero, ofNat_zero, div_eq_mul_inv, EReal.zero_mul]
    exact mul_nonneg (le_of_lt hCodd_pos) (le_of_lt (eexp_pos _))
  · -- `2^(2^(j0 + 1)) ≤ H`: pick `j_top = bitLenNat (bitLenNat H - 1) - 1 ≥ j0 + 1`!
    have hH_big : 2 ^ (2 ^ (j0 + 1)) ≤ H := by omega
    let bH := bitLenNat H - 1
    have hbH_ge : 2 ^ (j0 + 1) ≤ bH := by
      have h1 := bitLenNat_mono hH_big
      rw [bitLenNat_pow2 (2 ^ (j0 + 1))] at h1
      dsimp only [bH]; omega
    have hbH_pos : 1 ≤ bH := Nat.le_trans (pow2_pos_si _) hbH_ge
    let j_top := bitLenNat bH - 1
    have hjtop_ge : j0 + 1 ≤ j_top := by
      have h1 := bitLenNat_mono hbH_ge
      rw [bitLenNat_pow2 (j0 + 1)] at h1
      dsimp only [j_top]; omega
    have hjtop_11 : 11 ≤ j_top := by omega
    have hH_lo : 2 ^ (2 ^ j_top) ≤ H := by
      have h1 : 2 ^ j_top ≤ bH := pow2_bitLenNat_sub_one_le hbH_pos
      exact Nat.le_trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2) h1) (pow2_bitLenNat_sub_one_le hH)
    have hH_hi : H ≤ 2 ^ (2 ^ (j_top + 1)) := by
      have h1 : bH + 1 ≤ 2 ^ (j_top + 1) := by
        have hlt : bH < 2 ^ bitLenNat bH := lt_pow2_bitLenNat bH
        have hbl : bitLenNat bH = j_top + 1 := by
          have := bitLenNat_mono hbH_pos
          have hb1 : bitLenNat 1 = 1 := by rw [show (1 : Nat) = 2 ^ 0 by decide, bitLenNat_pow2]
          dsimp only [j_top]; omega
        rw [hbl] at hlt; omega
      have hH_lt : H < 2 ^ (bH + 1) := by
        have hlt := lt_pow2_bitLenNat H
        have hbl : bitLenNat H = bH + 1 := by
          have := bitLenNat_mono hH
          have hb1 : bitLenNat 1 = 1 := by rw [show (1 : Nat) = 2 ^ 0 by decide, bitLenNat_pow2]
          dsimp only [bH]; omega
        rwa [hbl] at hlt
      exact Nat.le_trans (Nat.le_of_lt hH_lt) (Nat.pow_le_pow_right (by decide : 1 ≤ 2) h1)
    let m_top := levelm j_top
    let M1_top := levelM j_top
    have hM1_ge16 : 16 ≤ M1_top := by
      dsimp only [M1_top, levelM]
      exact Nat.le_trans (by decide : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 4 ≤ j_top - 6))
    have hm_eq4M : m_top = 4 * M1_top := by
      dsimp only [m_top, M1_top, levelm, levelM]
      rw [show j_top - 4 = (j_top - 6) + 2 by omega, Nat.pow_add, Nat.mul_comm]
    have h2jtop : 2 ^ j_top = 64 * M1_top := by
      dsimp only [M1_top, levelM]
      conv => lhs; rw [show j_top = (j_top - 6) + 6 by omega, Nat.pow_add, Nat.mul_comm]
    have h2jtop1 : 2 ^ (j_top - 1) = 32 * M1_top := by
      dsimp only [M1_top, levelM]
      conv => lhs; rw [show j_top - 1 = (j_top - 6) + 5 by omega, Nat.pow_add, Nat.mul_comm]
    let d_top := j_top - j0
    have hjtop_eq : j_top = j0 + d_top := by dsimp only [d_top]; omega
    let Φ_top : EReal := ofNat 2 * (ofNat 513 * C_sum) * eexp (-(c_q * ofNat (j0 * j0)))
    have hΦtop_nn : 0 ≤ Φ_top := mul_nonneg (mul_nonneg (ofNat_nonneg 2) (mul_nonneg (ofNat_nonneg 513) (le_of_lt hCsum_pos))) (le_of_lt (eexp_pos _))
    have hsub_H : ofNat (X + H) - ofNat X = ofNat H := by rw [ofNat_add]; clear htv_qp herr_bd hsum_err_le; grind
    have hW_8 : ofNat (2 ^ (8 * (0 + m_top))) ≤ ofNat (X + H) - ofNat X := by
      rw [hsub_H]
      exact ofNat_le_iff.mpr (Nat.le_trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)) hH_lo)
    have hρ_ge1 : (1 : EReal) ≤ ofNat ρ_nat := by rw [← ofNat_one]; exact ofNat_le_iff.mpr hρ
    have hasp_R : ofNat (X + H) ≤ ofNat ρ_nat * (ofNat (X + H) - ofNat X) := by
      rw [hsub_H, ← ofNat_mul]; exact ofNat_le_iff.mpr hasp_nat
    have hcon := syrShortNatDens_step_contraction (badOrbit_S_inv_si (ρ_nat * 2 ^ u0))
      (M := 0) (m := m_top) (M1 := M1_top) (by omega) (by omega) (by omega) (by omega)
      (ofNat_nonneg X) hΦtop_nn hW_8 (fun s hs_lo hs_hi => by
        dsimp only
        have hk_eq : 0 + m_top - M1_top = 3 * M1_top := by omega
        rw [hk_eq] at hs_lo hs_hi ⊢
        have hW2_eq : ofNat (3 ^ (3 * M1_top)) * (ofNat (X + H) + inv (ofNat (2 ^ m_top)) * (ofNat (X + H) - ofNat X)) * inv (ofNat (2 ^ s)) -
              ofNat (3 ^ (3 * M1_top)) * ofNat X * inv (ofNat (2 ^ s)) =
            ofNat H * (ofNat (3 ^ (3 * M1_top)) * (1 + inv (ofNat (2 ^ m_top))) * inv (ofNat (2 ^ s))) := by
          rw [hsub_H]; clear htv_qp herr_bd hsum_err_le; grind
        have hlo_W2 : ofNat (2 ^ (2 ^ (j_top - 1))) ≤
            ofNat (3 ^ (3 * M1_top)) * (ofNat (X + H) + inv (ofNat (2 ^ m_top)) * (ofNat (X + H) - ofNat X)) * inv (ofNat (2 ^ s)) -
              ofNat (3 ^ (3 * M1_top)) * ofNat X * inv (ofNat (2 ^ s)) := by
          rw [hW2_eq]
          have h1 := mul_le_mul_of_nonneg_left (good_band_scale_lower_si (k := 3 * M1_top) (m := m_top) (s := s) hs_hi) (ofNat_nonneg H)
          refine le_trans ?_ h1
          have h2kp : (0 : EReal) < ofNat (2 ^ (3 * M1_top)) := ofNat_pos (pow2_pos_si _)
          have hc2k := mul_inv_cancel (ne_of_lt h2kp).symm
          have hpow : 2 ^ (2 ^ (j_top - 1)) * 2 ^ (3 * M1_top) ≤ 2 ^ (2 ^ j_top) := by
            rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
          have h2 := mul_le_mul_of_nonneg_right (ofNat_le_iff.mpr (Nat.le_trans hpow hH_lo)) (inv_nonneg (le_of_lt h2kp))
          rw [ofNat_mul, EReal.mul_assoc, hc2k, EReal.mul_one] at h2; exact h2
        have hhi_W2 : ofNat (3 ^ (3 * M1_top)) * (ofNat (X + H) + inv (ofNat (2 ^ m_top)) * (ofNat (X + H) - ofNat X)) * inv (ofNat (2 ^ s)) -
              ofNat (3 ^ (3 * M1_top)) * ofNat X * inv (ofNat (2 ^ s)) ≤
            ofNat (2 ^ (2 ^ (j_top + 1))) := by
          rw [hW2_eq]
          have h1 := mul_le_mul_of_nonneg_left (good_band_scale_upper_si (k := 3 * M1_top) (m := m_top) (s := s) (by omega) (by omega) hs_lo) (ofNat_nonneg H)
          have hinv1 : inv (ofNat (2 ^ (3 * M1_top / 32))) ≤ 1 := by
            have h := inv_le_inv zero_lt_one (by rw [← ofNat_one]; exact ofNat_le_iff.mpr (pow2_pos_si (3 * M1_top / 32)))
            have hi1 : inv (1 : EReal) = 1 := by have := mul_inv_cancel (ne_of_lt zero_lt_one).symm; rwa [EReal.one_mul] at this
            rwa [hi1] at h
          have h2 := mul_le_mul_of_nonneg_left hinv1 (ofNat_nonneg H); rw [EReal.mul_one] at h2
          exact le_trans h1 (le_trans h2 (ofNat_le_iff.mpr hH_hi))
        have hasp2 := short_aspect_preserved (by rw [hsub_H]; exact ofNat_nonneg H) hρ_ge1 hasp_R m_top (3 * M1_top) s
        have hlev := short_level_ind hstepErr_nn herr_bd hj0 hu0 hρ d_top _ _
          (mul_nonneg (mul_nonneg (ofNat_nonneg _) (ofNat_nonneg X)) (inv_nonneg (ofNat_nonneg _)))
          (by rw [← hjtop_eq]; exact hlo_W2) (by rw [← hjtop_eq]; exact hhi_W2) hasp2
        rw [← hjtop_eq] at hlev
        refine le_trans hlev ?_
        have hp2 := prodRangeR_levelBeta_le_two_si hj0 d_top
        have hse := hsum_err_le j0 d_top hj0
        have h1 := mul_le_mul hp2 (mul_le_mul_of_nonneg_left hse (ofNat_nonneg 513))
          (mul_nonneg (ofNat_nonneg 513) (sumRangeR_nonneg fun _ _ => hstepErr_nn _)) (ofNat_nonneg 2)
        dsimp only [Φ_top]; clear htv_qp herr_bd hsum_err_le hlev hp2 hse; grind)
    have h1m_le2 : 1 + inv (ofNat (2 ^ m_top)) ≤ ofNat 2 := by
      have hi : inv (ofNat (2 ^ m_top)) ≤ 1 := by
        have h1 := inv_le_inv zero_lt_one (by rw [← ofNat_one]; exact ofNat_le_iff.mpr (pow2_pos_si m_top))
        have hi1 : inv (1 : EReal) = 1 := by have := mul_inv_cancel (ne_of_lt zero_lt_one).symm; rwa [EReal.one_mul] at this
        rwa [hi1] at h1
      have h2e : (ofNat 2 : EReal) = 1 + 1 := by rw [← ofNat_one, ← ofNat_add]
      rw [h2e]; clear htv_qp herr_bd hsum_err_le hcon; grind
    have herr_top : ofNat 6 * syrFixedTVTrunc M1_top (0 + m_top) (5 * (0 + m_top) / 2 + 1) +
          ofNat 27 * (ofNat 3125 / ofNat 3456) ^ (m_top / 3) +
          ofNat 54 * (ofNat 3125 / ofNat 3456) ^ (M1_top / 3) +
          ofNat 54 * (ofNat 3125 / ofNat 3456) ^ ((0 + m_top - M1_top) / 3) ≤
        C_step * eexp (-(c_q * ofNat (j0 * j0))) := by
      have hr_nn : (0 : EReal) ≤ ofNat 3125 / ofNat 3456 := div_nonneg (ofNat_nonneg 3125) (ofNat_nonneg 3456)
      have hr_le1 : ofNat 3125 / ofNat 3456 ≤ 1 := by
        rw [div_le_iff (ofNat_pos (by decide : 0 < 3456)), EReal.one_mul]; exact ofNat_le_iff.mpr (by decide)
      have hmono_r : ∀ a b, a ≤ b → (ofNat 3125 / ofNat 3456) ^ (b / 3) ≤ (ofNat 3125 / ofNat 3456) ^ (a / 3) := fun a b hab => by
        have hdiv : a / 3 ≤ b / 3 := Nat.div_le_div_right hab
        rw [show b / 3 = a / 3 + (b / 3 - a / 3) by omega, pow_add_si]
        have hle := pow_mono_si hr_nn hr_le1 (b / 3 - a / 3); rw [one_pow_si] at hle
        have hm' := mul_le_mul_of_nonneg_left hle (pow_nonneg_si hr_nn (a / 3))
        rwa [EReal.mul_one] at hm'
      have hm1 := hmono_r M1_top m_top (by omega)
      have hk1 := hmono_r M1_top (0 + m_top - M1_top) (by omega)
      have h135 : (ofNat 135 : EReal) = ofNat 27 + ofNat 54 + ofNat 54 := by rw [← ofNat_add, ← ofNat_add]
      have hcomb : ofNat 27 * (ofNat 3125 / ofNat 3456) ^ (m_top / 3) +
            ofNat 54 * (ofNat 3125 / ofNat 3456) ^ (M1_top / 3) +
            ofNat 54 * (ofNat 3125 / ofNat 3456) ^ ((0 + m_top - M1_top) / 3) ≤
          ofNat 135 * (ofNat 3125 / ofNat 3456) ^ (M1_top / 3) := by
        have ha := mul_le_mul_of_nonneg_left hm1 (ofNat_nonneg 27)
        have hb := mul_le_mul_of_nonneg_left hk1 (ofNat_nonneg 54)
        rw [h135]; clear htv_qp herr_bd hsum_err_le hcon hmono_r hm1 hk1; grind
      have hM1_ge : 2 ^ (j_top - 7) ≤ M1_top := by
        dsimp only [M1_top, levelM]; exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
      have hst := herr_bd j_top M1_top (0 + m_top) (5 * (0 + m_top) / 2 + 1) M1_top hjtop_11 hM1_ge (by omega) hM1_ge
      have hmono_j : stepErr j_top ≤ C_step * eexp (-(c_q * ofNat (j0 * j0))) := by
        dsimp only [stepErr]
        apply mul_le_mul_of_nonneg_left _ (le_of_lt hCstep_pos)
        apply eexp_mono
        have hsq : j0 * j0 ≤ j_top * j_top := Nat.mul_le_mul (by omega) (by omega)
        have hm' := mul_le_mul_of_nonneg_left (ofNat_le_iff.mpr hsq) (le_of_lt hcq_pos)
        clear htv_qp herr_bd hsum_err_le hcon hmono_r hm1 hk1 hcomb hst; grind
      clear htv_qp herr_bd hsum_err_le hcon hmono_r hm1 hk1; grind
    have h1 := mul_le_mul_of_nonneg_right h1m_le2 hΦtop_nn
    dsimp only [C_odd, Φ_top] at *
    clear htv_qp herr_bd hsum_err_le; grind

end Part3

/-! ### Part 4: Headline Unconditional Short-Interval Quasi- & Super-Polynomial Theorems -/

section Part4

private theorem bitLenNat_pos_si {n : Nat} (hn : 1 ≤ n) : 1 ≤ bitLenNat n := by
  have h1 := bitLenNat_mono hn
  have hb1 : bitLenNat 1 = 1 := by rw [show (1 : Nat) = 2 ^ 0 by decide, bitLenNat_pow2]
  omega

private theorem sumRange_div_pow2_le_two_si (V X : Nat) :
    sumRange V (fun v => X / 2 ^ v) ≤ 2 * X := by
  induction V generalizing X with
  | zero => simp [sumRange]
  | succ V ih =>
    have hshift : sumRange (V + 1) (fun v => X / 2 ^ v) = X + sumRange V (fun v => (X / 2) / 2 ^ v) := by
      rw [show V + 1 = 1 + V by omega, sumRange_append_si, sumRange, sumRange, Nat.zero_add,
          Nat.pow_zero, Nat.div_one]
      congr 1
      apply sumRange_congr_si; intro v _
      rw [Nat.div_div_eq_div_mul, show 2 * 2 ^ v = 2 ^ (1 + v) by rw [Nat.add_comm, Nat.pow_succ, Nat.mul_comm]]
    rw [hshift]; have h1 := ih (X / 2); omega

/-- **HEADLINE THEOREM 1 — UNIVERSAL SHORT-INTERVAL QUASI-POLYNOMIAL COLLATZ CONTRACTION
    (`collatz_short_interval_quasipoly_unconditional`)**:
    There exist universal constants `C, c > 0` such that for **EVERY** `X : Nat`, **EVERY**
    window width `H ≥ 1`, and **EVERY** threshold `B ≥ 4`:
      `countPredInt (BadOrbit ((2 * (X / H) + 4) * B)) X (X + H) / H`
      `  ≤ C * exp(-c * (ln (bitLenNat B))^2)`! -/
theorem collatz_short_interval_quasipoly_unconditional :
    ∃ C c : EReal, 0 < C ∧ 0 < c ∧
      ∀ X H B : Nat, 1 ≤ H → 4 ≤ B →
        ofNat (countPredInt (BadOrbit ((2 * (X / H) + 4) * B)) X (X + H)) / ofNat H ≤
          C * eexp (-(c * eln (ofNat (bitLenNat B)) * eln (ofNat (bitLenNat B)))) := by
  obtain ⟨C_odd, c_q, hCodd_pos, hcq_pos, hodd_qp⟩ := badOrbit_odd_short_interval_quasipoly_pow2
  let c : EReal := c_q / ofNat 16
  have hc_pos : 0 < c := div_pos hcq_pos (ofNat_pos (by decide : 0 < 16))
  let C_small : EReal := eexp (c * eln (ofNat (2 ^ 14)) * eln (ofNat (2 ^ 14)))
  let C : EReal := ofNat 4 * C_odd + C_small
  have hC_pos : 0 < C := add_pos_si (mul_pos (ofNat_pos (by decide)) hCodd_pos) (eexp_pos _)
  refine ⟨C, c, hC_pos, hc_pos, fun X H B hH hB => ?_⟩
  let ρ_nat := 2 * (X / H) + 4
  have hρ_ge1 : 1 ≤ ρ_nat := by dsimp only [ρ_nat]; omega
  by_cases hsmall : bitLenNat B < 2 ^ 14
  · have h1 : ofNat (countPredInt (BadOrbit (ρ_nat * B)) X (X + H)) / ofNat H ≤ 1 := by
      rw [div_le_iff (ofNat_pos (by omega : 0 < H)), EReal.one_mul]
      have hle := countPredInt_le_sub (BadOrbit (ρ_nat * B)) X (X + H)
      rw [Nat.add_sub_cancel_left] at hle
      exact ofNat_le_iff.mpr hle
    have hln_mono : eln (ofNat (bitLenNat B)) ≤ eln (ofNat (2 ^ 14)) :=
      eln_mono (ofNat_pos (bitLenNat_pos_si (by omega : 1 ≤ B))) (ofNat_le_iff.mpr (Nat.le_of_lt hsmall))
    have hln_nn : 0 ≤ eln (ofNat (bitLenNat B)) := by
      have := eln_mono zero_lt_one (ofNat_le_iff.mpr (bitLenNat_pos_si (by omega : 1 ≤ B))); rwa [eln_one] at this
    have hsq := mul_le_mul_of_nonneg_left (mul_le_mul hln_mono hln_mono hln_nn (le_trans hln_nn hln_mono)) (le_of_lt hc_pos)
    have h2 : 1 ≤ C_small * eexp (-(c * eln (ofNat (bitLenNat B)) * eln (ofNat (bitLenNat B)))) := by
      dsimp only [C_small]; rw [← eexp_add, ← eexp_zero]; apply eexp_mono
      clear hodd_qp h1 hln_mono hln_nn; grind
    have hCge : C_small ≤ C := by
      dsimp only [C]; have hnn := mul_nonneg (ofNat_nonneg 4) (le_of_lt hCodd_pos); clear hodd_qp h1 h2; grind
    exact le_trans h1 (le_trans h2 (mul_le_mul_of_nonneg_right hCge (le_of_lt (eexp_pos _))))
  · -- Large `B` (`2^14 ≤ bitLenNat B`): set `u0 = bitLenNat B - 2 ≥ 2^13`, `j0 = bitLenNat u0 - 3 ≥ 11`!
    have hbig : 2 ^ 14 ≤ bitLenNat B := by omega
    let u0 := bitLenNat B - 2
    have hu0_ge : 2 ^ 12 ≤ u0 := by
      have : 2 ^ 14 = 4 * 2 ^ 12 := by decide
      dsimp only [u0]; omega
    have hu0_pos : 1 ≤ u0 := Nat.le_trans (pow2_pos_si 12) hu0_ge
    have hblu0 : 13 ≤ bitLenNat u0 := by
      have h1 := bitLenNat_mono hu0_ge; rwa [bitLenNat_pow2 12] at h1
    let j0 := bitLenNat u0 - 3
    have hj0_10 : 10 ≤ j0 := by dsimp only [j0]; omega
    have hu0_cond : 2 ^ (j0 + 1) + levelM j0 ≤ u0 := by
      have h1 : 2 ^ (bitLenNat u0 - 1) ≤ u0 := pow2_bitLenNat_sub_one_le hu0_pos
      have h2 : 2 ^ (bitLenNat u0 - 1) = 2 * 2 ^ (j0 + 1) := by
        rw [show bitLenNat u0 - 1 = (j0 + 1) + 1 by dsimp only [j0]; omega, Nat.pow_succ, Nat.mul_comm]
      have h3 : levelM j0 ≤ 2 ^ (j0 + 1) := by
        dsimp only [levelM]; exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
      omega
    have h2u01_le_B : 2 ^ (u0 + 1) ≤ B := by
      have heq : u0 + 1 = bitLenNat B - 1 := by dsimp only [u0]; omega
      rw [heq]; exact pow2_bitLenNat_sub_one_le (by omega)
    have h2u0_le_B : 2 ^ u0 ≤ B :=
      Nat.le_trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : u0 ≤ u0 + 1)) h2u01_le_B
    -- Zero-remainder dyadic even-odd expansion at `V = bitLenNat H`!
    let V := bitLenNat H
    have hXH_lt_prod : X + H < (X / H + 2) * H := by
      have hdm := Nat.div_add_mod X H
      have hmod := Nat.mod_lt X (by omega : 0 < H)
      rw [Nat.add_mul, Nat.mul_comm (X / H) H]; omega
    -- Remainder at `V` is identically `0` because `(X + H) / 2^V < X / H + 2 < ρ_nat * B`!
    have hrem0 : countPredInt (BadOrbit (ρ_nat * B)) (X / 2 ^ V) ((X + H) / 2 ^ V) = 0 := by
      apply countPredInt_zero_of_false (Nat.div_le_div_right (by omega : X ≤ X + H))
      intro n _ hn hbad
      have hH_lt : H < 2 ^ V := lt_pow2_bitLenNat H
      have h1 : X + H < 2 ^ V * (X / H + 2) := by
        have h2 := Nat.mul_lt_mul_of_pos_left hH_lt (by omega : 0 < X / H + 2)
        rw [Nat.mul_comm (X / H + 2) (2 ^ V)] at h2
        exact Nat.lt_trans hXH_lt_prod h2
      have hdiv_lt : (X + H) / 2 ^ V < X / H + 2 := Nat.div_lt_of_lt_mul h1
      have h0 := hbad 0; simp only [iter] at h0
      have hge : X / H + 2 ≤ ρ_nat * B := by
        have : ρ_nat ≤ ρ_nat * B := Nat.le_mul_of_pos_right ρ_nat (by omega)
        dsimp only [ρ_nat] at this ⊢; omega
      omega
    -- Bound every `v < V`: either `H / 2^v ≤ 2^u0` (count = 0!) or `2^u0 < H / 2^v` (apply `hodd_qp`!)
    have hv_bd : ∀ v, v < V →
        ofNat (oddCountPredInt (BadOrbit (ρ_nat * B)) (X / 2 ^ v) ((X + H) / 2 ^ v)) ≤
          (C_odd * eexp (-(c_q * ofNat (j0 * j0)))) * ofNat (2 * (H / 2 ^ v)) := by
      intro v _
      let Lv := X / 2 ^ v
      let Uv := (X + H) / 2 ^ v
      have hLUv : Lv ≤ Uv := Nat.div_le_div_right (by omega : X ≤ X + H)
      have hUv_lt : Uv < (X / H + 2) * (H / 2 ^ v + 1) := by
        have hH_lt : H < 2 ^ v * (H / 2 ^ v + 1) := by
          have hdm := Nat.div_add_mod H (2 ^ v)
          have hmod := Nat.mod_lt H (pow2_pos_si v)
          rw [Nat.mul_add, Nat.mul_one]; omega
        have h1 : X + H < 2 ^ v * ((X / H + 2) * (H / 2 ^ v + 1)) := by
          have h2 := Nat.mul_lt_mul_of_pos_left hH_lt (by omega : 0 < X / H + 2)
          have hrew : (X / H + 2) * (2 ^ v * (H / 2 ^ v + 1)) = 2 ^ v * ((X / H + 2) * (H / 2 ^ v + 1)) := by ac_rfl
          rw [hrew] at h2
          exact Nat.lt_trans hXH_lt_prod h2
        exact Nat.div_lt_of_lt_mul h1
      by_cases hHv_sm : H / 2 ^ v ≤ 2 ^ u0
      · have hUv_lt_B : Uv < ρ_nat * B := by
          have h1 : (X / H + 2) * (H / 2 ^ v + 1) ≤ (X / H + 2) * (2 * 2 ^ u0) := by
            have h2pos : 1 ≤ 2 ^ u0 := pow2_pos_si u0
            exact Nat.mul_le_mul_left _ (by omega)
          have h2 : (X / H + 2) * (2 * 2 ^ u0) = ρ_nat * 2 ^ u0 := by dsimp only [ρ_nat]; grind
          have h3 : ρ_nat * 2 ^ u0 ≤ ρ_nat * B := Nat.mul_le_mul_left ρ_nat h2u0_le_B
          omega
        have hz : oddCountPredInt (BadOrbit (ρ_nat * B)) Lv Uv = 0 := by
          unfold oddCountPredInt
          have hU0 : ∀ N, N < ρ_nat * B → oddCountPred (BadOrbit (ρ_nat * B)) N = 0 := fun N => by
            induction N with
            | zero => intro _; rfl
            | succ N ihN =>
              intro hlt; unfold oddCountPred; simp only [countPred]
              have hnot : ¬ ((N + 1) % 2 = 1 ∧ BadOrbit (ρ_nat * B) (N + 1)) := fun hc => by
                have h0 := hc.2 0; simp only [iter] at h0; omega
              simp only [hnot, ↓reduceIte, Nat.add_zero]; exact ihN (by omega)
          rw [hU0 Uv hUv_lt_B, Nat.zero_sub]
        rw [hz, ofNat_zero]
        exact mul_nonneg (mul_nonneg (le_of_lt hCodd_pos) (le_of_lt (eexp_pos _))) (ofNat_nonneg _)
      · have hHv_big : 2 ^ u0 < H / 2 ^ v := by omega
        let Hv := Uv - Lv
        have hHv_ge : H / 2 ^ v ≤ Hv := by
          have h1 : 2 ^ v * Lv ≤ X := Nat.mul_div_le X (2 ^ v)
          have h2 : X + H < 2 ^ v * (Uv + 1) := by
            have hdm := Nat.div_add_mod (X + H) (2 ^ v)
            have hmod := Nat.mod_lt (X + H) (pow2_pos_si v)
            dsimp only [Uv]; rw [Nat.mul_add, Nat.mul_one]; omega
          have h3 : H < 2 ^ v * (Hv + 1) := by
            have hrew : 2 ^ v * (Uv + 1) = 2 ^ v * Lv + 2 ^ v * (Hv + 1) := by
              rw [← Nat.mul_add]; congr 1; dsimp only [Hv]; omega
            omega
          have h4 := Nat.div_lt_of_lt_mul h3
          omega
        have hHv_le : Hv ≤ H / 2 ^ v + 1 := by
          have h1 : X < 2 ^ v * (Lv + 1) := by
            have hdm := Nat.div_add_mod X (2 ^ v)
            have hmod := Nat.mod_lt X (pow2_pos_si v)
            dsimp only [Lv]; rw [Nat.mul_add, Nat.mul_one]; omega
          have h2 : H < 2 ^ v * (H / 2 ^ v + 1) := by
            have hdm := Nat.div_add_mod H (2 ^ v)
            have hmod := Nat.mod_lt H (pow2_pos_si v)
            rw [Nat.mul_add, Nat.mul_one]; omega
          have h3 : 2 ^ v * Uv ≤ X + H := Nat.mul_div_le (X + H) (2 ^ v)
          have h4 : 2 ^ v * Hv < 2 ^ v * (H / 2 ^ v + 2) := by
            have hrew1 : 2 ^ v * Uv = 2 ^ v * Lv + 2 ^ v * Hv := by
              rw [← Nat.mul_add]; congr 1; dsimp only [Hv]; omega
            have hrew2 : 2 ^ v * (Lv + 1) + 2 ^ v * (H / 2 ^ v + 1) = 2 ^ v * Lv + 2 ^ v * (H / 2 ^ v + 2) := by
              rw [← Nat.mul_add, ← Nat.mul_add]; congr 1; omega
            omega
          have h5 := Nat.lt_of_mul_lt_mul_left h4
          omega
        have hHv_pos : 1 ≤ Hv := by have := pow2_pos_si u0; omega
        have hHv_le2 : Hv ≤ 2 * (H / 2 ^ v) := by have := pow2_pos_si u0; omega
        have hasp_v : Lv + Hv ≤ ρ_nat * Hv := by
          have hUeq : Lv + Hv = Uv := Nat.add_sub_of_le hLUv
          rw [hUeq]
          have h1 : (X / H + 2) * (H / 2 ^ v + 1) ≤ (X / H + 2) * (2 * (H / 2 ^ v)) := by
            have := pow2_pos_si u0; exact Nat.mul_le_mul_left _ (by omega)
          have h2 : (X / H + 2) * (2 * (H / 2 ^ v)) = ρ_nat * (H / 2 ^ v) := by dsimp only [ρ_nat]; grind
          have h3 : ρ_nat * (H / 2 ^ v) ≤ ρ_nat * Hv := Nat.mul_le_mul_left ρ_nat hHv_ge
          omega
        have hmono_B : oddCountPredInt (BadOrbit (ρ_nat * B)) Lv Uv ≤
            oddCountPredInt (BadOrbit (ρ_nat * 2 ^ u0)) Lv (Lv + Hv) := by
          rw [Nat.add_sub_of_le hLUv]
          unfold oddCountPredInt oddCountPred
          exact countPredInt_mono_pred (fun n _ h => ⟨h.1, fun k => Nat.le_trans (Nat.mul_le_mul_left ρ_nat h2u0_le_B) (h.2 k)⟩) hLUv
        have hqp_v := hodd_qp j0 u0 ρ_nat Lv Hv hj0_10 hu0_cond hρ_ge1 hHv_pos hasp_v
        rw [div_le_iff (ofNat_pos (by omega : 0 < Hv))] at hqp_v
        refine le_trans (ofNat_le_iff.mpr hmono_B) (le_trans hqp_v ?_)
        exact mul_le_mul_of_nonneg_left (ofNat_le_iff.mpr hHv_le2)
          (mul_nonneg (le_of_lt hCodd_pos) (le_of_lt (eexp_pos _)))
    -- Sum `hv_bd` over `v < V` via `countPredInt_even_odd_expand`!
    have hcnt_R : ofNat (countPredInt (BadOrbit (ρ_nat * B)) X (X + H)) ≤
        (ofNat 4 * C_odd * eexp (-(c_q * ofNat (j0 * j0)))) * ofNat H := by
      rw [countPredInt_even_odd_expand (badOrbit_two_inv_si (ρ_nat * B)) V X (X + H) (by omega),
          hrem0, Nat.zero_add, ← sumRangeR_ofNat_si]
      refine le_trans (sumRangeR_le hv_bd) ?_
      rw [sumRangeR_mul_left, sumRangeR_ofNat_si, ← sumRange_mul_left_si]
      have hsumH : 2 * sumRange V (fun v => H / 2 ^ v) ≤ 4 * H := by
        have := sumRange_div_pow2_le_two_si V H; omega
      have h1 := mul_le_mul_of_nonneg_left (ofNat_le_iff.mpr hsumH)
        (mul_nonneg (le_of_lt hCodd_pos) (le_of_lt (eexp_pos (-(c_q * ofNat (j0 * j0))))))
      rw [ofNat_mul 4 H] at h1
      refine le_trans h1 (le_of_eq_si ?_)
      clear hodd_qp hv_bd h1; grind
    -- Compare `c * (ln (bitLenNat B))^2 ≤ c_q * j0^2`!
    have hln_le : eln (ofNat (bitLenNat B)) ≤ ofNat (4 * j0) := by
      have hbl_le : bitLenNat B ≤ 2 ^ (4 * j0) := by
        have hlt : u0 < 2 ^ bitLenNat u0 := lt_pow2_bitLenNat u0
        have hbl : bitLenNat u0 + 1 ≤ 4 * j0 := by dsimp only [j0]; omega
        have h2lt : bitLenNat B ≤ 2 ^ (bitLenNat u0 + 1) := by
          have : 2 ^ (bitLenNat u0 + 1) = 2 * 2 ^ bitLenNat u0 := by rw [Nat.pow_succ, Nat.mul_comm]
          have : 1 ≤ 2 ^ bitLenNat u0 := pow2_pos_si _
          dsimp only [u0] at *; omega
        exact Nat.le_trans h2lt (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hbl)
      have h1 : eln (ofNat (bitLenNat B)) ≤ eln (ofNat (2 ^ (4 * j0))) :=
        eln_mono (ofNat_pos (by have := pow2_pos_si 14; omega)) (ofNat_le_iff.mpr hbl_le)
      have h2p : (0 : EReal) < ofNat 2 := ofNat_pos (by decide)
      have hln2_le1 : eln (ofNat 2) ≤ 1 := by
        have h := eln_le_sub_one h2p
        have h2e : (ofNat 2 : EReal) = 1 + 1 := by rw [← ofNat_one, ← ofNat_add]
        rw [h2e] at h; clear hodd_qp hv_bd hcnt_R; grind
      rw [ofNat_pow_si, eln_pow h2p] at h1
      have h2 := mul_le_mul_of_nonneg_left hln2_le1 (ofNat_nonneg (4 * j0))
      rw [EReal.mul_one] at h2; exact le_trans h1 h2
    have hln_nn : 0 ≤ eln (ofNat (bitLenNat B)) := by
      have := eln_mono zero_lt_one (ofNat_le_iff.mpr (by have := pow2_pos_si 14; omega : 1 ≤ bitLenNat B)); rwa [eln_one] at this
    have hexp_le : eexp (-(c_q * ofNat (j0 * j0))) ≤
        eexp (-(c * eln (ofNat (bitLenNat B)) * eln (ofNat (bitLenNat B)))) := by
      apply eexp_mono
      have hsq := mul_le_mul hln_le hln_le hln_nn (ofNat_nonneg (4 * j0))
      have h16 : ofNat (4 * j0) * ofNat (4 * j0) = ofNat 16 * ofNat (j0 * j0) := by
        rw [← ofNat_mul, ← ofNat_mul]; congr 1; ac_rfl
      rw [h16] at hsq
      have h1 := mul_le_mul_of_nonneg_left hsq (le_of_lt hc_pos)
      have h16p : (0 : EReal) < ofNat 16 := ofNat_pos (by decide)
      have hc16 := mul_inv_cancel (ne_of_lt h16p).symm
      have hc16_eq : c * (ofNat 16 * ofNat (j0 * j0)) = c_q * ofNat (j0 * j0) := by
        dsimp only [c]; rw [div_eq_mul_inv]; clear hodd_qp hv_bd hcnt_R h1 hsq; grind
      rw [hc16_eq] at h1; clear hodd_qp hv_bd hcnt_R hsq; grind
    have hdiv : ofNat (countPredInt (BadOrbit (ρ_nat * B)) X (X + H)) / ofNat H ≤
        ofNat 4 * C_odd * eexp (-(c_q * ofNat (j0 * j0))) := by
      rw [div_le_iff (ofNat_pos (by omega : 0 < H))]; exact hcnt_R
    have hCge : ofNat 4 * C_odd ≤ C := by
      dsimp only [C]; exact le_add_of_nonneg_right_si (le_of_lt (eexp_pos _))
    exact le_trans hdiv (le_trans (mul_le_mul_of_nonneg_left hexp_le (mul_nonneg (ofNat_nonneg 4) (le_of_lt hCodd_pos)))
      (mul_le_mul_of_nonneg_right hCge (le_of_lt (eexp_pos _))))

/-- **HEADLINE THEOREM 2 — STANDARD COLLATZ UNIVERSAL SHORT-INTERVAL QUASI-POLYNOMIAL CONTRACTION
    (`std_collatz_short_interval_quasipoly_unconditional`)**:
    Same unconditional quasi-polynomial bound for standard `collatz` (`3n + 1`, `n / 2`)! -/
theorem std_collatz_short_interval_quasipoly_unconditional :
    ∃ C c : EReal, 0 < C ∧ 0 < c ∧
      ∀ X H B : Nat, 1 ≤ H → 4 ≤ B →
        ofNat (countPredInt (fun n => ∀ s, (2 * (X / H) + 4) * B ≤ iter collatz s n) X (X + H)) / ofNat H ≤
          C * eexp (-(c * eln (ofNat (bitLenNat B)) * eln (ofNat (bitLenNat B)))) := by
  obtain ⟨C, c, hC_pos, hc_pos, hqp⟩ := collatz_short_interval_quasipoly_unconditional
  refine ⟨C, c, hC_pos, hc_pos, fun X H B hH hB => ?_⟩
  have hmono : countPredInt (fun n => ∀ s, (2 * (X / H) + 4) * B ≤ iter collatz s n) X (X + H) ≤
      countPredInt (BadOrbit ((2 * (X / H) + 4) * B)) X (X + H) :=
    countPredInt_mono_pred (fun n _ hstd k => by
      obtain ⟨s, hs⟩ := iter_T_eq_iter_collatz k n; rw [← hs]; exact hstd s) (by omega)
  have h1 : ofNat (countPredInt (fun n => ∀ s, (2 * (X / H) + 4) * B ≤ iter collatz s n) X (X + H)) / ofNat H ≤
      ofNat (countPredInt (BadOrbit ((2 * (X / H) + 4) * B)) X (X + H)) / ofNat H := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (ofNat_le_iff.mpr hmono) (inv_nonneg (ofNat_nonneg H))
  exact le_trans h1 (hqp X H B hH hB)

/-- **HEADLINE THEOREM 3 — PURE-`Nat` ALL-`A` SUPER-POLYNOMIAL SHORT-INTERVAL CONTRACTION
    (`collatz_short_interval_superpoly_unconditional`, `std_collatz_short_interval_superpoly_unconditional`)**:
    For **EVERY** `A : Nat`, there exists a universal constant `C ≥ 1` such that for **EVERY**
    `X, H, B : Nat` with `2 ≤ B`:
      `(bitLenNat B) ^ A * countPredInt (BadOrbit ((2 * (X / H) + 4) * B)) X (X + H) ≤ C * H`! -/
theorem collatz_short_interval_superpoly_unconditional (A : Nat) :
    ∃ C : Nat, 1 ≤ C ∧ ∀ X H B : Nat, 2 ≤ B →
      (bitLenNat B) ^ A * countPredInt (BadOrbit ((2 * (X / H) + 4) * B)) X (X + H) ≤ C * H := by
  obtain ⟨C0, c, hC0_pos, hc_pos, hqp⟩ := collatz_short_interval_quasipoly_unconditional
  let B_real : EReal := C0 * eexp (ofNat A * ofNat A / (ofNat 4 * c))
  let C_real : Nat := Classical.choose (EReal.exists_nat_gt B_real)
  have hCreal_gt : B_real < ofNat C_real := Classical.choose_spec (EReal.exists_nat_gt B_real)
  let C : Nat := max (max 1 (2 ^ A)) C_real
  refine ⟨C, Nat.le_trans (Nat.le_max_left 1 (2 ^ A)) (Nat.le_max_left _ _), fun X H B hB => ?_⟩
  cases H with
  | zero =>
    simp only [countPredInt, Nat.add_zero, Nat.sub_self, Nat.mul_zero, Nat.le_refl]
  | succ H' =>
    let H := H' + 1
    by_cases hB4 : B < 4
    · have hbl2 : bitLenNat B ≤ 2 := bitLenNat_le_of_lt_pow2 (by omega : B < 2 ^ 2)
      have hle := countPredInt_le_sub (BadOrbit ((2 * (X / H) + 4) * B)) X (X + H)
      rw [Nat.add_sub_cancel_left] at hle
      have h1 : (bitLenNat B) ^ A * countPredInt (BadOrbit ((2 * (X / H) + 4) * B)) X (X + H) ≤ 2 ^ A * H :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hbl2 A) hle
      exact Nat.le_trans h1 (Nat.mul_le_mul_right H (Nat.le_trans (Nat.le_max_right 1 (2 ^ A)) (Nat.le_max_left _ _)))
    · have h1 := hqp X H B (by omega) (by omega)
      have hbl_pos : 0 < bitLenNat B := bitLenNat_pos_si (by omega)
      have hpow_pos : (0 : EReal) < (ofNat (bitLenNat B)) ^ A := by
        rw [← ofNat_pow_si]; exact ofNat_pos (Nat.pow_pos hbl_pos)
      have hpow_eq : (ofNat (bitLenNat B)) ^ A = eexp (ofNat A * eln (ofNat (bitLenNat B))) := by
        rw [← eln_pow (ofNat_pos hbl_pos) A, eexp_eln hpow_pos]
      have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt hpow_pos)
      have hre : (ofNat (bitLenNat B)) ^ A * (C0 * eexp (-(c * eln (ofNat (bitLenNat B)) * eln (ofNat (bitLenNat B))))) =
          C0 * eexp (ofNat A * eln (ofNat (bitLenNat B)) - c * eln (ofNat (bitLenNat B)) * eln (ofNat (bitLenNat B))) := by
        rw [hpow_eq, show ofNat A * eln (ofNat (bitLenNat B)) - c * eln (ofNat (bitLenNat B)) * eln (ofNat (bitLenNat B)) =
            ofNat A * eln (ofNat (bitLenNat B)) + -(c * eln (ofNat (bitLenNat B)) * eln (ofNat (bitLenNat B))) by
              clear hqp h1 hmul hCreal_gt; grind,
            eexp_add]
        clear hqp h1 hmul hCreal_gt; grind
      rw [hre] at hmul
      have hsq_le : ofNat A * eln (ofNat (bitLenNat B)) - c * eln (ofNat (bitLenNat B)) * eln (ofNat (bitLenNat B)) ≤
          ofNat A * ofNat A / (ofNat 4 * c) := by
        have h4cp : 0 < ofNat 4 * c := mul_pos (ofNat_pos (by decide : 0 < 4)) hc_pos
        have hc4 := mul_inv_cancel (ne_of_lt h4cp).symm
        have hsq : 0 ≤ (ofNat 2 * c * eln (ofNat (bitLenNat B)) - ofNat A) *
            (ofNat 2 * c * eln (ofNat (bitLenNat B)) - ofNat A) := sq_nonneg _
        have hm := mul_le_mul_of_nonneg_right hsq (inv_nonneg (le_of_lt h4cp))
        rw [EReal.zero_mul] at hm
        have h4e : (ofNat 4 : EReal) = ofNat 2 * ofNat 2 := by rw [← ofNat_mul]
        have h2e : (ofNat 2 : EReal) = 2 := rfl
        have hlin : (ofNat 2 * c * eln (ofNat (bitLenNat B)) - ofNat A) *
              (ofNat 2 * c * eln (ofNat (bitLenNat B)) - ofNat A) * inv (ofNat 4 * c) =
            ofNat A * ofNat A * inv (ofNat 4 * c) -
              (ofNat A * eln (ofNat (bitLenNat B)) - c * eln (ofNat (bitLenNat B)) * eln (ofNat (bitLenNat B))) := by
          clear h1 hmul hre hpow_eq hpow_pos hsq hqp hCreal_gt hm
          rw [h4e, h2e] at hc4 ⊢; grind
        rw [hlin] at hm; rw [div_eq_mul_inv]; clear h1 hmul hre hpow_eq hpow_pos hsq hlin hqp hCreal_gt; grind
      have h2 := le_trans hmul (le_trans (mul_le_mul_of_nonneg_left (eexp_mono hsq_le) (le_of_lt hC0_pos)) (le_of_lt hCreal_gt))
      have hHp : (0 : EReal) < ofNat H := ofNat_pos (by omega)
      have hcH := mul_inv_cancel (ne_of_lt hHp).symm
      have h3 := mul_le_mul_of_nonneg_right h2 (le_of_lt hHp)
      rw [← ofNat_pow_si, div_eq_mul_inv] at h3
      have hL : ofNat ((bitLenNat B) ^ A) * (ofNat (countPredInt (BadOrbit ((2 * (X / H) + 4) * B)) X (X + H)) * inv (ofNat H)) * ofNat H =
          ofNat ((bitLenNat B) ^ A * countPredInt (BadOrbit ((2 * (X / H) + 4) * B)) X (X + H)) := by
        rw [ofNat_mul]; clear hqp h1 h2 h3 hmul hre hsq_le hCreal_gt; grind
      rw [hL, ← ofNat_mul] at h3
      exact Nat.le_trans (ofNat_le_iff.mp h3) (Nat.mul_le_mul_right H (Nat.le_max_right _ _))

theorem std_collatz_short_interval_superpoly_unconditional (A : Nat) :
    ∃ C : Nat, 1 ≤ C ∧ ∀ X H B : Nat, 2 ≤ B →
      (bitLenNat B) ^ A *
        countPredInt (fun n => ∀ s, (2 * (X / H) + 4) * B ≤ iter collatz s n) X (X + H) ≤ C * H := by
  obtain ⟨C, hC, hbd⟩ := collatz_short_interval_superpoly_unconditional A
  refine ⟨C, hC, fun X H B hB => ?_⟩
  have hmono : countPredInt (fun n => ∀ s, (2 * (X / H) + 4) * B ≤ iter collatz s n) X (X + H) ≤
      countPredInt (BadOrbit ((2 * (X / H) + 4) * B)) X (X + H) :=
    countPredInt_mono_pred (fun n _ hstd k => by
      obtain ⟨s, hs⟩ := iter_T_eq_iter_collatz k n; rw [← hs]; exact hstd s) (by omega)
  exact Nat.le_trans (Nat.mul_le_mul_left _ hmono) (hbd X H B hB)

/-- **HEADLINE THEOREM 4 — UNIFORM FIXED-WIDTH WINDOWS AT INFINITY (`collatz_uniform_window_ratio_drop_quasipoly`,
    `collatz_uniform_window_ratio_drop_superpoly`)**:
    For EVERY contraction ratio `K ≥ 1`, EVERY tolerance `B ≥ 4`, EVERY window width `H ≥ 8 * K * B`,
    and EVERY arbitrarily large `X ≥ H` (`X → ∞` — COMPLETELY UNIFORM IN `X`!!):
      `countPredInt (NeverDropsBelowRatio K) X (X + H) / H ≤ C * exp(-c * (ln (bitLenNat B))^2)`
    and for EVERY `A : Nat`, `(bitLenNat B)^A * countPredInt (NeverDropsBelowRatio K) X (X + H) ≤ C_A * H`! -/
theorem collatz_uniform_window_ratio_drop_quasipoly :
    ∃ C c : EReal, 0 < C ∧ 0 < c ∧
      ∀ K B H X : Nat, 1 ≤ K → 4 ≤ B → 8 * K * B ≤ H → H ≤ X →
        ofNat (countPredInt (NeverDropsBelowRatio K) X (X + H)) / ofNat H ≤
          C * eexp (-(c * eln (ofNat (bitLenNat B)) * eln (ofNat (bitLenNat B)))) := by
  obtain ⟨C, c, hC_pos, hc_pos, hqp⟩ := collatz_short_interval_quasipoly_unconditional
  refine ⟨C, c, hC_pos, hc_pos, fun K B H X hK hB hH hHX => ?_⟩
  have hH_pos : 1 ≤ H := by
    have : 1 ≤ K * B := Nat.mul_pos (by omega) (by omega)
    have : 8 * K * B = 8 * (K * B) := Nat.mul_assoc 8 K B
    omega
  -- Show `NeverDropsBelowRatio K n → BadOrbit ((2 * (X / H) + 4) * B) n` for all `n ∈ (X, X + H]`!
  have hbound : K * ((2 * (X / H) + 4) * B) ≤ X := by
    have h1 : 8 * K * B * (X / H) ≤ X :=
      Nat.le_trans (Nat.mul_le_mul_right (X / H) hH) (Nat.mul_div_le X H)
    have h2 : K * ((2 * (X / H) + 4) * B) = 2 * (K * B * (X / H)) + 4 * (K * B) := by grind
    have h3 : 8 * K * B * (X / H) = 8 * (K * B * (X / H)) := by ac_rfl
    have h4 : 8 * K * B = 8 * (K * B) := by ac_rfl
    omega
  have hmono : countPredInt (NeverDropsBelowRatio K) X (X + H) ≤
      countPredInt (BadOrbit ((2 * (X / H) + 4) * B)) X (X + H) := by
    rw [countPredInt_eq_sumRange _ (by omega : X ≤ X + H), countPredInt_eq_sumRange _ (by omega : X ≤ X + H)]
    apply sumRange_le_si; intro i _
    by_cases hp : NeverDropsBelowRatio K (X + i + 1)
    · have hbad : BadOrbit ((2 * (X / H) + 4) * B) (X + i + 1) := fun k => by
        have hk := hp.2 k
        have hlt : K * ((2 * (X / H) + 4) * B) ≤ K * iter T k (X + i + 1) := by omega
        exact Nat.le_of_mul_le_mul_left hlt (by omega)
      simp only [hp, hbad, ↓reduceIte]; exact Nat.le_refl 1
    · simp only [hp, ↓reduceIte]; exact Nat.zero_le _
  have h1 : ofNat (countPredInt (NeverDropsBelowRatio K) X (X + H)) / ofNat H ≤
      ofNat (countPredInt (BadOrbit ((2 * (X / H) + 4) * B)) X (X + H)) / ofNat H := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (ofNat_le_iff.mpr hmono) (inv_nonneg (ofNat_nonneg H))
  exact le_trans h1 (hqp X H B hH_pos hB)

theorem collatz_uniform_window_ratio_drop_superpoly (A : Nat) :
    ∃ C : Nat, 1 ≤ C ∧
      ∀ K B H X : Nat, 1 ≤ K → 2 ≤ B → 8 * K * B ≤ H → H ≤ X →
        (bitLenNat B) ^ A * countPredInt (NeverDropsBelowRatio K) X (X + H) ≤ C * H := by
  obtain ⟨C, hC, hsp⟩ := collatz_short_interval_superpoly_unconditional A
  refine ⟨C, hC, fun K B H X hK hB hH hHX => ?_⟩
  have hbound : K * ((2 * (X / H) + 4) * B) ≤ X := by
    have h1 : 8 * K * B * (X / H) ≤ X :=
      Nat.le_trans (Nat.mul_le_mul_right (X / H) hH) (Nat.mul_div_le X H)
    have h2 : K * ((2 * (X / H) + 4) * B) = 2 * (K * B * (X / H)) + 4 * (K * B) := by grind
    have h3 : 8 * K * B * (X / H) = 8 * (K * B * (X / H)) := by ac_rfl
    have h4 : 8 * K * B = 8 * (K * B) := by ac_rfl
    omega
  have hmono : countPredInt (NeverDropsBelowRatio K) X (X + H) ≤
      countPredInt (BadOrbit ((2 * (X / H) + 4) * B)) X (X + H) := by
    rw [countPredInt_eq_sumRange _ (by omega : X ≤ X + H), countPredInt_eq_sumRange _ (by omega : X ≤ X + H)]
    apply sumRange_le_si; intro i _
    by_cases hp : NeverDropsBelowRatio K (X + i + 1)
    · have hbad : BadOrbit ((2 * (X / H) + 4) * B) (X + i + 1) := fun k => by
        have hk := hp.2 k
        have hlt : K * ((2 * (X / H) + 4) * B) ≤ K * iter T k (X + i + 1) := by omega
        exact Nat.le_of_mul_le_mul_left hlt (by omega)
      simp only [hp, hbad, ↓reduceIte]; exact Nat.le_refl 1
    · simp only [hp, ↓reduceIte]; exact Nat.zero_le _
  exact Nat.le_trans (Nat.mul_le_mul_left _ hmono) (hsp X H B hB)

/-- **HEADLINE THEOREM 5 — UNIFORM SHORT-INTERVAL SPARSITY OF GLOBAL FUTURE MINIMA & COUNTEREXAMPLES
    (`collatz_uniform_window_globalFutureMin_quasipoly`, `collatz_uniform_window_globalFutureMin_superpoly`,
    `collatz_uniform_window_stdGlobalFutureMin_superpoly`, `collatz_uniform_window_minimalCounterexample_superpoly`)**:
    In **EVERY** window `(X, X + H]` with `X ≥ H ≥ 32` (COMPLETELY UNIFORM AS `X → ∞`!!),
    the density of global future minima (hence all nontrivial cycle minima, minimal counterexamples,
    and divergent future-minima towers!) is `≤ C * exp(-c * (ln (bitLenNat H))^2) ≪_A (bitLenNat H)^{-A}`
    — breaking Terras's classical `O(1 / √(log H))` barrier to quasi- and super-polynomial! -/
theorem collatz_uniform_window_globalFutureMin_quasipoly :
    ∃ C c : EReal, 0 < C ∧ 0 < c ∧
      ∀ H X : Nat, 32 ≤ H → H ≤ X →
        ofNat (countPredInt IsGlobalFutureMin X (X + H)) / ofNat H ≤
          C * eexp (-(c * eln (ofNat (bitLenNat H)) * eln (ofNat (bitLenNat H)))) := by
  obtain ⟨C0, c0, hC0, hc0, hrat⟩ := collatz_uniform_window_ratio_drop_quasipoly
  let c : EReal := c0 / ofNat 4
  have hc_pos : 0 < c := div_pos hc0 (ofNat_pos (by decide : 0 < 4))
  let C_small : EReal := eexp (c * eln (ofNat 64) * eln (ofNat 64))
  let C : EReal := C0 + C_small
  have hC_pos : 0 < C := add_pos_si hC0 (eexp_pos _)
  refine ⟨C, c, hC_pos, hc_pos, fun H X hH hHX => ?_⟩
  by_cases hH_sm : bitLenNat H < 64
  · have h1 : ofNat (countPredInt IsGlobalFutureMin X (X + H)) / ofNat H ≤ 1 := by
      rw [div_le_iff (ofNat_pos (by omega : 0 < H)), EReal.one_mul]
      have hle := countPredInt_le_sub IsGlobalFutureMin X (X + H)
      rw [Nat.add_sub_cancel_left] at hle
      exact ofNat_le_iff.mpr hle
    have hln_mono : eln (ofNat (bitLenNat H)) ≤ eln (ofNat 64) :=
      eln_mono (ofNat_pos (bitLenNat_pos_si (by omega : 1 ≤ H))) (ofNat_le_iff.mpr (Nat.le_of_lt hH_sm))
    have hln_nn : 0 ≤ eln (ofNat (bitLenNat H)) := by
      have := eln_mono zero_lt_one (ofNat_le_iff.mpr (bitLenNat_pos_si (by omega : 1 ≤ H))); rwa [eln_one] at this
    have hsq := mul_le_mul_of_nonneg_left (mul_le_mul hln_mono hln_mono hln_nn (le_trans hln_nn hln_mono)) (le_of_lt hc_pos)
    have h2 : 1 ≤ C_small * eexp (-(c * eln (ofNat (bitLenNat H)) * eln (ofNat (bitLenNat H)))) := by
      dsimp only [C_small]; rw [← eexp_add, ← eexp_zero]; apply eexp_mono
      clear hrat h1 hln_mono hln_nn; grind
    have hCge : C_small ≤ C := by dsimp only [C]; clear hrat h1 h2; grind
    exact le_trans h1 (le_trans h2 (mul_le_mul_of_nonneg_right hCge (le_of_lt (eexp_pos _))))
  · let B := H / 8
    have hB4 : 4 ≤ B := by dsimp only [B]; omega
    have h8B : 8 * 1 * B ≤ H := by dsimp only [B]; omega
    have hmono : countPredInt IsGlobalFutureMin X (X + H) ≤ countPredInt (NeverDropsBelowRatio 1) X (X + H) :=
      countPredInt_mono_pred (fun n _ h => ⟨h.1, fun k => by rw [Nat.one_mul]; exact h.2 k⟩) (by omega)
    have h1 : ofNat (countPredInt IsGlobalFutureMin X (X + H)) / ofNat H ≤
        ofNat (countPredInt (NeverDropsBelowRatio 1) X (X + H)) / ofNat H := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (ofNat_le_iff.mpr hmono) (inv_nonneg (ofNat_nonneg H))
    have h2 := le_trans h1 (hrat 1 B H X (by decide) hB4 h8B hHX)
    -- Show `bitLenNat H ≤ (bitLenNat B) ^ 2` (since `bitLenNat B ≥ bitLenNat H - 3 ≥ 61`, so `bitLenNat H ≤ 2 * bitLenNat B ≤ (bitLenNat B)^2`!)
    have hblB_ge : bitLenNat H - 3 ≤ bitLenNat B := by
      have hH_ge : 2 ^ (bitLenNat H - 1) ≤ H := pow2_bitLenNat_sub_one_le (by omega)
      have hB_ge : 2 ^ (bitLenNat H - 4) ≤ B := by
        have hpow : 2 ^ (bitLenNat H - 1) = 8 * 2 ^ (bitLenNat H - 4) := by
          rw [show bitLenNat H - 1 = (bitLenNat H - 4) + 3 by omega, Nat.pow_add, Nat.mul_comm]
        dsimp only [B]; omega
      have h := bitLenNat_mono hB_ge
      rw [bitLenNat_pow2] at h; omega
    have hbl_sq : bitLenNat H ≤ bitLenNat B * bitLenNat B := by
      have h1 : 61 ≤ bitLenNat B := by omega
      have h2 : 2 * bitLenNat B ≤ bitLenNat B * bitLenNat B := Nat.mul_le_mul_right (bitLenNat B) (by omega)
      omega
    have hln_le : eln (ofNat (bitLenNat H)) ≤ ofNat 2 * eln (ofNat (bitLenNat B)) := by
      have h1 := eln_mono (ofNat_pos (bitLenNat_pos_si (by omega : 1 ≤ H))) (ofNat_le_iff.mpr hbl_sq)
      rw [ofNat_mul, eln_mul (ofNat_pos (bitLenNat_pos_si (by omega : 1 ≤ B))) (ofNat_pos (bitLenNat_pos_si (by omega : 1 ≤ B)))] at h1
      have h2e : (ofNat 2 : EReal) = 1 + 1 := by rw [← ofNat_one, ← ofNat_add]
      rw [h2e]; clear hrat h2; grind
    have hlnH_nn : 0 ≤ eln (ofNat (bitLenNat H)) := by
      have := eln_mono zero_lt_one (ofNat_le_iff.mpr (bitLenNat_pos_si (by omega : 1 ≤ H))); rwa [eln_one] at this
    have hexp_le : eexp (-(c0 * eln (ofNat (bitLenNat B)) * eln (ofNat (bitLenNat B)))) ≤
        eexp (-(c * eln (ofNat (bitLenNat H)) * eln (ofNat (bitLenNat H)))) := by
      apply eexp_mono
      have hsq := mul_le_mul hln_le hln_le hlnH_nn (le_trans hlnH_nn hln_le)
      have h4p : (0 : EReal) < ofNat 4 := ofNat_pos (by decide)
      have hc4 := mul_inv_cancel (ne_of_lt h4p).symm
      have h4e : (ofNat 4 : EReal) = ofNat 2 * ofNat 2 := by rw [← ofNat_mul]
      have hhm := mul_le_mul_of_nonneg_left hsq (le_of_lt hc_pos)
      dsimp only [c] at hhm ⊢
      rw [div_eq_mul_inv] at hhm ⊢
      have h_rhs : c0 * inv (ofNat 4) * (ofNat 2 * eln (ofNat (bitLenNat B)) * (ofNat 2 * eln (ofNat (bitLenNat B)))) =
          c0 * eln (ofNat (bitLenNat B)) * eln (ofNat (bitLenNat B)) := by
        have hsq2 : ofNat 2 * eln (ofNat (bitLenNat B)) * (ofNat 2 * eln (ofNat (bitLenNat B))) =
            ofNat 4 * (eln (ofNat (bitLenNat B)) * eln (ofNat (bitLenNat B))) := by
          rw [h4e]; clear hrat h1 h2 hln_le hsq hhm; grind
        rw [hsq2]; clear hrat h1 h2 hln_le hsq hhm hsq2; grind
      rw [h_rhs] at hhm
      clear hrat h1 h2 hln_le hsq h_rhs; grind
    have hCge : C0 ≤ C := le_add_of_nonneg_right_si (le_of_lt (eexp_pos _))
    exact le_trans h2 (le_trans (mul_le_mul_of_nonneg_left hexp_le (le_of_lt hC0))
      (mul_le_mul_of_nonneg_right hCge (le_of_lt (eexp_pos _))))

theorem collatz_uniform_window_globalFutureMin_superpoly (A : Nat) :
    ∃ C : Nat, 1 ≤ C ∧
      ∀ H X : Nat, 16 ≤ H → H ≤ X →
        (bitLenNat H) ^ A * countPredInt IsGlobalFutureMin X (X + H) ≤ C * H := by
  obtain ⟨C0, hC0, hrat⟩ := collatz_uniform_window_ratio_drop_superpoly A
  refine ⟨max (16 ^ A) (2 ^ A * C0),
    Nat.le_trans (Nat.pow_pos (by decide : 0 < 16)) (Nat.le_max_left _ _),
    fun H X hH hHX => ?_⟩
  by_cases hH_sm : bitLenNat H < 16
  · have hle := countPredInt_le_sub IsGlobalFutureMin X (X + H)
    rw [Nat.add_sub_cancel_left] at hle
    exact Nat.le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_of_lt hH_sm) A) hle)
      (Nat.mul_le_mul_right H (Nat.le_max_left _ _))
  · let B := H / 8
    have hB2 : 2 ≤ B := by dsimp only [B]; omega
    have h8B : 8 * 1 * B ≤ H := by dsimp only [B]; omega
    have hblB_ge : bitLenNat H - 3 ≤ bitLenNat B := by
      have hH_ge : 2 ^ (bitLenNat H - 1) ≤ H := pow2_bitLenNat_sub_one_le (by omega)
      have hB_ge : 2 ^ (bitLenNat H - 4) ≤ B := by
        have hpow : 2 ^ (bitLenNat H - 1) = 8 * 2 ^ (bitLenNat H - 4) := by
          rw [show bitLenNat H - 1 = (bitLenNat H - 4) + 3 by omega, Nat.pow_add, Nat.mul_comm]
        dsimp only [B]; omega
      have h := bitLenNat_mono hB_ge
      rw [bitLenNat_pow2] at h; omega
    have hblH_le2B : bitLenNat H ≤ 2 * bitLenNat B := by omega
    have hmono : countPredInt IsGlobalFutureMin X (X + H) ≤ countPredInt (NeverDropsBelowRatio 1) X (X + H) :=
      countPredInt_mono_pred (fun n _ h => ⟨h.1, fun k => by rw [Nat.one_mul]; exact h.2 k⟩) (by omega)
    have h1 := hrat 1 B H X (by decide) hB2 h8B hHX
    have h2 : (bitLenNat H) ^ A * countPredInt IsGlobalFutureMin X (X + H) ≤
        2 ^ A * ((bitLenNat B) ^ A * countPredInt (NeverDropsBelowRatio 1) X (X + H)) := by
      rw [← Nat.mul_assoc, ← Nat.mul_pow]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left hblH_le2B A) hmono
    have h3 := Nat.le_trans h2 (Nat.mul_le_mul_left (2 ^ A) h1)
    rw [← Nat.mul_assoc] at h3
    exact Nat.le_trans h3 (Nat.mul_le_mul_right H (Nat.le_max_right _ _))

theorem collatz_uniform_window_stdGlobalFutureMin_superpoly (A : Nat) :
    ∃ C : Nat, 1 ≤ C ∧
      ∀ H X : Nat, 16 ≤ H → H ≤ X →
        (bitLenNat H) ^ A * countPredInt IsStdGlobalFutureMin X (X + H) ≤ C * H := by
  obtain ⟨C, hC, hgfm⟩ := collatz_uniform_window_globalFutureMin_superpoly A
  refine ⟨C, hC, fun H X hH hHX => ?_⟩
  have hmono : countPredInt IsStdGlobalFutureMin X (X + H) ≤ countPredInt IsGlobalFutureMin X (X + H) :=
    countPredInt_mono_pred (fun _ _ h => isGlobalFutureMin_of_std h) (by omega)
  exact Nat.le_trans (Nat.mul_le_mul_left _ hmono) (hgfm H X hH hHX)

theorem collatz_uniform_window_minimalCounterexample_superpoly (A : Nat) :
    ∃ C : Nat, 1 ≤ C ∧
      ∀ H X : Nat, 16 ≤ H → H ≤ X →
        (bitLenNat H) ^ A * countPredInt IsMinimalCounterexample X (X + H) ≤ C * H := by
  obtain ⟨C, hC, hgfm⟩ := collatz_uniform_window_globalFutureMin_superpoly A
  refine ⟨C, hC, fun H X hH hHX => ?_⟩
  have hmono : countPredInt IsMinimalCounterexample X (X + H) ≤ countPredInt IsGlobalFutureMin X (X + H) :=
    countPredInt_mono_pred (fun _ _ h => minimalCounterexample_isGlobalFutureMin h) (by omega)
  exact Nat.le_trans (Nat.mul_le_mul_left _ hmono) (hgfm H X hH hHX)

/-- **HEADLINE THEOREM 6 — POWER-SHORT INTERVALS `(X, X + H]` (`H ≥ √X` & GENERAL `H ≥ X^{p/q}`)**:
    1. On EVERY square-root short interval `(X, X + H]` with `X ≤ H * H` (`H ≥ √X`), all except
       `O_A(H / (bitLenNat B)^A)` integers drop below **`(2 * H + 4) * B`** (e.g., for `H = ⌈√X⌉`,
       drop below `O(√X * B)` — beating Terras/Korec's `X^{1 - 0.2075/2}` by nearly 5× in the exponent!).
    2. For ANY rational exponent `p / q` (`1 ≤ p ≤ q`) and ANY `X, H, B` with `X ^ p ≤ H ^ q` (`H ≥ X^{p/q}`),
       all except `O_A(H / (bitLenNat B)^A)` integers in `(X, X + H]` drop below **`(2 * (X / H) + 4) * B`**
       (with `(X / H) ^ q ≤ X ^ (q - p)`, i.e., `X / H ≤ X^{1 - p/q}`!). -/
theorem collatz_sqrt_short_interval_superpoly (A : Nat) :
    ∃ C : Nat, 1 ≤ C ∧
      ∀ X H B : Nat, 1 ≤ H → 2 ≤ B → X ≤ H * H →
        (bitLenNat B) ^ A * countPredInt (BadOrbit ((2 * H + 4) * B)) X (X + H) ≤ C * H := by
  obtain ⟨C, hC, hsp⟩ := collatz_short_interval_superpoly_unconditional A
  refine ⟨C, hC, fun X H B hH hB hXH => ?_⟩
  have hdiv : X / H ≤ H := (Nat.div_le_iff_le_mul_add_pred (by omega : 0 < H)).mpr (by omega)
  have hmono : countPredInt (BadOrbit ((2 * H + 4) * B)) X (X + H) ≤
      countPredInt (BadOrbit ((2 * (X / H) + 4) * B)) X (X + H) :=
    countPredInt_mono_pred (fun _ _ h k => Nat.le_trans (Nat.mul_le_mul_right B (by omega)) (h k)) (by omega)
  exact Nat.le_trans (Nat.mul_le_mul_left _ hmono) (hsp X H B hB)

theorem collatz_power_short_interval_superpoly {p q : Nat} (_hp : 1 ≤ p) (hpq : p ≤ q) (A : Nat) :
    ∃ C : Nat, 1 ≤ C ∧
      ∀ X H B : Nat, 1 ≤ H → 2 ≤ B → X ^ p ≤ H ^ q →
        (X / H) ^ q ≤ X ^ (q - p) ∧
        (bitLenNat B) ^ A *
          countPredInt (fun n => ∀ s, (2 * (X / H) + 4) * B ≤ iter collatz s n) X (X + H) ≤ C * H := by
  obtain ⟨C, hC, hsp⟩ := std_collatz_short_interval_superpoly_unconditional A
  refine ⟨C, hC, fun X H B hH hB hXp => ⟨?_, hsp X H B hB⟩⟩
  -- Show `(X / H)^q * H^q ≤ X^q = X^(q - p) * X^p ≤ X^(q - p) * H^q`, cancel `H^q > 0`!
  have h1 : (X / H) ^ q * H ^ q ≤ X ^ (q - p) * H ^ q := by
    rw [← Nat.mul_pow]
    have hdiv : (X / H) * H ≤ X := by rw [Nat.mul_comm]; exact Nat.mul_div_le X H
    have h2 : ((X / H) * H) ^ q ≤ X ^ q := Nat.pow_le_pow_left hdiv q
    have h3 : X ^ q = X ^ (q - p) * X ^ p := by rw [← Nat.pow_add, Nat.sub_add_cancel hpq]
    rw [h3] at h2
    exact Nat.le_trans h2 (Nat.mul_le_mul_left _ hXp)
  exact Nat.le_of_mul_le_mul_right h1 (Nat.pow_pos (by omega : 0 < H))

end Part4

end SuperpolyShortIntervalOrbits
end CollatzMoonshot
