import CollatzMoonshot.AdelicSyracuseMixingAndL32Bridge
import CollatzMoonshot.Basic
import CollatzMoonshot.DensityZero
import CollatzMoonshot.DeterministicSyracuseEquidistribution
import CollatzMoonshot.ElemLog
import CollatzMoonshot.ElemReal
import CollatzMoonshot.ElemTrig
import CollatzMoonshot.FixedShiftSyracuseShell
import CollatzMoonshot.FixedShiftTotalVariation
import CollatzMoonshot.KrasikovLagarias
import CollatzMoonshot.LiftedTiltedSyracuseAndCLTTaoBridge
import CollatzMoonshot.PureTvTaoBridge
import CollatzMoonshot.SuperpolySyracuseFourier
import CollatzMoonshot.Syracuse
import CollatzMoonshot.UnconditionalAlmostBoundedOrbits
import CollatzMoonshot.UnconditionalNaturalDensityOrbits

/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

Module: CollatzMoonshot.SuperpolyNaturalDensityOrbits
Pure core Lean 4 (zero Mathlib, zero sorry, zero native_decide, zero custom axioms,
zero set_option overrides).

**UNCONDITIONAL QUASI-POLYNOMIAL (`exp(-c (ln ln B)^2)`) AND ALL-`A` SUPER-POLYNOMIAL
(`O_A((log B)^{-A})`) NATURAL-DENSITY DECAY FOR ALMOST-BOUNDED COLLATZ ORBITS**

Strictly surpasses both Terence Tao's 2019 logarithmic-density rate `O((log B)^{-c})` and our
`QuantitativeNaturalDensityOrbits` natural-density rate `O((log B)^{-1/6})` by introducing the
**exact scale-coupled fixed-shift natural-density functional**:

  `syrNatDens P M Z := (1 / Z) * ∑_{r} ∑_{w < 3^M} fixedShiftCount M r w * oddResCount P M ⌊3^M Z / 2^r⌋ w`.

## 100% Original Direct Natural-Density Architecture (Zero Log-Density Intermediary!)
1. **Exact Lifted Pushforward (`M → M + m`)**:
   Pushing odd `x ≤ ⌊3^M Z / 2^{r_0}⌋` (`x ≡ w (mod 3^M)`) forward by `m` Syracuse steps with shift
   `r` lands inside `⌊3^{M+m} Z' / 2^{r_0 + r}⌋` (`Z' = (1 + 2^{-m}) Z`), whose upper bound depends
   ONLY on the sum `R = r_0 + r`! Summing over `r_0 + r = R` via `fixedShiftCount_eq_sum_liftMeasureConv`
   gives the exact pushforward `syrNatDens P M Z ≤ (Z'/Z) * syrNatDens P (M + m) Z' + Chernoff tail`.
2. **Exact Marginalization & Convex Contraction (`M + m → M_1`)**:
   Replacing `fixedShiftCount (M + m) R u` by its `3^{M_1}`-marginal pays ONLY
   `4 * syrFixedTVTrunc M_1 (M + m) (R_max + 1)` (already proved to decay quasi-polynomially in `M_1`
   in `FixedShiftTotalVariation`!) and collapses the main term via `fixedShiftMargin_eq_conv` into an
   **EXACT CONVEX COMBINATION** (zero multiplicative loss!):
     `∑_s negBinWeight k s * syrNatDens P M_1 ((3^k / 2^s) Z')`,  `k = M + m - M_1`.
3. **Dyadic-Level Geometric Descent (`2^{2^j}` Ladder)**:
   For each level `j ≥ 10` (`M_j = 2^{j-6}`, `m_j = 2^{j-4}`), at most 256 within-level steps plus
   1 handoff step reduce scale from `2^{2^{j+1}}` to `2^{2^j}` with infinite product
   `∏_{j ≥ 10} (1 + 2^{-2^{j-5}})^{257} ≤ 2` and convergent quasi-polynomial error series
   `∑_{j ≥ j_0} C exp(-c j^2) ≤ C' exp(-c' (ln u_0)^2)`.
4. **Headline Unconditional Theorems (Both Accelerated `T` and Standard `collatz`)**:
   - `collatz_badOrbit_nat_density_quasipoly_unconditional` & `std_collatz_badOrbit_nat_density_quasipoly_unconditional`:
       `∃ C c > 0, ∀ B ≥ 4, ∀ X ≥ 1, countPred (BadOrbit B) X / X ≤ C * exp(-c * (ln (bitLenNat B))^2)`.
   - `collatz_badOrbit_nat_density_superpoly_unconditional` & `std_collatz_badOrbit_nat_density_superpoly_unconditional`:
       `∀ A : Nat, ∃ C ≥ 1, ∀ B ≥ 2, ∀ X : Nat, (bitLenNat B)^A * countPred (BadOrbit B) X ≤ C * X`.
   - Universal monotone super-polynomial master theorem and concrete corollaries:
     `O_E(X * exp(-c (ln ln X)^2))` and `O_{E,A}(X / (log X)^A)` for `n^{1/E}`,
     `O_{d,A}(X / (log X)^A)` for `2^{(log n)^{1/d}}`, `O_A(X / (log log X)^A)` for `bitLenNat n`,
     and `O_A(X / (log log log X)^A)` for `bitLenNat (bitLenNat n)`!
-/


namespace CollatzMoonshot
namespace SuperpolyNaturalDensityOrbits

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
open Classical

/-! ### Part 0: Elementary `Nat`, `EReal`, `natFloor`, `syrFixedTVTrunc` Uniform Quasi-Poly, & `negBin` Tail -/

private theorem pow2_pos_spnd (n : Nat) : 0 < 2 ^ n := Nat.pow_pos (by decide : 0 < 2)
private theorem pow3_pos_spnd (n : Nat) : 0 < 3 ^ n := Nat.pow_pos (by decide : 0 < 3)

private theorem add_nonneg_spnd {a b : EReal} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by grind
private theorem add_pos_spnd {a b : EReal} (ha : 0 < a) (hb : 0 < b) : 0 < a + b := by grind
private theorem le_of_eq_spnd {a b : EReal} (h : a = b) : a ≤ b := by rw [h]; exact le_refl _
private theorem le_add_of_nonneg_right_spnd {a b : EReal} (hb : 0 ≤ b) : a ≤ a + b := by
  have h := EReal.add_le_add (le_refl a) hb; rwa [EReal.add_zero] at h
private theorem le_abs_spnd (x : EReal) : x ≤ x.abs := by
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx]; exact le_refl _
  · rw [abs_of_nonpos (le_of_lt (EReal.not_le.mp hx))]; grind

private theorem pow_nonneg_spnd {x : EReal} (hx : 0 ≤ x) (n : Nat) : 0 ≤ x ^ n := by
  induction n with
  | zero => exact le_of_lt zero_lt_one
  | succ n ih => exact mul_nonneg ih hx

private theorem pow_pos_spnd {x : EReal} (hx : 0 < x) (n : Nat) : 0 < x ^ n := by
  induction n with
  | zero => exact zero_lt_one
  | succ n ih => exact mul_pos ih hx

private theorem pow_mono_spnd {x y : EReal} (hx : 0 ≤ x) (hxy : x ≤ y) (n : Nat) : x ^ n ≤ y ^ n := by
  induction n with
  | zero => exact le_refl 1
  | succ n ih => exact mul_le_mul ih hxy hx (pow_nonneg_spnd (le_trans hx hxy) n)

private theorem pow_add_spnd (x : EReal) (a b : Nat) : x ^ (a + b) = x ^ a * x ^ b := by
  induction b with
  | zero => rw [Nat.add_zero]; change x ^ a = x ^ a * 1; rw [EReal.mul_one]
  | succ b ih => rw [← Nat.add_assoc]; change x ^ (a + b) * x = x ^ a * (x ^ b * x); rw [ih, EReal.mul_assoc]

private theorem pow_mul_spnd (x : EReal) (a b : Nat) : x ^ (a * b) = (x ^ a) ^ b := by
  induction b with
  | zero => rw [Nat.mul_zero]; rfl
  | succ b ih => rw [Nat.mul_succ, pow_add_spnd, ih]; rfl

private theorem ofNat_pow_spnd (a n : Nat) : ofNat (a ^ n) = (ofNat a) ^ n := by
  induction n with
  | zero => rw [Nat.pow_zero, ofNat_one]; rfl
  | succ n ih => rw [Nat.pow_succ, ofNat_mul, ih]; rfl

private theorem one_pow_spnd (n : Nat) : (1 : EReal) ^ n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => change (1 : EReal) ^ n * 1 = 1; rw [ih, EReal.mul_one]

private theorem sumRange_zero_spnd (N : Nat) : sumRange N (fun _ => 0) = 0 := by
  induction N with | zero => rfl | succ N ih => simp [sumRange, ih]

private theorem sumRange_add_spnd (N : Nat) (f g : Nat → Nat) :
    sumRange N (fun i => f i + g i) = sumRange N f + sumRange N g := by
  induction N with | zero => rfl | succ N ih => simp only [sumRange, ih]; omega

private theorem sumRange_congr_spnd {N : Nat} {f g : Nat → Nat} (h : ∀ i, i < N → f i = g i) :
    sumRange N f = sumRange N g := by
  induction N with
  | zero => rfl
  | succ N ih => simp only [sumRange, ih (fun i hi => h i (by omega)), h N (by omega)]

private theorem sumRange_le_spnd {N : Nat} {f g : Nat → Nat} (h : ∀ i, i < N → f i ≤ g i) :
    sumRange N f ≤ sumRange N g := by
  induction N with
  | zero => exact Nat.le_refl 0
  | succ N ih =>
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h N (by omega)
    simp only [sumRange]; omega

private theorem sumRange_append_spnd (a b : Nat) (f : Nat → Nat) :
    sumRange (a + b) f = sumRange a f + sumRange b (fun i => f (a + i)) := by
  induction b with
  | zero => simp [sumRange]
  | succ b ih => rw [← Nat.add_assoc, sumRange, ih, sumRange, Nat.add_assoc]

private theorem sumRange_swap_spnd (A B : Nat) (f : Nat → Nat → Nat) :
    sumRange A (fun i => sumRange B (fun j => f i j)) =
      sumRange B (fun j => sumRange A (fun i => f i j)) := by
  induction A with
  | zero => simp only [sumRange, sumRange_zero_spnd]
  | succ A ih => simp only [sumRange, ih, sumRange_add_spnd]

private theorem sumRange_mul_left_spnd (c N : Nat) (f : Nat → Nat) :
    sumRange N (fun i => c * f i) = c * sumRange N f := by
  induction N with | zero => simp [sumRange] | succ N ih => simp only [sumRange, ih, Nat.mul_add]

private theorem sumRange_mul_right_spnd (N c : Nat) (f : Nat → Nat) :
    sumRange N (fun i => f i * c) = sumRange N f * c := by
  induction N with | zero => simp [sumRange] | succ N ih => simp only [sumRange, ih, Nat.add_mul]

private theorem sumRange_const_spnd (N c : Nat) : sumRange N (fun _ => c) = N * c := by
  induction N with | zero => simp [sumRange] | succ N ih => simp only [sumRange, ih, Nat.succ_mul]

private theorem sumRange_ite_eq_spnd (N a : Nat) (f : Nat → Nat) (ha : a < N) :
    sumRange N (fun i => if i = a then f i else 0) = f a := by
  induction N with
  | zero => omega
  | succ N ih =>
    simp only [sumRange]
    by_cases he : N = a
    · subst he
      have hz : sumRange N (fun i => if i = N then f i else 0) = 0 := by
        rw [sumRange_congr_spnd (g := fun _ => 0) (fun i hi => ite_eq_right (by omega)), sumRange_zero_spnd]
      rw [hz, Nat.zero_add, ite_eq_left rfl]
    · rw [ite_eq_right he, Nat.add_zero]; exact ih (by omega)

private theorem sumRange_mul_decomp_spnd (K M : Nat) (f : Nat → Nat) :
    sumRange (K * M) f = sumRange M (fun a => sumRange K (fun t => f (a + t * M))) := by
  induction K with
  | zero =>
    rw [Nat.zero_mul, sumRange]
    exact ((sumRange_congr_spnd (g := fun _ => 0) (fun _ _ => rfl)).trans (sumRange_zero_spnd M)).symm
  | succ K ih =>
    rw [Nat.succ_mul, sumRange_append_spnd, ih]
    have hstep : sumRange M (fun a => sumRange (K + 1) (fun t => f (a + t * M))) =
        sumRange M (fun a => sumRange K (fun t => f (a + t * M))) +
        sumRange M (fun a => f (a + K * M)) := by
      rw [← sumRange_add_spnd]; exact sumRange_congr_spnd fun _ _ => rfl
    rw [hstep]; congr 1
    exact sumRange_congr_spnd fun _ _ => by rw [Nat.add_comm]

private theorem sumRangeR_ofNat_spnd (N : Nat) (f : Nat → Nat) :
    sumRangeR N (fun i => ofNat (f i)) = ofNat (sumRange N f) := by
  induction N with
  | zero => rw [sumRangeR_zero, sumRange, ofNat_zero]
  | succ N ih => rw [sumRangeR_succ, ih, sumRange, ofNat_add]

private theorem sumRangeR_append_spnd (a b : Nat) (f : Nat → EReal) :
    sumRangeR (a + b) f = sumRangeR a f + sumRangeR b (fun i => f (a + i)) := by
  induction b with
  | zero => rw [Nat.add_zero, sumRangeR_zero, EReal.add_zero]
  | succ b ih => rw [← Nat.add_assoc, sumRangeR_succ, sumRangeR_succ, ih, EReal.add_assoc]

private theorem sumRangeR_mul_decomp_spnd (K M : Nat) (f : Nat → EReal) :
    sumRangeR (K * M) f = sumRangeR M (fun a => sumRangeR K (fun t => f (a + t * M))) := by
  induction K with
  | zero =>
    rw [Nat.zero_mul, sumRangeR_zero]
    exact ((sumRangeR_congr (g := fun _ => (0 : EReal)) (fun _ _ => sumRangeR_zero _)).trans (sumRangeR_zero_fn M)).symm
  | succ K ih =>
    rw [Nat.succ_mul, sumRangeR_append_spnd, ih]
    have hstep : sumRangeR M (fun a => sumRangeR (K + 1) (fun t => f (a + t * M))) =
        sumRangeR M (fun a => sumRangeR K (fun t => f (a + t * M))) +
        sumRangeR M (fun a => f (a + K * M)) := by
      rw [← sumRangeR_add]; exact sumRangeR_congr fun _ _ => sumRangeR_succ K _
    rw [hstep]; congr 1
    exact sumRangeR_congr fun _ _ => by rw [Nat.add_comm]

private theorem sumRange_le_of_inj_spnd {A B : Nat} {P Q : Nat → Prop} {f : Nat → Nat}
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
        sumRange_congr_spnd fun y _ => by
          by_cases he : y = f i
          · rw [ite_eq_left ⟨hpi, he.symm⟩, ite_eq_left he]
          · rw [ite_eq_right (fun hc => he hc.2.symm), ite_eq_right he]
      rw [hcon, sumRange_ite_eq_spnd B (f i) (fun _ => 1) hfB]
    · rw [ite_eq_right hpi]
      symm
      rw [sumRange_congr_spnd (g := fun _ => 0) (fun y _ => ite_eq_right (fun h => hpi h.1)),
          sumRange_zero_spnd]
  rw [sumRange_congr_spnd hrow, sumRange_swap_spnd]
  apply sumRange_le_spnd; intro y hy
  by_cases hqy : Q y
  · rw [ite_eq_left hqy]
    by_cases hex : ∃ i0, i0 < A ∧ P i0 ∧ f i0 = y
    · obtain ⟨i0, hi0, hpi0, hfi0⟩ := hex
      have hcon : sumRange A (fun i => if P i ∧ f i = y then 1 else 0) =
          sumRange A (fun i => if i = i0 then 1 else 0) :=
        sumRange_congr_spnd fun i hi => by
          by_cases he : i = i0
          · subst he; rw [ite_eq_left ⟨hpi0, hfi0⟩, ite_eq_left rfl]
          · rw [ite_eq_right (fun hc => he (hinj i i0 hi hi0 hc.1 hpi0 (hc.2.trans hfi0.symm))), ite_eq_right he]
      rw [hcon, sumRange_ite_eq_spnd A i0 (fun _ => 1) hi0]; exact Nat.le_refl 1
    · have hz : sumRange A (fun i => if P i ∧ f i = y then 1 else 0) = 0 := by
        rw [sumRange_congr_spnd (g := fun _ => 0) (fun i hi => ite_eq_right (fun h => hex ⟨i, hi, h⟩)),
            sumRange_zero_spnd]
      rw [hz]; exact Nat.zero_le 1
  · rw [ite_eq_right hqy]
    have hz : sumRange A (fun i => if P i ∧ f i = y then 1 else 0) = 0 := by
      rw [sumRange_congr_spnd (g := fun _ => 0) (fun i hi =>
        ite_eq_right (fun (h : P i ∧ f i = y) => hqy (h.2 ▸ (hmap i hi h.1).2))), sumRange_zero_spnd]
    rw [hz]; exact Nat.le_refl 0

private theorem countPred_eq_sumRange_spnd (P : Nat → Prop) (Y : Nat) :
    countPred P Y = sumRange Y (fun i => if P (i + 1) then 1 else 0) := by
  induction Y with
  | zero => rfl
  | succ Y ih => simp only [countPred, sumRange, ih]

private theorem oddCountPred_eq_sumRange_spnd (P : Nat → Prop) (X : Nat) :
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
      rw [hdiv]; split
      · rename_i h1; exact absurd h1.1 hodd
      · omega

private theorem oddResCount_eq_sumRange_spnd (P : Nat → Prop) (M Y w : Nat) :
    oddResCount P M Y w = sumRange ((Y + 1) / 2) (fun j => if P (2 * j + 1) ∧ (2 * j + 1) % 3 ^ M = w then 1 else 0) := by
  have h : oddResCount P M Y w = oddCountPred (fun x => P x ∧ x % 3 ^ M = w) Y := rfl
  rw [h, oddCountPred_eq_sumRange_spnd]
  exact sumRange_congr_spnd fun j _ => by
    by_cases hc : P (2 * j + 1) ∧ (2 * j + 1) % 3 ^ M = w <;> simp [hc]

private theorem oddResCount_le_div_add_one_spnd (P : Nat → Prop) (m Y u : Nat) :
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
  rw [countPred_eq_sumRange_spnd]
  have hinj := sumRange_le_of_inj_spnd (A := Y) (B := Y / 3 ^ m + 1)
    (P := fun i => (i + 1) % 3 ^ m = u) (Q := fun _ => True) (f := fun i => (i + 1) / 3 ^ m)
    (fun i hi _ => ⟨Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)), trivial⟩)
    (fun i j _ _ hpi hpj hfeq => by
      have h1 := Nat.div_add_mod (i + 1) (3 ^ m)
      have h2 := Nat.div_add_mod (j + 1) (3 ^ m)
      rw [hpi] at h1; rw [hpj, ← hfeq] at h2; omega)
  refine Nat.le_trans hinj ?_
  rw [sumRange_congr_spnd (g := fun _ => 1) (fun _ _ => by split; rfl; rename_i hn; exact absurd trivial hn),
      sumRange_const_spnd, Nat.mul_one]
  exact Nat.le_refl _

private theorem oddResCount_mono_Y_spnd (P : Nat → Prop) (m u : Nat) {Y1 Y2 : Nat} (hY : Y1 ≤ Y2) :
    oddResCount P m Y1 u ≤ oddResCount P m Y2 u := by
  induction Y2 with
  | zero =>
    have h0 : Y1 = 0 := by omega
    rw [h0]; exact Nat.le_refl _
  | succ Y2 ih =>
    by_cases he : Y1 = Y2 + 1
    · rw [he]; exact Nat.le_refl _
    · have hle : Y1 ≤ Y2 := by omega
      have h1 := ih hle
      unfold oddResCount at h1 ⊢
      simp only [countPred]
      by_cases hc : (Y2 + 1) % 2 = 1 ∧ P (Y2 + 1) ∧ (Y2 + 1) % 3 ^ m = u
      · rw [ite_eq_left hc]; omega
      · rw [ite_eq_right hc]; omega

private theorem oddResCount_marginal_spnd (P : Nat → Prop) (M1 k Y w : Nat) (hw : w < 3 ^ M1) :
    sumRange (3 ^ k) (fun q => oddResCount P (M1 + k) Y (w + q * 3 ^ M1)) = oddResCount P M1 Y w := by
  induction Y with
  | zero =>
    have hz : sumRange (3 ^ k) (fun q => oddResCount P (M1 + k) 0 (w + q * 3 ^ M1)) =
        sumRange (3 ^ k) (fun _ => 0) := sumRange_congr_spnd fun _ _ => rfl
    rw [hz, sumRange_zero_spnd]; rfl
  | succ Y ih =>
    unfold oddResCount at ih ⊢
    simp only [countPred]
    rw [sumRange_add_spnd, ih]
    congr 1
    have hpow : 3 ^ (M1 + k) = 3 ^ M1 * 3 ^ k := Nat.pow_add 3 M1 k
    by_cases hbase : (Y + 1) % 2 = 1 ∧ P (Y + 1) ∧ (Y + 1) % 3 ^ M1 = w
    · rw [ite_eq_left hbase]
      let q0 := ((Y + 1) % 3 ^ (M1 + k)) / 3 ^ M1
      have hq0_lt : q0 < 3 ^ k := by
        have hlt : (Y + 1) % 3 ^ (M1 + k) < 3 ^ M1 * 3 ^ k := by
          rw [← hpow]; exact Nat.mod_lt _ (pow3_pos_spnd (M1 + k))
        exact Nat.div_lt_of_lt_mul hlt
      have hq0_eq : (Y + 1) % 3 ^ (M1 + k) = w + q0 * 3 ^ M1 := by
        have hd : 3 ^ M1 ∣ 3 ^ (M1 + k) := ⟨3 ^ k, hpow⟩
        have hm := Nat.mod_mod_of_dvd (Y + 1) hd
        have hdm := Nat.div_add_mod ((Y + 1) % 3 ^ (M1 + k)) (3 ^ M1)
        rw [hm, hbase.2.2] at hdm
        dsimp only [q0]; rw [Nat.mul_comm]; omega
      have hcon : sumRange (3 ^ k) (fun q =>
            @ite Nat ((Y + 1) % 2 = 1 ∧ P (Y + 1) ∧ (Y + 1) % 3 ^ (M1 + k) = w + q * 3 ^ M1)
              (Classical.propDecidable _) 1 0) =
          sumRange (3 ^ k) (fun q => if q = q0 then 1 else 0) :=
        sumRange_congr_spnd fun q _ => by
          by_cases hqq : q = q0
          · subst hqq; rw [ite_eq_left ⟨hbase.1, hbase.2.1, hq0_eq⟩, ite_eq_left rfl]
          · have hne : (Y + 1) % 3 ^ (M1 + k) ≠ w + q * 3 ^ M1 := fun heq => by
              rw [hq0_eq] at heq
              have hmul : q0 * 3 ^ M1 = q * 3 ^ M1 := by omega
              exact hqq (Nat.eq_of_mul_eq_mul_right (pow3_pos_spnd M1) hmul).symm
            rw [ite_eq_right (fun hc => hne hc.2.2), ite_eq_right hqq]
      rw [hcon, sumRange_ite_eq_spnd (3 ^ k) q0 (fun _ => 1) hq0_lt]
    · rw [ite_eq_right hbase]
      have hz : sumRange (3 ^ k) (fun q =>
            @ite Nat ((Y + 1) % 2 = 1 ∧ P (Y + 1) ∧ (Y + 1) % 3 ^ (M1 + k) = w + q * 3 ^ M1)
              (Classical.propDecidable _) 1 0) = sumRange (3 ^ k) (fun _ => 0) :=
        sumRange_congr_spnd fun q _ => ite_eq_right fun hc => by
          have hd : 3 ^ M1 ∣ 3 ^ (M1 + k) := ⟨3 ^ k, hpow⟩
          have hm : (Y + 1) % 3 ^ M1 = w := by
            rw [← Nat.mod_mod_of_dvd (Y + 1) hd, hc.2.2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hw]
          exact hbase ⟨hc.1, hc.2.1, hm⟩
      rw [hz, sumRange_zero_spnd]

/-- Pure-core bounded smallest witness search: returns the smallest `n ≤ B` with `P n` (or `B` if none). -/
noncomputable def findMinUpto (P : Nat → Prop) : Nat → Nat
  | 0 => 0
  | B + 1 =>
      let prev := findMinUpto P B
      if P prev then prev else B + 1

private theorem findMinUpto_spec (P : Nat → Prop) :
    ∀ B, (∃ n ≤ B, P n) → P (findMinUpto P B) ∧ ∀ m < findMinUpto P B, ¬ P m
  | 0, ⟨n, hn, hp⟩ => by
    have h0 : n = 0 := by omega
    subst h0; exact ⟨hp, fun m hm => by unfold findMinUpto at hm; omega⟩
  | B + 1, ⟨n, hn, hp⟩ => by
    unfold findMinUpto; dsimp only
    by_cases hprev : P (findMinUpto P B)
    · rw [ite_eq_left hprev]
      have hexB : ∃ k ≤ B, P k := by
        have hle : findMinUpto P B ≤ B := by
          clear hprev hp hn n
          induction B with
          | zero => exact Nat.le_refl 0
          | succ k ih => unfold findMinUpto; dsimp only; split <;> omega
        exact ⟨findMinUpto P B, hle, hprev⟩
      exact findMinUpto_spec P B hexB
    · rw [ite_eq_right hprev]
      have hnone : ∀ k ≤ B, ¬ P k := fun k hk hpk => by
        exact hprev (findMinUpto_spec P B ⟨k, hk, hpk⟩).1
      have hnB : n = B + 1 := by
        by_cases hle : n ≤ B
        · exact absurd hp (hnone n hle)
        · omega
      subst hnB
      exact ⟨hp, fun m hm => hnone m (by omega)⟩

/-- Exact nonnegative real floor `natFloor x : Nat` via `EReal.exists_nat_gt` (pure core Lean 4!). -/
noncomputable def natFloor (x : EReal) : Nat :=
  if 0 ≤ x then
    findMinUpto (fun N => x < ofNat N) (Classical.choose (EReal.exists_nat_gt x)) - 1
  else 0

private theorem natFloor_spec_raw {x : EReal} (hx : 0 ≤ x) :
    ofNat (natFloor x) ≤ x ∧ x < ofNat (natFloor x + 1) := by
  unfold natFloor; rw [ite_eq_left hx]
  let B := Classical.choose (EReal.exists_nat_gt x)
  have hB : x < ofNat B := Classical.choose_spec (EReal.exists_nat_gt x)
  let N := findMinUpto (fun n => x < ofNat n) B
  obtain ⟨hN_gt, hN_min⟩ := findMinUpto_spec (fun n => x < ofNat n) B ⟨B, Nat.le_refl B, hB⟩
  have hN_pos : 1 ≤ N := Classical.byContradiction fun h0 => by
    have hN0 : N = 0 := by omega
    dsimp only [N] at hN0
    rw [hN0, ofNat_zero] at hN_gt; exact EReal.not_le.mpr hN_gt hx
  have hprev : ¬ (x < ofNat (N - 1)) := hN_min (N - 1) (by omega)
  exact ⟨EReal.not_lt.mp hprev, by rwa [show N - 1 + 1 = N by omega]⟩

theorem ofNat_natFloor_le {x : EReal} (hx : 0 ≤ x) : ofNat (natFloor x) ≤ x :=
  (natFloor_spec_raw hx).1

theorem lt_ofNat_natFloor_succ {x : EReal} (hx : 0 ≤ x) : x < ofNat (natFloor x + 1) :=
  (natFloor_spec_raw hx).2

theorem ofNat_le_iff_le_natFloor {x : EReal} (hx : 0 ≤ x) (n : Nat) :
    ofNat n ≤ x ↔ n ≤ natFloor x := by
  constructor
  · intro h
    have hlt : ofNat n < ofNat (natFloor x + 1) := lt_of_le_of_lt h (lt_ofNat_natFloor_succ hx)
    have hle : n < natFloor x + 1 := Classical.byContradiction fun hge => by
      have : ofNat (natFloor x + 1) ≤ ofNat n := ofNat_le_iff.mpr (by omega)
      exact EReal.not_le.mpr hlt this
    omega
  · intro h
    exact le_trans (ofNat_le_iff.mpr h) (ofNat_natFloor_le hx)

theorem natFloor_eq_zero_of_lt_one {x : EReal} (hx : x < 1) : natFloor x = 0 := by
  by_cases h0 : 0 ≤ x
  · exact Classical.byContradiction fun hne => by
      have h1 : ofNat 1 ≤ x := (ofNat_le_iff_le_natFloor h0 1).mpr (by omega)
      rw [ofNat_one] at h1
      exact EReal.not_le.mpr hx h1
  · unfold natFloor; rw [ite_eq_right h0]

theorem natFloor_ofNat (n : Nat) : natFloor (ofNat n) = n := by
  have h1 : n ≤ natFloor (ofNat n) := (ofNat_le_iff_le_natFloor (ofNat_nonneg n) n).mp (le_refl _)
  have h2 : ofNat (natFloor (ofNat n)) ≤ ofNat n := ofNat_natFloor_le (ofNat_nonneg n)
  exact Nat.le_antisymm (ofNat_le_iff.mp h2) h1

theorem natFloor_mono {x y : EReal} (hx : 0 ≤ x) (hxy : x ≤ y) : natFloor x ≤ natFloor y :=
  (ofNat_le_iff_le_natFloor (le_trans hx hxy) (natFloor x)).mp (le_trans (ofNat_natFloor_le hx) hxy)

/-- **Uniform All-Scale Quasi-Polynomial Fixed-Shift 3-Adic TV Tail Decay
    (`syrFixedTVTrunc_uniform_quasipoly_unconditional`)**:
    `∃ C_tv c_tv > 0, ∀ 2 ≤ M ≤ m, ∀ R, syrFixedTVTrunc M m R ≤ C_tv * exp(-c_tv * (ln M)^2)`. -/
theorem syrFixedTVTrunc_uniform_quasipoly_unconditional :
    ∃ C_tv c_tv : EReal, 0 < C_tv ∧ 0 < c_tv ∧
      ∀ M m R : Nat, 2 ≤ M → M ≤ m →
        syrFixedTVTrunc M m R ≤ C_tv * eexp (-(c_tv * eln (ofNat M) * eln (ofNat M))) := by
  obtain ⟨C0, c0, hC0_pos, hc0_pos, hstep⟩ := syrFixedTVTrunc_step_quasipoly_unconditional
  let c_tv : EReal := c0 / ofNat 2
  have hctv_pos : 0 < c_tv := div_pos hc0_pos (ofNat_pos (by decide : 0 < 2))
  let B : EReal := eexp (ofNat 4 / (ofNat 4 * c_tv))
  have hB_pos : 0 < B := eexp_pos _
  refine ⟨ofNat 2 * (C0 * B), c_tv, mul_pos (ofNat_pos (by decide)) (mul_pos hC0_pos hB_pos), hctv_pos,
    fun M m R hM hMm => ?_⟩
  let d := m - M
  have hm_eq : m = M + d := by omega
  rw [hm_eq]
  refine le_trans (syrFixedTVTrunc_telescope M d R) ?_
  -- Bound each step `n = M + i` by `2 * C0 * B * exp(-c_tv (ln M)^2) * (1/n - 1/(n+1))`!
  have hterm : ∀ i, syrFixedTVTrunc (M + i) (M + i + 1) R ≤
      (ofNat 2 * (C0 * B) * eexp (-(c_tv * eln (ofNat M) * eln (ofNat M)))) *
        (inv (ofNat (M + i)) - inv (ofNat (M + i + 1))) := by
    intro i
    let n := M + i
    have hn2 : 2 ≤ n := by omega
    have h1 := hstep n R hn2
    have hlnM_nn : 0 ≤ eln (ofNat M) := by
      have := eln_mono zero_lt_one (ofNat_le_iff.mpr (by omega : 1 ≤ M)); rwa [eln_one] at this
    have hln_mono : eln (ofNat M) ≤ eln (ofNat n) :=
      eln_mono (ofNat_pos (by omega)) (ofNat_le_iff.mpr (by omega : M ≤ n))
    have hsq_mono : eln (ofNat M) * eln (ofNat M) ≤ eln (ofNat n) * eln (ofNat n) :=
      mul_le_mul hln_mono hln_mono hlnM_nn (le_trans hlnM_nn hln_mono)
    -- Split `c0 * (ln n)^2 = c_tv * (ln n)^2 + c_tv * (ln n)^2 ≥ c_tv * (ln M)^2 + c_tv * (ln n)^2`!
    have hc0_eq : c0 = c_tv + c_tv := by
      have h2p : (0 : EReal) < ofNat 2 := ofNat_pos (by decide)
      have hc2 := mul_inv_cancel (ne_of_lt h2p).symm
      have h2e : (ofNat 2 : EReal) = 1 + 1 := by rw [← ofNat_one, ← ofNat_add]
      dsimp only [c_tv]; rw [div_eq_mul_inv]; grind
    have hsplit : eexp (-(c0 * eln (ofNat n) * eln (ofNat n))) ≤
        eexp (-(c_tv * eln (ofNat M) * eln (ofNat M))) *
        eexp (-(c_tv * eln (ofNat n) * eln (ofNat n))) := by
      rw [← eexp_add]
      apply eexp_mono
      have hcm := mul_le_mul_of_nonneg_left hsq_mono (le_of_lt hctv_pos)
      rw [hc0_eq]; grind
    -- Bound `n^2 * exp(-c_tv * (ln n)^2) ≤ B` by completing the square `2 ln n - c_tv (ln n)^2 ≤ 1 / c_tv`!
    have hnpow_eq : ofNat n * ofNat n = eexp (ofNat 2 * eln (ofNat n)) := by
      have hnp : (0 : EReal) < ofNat n := ofNat_pos (by omega)
      have h2 := eln_pow hnp 2
      have hsq : (ofNat n : EReal) ^ 2 = ofNat n * ofNat n := by
        change (1 : EReal) * ofNat n * ofNat n = _; rw [EReal.one_mul]
      rw [hsq] at h2; rw [← h2, eexp_eln (mul_pos hnp hnp)]
    have hsq_le : ofNat 2 * eln (ofNat n) - c_tv * eln (ofNat n) * eln (ofNat n) ≤ ofNat 4 / (ofNat 4 * c_tv) := by
      have h4cp : 0 < ofNat 4 * c_tv := mul_pos (ofNat_pos (by decide : 0 < 4)) hctv_pos
      have hc4 := mul_inv_cancel (ne_of_lt h4cp).symm
      have hsq : 0 ≤ (ofNat 2 * c_tv * eln (ofNat n) - ofNat 2) * (ofNat 2 * c_tv * eln (ofNat n) - ofNat 2) := sq_nonneg _
      have hm := mul_le_mul_of_nonneg_right hsq (inv_nonneg (le_of_lt h4cp))
      rw [EReal.zero_mul] at hm
      have h4e : (ofNat 4 : EReal) = ofNat 2 * ofNat 2 := by rw [← ofNat_mul]
      have h2e : (ofNat 2 : EReal) = 2 := rfl
      have hlin : (ofNat 2 * c_tv * eln (ofNat n) - ofNat 2) * (ofNat 2 * c_tv * eln (ofNat n) - ofNat 2) * inv (ofNat 4 * c_tv) =
          ofNat 4 * inv (ofNat 4 * c_tv) - (ofNat 2 * eln (ofNat n) - c_tv * eln (ofNat n) * eln (ofNat n)) := by
        clear h1 hsplit hnpow_eq hsq hstep hlnM_nn hln_mono hsq_mono hc0_eq hm
        rw [h4e, h2e] at hc4 ⊢; grind
      rw [hlin] at hm; rw [div_eq_mul_inv]; clear h1 hsplit hnpow_eq hsq hlin hstep; grind
    have hnsq_exp : (ofNat n * ofNat n) * eexp (-(c_tv * eln (ofNat n) * eln (ofNat n))) ≤ B := by
      rw [hnpow_eq, ← eexp_add]
      have heq : ofNat 2 * eln (ofNat n) + -(c_tv * eln (ofNat n) * eln (ofNat n)) =
          ofNat 2 * eln (ofNat n) - c_tv * eln (ofNat n) * eln (ofNat n) := by grind
      rw [heq]; exact eexp_mono hsq_le
    -- Convert `1 / n^2 ≤ 2 * (1/n - 1/(n+1))`!
    have hsub_eq : inv (ofNat n) - inv (ofNat (n + 1)) = inv (ofNat n * ofNat (n + 1)) := by
      have hp1 : (0 : EReal) < ofNat n := ofNat_pos (by omega)
      have hp2 : (0 : EReal) < ofNat (n + 1) := ofNat_pos (by omega)
      have hc1 := mul_inv_cancel (ne_of_lt hp1).symm
      have hc2 := mul_inv_cancel (ne_of_lt hp2).symm
      have hc12 := mul_inv_cancel (ne_of_lt (mul_pos hp1 hp2)).symm
      have hdiff : (ofNat (n + 1) : EReal) = ofNat n + 1 := by rw [ofNat_add, ofNat_one]
      have hinv12 : inv (ofNat n * ofNat (n + 1)) = inv (ofNat n) * inv (ofNat (n + 1)) := by grind
      rw [hinv12]; grind
    have hinv_bd : eexp (-(c_tv * eln (ofNat n) * eln (ofNat n))) ≤
        ofNat 2 * B * (inv (ofNat n) - inv (ofNat (n + 1))) := by
      rw [hsub_eq]
      have hnp : (0 : EReal) < ofNat n := ofNat_pos (by omega)
      have hn1p : (0 : EReal) < ofNat (n + 1) := ofNat_pos (by omega)
      have h12p : 0 < ofNat n * ofNat (n + 1) := mul_pos hnp hn1p
      have hc12 := mul_inv_cancel (ne_of_lt h12p).symm
      have hle2n : ofNat n * ofNat (n + 1) ≤ ofNat 2 * (ofNat n * ofNat n) := by
        rw [← ofNat_mul, ← ofNat_mul, ← ofNat_mul]
        apply ofNat_le_iff.mpr
        have h1 : n + 1 ≤ 2 * n := by omega
        have h2 := Nat.mul_le_mul_left n h1
        have h3 : n * (2 * n) = 2 * (n * n) := by ac_rfl
        omega
      have ha := mul_le_mul_of_nonneg_right hle2n (le_of_lt (eexp_pos (-(c_tv * eln (ofNat n) * eln (ofNat n)))))
      have hb := mul_le_mul_of_nonneg_left hnsq_exp (ofNat_nonneg 2)
      have hc : (ofNat n * ofNat (n + 1)) * eexp (-(c_tv * eln (ofNat n) * eln (ofNat n))) ≤ ofNat 2 * B :=
        le_trans ha (by grind)
      have hd := mul_le_mul_of_nonneg_right hc (inv_nonneg (le_of_lt h12p))
      grind
    have hcomb1 := le_trans h1 (mul_le_mul_of_nonneg_left hsplit (le_of_lt hC0_pos))
    have hcomb2 := mul_le_mul_of_nonneg_left hinv_bd
      (mul_nonneg (le_of_lt hC0_pos) (le_of_lt (eexp_pos (-(c_tv * eln (ofNat M) * eln (ofNat M))))))
    have hfin := le_trans hcomb1 (by grind : C0 * (eexp (-(c_tv * eln (ofNat M) * eln (ofNat M))) *
        eexp (-(c_tv * eln (ofNat n) * eln (ofNat n)))) ≤
        C0 * eexp (-(c_tv * eln (ofNat M) * eln (ofNat M))) * (ofNat 2 * B * (inv (ofNat n) - inv (ofNat (n + 1)))))
    grind
  refine le_trans (sumRangeR_le fun i _ => hterm i) ?_
  rw [sumRangeR_mul_left]
  have htele : sumRangeR d (fun i => inv (ofNat (M + i)) - inv (ofNat (M + i + 1))) =
      inv (ofNat M) - inv (ofNat (M + d)) := by
    induction d with
    | zero => rw [sumRangeR_zero, Nat.add_zero]; grind
    | succ d ih => rw [sumRangeR_succ, ih, show M + (d + 1) = M + d + 1 by omega]; grind
  rw [htele]
  have hle1 : inv (ofNat M) - inv (ofNat (M + d)) ≤ 1 := by
    have h1 : inv (ofNat M) ≤ inv (1 : EReal) := inv_le_inv zero_lt_one (by rw [← ofNat_one]; exact ofNat_le_iff.mpr (by omega))
    have hi1 : inv (1 : EReal) = 1 := by have := mul_inv_cancel (ne_of_lt zero_lt_one).symm; rwa [EReal.one_mul] at this
    have hnn : 0 ≤ inv (ofNat (M + d)) := inv_nonneg (ofNat_nonneg _)
    rw [hi1] at h1; grind
  have hm := mul_le_mul_of_nonneg_left hle1
    (mul_nonneg (mul_nonneg (ofNat_nonneg 2) (mul_nonneg (le_of_lt hC0_pos) (le_of_lt hB_pos)))
      (le_of_lt (eexp_pos (-(c_tv * eln (ofNat M) * eln (ofNat M))))))
  rwa [EReal.mul_one] at hm

/-- Exact Pascal recurrence for `compCount` (`M ≥ 1`):
    `compCount (M + 1) (r + 1) = compCount (M + 1) r + compCount M r` (for `r ≥ 1`)! -/
private theorem compCount_pascal_spnd {M r : Nat} (hM : 1 ≤ M) (hr : 1 ≤ r) :
    compCount (M + 1) (r + 1) = compCount (M + 1) r + compCount M r := by
  rw [compCount_eq_binom (by omega) (by omega), compCount_eq_binom (by omega) (by omega),
      compCount_eq_binom hM hr]
  simp only [Nat.add_sub_cancel]
  cases r with
  | zero => omega
  | succ r' =>
    rw [Nat.add_sub_cancel]
    have hM1 : M = (M - 1) + 1 := by omega
    conv => lhs; rw [hM1]; unfold binomNat
    rw [← hM1]

/-- 10-line pure-`EReal` MGF bound for `compCount M r`:
    for EVERY `M ≥ 1` and EVERY `R : Nat`:
      `∑_{r < R} (3 / 4)^r * compCount M r ≤ 3 ^ M`! -/
private theorem compCount_mgf_3_4_le (M : Nat) (hM : 1 ≤ M) (R : Nat) :
    sumRangeR R (fun r => (ofNat 3 / ofNat 4) ^ r * ofNat (compCount M r)) ≤ ofNat (3 ^ M) := by
  have h4p : (0 : EReal) < ofNat 4 := ofNat_pos (by decide)
  have hc4 := mul_inv_cancel (ne_of_lt h4p).symm
  have h34_nn : (0 : EReal) ≤ ofNat 3 / ofNat 4 := div_nonneg (ofNat_nonneg 3) (ofNat_nonneg 4)
  have h1sub : (1 : EReal) - ofNat 3 / ofNat 4 = inv (ofNat 4) := by
    have h4e : (ofNat 4 : EReal) = ofNat 3 + 1 := by rw [← ofNat_one, ← ofNat_add]
    rw [div_eq_mul_inv]; grind
  induction M generalizing R with
  | zero => omega
  | succ M ih =>
    cases M with
    | zero =>
      -- `M = 1`: `compCount 1 0 = 0`, `compCount 1 r = 1` for `r ≥ 1`!
      have hterm : ∀ r, (ofNat 3 / ofNat 4) ^ r * ofNat (compCount 1 r) ≤ (ofNat 3 / ofNat 4) ^ (r) * (if 1 ≤ r then 1 else 0) := by
        intro r
        cases r with
        | zero =>
          have hc0 : compCount 1 0 = 0 := by
            unfold compCount
            have : ∀ N, sumRange N (fun u => fixedShiftCount 1 0 u) = 0 := by
              intro N; induction N with | zero => rfl | succ N ihn => change sumRange N _ + 0 = 0; omega
            exact this _
          rw [hc0, ofNat_zero, EReal.mul_zero, ite_eq_right (by omega), EReal.mul_zero]; exact le_refl 0
        | succ r' =>
          rw [compCount_eq_binom (by decide) (by omega)]
          have hb1 : binomNat r' 0 = 1 := by cases r' <;> rfl
          rw [Nat.add_sub_cancel, show 1 - 1 = 0 by decide, hb1, ofNat_one, ite_eq_left (by omega)]
          exact le_refl _
      refine le_trans (sumRangeR_le fun r _ => hterm r) ?_
      cases R with
      | zero => rw [sumRangeR_zero]; exact ofNat_nonneg _
      | succ R =>
        rw [show R + 1 = 1 + R by omega, sumRangeR_append_spnd, sumRangeR_succ, sumRangeR_zero,
            EReal.zero_add, ite_eq_right (by decide), EReal.mul_zero, EReal.zero_add]
        have hcon : sumRangeR R (fun i => (ofNat 3 / ofNat 4) ^ (1 + i) * (if 1 ≤ 1 + i then (1 : EReal) else 0)) =
            (ofNat 3 / ofNat 4) * sumRangeR R (fun i => (ofNat 3 / ofNat 4) ^ i) := by
          rw [← sumRangeR_mul_left]
          apply sumRangeR_congr; intro i _
          rw [ite_eq_left (by omega), EReal.mul_one, pow_add_spnd, show (ofNat 3 / ofNat 4) ^ 1 = ofNat 3 / ofNat 4 by
            change (1 : EReal) * _ = _; rw [EReal.one_mul]]
        rw [hcon]
        have hgeom : ∀ L : Nat, (1 - ofNat 3 / ofNat 4) * sumRangeR L (fun i => (ofNat 3 / ofNat 4) ^ i) =
            1 - (ofNat 3 / ofNat 4) ^ L := fun L => by
          induction L with
          | zero => rw [sumRangeR_zero, EReal.mul_zero]; change 0 = 1 - (1 : EReal); grind
          | succ k ihk =>
            rw [sumRangeR_succ, EReal.mul_add, ihk]
            change 1 - (ofNat 3 / ofNat 4) ^ k + (1 - ofNat 3 / ofNat 4) * (ofNat 3 / ofNat 4) ^ k =
              1 - (ofNat 3 / ofNat 4) ^ k * (ofNat 3 / ofNat 4)
            grind
        have hle1 : inv (ofNat 4) * sumRangeR R (fun i => (ofNat 3 / ofNat 4) ^ i) ≤ 1 := by
          rw [← h1sub, hgeom R]; have hnn := pow_nonneg_spnd h34_nn R; grind
        have h3le := mul_le_mul_of_nonneg_left hle1 (ofNat_nonneg 3)
        rw [EReal.mul_one] at h3le
        rw [Nat.pow_one]
        have hrew : ofNat 3 / ofNat 4 * sumRangeR R (fun i => (ofNat 3 / ofNat 4) ^ i) =
            ofNat 3 * (inv (ofNat 4) * sumRangeR R (fun i => (ofNat 3 / ofNat 4) ^ i)) := by
          rw [div_eq_mul_inv, EReal.mul_assoc]
        rwa [hrew]
    | succ M' =>
      let K := M' + 1
      have hK1 : 1 ≤ K := by omega
      have hih := ih hK1 R
      -- Define `S` inside the `succ R'` branch below!
      have hc0 : compCount (K + 1) 0 = 0 := by
        unfold compCount
        have : ∀ N, sumRange N (fun u => fixedShiftCount (K + 1) 0 u) = 0 := by
          intro N; induction N with | zero => rfl | succ N ihn => change sumRange N _ + 0 = 0; omega
        exact this _
      have hc1 : compCount (K + 1) 1 = 0 := by
        rw [compCount_eq_binom (by omega) (by decide), show 1 - 1 = 0 by decide, Nat.add_sub_cancel]
        exact binomNat_zero_of_lt (by omega)
      cases R with
      | zero => rw [sumRangeR_zero]; exact ofNat_nonneg _
      | succ R' =>
        let S := sumRangeR (R' + 1) (fun r => (ofNat 3 / ofNat 4) ^ r * ofNat (compCount (K + 1) r))
        have hS_split : S = sumRangeR R' (fun r => (ofNat 3 / ofNat 4) ^ (r + 1) * ofNat (compCount (K + 1) (r + 1))) := by
          dsimp only [S]
          rw [show R' + 1 = 1 + R' by omega, sumRangeR_append_spnd, sumRangeR_succ, sumRangeR_zero,
              EReal.zero_add, hc0, ofNat_zero, EReal.mul_zero, EReal.zero_add]
          exact sumRangeR_congr fun i _ => by rw [Nat.add_comm 1 i]
        have hstep_le : S ≤ (ofNat 3 / ofNat 4) * S + (ofNat 3 / ofNat 4) *
            sumRangeR (R' + 1) (fun r => (ofNat 3 / ofNat 4) ^ r * ofNat (compCount K r)) := by
          conv => lhs; rw [hS_split]
          have hpt : ∀ r, (ofNat 3 / ofNat 4) ^ (r + 1) * ofNat (compCount (K + 1) (r + 1)) =
              (ofNat 3 / ofNat 4) * ((ofNat 3 / ofNat 4) ^ r * ofNat (compCount (K + 1) r)) +
              (ofNat 3 / ofNat 4) * ((ofNat 3 / ofNat 4) ^ r * ofNat (compCount K r)) := by
            intro r
            cases r with
            | zero =>
              have hKc0 : compCount K 0 = 0 := by
                unfold compCount
                have : ∀ N, sumRange N (fun u => fixedShiftCount K 0 u) = 0 := by
                  intro N; induction N with | zero => rfl | succ N ihn => change sumRange N _ + 0 = 0; omega
                exact this _
              rw [hc1, hc0, hKc0, ofNat_zero, EReal.mul_zero, EReal.mul_zero, EReal.mul_zero, EReal.add_zero]
            | succ r0 =>
              rw [compCount_pascal_spnd hK1 (by omega : 1 ≤ r0 + 1), ofNat_add]
              change (ofNat 3 / ofNat 4) ^ (r0 + 1) * (ofNat 3 / ofNat 4) * _ = _
              grind
          rw [sumRangeR_congr (fun r _ => hpt r), sumRangeR_add, sumRangeR_mul_left, sumRangeR_mul_left]
          have hle1 : sumRangeR R' (fun r => (ofNat 3 / ofNat 4) ^ r * ofNat (compCount (K + 1) r)) ≤ S := by
            dsimp only [S]; rw [sumRangeR_succ]
            exact le_add_of_nonneg_right_spnd (mul_nonneg (pow_nonneg_spnd h34_nn R') (ofNat_nonneg _))
          have hle2 : sumRangeR R' (fun r => (ofNat 3 / ofNat 4) ^ r * ofNat (compCount K r)) ≤
              sumRangeR (R' + 1) (fun r => (ofNat 3 / ofNat 4) ^ r * ofNat (compCount K r)) := by
            rw [sumRangeR_succ]
            exact le_add_of_nonneg_right_spnd (mul_nonneg (pow_nonneg_spnd h34_nn R') (ofNat_nonneg _))
          exact EReal.add_le_add (mul_le_mul_of_nonneg_left hle1 h34_nn) (mul_le_mul_of_nonneg_left hle2 h34_nn)
        have hih_use := ih hK1 (R' + 1)
        have h1 : S ≤ (ofNat 3 / ofNat 4) * S + (ofNat 3 / ofNat 4) * ofNat (3 ^ K) :=
          le_trans hstep_le (EReal.add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hih_use h34_nn))
        have h2 : inv (ofNat 4) * S ≤ ofNat 3 * inv (ofNat 4) * ofNat (3 ^ K) := by
          have h1' : (1 - ofNat 3 / ofNat 4) * S ≤ (ofNat 3 / ofNat 4) * ofNat (3 ^ K) := by
            clear hS_split hstep_le hih hih_use ih hc0 hc1; grind
          rw [h1sub, div_eq_mul_inv] at h1'; exact h1'
        have h3 := mul_le_mul_of_nonneg_left h2 (ofNat_nonneg 4)
        have hpow3 : ofNat (3 ^ (K + 1)) = ofNat 3 * ofNat (3 ^ K) := by
          rw [Nat.pow_succ, Nat.mul_comm, ofNat_mul]
        rw [hpow3]
        have hL : ofNat 4 * (inv (ofNat 4) * S) = S := by grind
        have hR : ofNat 4 * (ofNat 3 * inv (ofNat 4) * ofNat (3 ^ K)) = ofNat 3 * ofNat (3 ^ K) := by grind
        rwa [hL, hR] at h3

/-- Exponential tail bound for `compCount M r / 2^r` at `r ≥ R0`:
    `∑_{r = R0}^{R - 1} compCount M r / 2^r ≤ 3^M * (2 / 3)^R0` (`M ≥ 1`)! -/
private theorem compCount_prob_tail_le {M : Nat} (hM : 1 ≤ M) (R0 R : Nat) :
    sumRangeR R (fun r => if R0 ≤ r then inv (ofNat (2 ^ r)) * ofNat (compCount M r) else 0) ≤
      ofNat (3 ^ M) * (ofNat 2 / ofNat 3) ^ R0 := by
  have h32_ge1 : (1 : EReal) ≤ ofNat 3 / ofNat 2 := by
    rw [le_div_iff (ofNat_pos (by decide : 0 < 2)), EReal.one_mul]; exact ofNat_le_iff.mpr (by decide)
  have h23_pos : (0 : EReal) < ofNat 2 / ofNat 3 := div_pos (ofNat_pos (by decide)) (ofNat_pos (by decide))
  have h32_pos : (0 : EReal) < ofNat 3 / ofNat 2 := div_pos (ofNat_pos (by decide)) (ofNat_pos (by decide))
  have h2p : (0 : EReal) < ofNat 2 := ofNat_pos (by decide)
  have h3p : (0 : EReal) < ofNat 3 := ofNat_pos (by decide)
  have hc2 := mul_inv_cancel (ne_of_lt h2p).symm
  have hc3 := mul_inv_cancel (ne_of_lt h3p).symm
  have hprod1 : (ofNat 2 / ofNat 3) * (ofNat 3 / ofNat 2) = 1 := by
    rw [div_eq_mul_inv, div_eq_mul_inv]; grind
  have hpow_prod1 : ∀ n : Nat, (ofNat 2 / ofNat 3) ^ n * (ofNat 3 / ofNat 2) ^ n = 1 := fun n => by
    induction n with
    | zero => change (1 : EReal) * 1 = 1; rw [EReal.one_mul]
    | succ n ih =>
      change (ofNat 2 / ofNat 3) ^ n * (ofNat 2 / ofNat 3) * ((ofNat 3 / ofNat 2) ^ n * (ofNat 3 / ofNat 2)) = 1
      grind
  have hpt : ∀ r, (if R0 ≤ r then inv (ofNat (2 ^ r)) * ofNat (compCount M r) else 0) ≤
      (ofNat 2 / ofNat 3) ^ R0 * ((ofNat 3 / ofNat 4) ^ r * ofNat (compCount M r)) := by
    intro r
    by_cases hr : R0 ≤ r
    · rw [ite_eq_left hr]
      have hmono : (ofNat 3 / ofNat 2) ^ R0 ≤ (ofNat 3 / ofNat 2) ^ r := by
        rw [show r = R0 + (r - R0) by omega, pow_add_spnd]
        have h1 : 1 ≤ (ofNat 3 / ofNat 2) ^ (r - R0) := by
          have := pow_mono_spnd (le_of_lt zero_lt_one) h32_ge1 (r - R0); rwa [one_pow_spnd] at this
        have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt (pow_pos_spnd h32_pos R0))
        rwa [EReal.mul_one] at h2
      have h1 : (1 : EReal) ≤ (ofNat 2 / ofNat 3) ^ R0 * (ofNat 3 / ofNat 2) ^ r := by
        rw [← hpow_prod1 R0]; exact mul_le_mul_of_nonneg_left hmono (le_of_lt (pow_pos_spnd h23_pos R0))
      have h34_all : ∀ t : Nat, (ofNat 3 / ofNat 2) ^ t * inv (ofNat (2 ^ t)) = (ofNat 3 / ofNat 4) ^ t := fun t => by
        induction t with
        | zero =>
          rw [Nat.pow_zero, ofNat_one]; change (1 : EReal) * inv 1 = 1
          exact mul_inv_cancel (ne_of_lt zero_lt_one).symm
        | succ k ihk =>
          have h2k : ofNat (2 ^ (k + 1)) = ofNat (2 ^ k) * ofNat 2 := by rw [Nat.pow_succ, ofNat_mul]
          have h2kp : (0 : EReal) < ofNat (2 ^ k) := ofNat_pos (pow2_pos_spnd k)
          have hc2k := mul_inv_cancel (ne_of_lt h2kp).symm
          have hck1 := mul_inv_cancel (ne_of_lt (mul_pos h2kp h2p)).symm
          have hinv : inv (ofNat (2 ^ (k + 1))) = inv (ofNat (2 ^ k)) * inv (ofNat 2) := by rw [h2k]; grind
          have h4p : (0 : EReal) < ofNat 4 := ofNat_pos (by decide)
          have hc4 := mul_inv_cancel (ne_of_lt h4p).symm
          have h4e : (ofNat 4 : EReal) = ofNat 2 * ofNat 2 := by rw [← ofNat_mul]
          have hinv4 : inv (ofNat 4) = inv (ofNat 2) * inv (ofNat 2) := by
            have hc22 := mul_inv_cancel (ne_of_lt (mul_pos h2p h2p)).symm; rw [h4e]; grind
          change ((ofNat 3 / ofNat 2) ^ k * (ofNat 3 / ofNat 2)) * inv (ofNat (2 ^ (k + 1))) =
            (ofNat 3 / ofNat 4) ^ k * (ofNat 3 / ofNat 4)
          rw [hinv, ← ihk]; rw [div_eq_mul_inv, div_eq_mul_inv, hinv4]; grind
      have h34_eq := h34_all r
      have h2 := mul_le_mul_of_nonneg_right h1
        (mul_nonneg (inv_nonneg (ofNat_nonneg (2 ^ r))) (ofNat_nonneg (compCount M r)))
      rw [EReal.one_mul] at h2
      have hrew : (ofNat 2 / ofNat 3) ^ R0 * (ofNat 3 / ofNat 2) ^ r * (inv (ofNat (2 ^ r)) * ofNat (compCount M r)) =
          (ofNat 2 / ofNat 3) ^ R0 * ((ofNat 3 / ofNat 4) ^ r * ofNat (compCount M r)) := by
        rw [← h34_eq]; grind
      rwa [hrew] at h2
    · rw [ite_eq_right hr]
      exact mul_nonneg (le_of_lt (pow_pos_spnd h23_pos R0))
        (mul_nonneg (pow_nonneg_spnd (div_nonneg (ofNat_nonneg 3) (ofNat_nonneg 4)) r) (ofNat_nonneg _))
  refine le_trans (sumRangeR_le fun r _ => hpt r) ?_
  rw [sumRangeR_mul_left, EReal.mul_comm]
  exact mul_le_mul_of_nonneg_right (compCount_mgf_3_4_le M hM R) (le_of_lt (pow_pos_spnd h23_pos R0))

/-- Exact `3^M * 3^M * (2/3)^(8*M) = (256/729)^M` arithmetic identity! -/
private theorem pow3_sq_mul_two_thirds_8M (M : Nat) :
    ofNat (3 ^ M) * (ofNat (3 ^ M) * (ofNat 2 / ofNat 3) ^ (8 * M)) =
      (ofNat 256 / ofNat 729) ^ M := by
  have h3p : (0 : EReal) < ofNat 3 := ofNat_pos (by decide)
  have hc3 := mul_inv_cancel (ne_of_lt h3p).symm
  have hstep : ofNat 3 * (ofNat 3 * (ofNat 2 / ofNat 3) ^ 8) = ofNat 256 / ofNat 729 := by
    have h729p : (0 : EReal) < ofNat 729 := ofNat_pos (by decide)
    have hc729 := mul_inv_cancel (ne_of_lt h729p).symm
    have h28 : (ofNat 2 : EReal) ^ 8 = ofNat 256 := by rw [← ofNat_pow_spnd]
    have h36 : (ofNat 3 : EReal) ^ 6 = ofNat 729 := by rw [← ofNat_pow_spnd]
    have h38 : (ofNat 3 : EReal) ^ 8 = ofNat 3 * ofNat 3 * ofNat 729 := by
      rw [← h36, ← ofNat_pow_spnd, ← ofNat_pow_spnd, ← ofNat_mul, ← ofNat_mul]
    have hdiv_pow : (ofNat 2 / ofNat 3) ^ 8 = (ofNat 2) ^ 8 * inv ((ofNat 3) ^ 8) := by
      have hpow_inv : ∀ (a b : EReal) (n : Nat), 0 < b → (a / b) ^ n = a ^ n * inv (b ^ n) := by
        intro a b n hb
        induction n with
        | zero =>
          change (1 : EReal) = 1 * inv 1
          have := mul_inv_cancel (ne_of_lt zero_lt_one).symm; grind
        | succ n ihn =>
          have hbp := pow_pos_spnd hb n
          have hc1 := mul_inv_cancel (ne_of_lt hbp).symm
          have hc2 := mul_inv_cancel (ne_of_lt hb).symm
          have hc3' := mul_inv_cancel (ne_of_lt (mul_pos hbp hb)).symm
          change (a / b) ^ n * (a / b) = (a ^ n * a) * inv (b ^ n * b)
          rw [ihn, div_eq_mul_inv]
          have hinv : inv (b ^ n * b) = inv (b ^ n) * inv b := by grind
          rw [hinv]; grind
      exact hpow_inv (ofNat 2) (ofNat 3) 8 h3p
    rw [hdiv_pow, h28, h38, div_eq_mul_inv]
    have hc33 := mul_inv_cancel (ne_of_lt (mul_pos (mul_pos h3p h3p) h729p)).symm
    have hinv_sp : inv (ofNat 3 * ofNat 3 * ofNat 729) = inv (ofNat 3) * inv (ofNat 3) * inv (ofNat 729) := by grind
    rw [hinv_sp]; grind
  induction M with
  | zero => simp only [Nat.pow_zero, Nat.mul_zero, ofNat_one]; change (1 : EReal) * (1 * 1) = 1; grind
  | succ M ih =>
    have h8 : 8 * (M + 1) = 8 * M + 8 := by omega
    rw [Nat.pow_succ, ofNat_mul, h8, pow_add_spnd]
    change (ofNat (3 ^ M) * ofNat 3) * (ofNat (3 ^ M) * ofNat 3 * ((ofNat 2 / ofNat 3) ^ (8 * M) * (ofNat 2 / ofNat 3) ^ 8)) =
      (ofNat 256 / ofNat 729) ^ M * (ofNat 256 / ofNat 729)
    rw [← ih, ← hstep]; grind

/-! ### Part 1: Exact Lifted Syracuse Pushforward & CRT Tail Bound -/

/-- Reversed `m`-step Syracuse shift vector `[stepV2 (iter S (m-1) n), ..., stepV2 n]`. -/
def revShiftVec : Nat → Nat → List Nat
  | 0, _ => []
  | m + 1, n => stepV2 (iter S m n) :: revShiftVec m n

private theorem syrShift_revShiftVec (m n : Nat) : syrShift (revShiftVec m n) = totalShift m n := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [revShiftVec, syrShift, totalShift, ih]; omega

private theorem syrNum_revShiftVec_reverse (m n : Nat) :
    syrNum (revShiftVec m n).reverse = syracuseConst m n := by
  induction m with
  | zero => rfl
  | succ m ih =>
    cases m with
    | zero =>
      simp only [revShiftVec, List.reverse_cons, List.reverse_nil, List.nil_append, syrNum,
                 syracuseConst, totalShift, Nat.pow_zero, Nat.mul_zero, Nat.zero_add]
    | succ m' =>
      have hne : (revShiftVec (m' + 1) n).reverse ≠ [] := by
        intro hnil
        have hlen := congrArg List.length hnil
        simp only [List.length_reverse, revShiftVec, List.length_cons, List.length_nil] at hlen
        omega
      have hsyr_app : ∀ (a : Nat) (rest : List Nat), rest ≠ [] →
          syrNum (rest ++ [a]) = 3 * syrNum rest + 2 ^ syrShift rest := by
        intro a rest
        induction rest with
        | nil => intro h; exact absurd rfl h
        | cons b tl ihtl =>
          intro _
          cases tl with
          | nil =>
            simp only [List.cons_append, List.nil_append, syrNum, syrShift, List.length_singleton,
                       Nat.pow_one, Nat.add_zero, Nat.mul_one]
          | cons c tl2 =>
            have hne1 : c :: tl2 ≠ [] := by simp
            have hne2 : (c :: tl2) ++ [a] ≠ [] := by simp
            change syrNum (b :: ((c :: tl2) ++ [a])) = _
            rw [syrNum_cons_nonempty b ((c :: tl2) ++ [a]) hne2,
                syrNum_cons_nonempty b (c :: tl2) hne1, ihtl hne1]
            simp only [List.length_append, List.length_singleton, syrShift]
            rw [Nat.pow_succ, Nat.pow_add]; grind
      have hsh_rev : ∀ l : List Nat, syrShift l.reverse = syrShift l := by
        intro l; induction l with
        | nil => rfl
        | cons a tl ihtl =>
          have happ : ∀ l1 l2 : List Nat, syrShift (l1 ++ l2) = syrShift l1 + syrShift l2 := by
            intro l1 l2; induction l1 with | nil => simp [syrShift] | cons x xs ihx => simp [syrShift, ihx, Nat.add_assoc]
          simp only [List.reverse_cons, happ, syrShift, Nat.add_zero, ihtl]; omega
      rw [revShiftVec, List.reverse_cons, syracuseConst, hsyr_app _ _ hne, ih, hsh_rev, syrShift_revShiftVec]

private theorem cons_mem_revComps {m r : Nat} {l : List Nat} (hl : l ∈ revComps m r) :
    ∀ a, 1 ≤ a → a :: l ∈ revComps (m + 1) (r + a) := by
  intro a ha
  induction a with
  | zero => omega
  | succ a' ih =>
    cases a' with
    | zero =>
      rw [show r + 1 = r + 1 from rfl]
      unfold revComps
      exact List.mem_append_right _ (List.mem_map.mpr ⟨l, hl, rfl⟩)
    | succ a'' =>
      have hprev := ih (by omega)
      rw [show r + (a'' + 1 + 1) = (r + (a'' + 1)) + 1 by omega]
      unfold revComps
      exact List.mem_append_left _ (List.mem_map.mpr ⟨(a'' + 1) :: l, hprev, rfl⟩)

private theorem revShiftVec_mem_revComps (m : Nat) {n : Nat} (hodd : n % 2 = 1) :
    revShiftVec m n ∈ revComps m (totalShift m n) := by
  induction m with
  | zero => simp [revShiftVec, revComps, totalShift]
  | succ m ih =>
    simp only [revShiftVec, totalShift]
    exact cons_mem_revComps ih (stepV2 (iter S m n)) (stepV2_ge_one (iter_S_pos_odd m hodd).2)

/-- Exact odd-index cancellation mod `2^(r+1)` for `syracuseConst`:
    if `j1, j2 < 2^r` have `totalShift m = r` and identical `syracuseConst m`, then `j1 = j2`! -/
private theorem odd_inj_of_syracuseConst_eq {m r j1 j2 : Nat} (hj1 : j1 < 2 ^ r) (hj2 : j2 < 2 ^ r)
    (hts1 : totalShift m (2 * j1 + 1) = r) (hts2 : totalShift m (2 * j2 + 1) = r)
    (hc : syracuseConst m (2 * j1 + 1) = syracuseConst m (2 * j2 + 1)) : j1 = j2 := by
  have horb1 := syracuse_orbit_eq m (n := 2 * j1 + 1) (by omega)
  have horb2 := syracuse_orbit_eq m (n := 2 * j2 + 1) (by omega)
  rw [hts1] at horb1; rw [hts2] at horb2
  have hodd1 := (iter_S_pos_odd m (n := 2 * j1 + 1) (by omega)).2
  have hodd2 := (iter_S_pos_odd m (n := 2 * j2 + 1) (by omega)).2
  have hmod1 : (2 ^ r * iter S m (2 * j1 + 1)) % 2 ^ (r + 1) = 2 ^ r := by
    have hq := Nat.div_add_mod (iter S m (2 * j1 + 1)) 2
    rw [hodd1] at hq
    have h1 : 2 ^ r * iter S m (2 * j1 + 1) = 2 ^ r + 2 ^ (r + 1) * (iter S m (2 * j1 + 1) / 2) := by
      rw [Nat.pow_succ]; grind
    rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by rw [Nat.pow_succ]; have := pow2_pos_spnd r; omega)]
  have hmod2 : (2 ^ r * iter S m (2 * j2 + 1)) % 2 ^ (r + 1) = 2 ^ r := by
    have hq := Nat.div_add_mod (iter S m (2 * j2 + 1)) 2
    rw [hodd2] at hq
    have h1 : 2 ^ r * iter S m (2 * j2 + 1) = 2 ^ r + 2 ^ (r + 1) * (iter S m (2 * j2 + 1) / 2) := by
      rw [Nat.pow_succ]; grind
    rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by rw [Nat.pow_succ]; have := pow2_pos_spnd r; omega)]
  have heq_mod : (3 ^ m * (2 * j1 + 1) + syracuseConst m (2 * j1 + 1)) % 2 ^ (r + 1) =
      (3 ^ m * (2 * j2 + 1) + syracuseConst m (2 * j1 + 1)) % 2 ^ (r + 1) := by
    rw [← horb1, hmod1, ← hmod2, horb2, hc]
  have hsub : ∀ X Y C M : Nat, 0 < M → (X + C) % M = (Y + C) % M → X % M = Y % M := by
    intro X Y C M hMp hXY
    have hX := Nat.mod_lt X hMp; have hY := Nat.mod_lt Y hMp; have hC := Nat.mod_lt C hMp
    rw [Nat.add_mod X C, Nat.add_mod Y C] at hXY
    have hwrap : ∀ a b : Nat, a < M → b < M → M ≤ a + b → (a + b) % M = a + b - M := fun a b ha hb hge => by
      have h1 : a + b = (a + b - M) + M := by omega
      conv => lhs; rw [h1]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    by_cases hXC : X % M + C % M < M
    · by_cases hYC : Y % M + C % M < M
      · rw [Nat.mod_eq_of_lt hXC, Nat.mod_eq_of_lt hYC] at hXY; omega
      · rw [Nat.mod_eq_of_lt hXC, hwrap _ _ hY hC (by omega)] at hXY; omega
    · by_cases hYC : Y % M + C % M < M
      · rw [Nat.mod_eq_of_lt hYC, hwrap _ _ hX hC (by omega)] at hXY; omega
      · rw [hwrap _ _ hX hC (by omega), hwrap _ _ hY hC (by omega)] at hXY; omega
  have h3mod := hsub _ _ _ (2 ^ (r + 1)) (pow2_pos_spnd (r + 1)) heq_mod
  -- Cancel odd factor `3 ^ m` modulo `2 ^ (r + 1)`!
  have h3odd_all : ∀ k : Nat, 3 ^ k % 2 = 1 := fun k => by
    induction k with | zero => rfl | succ k' ihk => rw [Nat.pow_succ, Nat.mul_mod, ihk]
  have h3odd : 3 ^ m % 2 = 1 := h3odd_all m
  have hcancel_odd : ∀ K a b c : Nat, a % 2 = 1 → (a * b) % 2 ^ K = (a * c) % 2 ^ K → b % 2 ^ K = c % 2 ^ K := by
    intro K
    induction K with
    | zero => intro a b c _ _; simp [Nat.pow_zero, Nat.mod_one]
    | succ K ihK =>
      intro a b c ha hmod
      have hdvd : 2 ^ K ∣ 2 ^ (K + 1) := ⟨2, Nat.pow_succ 2 K⟩
      have hlow : b % 2 ^ K = c % 2 ^ K := ihK a b c ha (by
        have h1 := congrArg (· % 2 ^ K) hmod
        rwa [Nat.mod_mod_of_dvd _ hdvd, Nat.mod_mod_of_dvd _ hdvd] at h1)
      have h2K : 2 ^ (K + 1) = 2 ^ K * 2 := Nat.pow_succ 2 K
      have hdecomp : ∀ x : Nat, x % 2 ^ (K + 1) = x % 2 ^ K + 2 ^ K * ((x / 2 ^ K) % 2) := fun x => by
        have h1 := Nat.div_add_mod x (2 ^ K)
        have h2 := Nat.div_add_mod (x / 2 ^ K) 2
        have hlt1 : x % 2 ^ K < 2 ^ K := Nat.mod_lt x (pow2_pos_spnd K)
        have hlt2 : (x / 2 ^ K) % 2 < 2 := Nat.mod_lt _ (by decide)
        have hx : x = (x % 2 ^ K + 2 ^ K * ((x / 2 ^ K) % 2)) + 2 ^ (K + 1) * (x / 2 ^ K / 2) := by
          rw [h2K]; grind
        have hlt_tot : x % 2 ^ K + 2 ^ K * ((x / 2 ^ K) % 2) < 2 ^ (K + 1) := by
          rw [h2K]
          have h2e : (x / 2 ^ K) % 2 = 0 ∨ (x / 2 ^ K) % 2 = 1 := by omega
          rcases h2e with h0 | h0 <;> (rw [h0]; omega)
        conv => lhs; rw [hx]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt_tot]
      have hbm := hdecomp b
      have hcm := hdecomp c
      have hpar : (b / 2 ^ K) % 2 = (c / 2 ^ K) % 2 := by
        have hmul_b : (a * b) % 2 ^ (K + 1) = (a * (b % 2 ^ K) + 2 ^ K * (a * ((b / 2 ^ K) % 2))) % 2 ^ (K + 1) := by
          have hstep : (a * b) % 2 ^ (K + 1) = (a * (b % 2 ^ (K + 1))) % 2 ^ (K + 1) := by
            rw [Nat.mul_mod a b, Nat.mul_mod a (b % 2 ^ (K + 1)), Nat.mod_mod]
          rw [hstep, hbm, Nat.mul_add]
          have hr1 : a * (2 ^ K * ((b / 2 ^ K) % 2)) = 2 ^ K * (a * ((b / 2 ^ K) % 2)) := by ac_rfl
          rw [hr1]
        have hmul_c : (a * c) % 2 ^ (K + 1) = (a * (c % 2 ^ K) + 2 ^ K * (a * ((c / 2 ^ K) % 2))) % 2 ^ (K + 1) := by
          have hstep : (a * c) % 2 ^ (K + 1) = (a * (c % 2 ^ (K + 1))) % 2 ^ (K + 1) := by
            rw [Nat.mul_mod a c, Nat.mul_mod a (c % 2 ^ (K + 1)), Nat.mod_mod]
          rw [hstep, hcm, Nat.mul_add]
          have hr2 : a * (2 ^ K * ((c / 2 ^ K) % 2)) = 2 ^ K * (a * ((c / 2 ^ K) % 2)) := by ac_rfl
          rw [hr2]
        have h1 : (2 ^ K * (a * ((b / 2 ^ K) % 2)) + a * (c % 2 ^ K)) % 2 ^ (K + 1) =
            (2 ^ K * (a * ((c / 2 ^ K) % 2)) + a * (c % 2 ^ K)) % 2 ^ (K + 1) := by
          rw [Nat.add_comm _ (a * (c % 2 ^ K)), Nat.add_comm _ (a * (c % 2 ^ K)), ← hlow, ← hmul_b, hmod, hmul_c, hlow]
        have h2 := hsub _ _ (a * (c % 2 ^ K)) (2 ^ (K + 1)) (pow2_pos_spnd (K + 1)) h1
        rw [h2K, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at h2
        have h3 : (a * ((b / 2 ^ K) % 2)) % 2 = (a * ((c / 2 ^ K) % 2)) % 2 :=
          Nat.eq_of_mul_eq_mul_left (pow2_pos_spnd K) h2
        rw [Nat.mul_mod a, Nat.mul_mod a, ha, Nat.one_mul, Nat.one_mul, Nat.mod_mod, Nat.mod_mod, Nat.mod_mod, Nat.mod_mod] at h3
        exact h3
      rw [hbm, hcm, hlow, hpar]
  have hbc := hcancel_odd (r + 1) (3 ^ m) (2 * j1 + 1) (2 * j2 + 1) h3odd h3mod
  have hlt1 : 2 * j1 + 1 < 2 ^ (r + 1) := by rw [Nat.pow_succ]; omega
  have hlt2 : 2 * j2 + 1 < 2 ^ (r + 1) := by rw [Nat.pow_succ]; omega
  rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hbc
  omega

/-- Exact deterministic upper bound on lifted Syracuse counts via `liftCount_eq_filter_length`:
    `#{k < 2^r : totalShift m (2*k + 1) = r ∧ (2^r * v) % 3^(m+M) = syracuseConst m (2*k + 1) % 3^(m+M)} ≤ liftCount M m r v`! -/
theorem exactLiftCount_le_liftCount (M m r v : Nat) :
    sumRange (2 ^ r) (fun k =>
      if totalShift m (2 * k + 1) = r ∧ (2 ^ r * v) % 3 ^ (m + M) = syracuseConst m (2 * k + 1) % 3 ^ (m + M)
      then 1 else 0) ≤ liftCount M m r v := by
  rw [liftCount_eq_filter_length M m r v]
  let L := (revComps m r).filter (fun l => (2 ^ r * v) % 3 ^ (m + M) == syrNum l.reverse % 3 ^ (m + M))
  -- Build an injection from `{k < 2^r : P k}` into `Fin L.length` via `List.idxOf`!
  have hmem : ∀ k, totalShift m (2 * k + 1) = r ∧ (2 ^ r * v) % 3 ^ (m + M) = syracuseConst m (2 * k + 1) % 3 ^ (m + M) →
      revShiftVec m (2 * k + 1) ∈ L := by
    intro k hk
    dsimp only [L]
    rw [List.mem_filter]
    refine ⟨?_, ?_⟩
    · have hm := revShiftVec_mem_revComps m (n := 2 * k + 1) (by omega)
      rwa [hk.1] at hm
    · rw [syrNum_revShiftVec_reverse, hk.2, beq_self_eq_true]
  -- Count via injection into `L` using induction on `N = 2^r`:
  have hlist_inj : ∀ {α : Type} [DecidableEq α] (A : Nat) (P : Nat → Prop) (f : Nat → α) (xs : List α),
      (∀ i, i < A → P i → f i ∈ xs) →
      (∀ i j, i < A → j < A → P i → P j → f i = f j → i = j) →
      sumRange A (fun i => if P i then 1 else 0) ≤ xs.length := by
    intro α _ A P f xs
    induction xs generalizing A P with
    | nil =>
      intro hmem _
      have hz : sumRange A (fun i => if P i then 1 else 0) = 0 := by
        rw [sumRange_congr_spnd (g := fun _ => 0) (fun i hi => ite_eq_right fun hp => by
          have := hmem i hi hp; simp at this), sumRange_zero_spnd]
      rw [hz]; exact Nat.zero_le 0
    | cons x tl ih =>
      intro hmem hinj
      -- Split `{i < A : P i}` into `f i = x` (at most 1!) and `f i ≠ x` (all in `tl`)!
      have hsplit : sumRange A (fun i => if P i then 1 else 0) =
          sumRange A (fun i => if P i ∧ f i = x then 1 else 0) +
          sumRange A (fun i => if P i ∧ f i ≠ x then 1 else 0) := by
        rw [← sumRange_add_spnd]
        apply sumRange_congr_spnd; intro i _
        by_cases hp : P i
        · by_cases hx : f i = x
          · rw [ite_eq_left hp, ite_eq_left ⟨hp, hx⟩, ite_eq_right (fun h => h.2 hx)]
          · rw [ite_eq_left hp, ite_eq_right (fun h => hx h.2), ite_eq_left ⟨hp, hx⟩]
        · rw [ite_eq_right hp, ite_eq_right (fun h => hp h.1), ite_eq_right (fun h => hp h.1)]
      rw [hsplit, List.length_cons]
      have h1 : sumRange A (fun i => if P i ∧ f i = x then 1 else 0) ≤ 1 := by
        by_cases hex : ∃ i0, i0 < A ∧ P i0 ∧ f i0 = x
        · obtain ⟨i0, hi0, hp0, hf0⟩ := hex
          have hcon : sumRange A (fun i => if P i ∧ f i = x then 1 else 0) =
              sumRange A (fun i => if i = i0 then 1 else 0) :=
            sumRange_congr_spnd fun i hi => by
              by_cases he : i = i0
              · subst he; rw [ite_eq_left ⟨hp0, hf0⟩, ite_eq_left rfl]
              · rw [ite_eq_right (fun hc => he (hinj i i0 hi hi0 hc.1 hp0 (hc.2.trans hf0.symm))), ite_eq_right he]
          rw [hcon, sumRange_ite_eq_spnd A i0 (fun _ => 1) hi0]; exact Nat.le_refl 1
        · rw [sumRange_congr_spnd (g := fun _ => 0) (fun i hi => ite_eq_right fun h => hex ⟨i, hi, h⟩),
              sumRange_zero_spnd]; exact Nat.zero_le 1
      have h2 := ih A (fun i => P i ∧ f i ≠ x)
        (fun i hi hp => by
          have hm := hmem i hi hp.1
          rw [List.mem_cons] at hm
          rcases hm with heq | htl
          · exact absurd heq hp.2
          · exact htl)
        (fun i j hi hj hpi hpj hfe => hinj i j hi hj hpi.1 hpj.1 hfe)
      have h2' : sumRange A (fun i => if P i ∧ f i ≠ x then 1 else 0) ≤ tl.length := by
        have hcon : sumRange A (fun i => if P i ∧ f i ≠ x then 1 else 0) =
            sumRange A (fun i => @ite Nat (P i ∧ f i ≠ x) (Classical.propDecidable _) 1 0) :=
          sumRange_congr_spnd fun i _ => by by_cases hc : P i ∧ f i ≠ x <;> simp [hc]
        rw [hcon]; exact h2
      omega
  have hcon_goal : sumRange (2 ^ r) (fun k =>
        if totalShift m (2 * k + 1) = r ∧ (2 ^ r * v) % 3 ^ (m + M) = syracuseConst m (2 * k + 1) % 3 ^ (m + M)
        then 1 else 0) =
      sumRange (2 ^ r) (fun k =>
        @ite Nat (totalShift m (2 * k + 1) = r ∧ (2 ^ r * v) % 3 ^ (m + M) = syracuseConst m (2 * k + 1) % 3 ^ (m + M))
          (Classical.propDecidable _) 1 0) :=
    sumRange_congr_spnd fun k _ => by
      by_cases hc : totalShift m (2 * k + 1) = r ∧ (2 ^ r * v) % 3 ^ (m + M) = syracuseConst m (2 * k + 1) % 3 ^ (m + M) <;>
        simp [hc]
  rw [hcon_goal]
  exact hlist_inj (2 ^ r)
    (fun k => totalShift m (2 * k + 1) = r ∧ (2 ^ r * v) % 3 ^ (m + M) = syracuseConst m (2 * k + 1) % 3 ^ (m + M))
    (fun k => revShiftVec m (2 * k + 1)) L
    (fun k _ hk => hmem k hk)
    (fun k1 k2 hk1 hk2 hp1 hp2 hvec => by
      have hc : syracuseConst m (2 * k1 + 1) = syracuseConst m (2 * k2 + 1) := by
        rw [← syrNum_revShiftVec_reverse, ← syrNum_revShiftVec_reverse, hvec]
      exact odd_inj_of_syracuseConst_eq hk1 hk2 hp1.1 hp2.1 hc)

/-- Exact `syracuseConst` invariance under `2^(r+1)` lifts when `totalShift m (2*k + 1) = r`! -/
private theorem syracuseConst_lift_eq {m k r t : Nat} (hts : totalShift m (2 * k + 1) = r) :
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

/-- **DETERMINISTIC RESIDUE-REFINED SINGLE-SHIFT PUSHFORWARD (`odd_res_single_shift_pushforward_le`)**:
    For ANY forward-`S`-invariant `P`, ANY `M, m, r, X : Nat`, and ANY `w < 3^M`,
    weighting by ANY nonnegative `q : Nat → EReal` and summing over `w < 3^M` produces
    `liftMeasureConv q M m r u` directly! -/
theorem odd_res_weighted_single_shift_pushforward_le {P : Nat → Prop}
    (hS : ∀ n, 1 ≤ n → n % 2 = 1 → P n → P (S n))
    {q : Nat → EReal} (hq : ∀ w, 0 ≤ q w)
    (M m r X : Nat) :
    sumRangeR (3 ^ M) (fun w =>
      q w * ofNat (sumRange ((X + 1) / 2) (fun j =>
        if P (2 * j + 1) ∧ (2 * j + 1) % 3 ^ M = w ∧ totalShift m (2 * j + 1) = r then 1 else 0))) ≤
      sumRangeR (3 ^ (m + M)) (fun u =>
        liftMeasureConv q M m r u * ofNat (oddResCount P (m + M) (syrTargetScale m r X) u)) := by
  have hS_iter : ∀ t n, 1 ≤ n → n % 2 = 1 → P n → P (iter S t n) := by
    intro t; induction t with
    | zero => intro n _ _ hp; exact hp
    | succ t iht =>
      intro n hn hodd hp; rw [iter_succ_right]
      exact hS _ (iter_S_pos_odd t hodd).1 (iter_S_pos_odd t hodd).2 (iht n hn hodd hp)
  let N := 3 ^ (m + M)
  have hN_pos : 0 < N := pow3_pos_spnd (m + M)
  have hM_pos : 0 < 3 ^ M := pow3_pos_spnd M
  have hpow_eq : N = 3 ^ m * 3 ^ M := Nat.pow_add 3 m M
  -- For each `w < 3^M`, define the unique shifted target `z_w < N` with `z_w % 3^m = 0` and `(2^r * (z_w / 3^m)) % 3^M = w`.
  let zw : Nat → Nat := fun w => (((inv2ModPow3 M) ^ r * w) % 3 ^ M) * 3 ^ m
  have hzw_lt : ∀ w, zw w < N := fun w => by
    dsimp only [zw]
    have h1 := Nat.mod_lt ((inv2ModPow3 M) ^ r * w) hM_pos
    rw [hpow_eq, Nat.mul_comm (3 ^ m) (3 ^ M)]
    exact Nat.mul_lt_mul_of_pos_right h1 (pow3_pos_spnd m)
  -- Per-`w` deterministic counting bound!
  have hper_w : ∀ w, w < 3 ^ M →
      sumRange ((X + 1) / 2) (fun j =>
        if P (2 * j + 1) ∧ (2 * j + 1) % 3 ^ M = w ∧ totalShift m (2 * j + 1) = r then 1 else 0) ≤
      sumRange N (fun u =>
        sumRange N (fun v =>
          if (v + zw w) % N = u then
            liftCount M m r v * oddResCount P (m + M) (syrTargetScale m r X) u
          else 0)) := by
    intro w hw
    let Q := ((X + 1) / 2) / 2 ^ r + 1
    have hJ_le : (X + 1) / 2 ≤ Q * 2 ^ r := by
      dsimp only [Q]
      have hdm := Nat.div_add_mod ((X + 1) / 2) (2 ^ r)
      have hmod := Nat.mod_lt ((X + 1) / 2) (pow2_pos_spnd r)
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]; omega
    -- Enlarge to `Q * 2^r` and decompose `j = k + t * 2^r`!
    have hstep1 : sumRange ((X + 1) / 2) (fun j =>
          if P (2 * j + 1) ∧ (2 * j + 1) % 3 ^ M = w ∧ totalShift m (2 * j + 1) = r then 1 else 0) ≤
        sumRange (Q * 2 ^ r) (fun j =>
          if 2 * j + 1 ≤ X ∧ P (2 * j + 1) ∧ (2 * j + 1) % 3 ^ M = w ∧ totalShift m (2 * j + 1) = r then 1 else 0) := by
      have hsp : Q * 2 ^ r = (X + 1) / 2 + (Q * 2 ^ r - (X + 1) / 2) := by omega
      conv => rhs; arg 1; rw [hsp]
      rw [sumRange_append_spnd]
      have hcon : sumRange ((X + 1) / 2) (fun j =>
            if P (2 * j + 1) ∧ (2 * j + 1) % 3 ^ M = w ∧ totalShift m (2 * j + 1) = r then 1 else 0) =
          sumRange ((X + 1) / 2) (fun j =>
            if 2 * j + 1 ≤ X ∧ P (2 * j + 1) ∧ (2 * j + 1) % 3 ^ M = w ∧ totalShift m (2 * j + 1) = r then 1 else 0) :=
        sumRange_congr_spnd fun j hj => by
          have hle : 2 * j + 1 ≤ X := by omega
          by_cases h : P (2 * j + 1) ∧ (2 * j + 1) % 3 ^ M = w ∧ totalShift m (2 * j + 1) = r
          · rw [ite_eq_left h, ite_eq_left ⟨hle, h⟩]
          · rw [ite_eq_right h, ite_eq_right (fun hc => h hc.2)]
      rw [hcon]; exact Nat.le_add_right _ _
    refine Nat.le_trans hstep1 ?_
    rw [sumRange_mul_decomp_spnd Q (2 ^ r)]
    -- For each `k < 2^r`: define `vk k := ((inv2ModPow3 (m + M))^r * syracuseConst m (2*k+1)) % N`.
    let vk : Nat → Nat := fun k => ((inv2ModPow3 (m + M)) ^ r * syracuseConst m (2 * k + 1)) % N
    have hinner : ∀ k, k < 2 ^ r →
        sumRange Q (fun t =>
          if 2 * (k + t * 2 ^ r) + 1 ≤ X ∧ P (2 * (k + t * 2 ^ r) + 1) ∧
             (2 * (k + t * 2 ^ r) + 1) % 3 ^ M = w ∧ totalShift m (2 * (k + t * 2 ^ r) + 1) = r
          then 1 else 0) ≤
        if totalShift m (2 * k + 1) = r then
          oddResCount P (m + M) (syrTargetScale m r X) ((vk k + zw w) % N)
        else 0 := by
      intro k hk
      by_cases hkr : totalShift m (2 * k + 1) = r
      · rw [ite_eq_left hkr]
        unfold oddResCount; rw [countPred_eq_sumRange_spnd]
        have hcon_lhs : sumRange Q (fun t =>
              if 2 * (k + t * 2 ^ r) + 1 ≤ X ∧ P (2 * (k + t * 2 ^ r) + 1) ∧
                 (2 * (k + t * 2 ^ r) + 1) % 3 ^ M = w ∧ totalShift m (2 * (k + t * 2 ^ r) + 1) = r
              then 1 else 0) =
            sumRange Q (fun t =>
              @ite Nat (2 * (k + t * 2 ^ r) + 1 ≤ X ∧ P (2 * (k + t * 2 ^ r) + 1) ∧
                 (2 * (k + t * 2 ^ r) + 1) % 3 ^ M = w ∧ totalShift m (2 * (k + t * 2 ^ r) + 1) = r)
                (Classical.propDecidable _) 1 0) :=
          sumRange_congr_spnd fun t _ => by
            by_cases hc : 2 * (k + t * 2 ^ r) + 1 ≤ X ∧ P (2 * (k + t * 2 ^ r) + 1) ∧
               (2 * (k + t * 2 ^ r) + 1) % 3 ^ M = w ∧ totalShift m (2 * (k + t * 2 ^ r) + 1) = r <;> simp [hc]
        rw [hcon_lhs]
        refine sumRange_le_of_inj_spnd
          (P := fun t => 2 * (k + t * 2 ^ r) + 1 ≤ X ∧ P (2 * (k + t * 2 ^ r) + 1) ∧
              (2 * (k + t * 2 ^ r) + 1) % 3 ^ M = w ∧ totalShift m (2 * (k + t * 2 ^ r) + 1) = r)
          (Q := fun y => (y + 1) % 2 = 1 ∧ P (y + 1) ∧ (y + 1) % N = (vk k + zw w) % N)
          (f := fun t => iter S m (2 * (k + t * 2 ^ r) + 1) - 1) ?_ ?_
        · intro t _ ht
          have hpos_odd := iter_S_pos_odd m (n := 2 * (k + t * 2 ^ r) + 1) (by omega)
          have hsucc : iter S m (2 * (k + t * 2 ^ r) + 1) - 1 + 1 = iter S m (2 * (k + t * 2 ^ r) + 1) := by omega
          have horb := syracuse_orbit_eq m (n := 2 * (k + t * 2 ^ r) + 1) (by omega)
          have hclt := syracuseConst_lt_pow3_mul_pow2 (n := 2 * (k + t * 2 ^ r) + 1) (by omega) m
          rw [ht.2.2.2] at horb hclt
          have hle_X : 2 ^ r * iter S m (2 * (k + t * 2 ^ r) + 1) < 3 ^ m * X + 3 ^ m * 2 ^ r := by
            have h1 : 3 ^ m * (2 * (k + t * 2 ^ r) + 1) ≤ 3 ^ m * X := Nat.mul_le_mul_left _ ht.1
            omega
          have hy_le : iter S m (2 * (k + t * 2 ^ r) + 1) ≤ syrTargetScale m r X := by
            unfold syrTargetScale
            have hdm := Nat.div_add_mod (3 ^ m * X) (2 ^ r)
            have hmod := Nat.mod_lt (3 ^ m * X) (pow2_pos_spnd r)
            have hmul : 2 ^ r * iter S m (2 * (k + t * 2 ^ r) + 1) < 2 ^ r * ((3 ^ m * X) / 2 ^ r + 3 ^ m + 1) := by
              conv => rhs; rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_comm (2 ^ r) (3 ^ m)]
              omega
            have hlt2 := Nat.lt_of_mul_lt_mul_left hmul
            omega
          -- Key congruence: `iter S m (2*(k + t*2^r) + 1) % N = (vk k + zw w) % N`!
          have hres : iter S m (2 * (k + t * 2 ^ r) + 1) % N = (vk k + zw w) % N := by
            have h2vk : (2 ^ r * vk k) % N = syracuseConst m (2 * k + 1) % N := by
              dsimp only [vk]
              rw [Nat.mul_mod (2 ^ r), Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc,
                  Nat.mul_mod (2 ^ r * (inv2ModPow3 (m + M)) ^ r),
                  pow2_mul_pow_inv2ModPow3_mod (m + M) r, ← Nat.mul_mod, Nat.one_mul]
            have h2zw : (2 ^ r * zw w) % N = (3 ^ m * w) % N := by
              dsimp only [zw]
              rw [show 2 ^ r * (((inv2ModPow3 M) ^ r * w) % 3 ^ M * 3 ^ m) =
                    3 ^ m * (2 ^ r * (((inv2ModPow3 M) ^ r * w) % 3 ^ M)) by ac_rfl,
                  hpow_eq, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left]
              congr 1
              rw [Nat.mul_mod (2 ^ r), Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc,
                  Nat.mul_mod (2 ^ r * (inv2ModPow3 M) ^ r),
                  pow2_mul_pow_inv2ModPow3_mod M r, ← Nat.mul_mod, Nat.one_mul]
            have h3x : (3 ^ m * (2 * (k + t * 2 ^ r) + 1)) % N = (3 ^ m * w) % N := by
              rw [hpow_eq, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, ht.2.2.1, Nat.mod_eq_of_lt hw]
            have hsc := syracuseConst_lift_eq (t := t) hkr
            have h2y : (2 ^ r * iter S m (2 * (k + t * 2 ^ r) + 1)) % N = (2 ^ r * (vk k + zw w)) % N := by
              rw [horb, hsc, Nat.add_mod (3 ^ m * _), h3x, Nat.mul_add, Nat.add_mod (2 ^ r * vk k), h2vk, h2zw, Nat.add_comm]
            -- Multiply both sides by `(inv2ModPow3 (m + M)) ^ r` mod `N`!
            have hmul := congrArg (fun x => ((inv2ModPow3 (m + M)) ^ r * x) % N) h2y
            simp only [Nat.mul_mod ((inv2ModPow3 (m + M)) ^ r), Nat.mod_mod] at hmul
            rw [← Nat.mul_mod, ← Nat.mul_mod, ← Nat.mul_assoc, ← Nat.mul_assoc,
                Nat.mul_comm ((inv2ModPow3 (m + M)) ^ r) (2 ^ r),
                Nat.mul_mod (2 ^ r * (inv2ModPow3 (m + M)) ^ r),
                Nat.mul_mod (2 ^ r * (inv2ModPow3 (m + M)) ^ r),
                pow2_mul_pow_inv2ModPow3_mod (m + M) r, ← Nat.mul_mod, ← Nat.mul_mod,
                Nat.one_mul, Nat.one_mul] at hmul
            exact hmul
          refine ⟨by omega, ?_, ?_, ?_⟩
          · rw [hsucc]; exact hpos_odd.2
          · rw [hsucc]; exact hS_iter m _ (by omega) (by omega) ht.2.1
          · rw [hsucc]; exact hres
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
          exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (pow3_pos_spnd m) (pow2_pos_spnd _)) hmul
      · rw [ite_eq_right hkr]
        rw [sumRange_congr_spnd (g := fun _ => 0) (fun t _ => ite_eq_right fun ht => by
          have hmod : (2 * (k + t * 2 ^ r) + 1) % 2 ^ (r + 1) = (2 * k + 1) % 2 ^ (r + 1) := by
            have hrew : 2 * (k + t * 2 ^ r) + 1 = (2 * k + 1) + t * 2 ^ (r + 1) := by rw [Nat.pow_succ]; grind
            rw [hrew, Nat.add_mul_mod_self_right]
          have hts := (iter_S_totalShift_of_mod_pow2 (n := m) (B := r + 1)
            (by omega) (by omega) hmod (by omega)).1
          exact hkr (hts.trans ht.2.2.2)), sumRange_zero_spnd]
        exact Nat.le_refl 0
    refine Nat.le_trans (sumRange_le_spnd hinner) ?_
    -- Group `k < 2^r` by `v = vk k < N` and `u = (v + zw w) % N < N`!
    have hgroup : sumRange (2 ^ r) (fun k =>
          if totalShift m (2 * k + 1) = r then
            oddResCount P (m + M) (syrTargetScale m r X) ((vk k + zw w) % N)
          else 0) =
        sumRange N (fun u => sumRange N (fun v =>
          if (v + zw w) % N = u then
            sumRange (2 ^ r) (fun k => if totalShift m (2 * k + 1) = r ∧ vk k = v then 1 else 0) *
              oddResCount P (m + M) (syrTargetScale m r X) u
          else 0)) := by
      have hrow : ∀ k, k < 2 ^ r →
          (if totalShift m (2 * k + 1) = r then
            oddResCount P (m + M) (syrTargetScale m r X) ((vk k + zw w) % N) else 0) =
          sumRange N (fun u => sumRange N (fun v =>
            if (v + zw w) % N = u ∧ totalShift m (2 * k + 1) = r ∧ vk k = v then
              oddResCount P (m + M) (syrTargetScale m r X) u else 0)) := by
        intro k _
        by_cases hkr : totalShift m (2 * k + 1) = r
        · rw [ite_eq_left hkr]
          have hvk_lt : vk k < N := Nat.mod_lt _ hN_pos
          have hu_lt : (vk k + zw w) % N < N := Nat.mod_lt _ hN_pos
          have hinner_v : ∀ u, u < N →
              sumRange N (fun v =>
                if (v + zw w) % N = u ∧ totalShift m (2 * k + 1) = r ∧ vk k = v then
                  oddResCount P (m + M) (syrTargetScale m r X) u else 0) =
              if u = (vk k + zw w) % N then oddResCount P (m + M) (syrTargetScale m r X) u else 0 := by
            intro u _
            by_cases hu : u = (vk k + zw w) % N
            · rw [ite_eq_left hu]
              have hc : sumRange N (fun v =>
                    if (v + zw w) % N = u ∧ totalShift m (2 * k + 1) = r ∧ vk k = v then
                      oddResCount P (m + M) (syrTargetScale m r X) u else 0) =
                  sumRange N (fun v => if v = vk k then oddResCount P (m + M) (syrTargetScale m r X) u else 0) :=
                sumRange_congr_spnd fun v _ => by
                  by_cases hv : v = vk k
                  · rw [ite_eq_left ⟨by rw [hv, hu], hkr, hv.symm⟩, ite_eq_left hv]
                  · rw [ite_eq_right (fun hc => hv hc.2.2.symm), ite_eq_right hv]
              rw [hc, sumRange_ite_eq_spnd N (vk k) _ hvk_lt]
            · rw [ite_eq_right hu]
              rw [sumRange_congr_spnd (g := fun _ => 0) (fun v _ => ite_eq_right fun hc => by
                have hv := hc.2.2; rw [← hv] at hc; exact hu hc.1.symm), sumRange_zero_spnd]
          rw [sumRange_congr_spnd hinner_v, sumRange_ite_eq_spnd N ((vk k + zw w) % N) _ hu_lt]
        · rw [ite_eq_right hkr]
          symm
          rw [sumRange_congr_spnd (g := fun _ => 0) (fun u _ => by
            rw [sumRange_congr_spnd (g := fun _ => 0) (fun v _ => ite_eq_right fun hc => hkr hc.2.1),
                sumRange_zero_spnd]), sumRange_zero_spnd]
      rw [sumRange_congr_spnd hrow, sumRange_swap_spnd]
      apply sumRange_congr_spnd; intro u _
      rw [sumRange_swap_spnd]
      apply sumRange_congr_spnd; intro v _
      by_cases huv : (v + zw w) % N = u
      · rw [ite_eq_left huv, ← sumRange_mul_right_spnd]
        apply sumRange_congr_spnd; intro k _
        by_cases h : totalShift m (2 * k + 1) = r ∧ vk k = v
        · rw [ite_eq_left ⟨huv, h⟩, ite_eq_left h, Nat.one_mul]
        · rw [ite_eq_right (fun hc => h hc.2), ite_eq_right h, Nat.zero_mul]
      · rw [ite_eq_right huv]
        rw [sumRange_congr_spnd (g := fun _ => 0) (fun k _ => ite_eq_right fun hc => huv hc.1), sumRange_zero_spnd]
    rw [hgroup]
    apply sumRange_le_spnd; intro u _
    apply sumRange_le_spnd; intro v hv
    by_cases huv : (v + zw w) % N = u
    · rw [ite_eq_left huv, ite_eq_left huv]
      apply Nat.mul_le_mul_right
      -- Show `vk k = v ↔ (2^r * v) % N = syracuseConst m (2*k + 1) % N` and apply `exactLiftCount_le_liftCount`!
      have hiff : ∀ k, (totalShift m (2 * k + 1) = r ∧ vk k = v) ↔
          (totalShift m (2 * k + 1) = r ∧ (2 ^ r * v) % N = syracuseConst m (2 * k + 1) % N) := fun k => by
        constructor
        · intro ⟨h1, h2⟩; refine ⟨h1, ?_⟩
          rw [← h2]; dsimp only [vk]
          rw [Nat.mul_mod (2 ^ r), Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc,
              Nat.mul_mod (2 ^ r * (inv2ModPow3 (m + M)) ^ r),
              pow2_mul_pow_inv2ModPow3_mod (m + M) r, ← Nat.mul_mod, Nat.one_mul]
        · intro ⟨h1, h2⟩; refine ⟨h1, ?_⟩
          dsimp only [vk]
          rw [Nat.mul_mod ((inv2ModPow3 (m + M)) ^ r), ← h2, ← Nat.mul_mod, ← Nat.mul_assoc,
              Nat.mul_comm ((inv2ModPow3 (m + M)) ^ r) (2 ^ r),
              Nat.mul_mod (2 ^ r * (inv2ModPow3 (m + M)) ^ r),
              pow2_mul_pow_inv2ModPow3_mod (m + M) r, ← Nat.mul_mod, Nat.one_mul, Nat.mod_eq_of_lt hv]
      have hcon : sumRange (2 ^ r) (fun k => if totalShift m (2 * k + 1) = r ∧ vk k = v then 1 else 0) =
          sumRange (2 ^ r) (fun k =>
            if totalShift m (2 * k + 1) = r ∧ (2 ^ r * v) % N = syracuseConst m (2 * k + 1) % N then 1 else 0) :=
        sumRange_congr_spnd fun k _ => by
          by_cases h : totalShift m (2 * k + 1) = r ∧ vk k = v
          · rw [ite_eq_left h, ite_eq_left ((hiff k).mp h)]
          · rw [ite_eq_right h, ite_eq_right (fun hc => h ((hiff k).mpr hc))]
      rw [hcon]; exact exactLiftCount_le_liftCount M m r v
    · rw [ite_eq_right huv, ite_eq_right huv]; exact Nat.le_refl 0
  -- Multiply by `q w` and sum over `w < 3^M`!
  have h1 : sumRangeR (3 ^ M) (fun w =>
        q w * ofNat (sumRange ((X + 1) / 2) (fun j =>
          if P (2 * j + 1) ∧ (2 * j + 1) % 3 ^ M = w ∧ totalShift m (2 * j + 1) = r then 1 else 0))) ≤
      sumRangeR (3 ^ M) (fun w =>
        q w * sumRangeR N (fun u => sumRangeR N (fun v =>
          if (v + zw w) % N = u then
            ofNat (liftCount M m r v) * ofNat (oddResCount P (m + M) (syrTargetScale m r X) u)
          else 0))) := by
    apply sumRangeR_le; intro w hw
    have hle := ofNat_le_iff.mpr (hper_w w hw)
    have hcast : ofNat (sumRange N (fun u => sumRange N (fun v =>
          if (v + zw w) % N = u then liftCount M m r v * oddResCount P (m + M) (syrTargetScale m r X) u else 0))) =
        sumRangeR N (fun u => sumRangeR N (fun v =>
          if (v + zw w) % N = u then
            ofNat (liftCount M m r v) * ofNat (oddResCount P (m + M) (syrTargetScale m r X) u)
          else 0)) := by
      rw [← sumRangeR_ofNat_spnd]
      apply sumRangeR_congr; intro u _
      rw [← sumRangeR_ofNat_spnd]
      apply sumRangeR_congr; intro v _
      split <;> simp [ofNat_mul, ofNat_zero]
    rw [hcast] at hle
    exact mul_le_mul_of_nonneg_left hle (hq w)
  refine le_trans h1 ?_
  -- Swap sums `(w, u, v) ↦ (u, v, w)` and recognize `shiftedMeasure q M m r` via bijection `w ↦ zw w`!
  have hpush_q : sumRangeR (3 ^ M) (fun w =>
        q w * sumRangeR N (fun u => sumRangeR N (fun v =>
          if (v + zw w) % N = u then
            ofNat (liftCount M m r v) * ofNat (oddResCount P (m + M) (syrTargetScale m r X) u)
          else 0))) =
      sumRangeR N (fun u =>
        (sumRangeR N (fun v => sumRangeR (3 ^ M) (fun w =>
          if (v + zw w) % N = u then ofNat (liftCount M m r v) * q w else 0))) *
        ofNat (oddResCount P (m + M) (syrTargetScale m r X) u)) := by
    have hstepA : sumRangeR (3 ^ M) (fun w =>
          q w * sumRangeR N (fun u => sumRangeR N (fun v =>
            if (v + zw w) % N = u then
              ofNat (liftCount M m r v) * ofNat (oddResCount P (m + M) (syrTargetScale m r X) u)
            else 0))) =
        sumRangeR (3 ^ M) (fun w => sumRangeR N (fun u => sumRangeR N (fun v =>
          if (v + zw w) % N = u then
            (ofNat (liftCount M m r v) * q w) * ofNat (oddResCount P (m + M) (syrTargetScale m r X) u)
          else 0))) := by
      apply sumRangeR_congr; intro w _
      rw [← sumRangeR_mul_left]
      apply sumRangeR_congr; intro u _
      rw [← sumRangeR_mul_left]
      apply sumRangeR_congr; intro v _
      by_cases h : (v + zw w) % N = u
      · rw [ite_eq_left h, ite_eq_left h]; grind
      · rw [ite_eq_right h, ite_eq_right h, EReal.mul_zero]
    rw [hstepA, sumRangeR_swap]
    apply sumRangeR_congr; intro u _
    rw [sumRangeR_swap, ← sumRangeR_mul_right]
    apply sumRangeR_congr; intro v _
    rw [← sumRangeR_mul_right]
    apply sumRangeR_congr; intro w _
    by_cases h : (v + zw w) % N = u
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h, EReal.zero_mul]
  rw [hpush_q]
  apply le_of_eq_spnd
  apply sumRangeR_congr; intro u hu
  congr 1
  -- Show `∑_{v < N} ∑_{w < 3^M} [ (v + zw w) % N = u ] * liftCount M m r v * q w = liftMeasureConv q M m r u`!
  unfold liftMeasureConv
  apply sumRangeR_congr; intro v _
  rw [Nat.mod_eq_of_lt hu]
  have hN_sp : 3 ^ (m + M) = 3 ^ M * 3 ^ m := by rw [Nat.pow_add, Nat.mul_comm]
  conv => rhs; arg 1; rw [hN_sp]
  rw [sumRangeR_mul_decomp_spnd (3 ^ M) (3 ^ m)]
  -- Only `a = 0` survives in `shiftedMeasure q M m r (a + t * 3^m)`!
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
    · subst ha0; rw [ite_eq_left rfl]
      apply sumRangeR_congr; intro t _
      rw [Nat.zero_add]
      unfold shiftedMeasure
      rw [Nat.mul_mod_left, ite_eq_left rfl, Nat.mul_div_cancel _ (pow3_pos_spnd m)]
    · rw [ite_eq_right ha0]
      rw [sumRangeR_congr (g := fun _ => (0 : EReal)) (fun t _ => by
        unfold shiftedMeasure
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha, ite_eq_right ha0, EReal.mul_zero]
        split <;> rfl), sumRangeR_zero_fn]
  rw [houter, ElemTrig.sumRangeR_ite_eq (3 ^ m) 0 _ (pow3_pos_spnd m)]
  -- Bijection `w ↦ t = ((inv2ModPow3 M)^r * w) % 3^M` with inverse `t ↦ (2^r * t) % 3^M`!
  have hcon_w : sumRangeR (3 ^ M) (fun w =>
        if (v + zw w) % N = u then ofNat (liftCount M m r v) * q w else 0) =
      sumRangeR (3 ^ M) (fun w =>
        if (v + (((inv2ModPow3 M) ^ r * w) % 3 ^ M) * 3 ^ m) % N = u then
          ofNat (liftCount M m r v) * q ((2 ^ r * (((inv2ModPow3 M) ^ r * w) % 3 ^ M)) % 3 ^ M)
        else 0) :=
    sumRangeR_congr fun w hw => by
      have hinv : (2 ^ r * (((inv2ModPow3 M) ^ r * w) % 3 ^ M)) % 3 ^ M = w := by
        rw [Nat.mul_mod (2 ^ r), Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc,
            Nat.mul_mod (2 ^ r * (inv2ModPow3 M) ^ r), pow2_mul_pow_inv2ModPow3_mod M r,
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
        Nat.mul_mod (2 ^ r * (inv2ModPow3 M) ^ r), pow2_mul_pow_inv2ModPow3_mod M r,
        ← Nat.mul_mod, Nat.one_mul, Nat.mod_eq_of_lt hw]
  · intro t ht
    rw [Nat.mul_mod ((inv2ModPow3 M) ^ r), Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc,
        Nat.mul_comm ((inv2ModPow3 M) ^ r) (2 ^ r),
        Nat.mul_mod (2 ^ r * (inv2ModPow3 M) ^ r), pow2_mul_pow_inv2ModPow3_mod M r,
        ← Nat.mul_mod, Nat.one_mul, Nat.mod_eq_of_lt ht]

/-- **CRT Residue-Refined Shift-Tail Bound (`odd_res_tail_band_count_le`)**:
    For ANY `M, m, X : Nat` (`1 ≤ m`) and ANY `w < 3^M`:
      `#{j < (X + 1)/2 : (2*j + 1) % 3^M = w ∧ 5*m/2 < totalShift m (2*j + 1)}`
      `≤ (X / (2 * 3^M) + 2^(5*m/2)) * (9 * (3125 / 3456)^(m / 3))`! -/
theorem odd_res_tail_band_count_le {m : Nat} (hm : 1 ≤ m) (M X w : Nat) (hw : w < 3 ^ M) :
    ofNat (sumRange ((X + 1) / 2) (fun j =>
      if (2 * j + 1) % 3 ^ M = w ∧ 5 * m / 2 < totalShift m (2 * j + 1) then 1 else 0)) ≤
      (ofNat X * inv (ofNat (2 * 3 ^ M)) + ofNat (2 ^ (5 * m / 2))) *
        (ofNat 9 * (ofNat 3125 / ofNat 3456) ^ (m / 3)) := by
  let R2 := 5 * m / 2
  let K := 2 ^ R2 * 3 ^ M
  have hK_pos : 0 < K := Nat.mul_pos (pow2_pos_spnd R2) (pow3_pos_spnd M)
  let Q := ((X + 1) / 2 + K - 1) / K
  have hJ_le : (X + 1) / 2 ≤ Q * K := by
    dsimp only [Q]
    have hdm := Nat.div_add_mod ((X + 1) / 2 + K - 1) K
    have hmod := Nat.mod_lt ((X + 1) / 2 + K - 1) hK_pos
    rw [Nat.mul_comm] at hdm; omega
  -- Enlarge to `Q` full CRT blocks of size `K = 2^R2 * 3^M`!
  have henl : sumRange ((X + 1) / 2) (fun j =>
        if (2 * j + 1) % 3 ^ M = w ∧ R2 < totalShift m (2 * j + 1) then 1 else 0) ≤
      sumRange (Q * K) (fun j =>
        if (2 * j + 1) % 3 ^ M = w ∧ R2 < totalShift m (2 * j + 1) then 1 else 0) := by
    have hsp : Q * K = (X + 1) / 2 + (Q * K - (X + 1) / 2) := by omega
    conv => rhs; arg 1; rw [hsp]
    rw [sumRange_append_spnd]; exact Nat.le_add_right _ _
  -- Inside EVERY block `q < Q`, the count equals `C_bad := #{a < 2^R2 : R2 < totalShift m (2*a + 1)}`!
  let C_bad := sumRange (2 ^ R2) (fun a => if R2 < totalShift m (2 * a + 1) then 1 else 0)
  have hblock : ∀ q, sumRange K (fun j0 =>
        if (2 * (q * K + j0) + 1) % 3 ^ M = w ∧ R2 < totalShift m (2 * (q * K + j0) + 1) then 1 else 0) = C_bad := by
    intro q
    have hK_swap : K = 3 ^ M * 2 ^ R2 := Nat.mul_comm _ _
    rw [hK_swap, sumRange_mul_decomp_spnd (3 ^ M) (2 ^ R2)]
    dsimp only [C_bad]
    apply sumRange_congr_spnd; intro a _
    -- For fixed `a < 2^R2`, `totalShift m (2*(q*K + a + t*2^R2) + 1) > R2 ↔ totalShift m (2*a + 1) > R2`!
    have hts_iff : ∀ t, R2 < totalShift m (2 * (q * K + (a + t * 2 ^ R2)) + 1) ↔ R2 < totalShift m (2 * a + 1) := by
      intro t
      have hmod : (2 * (q * K + (a + t * 2 ^ R2)) + 1) % 2 ^ (R2 + 1) = (2 * a + 1) % 2 ^ (R2 + 1) := by
        have hrew : 2 * (q * K + (a + t * 2 ^ R2)) + 1 = (2 * a + 1) + (q * 3 ^ M + t) * 2 ^ (R2 + 1) := by
          dsimp only [K]; rw [Nat.pow_succ]; grind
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
    -- And as `t < 3^M` varies, `(2*(q*K + a + t*2^R2) + 1) % 3^M` hits `w` EXACTLY ONCE!
    have hres_uniq : sumRange (3 ^ M) (fun t =>
          if (2 * (q * K + (a + t * 2 ^ R2)) + 1) % 3 ^ M = w then 1 else 0) = 1 := by
      have hM_pos : 0 < 3 ^ M := pow3_pos_spnd M
      have hmod_simp : ∀ t, (2 * (q * K + (a + t * 2 ^ R2)) + 1) % 3 ^ M =
          ((2 * a + 1) + t * 2 ^ (R2 + 1)) % 3 ^ M := fun t => by
        have hrew : 2 * (q * K + (a + t * 2 ^ R2)) + 1 =
            ((2 * a + 1) + t * 2 ^ (R2 + 1)) + (2 * q * 2 ^ R2) * 3 ^ M := by
          dsimp only [K]; rw [Nat.pow_succ]; grind
        rw [hrew, Nat.add_mul_mod_self_right]
      let base := (2 * a + 1) % 3 ^ M
      let t0 := ((inv2ModPow3 M) ^ (R2 + 1) * (w + (3 ^ M - base))) % 3 ^ M
      have ht0_lt : t0 < 3 ^ M := Nat.mod_lt _ hM_pos
      have ht_iff : ∀ t, t < 3 ^ M → (((2 * a + 1) + t * 2 ^ (R2 + 1)) % 3 ^ M = w ↔ t = t0) := fun t ht => by
        constructor
        · intro heq
          have h1 : (t * 2 ^ (R2 + 1)) % 3 ^ M = (w + (3 ^ M - base)) % 3 ^ M := by
            have hb_lt : base < 3 ^ M := Nat.mod_lt _ hM_pos
            have hadd : ((2 * a + 1) + t * 2 ^ (R2 + 1) + (3 ^ M - base)) % 3 ^ M = (w + (3 ^ M - base)) % 3 ^ M := by
              rw [Nat.add_mod ((2 * a + 1) + t * 2 ^ (R2 + 1)), heq, ← Nat.mod_eq_of_lt hw, ← Nat.add_mod, Nat.mod_eq_of_lt hw]
            have hcancel : ((2 * a + 1) + t * 2 ^ (R2 + 1) + (3 ^ M - base)) % 3 ^ M = (t * 2 ^ (R2 + 1)) % 3 ^ M := by
              have hdm := Nat.div_add_mod (2 * a + 1) (3 ^ M)
              rw [Nat.mul_comm (3 ^ M) ((2 * a + 1) / 3 ^ M)] at hdm
              have hrew : (2 * a + 1) + t * 2 ^ (R2 + 1) + (3 ^ M - base) =
                  t * 2 ^ (R2 + 1) + ((2 * a + 1) / 3 ^ M + 1) * 3 ^ M := by
                dsimp only [base]; rw [Nat.add_mul, Nat.one_mul]; omega
              rw [hrew, Nat.add_mul_mod_self_right]
            rwa [hcancel] at hadd
          dsimp only [t0]
          rw [Nat.mul_mod ((inv2ModPow3 M) ^ (R2 + 1)), ← h1, ← Nat.mul_mod,
              show (inv2ModPow3 M) ^ (R2 + 1) * (t * 2 ^ (R2 + 1)) =
                   (2 ^ (R2 + 1) * (inv2ModPow3 M) ^ (R2 + 1)) * t by ac_rfl,
              Nat.mul_mod (2 ^ (R2 + 1) * (inv2ModPow3 M) ^ (R2 + 1)),
              pow2_mul_pow_inv2ModPow3_mod M (R2 + 1), ← Nat.mul_mod, Nat.one_mul, Nat.mod_eq_of_lt ht]
        · intro hte; subst hte
          have hb_lt : base < 3 ^ M := Nat.mod_lt _ hM_pos
          have h2t0 : (t0 * 2 ^ (R2 + 1)) % 3 ^ M = (w + (3 ^ M - base)) % 3 ^ M := by
            dsimp only [t0]
            rw [Nat.mul_mod _ (2 ^ (R2 + 1)), Nat.mod_mod, ← Nat.mul_mod,
                show (inv2ModPow3 M) ^ (R2 + 1) * (w + (3 ^ M - base)) * 2 ^ (R2 + 1) =
                     (2 ^ (R2 + 1) * (inv2ModPow3 M) ^ (R2 + 1)) * (w + (3 ^ M - base)) by ac_rfl,
                Nat.mul_mod (2 ^ (R2 + 1) * (inv2ModPow3 M) ^ (R2 + 1)),
                pow2_mul_pow_inv2ModPow3_mod M (R2 + 1), ← Nat.mul_mod, Nat.one_mul]
          rw [Nat.add_mod (2 * a + 1), h2t0]
          change (base + (w + (3 ^ M - base)) % 3 ^ M) % 3 ^ M = w
          have hbase_mod : base % 3 ^ M = base := Nat.mod_eq_of_lt hb_lt
          rw [← hbase_mod, ← Nat.add_mod, hbase_mod]
          have hrew : base + (w + (3 ^ M - base)) = w + 1 * 3 ^ M := by omega
          rw [hrew, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hw]
      have hcon : sumRange (3 ^ M) (fun t => if (2 * (q * K + (a + t * 2 ^ R2)) + 1) % 3 ^ M = w then 1 else 0) =
          sumRange (3 ^ M) (fun t => if t = t0 then 1 else 0) :=
        sumRange_congr_spnd fun t ht => by
          rw [hmod_simp t]
          by_cases h : t = t0
          · rw [ite_eq_left ((ht_iff t ht).mpr h), ite_eq_left h]
          · rw [ite_eq_right (fun hc => h ((ht_iff t ht).mp hc)), ite_eq_right h]
      rw [hcon, sumRange_ite_eq_spnd (3 ^ M) t0 (fun _ => 1) ht0_lt]
    have hK_back : sumRange (3 ^ M) (fun t =>
          if (2 * (q * (3 ^ M * 2 ^ R2) + (a + t * 2 ^ R2)) + 1) % 3 ^ M = w ∧
             R2 < totalShift m (2 * (q * (3 ^ M * 2 ^ R2) + (a + t * 2 ^ R2)) + 1) then 1 else 0) =
        sumRange (3 ^ M) (fun t =>
          if (2 * (q * K + (a + t * 2 ^ R2)) + 1) % 3 ^ M = w ∧
             R2 < totalShift m (2 * (q * K + (a + t * 2 ^ R2)) + 1) then 1 else 0) :=
      sumRange_congr_spnd fun t _ => by rw [← hK_swap]
    rw [hK_back]
    by_cases ha : R2 < totalShift m (2 * a + 1)
    · rw [ite_eq_left ha]
      conv => rhs; rw [← hres_uniq]
      apply sumRange_congr_spnd; intro t _
      have ht := (hts_iff t).mpr ha
      by_cases hw' : (2 * (q * K + (a + t * 2 ^ R2)) + 1) % 3 ^ M = w
      · rw [ite_eq_left ⟨hw', ht⟩, ite_eq_left hw']
      · rw [ite_eq_right (fun hc => hw' hc.1), ite_eq_right hw']
    · rw [ite_eq_right ha]
      rw [sumRange_congr_spnd (g := fun _ => 0) (fun t _ => ite_eq_right fun hc => ha ((hts_iff t).mp hc.2)),
          sumRange_zero_spnd]
  -- Sum over `Q` blocks: total ≤ `Q * C_bad`!
  have hQ_sum : sumRange (Q * K) (fun j =>
        if (2 * j + 1) % 3 ^ M = w ∧ R2 < totalShift m (2 * j + 1) then 1 else 0) = Q * C_bad := by
    induction Q with
    | zero => rw [Nat.zero_mul, Nat.zero_mul]; rfl
    | succ q ihq =>
      rw [Nat.succ_mul, sumRange_append_spnd, ihq, hblock q, Nat.succ_mul]
  -- Bound `C_bad`: `C_bad ≤ 2^R2 * (1 - negBinBandMass m (5*m/3) R2)` using `odd_tail_band_count_le` on `X = 2^(R2+1) - 1`?
  -- Even simpler: direct exact block sum via `block_syrCount_exact`!
  have hCbad_le : ofNat C_bad ≤ ofNat (2 ^ R2) * (ofNat 9 * (ofNat 3125 / ofNat 3456) ^ (m / 3)) := by
    -- Every `a < 2^R2` with `R2 < totalShift m (2*a + 1)` is NOT in `5*m/3 < totalShift ≤ R2`!
    have hle_tail : C_bad ≤ sumRange (2 ^ R2) (fun a =>
          if 5 * m / 3 < totalShift m (2 * a + 1) ∧ totalShift m (2 * a + 1) ≤ R2 then 0 else 1) :=
      sumRange_le_spnd fun a _ => by
        by_cases h : R2 < totalShift m (2 * a + 1)
        · rw [ite_eq_left h, ite_eq_right (by omega)]; exact Nat.le_refl 1
        · rw [ite_eq_right h]; exact Nat.zero_le _
    -- Exact count of `a < 2^R2` with `totalShift m (2*a + 1) ≤ R2` is `∑_{r ≤ R2} 2^(R2 - r) * compCount m r`!
    -- Even faster: use `odd_tail_band_count_le` at `X = 2 * 2^R2 - 1`? Wait: that adds `+ 2^R2`!
    -- Instead, prove `C_bad + ∑_{r = 5*m/3 + 1}^{R2} 2^(R2 - r) * compCount m r ≤ 2^R2` directly via `block_syrCount_exact`!
    have hgood_exact : sumRange (2 ^ R2) (fun a =>
          if 5 * m / 3 < totalShift m (2 * a + 1) ∧ totalShift m (2 * a + 1) ≤ R2 then 1 else 0) =
        sumRange (R2 - 5 * m / 3) (fun i =>
          2 ^ (R2 - (5 * m / 3 + 1 + i)) * compCount m (5 * m / 3 + 1 + i)) := by
      have htot_K : ∀ L, L ≤ R2 →
          sumRange (2 ^ R2) (fun a => if totalShift m (2 * a + 1) ≤ L then 1 else 0) =
            sumRange (L + 1) (fun s => 2 ^ (R2 - s) * compCount m s) := by
        intro L hLR
        have hpow : 2 ^ R2 = 2 ^ (R2 - L) * 2 ^ L := by rw [← Nat.pow_add, show R2 - L + L = R2 by omega]
        have hsub : ∀ q', sumRange (2 ^ L) (fun a => if totalShift m (2 * (q' * 2 ^ L + a) + 1) ≤ L then 1 else 0) =
            sumRange (L + 1) (fun s => 2 ^ (L - s) * compCount m s) := by
          intro q'
          have hrow : ∀ a, a < 2 ^ L →
              (if totalShift m (2 * (q' * 2 ^ L + a) + 1) ≤ L then 1 else 0) =
              sumRange (3 ^ m) (fun u =>
                if totalShift m (2 * (q' * 2 ^ L + a) + 1) ≤ L ∧ iter S m (2 * (q' * 2 ^ L + a) + 1) % 3 ^ m = u
                then 1 else 0) := by
            intro a _
            by_cases hle : totalShift m (2 * (q' * 2 ^ L + a) + 1) ≤ L
            · rw [ite_eq_left hle]
              have hc : sumRange (3 ^ m) (fun u =>
                    if totalShift m (2 * (q' * 2 ^ L + a) + 1) ≤ L ∧ iter S m (2 * (q' * 2 ^ L + a) + 1) % 3 ^ m = u
                    then 1 else 0) =
                  sumRange (3 ^ m) (fun u => if u = iter S m (2 * (q' * 2 ^ L + a) + 1) % 3 ^ m then 1 else 0) :=
                sumRange_congr_spnd fun u _ => by
                  by_cases hu : u = iter S m (2 * (q' * 2 ^ L + a) + 1) % 3 ^ m
                  · rw [ite_eq_left ⟨hle, hu.symm⟩, ite_eq_left hu]
                  · rw [ite_eq_right (fun h => hu h.2.symm), ite_eq_right hu]
              rw [hc, sumRange_ite_eq_spnd (3 ^ m) _ (fun _ => 1) (Nat.mod_lt _ (pow3_pos_spnd m))]
            · rw [ite_eq_right hle]; symm
              rw [sumRange_congr_spnd (g := fun _ => 0) (fun u _ => ite_eq_right fun h => hle h.1),
                  sumRange_zero_spnd]
          rw [sumRange_congr_spnd hrow, sumRange_swap_spnd]
          have hblk_sum : sumRange (3 ^ m) (fun u => sumRange (2 ^ L) (fun a =>
                if totalShift m (2 * (q' * 2 ^ L + a) + 1) ≤ L ∧ iter S m (2 * (q' * 2 ^ L + a) + 1) % 3 ^ m = u
                then 1 else 0)) =
              sumRange (3 ^ m) (fun u => sumRange (L + 1) (fun s => 2 ^ (L - s) * fixedShiftCount m s u)) :=
            sumRange_congr_spnd fun u hu => block_syrCount_exact (n := m) (K := L) (q := q') (r := u) hu
          rw [hblk_sum, sumRange_swap_spnd]
          apply sumRange_congr_spnd; intro s _
          rw [sumRange_mul_left_spnd]; rfl
        have hloop : ∀ T, sumRange (T * 2 ^ L) (fun a => if totalShift m (2 * a + 1) ≤ L then 1 else 0) =
            T * sumRange (L + 1) (fun s => 2 ^ (L - s) * compCount m s) := by
          intro T; induction T with
          | zero => simp [sumRange]
          | succ T ihT => rw [Nat.succ_mul, sumRange_append_spnd, ihT, hsub T, Nat.succ_mul]
        rw [hpow, hloop (2 ^ (R2 - L)), ← sumRange_mul_left_spnd]
        apply sumRange_congr_spnd; intro s hs
        rw [← Nat.mul_assoc, ← Nat.pow_add, show R2 - L + (L - s) = R2 - s by omega]
      have hdiff : sumRange (2 ^ R2) (fun a => if totalShift m (2 * a + 1) ≤ 5 * m / 3 then 1 else 0) +
            sumRange (2 ^ R2) (fun a => if 5 * m / 3 < totalShift m (2 * a + 1) ∧ totalShift m (2 * a + 1) ≤ R2 then 1 else 0) =
          sumRange (2 ^ R2) (fun a => if totalShift m (2 * a + 1) ≤ R2 then 1 else 0) := by
        rw [← sumRange_add_spnd]
        apply sumRange_congr_spnd; intro a _
        by_cases h1 : totalShift m (2 * a + 1) ≤ 5 * m / 3
        · rw [ite_eq_left h1, ite_eq_right (by omega), ite_eq_left (by dsimp only [R2]; omega)]
        · by_cases h2 : totalShift m (2 * a + 1) ≤ R2
          · rw [ite_eq_right h1, ite_eq_left ⟨by omega, h2⟩, ite_eq_left h2]
          · rw [ite_eq_right h1, ite_eq_right (fun h => h2 h.2), ite_eq_right h2]
      rw [htot_K (5 * m / 3) (by dsimp only [R2]; omega), htot_K R2 (Nat.le_refl R2)] at hdiff
      have hsp : R2 + 1 = (5 * m / 3 + 1) + (R2 - 5 * m / 3) := by dsimp only [R2]; omega
      have hsplit_rhs : sumRange (R2 + 1) (fun s => 2 ^ (R2 - s) * compCount m s) =
          sumRange (5 * m / 3 + 1) (fun s => 2 ^ (R2 - s) * compCount m s) +
          sumRange (R2 - 5 * m / 3) (fun i => 2 ^ (R2 - (5 * m / 3 + 1 + i)) * compCount m (5 * m / 3 + 1 + i)) := by
        rw [hsp, sumRange_append_spnd]
      rw [hsplit_rhs] at hdiff
      omega
    have hcomp : sumRange (2 ^ R2) (fun a =>
          if 5 * m / 3 < totalShift m (2 * a + 1) ∧ totalShift m (2 * a + 1) ≤ R2 then 0 else 1) +
        sumRange (2 ^ R2) (fun a =>
          if 5 * m / 3 < totalShift m (2 * a + 1) ∧ totalShift m (2 * a + 1) ≤ R2 then 1 else 0) = 2 ^ R2 := by
      rw [← sumRange_add_spnd]
      rw [sumRange_congr_spnd (g := fun _ => 1) (fun a _ => by split <;> omega), sumRange_const_spnd, Nat.mul_one]
    have hgood_R : ofNat (sumRange (R2 - 5 * m / 3) (fun i =>
          2 ^ (R2 - (5 * m / 3 + 1 + i)) * compCount m (5 * m / 3 + 1 + i))) =
        ofNat (2 ^ R2) * negBinBandMass m (5 * m / 3) R2 := by
      rw [← sumRangeR_ofNat_spnd]; unfold negBinBandMass; rw [← sumRangeR_mul_left]
      apply sumRangeR_congr; intro i hi
      have hle_r : 5 * m / 3 + 1 + i ≤ R2 := by dsimp only [R2]; omega
      have hge_m : m ≤ 5 * m / 3 + 1 + i := by omega
      rw [compCount_eq_binom hm (by omega), ofNat_mul]
      unfold negBinWeight; rw [ite_eq_left hge_m]
      have h2sp : ofNat (2 ^ R2) = ofNat (2 ^ (R2 - (5 * m / 3 + 1 + i))) * ofNat (2 ^ (5 * m / 3 + 1 + i)) := by
        rw [← ofNat_mul, ← Nat.pow_add, show R2 - (5 * m / 3 + 1 + i) + (5 * m / 3 + 1 + i) = R2 by omega]
      have hp : (0 : EReal) < ofNat (2 ^ (5 * m / 3 + 1 + i)) := ofNat_pos (pow2_pos_spnd _)
      have hc := mul_inv_cancel (ne_of_lt hp).symm
      rw [h2sp]; grind
    have hC_sub : ofNat C_bad ≤ ofNat (2 ^ R2) * (1 - negBinBandMass m (5 * m / 3) R2) := by
      have h1 := ofNat_le_iff.mpr hle_tail
      have h2 : ofNat (sumRange (2 ^ R2) (fun a =>
            if 5 * m / 3 < totalShift m (2 * a + 1) ∧ totalShift m (2 * a + 1) ≤ R2 then 0 else 1)) +
          ofNat (2 ^ R2) * negBinBandMass m (5 * m / 3) R2 = ofNat (2 ^ R2) := by
        rw [← hgood_R, ← hgood_exact, ← ofNat_add, hcomp]
      grind
    exact le_trans hC_sub (mul_le_mul_of_nonneg_left (one_sub_negBinBandMass_le hm) (ofNat_nonneg _))
  -- Combine `Q * C_bad` with `ofNat Q * ofNat (2^R2) ≤ ofNat X * inv (ofNat (2 * 3^M)) + ofNat (2^R2)`!
  have hQ_bound : ofNat Q * ofNat (2 ^ R2) ≤ ofNat X * inv (ofNat (2 * 3 ^ M)) + ofNat (2 ^ R2) := by
    have hQK_le : Q * K ≤ (X + 1) / 2 + K - 1 := by
      dsimp only [Q]
      have hdm := Nat.div_add_mod ((X + 1) / 2 + K - 1) K
      rw [Nat.mul_comm] at hdm; omega
    have h2QK : 2 * 3 ^ M * (Q * 2 ^ R2) ≤ X + 2 * 3 ^ M * 2 ^ R2 := by
      have hrew : 2 * 3 ^ M * (Q * 2 ^ R2) = 2 * (Q * K) := by dsimp only [K]; ac_rfl
      have hrew2 : 2 * 3 ^ M * 2 ^ R2 = 2 * K := by dsimp only [K]; ac_rfl
      rw [hrew, hrew2]; omega
    have hR := ofNat_le_iff.mpr h2QK
    rw [ofNat_mul, ofNat_mul, ofNat_add, ofNat_mul] at hR
    have h2Mp : (0 : EReal) < ofNat (2 * 3 ^ M) := ofNat_pos (Nat.mul_pos (by decide) (pow3_pos_spnd M))
    have hc2M := mul_inv_cancel (ne_of_lt h2Mp).symm
    have hm' := mul_le_mul_of_nonneg_right hR (inv_nonneg (le_of_lt h2Mp))
    rw [← ofNat_mul 2 (3 ^ M), ofNat_mul (2 * 3 ^ M) (2 ^ R2)] at hm'
    have hL : ofNat (2 * 3 ^ M) * (ofNat Q * ofNat (2 ^ R2)) * inv (ofNat (2 * 3 ^ M)) =
        ofNat Q * ofNat (2 ^ R2) := by
      rw [EReal.mul_comm (ofNat (2 * 3 ^ M)), EReal.mul_assoc, hc2M, EReal.mul_one]
    have hRt : (ofNat X + ofNat (2 * 3 ^ M) * ofNat (2 ^ R2)) * inv (ofNat (2 * 3 ^ M)) =
        ofNat X * inv (ofNat (2 * 3 ^ M)) + ofNat (2 ^ R2) := by
      rw [EReal.add_mul, EReal.mul_comm (ofNat (2 * 3 ^ M)), EReal.mul_assoc, hc2M, EReal.mul_one]
    rwa [hL, hRt] at hm'
  have h1 : ofNat (sumRange ((X + 1) / 2) (fun j =>
        if (2 * j + 1) % 3 ^ M = w ∧ R2 < totalShift m (2 * j + 1) then 1 else 0)) ≤
      ofNat Q * ofNat C_bad := by
    rw [← ofNat_mul, ← hQ_sum]; exact ofNat_le_iff.mpr henl
  have h2 := mul_le_mul_of_nonneg_left hCbad_le (ofNat_nonneg Q)
  have h3 := mul_le_mul_of_nonneg_right hQ_bound
    (mul_nonneg (ofNat_nonneg 9) (pow_nonneg_spnd (div_nonneg (ofNat_nonneg 3125) (ofNat_nonneg 3456)) (m / 3)))
  have hassoc : ofNat Q * (ofNat (2 ^ R2) * (ofNat 9 * (ofNat 3125 / ofNat 3456) ^ (m / 3))) =
      ofNat Q * ofNat (2 ^ R2) * (ofNat 9 * (ofNat 3125 / ofNat 3456) ^ (m / 3)) := by grind
  rw [hassoc] at h2
  exact le_trans h1 (le_trans h2 h3)

/-! ### Part 2: Exact Scale-Coupled Natural-Density Functional `syrNatDens` & One-Step Contraction -/

/-- Truncated scale-coupled fixed-shift natural-density functional at modulus `3^M`, cutoff `R`, scale `Z`. -/
noncomputable def syrNatDensR (P : Nat → Prop) (M R : Nat) (Z : EReal) : EReal :=
  inv Z * sumRangeR R (fun r =>
    sumRangeR (3 ^ M) (fun w =>
      ofNat (fixedShiftCount M r w) *
        ofNat (oddResCount P M (natFloor (ofNat (3 ^ M) * Z * inv (ofNat (2 ^ r)))) w)))

/-- Natural finite shift cutoff beyond which `natFloor (3^M * Z / 2^r) = 0`. -/
noncomputable def rCutoff (M : Nat) (Z : EReal) : Nat :=
  bitLenNat (natFloor (ofNat (3 ^ M) * Z))

/-- Exact scale-coupled fixed-shift natural-density functional `syrNatDens P M Z`. -/
noncomputable def syrNatDens (P : Nat → Prop) (M : Nat) (Z : EReal) : EReal :=
  syrNatDensR P M (rCutoff M Z) Z

theorem syrNatDensR_nonneg (P : Nat → Prop) (M R : Nat) {Z : EReal} (hZ : 0 ≤ Z) :
    0 ≤ syrNatDensR P M R Z :=
  mul_nonneg (inv_nonneg hZ) (sumRangeR_nonneg fun _ _ => sumRangeR_nonneg fun _ _ =>
    mul_nonneg (ofNat_nonneg _) (ofNat_nonneg _))

theorem syrNatDens_nonneg (P : Nat → Prop) (M : Nat) {Z : EReal} (hZ : 0 ≤ Z) :
    0 ≤ syrNatDens P M Z :=
  syrNatDensR_nonneg P M (rCutoff M Z) hZ

private theorem oddResCount_natFloor_zero_of_ge_rCutoff (P : Nat → Prop) (M : Nat) {Z : EReal} (hZ : 0 ≤ Z)
    {r : Nat} (hr : rCutoff M Z ≤ r) (w : Nat) :
    oddResCount P M (natFloor (ofNat (3 ^ M) * Z * inv (ofNat (2 ^ r)))) w = 0 := by
  have h3Z_nn : 0 ≤ ofNat (3 ^ M) * Z := mul_nonneg (ofNat_nonneg _) hZ
  have hlt_pow : natFloor (ofNat (3 ^ M) * Z) + 1 ≤ 2 ^ r := by
    have h1 : natFloor (ofNat (3 ^ M) * Z) < 2 ^ rCutoff M Z := lt_pow2_bitLenNat _
    have h2 : 2 ^ rCutoff M Z ≤ 2 ^ r := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hr
    omega
  have hlt_R : ofNat (3 ^ M) * Z < ofNat (2 ^ r) :=
    lt_of_lt_of_le (lt_ofNat_natFloor_succ h3Z_nn) (ofNat_le_iff.mpr hlt_pow)
  have h2rp : (0 : EReal) < ofNat (2 ^ r) := ofNat_pos (pow2_pos_spnd r)
  have hc2r := mul_inv_cancel (ne_of_lt h2rp).symm
  have hlt1 : ofNat (3 ^ M) * Z * inv (ofNat (2 ^ r)) < 1 := by
    have hm := mul_lt_mul_of_pos_right hlt_R (inv_pos h2rp)
    rwa [hc2r] at hm
  rw [natFloor_eq_zero_of_lt_one hlt1]; rfl

theorem syrNatDensR_eq_syrNatDens (P : Nat → Prop) (M : Nat) {R : Nat} {Z : EReal} (hZ : 0 ≤ Z)
    (hR : rCutoff M Z ≤ R) :
    syrNatDensR P M R Z = syrNatDens P M Z := by
  unfold syrNatDens syrNatDensR
  congr 1
  rw [show R = rCutoff M Z + (R - rCutoff M Z) by omega, sumRangeR_append_spnd]
  have hz : sumRangeR (R - rCutoff M Z) (fun i => sumRangeR (3 ^ M) (fun w =>
        ofNat (fixedShiftCount M (rCutoff M Z + i) w) *
          ofNat (oddResCount P M (natFloor (ofNat (3 ^ M) * Z * inv (ofNat (2 ^ (rCutoff M Z + i))))) w))) = 0 := by
    rw [sumRangeR_congr (g := fun _ => (0 : EReal)) (fun i _ => by
          rw [sumRangeR_congr (g := fun _ => (0 : EReal)) (fun w _ => by
                rw [oddResCount_natFloor_zero_of_ge_rCutoff P M hZ (by omega) w, ofNat_zero, EReal.mul_zero]),
              sumRangeR_zero_fn]),
        sumRangeR_zero_fn]
  rw [hz, EReal.add_zero]

theorem syrNatDensR_le_syrNatDens (P : Nat → Prop) (M R : Nat) {Z : EReal} (hZ : 0 ≤ Z) :
    syrNatDensR P M R Z ≤ syrNatDens P M Z := by
  by_cases hR : rCutoff M Z ≤ R
  · rw [syrNatDensR_eq_syrNatDens P M hZ hR]; exact le_refl _
  · unfold syrNatDens syrNatDensR
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg hZ)
    rw [show rCutoff M Z = R + (rCutoff M Z - R) by omega, sumRangeR_append_spnd]
    exact le_add_of_nonneg_right_spnd (sumRangeR_nonneg fun _ _ => sumRangeR_nonneg fun _ _ =>
      mul_nonneg (ofNat_nonneg _) (ofNat_nonneg _))

/-- At `M = 0`, `syrNatDens P 0 (ofNat X) = oddCountPred P X / X`! -/
theorem syrNatDens_zero (P : Nat → Prop) {X : Nat} (hX : 1 ≤ X) :
    syrNatDens P 0 (ofNat X) = ofNat (oddCountPred P X) / ofNat X := by
  have hrc : 1 ≤ rCutoff 0 (ofNat X) := by
    unfold rCutoff
    rw [Nat.pow_zero, ofNat_one, EReal.one_mul, natFloor_ofNat]
    have hbl := bitLenNat_mono hX
    have h1 : bitLenNat 1 = 1 := by rw [show (1 : Nat) = 2 ^ 0 by decide, bitLenNat_pow2]
    omega
  rw [← syrNatDensR_eq_syrNatDens P 0 (ofNat_nonneg X) (Nat.le_refl _)]
  unfold syrNatDensR
  rw [show rCutoff 0 (ofNat X) = 1 + (rCutoff 0 (ofNat X) - 1) by omega, sumRangeR_append_spnd]
  have hrest : sumRangeR (rCutoff 0 (ofNat X) - 1) (fun i =>
        sumRangeR (3 ^ 0) (fun w =>
          ofNat (fixedShiftCount 0 (1 + i) w) *
            ofNat (oddResCount P 0 (natFloor (ofNat (3 ^ 0) * ofNat X * inv (ofNat (2 ^ (1 + i))))) w))) = 0 := by
    rw [sumRangeR_congr (g := fun _ => (0 : EReal)) (fun i _ => by
          rw [sumRangeR_congr (g := fun _ => (0 : EReal)) (fun w _ => by
                have hf0 : fixedShiftCount 0 (1 + i) w = 0 := by rw [show 1 + i = i + 1 by omega]; rfl
                rw [hf0, ofNat_zero, EReal.zero_mul]),
              sumRangeR_zero_fn]),
        sumRangeR_zero_fn]
  rw [hrest, EReal.add_zero, sumRangeR_succ, sumRangeR_zero, EReal.zero_add,
      Nat.pow_zero, sumRangeR_succ, sumRangeR_zero, EReal.zero_add]
  have hf00 : fixedShiftCount 0 0 0 = 1 := rfl
  have hi1 : inv (1 : EReal) = 1 := by
    have := mul_inv_cancel (ne_of_lt zero_lt_one).symm; rwa [EReal.one_mul] at this
  rw [hf00, ofNat_one, EReal.one_mul, EReal.one_mul, hi1, EReal.mul_one, natFloor_ofNat]
  have hodd_eq : oddResCount P 0 X 0 = oddCountPred P X := by
    have hgen : ∀ N : Nat, oddResCount P 0 N 0 = oddCountPred P N := fun N => by
      induction N with
      | zero => rfl
      | succ N ih =>
        unfold oddResCount oddCountPred at ih ⊢
        simp only [countPred, ih]
        by_cases h : (N + 1) % 2 = 1 ∧ P (N + 1)
        · rw [ite_eq_left ⟨h.1, h.2, by rw [Nat.pow_zero, Nat.mod_one]⟩, ite_eq_left h]
        · rw [ite_eq_right (fun hc => h ⟨hc.1, hc.2.1⟩), ite_eq_right h]
    exact hgen X
  rw [hodd_eq, div_eq_mul_inv, EReal.mul_comm]

/-- Universal trivial upper bound: whenever `2^(8*M) ≤ Z`, `syrNatDens P M Z ≤ 3`! -/
theorem syrNatDens_le_three (P : Nat → Prop) (M : Nat) {Z : EReal} (hZ : ofNat (2 ^ (8 * M)) ≤ Z) :
    syrNatDens P M Z ≤ ofNat 3 := by
  have hZ_pos : 0 < Z := lt_of_lt_of_le (ofNat_pos (pow2_pos_spnd (8 * M))) hZ
  have hZ_nn : 0 ≤ Z := le_of_lt hZ_pos
  have hcZ := mul_inv_cancel (ne_of_lt hZ_pos).symm
  cases M with
  | zero =>
    have hX1 : 1 ≤ natFloor Z := (ofNat_le_iff_le_natFloor hZ_nn 1).mp (by
      rw [Nat.mul_zero, Nat.pow_zero] at hZ; exact hZ)
    have hrc : rCutoff 0 Z = bitLenNat (natFloor Z) := by
      unfold rCutoff; rw [Nat.pow_zero, ofNat_one, EReal.one_mul]
    have hrc1 : 1 ≤ rCutoff 0 Z := by
      rw [hrc]; have := bitLenNat_mono hX1
      have h1 : bitLenNat 1 = 1 := by rw [show (1 : Nat) = 2 ^ 0 by decide, bitLenNat_pow2]
      omega
    unfold syrNatDens syrNatDensR
    rw [show rCutoff 0 Z = 1 + (rCutoff 0 Z - 1) by omega, sumRangeR_append_spnd]
    have hrest : sumRangeR (rCutoff 0 Z - 1) (fun i =>
          sumRangeR (3 ^ 0) (fun w =>
            ofNat (fixedShiftCount 0 (1 + i) w) *
              ofNat (oddResCount P 0 (natFloor (ofNat (3 ^ 0) * Z * inv (ofNat (2 ^ (1 + i))))) w))) = 0 := by
      rw [sumRangeR_congr (g := fun _ => (0 : EReal)) (fun i _ => by
            rw [sumRangeR_congr (g := fun _ => (0 : EReal)) (fun w _ => by
                  have hf0 : fixedShiftCount 0 (1 + i) w = 0 := by rw [show 1 + i = i + 1 by omega]; rfl
                  rw [hf0, ofNat_zero, EReal.zero_mul]),
                sumRangeR_zero_fn]),
          sumRangeR_zero_fn]
    rw [hrest, EReal.add_zero, sumRangeR_succ, sumRangeR_zero, EReal.zero_add,
        Nat.pow_zero, sumRangeR_succ, sumRangeR_zero, EReal.zero_add]
    have hf00 : fixedShiftCount 0 0 0 = 1 := rfl
    have hi1 : inv (1 : EReal) = 1 := by
      have := mul_inv_cancel (ne_of_lt zero_lt_one).symm; rwa [EReal.one_mul] at this
    rw [hf00, ofNat_one, EReal.one_mul, EReal.one_mul, hi1, EReal.mul_one]
    have hcnt : oddResCount P 0 (natFloor Z) 0 ≤ natFloor Z := by
      have h1 : oddResCount P 0 (natFloor Z) 0 ≤ natFloor Z / 3 ^ 0 + 1 := oddResCount_le_div_add_one_spnd P 0 _ 0
      -- Better: `oddResCount P 0 N 0 ≤ N` by induction on `N`!
      clear h1
      induction natFloor Z with
      | zero => exact Nat.le_refl 0
      | succ k ihk => unfold oddResCount at ihk ⊢; simp only [countPred]; split <;> omega
    have h1 : inv Z * ofNat (oddResCount P 0 (natFloor Z) 0) ≤ inv Z * Z :=
      mul_le_mul_of_nonneg_left (le_trans (ofNat_le_iff.mpr hcnt) (ofNat_natFloor_le hZ_nn)) (inv_nonneg hZ_nn)
    rw [EReal.mul_comm (inv Z) Z, hcZ] at h1
    exact le_trans h1 (by rw [← ofNat_one]; exact ofNat_le_iff.mpr (by decide))
  | succ M' =>
    let M := M' + 1
    have hM1 : 1 ≤ M := by omega
    let R := rCutoff M Z
    unfold syrNatDens syrNatDensR
    rw [← sumRangeR_mul_left]
    -- Pointwise bound each `r < R`:
    -- If `2^r ≤ Z`, term ≤ `2 * (2^(-r) * compCount M r)`.
    -- If `Z < 2^r` (which forces `8*M ≤ r`!), term ≤ `3^M * (2^(-r) * compCount M r)`.
    have hpt : ∀ r, r < R →
        inv Z * sumRangeR (3 ^ M) (fun w =>
          ofNat (fixedShiftCount M r w) *
            ofNat (oddResCount P M (natFloor (ofNat (3 ^ M) * Z * inv (ofNat (2 ^ r)))) w)) ≤
        ofNat 2 * (inv (ofNat (2 ^ r)) * ofNat (compCount M r)) +
        (if 8 * M ≤ r then ofNat (3 ^ M) * (inv (ofNat (2 ^ r)) * ofNat (compCount M r)) else 0) := by
      intro r _
      have h2rp : (0 : EReal) < ofNat (2 ^ r) := ofNat_pos (pow2_pos_spnd r)
      have hc2r := mul_inv_cancel (ne_of_lt h2rp).symm
      have h3Mp : (0 : EReal) < ofNat (3 ^ M) := ofNat_pos (pow3_pos_spnd M)
      have hc3M := mul_inv_cancel (ne_of_lt h3Mp).symm
      have hY_nn : 0 ≤ ofNat (3 ^ M) * Z * inv (ofNat (2 ^ r)) :=
        mul_nonneg (mul_nonneg (ofNat_nonneg _) hZ_nn) (inv_nonneg (le_of_lt h2rp))
      by_cases h2rZ : ofNat (2 ^ r) ≤ Z
      · -- `2^r ≤ Z`: `oddResCount P M (natFloor Y) w ≤ Y / 3^M + 1 = Z / 2^r + 1 ≤ 2 * Z / 2^r`!
        have hcnt_le : ∀ w, ofNat (oddResCount P M (natFloor (ofNat (3 ^ M) * Z * inv (ofNat (2 ^ r)))) w) ≤
            ofNat 2 * (Z * inv (ofNat (2 ^ r))) := fun w => by
          have h1 := ofNat_le_iff.mpr (oddResCount_le_div_add_one_spnd P M (natFloor (ofNat (3 ^ M) * Z * inv (ofNat (2 ^ r)))) w)
          rw [ofNat_add, ofNat_one] at h1
          have hdiv : ofNat (natFloor (ofNat (3 ^ M) * Z * inv (ofNat (2 ^ r))) / 3 ^ M) ≤ Z * inv (ofNat (2 ^ r)) := by
            have hnat : 3 ^ M * (natFloor (ofNat (3 ^ M) * Z * inv (ofNat (2 ^ r))) / 3 ^ M) ≤
                natFloor (ofNat (3 ^ M) * Z * inv (ofNat (2 ^ r))) := Nat.mul_div_le _ _
            have hR1 := le_trans (ofNat_le_iff.mpr hnat) (ofNat_natFloor_le hY_nn)
            rw [ofNat_mul] at hR1
            have hm := mul_le_mul_of_nonneg_right hR1 (inv_nonneg (le_of_lt h3Mp))
            grind
          have h1le : (1 : EReal) ≤ Z * inv (ofNat (2 ^ r)) := by
            have hm := mul_le_mul_of_nonneg_right h2rZ (inv_nonneg (le_of_lt h2rp))
            rwa [hc2r] at hm
          have h2e : (ofNat 2 : EReal) = 1 + 1 := by rw [← ofNat_one, ← ofNat_add]
          rw [h2e]; grind
        have hsum_w : sumRangeR (3 ^ M) (fun w =>
              ofNat (fixedShiftCount M r w) *
                ofNat (oddResCount P M (natFloor (ofNat (3 ^ M) * Z * inv (ofNat (2 ^ r)))) w)) ≤
            ofNat (compCount M r) * (ofNat 2 * (Z * inv (ofNat (2 ^ r)))) := by
          have h1 := sumRangeR_le (n := 3 ^ M) fun w _ =>
            mul_le_mul_of_nonneg_left (hcnt_le w) (ofNat_nonneg (fixedShiftCount M r w))
          rw [sumRangeR_mul_right, sumRangeR_ofNat_spnd] at h1
          exact h1
        have hmul := mul_le_mul_of_nonneg_left hsum_w (inv_nonneg hZ_nn)
        have hsimpl : inv Z * (ofNat (compCount M r) * (ofNat 2 * (Z * inv (ofNat (2 ^ r))))) =
            ofNat 2 * (inv (ofNat (2 ^ r)) * ofNat (compCount M r)) := by grind
        rw [hsimpl] at hmul
        exact le_trans hmul (le_add_of_nonneg_right_spnd (by
          split
          · exact mul_nonneg (ofNat_nonneg _) (mul_nonneg (inv_nonneg (ofNat_nonneg _)) (ofNat_nonneg _))
          · exact le_refl 0))
      · -- `Z < 2^r`: hence `8 * M < r` (so `8 * M ≤ r`) AND `natFloor Y < 3^M` (so `oddResCount ≤ 1`)!
        have hZ_lt : Z < ofNat (2 ^ r) := EReal.not_le.mp h2rZ
        have h8M_le : 8 * M ≤ r := Classical.byContradiction fun hlt => by
          have hpow : 2 ^ r ≤ 2 ^ (8 * M) := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
          have hle := le_trans (ofNat_le_iff.mpr hpow) hZ
          exact EReal.not_le.mpr hZ_lt hle
        rw [ite_eq_left h8M_le]
        by_cases h3MZ : ofNat (3 ^ M) * Z < ofNat (2 ^ r)
        · -- `natFloor Y = 0`, so LHS = `0`!
          have hlt1 : ofNat (3 ^ M) * Z * inv (ofNat (2 ^ r)) < 1 := by
            have hm := mul_lt_mul_of_pos_right h3MZ (inv_pos h2rp); rwa [hc2r] at hm
          rw [natFloor_eq_zero_of_lt_one hlt1]
          have hz : sumRangeR (3 ^ M) (fun w => ofNat (fixedShiftCount M r w) * ofNat (oddResCount P M 0 w)) = 0 := by
            rw [sumRangeR_congr (g := fun _ => (0 : EReal)) (fun w _ => by
              change ofNat (fixedShiftCount M r w) * ofNat 0 = 0; rw [ofNat_zero, EReal.mul_zero]), sumRangeR_zero_fn]
          rw [hz, EReal.mul_zero]
          exact add_nonneg_spnd
            (mul_nonneg (ofNat_nonneg _) (mul_nonneg (inv_nonneg (ofNat_nonneg _)) (ofNat_nonneg _)))
            (mul_nonneg (ofNat_nonneg _) (mul_nonneg (inv_nonneg (ofNat_nonneg _)) (ofNat_nonneg _)))
        · -- `2^r ≤ 3^M * Z` AND `Z < 2^r`!
          have h2r_le : ofNat (2 ^ r) ≤ ofNat (3 ^ M) * Z := EReal.not_lt.mp h3MZ
          have hY_lt : ofNat (3 ^ M) * Z * inv (ofNat (2 ^ r)) < ofNat (3 ^ M) := by
            have h1 := mul_lt_mul_of_pos_left hZ_lt h3Mp
            have h2 := mul_lt_mul_of_pos_right h1 (inv_pos h2rp)
            have hR : ofNat (3 ^ M) * ofNat (2 ^ r) * inv (ofNat (2 ^ r)) = ofNat (3 ^ M) := by
              rw [EReal.mul_assoc, hc2r, EReal.mul_one]
            rwa [hR] at h2
          have hfl_lt : natFloor (ofNat (3 ^ M) * Z * inv (ofNat (2 ^ r))) < 3 ^ M := Classical.byContradiction fun hge => by
            have h1 : ofNat (3 ^ M) ≤ ofNat (natFloor (ofNat (3 ^ M) * Z * inv (ofNat (2 ^ r)))) := ofNat_le_iff.mpr (by omega)
            exact EReal.not_le.mpr hY_lt (le_trans h1 (ofNat_natFloor_le hY_nn))
          have hcnt_le1 : ∀ w, oddResCount P M (natFloor (ofNat (3 ^ M) * Z * inv (ofNat (2 ^ r)))) w ≤ 1 := fun w => by
            have h1 := oddResCount_le_div_add_one_spnd P M (natFloor (ofNat (3 ^ M) * Z * inv (ofNat (2 ^ r)))) w
            rw [Nat.div_eq_of_lt hfl_lt] at h1; omega
          have hsum_w : sumRangeR (3 ^ M) (fun w =>
                ofNat (fixedShiftCount M r w) *
                  ofNat (oddResCount P M (natFloor (ofNat (3 ^ M) * Z * inv (ofNat (2 ^ r)))) w)) ≤
              ofNat (compCount M r) := by
            have h1 := sumRangeR_le (n := 3 ^ M) fun w _ => by
              have hc := ofNat_le_iff.mpr (hcnt_le1 w); rw [ofNat_one] at hc
              have hm := mul_le_mul_of_nonneg_left hc (ofNat_nonneg (fixedShiftCount M r w))
              rwa [EReal.mul_one] at hm
            rwa [sumRangeR_ofNat_spnd] at h1
          have hinvZ_le : inv Z ≤ ofNat (3 ^ M) * inv (ofNat (2 ^ r)) := by
            have h1 := mul_le_mul_of_nonneg_right h2r_le (mul_nonneg (inv_nonneg hZ_nn) (inv_nonneg (le_of_lt h2rp)))
            grind
          have hmul := mul_le_mul hinvZ_le hsum_w
            (sumRangeR_nonneg fun _ _ => mul_nonneg (ofNat_nonneg _) (ofNat_nonneg _))
            (mul_nonneg (ofNat_nonneg _) (inv_nonneg (le_of_lt h2rp)))
          have hrew : ofNat (3 ^ M) * inv (ofNat (2 ^ r)) * ofNat (compCount M r) =
              ofNat (3 ^ M) * (inv (ofNat (2 ^ r)) * ofNat (compCount M r)) := by rw [EReal.mul_assoc]
          rw [hrew] at hmul
          have hnn1 : 0 ≤ ofNat 2 * (inv (ofNat (2 ^ r)) * ofNat (compCount M r)) :=
            mul_nonneg (ofNat_nonneg 2) (mul_nonneg (inv_nonneg (ofNat_nonneg _)) (ofNat_nonneg _))
          grind
    refine le_trans (sumRangeR_le hpt) ?_
    rw [sumRangeR_add, sumRangeR_mul_left]
    have hT1 : ofNat 2 * sumRangeR R (fun r => inv (ofNat (2 ^ r)) * ofNat (compCount M r)) ≤ ofNat 2 := by
      have hm := mul_le_mul_of_nonneg_left (compCount_prob_sum_le_one M R) (ofNat_nonneg 2)
      rwa [EReal.mul_one] at hm
    have hT2 : sumRangeR R (fun r => if 8 * M ≤ r then ofNat (3 ^ M) * (inv (ofNat (2 ^ r)) * ofNat (compCount M r)) else 0) ≤ 1 := by
      have hpull : sumRangeR R (fun r => if 8 * M ≤ r then ofNat (3 ^ M) * (inv (ofNat (2 ^ r)) * ofNat (compCount M r)) else 0) =
          ofNat (3 ^ M) * sumRangeR R (fun r => if 8 * M ≤ r then inv (ofNat (2 ^ r)) * ofNat (compCount M r) else 0) := by
        rw [← sumRangeR_mul_left]
        exact sumRangeR_congr fun r _ => by split <;> simp [EReal.mul_zero]
      rw [hpull]
      refine le_trans (mul_le_mul_of_nonneg_left (compCount_prob_tail_le hM1 (8 * M) R) (ofNat_nonneg (3 ^ M))) ?_
      rw [pow3_sq_mul_two_thirds_8M M]
      have hle1 : ofNat 256 / ofNat 729 ≤ (1 : EReal) := by
        rw [div_le_iff (ofNat_pos (by decide : 0 < 729)), EReal.one_mul]; exact ofNat_le_iff.mpr (by decide)
      have := pow_mono_spnd (div_nonneg (ofNat_nonneg 256) (ofNat_nonneg 729)) hle1 M
      rwa [one_pow_spnd] at this
    have h21 : (ofNat 2 : EReal) + 1 = ofNat 3 := by rw [← ofNat_one, ← ofNat_add]
    rw [← h21]
    exact EReal.add_le_add hT1 hT2

/-- Base-case vanishing: whenever `Z < 2^(u0 - M)` (`M ≤ u0`), `syrNatDens (BadOrbit (2^u0)) M Z = 0`! -/
theorem syrNatDens_badOrbit_eq_zero {u0 M : Nat} (hMu : M ≤ u0) {Z : EReal}
    (hZ0 : 0 ≤ Z) (hZlt : Z < ofNat (2 ^ (u0 - M))) :
    syrNatDens (BadOrbit (2 ^ u0)) M Z = 0 := by
  unfold syrNatDens syrNatDensR
  suffices hsum : sumRangeR (rCutoff M Z) (fun r => sumRangeR (3 ^ M) (fun w =>
      ofNat (fixedShiftCount M r w) *
        ofNat (oddResCount (BadOrbit (2 ^ u0)) M (natFloor (ofNat (3 ^ M) * Z * inv (ofNat (2 ^ r)))) w))) = 0 by
    rw [hsum, EReal.mul_zero]
  rw [sumRangeR_congr (g := fun _ => (0 : EReal)) (fun r _ => ?_), sumRangeR_zero_fn]
  by_cases hMr : M ≤ r
  · -- For `r ≥ M`, `3^M * Z / 2^r < (3/2)^M * 2^(u0 - M) ≤ 2^M * 2^(u0 - M) = 2^u0`!
    have hY_lt : ofNat (3 ^ M) * Z * inv (ofNat (2 ^ r)) < ofNat (2 ^ u0) := by
      have h2rp : (0 : EReal) < ofNat (2 ^ r) := ofNat_pos (pow2_pos_spnd r)
      have h3le : (ofNat (3 ^ M) : EReal) * inv (ofNat (2 ^ r)) ≤ ofNat (2 ^ M) := by
        have hnat : 3 ^ M ≤ 2 ^ M * 2 ^ r := by
          have h1 : 3 ^ M ≤ 4 ^ M := Nat.pow_le_pow_left (by decide) M
          have h2 : 4 ^ M = 2 ^ M * 2 ^ M := by
            rw [show (4 : Nat) = 2 * 2 by decide, Nat.mul_pow]
          have h3 : 2 ^ M ≤ 2 ^ r := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hMr
          rw [h2] at h1; exact Nat.le_trans h1 (Nat.mul_le_mul_left _ h3)
        have hR := ofNat_le_iff.mpr hnat
        rw [ofNat_mul] at hR
        have hc2r := mul_inv_cancel (ne_of_lt h2rp).symm
        have hm := mul_le_mul_of_nonneg_right hR (inv_nonneg (le_of_lt h2rp))
        grind
      have h3Z_lt : ofNat (3 ^ M) * Z * inv (ofNat (2 ^ r)) < ofNat (2 ^ M) * ofNat (2 ^ (u0 - M)) := by
        have h1 : ofNat (3 ^ M) * Z * inv (ofNat (2 ^ r)) = (ofNat (3 ^ M) * inv (ofNat (2 ^ r))) * Z := by grind
        rw [h1]
        have hpos : 0 < ofNat (3 ^ M) * inv (ofNat (2 ^ r)) := mul_pos (ofNat_pos (pow3_pos_spnd M)) (inv_pos h2rp)
        exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hZlt hpos)
          (mul_le_mul_of_nonneg_right h3le (ofNat_nonneg _))
      have hpow_eq : ofNat (2 ^ M) * ofNat (2 ^ (u0 - M)) = ofNat (2 ^ u0) := by
        rw [← ofNat_mul, ← Nat.pow_add, show M + (u0 - M) = u0 by omega]
      rwa [hpow_eq] at h3Z_lt
    have hfl_lt : natFloor (ofNat (3 ^ M) * Z * inv (ofNat (2 ^ r))) < 2 ^ u0 := Classical.byContradiction fun hge => by
      have hY_nn : 0 ≤ ofNat (3 ^ M) * Z * inv (ofNat (2 ^ r)) :=
        mul_nonneg (mul_nonneg (ofNat_nonneg _) hZ0) (inv_nonneg (ofNat_nonneg _))
      have h1 : ofNat (2 ^ u0) ≤ ofNat (natFloor (ofNat (3 ^ M) * Z * inv (ofNat (2 ^ r)))) := ofNat_le_iff.mpr (by omega)
      exact EReal.not_le.mpr hY_lt (le_trans h1 (ofNat_natFloor_le hY_nn))
    have hcnt0 : ∀ w, oddResCount (BadOrbit (2 ^ u0)) M (natFloor (ofNat (3 ^ M) * Z * inv (ofNat (2 ^ r)))) w = 0 := fun w => by
      have hgen : ∀ N, N < 2 ^ u0 → oddResCount (BadOrbit (2 ^ u0)) M N w = 0 := fun N => by
        induction N with
        | zero => intro _; rfl
        | succ N ih =>
          intro hlt
          unfold oddResCount; simp only [countPred]
          have hnot : ¬ ((N + 1) % 2 = 1 ∧ BadOrbit (2 ^ u0) (N + 1) ∧ (N + 1) % 3 ^ M = w) := fun hc => by
            have h0 := hc.2.1 0; simp only [iter] at h0; omega
          rw [ite_eq_right hnot, Nat.add_zero]
          exact ih (by omega)
      exact hgen _ hfl_lt
    rw [sumRangeR_congr (g := fun _ => (0 : EReal)) (fun w _ => by rw [hcnt0 w, ofNat_zero, EReal.mul_zero]),
        sumRangeR_zero_fn]
  · -- For `r < M`, `fixedShiftCount M r w = 0`!
    have hf0 : ∀ w, fixedShiftCount M r w = 0 := fun w => by
      have hsub : ∀ s m u, s < m → fixedShiftCount m s u = 0 := by
        intro s; induction s with
        | zero => intro m u h; cases m with | zero => omega | succ m' => rfl
        | succ s ihs =>
          intro m u h
          cases m with
          | zero => omega
          | succ m' =>
            rw [fixedShiftCount_succ, ihs (m' + 1) _ (by omega), ihs m' _ (by omega)]
            simp
      exact hsub r M w (by omega)
    rw [sumRangeR_congr (g := fun _ => (0 : EReal)) (fun w _ => by rw [hf0 w, ofNat_zero, EReal.zero_mul]),
        sumRangeR_zero_fn]

/-- **MASTER ONE-STEP DIRECT NATURAL-DENSITY CONTRACTION (`syrNatDens_step_contraction`)**:
    For ANY forward-`S`-invariant `P`, ANY `M, m, M1 : Nat`, ANY `Z : EReal`, and ANY `Φ ≥ 0`
    bounding `syrNatDens P M1 ((3^k / 2^s) * (1 + 2^(-m)) * Z)` on the good band `5*k/3 < s ≤ 5*k/2`
    (`k = M + m - M1`):
      `syrNatDens P M Z ≤ (1 + 2^(-m)) * Φ + 4 * syrFixedTVTrunc M1 (M + m) (5*(M+m)/2 + 1)`
      `  + [M ≥ 1] * (18 * (3125/3456)^(M/3) + (256/729)^M) + 18 * (3125/3456)^(m/3) + 54 * (3125/3456)^(k/3)`! -/
theorem syrNatDens_step_contraction {P : Nat → Prop}
    (hS : ∀ n, 1 ≤ n → n % 2 = 1 → P n → P (S n))
    {M m M1 : Nat} (hm : 1 ≤ m) (hM1 : 1 ≤ M1) (hM1_le : M1 ≤ M + m)
    (hk1 : 1 ≤ M + m - M1) (h16M1 : 16 * M1 ≤ 11 * (M + m))
    {Z Φ : EReal} (hΦ_nn : 0 ≤ Φ) (hZ_ge : ofNat (2 ^ (8 * (M + m))) ≤ Z)
    (hΦ_bd : ∀ s, 5 * (M + m - M1) / 3 < s → s ≤ 5 * (M + m - M1) / 2 →
      syrNatDens P M1 (ofNat (3 ^ (M + m - M1)) * ((1 + inv (ofNat (2 ^ m))) * Z) * inv (ofNat (2 ^ s))) ≤ Φ) :
    syrNatDens P M Z ≤
      (1 + inv (ofNat (2 ^ m))) * Φ +
      ofNat 4 * syrFixedTVTrunc M1 (M + m) (5 * (M + m) / 2 + 1) +
      (if 1 ≤ M then ofNat 18 * (ofNat 3125 / ofNat 3456) ^ (M / 3) + (ofNat 256 / ofNat 729) ^ M else 0) +
      ofNat 18 * (ofNat 3125 / ofNat 3456) ^ (m / 3) +
      ofNat 54 * (ofNat 3125 / ofNat 3456) ^ ((M + m - M1) / 3) := by
  let k := M + m - M1
  let R0 := 5 * M / 2
  let R1 := 5 * m / 2
  let Rmax := R0 + R1
  have hRmax_le : Rmax ≤ 5 * (M + m) / 2 := by dsimp only [Rmax, R0, R1]; omega
  have hZ_pos : 0 < Z := lt_of_lt_of_le (ofNat_pos (pow2_pos_spnd (8 * (M + m)))) hZ_ge
  have hZ_nn : 0 ≤ Z := le_of_lt hZ_pos
  have hcZ := mul_inv_cancel (ne_of_lt hZ_pos).symm
  let Z' : EReal := (1 + inv (ofNat (2 ^ m))) * Z
  have h1m_ge1 : (1 : EReal) ≤ 1 + inv (ofNat (2 ^ m)) := le_add_of_nonneg_right_spnd (inv_nonneg (ofNat_nonneg _))
  have h1m_le2 : 1 + inv (ofNat (2 ^ m)) ≤ ofNat 2 := by
    have hi : inv (ofNat (2 ^ m)) ≤ 1 := by
      have h1 := inv_le_inv zero_lt_one (by rw [← ofNat_one]; exact ofNat_le_iff.mpr (pow2_pos_spnd m))
      have hi1 : inv (1 : EReal) = 1 := by have := mul_inv_cancel (ne_of_lt zero_lt_one).symm; rwa [EReal.one_mul] at this
      rwa [hi1] at h1
    have h2e : (ofNat 2 : EReal) = 1 + 1 := by rw [← ofNat_one, ← ofNat_add]
    rw [h2e]; grind
  have hZ'_pos : 0 < Z' := mul_pos (lt_of_lt_of_le zero_lt_one h1m_ge1) hZ_pos
  have hZ'_nn : 0 ≤ Z' := le_of_lt hZ'_pos
  have hZ_le_Z' : Z ≤ Z' := by
    have hm := mul_le_mul_of_nonneg_right h1m_ge1 hZ_nn; rwa [EReal.one_mul] at hm
  have hcZ' := mul_inv_cancel (ne_of_lt hZ'_pos).symm
  let R_tot := max (rCutoff M Z) (R0 + 1)
  rw [← syrNatDensR_eq_syrNatDens P M hZ_nn (Nat.le_max_left _ _)]
  -- **STEP A**: Split `r0 < R_tot` into `r0 ≤ R0` and `R0 < r0 < R_tot`!
  have hsplit_r0 : syrNatDensR P M R_tot Z =
      syrNatDensR P M (R0 + 1) Z +
      inv Z * sumRangeR (R_tot - (R0 + 1)) (fun i =>
        sumRangeR (3 ^ M) (fun w =>
          ofNat (fixedShiftCount M (R0 + 1 + i) w) *
            ofNat (oddResCount P M (natFloor (ofNat (3 ^ M) * Z * inv (ofNat (2 ^ (R0 + 1 + i))))) w))) := by
    unfold syrNatDensR
    conv => lhs; arg 2; arg 1; rw [show R_tot = (R0 + 1) + (R_tot - (R0 + 1)) by have := Nat.le_max_right (rCutoff M Z) (R0 + 1); omega]
    rw [sumRangeR_append_spnd, EReal.mul_add]
  rw [hsplit_r0]
  -- Bound the `r0 > R0` tail!
  have htail_r0 : inv Z * sumRangeR (R_tot - (R0 + 1)) (fun i =>
        sumRangeR (3 ^ M) (fun w =>
          ofNat (fixedShiftCount M (R0 + 1 + i) w) *
            ofNat (oddResCount P M (natFloor (ofNat (3 ^ M) * Z * inv (ofNat (2 ^ (R0 + 1 + i))))) w))) ≤
      if 1 ≤ M then ofNat 18 * (ofNat 3125 / ofNat 3456) ^ (M / 3) + (ofNat 256 / ofNat 729) ^ M else 0 := by
    by_cases hM1 : 1 ≤ M
    · rw [ite_eq_left hM1]
      have hZ_8M : ofNat (2 ^ (8 * M)) ≤ Z :=
        le_trans (ofNat_le_iff.mpr (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 8 * M ≤ 8 * (M + m)))) hZ_ge
      rw [← sumRangeR_mul_left]
      have hpt : ∀ i, i < R_tot - (R0 + 1) →
          inv Z * sumRangeR (3 ^ M) (fun w =>
            ofNat (fixedShiftCount M (R0 + 1 + i) w) *
              ofNat (oddResCount P M (natFloor (ofNat (3 ^ M) * Z * inv (ofNat (2 ^ (R0 + 1 + i))))) w)) ≤
          ofNat 2 * (inv (ofNat (2 ^ (R0 + 1 + i))) * ofNat (compCount M (R0 + 1 + i))) +
          (if 8 * M ≤ R0 + 1 + i then ofNat (3 ^ M) * (inv (ofNat (2 ^ (R0 + 1 + i))) * ofNat (compCount M (R0 + 1 + i))) else 0) := by
        intro i _
        let r := R0 + 1 + i
        have h2rp : (0 : EReal) < ofNat (2 ^ r) := ofNat_pos (pow2_pos_spnd r)
        have hc2r := mul_inv_cancel (ne_of_lt h2rp).symm
        have h3Mp : (0 : EReal) < ofNat (3 ^ M) := ofNat_pos (pow3_pos_spnd M)
        have hc3M := mul_inv_cancel (ne_of_lt h3Mp).symm
        have hY_nn : 0 ≤ ofNat (3 ^ M) * Z * inv (ofNat (2 ^ r)) :=
          mul_nonneg (mul_nonneg (ofNat_nonneg _) hZ_nn) (inv_nonneg (le_of_lt h2rp))
        by_cases h2rZ : ofNat (2 ^ r) ≤ Z
        · have hcnt_le : ∀ w, ofNat (oddResCount P M (natFloor (ofNat (3 ^ M) * Z * inv (ofNat (2 ^ r)))) w) ≤
              ofNat 2 * (Z * inv (ofNat (2 ^ r))) := fun w => by
            have h1 := ofNat_le_iff.mpr (oddResCount_le_div_add_one_spnd P M (natFloor (ofNat (3 ^ M) * Z * inv (ofNat (2 ^ r)))) w)
            rw [ofNat_add, ofNat_one] at h1
            have hdiv : ofNat (natFloor (ofNat (3 ^ M) * Z * inv (ofNat (2 ^ r))) / 3 ^ M) ≤ Z * inv (ofNat (2 ^ r)) := by
              have hnat : 3 ^ M * (natFloor (ofNat (3 ^ M) * Z * inv (ofNat (2 ^ r))) / 3 ^ M) ≤
                  natFloor (ofNat (3 ^ M) * Z * inv (ofNat (2 ^ r))) := Nat.mul_div_le _ _
              have hR1 := le_trans (ofNat_le_iff.mpr hnat) (ofNat_natFloor_le hY_nn)
              rw [ofNat_mul] at hR1
              have hm' := mul_le_mul_of_nonneg_right hR1 (inv_nonneg (le_of_lt h3Mp))
              grind
            have h1le : (1 : EReal) ≤ Z * inv (ofNat (2 ^ r)) := by
              have hm' := mul_le_mul_of_nonneg_right h2rZ (inv_nonneg (le_of_lt h2rp)); rwa [hc2r] at hm'
            have h2e : (ofNat 2 : EReal) = 1 + 1 := by rw [← ofNat_one, ← ofNat_add]
            rw [h2e]; grind
          have hsum_w : sumRangeR (3 ^ M) (fun w =>
                ofNat (fixedShiftCount M r w) *
                  ofNat (oddResCount P M (natFloor (ofNat (3 ^ M) * Z * inv (ofNat (2 ^ r)))) w)) ≤
              ofNat (compCount M r) * (ofNat 2 * (Z * inv (ofNat (2 ^ r)))) := by
            have h1 := sumRangeR_le (n := 3 ^ M) fun w _ =>
              mul_le_mul_of_nonneg_left (hcnt_le w) (ofNat_nonneg (fixedShiftCount M r w))
            rwa [sumRangeR_mul_right, sumRangeR_ofNat_spnd] at h1
          have hmul := mul_le_mul_of_nonneg_left hsum_w (inv_nonneg hZ_nn)
          have hsimpl : inv Z * (ofNat (compCount M r) * (ofNat 2 * (Z * inv (ofNat (2 ^ r))))) =
              ofNat 2 * (inv (ofNat (2 ^ r)) * ofNat (compCount M r)) := by grind
          rw [hsimpl] at hmul
          exact le_trans hmul (le_add_of_nonneg_right_spnd (by
            split
            · exact mul_nonneg (ofNat_nonneg _) (mul_nonneg (inv_nonneg (ofNat_nonneg _)) (ofNat_nonneg _))
            · exact le_refl 0))
        · have hZ_lt : Z < ofNat (2 ^ r) := EReal.not_le.mp h2rZ
          have h8M_le : 8 * M ≤ r := Classical.byContradiction fun hlt => by
            have hpow : 2 ^ r ≤ 2 ^ (8 * M) := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
            exact EReal.not_le.mpr hZ_lt (le_trans (ofNat_le_iff.mpr hpow) hZ_8M)
          rw [ite_eq_left h8M_le]
          by_cases h3MZ : ofNat (3 ^ M) * Z < ofNat (2 ^ r)
          · have hlt1 : ofNat (3 ^ M) * Z * inv (ofNat (2 ^ r)) < 1 := by
              have hm' := mul_lt_mul_of_pos_right h3MZ (inv_pos h2rp); rwa [hc2r] at hm'
            rw [natFloor_eq_zero_of_lt_one hlt1]
            have hz : sumRangeR (3 ^ M) (fun w => ofNat (fixedShiftCount M r w) * ofNat (oddResCount P M 0 w)) = 0 := by
              rw [sumRangeR_congr (g := fun _ => (0 : EReal)) (fun w _ => by
                change ofNat (fixedShiftCount M r w) * ofNat 0 = 0; rw [ofNat_zero, EReal.mul_zero]), sumRangeR_zero_fn]
            rw [hz, EReal.mul_zero]
            exact add_nonneg_spnd
              (mul_nonneg (ofNat_nonneg _) (mul_nonneg (inv_nonneg (ofNat_nonneg _)) (ofNat_nonneg _)))
              (mul_nonneg (ofNat_nonneg _) (mul_nonneg (inv_nonneg (ofNat_nonneg _)) (ofNat_nonneg _)))
          · have h2r_le : ofNat (2 ^ r) ≤ ofNat (3 ^ M) * Z := EReal.not_lt.mp h3MZ
            have hY_lt : ofNat (3 ^ M) * Z * inv (ofNat (2 ^ r)) < ofNat (3 ^ M) := by
              have h1 := mul_lt_mul_of_pos_left hZ_lt h3Mp
              have h2 := mul_lt_mul_of_pos_right h1 (inv_pos h2rp)
              have hR : ofNat (3 ^ M) * ofNat (2 ^ r) * inv (ofNat (2 ^ r)) = ofNat (3 ^ M) := by
                rw [EReal.mul_assoc, hc2r, EReal.mul_one]
              rwa [hR] at h2
            have hfl_lt : natFloor (ofNat (3 ^ M) * Z * inv (ofNat (2 ^ r))) < 3 ^ M := Classical.byContradiction fun hge => by
              exact EReal.not_le.mpr hY_lt (le_trans (ofNat_le_iff.mpr (by omega)) (ofNat_natFloor_le hY_nn))
            have hcnt_le1 : ∀ w, oddResCount P M (natFloor (ofNat (3 ^ M) * Z * inv (ofNat (2 ^ r)))) w ≤ 1 := fun w => by
              have h1 := oddResCount_le_div_add_one_spnd P M (natFloor (ofNat (3 ^ M) * Z * inv (ofNat (2 ^ r)))) w
              rw [Nat.div_eq_of_lt hfl_lt] at h1; omega
            have hsum_w : sumRangeR (3 ^ M) (fun w =>
                  ofNat (fixedShiftCount M r w) *
                    ofNat (oddResCount P M (natFloor (ofNat (3 ^ M) * Z * inv (ofNat (2 ^ r)))) w)) ≤
                ofNat (compCount M r) := by
              have h1 := sumRangeR_le (n := 3 ^ M) fun w _ => by
                have hc := ofNat_le_iff.mpr (hcnt_le1 w); rw [ofNat_one] at hc
                have hm' := mul_le_mul_of_nonneg_left hc (ofNat_nonneg (fixedShiftCount M r w))
                rwa [EReal.mul_one] at hm'
              rwa [sumRangeR_ofNat_spnd] at h1
            have hinvZ_le : inv Z ≤ ofNat (3 ^ M) * inv (ofNat (2 ^ r)) := by
              have h1 := mul_le_mul_of_nonneg_right h2r_le (mul_nonneg (inv_nonneg hZ_nn) (inv_nonneg (le_of_lt h2rp)))
              grind
            have hmul := mul_le_mul hinvZ_le hsum_w
              (sumRangeR_nonneg fun _ _ => mul_nonneg (ofNat_nonneg _) (ofNat_nonneg _))
              (mul_nonneg (ofNat_nonneg _) (inv_nonneg (le_of_lt h2rp)))
            have hrew : ofNat (3 ^ M) * inv (ofNat (2 ^ r)) * ofNat (compCount M r) =
                ofNat (3 ^ M) * (inv (ofNat (2 ^ r)) * ofNat (compCount M r)) := by rw [EReal.mul_assoc]
            rw [hrew] at hmul
            have hnn1 : 0 ≤ ofNat 2 * (inv (ofNat (2 ^ r)) * ofNat (compCount M r)) :=
              mul_nonneg (ofNat_nonneg 2) (mul_nonneg (inv_nonneg (ofNat_nonneg _)) (ofNat_nonneg _))
            grind
      refine le_trans (sumRangeR_le hpt) ?_
      rw [sumRangeR_add, sumRangeR_mul_left]
      have hpart1 : ofNat 2 * sumRangeR (R_tot - (R0 + 1)) (fun i =>
            inv (ofNat (2 ^ (R0 + 1 + i))) * ofNat (compCount M (R0 + 1 + i))) ≤
          ofNat 18 * (ofNat 3125 / ofNat 3456) ^ (M / 3) := by
        -- Compare with `1 - negBinBandMass M (5*M/3) R0`!
        have hband_add : negBinBandMass M (5 * M / 3) R0 +
            sumRangeR (R_tot - (R0 + 1)) (fun i => inv (ofNat (2 ^ (R0 + 1 + i))) * ofNat (compCount M (R0 + 1 + i))) ≤ 1 := by
          have hband_le : negBinBandMass M (5 * M / 3) R0 ≤
              sumRangeR (R0 + 1) (fun r => inv (ofNat (2 ^ r)) * ofNat (compCount M r)) := by
            unfold negBinBandMass
            have hsp : R0 + 1 = (5 * M / 3 + 1) + (R0 - 5 * M / 3) := by dsimp only [R0]; omega
            conv => rhs; arg 1; rw [hsp]
            rw [sumRangeR_append_spnd]
            have hcon : sumRangeR (R0 - 5 * M / 3) (fun i => negBinWeight M (5 * M / 3 + 1 + i)) =
                sumRangeR (R0 - 5 * M / 3) (fun i => inv (ofNat (2 ^ (5 * M / 3 + 1 + i))) * ofNat (compCount M (5 * M / 3 + 1 + i))) :=
              sumRangeR_congr fun i _ => by
                have hge : M ≤ 5 * M / 3 + 1 + i := by omega
                unfold negBinWeight; rw [ite_eq_left hge, compCount_eq_binom hM1 (by omega), EReal.mul_comm]
            rw [hcon]
            have hnn := sumRangeR_nonneg (n := 5 * M / 3 + 1)
              (f := fun r => inv (ofNat (2 ^ r)) * ofNat (compCount M r))
              (fun _ _ => mul_nonneg (inv_nonneg (ofNat_nonneg _)) (ofNat_nonneg _))
            grind
          have htot := compCount_prob_sum_le_one M R_tot
          have hsp : R_tot = (R0 + 1) + (R_tot - (R0 + 1)) := by have := Nat.le_max_right (rCutoff M Z) (R0 + 1); omega
          rw [hsp, sumRangeR_append_spnd] at htot
          exact le_trans (EReal.add_le_add hband_le (le_refl _)) htot
        have hsub : sumRangeR (R_tot - (R0 + 1)) (fun i => inv (ofNat (2 ^ (R0 + 1 + i))) * ofNat (compCount M (R0 + 1 + i))) ≤
            1 - negBinBandMass M (5 * M / 3) R0 := by grind
        have h1 := le_trans (mul_le_mul_of_nonneg_left hsub (ofNat_nonneg 2))
          (mul_le_mul_of_nonneg_left (one_sub_negBinBandMass_le hM1) (ofNat_nonneg 2))
        have h18 : (ofNat 18 : EReal) = ofNat 2 * ofNat 9 := by rw [← ofNat_mul]
        rw [h18, EReal.mul_assoc]; exact h1
      have hpart2 : sumRangeR (R_tot - (R0 + 1)) (fun i =>
            if 8 * M ≤ R0 + 1 + i then ofNat (3 ^ M) * (inv (ofNat (2 ^ (R0 + 1 + i))) * ofNat (compCount M (R0 + 1 + i))) else 0) ≤
          (ofNat 256 / ofNat 729) ^ M := by
        have hle_full : sumRangeR (R_tot - (R0 + 1)) (fun i =>
              if 8 * M ≤ R0 + 1 + i then ofNat (3 ^ M) * (inv (ofNat (2 ^ (R0 + 1 + i))) * ofNat (compCount M (R0 + 1 + i))) else 0) ≤
            ofNat (3 ^ M) * sumRangeR R_tot (fun r => if 8 * M ≤ r then inv (ofNat (2 ^ r)) * ofNat (compCount M r) else 0) := by
          have hpull : sumRangeR (R_tot - (R0 + 1)) (fun i =>
                if 8 * M ≤ R0 + 1 + i then ofNat (3 ^ M) * (inv (ofNat (2 ^ (R0 + 1 + i))) * ofNat (compCount M (R0 + 1 + i))) else 0) =
              ofNat (3 ^ M) * sumRangeR (R_tot - (R0 + 1)) (fun i =>
                if 8 * M ≤ R0 + 1 + i then inv (ofNat (2 ^ (R0 + 1 + i))) * ofNat (compCount M (R0 + 1 + i)) else 0) := by
            rw [← sumRangeR_mul_left]; exact sumRangeR_congr fun _ _ => by split <;> simp [EReal.mul_zero]
          rw [hpull]
          apply mul_le_mul_of_nonneg_left _ (ofNat_nonneg (3 ^ M))
          have hsp : R_tot = (R0 + 1) + (R_tot - (R0 + 1)) := by have := Nat.le_max_right (rCutoff M Z) (R0 + 1); omega
          conv => rhs; arg 1; rw [hsp]
          rw [sumRangeR_append_spnd]
          have hnn := sumRangeR_nonneg (n := R0 + 1)
            (f := fun r => if 8 * M ≤ r then inv (ofNat (2 ^ r)) * ofNat (compCount M r) else 0)
            (fun _ _ => by split; exact mul_nonneg (inv_nonneg (ofNat_nonneg _)) (ofNat_nonneg _); exact le_refl 0)
          grind
        refine le_trans hle_full ?_
        rw [← pow3_sq_mul_two_thirds_8M M]
        exact mul_le_mul_of_nonneg_left (compCount_prob_tail_le hM1 (8 * M) R_tot) (ofNat_nonneg (3 ^ M))
      exact EReal.add_le_add hpart1 hpart2
    · have hM0 : M = 0 := by omega
      subst hM0; rw [ite_eq_right (by decide)]
      have hz : sumRangeR (R_tot - (R0 + 1)) (fun i =>
            sumRangeR (3 ^ 0) (fun w =>
              ofNat (fixedShiftCount 0 (R0 + 1 + i) w) *
                ofNat (oddResCount P 0 (natFloor (ofNat (3 ^ 0) * Z * inv (ofNat (2 ^ (R0 + 1 + i))))) w))) = 0 := by
        rw [sumRangeR_congr (g := fun _ => (0 : EReal)) (fun i _ => by
              rw [sumRangeR_congr (g := fun _ => (0 : EReal)) (fun w _ => by
                    have hf0 : fixedShiftCount 0 (R0 + 1 + i) w = 0 := by rw [show R0 + 1 + i = (R0 + i) + 1 by omega]; rfl
                    rw [hf0, ofNat_zero, EReal.zero_mul]),
                  sumRangeR_zero_fn]),
            sumRangeR_zero_fn]
      rw [hz, EReal.mul_zero]; exact le_refl 0
  -- **STEP B**: Push `syrNatDensR P M (R0 + 1) Z` forward by `m` steps (`r ≤ R1` vs `r > R1`)!
  have hpush_main : syrNatDensR P M (R0 + 1) Z ≤
      ofNat 18 * (ofNat 3125 / ofNat 3456) ^ (m / 3) +
      inv Z * sumRangeR (Rmax + 1) (fun R =>
        sumRangeR (3 ^ (m + M)) (fun u =>
          ofNat (fixedShiftCount (m + M) R u) *
            ofNat (oddResCount P (m + M) (natFloor (ofNat (3 ^ (m + M)) * Z' * inv (ofNat (2 ^ R)))) u))) := by
    unfold syrNatDensR
    -- Split each `r0 ≤ R0`, `w < 3^M` into `totalShift > R1` and `totalShift = r ≤ R1`!
    have hrow_r0 : ∀ r0, r0 < R0 + 1 →
        sumRangeR (3 ^ M) (fun w =>
          ofNat (fixedShiftCount M r0 w) *
            ofNat (oddResCount P M (natFloor (ofNat (3 ^ M) * Z * inv (ofNat (2 ^ r0)))) w)) ≤
        (Z * (inv (ofNat (2 ^ r0)) * ofNat (compCount M r0))) *
          (ofNat 18 * (ofNat 3125 / ofNat 3456) ^ (m / 3)) +
        sumRangeR (R1 + 1) (fun r =>
          sumRangeR (3 ^ (m + M)) (fun u =>
            liftMeasureConv (fun w => ofNat (fixedShiftCount M r0 w)) M m r u *
              ofNat (oddResCount P (m + M) (natFloor (ofNat (3 ^ (m + M)) * Z' * inv (ofNat (2 ^ (r0 + r))))) u))) := by
      intro r0 hr0
      let X0 := natFloor (ofNat (3 ^ M) * Z * inv (ofNat (2 ^ r0)))
      have hX0_split : ∀ w, w < 3 ^ M →
          ofNat (oddResCount P M X0 w) ≤
          (ofNat X0 * inv (ofNat (2 * 3 ^ M)) + ofNat (2 ^ R1)) *
            (ofNat 9 * (ofNat 3125 / ofNat 3456) ^ (m / 3)) +
          sumRangeR (R1 + 1) (fun r =>
            ofNat (sumRange ((X0 + 1) / 2) (fun j =>
              if P (2 * j + 1) ∧ (2 * j + 1) % 3 ^ M = w ∧ totalShift m (2 * j + 1) = r then 1 else 0))) := by
        intro w hw
        have hnat_sp : oddResCount P M X0 w ≤
            sumRange ((X0 + 1) / 2) (fun j => if (2 * j + 1) % 3 ^ M = w ∧ R1 < totalShift m (2 * j + 1) then 1 else 0) +
            sumRange (R1 + 1) (fun r => sumRange ((X0 + 1) / 2) (fun j =>
              if P (2 * j + 1) ∧ (2 * j + 1) % 3 ^ M = w ∧ totalShift m (2 * j + 1) = r then 1 else 0)) := by
          rw [oddResCount_eq_sumRange_spnd, sumRange_swap_spnd, ← sumRange_add_spnd]
          apply sumRange_le_spnd; intro j _
          by_cases hgood : P (2 * j + 1) ∧ (2 * j + 1) % 3 ^ M = w
          · rw [ite_eq_left hgood]
            by_cases hgt : R1 < totalShift m (2 * j + 1)
            · rw [ite_eq_left ⟨hgood.2, hgt⟩]; omega
            · have hle : totalShift m (2 * j + 1) < R1 + 1 := by omega
              have hcon : sumRange (R1 + 1) (fun r =>
                    if P (2 * j + 1) ∧ (2 * j + 1) % 3 ^ M = w ∧ totalShift m (2 * j + 1) = r then 1 else 0) =
                  sumRange (R1 + 1) (fun r => if r = totalShift m (2 * j + 1) then 1 else 0) :=
                sumRange_congr_spnd fun r _ => by
                  by_cases hr : r = totalShift m (2 * j + 1)
                  · rw [ite_eq_left ⟨hgood.1, hgood.2, hr.symm⟩, ite_eq_left hr]
                  · rw [ite_eq_right (fun hc => hr hc.2.2.symm), ite_eq_right hr]
              rw [hcon, sumRange_ite_eq_spnd (R1 + 1) _ (fun _ => 1) hle]; omega
          · rw [ite_eq_right hgood]; exact Nat.zero_le _
        have hR := ofNat_le_iff.mpr hnat_sp
        rw [ofNat_add] at hR
        conv at hR => rhs; arg 2; rw [← sumRangeR_ofNat_spnd]
        exact le_trans hR (EReal.add_le_add (odd_res_tail_band_count_le hm M X0 w hw) (le_refl _))
      have hstep1 := sumRangeR_le (n := 3 ^ M) fun w hw =>
        mul_le_mul_of_nonneg_left (hX0_split w hw) (ofNat_nonneg (fixedShiftCount M r0 w))
      have hstep2 : sumRangeR (3 ^ M) (fun w =>
            ofNat (fixedShiftCount M r0 w) *
              ((ofNat X0 * inv (ofNat (2 * 3 ^ M)) + ofNat (2 ^ R1)) *
                (ofNat 9 * (ofNat 3125 / ofNat 3456) ^ (m / 3)) +
              sumRangeR (R1 + 1) (fun r =>
                ofNat (sumRange ((X0 + 1) / 2) (fun j =>
                  if P (2 * j + 1) ∧ (2 * j + 1) % 3 ^ M = w ∧ totalShift m (2 * j + 1) = r then 1 else 0))))) =
          ofNat (compCount M r0) * ((ofNat X0 * inv (ofNat (2 * 3 ^ M)) + ofNat (2 ^ R1)) *
            (ofNat 9 * (ofNat 3125 / ofNat 3456) ^ (m / 3))) +
          sumRangeR (R1 + 1) (fun r => sumRangeR (3 ^ M) (fun w =>
            ofNat (fixedShiftCount M r0 w) *
              ofNat (sumRange ((X0 + 1) / 2) (fun j =>
                if P (2 * j + 1) ∧ (2 * j + 1) % 3 ^ M = w ∧ totalShift m (2 * j + 1) = r then 1 else 0)))) := by
        have h1 : sumRangeR (3 ^ M) (fun w =>
              ofNat (fixedShiftCount M r0 w) *
                ((ofNat X0 * inv (ofNat (2 * 3 ^ M)) + ofNat (2 ^ R1)) *
                  (ofNat 9 * (ofNat 3125 / ofNat 3456) ^ (m / 3)) +
                sumRangeR (R1 + 1) (fun r =>
                  ofNat (sumRange ((X0 + 1) / 2) (fun j =>
                    if P (2 * j + 1) ∧ (2 * j + 1) % 3 ^ M = w ∧ totalShift m (2 * j + 1) = r then 1 else 0))))) =
            sumRangeR (3 ^ M) (fun w =>
              ofNat (fixedShiftCount M r0 w) * ((ofNat X0 * inv (ofNat (2 * 3 ^ M)) + ofNat (2 ^ R1)) *
                (ofNat 9 * (ofNat 3125 / ofNat 3456) ^ (m / 3)))) +
            sumRangeR (3 ^ M) (fun w => sumRangeR (R1 + 1) (fun r =>
              ofNat (fixedShiftCount M r0 w) *
                ofNat (sumRange ((X0 + 1) / 2) (fun j =>
                  if P (2 * j + 1) ∧ (2 * j + 1) % 3 ^ M = w ∧ totalShift m (2 * j + 1) = r then 1 else 0)))) := by
          rw [← sumRangeR_add]
          exact sumRangeR_congr fun w _ => by rw [EReal.mul_add, sumRangeR_mul_left]
        rw [h1, sumRangeR_mul_right, sumRangeR_ofNat_spnd, sumRangeR_swap]; rfl
      rw [hstep2] at hstep1
      refine le_trans hstep1 (EReal.add_le_add ?_ ?_)
      · -- Bound `ofNat X0 * inv (ofNat (2 * 3^M)) + ofNat (2^R1) ≤ 2 * (Z * inv (ofNat (2^r0)))`!
        have h2r0p : (0 : EReal) < ofNat (2 ^ r0) := ofNat_pos (pow2_pos_spnd r0)
        have hc2r0 := mul_inv_cancel (ne_of_lt h2r0p).symm
        have h3Mp : (0 : EReal) < ofNat (3 ^ M) := ofNat_pos (pow3_pos_spnd M)
        have h2p : (0 : EReal) < ofNat 2 := ofNat_pos (by decide)
        have h23Mp : (0 : EReal) < ofNat (2 * 3 ^ M) := ofNat_pos (Nat.mul_pos (by decide) (pow3_pos_spnd M))
        have hc3M := mul_inv_cancel (ne_of_lt h3Mp).symm
        have hc23M := mul_inv_cancel (ne_of_lt h23Mp).symm
        have hX0_le : ofNat X0 * inv (ofNat (2 * 3 ^ M)) ≤ Z * inv (ofNat (2 ^ r0)) := by
          have h1 : ofNat X0 ≤ ofNat (3 ^ M) * Z * inv (ofNat (2 ^ r0)) :=
            ofNat_natFloor_le (mul_nonneg (mul_nonneg (ofNat_nonneg _) hZ_nn) (inv_nonneg (le_of_lt h2r0p)))
          have h2 : ofNat (3 ^ M) ≤ ofNat (2 * 3 ^ M) := ofNat_le_iff.mpr (by have := pow3_pos_spnd M; omega)
          have hinv_le : inv (ofNat (2 * 3 ^ M)) ≤ inv (ofNat (3 ^ M)) := inv_le_inv h3Mp h2
          have h3 := mul_le_mul h1 hinv_le (inv_nonneg (le_of_lt h23Mp))
            (mul_nonneg (mul_nonneg (ofNat_nonneg _) hZ_nn) (inv_nonneg (le_of_lt h2r0p)))
          have hsimpl : ofNat (3 ^ M) * Z * inv (ofNat (2 ^ r0)) * inv (ofNat (3 ^ M)) = Z * inv (ofNat (2 ^ r0)) := by
            grind
          rwa [hsimpl] at h3
        have h2R1_le : ofNat (2 ^ R1) ≤ Z * inv (ofNat (2 ^ r0)) := by
          have hpow : 2 ^ (r0 + R1) ≤ 2 ^ (8 * (M + m)) :=
            Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by dsimp only [R0, R1] at *; omega)
          have h1 : ofNat (2 ^ r0) * ofNat (2 ^ R1) ≤ Z := by
            rw [← ofNat_mul, ← Nat.pow_add]; exact le_trans (ofNat_le_iff.mpr hpow) hZ_ge
          have hm' := mul_le_mul_of_nonneg_right h1 (inv_nonneg (le_of_lt h2r0p))
          have hL : ofNat (2 ^ r0) * ofNat (2 ^ R1) * inv (ofNat (2 ^ r0)) = ofNat (2 ^ R1) := by grind
          rwa [hL] at hm'
        have hsum2 : ofNat X0 * inv (ofNat (2 * 3 ^ M)) + ofNat (2 ^ R1) ≤ ofNat 2 * (Z * inv (ofNat (2 ^ r0))) := by
          have h2e : (ofNat 2 : EReal) = 1 + 1 := by rw [← ofNat_one, ← ofNat_add]
          rw [h2e]; grind
        have hmul1 := mul_le_mul_of_nonneg_right hsum2
          (mul_nonneg (ofNat_nonneg 9) (pow_nonneg_spnd (div_nonneg (ofNat_nonneg 3125) (ofNat_nonneg 3456)) (m / 3)))
        have hmul2 := mul_le_mul_of_nonneg_left hmul1 (ofNat_nonneg (compCount M r0))
        have h18 : (ofNat 18 : EReal) = ofNat 2 * ofNat 9 := by rw [← ofNat_mul]
        have hrew : ofNat (compCount M r0) * (ofNat 2 * (Z * inv (ofNat (2 ^ r0))) *
              (ofNat 9 * (ofNat 3125 / ofNat 3456) ^ (m / 3))) =
            (Z * (inv (ofNat (2 ^ r0)) * ofNat (compCount M r0))) *
              (ofNat 18 * (ofNat 3125 / ofNat 3456) ^ (m / 3)) := by rw [h18]; grind
        rwa [hrew] at hmul2
      · -- Apply `odd_res_weighted_single_shift_pushforward_le` and bound `syrTargetScale m r X0 ≤ natFloor (...)`!
        apply sumRangeR_le; intro r hr
        refine le_trans (odd_res_weighted_single_shift_pushforward_le hS (fun _ => ofNat_nonneg _) M m r X0) ?_
        apply sumRangeR_le; intro u _
        apply mul_le_mul_of_nonneg_left _ (liftMeasureConv_nonneg (fun _ => ofNat_nonneg _) M m r u)
        apply ofNat_le_iff.mpr
        apply oddResCount_mono_Y_spnd
        -- Show `syrTargetScale m r X0 ≤ natFloor (3^(m+M) * Z' / 2^(r0 + r))`!
        have hY'_nn : 0 ≤ ofNat (3 ^ (m + M)) * Z' * inv (ofNat (2 ^ (r0 + r))) :=
          mul_nonneg (mul_nonneg (ofNat_nonneg _) hZ'_nn) (inv_nonneg (ofNat_nonneg _))
        refine (ofNat_le_iff_le_natFloor hY'_nn _).mp ?_
        unfold syrTargetScale
        rw [ofNat_add]
        have h2rp : (0 : EReal) < ofNat (2 ^ r) := ofNat_pos (pow2_pos_spnd r)
        have h2r0p : (0 : EReal) < ofNat (2 ^ r0) := ofNat_pos (pow2_pos_spnd r0)
        have h2rrp : (0 : EReal) < ofNat (2 ^ (r0 + r)) := ofNat_pos (pow2_pos_spnd (r0 + r))
        have h2mp : (0 : EReal) < ofNat (2 ^ m) := ofNat_pos (pow2_pos_spnd m)
        have hc2r := mul_inv_cancel (ne_of_lt h2rp).symm
        have hc2r0 := mul_inv_cancel (ne_of_lt h2r0p).symm
        have hc2rr := mul_inv_cancel (ne_of_lt h2rrp).symm
        have hc2m := mul_inv_cancel (ne_of_lt h2mp).symm
        have hinv_add : inv (ofNat (2 ^ (r0 + r))) = inv (ofNat (2 ^ r0)) * inv (ofNat (2 ^ r)) := by
          have hp : ofNat (2 ^ (r0 + r)) = ofNat (2 ^ r0) * ofNat (2 ^ r) := by rw [Nat.pow_add, ofNat_mul]
          rw [hp] at hc2rr ⊢; grind
        have h3sp : ofNat (3 ^ (m + M)) = ofNat (3 ^ m) * ofNat (3 ^ M) := by rw [Nat.pow_add, ofNat_mul]
        -- Term 1: `(3^m * X0) / 2^r ≤ 3^(m+M) * Z / 2^(r0 + r)`!
        have hA : ofNat ((3 ^ m * X0) / 2 ^ r) ≤ ofNat (3 ^ (m + M)) * Z * inv (ofNat (2 ^ (r0 + r))) := by
          have hdiv : 2 ^ r * ((3 ^ m * X0) / 2 ^ r) ≤ 3 ^ m * X0 := Nat.mul_div_le _ _
          have h1 : ofNat ((3 ^ m * X0) / 2 ^ r) ≤ ofNat (3 ^ m) * ofNat X0 * inv (ofNat (2 ^ r)) := by
            have hR1 := ofNat_le_iff.mpr hdiv
            rw [ofNat_mul, ofNat_mul] at hR1
            have hm' := mul_le_mul_of_nonneg_right hR1 (inv_nonneg (le_of_lt h2rp))
            grind
          have hX0_ub : ofNat X0 ≤ ofNat (3 ^ M) * Z * inv (ofNat (2 ^ r0)) :=
            ofNat_natFloor_le (mul_nonneg (mul_nonneg (ofNat_nonneg _) hZ_nn) (inv_nonneg (le_of_lt h2r0p)))
          have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hX0_ub (ofNat_nonneg (3 ^ m))) (inv_nonneg (le_of_lt h2rp))
          refine le_trans (le_trans h1 h2) (le_of_eq_spnd ?_)
          rw [h3sp, hinv_add]; grind
        -- Term 2: `3^m ≤ 3^(m+M) * (inv (2^m) * Z) / 2^(r0 + r)` (since `2^(r0 + r + m) ≤ Z ≤ 3^M * Z`)!
        have hB : ofNat (3 ^ m) ≤ ofNat (3 ^ (m + M)) * (inv (ofNat (2 ^ m)) * Z) * inv (ofNat (2 ^ (r0 + r))) := by
          have hpow : 2 ^ (r0 + r + m) ≤ 2 ^ (8 * (M + m)) :=
            Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by dsimp only [R0, R1] at *; omega)
          have hleZ : ofNat (2 ^ (r0 + r)) * ofNat (2 ^ m) ≤ ofNat (3 ^ M) * Z := by
            rw [← ofNat_mul, ← Nat.pow_add]
            have h1 : ofNat (2 ^ (r0 + r + m)) ≤ Z := le_trans (ofNat_le_iff.mpr hpow) hZ_ge
            have h3ge1 : (1 : EReal) ≤ ofNat (3 ^ M) := by rw [← ofNat_one]; exact ofNat_le_iff.mpr (pow3_pos_spnd M)
            have h2 := mul_le_mul_of_nonneg_right h3ge1 hZ_nn; rw [EReal.one_mul] at h2
            exact le_trans h1 h2
          have hm1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hleZ (ofNat_nonneg (3 ^ m)))
            (mul_nonneg (inv_nonneg (le_of_lt h2mp)) (inv_nonneg (le_of_lt h2rrp)))
          have hL : ofNat (3 ^ m) * (ofNat (2 ^ (r0 + r)) * ofNat (2 ^ m)) * (inv (ofNat (2 ^ m)) * inv (ofNat (2 ^ (r0 + r)))) =
              ofNat (3 ^ m) := by grind
          have hR : ofNat (3 ^ m) * (ofNat (3 ^ M) * Z) * (inv (ofNat (2 ^ m)) * inv (ofNat (2 ^ (r0 + r)))) =
              ofNat (3 ^ (m + M)) * (inv (ofNat (2 ^ m)) * Z) * inv (ofNat (2 ^ (r0 + r))) := by
            rw [h3sp]; grind
          rwa [hL, hR] at hm1
        have hcomb := EReal.add_le_add hA hB
        have hZ'_exp : ofNat (3 ^ (m + M)) * Z * inv (ofNat (2 ^ (r0 + r))) +
            ofNat (3 ^ (m + M)) * (inv (ofNat (2 ^ m)) * Z) * inv (ofNat (2 ^ (r0 + r))) =
            ofNat (3 ^ (m + M)) * Z' * inv (ofNat (2 ^ (r0 + r))) := by
          dsimp only [Z']; grind
        rwa [hZ'_exp] at hcomb
    -- Sum `hrow_r0` over `r0 < R0 + 1` and multiply by `inv Z`!
    have hsum1 := mul_le_mul_of_nonneg_left (sumRangeR_le hrow_r0) (inv_nonneg hZ_nn)
    rw [sumRangeR_add, EReal.mul_add] at hsum1
    refine le_trans hsum1 (EReal.add_le_add ?_ ?_)
    · -- `inv Z * ∑_{r0 < R0+1} Z * (2^(-r0) * compCount M r0) * (18*(3125/3456)^(m/3)) ≤ 18*(3125/3456)^(m/3)`!
      rw [sumRangeR_mul_right, sumRangeR_mul_left]
      have hsimpl : inv Z * (Z * sumRangeR (R0 + 1) (fun r0 => inv (ofNat (2 ^ r0)) * ofNat (compCount M r0)) *
            (ofNat 18 * (ofNat 3125 / ofNat 3456) ^ (m / 3))) =
          sumRangeR (R0 + 1) (fun r0 => inv (ofNat (2 ^ r0)) * ofNat (compCount M r0)) *
            (ofNat 18 * (ofNat 3125 / ofNat 3456) ^ (m / 3)) := by grind
      rw [hsimpl]
      have hm' := mul_le_mul_of_nonneg_right (compCount_prob_sum_le_one M (R0 + 1))
        (mul_nonneg (ofNat_nonneg 18) (pow_nonneg_spnd (div_nonneg (ofNat_nonneg 3125) (ofNat_nonneg 3456)) (m / 3)))
      rwa [EReal.one_mul] at hm'
    · -- Reindex `(r0, r) ↦ (R = r0 + r, r)` and collapse via `fixedShiftCount_eq_sum_liftMeasureConv`!
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg hZ_nn)
      let F : Nat → Nat → EReal := fun r0 r =>
        sumRangeR (3 ^ (m + M)) (fun u =>
          liftMeasureConv (fun w => ofNat (fixedShiftCount M r0 w)) M m r u *
            ofNat (oddResCount P (m + M) (natFloor (ofNat (3 ^ (m + M)) * Z' * inv (ofNat (2 ^ (r0 + r))))) u))
      have hF_nn : ∀ r0 r, 0 ≤ F r0 r := fun r0 r =>
        sumRangeR_nonneg fun _ _ => mul_nonneg (liftMeasureConv_nonneg (fun _ => ofNat_nonneg _) _ _ _ _) (ofNat_nonneg _)
      -- Enlarge rectangle `[0..R0] × [0..R1]` to triangle `{(r0, r) : r0 + r ≤ Rmax}`!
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
        -- For each `r < R1 + 1`: `∑_{r0 < R0+1} [R = r0 + r] F r0 r ≤ [r ≤ R] F (R - r) r`!
        have hr_bd : ∀ r, sumRangeR (R0 + 1) (fun r0 => if R = r0 + r then F r0 r else 0) ≤
            if r ≤ R then F (R - r) r else 0 := by
          intro r
          by_cases hrR : r ≤ R
          · rw [ite_eq_left hrR]
            by_cases hsub : R - r < R0 + 1
            · have hc : sumRangeR (R0 + 1) (fun r0 => if R = r0 + r then F r0 r else 0) =
                  sumRangeR (R0 + 1) (fun r0 => if r0 = R - r then F r0 r else 0) :=
                sumRangeR_congr fun r0 _ => by
                  by_cases he : r0 = R - r
                  · rw [ite_eq_left (by omega), ite_eq_left he]
                  · rw [ite_eq_right (by omega), ite_eq_right he]
              rw [hc, ElemTrig.sumRangeR_ite_eq (R0 + 1) (R - r) (fun r0 => F r0 r) hsub]; exact le_refl _
            · rw [sumRangeR_congr (g := fun _ => (0 : EReal)) (fun r0 hr0 => ite_eq_right (by omega)),
                  sumRangeR_zero_fn]; exact hF_nn _ _
          · rw [ite_eq_right hrR]
            rw [sumRangeR_congr (g := fun _ => (0 : EReal)) (fun r0 _ => ite_eq_right (by omega)),
                sumRangeR_zero_fn]; exact le_refl 0
        refine le_trans (sumRangeR_le fun r _ => hr_bd r) ?_
        -- Now `∑_{r < R1 + 1} [r ≤ R] F (R - r) r ≤ ∑_{r < R + 1} F (R - r) r`!
        by_cases hle : R1 ≤ R
        · conv => rhs; arg 1; rw [show R + 1 = (R1 + 1) + (R - R1) by omega]
          conv => rhs; rw [sumRangeR_append_spnd]
          have hcon : sumRangeR (R1 + 1) (fun r => if r ≤ R then F (R - r) r else 0) =
              sumRangeR (R1 + 1) (fun r => F (R - r) r) :=
            sumRangeR_congr fun r hr => ite_eq_left (by omega)
          rw [hcon]
          exact le_add_of_nonneg_right_spnd (sumRangeR_nonneg fun _ _ => hF_nn _ _)
        · conv => lhs; arg 1; rw [show R1 + 1 = (R + 1) + (R1 - R) by omega]
          conv => lhs; rw [sumRangeR_append_spnd]
          have hcon1 : sumRangeR (R + 1) (fun r => if r ≤ R then F (R - r) r else 0) =
              sumRangeR (R + 1) (fun r => F (R - r) r) :=
            sumRangeR_congr fun r hr => ite_eq_left (by omega)
          have hcon2 : sumRangeR (R1 - R) (fun i => if R + 1 + i ≤ R then F (R - (R + 1 + i)) (R + 1 + i) else 0) = 0 := by
            rw [sumRangeR_congr (g := fun _ => (0 : EReal)) (fun i _ => ite_eq_right (by omega)), sumRangeR_zero_fn]
          rw [hcon1, hcon2, EReal.add_zero]; exact le_refl _
      refine le_trans hrect_tri (le_of_eq_spnd ?_)
      apply sumRangeR_congr; intro R _
      dsimp only [F]
      rw [sumRangeR_swap]
      apply sumRangeR_congr; intro u hu
      have hcon_r : sumRangeR (R + 1) (fun r =>
            liftMeasureConv (fun w => ofNat (fixedShiftCount M (R - r) w)) M m r u *
              ofNat (oddResCount P (m + M) (natFloor (ofNat (3 ^ (m + M)) * Z' * inv (ofNat (2 ^ (R - r + r))))) u)) =
          sumRangeR (R + 1) (fun r =>
            liftMeasureConv (fun w => ofNat (fixedShiftCount M (R - r) w)) M m r u *
              ofNat (oddResCount P (m + M) (natFloor (ofNat (3 ^ (m + M)) * Z' * inv (ofNat (2 ^ R)))) u)) :=
        sumRangeR_congr fun r hr => by rw [show R - r + r = R by omega]
      rw [hcon_r, sumRangeR_mul_right, ← fixedShiftCount_eq_sum_liftMeasureConv M (m + R) m R u (Nat.le_refl _) hu]
  -- **STEP C**: Replace `fixedShiftCount (m + M) R u` by its `3^M1`-marginal + TV error + convex combination!
  have hmM_eq : m + M = M + m := Nat.add_comm m M
  have hstep_C : inv Z * sumRangeR (Rmax + 1) (fun R =>
        sumRangeR (3 ^ (m + M)) (fun u =>
          ofNat (fixedShiftCount (m + M) R u) *
            ofNat (oddResCount P (m + M) (natFloor (ofNat (3 ^ (m + M)) * Z' * inv (ofNat (2 ^ R)))) u))) ≤
      ofNat 4 * syrFixedTVTrunc M1 (M + m) (5 * (M + m) / 2 + 1) +
      (1 + inv (ofNat (2 ^ m))) * Φ +
      ofNat 54 * (ofNat 3125 / ofNat 3456) ^ (k / 3) := by
    rw [hmM_eq]
    -- Split `fixedShiftCount = (fixedShiftCount - mar/3^k) + mar/3^k`!
    have hsplit_tv : inv Z * sumRangeR (Rmax + 1) (fun R => sumRangeR (3 ^ (M + m)) (fun u =>
          ofNat (fixedShiftCount (M + m) R u) *
            ofNat (oddResCount P (M + m) (natFloor (ofNat (3 ^ (M + m)) * Z' * inv (ofNat (2 ^ R)))) u))) ≤
        ofNat 4 * syrFixedTVTrunc M1 (M + m) (Rmax + 1) +
        inv Z * sumRangeR (Rmax + 1) (fun R => sumRangeR (3 ^ (M + m)) (fun u =>
          (ofNat (fixedShiftMargin M1 (M + m) R (u % 3 ^ M1)) / ofNat (3 ^ k)) *
            ofNat (oddResCount P (M + m) (natFloor (ofNat (3 ^ (M + m)) * Z' * inv (ofNat (2 ^ R)))) u))) := by
      have hpoint_R : ∀ R, R < Rmax + 1 →
          inv Z * sumRangeR (3 ^ (M + m)) (fun u =>
            ofNat (fixedShiftCount (M + m) R u) *
              ofNat (oddResCount P (M + m) (natFloor (ofNat (3 ^ (M + m)) * Z' * inv (ofNat (2 ^ R)))) u)) ≤
          ofNat 4 * syrFixedTVAt M1 (M + m) R +
          inv Z * sumRangeR (3 ^ (M + m)) (fun u =>
            (ofNat (fixedShiftMargin M1 (M + m) R (u % 3 ^ M1)) / ofNat (3 ^ k)) *
              ofNat (oddResCount P (M + m) (natFloor (ofNat (3 ^ (M + m)) * Z' * inv (ofNat (2 ^ R)))) u)) := by
        intro R hR
        have h2Rp : (0 : EReal) < ofNat (2 ^ R) := ofNat_pos (pow2_pos_spnd R)
        have hc2R := mul_inv_cancel (ne_of_lt h2Rp).symm
        have h3p : (0 : EReal) < ofNat (3 ^ (M + m)) := ofNat_pos (pow3_pos_spnd (M + m))
        have hc3 := mul_inv_cancel (ne_of_lt h3p).symm
        have h2R_le_Z' : ofNat (2 ^ R) ≤ Z' :=
          le_trans (ofNat_le_iff.mpr (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : R ≤ 8 * (M + m))))
            (le_trans hZ_ge hZ_le_Z')
        have hY_nn : 0 ≤ ofNat (3 ^ (M + m)) * Z' * inv (ofNat (2 ^ R)) :=
          mul_nonneg (mul_nonneg (ofNat_nonneg _) hZ'_nn) (inv_nonneg (le_of_lt h2Rp))
        have hcnt_bd : ∀ u, ofNat (oddResCount P (M + m) (natFloor (ofNat (3 ^ (M + m)) * Z' * inv (ofNat (2 ^ R)))) u) ≤
            ofNat 4 * (Z * inv (ofNat (2 ^ R))) := fun u => by
          have h1 := ofNat_le_iff.mpr (oddResCount_le_div_add_one_spnd P (M + m)
            (natFloor (ofNat (3 ^ (M + m)) * Z' * inv (ofNat (2 ^ R)))) u)
          rw [ofNat_add, ofNat_one] at h1
          have hdiv : ofNat (natFloor (ofNat (3 ^ (M + m)) * Z' * inv (ofNat (2 ^ R))) / 3 ^ (M + m)) ≤
              Z' * inv (ofNat (2 ^ R)) := by
            have hnat := Nat.mul_div_le (natFloor (ofNat (3 ^ (M + m)) * Z' * inv (ofNat (2 ^ R)))) (3 ^ (M + m))
            have hR1 := le_trans (ofNat_le_iff.mpr hnat) (ofNat_natFloor_le hY_nn)
            rw [ofNat_mul] at hR1
            have hm' := mul_le_mul_of_nonneg_right hR1 (inv_nonneg (le_of_lt h3p))
            grind
          have h1le : (1 : EReal) ≤ Z' * inv (ofNat (2 ^ R)) := by
            have hm' := mul_le_mul_of_nonneg_right h2R_le_Z' (inv_nonneg (le_of_lt h2Rp)); rwa [hc2R] at hm'
          have hZ'_le_2Z : Z' ≤ ofNat 2 * Z := mul_le_mul_of_nonneg_right h1m_le2 hZ_nn
          have h4e : (ofNat 4 : EReal) = ofNat 2 * ofNat 2 := by rw [← ofNat_mul]
          have h2e : (ofNat 2 : EReal) = 1 + 1 := by rw [← ofNat_one, ← ofNat_add]
          have hstep : Z' * inv (ofNat (2 ^ R)) + 1 ≤ ofNat 2 * (Z' * inv (ofNat (2 ^ R))) := by rw [h2e]; grind
          have hstep2 : ofNat 2 * (Z' * inv (ofNat (2 ^ R))) ≤ ofNat 4 * (Z * inv (ofNat (2 ^ R))) := by
            have hm' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hZ'_le_2Z (inv_nonneg (le_of_lt h2Rp))) (ofNat_nonneg 2)
            rw [h4e]; grind
          exact le_trans h1 (le_trans (EReal.add_le_add hdiv (le_refl 1)) (le_trans hstep hstep2))
        have hsum_u : sumRangeR (3 ^ (M + m)) (fun u =>
              ofNat (fixedShiftCount (M + m) R u) *
                ofNat (oddResCount P (M + m) (natFloor (ofNat (3 ^ (M + m)) * Z' * inv (ofNat (2 ^ R)))) u)) ≤
            (ofNat 4 * (Z * inv (ofNat (2 ^ R)))) *
              sumRangeR (3 ^ (M + m)) (fun u =>
                (ofNat (fixedShiftCount (M + m) R u) -
                 ofNat (fixedShiftMargin M1 (M + m) R (u % 3 ^ M1)) / ofNat (3 ^ k)).abs) +
            sumRangeR (3 ^ (M + m)) (fun u =>
              (ofNat (fixedShiftMargin M1 (M + m) R (u % 3 ^ M1)) / ofNat (3 ^ k)) *
                ofNat (oddResCount P (M + m) (natFloor (ofNat (3 ^ (M + m)) * Z' * inv (ofNat (2 ^ R)))) u)) := by
          rw [← sumRangeR_mul_left, ← sumRangeR_add]
          apply sumRangeR_le; intro u _
          have hdiff : ofNat (fixedShiftCount (M + m) R u) ≤
              (ofNat (fixedShiftCount (M + m) R u) -
               ofNat (fixedShiftMargin M1 (M + m) R (u % 3 ^ M1)) / ofNat (3 ^ k)).abs +
              ofNat (fixedShiftMargin M1 (M + m) R (u % 3 ^ M1)) / ofNat (3 ^ k) := by
            have h1 := le_abs_spnd (ofNat (fixedShiftCount (M + m) R u) -
              ofNat (fixedShiftMargin M1 (M + m) R (u % 3 ^ M1)) / ofNat (3 ^ k))
            grind
          have hm1 := mul_le_mul_of_nonneg_right hdiff
            (ofNat_nonneg (oddResCount P (M + m) (natFloor (ofNat (3 ^ (M + m)) * Z' * inv (ofNat (2 ^ R)))) u))
          rw [EReal.add_mul] at hm1
          refine le_trans hm1 (EReal.add_le_add ?_ (le_refl _))
          have hm2 := mul_le_mul_of_nonneg_left (hcnt_bd u)
            (abs_nonneg (ofNat (fixedShiftCount (M + m) R u) -
              ofNat (fixedShiftMargin M1 (M + m) R (u % 3 ^ M1)) / ofNat (3 ^ k)))
          exact le_trans hm2 (le_of_eq_spnd (EReal.mul_comm _ _))
        have hm := mul_le_mul_of_nonneg_left hsum_u (inv_nonneg hZ_nn)
        rw [EReal.mul_add] at hm
        refine le_trans hm (EReal.add_le_add ?_ (le_refl _))
        unfold syrFixedTVAt
        apply le_of_eq_spnd
        have hrew : inv Z * (ofNat 4 * (Z * inv (ofNat (2 ^ R))) *
              sumRangeR (3 ^ (M + m)) (fun u =>
                (ofNat (fixedShiftCount (M + m) R u) -
                 ofNat (fixedShiftMargin M1 (M + m) R (u % 3 ^ M1)) / ofNat (3 ^ k)).abs)) =
            ofNat 4 * (inv (ofNat (2 ^ R)) *
              sumRangeR (3 ^ (M + m)) (fun u =>
                (ofNat (fixedShiftCount (M + m) R u) -
                 ofNat (fixedShiftMargin M1 (M + m) R (u % 3 ^ M1)) / ofNat (3 ^ k)).abs)) := by grind
        exact hrew
      have h1 := sumRangeR_le hpoint_R
      rw [sumRangeR_add, sumRangeR_mul_left, sumRangeR_mul_left, sumRangeR_mul_left] at h1
      exact h1
    refine le_trans hsplit_tv ?_
    have htv_mono : syrFixedTVTrunc M1 (M + m) (Rmax + 1) ≤ syrFixedTVTrunc M1 (M + m) (5 * (M + m) / 2 + 1) := by
      unfold syrFixedTVTrunc
      conv => rhs; arg 1; rw [show 5 * (M + m) / 2 + 1 = (Rmax + 1) + (5 * (M + m) / 2 - Rmax) by omega]
      conv => rhs; rw [sumRangeR_append_spnd]
      exact le_add_of_nonneg_right_spnd (sumRangeR_nonneg fun _ _ => syrFixedTVAt_nonneg _ _ _)
    -- Evaluate the marginalized main term as an EXACT convex combination of `syrNatDensR P M1`!
    have hmain_exact : inv Z * sumRangeR (Rmax + 1) (fun R => sumRangeR (3 ^ (M + m)) (fun u =>
          (ofNat (fixedShiftMargin M1 (M + m) R (u % 3 ^ M1)) / ofNat (3 ^ k)) *
            ofNat (oddResCount P (M + m) (natFloor (ofNat (3 ^ (M + m)) * Z' * inv (ofNat (2 ^ R)))) u))) ≤
        (1 + inv (ofNat (2 ^ m))) * sumRangeR (Rmax + 1) (fun s =>
          (inv (ofNat (2 ^ s)) * ofNat (compCount k s)) *
            syrNatDens P M1 (ofNat (3 ^ k) * Z' * inv (ofNat (2 ^ s)))) := by
      -- Step 1: Collapse `u = w + q * 3^M1` via `oddResCount_marginal_spnd`!
      have hcol : ∀ R, sumRangeR (3 ^ (M + m)) (fun u =>
            (ofNat (fixedShiftMargin M1 (M + m) R (u % 3 ^ M1)) / ofNat (3 ^ k)) *
              ofNat (oddResCount P (M + m) (natFloor (ofNat (3 ^ (M + m)) * Z' * inv (ofNat (2 ^ R)))) u)) =
          inv (ofNat (3 ^ k)) * sumRangeR (3 ^ M1) (fun w =>
            ofNat (fixedShiftMargin M1 (M + m) R w) *
              ofNat (oddResCount P M1 (natFloor (ofNat (3 ^ (M + m)) * Z' * inv (ofNat (2 ^ R)))) w)) := by
        intro R
        have hpow_eq : M + m = M1 + k := by dsimp only [k]; omega
        have h3sp : 3 ^ (M + m) = 3 ^ k * 3 ^ M1 := by rw [hpow_eq, Nat.pow_add, Nat.mul_comm]
        conv => lhs; arg 1; rw [h3sp]
        rw [sumRangeR_mul_decomp_spnd (3 ^ k) (3 ^ M1), ← sumRangeR_mul_left]
        apply sumRangeR_congr; intro w hw
        have hcon : sumRangeR (3 ^ k) (fun q =>
              (ofNat (fixedShiftMargin M1 (M + m) R ((w + q * 3 ^ M1) % 3 ^ M1)) / ofNat (3 ^ k)) *
                ofNat (oddResCount P (M + m) (natFloor (ofNat (3 ^ (M + m)) * Z' * inv (ofNat (2 ^ R)))) (w + q * 3 ^ M1))) =
            (ofNat (fixedShiftMargin M1 (M + m) R w) / ofNat (3 ^ k)) *
              sumRangeR (3 ^ k) (fun q =>
                ofNat (oddResCount P (M1 + k) (natFloor (ofNat (3 ^ (M + m)) * Z' * inv (ofNat (2 ^ R)))) (w + q * 3 ^ M1))) := by
          rw [← sumRangeR_mul_left]
          apply sumRangeR_congr; intro q _
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hw, hpow_eq]
        rw [hcon, sumRangeR_ofNat_spnd, oddResCount_marginal_spnd P M1 k _ w hw, div_eq_mul_inv]
        grind
      rw [sumRangeR_congr (fun R _ => hcol R), sumRangeR_mul_left]
      -- Step 2: Expand `fixedShiftMargin_eq_conv` and swap triangular sum `R = s + r2`!
      have hexp : ∀ R, sumRangeR (3 ^ M1) (fun w =>
            ofNat (fixedShiftMargin M1 (M + m) R w) *
              ofNat (oddResCount P M1 (natFloor (ofNat (3 ^ (M + m)) * Z' * inv (ofNat (2 ^ R)))) w)) =
          sumRangeR (R + 1) (fun r2 =>
            ofNat (compCount k (R - r2)) * sumRangeR (3 ^ M1) (fun w =>
              ofNat (fixedShiftCount M1 r2 w) *
                ofNat (oddResCount P M1 (natFloor (ofNat (3 ^ (M + m)) * Z' * inv (ofNat (2 ^ R)))) w))) := by
        intro R
        have h1 : sumRangeR (3 ^ M1) (fun w =>
              ofNat (fixedShiftMargin M1 (M + m) R w) *
                ofNat (oddResCount P M1 (natFloor (ofNat (3 ^ (M + m)) * Z' * inv (ofNat (2 ^ R)))) w)) =
            sumRangeR (3 ^ M1) (fun w => sumRangeR (R + 1) (fun r2 =>
              ofNat (compCount k (R - r2)) * (ofNat (fixedShiftCount M1 r2 w) *
                ofNat (oddResCount P M1 (natFloor (ofNat (3 ^ (M + m)) * Z' * inv (ofNat (2 ^ R)))) w)))) := by
          apply sumRangeR_congr; intro w hw
          rw [fixedShiftMargin_eq_conv hM1_le R w hw, ← sumRangeR_mul_right]
          exact sumRangeR_congr fun _ _ => EReal.mul_assoc _ _ _
        rw [h1, sumRangeR_swap]
        exact sumRangeR_congr fun r2 _ => sumRangeR_mul_left _ _ _
      rw [sumRangeR_congr (fun R _ => hexp R)]
      -- Swap triangular sum: `∑_{R < N} ∑_{r2 < R + 1} G (R - r2) r2 = ∑_{s < N} ∑_{r2 < N - s} G s r2`!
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
      -- Apply `htri_swap` to `G s r2` (note `R = s + r2`!)
      let G : Nat → Nat → EReal := fun s r2 =>
        ofNat (compCount k s) * sumRangeR (3 ^ M1) (fun w =>
          ofNat (fixedShiftCount M1 r2 w) *
            ofNat (oddResCount P M1 (natFloor (ofNat (3 ^ (M + m)) * Z' * inv (ofNat (2 ^ (s + r2))))) w))
      have hG_match : sumRangeR (Rmax + 1) (fun R => sumRangeR (R + 1) (fun r2 =>
            ofNat (compCount k (R - r2)) * sumRangeR (3 ^ M1) (fun w =>
              ofNat (fixedShiftCount M1 r2 w) *
                ofNat (oddResCount P M1 (natFloor (ofNat (3 ^ (M + m)) * Z' * inv (ofNat (2 ^ R)))) w)))) =
          sumRangeR (Rmax + 1) (fun R => sumRangeR (R + 1) (fun r2 => G (R - r2) r2)) :=
        sumRangeR_congr fun R _ => sumRangeR_congr fun r2 hr2 => by
          dsimp only [G]; rw [show R - r2 + r2 = R by omega]
      rw [hG_match, htri_swap (Rmax + 1) G, ← sumRangeR_mul_left, ← sumRangeR_mul_left, ← sumRangeR_mul_left]
      apply sumRangeR_le; intro s _
      dsimp only [G]
      rw [sumRangeR_mul_left]
      -- Identify `(inv Z * inv (3^k)) * compCount k s * ∑_{r2 < Rmax+1-s} ... = (1 + 2^(-m)) * (2^(-s) * compCount k s) * syrNatDensR P M1 (Rmax+1-s) (3^k * Z' / 2^s)`!
      let Z2 : EReal := ofNat (3 ^ k) * Z' * inv (ofNat (2 ^ s))
      have h2sp : (0 : EReal) < ofNat (2 ^ s) := ofNat_pos (pow2_pos_spnd s)
      have h3kp : (0 : EReal) < ofNat (3 ^ k) := ofNat_pos (pow3_pos_spnd k)
      have hc2s := mul_inv_cancel (ne_of_lt h2sp).symm
      have hc3k := mul_inv_cancel (ne_of_lt h3kp).symm
      have hZ2_pos : 0 < Z2 := mul_pos (mul_pos h3kp hZ'_pos) (inv_pos h2sp)
      have hcZ2 := mul_inv_cancel (ne_of_lt hZ2_pos).symm
      have hinvZ2 : inv Z2 = ofNat (2 ^ s) * inv (ofNat (3 ^ k)) * inv Z' := by
        have hmul1 : Z2 * (ofNat (2 ^ s) * inv (ofNat (3 ^ k)) * inv Z') = 1 := by
          dsimp only [Z2]; grind
        have h1 := congrArg (· * inv Z2) hmul1
        grind
      have harg_eq : ∀ r2, ofNat (3 ^ (M + m)) * Z' * inv (ofNat (2 ^ (s + r2))) =
          ofNat (3 ^ M1) * Z2 * inv (ofNat (2 ^ r2)) := fun r2 => by
        have h3sp : ofNat (3 ^ (M + m)) = ofNat (3 ^ M1) * ofNat (3 ^ k) := by
          rw [← ofNat_mul, ← Nat.pow_add, show M1 + k = M + m by dsimp only [k]; omega]
        have h2r2p : (0 : EReal) < ofNat (2 ^ r2) := ofNat_pos (pow2_pos_spnd r2)
        have h2srp : (0 : EReal) < ofNat (2 ^ (s + r2)) := ofNat_pos (pow2_pos_spnd (s + r2))
        have hc2r2 := mul_inv_cancel (ne_of_lt h2r2p).symm
        have hc2sr := mul_inv_cancel (ne_of_lt h2srp).symm
        have hinv2 : inv (ofNat (2 ^ (s + r2))) = inv (ofNat (2 ^ s)) * inv (ofNat (2 ^ r2)) := by
          have hp : ofNat (2 ^ (s + r2)) = ofNat (2 ^ s) * ofNat (2 ^ r2) := by rw [Nat.pow_add, ofNat_mul]
          rw [hp] at hc2sr ⊢; grind
        dsimp only [Z2]; rw [h3sp, hinv2]; grind
      have hterm_eq : inv Z * (inv (ofNat (3 ^ k)) * (ofNat (compCount k s) *
            sumRangeR (Rmax + 1 - s) (fun r2 => sumRangeR (3 ^ M1) (fun w =>
              ofNat (fixedShiftCount M1 r2 w) *
                ofNat (oddResCount P M1 (natFloor (ofNat (3 ^ (M + m)) * Z' * inv (ofNat (2 ^ (s + r2))))) w))))) =
          (1 + inv (ofNat (2 ^ m))) * ((inv (ofNat (2 ^ s)) * ofNat (compCount k s)) *
            syrNatDensR P M1 (Rmax + 1 - s) Z2) := by
        unfold syrNatDensR
        have hcon : sumRangeR (Rmax + 1 - s) (fun r2 => sumRangeR (3 ^ M1) (fun w =>
              ofNat (fixedShiftCount M1 r2 w) *
                ofNat (oddResCount P M1 (natFloor (ofNat (3 ^ (M + m)) * Z' * inv (ofNat (2 ^ (s + r2))))) w))) =
            sumRangeR (Rmax + 1 - s) (fun r2 => sumRangeR (3 ^ M1) (fun w =>
              ofNat (fixedShiftCount M1 r2 w) *
                ofNat (oddResCount P M1 (natFloor (ofNat (3 ^ M1) * Z2 * inv (ofNat (2 ^ r2)))) w))) :=
          sumRangeR_congr fun r2 _ => by rw [harg_eq r2]
        rw [hcon, hinvZ2]
        have h1m_Z : (1 + inv (ofNat (2 ^ m))) * inv Z' = inv Z := by
          have h1 : Z' * inv Z' = 1 := hcZ'
          dsimp only [Z'] at h1
          have h2 := congrArg (· * inv Z) h1
          grind
        have hcoef : (1 + inv (ofNat (2 ^ m))) * (inv (ofNat (2 ^ s)) * ofNat (compCount k s) *
              (ofNat (2 ^ s) * inv (ofNat (3 ^ k)) * inv Z')) =
            inv Z * (inv (ofNat (3 ^ k)) * ofNat (compCount k s)) := by
          clear hcon harg_eq hinvZ2 htri_swap hG_match hcol hexp hsplit_tv htv_mono
          rw [← h1m_Z]; grind
        have hL : inv Z * (inv (ofNat (3 ^ k)) * (ofNat (compCount k s) *
              sumRangeR (Rmax + 1 - s) (fun r2 => sumRangeR (3 ^ M1) (fun w =>
                ofNat (fixedShiftCount M1 r2 w) *
                  ofNat (oddResCount P M1 (natFloor (ofNat (3 ^ M1) * Z2 * inv (ofNat (2 ^ r2)))) w))))) =
            (inv Z * (inv (ofNat (3 ^ k)) * ofNat (compCount k s))) *
              sumRangeR (Rmax + 1 - s) (fun r2 => sumRangeR (3 ^ M1) (fun w =>
                ofNat (fixedShiftCount M1 r2 w) *
                  ofNat (oddResCount P M1 (natFloor (ofNat (3 ^ M1) * Z2 * inv (ofNat (2 ^ r2)))) w))) := by
          grind
        rw [hL, ← hcoef]; grind
      rw [hterm_eq]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (syrNatDensR_le_syrNatDens P M1 (Rmax + 1 - s) (le_of_lt hZ2_pos))
          (mul_nonneg (inv_nonneg (ofNat_nonneg _)) (ofNat_nonneg _)))
        (le_trans (le_of_lt zero_lt_one) h1m_ge1)
    -- Split the `s < Rmax + 1` convex combination into good band `5*k/3 < s ≤ 5*k/2` (≤ Φ) vs outside band (≤ 3)!
    have hsplit_s : (1 + inv (ofNat (2 ^ m))) * sumRangeR (Rmax + 1) (fun s =>
          (inv (ofNat (2 ^ s)) * ofNat (compCount k s)) *
            syrNatDens P M1 (ofNat (3 ^ k) * Z' * inv (ofNat (2 ^ s)))) ≤
        (1 + inv (ofNat (2 ^ m))) * Φ + ofNat 54 * (ofNat 3125 / ofNat 3456) ^ (k / 3) := by
      have hpt_s : ∀ s, s < Rmax + 1 →
          (inv (ofNat (2 ^ s)) * ofNat (compCount k s)) *
            syrNatDens P M1 (ofNat (3 ^ k) * Z' * inv (ofNat (2 ^ s))) ≤
          (inv (ofNat (2 ^ s)) * ofNat (compCount k s)) * Φ +
          (if 5 * k / 3 < s ∧ s ≤ 5 * k / 2 then 0
           else ofNat 3 * (inv (ofNat (2 ^ s)) * ofNat (compCount k s))) := by
        intro s hs
        by_cases hband : 5 * k / 3 < s ∧ s ≤ 5 * k / 2
        · rw [ite_eq_left hband, EReal.add_zero]
          exact mul_le_mul_of_nonneg_left (hΦ_bd s hband.1 hband.2)
            (mul_nonneg (inv_nonneg (ofNat_nonneg _)) (ofNat_nonneg _))
        · rw [ite_eq_right hband]
          -- Show `ofNat (2 ^ (8 * M1)) ≤ ofNat (3 ^ k) * Z' * inv (ofNat (2 ^ s))` so `syrNatDens ≤ 3`!
          have hZ2_ge : ofNat (2 ^ (8 * M1)) ≤ ofNat (3 ^ k) * Z' * inv (ofNat (2 ^ s)) := by
            have h2sp : (0 : EReal) < ofNat (2 ^ s) := ofNat_pos (pow2_pos_spnd s)
            have hc2s := mul_inv_cancel (ne_of_lt h2sp).symm
            have hexp_le : 8 * M1 + s ≤ 8 * (M + m) := by omega
            have h1 : ofNat (2 ^ (8 * M1)) * ofNat (2 ^ s) ≤ Z' := by
              rw [← ofNat_mul, ← Nat.pow_add]
              exact le_trans (ofNat_le_iff.mpr (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hexp_le))
                (le_trans hZ_ge hZ_le_Z')
            have h3ge1 : (1 : EReal) ≤ ofNat (3 ^ k) := by rw [← ofNat_one]; exact ofNat_le_iff.mpr (pow3_pos_spnd k)
            have h2 : Z' ≤ ofNat (3 ^ k) * Z' := by
              have := mul_le_mul_of_nonneg_right h3ge1 hZ'_nn; rwa [EReal.one_mul] at this
            have h3 := mul_le_mul_of_nonneg_right (le_trans h1 h2) (inv_nonneg (le_of_lt h2sp))
            have hL : ofNat (2 ^ (8 * M1)) * ofNat (2 ^ s) * inv (ofNat (2 ^ s)) = ofNat (2 ^ (8 * M1)) := by
              rw [EReal.mul_assoc, hc2s, EReal.mul_one]
            rwa [hL] at h3
          have hle3 := syrNatDens_le_three P M1 hZ2_ge
          have h1 := mul_le_mul_of_nonneg_left hle3
            (mul_nonneg (inv_nonneg (ofNat_nonneg (2 ^ s))) (ofNat_nonneg (compCount k s)))
          rw [EReal.mul_comm _ (ofNat 3)] at h1
          have hnn := mul_nonneg (mul_nonneg (inv_nonneg (ofNat_nonneg (2 ^ s))) (ofNat_nonneg (compCount k s))) hΦ_nn
          grind
      refine le_trans (mul_le_mul_of_nonneg_left (sumRangeR_le hpt_s) (le_trans (le_of_lt zero_lt_one) h1m_ge1)) ?_
      rw [sumRangeR_add, EReal.mul_add, sumRangeR_mul_right]
      apply EReal.add_le_add
      · have h1 := mul_le_mul_of_nonneg_right (compCount_prob_sum_le_one k (Rmax + 1)) hΦ_nn
        rw [EReal.one_mul] at h1
        exact mul_le_mul_of_nonneg_left h1 (le_trans (le_of_lt zero_lt_one) h1m_ge1)
      · -- Bound `(1 + 2^(-m)) * 3 * ∑_{s ∉ band} compCount k s / 2^s ≤ 6 * 9 * (3125/3456)^(k/3) = 54 * ...`!
        have hpull : sumRangeR (Rmax + 1) (fun s =>
              if 5 * k / 3 < s ∧ s ≤ 5 * k / 2 then 0 else ofNat 3 * (inv (ofNat (2 ^ s)) * ofNat (compCount k s))) =
            ofNat 3 * sumRangeR (Rmax + 1) (fun s =>
              if 5 * k / 3 < s ∧ s ≤ 5 * k / 2 then 0 else inv (ofNat (2 ^ s)) * ofNat (compCount k s)) := by
          rw [← sumRangeR_mul_left]
          exact sumRangeR_congr fun _ _ => by split <;> simp [EReal.mul_zero]
        rw [hpull]
        -- Bound outside-band sum by `1 - negBinBandMass k (5*k/3) (5*k/2) ≤ 9 * (3125/3456)^(k/3)`!
        let M_hi := max (Rmax + 1) (5 * k / 2 + 1)
        have hout_le : sumRangeR (Rmax + 1) (fun s =>
              if 5 * k / 3 < s ∧ s ≤ 5 * k / 2 then 0 else inv (ofNat (2 ^ s)) * ofNat (compCount k s)) ≤
            ofNat 9 * (ofNat 3125 / ofNat 3456) ^ (k / 3) := by
          have hmono : sumRangeR (Rmax + 1) (fun s =>
                if 5 * k / 3 < s ∧ s ≤ 5 * k / 2 then 0 else inv (ofNat (2 ^ s)) * ofNat (compCount k s)) ≤
              sumRangeR M_hi (fun s =>
                if 5 * k / 3 < s ∧ s ≤ 5 * k / 2 then 0 else inv (ofNat (2 ^ s)) * ofNat (compCount k s)) := by
            have hle : Rmax + 1 ≤ M_hi := Nat.le_max_left _ _
            conv => rhs; arg 1; rw [show M_hi = (Rmax + 1) + (M_hi - (Rmax + 1)) by omega]
            conv => rhs; rw [sumRangeR_append_spnd]
            exact le_add_of_nonneg_right_spnd (sumRangeR_nonneg fun _ _ => by
              split; exact le_refl 0; exact mul_nonneg (inv_nonneg (ofNat_nonneg _)) (ofNat_nonneg _))
          refine le_trans hmono ?_
          have hadd_band : sumRangeR M_hi (fun s =>
                if 5 * k / 3 < s ∧ s ≤ 5 * k / 2 then 0 else inv (ofNat (2 ^ s)) * ofNat (compCount k s)) +
              negBinBandMass k (5 * k / 3) (5 * k / 2) ≤ 1 := by
            have hband_eq : negBinBandMass k (5 * k / 3) (5 * k / 2) =
                sumRangeR M_hi (fun s =>
                  if 5 * k / 3 < s ∧ s ≤ 5 * k / 2 then inv (ofNat (2 ^ s)) * ofNat (compCount k s) else 0) := by
              unfold negBinBandMass
              have hge_hi : 5 * k / 2 + 1 ≤ M_hi := Nat.le_max_right _ _
              conv => rhs; arg 1; rw [show M_hi = (5 * k / 2 + 1) + (M_hi - (5 * k / 2 + 1)) by omega]
              rw [sumRangeR_append_spnd]
              have hhi0 : sumRangeR (M_hi - (5 * k / 2 + 1)) (fun i =>
                    if 5 * k / 3 < 5 * k / 2 + 1 + i ∧ 5 * k / 2 + 1 + i ≤ 5 * k / 2 then
                      inv (ofNat (2 ^ (5 * k / 2 + 1 + i))) * ofNat (compCount k (5 * k / 2 + 1 + i)) else 0) = 0 := by
                rw [sumRangeR_congr (g := fun _ => (0 : EReal)) (fun i _ => ite_eq_right (by omega)), sumRangeR_zero_fn]
              rw [hhi0, EReal.add_zero]
              conv => rhs; arg 1; rw [show 5 * k / 2 + 1 = (5 * k / 3 + 1) + (5 * k / 2 - 5 * k / 3) by omega]
              rw [sumRangeR_append_spnd]
              have hlo0 : sumRangeR (5 * k / 3 + 1) (fun s =>
                    if 5 * k / 3 < s ∧ s ≤ 5 * k / 2 then inv (ofNat (2 ^ s)) * ofNat (compCount k s) else 0) = 0 := by
                rw [sumRangeR_congr (g := fun _ => (0 : EReal)) (fun s hs => ite_eq_right (by omega)), sumRangeR_zero_fn]
              rw [hlo0, EReal.zero_add]
              apply sumRangeR_congr; intro i hi
              rw [ite_eq_left (by omega : 5 * k / 3 < 5 * k / 3 + 1 + i ∧ 5 * k / 3 + 1 + i ≤ 5 * k / 2)]
              unfold negBinWeight
              rw [ite_eq_left (by omega : k ≤ 5 * k / 3 + 1 + i), compCount_eq_binom hk1 (by omega), EReal.mul_comm]
            rw [hband_eq, ← sumRangeR_add]
            have hcon : sumRangeR M_hi (fun s =>
                  (if 5 * k / 3 < s ∧ s ≤ 5 * k / 2 then 0 else inv (ofNat (2 ^ s)) * ofNat (compCount k s)) +
                  (if 5 * k / 3 < s ∧ s ≤ 5 * k / 2 then inv (ofNat (2 ^ s)) * ofNat (compCount k s) else 0)) =
                sumRangeR M_hi (fun s => inv (ofNat (2 ^ s)) * ofNat (compCount k s)) :=
              sumRangeR_congr fun s _ => by split <;> simp [EReal.zero_add, EReal.add_zero]
            rw [hcon]; exact compCount_prob_sum_le_one k M_hi
          exact le_trans (by grind : sumRangeR M_hi _ ≤ 1 - negBinBandMass k (5 * k / 3) (5 * k / 2))
            (one_sub_negBinBandMass_le hk1)
        have h1 := mul_le_mul h1m_le2 (mul_le_mul_of_nonneg_left hout_le (ofNat_nonneg 3))
          (mul_nonneg (ofNat_nonneg 3) (sumRangeR_nonneg fun _ _ => by
            split; exact le_refl 0; exact mul_nonneg (inv_nonneg (ofNat_nonneg _)) (ofNat_nonneg _)))
          (ofNat_nonneg 2)
        have h54 : (ofNat 54 : EReal) = ofNat 2 * (ofNat 3 * ofNat 9) := by rw [← ofNat_mul, ← ofNat_mul]
        refine le_trans h1 (le_of_eq_spnd ?_)
        rw [h54]; grind
    have hcomb := EReal.add_le_add (mul_le_mul_of_nonneg_left htv_mono (ofNat_nonneg 4))
      (le_trans hmain_exact hsplit_s)
    rw [← EReal.add_assoc] at hcomb
    exact hcomb
  have h1 := EReal.add_le_add hpush_main htail_r0
  have h2 := le_trans h1 (EReal.add_le_add (EReal.add_le_add (le_refl _) hstep_C) (le_refl _))
  clear hsplit_r0 htail_r0 hpush_main hstep_C h1
  grind

/-! ### Part 3: Dyadic-Level Geometric Descent (`2^(2^j)` Ladder) & Quasi-Polynomial `oddCountPred` Bound -/

private theorem pow27_32_mul32_le : 27 ^ 32 * 32 ≤ 32 ^ 32 := by decide

/-- Good-band contraction factor: for `k ≥ 32`, `m ≥ 1`, and `5*k/3 < s`:
    `(1 + 2^(-m)) * 3^k / 2^s ≤ 2^(-(k / 32))`! -/
private theorem good_band_scale_upper {k m s : Nat} (hk : 32 ≤ k) (_hm : 1 ≤ m) (hs : 5 * k / 3 < s) :
    ofNat (3 ^ k) * (1 + inv (ofNat (2 ^ m))) * inv (ofNat (2 ^ s)) ≤ inv (ofNat (2 ^ (k / 32))) := by
  have h1m_le2 : 1 + inv (ofNat (2 ^ m)) ≤ ofNat 2 := by
    have hi : inv (ofNat (2 ^ m)) ≤ 1 := by
      have h1 := inv_le_inv zero_lt_one (by rw [← ofNat_one]; exact ofNat_le_iff.mpr (pow2_pos_spnd m))
      have hi1 : inv (1 : EReal) = 1 := by have := mul_inv_cancel (ne_of_lt zero_lt_one).symm; rwa [EReal.one_mul] at this
      rwa [hi1] at h1
    have h2e : (ofNat 2 : EReal) = 1 + 1 := by rw [← ofNat_one, ← ofNat_add]
    rw [h2e]; grind
  -- Pure-`Nat` inequality: `2 * 3^k * 2^(k / 32) ≤ 2^s` (cubed: `4 * 27^k * 2^(3*(k/32)) ≤ 32^k` since `3*s ≥ 5*k + 1`)!
  have hnat : 2 * 3 ^ k * 2 ^ (k / 32) ≤ 2 ^ s := by
    have h3s : 5 * k + 1 ≤ 3 * s := by omega
    -- Show `(2 * 3^k * 2^(k/32))^3 ≤ (2^s)^3`!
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
      -- Prove `4 * 27^k * 8^(k / 32) ≤ 32^k` for `k ≥ 32` using `27^32 * 32 ≤ 32^32`!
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
        exact Nat.pow_le_pow_left pow27_32_mul32_le q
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
        Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) (pow3_pos_spnd k)) (pow2_pos_spnd (k / 32))
      have h1 : (2 ^ s) ^ 3 < (2 * 3 ^ k * 2 ^ (k / 32)) ^ 3 := by
        have ha := Nat.mul_lt_mul_of_pos_right hlt (pow2_pos_spnd s)
        have hb := Nat.mul_lt_mul_of_pos_left hlt hpos
        have hc := Nat.mul_lt_mul_of_pos_right (Nat.lt_trans ha hb) (pow2_pos_spnd s)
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
  have h2sp : (0 : EReal) < ofNat (2 ^ s) := ofNat_pos (pow2_pos_spnd s)
  have h2kp : (0 : EReal) < ofNat (2 ^ (k / 32)) := ofNat_pos (pow2_pos_spnd (k / 32))
  have hc2s := mul_inv_cancel (ne_of_lt h2sp).symm
  have hc2k := mul_inv_cancel (ne_of_lt h2kp).symm
  have hR := ofNat_le_iff.mpr hnat
  rw [ofNat_mul (2 * 3 ^ k)] at hR
  have hm' := mul_le_mul_of_nonneg_right hR (mul_nonneg (inv_nonneg (le_of_lt h2sp)) (inv_nonneg (le_of_lt h2kp)))
  have hL : ofNat (2 * 3 ^ k) * ofNat (2 ^ (k / 32)) * (inv (ofNat (2 ^ s)) * inv (ofNat (2 ^ (k / 32)))) =
      ofNat (2 * 3 ^ k) * inv (ofNat (2 ^ s)) := by grind
  have hRt : ofNat (2 ^ s) * (inv (ofNat (2 ^ s)) * inv (ofNat (2 ^ (k / 32)))) = inv (ofNat (2 ^ (k / 32))) := by grind
  rwa [hL, hRt] at hm'

/-- Good-band lower scale bound: for `s ≤ 5 * k / 2`:
    `inv (ofNat (2 ^ k)) ≤ ofNat (3 ^ k) * (1 + inv (ofNat (2 ^ m))) * inv (ofNat (2 ^ s))`! -/
private theorem good_band_scale_lower {k m s : Nat} (hs : s ≤ 5 * k / 2) :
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
      have h1 := Nat.mul_lt_mul_of_pos_right hlt (Nat.mul_pos (pow2_pos_spnd k) (pow3_pos_spnd k))
      have h2 := Nat.mul_lt_mul_of_pos_left hlt (pow2_pos_spnd s)
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul] at hsq
      omega
  have h1m_ge1 : (1 : EReal) ≤ 1 + inv (ofNat (2 ^ m)) := le_add_of_nonneg_right_spnd (inv_nonneg (ofNat_nonneg _))
  have h2sp : (0 : EReal) < ofNat (2 ^ s) := ofNat_pos (pow2_pos_spnd s)
  have h2kp : (0 : EReal) < ofNat (2 ^ k) := ofNat_pos (pow2_pos_spnd k)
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

/-- Finite product `∏_{i < n} f i` on `EReal`. -/
noncomputable def prodRangeR : Nat → (Nat → EReal) → EReal
  | 0, _ => 1
  | n + 1, f => prodRangeR n f * f n

private theorem prodRangeR_nonneg {n : Nat} {f : Nat → EReal} (hf : ∀ i, i < n → 0 ≤ f i) :
    0 ≤ prodRangeR n f := by
  induction n with
  | zero => exact le_of_lt zero_lt_one
  | succ n ih =>
    unfold prodRangeR
    exact mul_nonneg (ih fun i hi => hf i (by omega)) (hf n (by omega))

private theorem prodRangeR_le_eexp_sum {n : Nat} {f g : Nat → EReal}
    (hf_nn : ∀ i, i < n → 0 ≤ f i) (hfg : ∀ i, i < n → f i ≤ eexp (g i)) :
    prodRangeR n f ≤ eexp (sumRangeR n g) := by
  induction n with
  | zero => unfold prodRangeR; rw [sumRangeR_zero, eexp_zero]; exact le_refl 1
  | succ n ih =>
    unfold prodRangeR; rw [sumRangeR_succ, eexp_add]
    exact mul_le_mul (ih (fun i hi => hf_nn i (by omega)) (fun i hi => hfg i (by omega)))
      (hfg n (by omega)) (hf_nn n (by omega)) (le_of_lt (eexp_pos _))

private theorem eln2_ge_half_spnd : (1 : EReal) / ofNat 2 ≤ eln (ofNat 2) := by
  have h2p : (0 : EReal) < ofNat 2 := ofNat_pos (by decide)
  have hinv := eln_le_sub_one (inv_pos h2p)
  have hc2 := mul_inv_cancel (ne_of_lt h2p).symm
  have h2e : (ofNat 2 : EReal) = 1 + 1 := by rw [← ofNat_one, ← ofNat_add]
  have h12 : (1 : EReal) - inv (ofNat 2) = inv (ofNat 2) := by rw [h2e] at hc2; grind
  have hadd : eln (ofNat 2) + eln (inv (ofNat 2)) = 0 := by
    rw [← eln_mul h2p (inv_pos h2p), hc2, eln_one]
  rw [div_eq_mul_inv]; grind

private theorem one_add_le_eexp_spnd (x : EReal) : 1 + x ≤ eexp x := by
  have h := eln_le_sub_one (eexp_pos x)
  rw [eln_eexp] at h; grind

private theorem eexp_pow_nat_spnd (x : EReal) (n : Nat) : (eexp x) ^ n = eexp (ofNat n * x) := by
  induction n with
  | zero => rw [ofNat_zero, EReal.zero_mul, eexp_zero]; rfl
  | succ n ih =>
    change (eexp x) ^ n * eexp x = _
    rw [ih, ← eexp_add, ofNat_add, ofNat_one, EReal.add_mul, EReal.one_mul]

private theorem pow2_ge_sq_of_ge16 : ∀ j : Nat, 16 ≤ j → j * j ≤ 2 ^ (j - 7) := by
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

private theorem ratio_3125_3456_pow8_le_half_spnd :
    (ofNat 3125 / ofNat 3456) ^ 8 ≤ inv (ofNat 2) := by
  have hnat : 3125 ^ 8 * 2 ≤ 3456 ^ 8 := by decide
  have h3456p : (0 : EReal) < ofNat 3456 := ofNat_pos (by decide)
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

private theorem ratio_3125_3456_le_inv_pow2 (n : Nat) :
    (ofNat 3125 / ofNat 3456) ^ (n / 3) ≤ inv (ofNat (2 ^ (n / 24))) := by
  have hr_nn : (0 : EReal) ≤ ofNat 3125 / ofNat 3456 := div_nonneg (ofNat_nonneg 3125) (ofNat_nonneg 3456)
  have hr_le1 : ofNat 3125 / ofNat 3456 ≤ 1 := by
    rw [div_le_iff (ofNat_pos (by decide : 0 < 3456)), EReal.one_mul]; exact ofNat_le_iff.mpr (by decide)
  have h8q_le : 8 * (n / 24) ≤ n / 3 := by omega
  have h1 : (ofNat 3125 / ofNat 3456) ^ (n / 3) ≤ (ofNat 3125 / ofNat 3456) ^ (8 * (n / 24)) := by
    rw [show n / 3 = 8 * (n / 24) + (n / 3 - 8 * (n / 24)) by omega, pow_add_spnd]
    have hle := pow_mono_spnd hr_nn hr_le1 (n / 3 - 8 * (n / 24))
    rw [one_pow_spnd] at hle
    have hm := mul_le_mul_of_nonneg_left hle (pow_nonneg_spnd hr_nn (8 * (n / 24)))
    rwa [EReal.mul_one] at hm
  refine le_trans h1 ?_
  rw [pow_mul_spnd]
  have hp := pow_mono_spnd (pow_nonneg_spnd hr_nn 8) ratio_3125_3456_pow8_le_half_spnd (n / 24)
  have hinv_pow : (inv (ofNat 2)) ^ (n / 24) = inv (ofNat (2 ^ (n / 24))) := by
    have hgen : ∀ t : Nat, (inv (ofNat 2)) ^ t = inv (ofNat (2 ^ t)) := fun t => by
      induction t with
      | zero =>
        rw [Nat.pow_zero, ofNat_one]; change (1 : EReal) = inv 1
        have := mul_inv_cancel (ne_of_lt zero_lt_one).symm; grind
      | succ t iht =>
        have h2p : (0 : EReal) < ofNat 2 := ofNat_pos (by decide)
        have h2tp : (0 : EReal) < ofNat (2 ^ t) := ofNat_pos (pow2_pos_spnd t)
        have hc1 := mul_inv_cancel (ne_of_lt h2p).symm
        have hc2 := mul_inv_cancel (ne_of_lt h2tp).symm
        have hc12 := mul_inv_cancel (ne_of_lt (mul_pos h2tp h2p)).symm
        change (inv (ofNat 2)) ^ t * inv (ofNat 2) = _
        rw [iht, Nat.pow_succ, ofNat_mul]; grind
    exact hgen (n / 24)
  rwa [hinv_pow] at hp

private theorem ratio_256_729_le_3125_3456_div3 (n : Nat) :
    (ofNat 256 / ofNat 729) ^ n ≤ (ofNat 3125 / ofNat 3456) ^ (n / 3) := by
  have h1 : ofNat 256 / ofNat 729 ≤ ofNat 3125 / ofNat 3456 := by
    rw [div_le_iff (ofNat_pos (by decide : 0 < 729)), div_eq_mul_inv]
    have h3456p : (0 : EReal) < ofNat 3456 := ofNat_pos (by decide)
    have hc := mul_inv_cancel (ne_of_lt h3456p).symm
    have hnat : 256 * 3456 ≤ 3125 * 729 := by decide
    have hR := ofNat_le_iff.mpr hnat; rw [ofNat_mul, ofNat_mul] at hR
    have hm := mul_le_mul_of_nonneg_right hR (inv_nonneg (le_of_lt h3456p))
    grind
  have h2 := pow_mono_spnd (div_nonneg (ofNat_nonneg 256) (ofNat_nonneg 729)) h1 n
  refine le_trans h2 ?_
  have hr_nn : (0 : EReal) ≤ ofNat 3125 / ofNat 3456 := div_nonneg (ofNat_nonneg 3125) (ofNat_nonneg 3456)
  have hr_le1 : ofNat 3125 / ofNat 3456 ≤ 1 := by
    rw [div_le_iff (ofNat_pos (by decide : 0 < 3456)), EReal.one_mul]; exact ofNat_le_iff.mpr (by decide)
  conv => lhs; rw [show n = n / 3 + (n - n / 3) by omega, pow_add_spnd]
  have hle := pow_mono_spnd hr_nn hr_le1 (n - n / 3)
  rw [one_pow_spnd] at hle
  have hm := mul_le_mul_of_nonneg_left hle (pow_nonneg_spnd hr_nn (n / 3))
  rwa [EReal.mul_one] at hm

private theorem badOrbit_S_inv_spnd (B : Nat) :
    ∀ n, 1 ≤ n → n % 2 = 1 → BadOrbit B n → BadOrbit B (S n) := fun n _ hodd hbad k => by
  have hS_eq : S n = iter T (totalShift 1 n) n := by
    have := (iter_S_eq_iter_T_totalShift 1 hodd).symm; simpa [iter] using this
  rw [hS_eq, ← iter_add]
  exact hbad (totalShift 1 n + k)

private theorem badOrbit_two_inv_spnd (B : Nat) :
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

private theorem bitLenNat_pos_spnd {n : Nat} (hn : 1 ≤ n) : 1 ≤ bitLenNat n := by
  have h1 := bitLenNat_mono hn
  have hb1 : bitLenNat 1 = 1 := by rw [show (1 : Nat) = 2 ^ 0 by decide, bitLenNat_pow2]
  omega

private theorem bitLenNat_le_self_spnd (n : Nat) : bitLenNat n ≤ n := by
  cases n with
  | zero => exact bitLenNat_le_of_lt_pow2 (by decide : 0 < 2 ^ 0)
  | succ m =>
    have hpow : ∀ k, 1 ≤ k → k ≤ 2 ^ (k - 1) := fun k hk => by
      induction k with
      | zero => omega
      | succ k ihk =>
        cases k with
        | zero => decide
        | succ k' =>
          have h1 := ihk (by omega)
          have hsub : k' + 1 + 1 - 1 = (k' + 1 - 1) + 1 := by omega
          rw [hsub, Nat.pow_succ]; omega
    exact Nat.le_trans (hpow (bitLenNat (m + 1)) (bitLenNat_pos_spnd (by omega)))
      (pow2_bitLenNat_sub_one_le (by omega))

private theorem bitLenNat_sq_le_of_ge64 {b : Nat} (hb : 64 ≤ b) :
    bitLenNat b * bitLenNat b ≤ b := by
  let t := bitLenNat b - 1
  have ht6 : 6 ≤ t := by
    have h1 := bitLenNat_mono hb
    have h64 : bitLenNat 64 = 7 := by rw [show (64 : Nat) = 2 ^ 6 by decide, bitLenNat_pow2]
    dsimp only [t]; omega
  have hpow : ∀ u, 6 ≤ u → (u + 1) * (u + 1) ≤ 2 ^ u := fun u => by
    induction u with
    | zero => omega
    | succ k ihk =>
      intro hk
      by_cases hk6 : k < 6
      · have hk5 : k = 5 := by omega
        subst hk5; decide
      · have h1 := ihk (by omega)
        rw [Nat.pow_succ]
        have h2 : (k + 2) * (k + 2) ≤ (k + 1) * (k + 1) * 2 := by
          have : 2 * k + 3 ≤ (k + 1) * (k + 1) := by
            have : 3 * (k + 1) ≤ (k + 1) * (k + 1) := Nat.mul_le_mul_right (k + 1) (by omega)
            omega
          have : (k + 2) * (k + 2) = (k + 1) * (k + 1) + (2 * k + 3) := by grind
          omega
        exact Nat.le_trans h2 (Nat.mul_le_mul_right 2 h1)
  have h1 := hpow t ht6
  have hteq : t + 1 = bitLenNat b := by dsimp only [t]; omega
  rw [hteq] at h1
  exact Nat.le_trans h1 (pow2_bitLenNat_sub_one_le (by omega))

private theorem pow_ge_one_spnd {x : EReal} (hx : 1 ≤ x) (n : Nat) : (1 : EReal) ≤ x ^ n := by
  have h := pow_mono_spnd (le_of_lt zero_lt_one) hx n
  rwa [one_pow_spnd] at h

/-- Level-`j` modulus parameter `M_j = 2^(j - 6)` (`j ≥ 10`). -/
def levelM (j : Nat) : Nat := 2 ^ (j - 6)

/-- Level-`j` step parameter `m_j = 2^(j - 4)` (`j ≥ 10`). -/
def levelm (j : Nat) : Nat := 2 ^ (j - 4)

/-- Per-step multiplicative factor `α_j = 1 + 2^(-2^(j - 5))`. -/
noncomputable def levelAlpha (j : Nat) : EReal := 1 + inv (ofNat (2 ^ (2 ^ (j - 5))))

private theorem levelAlpha_ge_one_spnd (j : Nat) : (1 : EReal) ≤ levelAlpha j :=
  le_add_of_nonneg_right_spnd (inv_nonneg (ofNat_nonneg _))

private theorem levelAlpha_le_eexp_spnd (j : Nat) :
    levelAlpha j ≤ eexp (inv (ofNat (2 ^ (2 ^ (j - 5))))) :=
  one_add_le_eexp_spnd _

private noncomputable def alpha512 (j : Nat) : EReal := ((levelAlpha j) ^ 16) ^ 32

private noncomputable def levelBeta (j : Nat) : EReal := alpha512 j * levelAlpha j

private theorem alpha512_ge_one (j : Nat) : (1 : EReal) ≤ alpha512 j :=
  pow_ge_one_spnd (pow_ge_one_spnd (levelAlpha_ge_one_spnd j) 16) 32

private theorem levelBeta_ge_one (j : Nat) : (1 : EReal) ≤ levelBeta j := by
  unfold levelBeta
  have h1 := alpha512_ge_one j
  have h2 := mul_le_mul h1 (levelAlpha_ge_one_spnd j) (le_of_lt zero_lt_one) (le_trans (le_of_lt zero_lt_one) h1)
  rwa [EReal.one_mul] at h2

private theorem levelBeta_le_eexp (j : Nat) :
    levelBeta j ≤ eexp (ofNat 513 * inv (ofNat (2 ^ (2 ^ (j - 5))))) := by
  unfold levelBeta alpha512
  let u : EReal := inv (ofNat (2 ^ (2 ^ (j - 5))))
  have hα_nn : 0 ≤ levelAlpha j := le_trans (le_of_lt zero_lt_one) (levelAlpha_ge_one_spnd j)
  have h1 : (levelAlpha j) ^ 16 ≤ eexp (ofNat 16 * u) := by
    have h := pow_mono_spnd hα_nn (levelAlpha_le_eexp_spnd j) 16
    rwa [eexp_pow_nat_spnd] at h
  have h2 : ((levelAlpha j) ^ 16) ^ 32 ≤ eexp (ofNat 32 * (ofNat 16 * u)) := by
    have h := pow_mono_spnd (pow_nonneg_spnd hα_nn 16) h1 32
    rwa [eexp_pow_nat_spnd] at h
  have h3 := mul_le_mul h2 (levelAlpha_le_eexp_spnd j) hα_nn (le_of_lt (eexp_pos _))
  rw [← eexp_add] at h3
  have h513 : ofNat 32 * (ofNat 16 * u) + u = ofNat 513 * u := by
    have h513n : (ofNat 513 : EReal) = ofNat 32 * ofNat 16 + 1 := by
      rw [← ofNat_mul, ← ofNat_one, ← ofNat_add]
    rw [h513n]; grind
  rwa [h513] at h3

private theorem prodRangeR_levelBeta_le_two {j0 : Nat} (hj0 : 10 ≤ j0) (d : Nat) :
    prodRangeR d (fun t => levelBeta (j0 + 1 + t)) ≤ ofNat 2 := by
  refine le_trans (prodRangeR_le_eexp_sum (fun t _ => le_trans (le_of_lt zero_lt_one) (levelBeta_ge_one _))
    (fun t _ => levelBeta_le_eexp (j0 + 1 + t))) ?_
  have hsum_le : sumRangeR d (fun t => ofNat 513 * inv (ofNat (2 ^ (2 ^ (j0 + 1 + t - 5))))) ≤ eln (ofNat 2) := by
    rw [sumRangeR_mul_left]
    have hpow_ge : ∀ t, 64 + t ≤ 2 ^ (j0 + 1 + t - 5) := fun t => by
      have h1 : 6 + t ≤ j0 + 1 + t - 5 := by omega
      have h2 : 2 ^ (6 + t) ≤ 2 ^ (j0 + 1 + t - 5) := Nat.pow_le_pow_right (by decide : 1 ≤ 2) h1
      have h3 : ∀ s : Nat, 64 + s ≤ 2 ^ (6 + s) := fun s => by
        induction s with
        | zero => decide
        | succ s ihs =>
          have hp : 1 ≤ 2 ^ (6 + s) := pow2_pos_spnd (6 + s)
          rw [show 6 + (s + 1) = (6 + s) + 1 by omega, Nat.pow_succ]; omega
      exact Nat.le_trans (h3 t) h2
    have hpt : ∀ t, t < d → inv (ofNat (2 ^ (2 ^ (j0 + 1 + t - 5)))) ≤ inv (ofNat (2 ^ 64)) * (inv (ofNat 2)) ^ t := fun t _ => by
      have h1 : inv (ofNat (2 ^ (2 ^ (j0 + 1 + t - 5)))) ≤ inv (ofNat (2 ^ (64 + t))) :=
        inv_le_inv (ofNat_pos (pow2_pos_spnd _)) (ofNat_le_iff.mpr (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (hpow_ge t)))
      have h2 : inv (ofNat (2 ^ (64 + t))) = inv (ofNat (2 ^ 64)) * (inv (ofNat 2)) ^ t := by
        have hpow_inv : ∀ s : Nat, inv (ofNat (2 ^ (64 + s))) = inv (ofNat (2 ^ 64)) * (inv (ofNat 2)) ^ s := fun s => by
          induction s with
          | zero => rw [Nat.add_zero]; change _ = _ * 1; rw [EReal.mul_one]
          | succ s ihs =>
            rw [show 64 + (s + 1) = (64 + s) + 1 by omega, Nat.pow_succ, ofNat_mul]
            have hp1 : (0 : EReal) < ofNat (2 ^ (64 + s)) := ofNat_pos (pow2_pos_spnd _)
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
        have hnn := pow_nonneg_spnd (inv_nonneg (ofNat_nonneg 2)) d; grind
      have h2 := mul_le_mul_of_nonneg_left h1 (ofNat_nonneg 2)
      rwa [← EReal.mul_assoc, hc2, EReal.one_mul, EReal.mul_one] at h2
    have h1 := le_trans (sumRangeR_le hpt) (by rw [sumRangeR_mul_left]; exact mul_le_mul_of_nonneg_left hgeo (inv_nonneg (ofNat_nonneg _)))
    have h2 := mul_le_mul_of_nonneg_left h1 (ofNat_nonneg 513)
    refine le_trans h2 (le_trans ?_ eln2_ge_half_spnd)
    have hnat : 513 * 4 ≤ 2 ^ 64 := by decide
    have hR := ofNat_le_iff.mpr hnat; rw [ofNat_mul] at hR
    have h4e : (ofNat 4 : EReal) = ofNat 2 * ofNat 2 := by rw [← ofNat_mul]
    have h2p : (0 : EReal) < ofNat 2 := ofNat_pos (by decide)
    have h64p : (0 : EReal) < ofNat (2 ^ 64) := ofNat_pos (pow2_pos_spnd 64)
    have hc2 := mul_inv_cancel (ne_of_lt h2p).symm
    have hc64 := mul_inv_cancel (ne_of_lt h64p).symm
    have hm := mul_le_mul_of_nonneg_right hR (mul_nonneg (inv_nonneg (le_of_lt h64p)) (inv_nonneg (le_of_lt h2p)))
    rw [h4e] at hm; rw [div_eq_mul_inv]; grind
  have he := eexp_mono hsum_le
  rwa [eexp_eln (ofNat_pos (by decide : 0 < 2))] at he

private theorem badOrbit_within_level_step {stepErr : Nat → EReal}
    (hstepErr_nn : ∀ j, 0 ≤ stepErr j)
    (herr_bd : ∀ j M1 mTot R n0 : Nat, 11 ≤ j → 2 ^ (j - 7) ≤ M1 → M1 ≤ mTot → 2 ^ (j - 7) ≤ n0 →
      ofNat 4 * syrFixedTVTrunc M1 mTot R + ofNat 91 * (ofNat 3125 / ofNat 3456) ^ (n0 / 3) ≤ stepErr j)
    {j u0 : Nat} (hj : 11 ≤ j) {Φ_base : EReal} (hΦ_nn : 0 ≤ Φ_base)
    (hbase : ∀ Z, ofNat (2 ^ (2 ^ (j - 1))) ≤ Z → Z ≤ ofNat (2 ^ (2 ^ j)) →
      syrNatDens (BadOrbit (2 ^ u0)) (levelM j) Z ≤ Φ_base) :
    ∀ n : Nat, n ≤ 512 → ∀ Z, ofNat (2 ^ (2 ^ (j - 1))) ≤ Z →
      Z ≤ ofNat (2 ^ (2 ^ j + n * 2 ^ (j - 9))) →
      syrNatDens (BadOrbit (2 ^ u0)) (levelM j) Z ≤
        (levelAlpha j) ^ n * Φ_base + ofNat n * (levelAlpha j) ^ n * stepErr j := by
  intro n
  have hα_ge1 : (1 : EReal) ≤ levelAlpha j := levelAlpha_ge_one_spnd j
  have hα_nn : 0 ≤ levelAlpha j := le_trans (le_of_lt zero_lt_one) hα_ge1
  induction n with
  | zero =>
    intro _ Z hZlo hZhi
    rw [Nat.zero_mul, Nat.add_zero] at hZhi
    rw [ofNat_zero, EReal.zero_mul, EReal.zero_mul, EReal.add_zero]
    change syrNatDens (BadOrbit (2 ^ u0)) (levelM j) Z ≤ 1 * Φ_base
    rw [EReal.one_mul]; exact hbase Z hZlo hZhi
  | succ n ih =>
    intro hn512 Z hZlo hZhi
    have hα_pow_ge1 : (1 : EReal) ≤ (levelAlpha j) ^ (n + 1) := pow_ge_one_spnd hα_ge1 (n + 1)
    by_cases hZ_small : Z ≤ ofNat (2 ^ (2 ^ j))
    · have h1 := hbase Z hZlo hZ_small
      have h2 := mul_le_mul_of_nonneg_right hα_pow_ge1 hΦ_nn; rw [EReal.one_mul] at h2
      exact le_trans (le_trans h1 h2) (le_add_of_nonneg_right_spnd
        (mul_nonneg (mul_nonneg (ofNat_nonneg _) (pow_nonneg_spnd hα_nn _)) (hstepErr_nn j)))
    · have hZ_gt : ofNat (2 ^ (2 ^ j)) ≤ Z := le_of_lt (EReal.not_le.mp hZ_small)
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
      have hZ_8 : ofNat (2 ^ (8 * (M + m))) ≤ Z :=
        le_trans (ofNat_le_iff.mpr (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega))) hZ_gt
      have hΦn_nn : 0 ≤ (levelAlpha j) ^ n * Φ_base + ofNat n * (levelAlpha j) ^ n * stepErr j :=
        add_nonneg_spnd (mul_nonneg (pow_nonneg_spnd hα_nn n) hΦ_nn)
          (mul_nonneg (mul_nonneg (ofNat_nonneg n) (pow_nonneg_spnd hα_nn n)) (hstepErr_nn j))
      have hcon := syrNatDens_step_contraction (badOrbit_S_inv_spnd (2 ^ u0))
        (M := M) (m := m) (M1 := M) (by omega) (by omega) (by omega) (by omega) (by omega)
        hΦn_nn hZ_8 (fun s hs_lo hs_hi => by
          have hk_eq : M + m - M = m := by omega
          rw [hk_eq] at hs_lo hs_hi ⊢
          apply ih (by omega)
          · have hlo1 := good_band_scale_lower (k := m) (m := m) (s := s) hs_hi
            have hZ_nn : 0 ≤ Z := le_trans (ofNat_nonneg _) hZ_gt
            have h1 := mul_le_mul_of_nonneg_left hlo1 hZ_nn
            have hrew : Z * (ofNat (3 ^ m) * (1 + inv (ofNat (2 ^ m))) * inv (ofNat (2 ^ s))) =
                ofNat (3 ^ m) * ((1 + inv (ofNat (2 ^ m))) * Z) * inv (ofNat (2 ^ s)) := by grind
            rw [hrew] at h1
            refine le_trans ?_ h1
            have h2mp : (0 : EReal) < ofNat (2 ^ m) := ofNat_pos (pow2_pos_spnd m)
            have hc2m := mul_inv_cancel (ne_of_lt h2mp).symm
            have hpow : 2 ^ (2 ^ (j - 1)) * 2 ^ m ≤ 2 ^ (2 ^ j) := by
              rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
            have h2 := mul_le_mul_of_nonneg_right (le_trans (ofNat_le_iff.mpr hpow) hZ_gt) (inv_nonneg (le_of_lt h2mp))
            rw [ofNat_mul] at h2
            have hL : ofNat (2 ^ (2 ^ (j - 1))) * ofNat (2 ^ m) * inv (ofNat (2 ^ m)) = ofNat (2 ^ (2 ^ (j - 1))) := by
              rw [EReal.mul_assoc, hc2m, EReal.mul_one]
            rw [hL] at h2; exact h2
          · have hup1 := good_band_scale_upper (k := m) (m := m) (s := s) (by omega) (by omega) hs_lo
            have hZ_nn : 0 ≤ Z := le_trans (ofNat_nonneg _) hZ_gt
            have h1 := mul_le_mul_of_nonneg_left hup1 hZ_nn
            have hrew : Z * (ofNat (3 ^ m) * (1 + inv (ofNat (2 ^ m))) * inv (ofNat (2 ^ s))) =
                ofNat (3 ^ m) * ((1 + inv (ofNat (2 ^ m))) * Z) * inv (ofNat (2 ^ s)) := by grind
            rw [hrew, hstep_drop] at h1
            refine le_trans h1 ?_
            have h2dp : (0 : EReal) < ofNat (2 ^ (2 ^ (j - 9))) := ofNat_pos (pow2_pos_spnd _)
            have hc2d := mul_inv_cancel (ne_of_lt h2dp).symm
            have h2 := mul_le_mul_of_nonneg_right hZhi (inv_nonneg (le_of_lt h2dp))
            have hpow : ofNat (2 ^ (2 ^ j + (n + 1) * 2 ^ (j - 9))) =
                ofNat (2 ^ (2 ^ j + n * 2 ^ (j - 9))) * ofNat (2 ^ (2 ^ (j - 9))) := by
              rw [← ofNat_mul, ← Nat.pow_add, Nat.add_mul, Nat.one_mul, Nat.add_assoc]
            rw [hpow, EReal.mul_assoc, hc2d, EReal.mul_one] at h2
            exact h2)
      have h1m_le_α : 1 + inv (ofNat (2 ^ m)) ≤ levelAlpha j := by
        unfold levelAlpha
        have hge : 2 ^ (j - 5) ≤ m := by
          rw [hm_eq]; exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
        have hinv := inv_le_inv (ofNat_pos (pow2_pos_spnd _))
          (ofNat_le_iff.mpr (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hge))
        grind
      have herr_tot : ofNat 4 * syrFixedTVTrunc M (M + m) (5 * (M + m) / 2 + 1) +
            (if 1 ≤ M then ofNat 18 * (ofNat 3125 / ofNat 3456) ^ (M / 3) + (ofNat 256 / ofNat 729) ^ M else 0) +
            ofNat 18 * (ofNat 3125 / ofNat 3456) ^ (m / 3) +
            ofNat 54 * (ofNat 3125 / ofNat 3456) ^ ((M + m - M) / 3) ≤ stepErr j := by
        rw [ite_eq_left (by omega : 1 ≤ M)]
        have hr_nn : (0 : EReal) ≤ ofNat 3125 / ofNat 3456 := div_nonneg (ofNat_nonneg 3125) (ofNat_nonneg 3456)
        have hr_le1 : ofNat 3125 / ofNat 3456 ≤ 1 := by
          rw [div_le_iff (ofNat_pos (by decide : 0 < 3456)), EReal.one_mul]; exact ofNat_le_iff.mpr (by decide)
        have hmono_r : ∀ a b, a ≤ b → (ofNat 3125 / ofNat 3456) ^ (b / 3) ≤ (ofNat 3125 / ofNat 3456) ^ (a / 3) := fun a b hab => by
          have hdiv : a / 3 ≤ b / 3 := Nat.div_le_div_right hab
          rw [show b / 3 = a / 3 + (b / 3 - a / 3) by omega, pow_add_spnd]
          have hle := pow_mono_spnd hr_nn hr_le1 (b / 3 - a / 3); rw [one_pow_spnd] at hle
          have hm' := mul_le_mul_of_nonneg_left hle (pow_nonneg_spnd hr_nn (a / 3))
          rwa [EReal.mul_one] at hm'
        have h256 := ratio_256_729_le_3125_3456_div3 M
        have hmM := hmono_r M m (by omega)
        have hkM := hmono_r M (M + m - M) (by omega)
        have h91 : (ofNat 91 : EReal) = ofNat 18 + 1 + ofNat 18 + ofNat 54 := by
          rw [← ofNat_one, ← ofNat_add, ← ofNat_add, ← ofNat_add]
        have hcomb : (ofNat 18 * (ofNat 3125 / ofNat 3456) ^ (M / 3) + (ofNat 256 / ofNat 729) ^ M) +
              ofNat 18 * (ofNat 3125 / ofNat 3456) ^ (m / 3) +
              ofNat 54 * (ofNat 3125 / ofNat 3456) ^ ((M + m - M) / 3) ≤
            ofNat 91 * (ofNat 3125 / ofNat 3456) ^ (M / 3) := by
          have ha := mul_le_mul_of_nonneg_left hmM (ofNat_nonneg 18)
          have hb := mul_le_mul_of_nonneg_left hkM (ofNat_nonneg 54)
          rw [h91]; grind
        have hM_ge : 2 ^ (j - 7) ≤ M := by
          rw [hM_eq]; exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
        have hstep := herr_bd j M (M + m) (5 * (M + m) / 2 + 1) M hj hM_ge (by omega) hM_ge
        grind
      have hstep2 : (levelAlpha j) * ((levelAlpha j) ^ n * Φ_base + ofNat n * (levelAlpha j) ^ n * stepErr j) + stepErr j ≤
          (levelAlpha j) ^ (n + 1) * Φ_base + ofNat (n + 1) * (levelAlpha j) ^ (n + 1) * stepErr j := by
        have hpow1 : (levelAlpha j) * (levelAlpha j) ^ n = (levelAlpha j) ^ (n + 1) := by
          change levelAlpha j * (levelAlpha j) ^ n = (levelAlpha j) ^ n * levelAlpha j; rw [EReal.mul_comm]
        have hse_le : stepErr j ≤ (levelAlpha j) ^ (n + 1) * stepErr j := by
          have hm' := mul_le_mul_of_nonneg_right hα_pow_ge1 (hstepErr_nn j); rwa [EReal.one_mul] at hm'
        have hn1 : ofNat (n + 1) = ofNat n + 1 := by rw [ofNat_add, ofNat_one]
        rw [EReal.mul_add, ← EReal.mul_assoc, hpow1, hn1]
        have hmid : levelAlpha j * (ofNat n * (levelAlpha j) ^ n * stepErr j) =
            ofNat n * (levelAlpha j) ^ (n + 1) * stepErr j := by rw [← hpow1]; grind
        rw [hmid]; grind
      have hfin : syrNatDens (BadOrbit (2 ^ u0)) (levelM j) Z ≤
          levelAlpha j * ((levelAlpha j) ^ n * Φ_base + ofNat n * (levelAlpha j) ^ n * stepErr j) + stepErr j := by
        have h1 := mul_le_mul_of_nonneg_right h1m_le_α hΦn_nn
        have hassoc : ∀ a b c d e : EReal, a + b + c + d + e = a + (b + c + d + e) := fun _ _ _ _ _ => by grind
        rw [hassoc] at hcon
        exact le_trans hcon (EReal.add_le_add h1 herr_tot)
      exact le_trans hfin hstep2

private theorem badOrbit_handoff_step {stepErr : Nat → EReal}
    (herr_bd : ∀ j M1 mTot R n0 : Nat, 11 ≤ j → 2 ^ (j - 7) ≤ M1 → M1 ≤ mTot → 2 ^ (j - 7) ≤ n0 →
      ofNat 4 * syrFixedTVTrunc M1 mTot R + ofNat 91 * (ofNat 3125 / ofNat 3456) ^ (n0 / 3) ≤ stepErr j)
    {j u0 : Nat} (hj : 11 ≤ j) {Ψ : EReal} (hΨ_nn : 0 ≤ Ψ)
    (hprev : ∀ Z, ofNat (2 ^ (2 ^ (j - 2))) ≤ Z → Z ≤ ofNat (2 ^ (2 ^ j)) →
      syrNatDens (BadOrbit (2 ^ u0)) (levelM (j - 1)) Z ≤ Ψ)
    {Z : EReal} (hZlo : ofNat (2 ^ (2 ^ (j - 1))) ≤ Z) (hZhi : Z ≤ ofNat (2 ^ (2 ^ j))) :
    syrNatDens (BadOrbit (2 ^ u0)) (levelM j) Z ≤ levelAlpha j * Ψ + stepErr j := by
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
  have hZ_8 : ofNat (2 ^ (8 * (M + m))) ≤ Z :=
    le_trans (ofNat_le_iff.mpr (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega))) hZlo
  have hcon := syrNatDens_step_contraction (badOrbit_S_inv_spnd (2 ^ u0))
    (M := M) (m := m) (M1 := M1) (by omega) (by omega) (by omega) (by omega) (by omega)
    hΨ_nn hZ_8 (fun s hs_lo hs_hi => by
      rw [hk_eq] at hs_lo hs_hi ⊢
      apply hprev
      · have hlo1 := good_band_scale_lower (k := 5 * M1) (m := m) (s := s) hs_hi
        have hZ_nn : 0 ≤ Z := le_trans (ofNat_nonneg _) hZlo
        have h1 := mul_le_mul_of_nonneg_left hlo1 hZ_nn
        have hrew : Z * (ofNat (3 ^ (5 * M1)) * (1 + inv (ofNat (2 ^ m))) * inv (ofNat (2 ^ s))) =
            ofNat (3 ^ (5 * M1)) * ((1 + inv (ofNat (2 ^ m))) * Z) * inv (ofNat (2 ^ s)) := by grind
        rw [hrew] at h1
        refine le_trans ?_ h1
        have h2kp : (0 : EReal) < ofNat (2 ^ (5 * M1)) := ofNat_pos (pow2_pos_spnd _)
        have hc2k := mul_inv_cancel (ne_of_lt h2kp).symm
        have hpow : 2 ^ (2 ^ (j - 2)) * 2 ^ (5 * M1) ≤ 2 ^ (2 ^ (j - 1)) := by
          rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
        have h2 := mul_le_mul_of_nonneg_right (le_trans (ofNat_le_iff.mpr hpow) hZlo) (inv_nonneg (le_of_lt h2kp))
        rw [ofNat_mul] at h2
        have hL : ofNat (2 ^ (2 ^ (j - 2))) * ofNat (2 ^ (5 * M1)) * inv (ofNat (2 ^ (5 * M1))) =
            ofNat (2 ^ (2 ^ (j - 2))) := by rw [EReal.mul_assoc, hc2k, EReal.mul_one]
        rw [hL] at h2; exact h2
      · have hup1 := good_band_scale_upper (k := 5 * M1) (m := m) (s := s) (by omega) (by omega) hs_lo
        have hZ_nn : 0 ≤ Z := le_trans (ofNat_nonneg _) hZlo
        have h1 := mul_le_mul_of_nonneg_left hup1 hZ_nn
        have hrew : Z * (ofNat (3 ^ (5 * M1)) * (1 + inv (ofNat (2 ^ m))) * inv (ofNat (2 ^ s))) =
            ofNat (3 ^ (5 * M1)) * ((1 + inv (ofNat (2 ^ m))) * Z) * inv (ofNat (2 ^ s)) := by grind
        rw [hrew] at h1
        have hinv1 : inv (ofNat (2 ^ (5 * M1 / 32))) ≤ 1 := by
          have h := inv_le_inv zero_lt_one (by rw [← ofNat_one]; exact ofNat_le_iff.mpr (pow2_pos_spnd (5 * M1 / 32)))
          have hi1 : inv (1 : EReal) = 1 := by have := mul_inv_cancel (ne_of_lt zero_lt_one).symm; rwa [EReal.one_mul] at this
          rwa [hi1] at h
        have h2 := mul_le_mul_of_nonneg_left hinv1 hZ_nn; rw [EReal.mul_one] at h2
        exact le_trans h1 (le_trans h2 hZhi))
  have herr_tot : ofNat 4 * syrFixedTVTrunc M1 (M + m) (5 * (M + m) / 2 + 1) +
        (if 1 ≤ M then ofNat 18 * (ofNat 3125 / ofNat 3456) ^ (M / 3) + (ofNat 256 / ofNat 729) ^ M else 0) +
        ofNat 18 * (ofNat 3125 / ofNat 3456) ^ (m / 3) +
        ofNat 54 * (ofNat 3125 / ofNat 3456) ^ ((M + m - M1) / 3) ≤ stepErr j := by
    rw [ite_eq_left (by omega : 1 ≤ M)]
    have hr_nn : (0 : EReal) ≤ ofNat 3125 / ofNat 3456 := div_nonneg (ofNat_nonneg 3125) (ofNat_nonneg 3456)
    have hr_le1 : ofNat 3125 / ofNat 3456 ≤ 1 := by
      rw [div_le_iff (ofNat_pos (by decide : 0 < 3456)), EReal.one_mul]; exact ofNat_le_iff.mpr (by decide)
    have hmono_r : ∀ a b, a ≤ b → (ofNat 3125 / ofNat 3456) ^ (b / 3) ≤ (ofNat 3125 / ofNat 3456) ^ (a / 3) := fun a b hab => by
      have hdiv : a / 3 ≤ b / 3 := Nat.div_le_div_right hab
      rw [show b / 3 = a / 3 + (b / 3 - a / 3) by omega, pow_add_spnd]
      have hle := pow_mono_spnd hr_nn hr_le1 (b / 3 - a / 3); rw [one_pow_spnd] at hle
      have hm' := mul_le_mul_of_nonneg_left hle (pow_nonneg_spnd hr_nn (a / 3))
      rwa [EReal.mul_one] at hm'
    have h256 := le_trans (ratio_256_729_le_3125_3456_div3 M) (hmono_r M1 M (by omega))
    have hMM1 := hmono_r M1 M (by omega)
    have hmM1 := hmono_r M1 m (by omega)
    have hkM1 := hmono_r M1 (M + m - M1) (by omega)
    have h91 : (ofNat 91 : EReal) = ofNat 18 + 1 + ofNat 18 + ofNat 54 := by
      rw [← ofNat_one, ← ofNat_add, ← ofNat_add, ← ofNat_add]
    have hcomb : (ofNat 18 * (ofNat 3125 / ofNat 3456) ^ (M / 3) + (ofNat 256 / ofNat 729) ^ M) +
          ofNat 18 * (ofNat 3125 / ofNat 3456) ^ (m / 3) +
          ofNat 54 * (ofNat 3125 / ofNat 3456) ^ ((M + m - M1) / 3) ≤
        ofNat 91 * (ofNat 3125 / ofNat 3456) ^ (M1 / 3) := by
      have ha := mul_le_mul_of_nonneg_left hMM1 (ofNat_nonneg 18)
      have hb := mul_le_mul_of_nonneg_left hmM1 (ofNat_nonneg 18)
      have hc := mul_le_mul_of_nonneg_left hkM1 (ofNat_nonneg 54)
      rw [h91]; grind
    have hstep := herr_bd j M1 (M + m) (5 * (M + m) / 2 + 1) M1 hj (by omega) (by omega) (by omega)
    grind
  have hα_eq : 1 + inv (ofNat (2 ^ m)) = levelAlpha j := rfl
  rw [hα_eq] at hcon
  have hassoc : ∀ a b c d e : EReal, a + b + c + d + e = a + (b + c + d + e) := fun _ _ _ _ _ => by grind
  rw [hassoc] at hcon
  exact le_trans hcon (EReal.add_le_add (le_refl _) herr_tot)

private theorem badOrbit_level_ind {stepErr : Nat → EReal}
    (hstepErr_nn : ∀ j, 0 ≤ stepErr j)
    (herr_bd : ∀ j M1 mTot R n0 : Nat, 11 ≤ j → 2 ^ (j - 7) ≤ M1 → M1 ≤ mTot → 2 ^ (j - 7) ≤ n0 →
      ofNat 4 * syrFixedTVTrunc M1 mTot R + ofNat 91 * (ofNat 3125 / ofNat 3456) ^ (n0 / 3) ≤ stepErr j)
    {j0 u0 : Nat} (hj0 : 10 ≤ j0) (hu0 : 2 ^ (j0 + 1) + levelM j0 ≤ u0) :
    ∀ d : Nat, ∀ Z, ofNat (2 ^ (2 ^ (j0 + d - 1))) ≤ Z → Z ≤ ofNat (2 ^ (2 ^ (j0 + d + 1))) →
      syrNatDens (BadOrbit (2 ^ u0)) (levelM (j0 + d)) Z ≤
        prodRangeR d (fun t => levelBeta (j0 + 1 + t)) *
          (ofNat 513 * sumRangeR d (fun t => stepErr (j0 + 1 + t))) := by
  intro d
  induction d with
  | zero =>
    intro Z hZlo hZhi
    rw [Nat.add_zero] at hZhi ⊢
    have hM_pos : 1 ≤ levelM j0 := pow2_pos_spnd _
    have hZ_nn : 0 ≤ Z := le_trans (ofNat_nonneg _) hZlo
    have hZ_le_uM : Z ≤ ofNat (2 ^ (u0 - levelM j0)) :=
      le_trans hZhi (ofNat_le_iff.mpr (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)))
    have hzero : syrNatDens (BadOrbit (2 ^ u0)) (levelM j0) Z = 0 := by
      unfold syrNatDens syrNatDensR
      suffices hs : sumRangeR (rCutoff (levelM j0) Z) (fun r => sumRangeR (3 ^ levelM j0) (fun w =>
          ofNat (fixedShiftCount (levelM j0) r w) *
            ofNat (oddResCount (BadOrbit (2 ^ u0)) (levelM j0)
              (natFloor (ofNat (3 ^ levelM j0) * Z * inv (ofNat (2 ^ r)))) w))) = 0 by
        rw [hs, EReal.mul_zero]
      rw [sumRangeR_congr (g := fun _ => (0 : EReal)) (fun r _ => ?_), sumRangeR_zero_fn]
      by_cases hMr : levelM j0 ≤ r
      · have hY_lt : ofNat (3 ^ levelM j0) * Z * inv (ofNat (2 ^ r)) < ofNat (2 ^ u0) := by
          have h2rp : (0 : EReal) < ofNat (2 ^ r) := ofNat_pos (pow2_pos_spnd r)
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
          have h1 : ofNat (3 ^ levelM j0) * Z * inv (ofNat (2 ^ r)) =
              (ofNat (3 ^ levelM j0) * inv (ofNat (2 ^ r))) * Z := by grind
          rw [h1]
          have h2 := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hZ_le_uM
            (mul_nonneg (ofNat_nonneg _) (inv_nonneg (le_of_lt h2rp))))
            (mul_lt_mul_of_pos_right h3ltR (ofNat_pos (pow2_pos_spnd _)))
          have hM_le_u0 : levelM j0 ≤ u0 := Nat.le_trans (Nat.le_add_left _ _) hu0
          have hpow : ofNat (2 ^ levelM j0) * ofNat (2 ^ (u0 - levelM j0)) = ofNat (2 ^ u0) := by
            rw [← ofNat_mul, ← Nat.pow_add, show levelM j0 + (u0 - levelM j0) = u0 by omega]
          rwa [hpow] at h2
        have hfl_lt : natFloor (ofNat (3 ^ levelM j0) * Z * inv (ofNat (2 ^ r))) < 2 ^ u0 :=
          Classical.byContradiction fun hge => by
            have hY_nn : 0 ≤ ofNat (3 ^ levelM j0) * Z * inv (ofNat (2 ^ r)) :=
              mul_nonneg (mul_nonneg (ofNat_nonneg _) hZ_nn) (inv_nonneg (ofNat_nonneg _))
            exact EReal.not_le.mpr hY_lt (le_trans (ofNat_le_iff.mpr (by omega)) (ofNat_natFloor_le hY_nn))
        have hcnt0 : ∀ w, oddResCount (BadOrbit (2 ^ u0)) (levelM j0)
            (natFloor (ofNat (3 ^ levelM j0) * Z * inv (ofNat (2 ^ r)))) w = 0 := fun w => by
          have hgen : ∀ N, N < 2 ^ u0 → oddResCount (BadOrbit (2 ^ u0)) (levelM j0) N w = 0 := fun N => by
            induction N with
            | zero => intro _; rfl
            | succ N ihN =>
              intro hlt; unfold oddResCount; simp only [countPred]
              have hnot : ¬ ((N + 1) % 2 = 1 ∧ BadOrbit (2 ^ u0) (N + 1) ∧ (N + 1) % 3 ^ levelM j0 = w) := fun hc => by
                have h0 := hc.2.1 0; simp only [iter] at h0; omega
              rw [ite_eq_right hnot, Nat.add_zero]; exact ihN (by omega)
          exact hgen _ hfl_lt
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
    intro Z hZlo hZhi
    let j := j0 + (d + 1)
    have hj11 : 11 ≤ j := by dsimp only [j]; omega
    let P_prev := prodRangeR d (fun t => levelBeta (j0 + 1 + t))
    let S_prev := ofNat 513 * sumRangeR d (fun t => stepErr (j0 + 1 + t))
    have hP_ge1 : (1 : EReal) ≤ P_prev := by
      have hgen : ∀ L : Nat, (1 : EReal) ≤ prodRangeR L (fun t => levelBeta (j0 + 1 + t)) := fun L => by
        induction L with
        | zero => exact le_refl 1
        | succ L ihL =>
          unfold prodRangeR
          have h1 := mul_le_mul ihL (levelBeta_ge_one (j0 + 1 + L)) (le_of_lt zero_lt_one) (le_trans (le_of_lt zero_lt_one) ihL)
          rwa [EReal.one_mul] at h1
      exact hgen d
    have hP_nn : 0 ≤ P_prev := le_trans (le_of_lt zero_lt_one) hP_ge1
    have hS_nn : 0 ≤ S_prev := mul_nonneg (ofNat_nonneg 513) (sumRangeR_nonneg fun t _ => hstepErr_nn _)
    have hbase_j : ∀ Z0, ofNat (2 ^ (2 ^ (j - 1))) ≤ Z0 → Z0 ≤ ofNat (2 ^ (2 ^ j)) →
        syrNatDens (BadOrbit (2 ^ u0)) (levelM j) Z0 ≤ levelAlpha j * (P_prev * S_prev) + stepErr j := fun Z0 hlo0 hhi0 =>
      badOrbit_handoff_step herr_bd hj11 (mul_nonneg hP_nn hS_nn) (fun Z1 hlo1 hhi1 => by
        have hjm1 : j - 1 = j0 + d := by dsimp only [j]; omega
        have hjm2 : j - 2 = j0 + d - 1 := by dsimp only [j]; omega
        have hj_eq : j = j0 + d + 1 := by dsimp only [j]; omega
        rw [hjm1]; rw [hjm2] at hlo1; rw [hj_eq] at hhi1
        exact ih Z1 hlo1 hhi1) hlo0 hhi0
    have hα_ge1 : (1 : EReal) ≤ levelAlpha j := levelAlpha_ge_one_spnd j
    have hα_nn : 0 ≤ levelAlpha j := le_trans (le_of_lt zero_lt_one) hα_ge1
    have hZhi_512 : Z ≤ ofNat (2 ^ (2 ^ j + (16 * 32) * 2 ^ (j - 9))) := by
      have hpow : 2 ^ j + (16 * 32) * 2 ^ (j - 9) = 2 ^ (j + 1) := by
        have h1 : (16 * 32) * 2 ^ (j - 9) = 2 ^ j := by
          rw [show (16 * 32 : Nat) = 2 ^ 9 by decide, ← Nat.pow_add, show 9 + (j - 9) = j by omega]
        rw [h1, Nat.pow_succ]; omega
      rwa [hpow]
    have hstep_w := badOrbit_within_level_step hstepErr_nn herr_bd hj11
      (add_nonneg_spnd (mul_nonneg hα_nn (mul_nonneg hP_nn hS_nn)) (hstepErr_nn j))
      hbase_j (16 * 32) (by decide) Z hZlo hZhi_512
    have hpow_a512 : (levelAlpha j) ^ (16 * 32) = alpha512 j := pow_mul_spnd (levelAlpha j) 16 32
    rw [hpow_a512] at hstep_w
    refine le_trans hstep_w ?_
    unfold prodRangeR; rw [sumRangeR_succ]; dsimp only
    have hjt : j0 + 1 + d = j := by dsimp only [j]; omega
    rw [hjt]
    conv => rhs; arg 2; rw [EReal.mul_add]
    have hα513 : alpha512 j * levelAlpha j = levelBeta j := rfl
    have hα512_nn : 0 ≤ alpha512 j := le_trans (le_of_lt zero_lt_one) (alpha512_ge_one j)
    have hα512_le : alpha512 j ≤ levelBeta j := by
      have h1 := mul_le_mul_of_nonneg_left hα_ge1 hα512_nn
      rwa [EReal.mul_one, hα513] at h1
    have h513e : (ofNat 513 : EReal) = 1 + ofNat (16 * 32) := by rw [← ofNat_one, ← ofNat_add]
    have hterm_err : alpha512 j * stepErr j + ofNat (16 * 32) * alpha512 j * stepErr j ≤
        P_prev * levelBeta j * (ofNat 513 * stepErr j) := by
      have h1 : alpha512 j * stepErr j + ofNat (16 * 32) * alpha512 j * stepErr j =
          alpha512 j * (ofNat 513 * stepErr j) := by rw [h513e]; grind
      rw [h1]
      have h2 : alpha512 j ≤ P_prev * levelBeta j := by
        have hm' := mul_le_mul_of_nonneg_right hP_ge1 (le_trans (le_of_lt zero_lt_one) (levelBeta_ge_one j))
        rw [EReal.one_mul] at hm'; exact le_trans hα512_le hm'
      exact mul_le_mul_of_nonneg_right h2 (mul_nonneg (ofNat_nonneg 513) (hstepErr_nn j))
    have hmain : alpha512 j * (levelAlpha j * (P_prev * S_prev)) = P_prev * levelBeta j * S_prev := by
      rw [← EReal.mul_assoc, hα513]; grind
    have hR_rew : P_prev * levelBeta j * (S_prev + ofNat 513 * stepErr j) =
        P_prev * levelBeta j * S_prev + P_prev * levelBeta j * (ofNat 513 * stepErr j) :=
      EReal.mul_add _ _ _
    have hL_rew : alpha512 j * (levelAlpha j * (P_prev * S_prev) + stepErr j) + ofNat (16 * 32) * alpha512 j * stepErr j =
        P_prev * levelBeta j * S_prev + (alpha512 j * stepErr j + ofNat (16 * 32) * alpha512 j * stepErr j) := by
      rw [EReal.mul_add, hmain]; grind
    change alpha512 j * (levelAlpha j * (P_prev * S_prev) + stepErr j) + ofNat (16 * 32) * alpha512 j * stepErr j ≤
      P_prev * levelBeta j * (S_prev + ofNat 513 * stepErr j)
    rw [hL_rew, hR_rew]
    exact EReal.add_le_add (le_refl _) hterm_err

/-- Universal quasi-polynomial natural-density decay for `oddCountPred (BadOrbit (2^u0)) X`! -/
theorem badOrbit_odd_nat_density_quasipoly_pow2 :
    ∃ C c : EReal, 0 < C ∧ 0 < c ∧
      ∀ j0 u0 X : Nat, 10 ≤ j0 → 2 ^ (j0 + 1) + levelM j0 ≤ u0 → 1 ≤ X →
        ofNat (oddCountPred (BadOrbit (2 ^ u0)) X) / ofNat X ≤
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
  let C_step : EReal := ofNat 4 * C_tv + ofNat 91 * eexp (c_q * ofNat 256)
  have hCstep_pos : 0 < C_step := add_pos_spnd (mul_pos (ofNat_pos (by decide)) hCtv_pos)
    (mul_pos (ofNat_pos (by decide)) (eexp_pos _))
  let stepErr : Nat → EReal := fun j => C_step * eexp (-(c_q * ofNat (j * j)))
  have hstepErr_nn : ∀ j, 0 ≤ stepErr j := fun j => mul_nonneg (le_of_lt hCstep_pos) (le_of_lt (eexp_pos _))
  -- Helper: bound `4 * syrFixedTVTrunc M1 mTot R + 91 * (3125/3456)^(n0/3) ≤ stepErr j` whenever `2^(j-7) ≤ M1` and `2^(j-7) ≤ n0` (`j ≥ 11`)!
  have herr_bd : ∀ j M1 mTot R n0 : Nat, 11 ≤ j → 2 ^ (j - 7) ≤ M1 → M1 ≤ mTot → 2 ^ (j - 7) ≤ n0 →
      ofNat 4 * syrFixedTVTrunc M1 mTot R + ofNat 91 * (ofNat 3125 / ofNat 3456) ^ (n0 / 3) ≤ stepErr j := by
    intro j M1 mTot R n0 hj hM1_ge hMm hn0_ge
    have hM1_2 : 2 ≤ M1 := Nat.le_trans (by decide : 2 ≤ 2 ^ 4)
      (Nat.le_trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 4 ≤ j - 7)) hM1_ge)
    -- Term 1: TV bound!
    have hT1 : ofNat 4 * syrFixedTVTrunc M1 mTot R ≤ ofNat 4 * C_tv * eexp (-(c_q * ofNat (j * j))) := by
      have h1 := htv_qp M1 mTot R hM1_2 hMm
      -- Show `c_q * j^2 ≤ c_tv * (ln M1)^2`: since `M1 ≥ 2^(j-7)`, `ln M1 ≥ (j-7)/2 ≥ j/6`!
      have hlnM1 : ofNat j * inv (ofNat 6) ≤ eln (ofNat M1) := by
        have h2p : (0 : EReal) < ofNat 2 := ofNat_pos (by decide)
        have h2pow : (ofNat (2 ^ (j - 7)) : EReal) = (ofNat 2) ^ (j - 7) := ofNat_pow_spnd 2 (j - 7)
        have hln1 : eln (ofNat (2 ^ (j - 7))) ≤ eln (ofNat M1) :=
          eln_mono (ofNat_pos (pow2_pos_spnd _)) (ofNat_le_iff.mpr hM1_ge)
        rw [h2pow, eln_pow h2p (j - 7)] at hln1
        have hln2 : ofNat (j - 7) * ((1 : EReal) / ofNat 2) ≤ ofNat (j - 7) * eln (ofNat 2) :=
          mul_le_mul_of_nonneg_left eln2_ge_half_spnd (ofNat_nonneg _)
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
            rw [div_eq_mul_inv]; rw [h6e] at hc6 ⊢; grind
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
          rw [ofNat_mul]; rw [h36e] at hc36 ⊢; grind
        rw [h36] at hsq1
        have h2 := mul_le_mul_of_nonneg_left hsq1 (le_of_lt hctv_pos)
        have h3 := mul_le_mul_of_nonneg_right hcq_le_tv (ofNat_nonneg (j * j))
        rw [div_eq_mul_inv] at h3
        have hassoc : c_tv * (ofNat (j * j) * inv (ofNat 36)) = c_tv * inv (ofNat 36) * ofNat (j * j) := by grind
        have hassoc2 : c_tv * (eln (ofNat M1) * eln (ofNat M1)) = c_tv * eln (ofNat M1) * eln (ofNat M1) := by grind
        rw [hassoc, hassoc2] at h2
        exact le_trans h3 h2
      have hexp : eexp (-(c_tv * eln (ofNat M1) * eln (ofNat M1))) ≤ eexp (-(c_q * ofNat (j * j))) :=
        eexp_mono (by grind)
      have hcomb := le_trans h1 (mul_le_mul_of_nonneg_left hexp (le_of_lt hCtv_pos))
      have h4 := mul_le_mul_of_nonneg_left hcomb (ofNat_nonneg 4)
      rwa [← EReal.mul_assoc] at h4
    -- Term 2: Exponential tail bound!
    have hT2 : ofNat 91 * (ofNat 3125 / ofNat 3456) ^ (n0 / 3) ≤
        ofNat 91 * eexp (c_q * ofNat 256) * eexp (-(c_q * ofNat (j * j))) := by
      rw [EReal.mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (ofNat_nonneg 91)
      by_cases hj16 : 16 ≤ j
      · have h1 := ratio_3125_3456_le_inv_pow2 n0
        have hge_sq : j * j ≤ n0 := Nat.le_trans (pow2_ge_sq_of_ge16 j hj16) hn0_ge
        have h24 : j * j / 24 ≤ n0 / 24 := Nat.div_le_div_right hge_sq
        have h2 : inv (ofNat (2 ^ (n0 / 24))) ≤ inv (ofNat (2 ^ (j * j / 24))) :=
          inv_le_inv (ofNat_pos (pow2_pos_spnd _)) (ofNat_le_iff.mpr (Nat.pow_le_pow_right (by decide : 1 ≤ 2) h24))
        -- Show `eexp (c_q * j^2) ≤ ofNat (2 ^ (j^2 / 24))`!
        have he_le : eexp (c_q * ofNat (j * j)) ≤ ofNat (2 ^ (j * j / 24)) := by
          have h2p : (0 : EReal) < ofNat 2 := ofNat_pos (by decide)
          have hln_pow : eln (ofNat (2 ^ (j * j / 24))) = ofNat (j * j / 24) * eln (ofNat 2) := by
            rw [ofNat_pow_spnd, eln_pow h2p]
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
                rw [div_eq_mul_inv]; rw [h64e] at hc64 ⊢; grind
              rw [EReal.mul_comm (inv (ofNat 64))]
              rwa [hR2] at hm
            have hc := mul_le_mul_of_nonneg_left eln2_ge_half_spnd (ofNat_nonneg (j * j / 24))
            exact le_trans ha (le_trans hb hc)
          have hm := eexp_mono hln_ge
          rwa [eexp_eln (ofNat_pos (pow2_pos_spnd _))] at hm
        have hinv_e : inv (ofNat (2 ^ (j * j / 24))) ≤ eexp (-(c_q * ofNat (j * j))) := by
          have h1' := inv_le_inv (eexp_pos _) he_le
          have hinv_exp : inv (eexp (c_q * ofNat (j * j))) = eexp (-(c_q * ofNat (j * j))) := by
            have hmul : eexp (c_q * ofNat (j * j)) * eexp (-(c_q * ofNat (j * j))) = 1 := by
              rw [← eexp_add]; have : c_q * ofNat (j * j) + -(c_q * ofNat (j * j)) = 0 := by grind
              rw [this, eexp_zero]
            have hc := mul_inv_cancel (ne_of_lt (eexp_pos (c_q * ofNat (j * j)))).symm
            have h2' := congrArg (· * inv (eexp (c_q * ofNat (j * j)))) hmul
            grind
          rwa [hinv_exp] at h1'
        have hge1 : (1 : EReal) ≤ eexp (c_q * ofNat 256) := by
          rw [← eexp_zero]; exact eexp_mono (mul_nonneg (le_of_lt hcq_pos) (ofNat_nonneg 256))
        have h3 := mul_le_mul_of_nonneg_right hge1 (le_of_lt (eexp_pos (-(c_q * ofNat (j * j)))))
        rw [EReal.one_mul] at h3
        exact le_trans h1 (le_trans h2 (le_trans hinv_e h3))
      · -- `11 ≤ j < 16`: `j * j ≤ 256`, so `ratio^(n0/3) ≤ 1 ≤ eexp(c_q * 256) * eexp(-c_q * j^2)`!
        have hr_le1 : (ofNat 3125 / ofNat 3456) ^ (n0 / 3) ≤ 1 := by
          have h1 : ofNat 3125 / ofNat 3456 ≤ 1 := by
            rw [div_le_iff (ofNat_pos (by decide : 0 < 3456)), EReal.one_mul]; exact ofNat_le_iff.mpr (by decide)
          have h2 := pow_mono_spnd (div_nonneg (ofNat_nonneg 3125) (ofNat_nonneg 3456)) h1 (n0 / 3)
          rwa [one_pow_spnd] at h2
        refine le_trans hr_le1 ?_
        rw [← eexp_add, ← eexp_zero]
        apply eexp_mono
        have hj256 : j * j ≤ 256 := by
          have : j ≤ 15 := by omega
          exact Nat.le_trans (Nat.mul_le_mul this this) (by decide)
        have hmul := mul_le_mul_of_nonneg_left (ofNat_le_iff.mpr hj256) (le_of_lt hcq_pos)
        grind
    have hsum := EReal.add_le_add hT1 hT2
    dsimp only [stepErr, C_step]
    rwa [← EReal.add_mul] at hsum
  -- Universal geometric bound on `∑_{t < d} stepErr (j0 + 1 + t) ≤ C_sum * eexp (-(c_q * j0^2))`!
  let q_geo : EReal := eexp (-(ofNat 20 * c_q))
  have hq_pos : 0 < q_geo := eexp_pos _
  have hq_lt1 : q_geo < 1 := by
    have h1 : 0 < ofNat 20 * c_q := mul_pos (ofNat_pos (by decide)) hcq_pos
    have h2 : (1 : EReal) < eexp (ofNat 20 * c_q) :=
      lt_of_lt_of_le (by grind : (1 : EReal) < 1 + ofNat 20 * c_q) (one_add_le_eexp_spnd _)
    have hprod : q_geo * eexp (ofNat 20 * c_q) = 1 := by
      dsimp only [q_geo]; rw [← eexp_add]; have : -(ofNat 20 * c_q) + ofNat 20 * c_q = 0 := by grind
      rw [this, eexp_zero]
    exact Classical.byContradiction fun hge => by
      have hq1 : 1 ≤ q_geo := EReal.not_lt.mp hge
      have h4 := mul_le_mul_of_nonneg_right hq1 (le_of_lt (eexp_pos (ofNat 20 * c_q)))
      rw [EReal.one_mul, hprod] at h4
      exact EReal.not_le.mpr h2 h4
  let C_sum : EReal := C_step * inv (1 - q_geo)
  have hCsum_pos : 0 < C_sum := mul_pos hCstep_pos (inv_pos (by grind : 0 < 1 - q_geo))
  have hsum_err_le : ∀ j0 d : Nat, 10 ≤ j0 →
      sumRangeR d (fun t => stepErr (j0 + 1 + t)) ≤ C_sum * eexp (-(c_q * ofNat (j0 * j0))) := by
    intro j0 d hj0
    have hpt : ∀ t, t < d → stepErr (j0 + 1 + t) ≤ (C_step * eexp (-(c_q * ofNat (j0 * j0)))) * q_geo ^ t := fun t _ => by
      dsimp only [stepErr, q_geo]
      rw [eexp_pow_nat_spnd, EReal.mul_assoc, ← eexp_add]
      apply mul_le_mul_of_nonneg_left _ (le_of_lt hCstep_pos)
      apply eexp_mono
      have hsq : j0 * j0 + 20 * t ≤ (j0 + 1 + t) * (j0 + 1 + t) := by
        have h1 : 20 * t ≤ 2 * j0 * t := Nat.mul_le_mul_right t (by omega)
        have h2 : (j0 + 1 + t) * (j0 + 1 + t) = j0 * j0 + 2 * j0 * (1 + t) + (1 + t) * (1 + t) := by grind
        have h3 : 2 * j0 * t ≤ 2 * j0 * (1 + t) := Nat.mul_le_mul_left (2 * j0) (by omega)
        omega
      have hR := mul_le_mul_of_nonneg_left (ofNat_le_iff.mpr hsq) (le_of_lt hcq_pos)
      rw [ofNat_add, ofNat_mul 20 t] at hR; grind
    refine le_trans (sumRangeR_le hpt) ?_
    rw [sumRangeR_mul_left]
    have hgeo : sumRangeR d (fun t => q_geo ^ t) ≤ inv (1 - q_geo) := by
      have h1q_pos : 0 < 1 - q_geo := by grind
      have hc := mul_inv_cancel (ne_of_lt h1q_pos).symm
      have htele : ∀ L : Nat, (1 - q_geo) * sumRangeR L (fun t => q_geo ^ t) = 1 - q_geo ^ L := fun L => by
        induction L with
        | zero => rw [sumRangeR_zero, EReal.mul_zero]; change 0 = 1 - (1 : EReal); grind
        | succ k ihk =>
          rw [sumRangeR_succ, EReal.mul_add, ihk]
          change 1 - q_geo ^ k + (1 - q_geo) * q_geo ^ k = 1 - q_geo ^ k * q_geo; grind
      have h1 : (1 - q_geo) * sumRangeR d (fun t => q_geo ^ t) ≤ 1 := by
        rw [htele d]; have hnn := pow_nonneg_spnd (le_of_lt hq_pos) d; grind
      have hm := mul_le_mul_of_nonneg_right h1 (inv_nonneg (le_of_lt h1q_pos))
      grind
    have hm := mul_le_mul_of_nonneg_left hgeo (mul_nonneg (le_of_lt hCstep_pos) (le_of_lt (eexp_pos (-(c_q * ofNat (j0 * j0))))))
    dsimp only [C_sum]; grind
  -- Assemble the FINAL TOP STEP (`M = 0 → M1 = levelM j_top`)!
  let C_odd : EReal := ofNat 2 * (ofNat 2 * (ofNat 513 * C_sum)) + C_step
  have hCodd_pos : 0 < C_odd := add_pos_spnd
    (mul_pos (ofNat_pos (by decide)) (mul_pos (ofNat_pos (by decide)) (mul_pos (ofNat_pos (by decide)) hCsum_pos)))
    hCstep_pos
  refine ⟨C_odd, c_q, hCodd_pos, hcq_pos, fun j0 u0 X hj0 hu0 hX => ?_⟩
  rw [← syrNatDens_zero (BadOrbit (2 ^ u0)) hX]
  by_cases hX_small : X < 2 ^ (2 ^ (j0 + 1))
  · -- Every `n ≤ X` satisfies `n < 2^u0`, so `BadOrbit (2^u0) n` is FALSE!
    have hX_lt_u0 : X < 2 ^ u0 := Nat.lt_of_lt_of_le hX_small
      (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 2 ^ (j0 + 1) ≤ u0))
    have hzero : oddCountPred (BadOrbit (2 ^ u0)) X = 0 := by
      have hgen : ∀ N, N < 2 ^ u0 → oddCountPred (BadOrbit (2 ^ u0)) N = 0 := fun N => by
        induction N with
        | zero => intro _; rfl
        | succ N ihN =>
          intro hlt; unfold oddCountPred; simp only [countPred]
          have hnot : ¬ ((N + 1) % 2 = 1 ∧ BadOrbit (2 ^ u0) (N + 1)) := fun hc => by
            have h0 := hc.2 0; simp only [iter] at h0; omega
          rw [ite_eq_right hnot, Nat.add_zero]; exact ihN (by omega)
      exact hgen X hX_lt_u0
    rw [syrNatDens_zero (BadOrbit (2 ^ u0)) hX, hzero, ofNat_zero, div_eq_mul_inv, EReal.zero_mul]
    exact mul_nonneg (le_of_lt hCodd_pos) (le_of_lt (eexp_pos _))
  · -- `2^(2^(j0 + 1)) ≤ X`: pick `j_top = bitLenNat (bitLenNat X - 1) - 1 ≥ j0 + 1`!
    have hX_big : 2 ^ (2 ^ (j0 + 1)) ≤ X := by omega
    let bX := bitLenNat X - 1
    have hbX_ge : 2 ^ (j0 + 1) ≤ bX := by
      have h1 := bitLenNat_mono hX_big
      rw [bitLenNat_pow2 (2 ^ (j0 + 1))] at h1
      dsimp only [bX]; omega
    have hbX_pos : 1 ≤ bX := Nat.le_trans (pow2_pos_spnd _) hbX_ge
    let j_top := bitLenNat bX - 1
    have hjtop_ge : j0 + 1 ≤ j_top := by
      have h1 := bitLenNat_mono hbX_ge
      rw [bitLenNat_pow2 (j0 + 1)] at h1
      dsimp only [j_top]; omega
    have hjtop_11 : 11 ≤ j_top := by omega
    have hX_lo : 2 ^ (2 ^ j_top) ≤ X := by
      have h1 : 2 ^ j_top ≤ bX := pow2_bitLenNat_sub_one_le hbX_pos
      exact Nat.le_trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2) h1) (pow2_bitLenNat_sub_one_le hX)
    have hX_hi : X ≤ 2 ^ (2 ^ (j_top + 1)) := by
      have h1 : bX + 1 ≤ 2 ^ (j_top + 1) := by
        have hlt : bX < 2 ^ bitLenNat bX := lt_pow2_bitLenNat bX
        have hbl : bitLenNat bX = j_top + 1 := by
          have := bitLenNat_mono hbX_pos
          have hb1 : bitLenNat 1 = 1 := by rw [show (1 : Nat) = 2 ^ 0 by decide, bitLenNat_pow2]
          dsimp only [j_top]; omega
        rw [hbl] at hlt; omega
      have hX_lt : X < 2 ^ (bX + 1) := by
        have hlt := lt_pow2_bitLenNat X
        have hbl : bitLenNat X = bX + 1 := by
          have := bitLenNat_mono hX
          have hb1 : bitLenNat 1 = 1 := by rw [show (1 : Nat) = 2 ^ 0 by decide, bitLenNat_pow2]
          dsimp only [bX]; omega
        rwa [hbl] at hlt
      exact Nat.le_trans (Nat.le_of_lt hX_lt) (Nat.pow_le_pow_right (by decide : 1 ≤ 2) h1)
    -- Apply ONE top step: `M = 0`, `m = levelm j_top = 2^(j_top - 4)`, `M1 = levelM j_top = 2^(j_top - 6)`!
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
    have hX_8 : ofNat (2 ^ (8 * (0 + m_top))) ≤ ofNat X :=
      ofNat_le_iff.mpr (Nat.le_trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)) hX_lo)
    have hcon := syrNatDens_step_contraction (badOrbit_S_inv_spnd (2 ^ u0))
      (M := 0) (m := m_top) (M1 := M1_top) (by omega) (by omega) (by omega) (by omega) (by omega)
      hΦtop_nn hX_8 (fun s hs_lo hs_hi => by
        have hk_eq : 0 + m_top - M1_top = 3 * M1_top := by omega
        rw [hk_eq] at hs_lo hs_hi ⊢
        have hlo_Z2 : ofNat (2 ^ (2 ^ (j_top - 1))) ≤
            ofNat (3 ^ (3 * M1_top)) * ((1 + inv (ofNat (2 ^ m_top))) * ofNat X) * inv (ofNat (2 ^ s)) := by
          have hlo1 := good_band_scale_lower (k := 3 * M1_top) (m := m_top) (s := s) hs_hi
          have h1 := mul_le_mul_of_nonneg_left hlo1 (ofNat_nonneg X)
          have hrew : ofNat X * (ofNat (3 ^ (3 * M1_top)) * (1 + inv (ofNat (2 ^ m_top))) * inv (ofNat (2 ^ s))) =
              ofNat (3 ^ (3 * M1_top)) * ((1 + inv (ofNat (2 ^ m_top))) * ofNat X) * inv (ofNat (2 ^ s)) := by grind
          rw [hrew] at h1
          refine le_trans ?_ h1
          have h2kp : (0 : EReal) < ofNat (2 ^ (3 * M1_top)) := ofNat_pos (pow2_pos_spnd _)
          have hc2k := mul_inv_cancel (ne_of_lt h2kp).symm
          have hpow : 2 ^ (2 ^ (j_top - 1)) * 2 ^ (3 * M1_top) ≤ 2 ^ (2 ^ j_top) := by
            rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
          have h2 := mul_le_mul_of_nonneg_right (ofNat_le_iff.mpr (Nat.le_trans hpow hX_lo)) (inv_nonneg (le_of_lt h2kp))
          rw [ofNat_mul] at h2
          have hL : ofNat (2 ^ (2 ^ (j_top - 1))) * ofNat (2 ^ (3 * M1_top)) * inv (ofNat (2 ^ (3 * M1_top))) =
              ofNat (2 ^ (2 ^ (j_top - 1))) := by rw [EReal.mul_assoc, hc2k, EReal.mul_one]
          rw [hL] at h2; exact h2
        have hhi_Z2 : ofNat (3 ^ (3 * M1_top)) * ((1 + inv (ofNat (2 ^ m_top))) * ofNat X) * inv (ofNat (2 ^ s)) ≤
            ofNat (2 ^ (2 ^ (j_top + 1))) := by
          have hup1 := good_band_scale_upper (k := 3 * M1_top) (m := m_top) (s := s) (by omega) (by omega) hs_lo
          have h1 := mul_le_mul_of_nonneg_left hup1 (ofNat_nonneg X)
          have hrew : ofNat X * (ofNat (3 ^ (3 * M1_top)) * (1 + inv (ofNat (2 ^ m_top))) * inv (ofNat (2 ^ s))) =
              ofNat (3 ^ (3 * M1_top)) * ((1 + inv (ofNat (2 ^ m_top))) * ofNat X) * inv (ofNat (2 ^ s)) := by grind
          rw [hrew] at h1
          have hinv1 : inv (ofNat (2 ^ (3 * M1_top / 32))) ≤ 1 := by
            have h := inv_le_inv zero_lt_one (by rw [← ofNat_one]; exact ofNat_le_iff.mpr (pow2_pos_spnd (3 * M1_top / 32)))
            have hi1 : inv (1 : EReal) = 1 := by have := mul_inv_cancel (ne_of_lt zero_lt_one).symm; rwa [EReal.one_mul] at this
            rwa [hi1] at h
          have h2 := mul_le_mul_of_nonneg_left hinv1 (ofNat_nonneg X); rw [EReal.mul_one] at h2
          exact le_trans h1 (le_trans h2 (ofNat_le_iff.mpr hX_hi))
        have hlev := badOrbit_level_ind hstepErr_nn herr_bd hj0 hu0 d_top _
          (by rw [← hjtop_eq]; exact hlo_Z2) (by rw [← hjtop_eq]; exact hhi_Z2)
        rw [← hjtop_eq] at hlev
        refine le_trans hlev ?_
        have hp2 := prodRangeR_levelBeta_le_two hj0 d_top
        have hse := hsum_err_le j0 d_top hj0
        have h1 := mul_le_mul hp2 (mul_le_mul_of_nonneg_left hse (ofNat_nonneg 513))
          (mul_nonneg (ofNat_nonneg 513) (sumRangeR_nonneg fun _ _ => hstepErr_nn _)) (ofNat_nonneg 2)
        dsimp only [Φ_top]; grind)
    -- Bound the top step's multiplicative factor `≤ 2` and error `≤ stepErr j_top ≤ stepErr j0`!
    have h1m_le2 : 1 + inv (ofNat (2 ^ m_top)) ≤ ofNat 2 := by
      have hi : inv (ofNat (2 ^ m_top)) ≤ 1 := by
        have h1 := inv_le_inv zero_lt_one (by rw [← ofNat_one]; exact ofNat_le_iff.mpr (pow2_pos_spnd m_top))
        have hi1 : inv (1 : EReal) = 1 := by have := mul_inv_cancel (ne_of_lt zero_lt_one).symm; rwa [EReal.one_mul] at this
        rwa [hi1] at h1
      have h2e : (ofNat 2 : EReal) = 1 + 1 := by rw [← ofNat_one, ← ofNat_add]
      rw [h2e]; grind
    have herr_top : ofNat 4 * syrFixedTVTrunc M1_top (0 + m_top) (5 * (0 + m_top) / 2 + 1) +
          (if 1 ≤ 0 then ofNat 18 * (ofNat 3125 / ofNat 3456) ^ (0 / 3) + (ofNat 256 / ofNat 729) ^ 0 else 0) +
          ofNat 18 * (ofNat 3125 / ofNat 3456) ^ (m_top / 3) +
          ofNat 54 * (ofNat 3125 / ofNat 3456) ^ ((0 + m_top - M1_top) / 3) ≤
        C_step * eexp (-(c_q * ofNat (j0 * j0))) := by
      rw [ite_eq_right (by decide), EReal.add_zero]
      have hr_nn : (0 : EReal) ≤ ofNat 3125 / ofNat 3456 := div_nonneg (ofNat_nonneg 3125) (ofNat_nonneg 3456)
      have hr_le1 : ofNat 3125 / ofNat 3456 ≤ 1 := by
        rw [div_le_iff (ofNat_pos (by decide : 0 < 3456)), EReal.one_mul]; exact ofNat_le_iff.mpr (by decide)
      have hmono_r : ∀ a b, a ≤ b → (ofNat 3125 / ofNat 3456) ^ (b / 3) ≤ (ofNat 3125 / ofNat 3456) ^ (a / 3) := fun a b hab => by
        have hdiv : a / 3 ≤ b / 3 := Nat.div_le_div_right hab
        rw [show b / 3 = a / 3 + (b / 3 - a / 3) by omega, pow_add_spnd]
        have hle := pow_mono_spnd hr_nn hr_le1 (b / 3 - a / 3); rw [one_pow_spnd] at hle
        have hm' := mul_le_mul_of_nonneg_left hle (pow_nonneg_spnd hr_nn (a / 3))
        rwa [EReal.mul_one] at hm'
      have hm1 := hmono_r M1_top m_top (by omega)
      have hk1 := hmono_r M1_top (0 + m_top - M1_top) (by omega)
      have h72 : ofNat 18 * (ofNat 3125 / ofNat 3456) ^ (m_top / 3) +
            ofNat 54 * (ofNat 3125 / ofNat 3456) ^ ((0 + m_top - M1_top) / 3) ≤
          ofNat 91 * (ofNat 3125 / ofNat 3456) ^ (M1_top / 3) := by
        have ha := mul_le_mul_of_nonneg_left hm1 (ofNat_nonneg 18)
        have hb := mul_le_mul_of_nonneg_left hk1 (ofNat_nonneg 54)
        have h91_ge : (ofNat 18 : EReal) + ofNat 54 ≤ ofNat 91 := by rw [← ofNat_add]; exact ofNat_le_iff.mpr (by decide)
        have hc := mul_le_mul_of_nonneg_right h91_ge (pow_nonneg_spnd hr_nn (M1_top / 3))
        grind
      have hM1_ge : 2 ^ (j_top - 7) ≤ M1_top := by
        dsimp only [M1_top, levelM]; exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
      have hst := herr_bd j_top M1_top (0 + m_top) (5 * (0 + m_top) / 2 + 1) M1_top hjtop_11 hM1_ge (by omega) hM1_ge
      have hmono_j : stepErr j_top ≤ C_step * eexp (-(c_q * ofNat (j0 * j0))) := by
        dsimp only [stepErr]
        apply mul_le_mul_of_nonneg_left _ (le_of_lt hCstep_pos)
        apply eexp_mono
        have hsq : j0 * j0 ≤ j_top * j_top := Nat.mul_le_mul (by omega) (by omega)
        have hm' := mul_le_mul_of_nonneg_left (ofNat_le_iff.mpr hsq) (le_of_lt hcq_pos)
        grind
      grind
    have h1 := mul_le_mul_of_nonneg_right h1m_le2 hΦtop_nn
    dsimp only [C_odd, Φ_top] at *
    grind

/-! ### Part 4: Headline Unconditional Quasi-Polynomial & All-`A` Super-Polynomial Natural-Density Theorems -/

private theorem countPred_even_odd_expand_spnd {P : Nat → Prop} (h2 : ∀ n, 1 ≤ n → (P (2 * n) ↔ P n)) :
    ∀ V X : Nat, countPred P X = countPred P (X / 2 ^ V) + sumRange V (fun v => oddCountPred P (X / 2 ^ v)) := by
  intro V
  induction V with
  | zero => intro X; rw [Nat.pow_zero, Nat.div_one, sumRange, Nat.add_zero]
  | succ V ih =>
    intro X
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
          · rw [ite_eq_left hp, ite_eq_left ⟨hodd, hp⟩]; omega
          · rw [ite_eq_right hp, ite_eq_right (fun hc => hp hc.2)]; omega
        · have heven : Y + 1 = 2 * ((Y + 1) / 2) := by omega
          have hdiv : (Y + 1) / 2 = Y / 2 + 1 := by omega
          have hpos : 1 ≤ (Y + 1) / 2 := by omega
          rw [hdiv]; simp only [countPred]
          have hodd_false : ¬ ((Y + 1) % 2 = 1 ∧ P (Y + 1)) := fun hc => hodd hc.1
          rw [ite_eq_right hodd_false, Nat.add_zero]
          have hiff : P (Y + 1) ↔ P (Y / 2 + 1) := by
            rw [← hdiv]; conv => lhs; rw [heven]
            exact h2 ((Y + 1) / 2) hpos
          by_cases hp : P (Y / 2 + 1)
          · rw [ite_eq_left (hiff.mpr hp), ite_eq_left hp]; omega
          · rw [ite_eq_right (fun hc => hp (hiff.mp hc)), ite_eq_right hp]; omega
    rw [ih X, sumRange, hstep (X / 2 ^ V)]
    have hdiv_pow : X / 2 ^ V / 2 = X / 2 ^ (V + 1) := by rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]
    rw [hdiv_pow]; omega

private theorem sumRange_div_pow2_le_two_spnd (V X : Nat) :
    sumRange V (fun v => X / 2 ^ v) ≤ 2 * X := by
  induction V generalizing X with
  | zero => simp [sumRange]
  | succ V ih =>
    have hshift : sumRange (V + 1) (fun v => X / 2 ^ v) = X + sumRange V (fun v => (X / 2) / 2 ^ v) := by
      rw [show V + 1 = 1 + V by omega, sumRange_append_spnd, sumRange, sumRange, Nat.zero_add,
          Nat.pow_zero, Nat.div_one]
      congr 1
      apply sumRange_congr_spnd; intro v _
      rw [Nat.div_div_eq_div_mul, show 2 * 2 ^ v = 2 ^ (1 + v) by rw [Nat.add_comm, Nat.pow_succ, Nat.mul_comm]]
    rw [hshift]; have h1 := ih (X / 2); omega

private theorem countPred_le_self_spnd (P : Nat → Prop) (X : Nat) : countPred P X ≤ X := by
  induction X with | zero => exact Nat.le_refl 0 | succ X ih => simp only [countPred]; split <;> omega

private theorem countPred_mono_pred_spnd {P Q : Nat → Prop} (h : ∀ n, 1 ≤ n → P n → Q n) (X : Nat) :
    countPred P X ≤ countPred Q X := by
  induction X with
  | zero => exact Nat.le_refl 0
  | succ X ih =>
    simp only [countPred]
    by_cases hp : P (X + 1)
    · rw [ite_eq_left hp, ite_eq_left (h (X + 1) (by omega) hp)]; omega
    · rw [ite_eq_right hp]; split <;> omega

private theorem countPred_split_cut_spnd (P : Nat → Prop) {Y X : Nat} (hYX : Y ≤ X)
    {Q : Nat → Prop} (hPQ : ∀ n, Y < n → n ≤ X → P n → Q n) :
    countPred P X ≤ Y + countPred Q X := by
  induction X with
  | zero =>
    have hY0 : Y = 0 := by omega
    subst hY0; exact Nat.le_refl 0
  | succ X ih =>
    by_cases hle : X + 1 ≤ Y
    · exact Nat.le_trans (countPred_le_self_spnd P (X + 1)) (by omega)
    · have hih := ih (by omega) (fun n h1 h2 hp => hPQ n h1 (by omega) hp)
      simp only [countPred]
      by_cases hp : P (X + 1)
      · rw [ite_eq_left hp, ite_eq_left (hPQ (X + 1) (by omega) (Nat.le_refl _) hp)]; omega
      · rw [ite_eq_right hp]; split <;> omega

/-- **HEADLINE THEOREM 1 — UNCONDITIONAL QUASI-POLYNOMIAL NATURAL-DENSITY DECAY FOR `BadOrbit B`
    (`collatz_badOrbit_nat_density_quasipoly_unconditional`)**:
    There exist universal constants `C, c > 0` such that for **EVERY** `B ≥ 4` and **EVERY** `X ≥ 1`:
      `countPred (BadOrbit B) X / X ≤ C * exp(-c * (ln (bitLenNat B))^2)`!
    (Strictly beats Terence Tao's 2019 logarithmic-density rate `O((log B)^{-c})` AND every
    polynomial rate `(log B)^{-A}` in full asymptotic natural density!) -/
theorem collatz_badOrbit_nat_density_quasipoly_unconditional :
    ∃ C c : EReal, 0 < C ∧ 0 < c ∧
      ∀ B X : Nat, 4 ≤ B → 1 ≤ X →
        ofNat (countPred (BadOrbit B) X) / ofNat X ≤
          C * eexp (-(c * eln (ofNat (bitLenNat B)) * eln (ofNat (bitLenNat B)))) := by
  obtain ⟨C_odd, c_q, hCodd_pos, hcq_pos, hodd_qp⟩ := badOrbit_odd_nat_density_quasipoly_pow2
  let c : EReal := c_q / ofNat 16
  have hc_pos : 0 < c := div_pos hcq_pos (ofNat_pos (by decide : 0 < 16))
  let C_small : EReal := eexp (c * eln (ofNat (2 ^ 13)) * eln (ofNat (2 ^ 13)))
  let C : EReal := ofNat 2 * C_odd + C_small
  have hC_pos : 0 < C := add_pos_spnd (mul_pos (ofNat_pos (by decide)) hCodd_pos) (eexp_pos _)
  refine ⟨C, c, hC_pos, hc_pos, fun B X hB hX => ?_⟩
  by_cases hsmall : bitLenNat B < 2 ^ 13
  · -- Small `B` (`bitLenNat B < 2^13`): `countPred / X ≤ 1 ≤ C_small * exp(-c (ln (bitLenNat B))^2)`!
    have h1 : ofNat (countPred (BadOrbit B) X) / ofNat X ≤ 1 := by
      rw [div_le_iff (ofNat_pos (by omega : 0 < X)), EReal.one_mul]
      exact ofNat_le_iff.mpr (countPred_le_self_spnd _ X)
    have hln_mono : eln (ofNat (bitLenNat B)) ≤ eln (ofNat (2 ^ 13)) :=
      eln_mono (ofNat_pos (bitLenNat_pos_spnd (by omega : 1 ≤ B)))
        (ofNat_le_iff.mpr (Nat.le_of_lt hsmall))
    have hln_nn : 0 ≤ eln (ofNat (bitLenNat B)) := by
      have hbl1 : 1 ≤ bitLenNat B := bitLenNat_pos_spnd (by omega)
      have := eln_mono zero_lt_one (ofNat_le_iff.mpr hbl1); rwa [eln_one] at this
    have hsq := mul_le_mul_of_nonneg_left (mul_le_mul hln_mono hln_mono hln_nn (le_trans hln_nn hln_mono)) (le_of_lt hc_pos)
    have h2 : 1 ≤ C_small * eexp (-(c * eln (ofNat (bitLenNat B)) * eln (ofNat (bitLenNat B)))) := by
      dsimp only [C_small]; rw [← eexp_add, ← eexp_zero]; apply eexp_mono; grind
    have hCge : C_small ≤ C := by
      dsimp only [C]; have hnn := mul_nonneg (ofNat_nonneg 2) (le_of_lt hCodd_pos); grind
    exact le_trans h1 (le_trans h2 (mul_le_mul_of_nonneg_right hCge (le_of_lt (eexp_pos _))))
  · -- Large `B` (`2^13 ≤ bitLenNat B`): set `u0 = bitLenNat B - 1 ≥ 2^12` and `j0 = bitLenNat u0 - 3 ≥ 10`!
    have hbig : 2 ^ 13 ≤ bitLenNat B := by omega
    let u0 := bitLenNat B - 1
    have hu0_ge : 2 ^ 12 ≤ u0 := by
      have : 2 ^ 13 = 2 * 2 ^ 12 := by rw [Nat.pow_succ, Nat.mul_comm]
      dsimp only [u0]; omega
    have hu0_pos : 1 ≤ u0 := Nat.le_trans (pow2_pos_spnd 12) hu0_ge
    have hblu0 : 13 ≤ bitLenNat u0 := by
      have h1 := bitLenNat_mono hu0_ge; rwa [bitLenNat_pow2 12] at h1
    let j0 := bitLenNat u0 - 3
    have hj0_10 : 10 ≤ j0 := by dsimp only [j0]; omega
    -- Check `2^(j0 + 1) + levelM j0 ≤ u0`: `2^(j0 + 1) = 2^(bitLenNat u0 - 2) ≤ u0 / 2` and `levelM j0 ≤ 2^(j0 + 1)`!
    have hu0_cond : 2 ^ (j0 + 1) + levelM j0 ≤ u0 := by
      have h1 : 2 ^ (bitLenNat u0 - 1) ≤ u0 := pow2_bitLenNat_sub_one_le hu0_pos
      have h2 : 2 ^ (bitLenNat u0 - 1) = 2 * 2 ^ (j0 + 1) := by
        rw [show bitLenNat u0 - 1 = (j0 + 1) + 1 by dsimp only [j0]; omega, Nat.pow_succ, Nat.mul_comm]
      have h3 : levelM j0 ≤ 2 ^ (j0 + 1) := by
        dsimp only [levelM]; exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
      omega
    -- Check `2^u0 ≤ B`, hence `BadOrbit B n → BadOrbit (2^u0) n`!
    have h2u0_le_B : 2 ^ u0 ≤ B := pow2_bitLenNat_sub_one_le (by omega)
    -- Lift `hodd_qp` from `oddCountPred` to `countPred` via `countPred_even_odd_expand_spnd` at `V = bitLenNat X`!
    have hodd_all : ∀ Y : Nat, ofNat (oddCountPred (BadOrbit (2 ^ u0)) Y) ≤
        (C_odd * eexp (-(c_q * ofNat (j0 * j0)))) * ofNat Y := fun Y => by
      cases Y with
      | zero =>
        change ofNat 0 ≤ _; rw [ofNat_zero]
        exact mul_nonneg (mul_nonneg (le_of_lt hCodd_pos) (le_of_lt (eexp_pos _))) (ofNat_nonneg 0)
      | succ Y' =>
        have h1 := hodd_qp j0 u0 (Y' + 1) hj0_10 hu0_cond (by omega)
        rwa [div_le_iff (ofNat_pos (by omega : 0 < Y' + 1))] at h1
    let V := bitLenNat X
    have hdivV : X / 2 ^ V = 0 := Nat.div_eq_of_lt (lt_pow2_bitLenNat X)
    have hcnt_mono : countPred (BadOrbit B) X ≤ countPred (BadOrbit (2 ^ u0)) X :=
      countPred_mono_pred_spnd (fun n _ h k => Nat.le_trans h2u0_le_B (h k)) X
    have hcnt_R : ofNat (countPred (BadOrbit B) X) ≤
        (ofNat 2 * C_odd * eexp (-(c_q * ofNat (j0 * j0)))) * ofNat X := by
      have h1 : ofNat (countPred (BadOrbit B) X) ≤ ofNat (countPred (BadOrbit (2 ^ u0)) X) := ofNat_le_iff.mpr hcnt_mono
      rw [countPred_even_odd_expand_spnd (badOrbit_two_inv_spnd (2 ^ u0)) V X, hdivV] at h1
      have hz0 : countPred (BadOrbit (2 ^ u0)) 0 = 0 := rfl
      rw [hz0, Nat.zero_add, ← sumRangeR_ofNat_spnd] at h1
      refine le_trans h1 ?_
      have h2 := sumRangeR_le (n := V) fun v _ => hodd_all (X / 2 ^ v)
      rw [sumRangeR_mul_left] at h2
      conv at h2 => rhs; arg 2; rw [sumRangeR_ofNat_spnd]
      refine le_trans h2 ?_
      have h3 := mul_le_mul_of_nonneg_left (ofNat_le_iff.mpr (sumRange_div_pow2_le_two_spnd V X))
        (mul_nonneg (le_of_lt hCodd_pos) (le_of_lt (eexp_pos (-(c_q * ofNat (j0 * j0))))))
      rw [ofNat_mul 2 X] at h3
      have hrew : C_odd * eexp (-(c_q * ofNat (j0 * j0))) * (ofNat 2 * ofNat X) =
          (ofNat 2 * C_odd * eexp (-(c_q * ofNat (j0 * j0)))) * ofNat X := by
        clear h1 h2 h3 hodd_qp hodd_all; grind
      exact le_trans h3 (le_of_eq_spnd hrew)
    -- Compare `c * (ln (bitLenNat B))^2 ≤ c_q * j0^2`:
    -- Since `bitLenNat B = u0 + 1 ≤ 2^(bitLenNat u0) = 2^(j0 + 3) ≤ 2^(2 * j0)` (as `j0 ≥ 10`),
    -- `ln (bitLenNat B) ≤ (2 * j0) * ln 2 ≤ 2 * j0` (as `ln 2 ≤ 1`), so `(ln (bitLenNat B))^2 ≤ 4 * j0^2 ≤ 16 * j0^2`!
    have hln_le : eln (ofNat (bitLenNat B)) ≤ ofNat (4 * j0) := by
      have hbl_le : bitLenNat B ≤ 2 ^ (4 * j0) := by
        have hlt : u0 < 2 ^ bitLenNat u0 := lt_pow2_bitLenNat u0
        have hbl : bitLenNat u0 ≤ 4 * j0 := by dsimp only [j0]; omega
        have h1 : bitLenNat B = u0 + 1 := by dsimp only [u0]; omega
        exact Nat.le_trans (by omega : bitLenNat B ≤ 2 ^ bitLenNat u0) (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hbl)
      have h1 : eln (ofNat (bitLenNat B)) ≤ eln (ofNat (2 ^ (4 * j0))) :=
        eln_mono (ofNat_pos (by have := pow2_pos_spnd 13; omega)) (ofNat_le_iff.mpr hbl_le)
      have h2p : (0 : EReal) < ofNat 2 := ofNat_pos (by decide)
      have hln2_le1 : eln (ofNat 2) ≤ 1 := by
        have h := eln_le_sub_one h2p
        have h2e : (ofNat 2 : EReal) = 1 + 1 := by rw [← ofNat_one, ← ofNat_add]
        rw [h2e] at h; grind
      rw [ofNat_pow_spnd, eln_pow h2p] at h1
      have h2 := mul_le_mul_of_nonneg_left hln2_le1 (ofNat_nonneg (4 * j0))
      rw [EReal.mul_one] at h2; exact le_trans h1 h2
    have hln_nn : 0 ≤ eln (ofNat (bitLenNat B)) := by
      have := eln_mono zero_lt_one (ofNat_le_iff.mpr (by have := pow2_pos_spnd 13; omega : 1 ≤ bitLenNat B)); rwa [eln_one] at this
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
        dsimp only [c]; rw [div_eq_mul_inv]; grind
      rw [hc16_eq] at h1; grind
    have hdiv : ofNat (countPred (BadOrbit B) X) / ofNat X ≤ ofNat 2 * C_odd * eexp (-(c_q * ofNat (j0 * j0))) := by
      rw [div_le_iff (ofNat_pos (by omega : 0 < X))]; exact hcnt_R
    have hCge : ofNat 2 * C_odd ≤ C := by
      dsimp only [C]; exact le_add_of_nonneg_right_spnd (le_of_lt (eexp_pos _))
    exact le_trans hdiv (le_trans (mul_le_mul_of_nonneg_left hexp_le (mul_nonneg (ofNat_nonneg 2) (le_of_lt hCodd_pos)))
      (mul_le_mul_of_nonneg_right hCge (le_of_lt (eexp_pos _))))

/-- **HEADLINE THEOREM 2 — STANDARD COLLATZ UNCONDITIONAL QUASI-POLYNOMIAL NATURAL-DENSITY DECAY
    (`std_collatz_badOrbit_nat_density_quasipoly_unconditional`)**:
    `∃ C c > 0, ∀ B ≥ 4, ∀ X ≥ 1, countPred (fun n => ∀ s, B ≤ iter collatz s n) X / X ≤ C * exp(-c * (ln (bitLenNat B))^2)`. -/
theorem std_collatz_badOrbit_nat_density_quasipoly_unconditional :
    ∃ C c : EReal, 0 < C ∧ 0 < c ∧
      ∀ B X : Nat, 4 ≤ B → 1 ≤ X →
        ofNat (countPred (fun n => ∀ s, B ≤ iter collatz s n) X) / ofNat X ≤
          C * eexp (-(c * eln (ofNat (bitLenNat B)) * eln (ofNat (bitLenNat B)))) := by
  obtain ⟨C, c, hC_pos, hc_pos, hqp⟩ := collatz_badOrbit_nat_density_quasipoly_unconditional
  refine ⟨C, c, hC_pos, hc_pos, fun B X hB hX => ?_⟩
  have hmono : countPred (fun n => ∀ s, B ≤ iter collatz s n) X ≤ countPred (BadOrbit B) X :=
    countPred_mono_pred_spnd (fun n _ hstd k => by
      obtain ⟨s, hs⟩ := iter_T_eq_iter_collatz k n; rw [← hs]; exact hstd s) X
  have h1 : ofNat (countPred (fun n => ∀ s, B ≤ iter collatz s n) X) / ofNat X ≤
      ofNat (countPred (BadOrbit B) X) / ofNat X := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (ofNat_le_iff.mpr hmono) (inv_nonneg (ofNat_nonneg X))
  exact le_trans h1 (hqp B X hB hX)

/-- **HEADLINE THEOREM 3 — UNCONDITIONAL ALL-`A` SUPER-POLYNOMIAL PURE-`Nat` NATURAL-DENSITY DECAY
    FOR `BadOrbit B` (`collatz_badOrbit_nat_density_superpoly_unconditional`)**:
    For **EVERY** exponent `A : Nat`, there exists a universal constant `C ≥ 1` such that for
    **EVERY** `B ≥ 2` and **EVERY** `X : Nat`:
      `(bitLenNat B) ^ A * countPred (BadOrbit B) X ≤ C * X`! -/
theorem collatz_badOrbit_nat_density_superpoly_unconditional (A : Nat) :
    ∃ C : Nat, 1 ≤ C ∧ ∀ B X : Nat, 2 ≤ B →
      (bitLenNat B) ^ A * countPred (BadOrbit B) X ≤ C * X := by
  obtain ⟨C0, c, hC0_pos, hc_pos, hqp⟩ := collatz_badOrbit_nat_density_quasipoly_unconditional
  let B_real : EReal := C0 * eexp (ofNat A * ofNat A / (ofNat 4 * c))
  let C_real : Nat := Classical.choose (EReal.exists_nat_gt B_real)
  have hCreal_gt : B_real < ofNat C_real := Classical.choose_spec (EReal.exists_nat_gt B_real)
  let C : Nat := max (max 1 (2 ^ A)) C_real
  refine ⟨C, Nat.le_trans (Nat.le_max_left 1 (2 ^ A)) (Nat.le_max_left _ _), fun B X hB => ?_⟩
  cases X with
  | zero => simp [countPred]
  | succ X' =>
    let X := X' + 1
    by_cases hB4 : B < 4
    · have hbl2 : bitLenNat B ≤ 2 := bitLenNat_le_of_lt_pow2 (by omega : B < 2 ^ 2)
      have h1 : (bitLenNat B) ^ A * countPred (BadOrbit B) X ≤ 2 ^ A * X :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hbl2 A) (countPred_le_self_spnd _ X)
      exact Nat.le_trans h1 (Nat.mul_le_mul_right X (Nat.le_trans (Nat.le_max_right 1 (2 ^ A)) (Nat.le_max_left _ _)))
    · have h1 := hqp B X (by omega) (by omega)
      have hbl_pos : 0 < bitLenNat B := bitLenNat_pos_spnd (by omega)
      have hpow_pos : (0 : EReal) < (ofNat (bitLenNat B)) ^ A := by
        rw [← ofNat_pow_spnd]; exact ofNat_pos (Nat.pow_pos hbl_pos)
      have hpow_eq : (ofNat (bitLenNat B)) ^ A = eexp (ofNat A * eln (ofNat (bitLenNat B))) := by
        rw [← eln_pow (ofNat_pos hbl_pos) A, eexp_eln hpow_pos]
      have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt hpow_pos)
      have hre : (ofNat (bitLenNat B)) ^ A * (C0 * eexp (-(c * eln (ofNat (bitLenNat B)) * eln (ofNat (bitLenNat B))))) =
          C0 * eexp (ofNat A * eln (ofNat (bitLenNat B)) - c * eln (ofNat (bitLenNat B)) * eln (ofNat (bitLenNat B))) := by
        rw [hpow_eq, show ofNat A * eln (ofNat (bitLenNat B)) - c * eln (ofNat (bitLenNat B)) * eln (ofNat (bitLenNat B)) =
            ofNat A * eln (ofNat (bitLenNat B)) + -(c * eln (ofNat (bitLenNat B)) * eln (ofNat (bitLenNat B))) by grind,
            eexp_add]
        grind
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
      have hXp : (0 : EReal) < ofNat X := ofNat_pos (by omega)
      have hcX := mul_inv_cancel (ne_of_lt hXp).symm
      have h3 := mul_le_mul_of_nonneg_right h2 (le_of_lt hXp)
      rw [← ofNat_pow_spnd, div_eq_mul_inv] at h3
      have hL : ofNat ((bitLenNat B) ^ A) * (ofNat (countPred (BadOrbit B) X) * inv (ofNat X)) * ofNat X =
          ofNat ((bitLenNat B) ^ A * countPred (BadOrbit B) X) := by
        rw [ofNat_mul]; grind
      rw [hL, ← ofNat_mul] at h3
      exact Nat.le_trans (ofNat_le_iff.mp h3) (Nat.mul_le_mul_right X (Nat.le_max_right _ _))

/-- **HEADLINE THEOREM 4 — STANDARD COLLATZ ALL-`A` SUPER-POLYNOMIAL PURE-`Nat` NATURAL-DENSITY DECAY
    (`std_collatz_badOrbit_nat_density_superpoly_unconditional`)**:
    For **EVERY** `A : Nat`, `∃ C ≥ 1, ∀ B ≥ 2, ∀ X : Nat, (bitLenNat B) ^ A * countPred (fun n => ∀ s, B ≤ iter collatz s n) X ≤ C * X`! -/
theorem std_collatz_badOrbit_nat_density_superpoly_unconditional (A : Nat) :
    ∃ C : Nat, 1 ≤ C ∧ ∀ B X : Nat, 2 ≤ B →
      (bitLenNat B) ^ A * countPred (fun n => ∀ s, B ≤ iter collatz s n) X ≤ C * X := by
  obtain ⟨C, hC, hbd⟩ := collatz_badOrbit_nat_density_superpoly_unconditional A
  refine ⟨C, hC, fun B X hB => ?_⟩
  have hmono : countPred (fun n => ∀ s, B ≤ iter collatz s n) X ≤ countPred (BadOrbit B) X :=
    countPred_mono_pred_spnd (fun n _ hstd k => by
      obtain ⟨s, hs⟩ := iter_T_eq_iter_collatz k n; rw [← hs]; exact hstd s) X
  exact Nat.le_trans (Nat.mul_le_mul_left _ hmono) (hbd B X hB)

/-- **HEADLINE THEOREM 5 — UNIVERSAL MONOTONE SUPER-POLYNOMIAL NATURAL-DENSITY MASTER THEOREM
    (`std_collatz_monotone_nat_density_superpoly_unconditional`)**:
    For **EVERY** `A : Nat`, there exists a SINGLE universal constant `C ≥ 1` such that for
    **EVERY** monotone `f : Nat → Nat` and **EVERY** `X ≥ 2`:
      `(min (bitLenNat X) (bitLenNat (f (X / (bitLenNat X) ^ A)))) ^ A * countPred (fun n => ∀ s, f n ≤ iter collatz s n) X ≤ C * X`! -/
theorem std_collatz_monotone_nat_density_superpoly_unconditional (A : Nat) :
    ∃ C : Nat, 1 ≤ C ∧
      ∀ (f : Nat → Nat), (∀ a b, a ≤ b → f a ≤ f b) →
      ∀ X : Nat, 2 ≤ X →
        (min (bitLenNat X) (bitLenNat (f (X / (bitLenNat X) ^ A)))) ^ A *
          countPred (fun n => ∀ s, f n ≤ iter collatz s n) X ≤ C * X := by
  obtain ⟨C0, hC0, hbd⟩ := std_collatz_badOrbit_nat_density_superpoly_unconditional A
  refine ⟨C0 + 1, by omega, fun f hf X hX => ?_⟩
  let D := (bitLenNat X) ^ A
  let Y := X / D
  let B := f Y
  let m := min (bitLenNat X) (bitLenNat B)
  have hD_pos : 0 < D := Nat.pow_pos (bitLenNat_pos_spnd (by omega : 1 ≤ X))
  have hYX : Y ≤ X := Nat.div_le_self X D
  have hsplit : countPred (fun n => ∀ s, f n ≤ iter collatz s n) X ≤
      Y + countPred (fun n => ∀ s, B ≤ iter collatz s n) X :=
    countPred_split_cut_spnd _ hYX (fun n h1 _ hp s => Nat.le_trans (hf Y n (by omega)) (hp s))
  have hm_le_X : m ≤ bitLenNat X := Nat.min_le_left _ _
  have hm_le_B : m ≤ bitLenNat B := Nat.min_le_right _ _
  have hterm1 : m ^ A * Y ≤ X :=
    Nat.le_trans (Nat.mul_le_mul_right Y (Nat.pow_le_pow_left hm_le_X A)) (Nat.mul_div_le X D)
  have hterm2 : m ^ A * countPred (fun n => ∀ s, B ≤ iter collatz s n) X ≤ C0 * X := by
    by_cases hB2 : 2 ≤ B
    · exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hm_le_B A)) (hbd B X hB2)
    · have hm1 : m ≤ 1 := by
        have hblB : bitLenNat B ≤ 1 := bitLenNat_le_of_lt_pow2 (by omega : B < 2 ^ 1)
        omega
      have h1 : m ^ A ≤ 1 := by
        calc m ^ A ≤ 1 ^ A := Nat.pow_le_pow_left hm1 A
          _ = 1 := Nat.one_pow A
      exact Nat.le_trans (Nat.mul_le_mul h1 (countPred_le_self_spnd _ X))
        (by rw [Nat.one_mul]; exact Nat.le_mul_of_pos_left X hC0)
  have hmul := Nat.mul_le_mul_left (m ^ A) hsplit
  rw [Nat.mul_add] at hmul
  have hadd := Nat.add_le_add hterm1 hterm2
  have hr : X + C0 * X = (C0 + 1) * X := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
  exact Nat.le_trans hmul (Nat.le_trans hadd (by rw [hr]; exact Nat.le_refl _))

/-- **COROLLARY 1 — QUASI-POLYNOMIAL NATURAL-DENSITY DECAY FOR EVERY POWER `n^{1/E}`
    (`std_collatz_power_eps_nat_density_quasipoly`)**:
    For EVERY `E ≥ 1`, `∃ C c > 0`, for EVERY `X ≥ 2`:
      `countPred (fun n => ∀ s, 2 ^ ((bitLenNat n - 1) / E) ≤ iter collatz s n) X / X ≤ C * exp(-c * (ln (bitLenNat X))^2)`! -/
theorem std_collatz_power_eps_nat_density_quasipoly {E : Nat} (hE : 1 ≤ E) :
    ∃ C c : EReal, 0 < C ∧ 0 < c ∧
      ∀ X : Nat, 2 ≤ X →
        ofNat (countPred (fun n => ∀ s, 2 ^ ((bitLenNat n - 1) / E) ≤ iter collatz s n) X) / ofNat X ≤
          C * eexp (-(c * eln (ofNat (bitLenNat X)) * eln (ofNat (bitLenNat X)))) := by
  obtain ⟨C0, c0, hC0_pos, hc0_pos, hqp⟩ := std_collatz_badOrbit_nat_density_quasipoly_unconditional
  let c : EReal := if c0 / ofNat 4 ≤ inv (ofNat 8) then c0 / ofNat 4 else inv (ofNat 8)
  have hc_pos : 0 < c := by
    dsimp only [c]; split
    · exact div_pos hc0_pos (ofNat_pos (by decide : 0 < 4))
    · exact inv_pos (ofNat_pos (by decide : 0 < 8))
  have hc_le_c0 : c ≤ c0 / ofNat 4 := by
    dsimp only [c]; split; exact le_refl _; exact le_of_lt (EReal.not_le.mp ‹_›)
  have hc_le_8 : c ≤ inv (ofNat 8) := by
    dsimp only [c]; split; assumption; exact le_refl _
  let K0 : Nat := max 64 (64 * E * E)
  let C_small : EReal := eexp (c * eln (ofNat K0) * eln (ofNat K0))
  let C : EReal := ofNat 1 + C0 + C_small
  have hC_pos : 0 < C := add_pos_spnd (add_pos_spnd (ofNat_pos (by decide)) hC0_pos) (eexp_pos _)
  refine ⟨C, c, hC_pos, hc_pos, fun X hX => ?_⟩
  by_cases hsmall : bitLenNat X < K0
  · have h1 : ofNat (countPred (fun n => ∀ s, 2 ^ ((bitLenNat n - 1) / E) ≤ iter collatz s n) X) / ofNat X ≤ 1 := by
      rw [div_le_iff (ofNat_pos (by omega : 0 < X)), EReal.one_mul]
      exact ofNat_le_iff.mpr (countPred_le_self_spnd _ X)
    have hbl1 : 1 ≤ bitLenNat X := bitLenNat_pos_spnd (by omega)
    have hln_nn : 0 ≤ eln (ofNat (bitLenNat X)) := by
      have := eln_mono zero_lt_one (ofNat_le_iff.mpr hbl1); rwa [eln_one] at this
    have hln_mono : eln (ofNat (bitLenNat X)) ≤ eln (ofNat K0) :=
      eln_mono (ofNat_pos hbl1) (ofNat_le_iff.mpr (Nat.le_of_lt hsmall))
    have hsq := mul_le_mul_of_nonneg_left (mul_le_mul hln_mono hln_mono hln_nn (le_trans hln_nn hln_mono)) (le_of_lt hc_pos)
    have h2 : 1 ≤ C_small * eexp (-(c * eln (ofNat (bitLenNat X)) * eln (ofNat (bitLenNat X)))) := by
      dsimp only [C_small]; rw [← eexp_add, ← eexp_zero]; apply eexp_mono; grind
    have hCge : C_small ≤ C := by dsimp only [C]; have hnn := add_nonneg_spnd (ofNat_nonneg 1) (le_of_lt hC0_pos); grind
    exact le_trans h1 (le_trans h2 (mul_le_mul_of_nonneg_right hCge (le_of_lt (eexp_pos _))))
  · -- Large `X` (`K0 ≤ bitLenNat X`): cut at `Y = X / 2 ^ (bitLenNat X / 2)`!
    have hbig : K0 ≤ bitLenNat X := by omega
    let b := bitLenNat X
    let Y := X / 2 ^ (b / 2)
    let B := 2 ^ ((bitLenNat Y - 1) / E)
    have hYX : Y ≤ X := Nat.div_le_self X _
    have hsplit : countPred (fun n => ∀ s, 2 ^ ((bitLenNat n - 1) / E) ≤ iter collatz s n) X ≤
        Y + countPred (fun n => ∀ s, B ≤ iter collatz s n) X :=
      countPred_split_cut_spnd _ hYX (fun n h1 _ hp s =>
        Nat.le_trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2)
          (Nat.div_le_div_right (Nat.sub_le_sub_right (bitLenNat_mono (by omega)) 1))) (hp s))
    -- Term 1: `Y / X ≤ inv (2 ^ (b / 2)) ≤ eexp (-(c * (ln b)^2))` (since `c * (ln b)^2 ≤ (1/8) * b ≤ (b/2) * ln 2`)!
    have hT1 : ofNat Y / ofNat X ≤ ofNat 1 * eexp (-(c * eln (ofNat b) * eln (ofNat b))) := by
      have hdiv : ofNat Y / ofNat X ≤ inv (ofNat (2 ^ (b / 2))) := by
        have hnat : 2 ^ (b / 2) * Y ≤ X := Nat.mul_div_le X _
        have hR := ofNat_le_iff.mpr hnat; rw [ofNat_mul] at hR
        have hXp : (0 : EReal) < ofNat X := ofNat_pos (by omega)
        have h2p : (0 : EReal) < ofNat (2 ^ (b / 2)) := ofNat_pos (pow2_pos_spnd _)
        have hcX := mul_inv_cancel (ne_of_lt hXp).symm
        have hc2 := mul_inv_cancel (ne_of_lt h2p).symm
        have hm := mul_le_mul_of_nonneg_right hR (mul_nonneg (inv_nonneg (le_of_lt hXp)) (inv_nonneg (le_of_lt h2p)))
        rw [div_eq_mul_inv]; grind
      refine le_trans hdiv ?_
      rw [ofNat_one, EReal.one_mul]
      -- Show `eexp (c * (ln b)^2) ≤ ofNat (2 ^ (b / 2))`!
      have he_le : eexp (c * eln (ofNat b) * eln (ofNat b)) ≤ ofNat (2 ^ (b / 2)) := by
        have hb64 : 64 ≤ b := Nat.le_trans (Nat.le_max_left 64 _) hbig
        -- `ln b ≤ b / 2`? Wait: we need `(ln b)^2 ≤ b`! Since `b ≥ 64`, use `ln b = 2 * ln(√b)` — EVEN SIMPLER:
        -- `ln (ofNat b) ≤ bitLenNat b` (as `b < 2^(bitLenNat b)` and `ln 2 ≤ 1`) and `(bitLenNat b)^2 ≤ b` for `b ≥ 64`!
        have hblb_sq : bitLenNat b * bitLenNat b ≤ b := bitLenNat_sq_le_of_ge64 hb64
        have hlnb_le : eln (ofNat b) ≤ ofNat (bitLenNat b) := by
          have h1 : eln (ofNat b) ≤ eln (ofNat (2 ^ bitLenNat b)) :=
            eln_mono (ofNat_pos (by omega)) (ofNat_le_iff.mpr (Nat.le_of_lt (lt_pow2_bitLenNat b)))
          have h2p : (0 : EReal) < ofNat 2 := ofNat_pos (by decide)
          have hln2_le1 : eln (ofNat 2) ≤ 1 := by
            have h := eln_le_sub_one h2p
            have h2e : (ofNat 2 : EReal) = 1 + 1 := by rw [← ofNat_one, ← ofNat_add]
            rw [h2e] at h; grind
          rw [ofNat_pow_spnd, eln_pow h2p] at h1
          have h2 := mul_le_mul_of_nonneg_left hln2_le1 (ofNat_nonneg (bitLenNat b))
          rw [EReal.mul_one] at h2; exact le_trans h1 h2
        have hln_nn : 0 ≤ eln (ofNat b) := by
          have := eln_mono zero_lt_one (ofNat_le_iff.mpr (by omega : 1 ≤ b)); rwa [eln_one] at this
        have hsq_le : c * eln (ofNat b) * eln (ofNat b) ≤ eln (ofNat (2 ^ (b / 2))) := by
          have h1 : eln (ofNat b) * eln (ofNat b) ≤ ofNat b :=
            le_trans (mul_le_mul hlnb_le hlnb_le hln_nn (ofNat_nonneg _)) (by rw [← ofNat_mul]; exact ofNat_le_iff.mpr hblb_sq)
          have h2 : c * eln (ofNat b) * eln (ofNat b) ≤ inv (ofNat 8) * ofNat b := by
            have ha := mul_le_mul_of_nonneg_left h1 (le_of_lt hc_pos)
            have hb := mul_le_mul_of_nonneg_right hc_le_8 (ofNat_nonneg b)
            grind
          have h2p : (0 : EReal) < ofNat 2 := ofNat_pos (by decide)
          rw [ofNat_pow_spnd, eln_pow h2p]
          have h3 := mul_le_mul_of_nonneg_left eln2_ge_half_spnd (ofNat_nonneg (b / 2))
          have h4 : inv (ofNat 8) * ofNat b ≤ ofNat (b / 2) * ((1 : EReal) / ofNat 2) := by
            have hnat : b ≤ 4 * (b / 2) := by omega
            have hR := ofNat_le_iff.mpr hnat; rw [ofNat_mul] at hR
            have h8p : (0 : EReal) < ofNat 8 := ofNat_pos (by decide)
            have h2p' : (0 : EReal) < ofNat 2 := ofNat_pos (by decide)
            have hc8 := mul_inv_cancel (ne_of_lt h8p).symm
            have hc2 := mul_inv_cancel (ne_of_lt h2p').symm
            have h8e : (ofNat 8 : EReal) = ofNat 4 * ofNat 2 := by rw [← ofNat_mul]
            have hm := mul_le_mul_of_nonneg_right hR (inv_nonneg (le_of_lt h8p))
            have hR2 : ofNat 4 * ofNat (b / 2) * inv (ofNat 8) = ofNat (b / 2) * ((1 : EReal) / ofNat 2) := by
              rw [div_eq_mul_inv]; rw [h8e] at hc8 ⊢; grind
            rw [EReal.mul_comm (inv (ofNat 8))]; rwa [hR2] at hm
          exact le_trans h2 (le_trans h4 h3)
        have hm := eexp_mono hsq_le
        rwa [eexp_eln (ofNat_pos (pow2_pos_spnd _))] at hm
      have h1' := inv_le_inv (eexp_pos _) he_le
      have hinv_exp : inv (eexp (c * eln (ofNat b) * eln (ofNat b))) =
          eexp (-(c * eln (ofNat b) * eln (ofNat b))) := by
        have hmul : eexp (c * eln (ofNat b) * eln (ofNat b)) * eexp (-(c * eln (ofNat b) * eln (ofNat b))) = 1 := by
          rw [← eexp_add]; have : c * eln (ofNat b) * eln (ofNat b) + -(c * eln (ofNat b) * eln (ofNat b)) = 0 := by grind
          rw [this, eexp_zero]
        have hc := mul_inv_cancel (ne_of_lt (eexp_pos (c * eln (ofNat b) * eln (ofNat b)))).symm
        have h2' := congrArg (· * inv (eexp (c * eln (ofNat b) * eln (ofNat b)))) hmul
        grind
      rwa [hinv_exp] at h1'
    -- Term 2: `bitLenNat Y ≥ b / 2`, so `bitLenNat B = (bitLenNat Y - 1) / E + 1 ≥ b / (4 * E)`,
    -- and since `b ≥ 64 * E^2`, `b ≤ (bitLenNat B)^2`! So `ln b ≤ 2 * ln (bitLenNat B)`!
    have hT2 : ofNat (countPred (fun n => ∀ s, B ≤ iter collatz s n) X) / ofNat X ≤
        C0 * eexp (-(c * eln (ofNat b) * eln (ofNat b))) := by
      have hb_E : 64 * E * E ≤ b := Nat.le_trans (Nat.le_max_right 64 _) hbig
      have hY_ge : 2 ^ (b - 1 - b / 2) ≤ Y := by
        have hX_ge : 2 ^ (b - 1) ≤ X := pow2_bitLenNat_sub_one_le (by omega)
        have hpow : 2 ^ (b - 1 - b / 2) * 2 ^ (b / 2) = 2 ^ (b - 1) := by
          rw [← Nat.pow_add, show b - 1 - b / 2 + b / 2 = b - 1 by omega]
        dsimp only [Y]; rw [← hpow] at hX_ge
        exact Nat.le_div_iff_mul_le (pow2_pos_spnd _) |>.mpr hX_ge
      have hblY_ge : b - b / 2 ≤ bitLenNat Y := by
        have h1 := bitLenNat_mono hY_ge; rw [bitLenNat_pow2] at h1; omega
      have hblB_eq : bitLenNat B = (bitLenNat Y - 1) / E + 1 := bitLenNat_pow2 _
      have hblB_ge : b / (4 * E) ≤ bitLenNat B := by
        have h1 : b / 4 ≤ bitLenNat Y - 1 := by omega
        have h2 : b / (4 * E) ≤ (bitLenNat Y - 1) / E := by
          rw [← Nat.div_div_eq_div_mul]; exact Nat.div_le_div_right h1
        omega
      have hB4 : 4 ≤ B := by
        have hge2 : 2 ≤ (bitLenNat Y - 1) / E := by
          have : 2 * E ≤ bitLenNat Y - 1 := by
            have : 64 * E ≤ b := Nat.le_trans (Nat.le_mul_of_pos_right (64 * E) hE) hb_E
            omega
          exact (Nat.le_div_iff_mul_le hE).mpr this
        exact Nat.le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hge2)
      -- Check `b ≤ (bitLenNat B)^2` (since `bitLenNat B ≥ b / (4*E)` and `b ≥ 64 * E^2`)!
      have hb_le_sq : b ≤ bitLenNat B * bitLenNat B := by
        have h1 : 4 * E * bitLenNat B + 4 * E ≥ b := by
          have hdm := Nat.div_add_mod b (4 * E)
          have hmod := Nat.mod_lt b (Nat.mul_pos (by decide : 0 < 4) hE)
          have hm := Nat.mul_le_mul_left (4 * E) hblB_ge
          omega
        have h2 : 8 * E ≤ bitLenNat B := by
          have h32 : 32 * E * E ≤ b := by
            have hle : 32 * (E * E) ≤ 64 * (E * E) := Nat.mul_le_mul_right (E * E) (by decide)
            have e1 : 32 * E * E = 32 * (E * E) := by ac_rfl
            have e2 : 64 * E * E = 64 * (E * E) := by ac_rfl
            omega
          have hdiv : 8 * E ≤ b / (4 * E) := (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide : 0 < 4) hE)).mpr (by
            have : 8 * E * (4 * E) = 32 * E * E := by ac_rfl
            omega)
          omega
        have h3 : 4 * E * bitLenNat B + 4 * E ≤ 8 * E * bitLenNat B := by
          have hle1 : 4 * E ≤ 4 * E * bitLenNat B := Nat.le_mul_of_pos_right _ (by omega)
          have h8 : 8 * E * bitLenNat B = 4 * E * bitLenNat B + 4 * E * bitLenNat B := by grind
          omega
        exact Nat.le_trans (Nat.le_trans h1 h3) (Nat.mul_le_mul_right (bitLenNat B) h2)
      have hblB_pos : 1 ≤ bitLenNat B := bitLenNat_pos_spnd (by omega)
      have hln_le : eln (ofNat b) ≤ ofNat 2 * eln (ofNat (bitLenNat B)) := by
        have h1 : eln (ofNat b) ≤ eln (ofNat (bitLenNat B * bitLenNat B)) :=
          eln_mono (ofNat_pos (by omega)) (ofNat_le_iff.mpr hb_le_sq)
        rw [ofNat_mul, eln_mul (ofNat_pos hblB_pos) (ofNat_pos hblB_pos)] at h1
        have h2e : (ofNat 2 : EReal) = 1 + 1 := by rw [← ofNat_one, ← ofNat_add]
        rw [h2e]; grind
      have hlnb_nn : 0 ≤ eln (ofNat b) := by
        have := eln_mono zero_lt_one (ofNat_le_iff.mpr (by omega : 1 ≤ b)); rwa [eln_one] at this
      have hlnB_nn : 0 ≤ eln (ofNat (bitLenNat B)) := by
        have := eln_mono zero_lt_one (ofNat_le_iff.mpr hblB_pos); rwa [eln_one] at this
      have hsq : c * eln (ofNat b) * eln (ofNat b) ≤ c0 * eln (ofNat (bitLenNat B)) * eln (ofNat (bitLenNat B)) := by
        have h1 := mul_le_mul hln_le hln_le hlnb_nn (mul_nonneg (ofNat_nonneg 2) hlnB_nn)
        have h4e : (ofNat 4 : EReal) = ofNat 2 * ofNat 2 := by rw [← ofNat_mul]
        have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hc_pos)
        have h3 := mul_le_mul_of_nonneg_right hc_le_c0 (mul_nonneg (ofNat_nonneg 4) (mul_nonneg hlnB_nn hlnB_nn))
        have h4p : (0 : EReal) < ofNat 4 := ofNat_pos (by decide)
        have hc4 := mul_inv_cancel (ne_of_lt h4p).symm
        rw [div_eq_mul_inv] at h3
        have hR : c0 * inv (ofNat 4) * (ofNat 4 * (eln (ofNat (bitLenNat B)) * eln (ofNat (bitLenNat B)))) =
            c0 * eln (ofNat (bitLenNat B)) * eln (ofNat (bitLenNat B)) := by grind
        rw [hR] at h3
        have hM : c * (ofNat 2 * eln (ofNat (bitLenNat B)) * (ofNat 2 * eln (ofNat (bitLenNat B)))) =
            c * (ofNat 4 * (eln (ofNat (bitLenNat B)) * eln (ofNat (bitLenNat B)))) := by rw [h4e]; grind
        rw [hM] at h2
        have hL : c * (eln (ofNat b) * eln (ofNat b)) = c * eln (ofNat b) * eln (ofNat b) := by grind
        rw [hL] at h2
        exact le_trans h2 h3
      exact le_trans (hqp B X hB4 (by omega))
        (mul_le_mul_of_nonneg_left (eexp_mono (by grind)) (le_of_lt hC0_pos))
    -- Combine `hT1 + hT2`!
    have hR_sp : ofNat (countPred (fun n => ∀ s, 2 ^ ((bitLenNat n - 1) / E) ≤ iter collatz s n) X) / ofNat X ≤
        ofNat Y / ofNat X + ofNat (countPred (fun n => ∀ s, B ≤ iter collatz s n) X) / ofNat X := by
      have h1 := ofNat_le_iff.mpr hsplit; rw [ofNat_add] at h1
      rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, ← EReal.add_mul]
      exact mul_le_mul_of_nonneg_right h1 (inv_nonneg (ofNat_nonneg X))
    refine le_trans hR_sp (le_trans (EReal.add_le_add hT1 hT2) ?_)
    rw [← EReal.add_mul]
    have hCge : ofNat 1 + C0 ≤ C := by dsimp only [C]; exact le_add_of_nonneg_right_spnd (le_of_lt (eexp_pos _))
    exact mul_le_mul_of_nonneg_right hCge (le_of_lt (eexp_pos _))

/-- **COROLLARY 2 — ALL-`A` SUPER-POLYNOMIAL NATURAL-DENSITY DECAY FOR EVERY POWER `n^{1/E}`
    (`std_collatz_power_eps_nat_density_superpoly`)**:
    `∀ E A, 1 ≤ E → ∃ C ≥ 1, ∀ X ≥ 2, (bitLenNat X)^A * countPred (fun n => ∀ s, 2^((bitLenNat n - 1)/E) ≤ iter collatz s n) X ≤ C * X`! -/
theorem std_collatz_power_eps_nat_density_superpoly {E : Nat} (hE : 1 ≤ E) (A : Nat) :
    ∃ C : Nat, 1 ≤ C ∧ ∀ X : Nat, 2 ≤ X →
      (bitLenNat X) ^ A *
        countPred (fun n => ∀ s, 2 ^ ((bitLenNat n - 1) / E) ≤ iter collatz s n) X ≤ C * X := by
  obtain ⟨C0, hC0, hmon⟩ := std_collatz_monotone_nat_density_superpoly_unconditional A
  let K0 := max 16 (4 * E * (A + 1) + 16)
  -- Wait: for `X / (bitLenNat X)^A`, `bitLenNat (X / b^A) ≥ b - A * bitLenNat b - 1 ≥ b / 2` for large `b`!
  -- Specifically, `2 * A * bitLenNat b + 2 ≤ b` holds for `b ≥ K1`!
  let K1 := max 64 (max (16 * E) (64 * (A + 1) * (A + 1)))
  let C := max (K1 ^ A) ((4 * E) ^ A * C0)
  refine ⟨C, Nat.le_trans (Nat.pow_pos (by dsimp only [K1]; omega : 0 < K1)) (Nat.le_max_left _ _), fun X hX => ?_⟩
  by_cases hsmall : bitLenNat X < K1
  · dsimp only [C]
    exact Nat.le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_of_lt hsmall) A) (countPred_le_self_spnd _ X))
      (Nat.mul_le_mul_right X (Nat.le_max_left _ _))
  · have hbig : K1 ≤ bitLenNat X := by omega
    let b := bitLenNat X
    let f : Nat → Nat := fun n => 2 ^ ((bitLenNat n - 1) / E)
    have hf : ∀ a c, a ≤ c → f a ≤ f c := fun a c hac =>
      Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.div_le_div_right (Nat.sub_le_sub_right (bitLenNat_mono hac) 1))
    have hmain := hmon f hf X hX
    have hb_ge64 : 64 ≤ b := Nat.le_trans (Nat.le_max_left _ _) hbig
    have hblb_sq : bitLenNat b * bitLenNat b ≤ b := bitLenNat_sq_le_of_ge64 hb_ge64
    have hAb_le : A * bitLenNat b ≤ b / 4 := by
      have hb_A : 64 * (A + 1) * (A + 1) ≤ b := Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hbig
      have hsq : (4 * A * bitLenNat b) * (4 * A * bitLenNat b) ≤ b * b := by
        have h1 : (4 * A * bitLenNat b) * (4 * A * bitLenNat b) = (16 * A * A) * (bitLenNat b * bitLenNat b) := by ac_rfl
        rw [h1]
        have h16A : 16 * A * A ≤ b := by
          have : A * A ≤ (A + 1) * (A + 1) := Nat.mul_le_mul (by omega) (by omega)
          have h2 : 16 * A * A = 16 * (A * A) := by ac_rfl
          have h3 : 64 * (A + 1) * (A + 1) = 64 * ((A + 1) * (A + 1)) := by ac_rfl
          omega
        exact Nat.mul_le_mul h16A hblb_sq
      have hle : 4 * A * bitLenNat b ≤ b := Classical.byContradiction fun hgt => by
        have hlt : b < 4 * A * bitLenNat b := by omega
        have h1 := Nat.mul_lt_mul_of_pos_right hlt (by omega : 0 < b)
        have h2 := Nat.mul_lt_mul_of_pos_left hlt (by omega : 0 < 4 * A * bitLenNat b)
        omega
      have h4a : 4 * (A * bitLenNat b) = 4 * A * bitLenNat b := by ac_rfl
      omega
    have hbA_le_pow : b ^ A ≤ 2 ^ (b / 4) := by
      have h1 : b ^ A ≤ (2 ^ bitLenNat b) ^ A := Nat.pow_le_pow_left (Nat.le_of_lt (lt_pow2_bitLenNat b)) A
      rw [← Nat.pow_mul, Nat.mul_comm] at h1
      exact Nat.le_trans h1 (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hAb_le)
    have hY_ge : 2 ^ (b - 1 - b / 4) ≤ X / b ^ A := by
      have hX_ge : 2 ^ (b - 1) ≤ X := pow2_bitLenNat_sub_one_le (by omega)
      have h1 : 2 ^ (b - 1 - b / 4) * b ^ A ≤ X := by
        refine Nat.le_trans (Nat.mul_le_mul_left _ hbA_le_pow) ?_
        rw [← Nat.pow_add, show b - 1 - b / 4 + b / 4 = b - 1 by omega]; exact hX_ge
      exact (Nat.le_div_iff_mul_le (Nat.pow_pos (by omega))).mpr h1
    have hblY : b - b / 4 ≤ bitLenNat (X / b ^ A) := by
      have h1 := bitLenNat_mono hY_ge; rw [bitLenNat_pow2] at h1; omega
    have hblf : bitLenNat (f (X / b ^ A)) = (bitLenNat (X / b ^ A) - 1) / E + 1 := bitLenNat_pow2 _
    have hb_le_min : b ≤ 4 * E * min b (bitLenNat (f (X / b ^ A))) := by
      have h1 : b ≤ 4 * E * bitLenNat (f (X / b ^ A)) := by
        rw [hblf]
        have h2 : b / 2 ≤ bitLenNat (X / b ^ A) - 1 := by omega
        have h3 : (b / 2) / E ≤ (bitLenNat (X / b ^ A) - 1) / E := Nat.div_le_div_right h2
        have hdm := Nat.div_add_mod (b / 2) E
        have hmod := Nat.mod_lt (b / 2) hE
        have hm := Nat.mul_le_mul_left E h3
        have h4 : 4 * E * ((bitLenNat (X / b ^ A) - 1) / E + 1) =
            4 * (E * ((bitLenNat (X / b ^ A) - 1) / E) + E) := by grind
        rw [h4]; omega
      have h2 : b ≤ 4 * E * b := Nat.le_mul_of_pos_left b (by omega)
      rw [Nat.min_def]; split; exact h2; exact h1
    have hpow_min : b ^ A ≤ (4 * E) ^ A * (min b (bitLenNat (f (X / b ^ A)))) ^ A := by
      rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left hb_le_min A
    have h1 := Nat.mul_le_mul_right (countPred (fun n => ∀ s, f n ≤ iter collatz s n) X) hpow_min
    have h2 := Nat.mul_le_mul_left ((4 * E) ^ A) hmain
    rw [Nat.mul_assoc] at h1
    rw [← Nat.mul_assoc ((4 * E) ^ A) C0 X] at h2
    dsimp only [C]
    exact Nat.le_trans (Nat.le_trans h1 h2) (Nat.mul_le_mul_right X (Nat.le_max_right _ _))

/-- **COROLLARY 3 — ALL-`A` SUPER-POLYNOMIAL NATURAL-DENSITY DECAY FOR SUB-POLYNOMIAL ORBITS
    `2 ^ (2 ^ ((bitLenNat (bitLenNat n) - 1) / d))` (`std_collatz_subpoly_nat_density_superpoly`)**:
    For EVERY `d ≥ 1` and EVERY `A : Nat`, `∃ C ≥ 1, ∀ X ≥ 2`,
      `(bitLenNat X)^A * countPred (fun n => ∀ s, 2^(2^((bitLenNat (bitLenNat n) - 1)/d)) ≤ iter collatz s n) X ≤ C * X`! -/
theorem std_collatz_subpoly_nat_density_superpoly {d : Nat} (hd : 1 ≤ d) (A : Nat) :
    ∃ C : Nat, 1 ≤ C ∧ ∀ X : Nat, 2 ≤ X →
      (bitLenNat X) ^ A *
        countPred (fun n => ∀ s, 2 ^ (2 ^ ((bitLenNat (bitLenNat n) - 1) / d)) ≤ iter collatz s n) X ≤ C * X := by
  obtain ⟨C0, hC0, hmon⟩ := std_collatz_monotone_nat_density_superpoly_unconditional (d * A)
  let K1 := max 64 (64 * (d * A + 1) * (d * A + 1))
  let C := max (K1 ^ A) ((2 ^ (d + 2)) ^ A * C0)
  refine ⟨C, Nat.le_trans (Nat.pow_pos (by dsimp only [K1]; omega : 0 < K1)) (Nat.le_max_left _ _), fun X hX => ?_⟩
  by_cases hsmall : bitLenNat X < K1
  · dsimp only [C]
    exact Nat.le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_of_lt hsmall) A) (countPred_le_self_spnd _ X))
      (Nat.mul_le_mul_right X (Nat.le_max_left _ _))
  · have hbig : K1 ≤ bitLenNat X := by omega
    let b := bitLenNat X
    let f : Nat → Nat := fun n => 2 ^ (2 ^ ((bitLenNat (bitLenNat n) - 1) / d))
    have hf : ∀ a c, a ≤ c → f a ≤ f c := fun a c hac =>
      Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.pow_le_pow_right (by decide : 1 ≤ 2)
        (Nat.div_le_div_right (Nat.sub_le_sub_right (bitLenNat_mono (bitLenNat_mono hac)) 1)))
    have hmain := hmon f hf X hX
    have hb_ge64 : 64 ≤ b := Nat.le_trans (Nat.le_max_left _ _) hbig
    have hblb_sq : bitLenNat b * bitLenNat b ≤ b := bitLenNat_sq_le_of_ge64 hb_ge64
    have hAb_le : (d * A) * bitLenNat b ≤ b / 4 := by
      have hb_A : 64 * (d * A + 1) * (d * A + 1) ≤ b := Nat.le_trans (Nat.le_max_right _ _) hbig
      have hsq : (4 * (d * A) * bitLenNat b) * (4 * (d * A) * bitLenNat b) ≤ b * b := by
        have h1 : (4 * (d * A) * bitLenNat b) * (4 * (d * A) * bitLenNat b) =
            (16 * (d * A) * (d * A)) * (bitLenNat b * bitLenNat b) := by ac_rfl
        rw [h1]
        have h16A : 16 * (d * A) * (d * A) ≤ b := by
          have : (d * A) * (d * A) ≤ (d * A + 1) * (d * A + 1) := Nat.mul_le_mul (by omega) (by omega)
          have h2 : 16 * (d * A) * (d * A) = 16 * ((d * A) * (d * A)) := by ac_rfl
          have h3 : 64 * (d * A + 1) * (d * A + 1) = 64 * ((d * A + 1) * (d * A + 1)) := by ac_rfl
          omega
        exact Nat.mul_le_mul h16A hblb_sq
      have hle : 4 * (d * A) * bitLenNat b ≤ b := Classical.byContradiction fun hgt => by
        have hlt : b < 4 * (d * A) * bitLenNat b := by omega
        have h1 := Nat.mul_lt_mul_of_pos_right hlt (by omega : 0 < b)
        have h2 := Nat.mul_lt_mul_of_pos_left hlt (by omega : 0 < 4 * (d * A) * bitLenNat b)
        omega
      have h4a : 4 * ((d * A) * bitLenNat b) = 4 * (d * A) * bitLenNat b := by ac_rfl
      omega
    have hbA_le_pow : b ^ (d * A) ≤ 2 ^ (b / 4) := by
      have h1 : b ^ (d * A) ≤ (2 ^ bitLenNat b) ^ (d * A) := Nat.pow_le_pow_left (Nat.le_of_lt (lt_pow2_bitLenNat b)) _
      rw [← Nat.pow_mul, Nat.mul_comm (bitLenNat b) (d * A)] at h1
      exact Nat.le_trans h1 (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hAb_le)
    have hY_ge : 2 ^ (b - 1 - b / 4) ≤ X / b ^ (d * A) := by
      have hX_ge : 2 ^ (b - 1) ≤ X := pow2_bitLenNat_sub_one_le (by omega)
      have h1 : 2 ^ (b - 1 - b / 4) * b ^ (d * A) ≤ X := by
        refine Nat.le_trans (Nat.mul_le_mul_left _ hbA_le_pow) ?_
        rw [← Nat.pow_add, show b - 1 - b / 4 + b / 4 = b - 1 by omega]; exact hX_ge
      exact (Nat.le_div_iff_mul_le (Nat.pow_pos (by omega))).mpr h1
    have hblY : b / 2 ≤ bitLenNat (X / b ^ (d * A)) := by
      have h1 := bitLenNat_mono hY_ge; rw [bitLenNat_pow2] at h1; omega
    have hbl2Y : bitLenNat b - 1 ≤ bitLenNat (bitLenNat (X / b ^ (d * A))) := by
      have h1 : 2 ^ (bitLenNat b - 2) ≤ b / 2 := by
        have h := pow2_bitLenNat_sub_one_le (by omega : 1 ≤ b)
        have h2 : 2 ^ (bitLenNat b - 1) = 2 * 2 ^ (bitLenNat b - 2) := by
          have hb2 : 2 ≤ bitLenNat b := by
            have := bitLenNat_mono hb_ge64
            have h64 : bitLenNat 64 = 7 := by rw [show (64 : Nat) = 2 ^ 6 by decide, bitLenNat_pow2]
            omega
          rw [show bitLenNat b - 1 = (bitLenNat b - 2) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
        omega
      have h2 := bitLenNat_mono (Nat.le_trans h1 hblY)
      rw [bitLenNat_pow2] at h2; omega
    have hblf : bitLenNat (f (X / b ^ (d * A))) = 2 ^ ((bitLenNat (bitLenNat (X / b ^ (d * A))) - 1) / d) + 1 :=
      bitLenNat_pow2 _
    have hb_le_powd : b ≤ 2 ^ (d + 2) * (min b (bitLenNat (f (X / b ^ (d * A))))) ^ d := by
      have h1 : b ≤ 2 ^ (d + 2) * (bitLenNat (f (X / b ^ (d * A)))) ^ d := by
        rw [hblf]
        have hlt : b < 2 ^ bitLenNat b := lt_pow2_bitLenNat b
        let q := (bitLenNat (bitLenNat (X / b ^ (d * A))) - 1) / d
        have hdiv : bitLenNat b ≤ d * q + (d + 2) := by
          have hdm := Nat.div_add_mod (bitLenNat (bitLenNat (X / b ^ (d * A))) - 1) d
          have hmod := Nat.mod_lt (bitLenNat (bitLenNat (X / b ^ (d * A))) - 1) hd
          dsimp only [q]; omega
        have hpow1 : 2 ^ bitLenNat b ≤ 2 ^ (d + 2) * (2 ^ q) ^ d := by
          calc 2 ^ bitLenNat b
              ≤ 2 ^ (d * q + (d + 2)) := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hdiv
            _ = 2 ^ (d + 2) * 2 ^ (d * q) := by rw [Nat.pow_add, Nat.mul_comm]
            _ = 2 ^ (d + 2) * (2 ^ q) ^ d := by rw [Nat.mul_comm d q, Nat.pow_mul]
        have hpow2 : (2 ^ q) ^ d ≤ (2 ^ q + 1) ^ d := Nat.pow_le_pow_left (Nat.le_succ _) d
        exact Nat.le_trans (Nat.le_of_lt hlt) (Nat.le_trans hpow1 (Nat.mul_le_mul_left _ hpow2))
      have h2 : b ≤ 2 ^ (d + 2) * b ^ d := by
        have hbd : b ≤ b ^ d := by
          calc b = b ^ 1 := (Nat.pow_one b).symm
            _ ≤ b ^ d := Nat.pow_le_pow_right (by omega : 1 ≤ b) hd
        exact Nat.le_trans hbd (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide : 0 < 2)))
      rw [Nat.min_def]; split; exact h2; exact h1
    have hpow_min : b ^ A ≤ (2 ^ (d + 2)) ^ A * (min b (bitLenNat (f (X / b ^ (d * A))))) ^ (d * A) := by
      have h1 := Nat.pow_le_pow_left hb_le_powd A
      rw [Nat.mul_pow, ← Nat.pow_mul (min b (bitLenNat (f (X / b ^ (d * A)))))] at h1
      exact h1
    have h1 := Nat.mul_le_mul_right (countPred (fun n => ∀ s, f n ≤ iter collatz s n) X) hpow_min
    have h2 := Nat.mul_le_mul_left ((2 ^ (d + 2)) ^ A) hmain
    rw [Nat.mul_assoc] at h1
    rw [← Nat.mul_assoc ((2 ^ (d + 2)) ^ A) C0 X] at h2
    dsimp only [C]
    exact Nat.le_trans (Nat.le_trans h1 h2) (Nat.mul_le_mul_right X (Nat.le_max_right _ _))

/-- **COROLLARY 4 — ALL-`A` SUPER-POLYNOMIAL NATURAL-DENSITY DECAY FOR LOGARITHMIC ORBITS
    `bitLenNat n` (`std_collatz_bitLen_nat_density_superpoly`)**:
    For EVERY `A : Nat`, `∃ C ≥ 1, ∀ X ≥ 2`,
      `(bitLenNat (bitLenNat X))^A * countPred (fun n => ∀ s, bitLenNat n ≤ iter collatz s n) X ≤ C * X`! -/
theorem std_collatz_bitLen_nat_density_superpoly (A : Nat) :
    ∃ C : Nat, 1 ≤ C ∧ ∀ X : Nat, 2 ≤ X →
      (bitLenNat (bitLenNat X)) ^ A *
        countPred (fun n => ∀ s, bitLenNat n ≤ iter collatz s n) X ≤ C * X := by
  obtain ⟨C0, hC0, hmon⟩ := std_collatz_monotone_nat_density_superpoly_unconditional A
  let K1 := max 64 (64 * (A + 1) * (A + 1))
  let C := max (K1 ^ A) (2 ^ A * C0)
  refine ⟨C, Nat.le_trans (Nat.pow_pos (by dsimp only [K1]; omega : 0 < K1)) (Nat.le_max_left _ _), fun X hX => ?_⟩
  by_cases hsmall : bitLenNat X < K1
  · have hbl_le : bitLenNat (bitLenNat X) ≤ K1 :=
      Nat.le_trans (bitLenNat_le_self_spnd (bitLenNat X)) (Nat.le_of_lt hsmall)
    dsimp only [C]
    exact Nat.le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left hbl_le A) (countPred_le_self_spnd _ X))
      (Nat.mul_le_mul_right X (Nat.le_max_left _ _))
  · have hbig : K1 ≤ bitLenNat X := by omega
    let b := bitLenNat X
    have hmain := hmon bitLenNat (fun _ _ h => bitLenNat_mono h) X hX
    have hb_ge64 : 64 ≤ b := Nat.le_trans (Nat.le_max_left _ _) hbig
    have hblb_ge7 : 7 ≤ bitLenNat b := by
      have h1 := bitLenNat_mono hb_ge64
      have h64 : bitLenNat 64 = 7 := by rw [show (64 : Nat) = 2 ^ 6 by decide, bitLenNat_pow2]
      omega
    have hblb_sq : bitLenNat b * bitLenNat b ≤ b := bitLenNat_sq_le_of_ge64 hb_ge64
    have hAb_le : A * bitLenNat b ≤ b / 4 := by
      have hb_A : 64 * (A + 1) * (A + 1) ≤ b := Nat.le_trans (Nat.le_max_right _ _) hbig
      have hsq : (4 * A * bitLenNat b) * (4 * A * bitLenNat b) ≤ b * b := by
        have h1 : (4 * A * bitLenNat b) * (4 * A * bitLenNat b) =
            (16 * A * A) * (bitLenNat b * bitLenNat b) := by ac_rfl
        rw [h1]
        have h16A : 16 * A * A ≤ b := by
          have : A * A ≤ (A + 1) * (A + 1) := Nat.mul_le_mul (by omega) (by omega)
          have h2 : 16 * A * A = 16 * (A * A) := by ac_rfl
          have h3 : 64 * (A + 1) * (A + 1) = 64 * ((A + 1) * (A + 1)) := by ac_rfl
          omega
        exact Nat.mul_le_mul h16A hblb_sq
      have hle : 4 * A * bitLenNat b ≤ b := Classical.byContradiction fun hgt => by
        have hlt : b < 4 * A * bitLenNat b := by omega
        have h1 := Nat.mul_lt_mul_of_pos_right hlt (by omega : 0 < b)
        have h2 := Nat.mul_lt_mul_of_pos_left hlt (by omega : 0 < 4 * A * bitLenNat b)
        omega
      have h4a : 4 * (A * bitLenNat b) = 4 * A * bitLenNat b := by ac_rfl
      omega
    have hbA_le_pow : b ^ A ≤ 2 ^ (b / 4) := by
      have h1 : b ^ A ≤ (2 ^ bitLenNat b) ^ A := Nat.pow_le_pow_left (Nat.le_of_lt (lt_pow2_bitLenNat b)) _
      rw [← Nat.pow_mul, Nat.mul_comm] at h1
      exact Nat.le_trans h1 (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hAb_le)
    have hY_ge : 2 ^ (b - 1 - b / 4) ≤ X / b ^ A := by
      have hX_ge : 2 ^ (b - 1) ≤ X := pow2_bitLenNat_sub_one_le (by omega)
      have h1 : 2 ^ (b - 1 - b / 4) * b ^ A ≤ X := by
        refine Nat.le_trans (Nat.mul_le_mul_left _ hbA_le_pow) ?_
        rw [← Nat.pow_add, show b - 1 - b / 4 + b / 4 = b - 1 by omega]; exact hX_ge
      exact (Nat.le_div_iff_mul_le (Nat.pow_pos (by omega))).mpr h1
    have hblY : b / 2 ≤ bitLenNat (X / b ^ A) := by
      have h1 := bitLenNat_mono hY_ge; rw [bitLenNat_pow2] at h1; omega
    have hbl2Y : bitLenNat b - 1 ≤ bitLenNat (bitLenNat (X / b ^ A)) := by
      have h1 : 2 ^ (bitLenNat b - 2) ≤ b / 2 := by
        have h := pow2_bitLenNat_sub_one_le (by omega : 1 ≤ b)
        have h2 : 2 ^ (bitLenNat b - 1) = 2 * 2 ^ (bitLenNat b - 2) := by
          rw [show bitLenNat b - 1 = (bitLenNat b - 2) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
        omega
      have h2 := bitLenNat_mono (Nat.le_trans h1 hblY)
      rw [bitLenNat_pow2] at h2; omega
    have hblb_le_min : bitLenNat b ≤ 2 * min b (bitLenNat (bitLenNat (X / b ^ A))) := by
      have h1 : bitLenNat b ≤ 2 * bitLenNat (bitLenNat (X / b ^ A)) := by omega
      have h2 : bitLenNat b ≤ 2 * b := Nat.le_trans (bitLenNat_le_self_spnd b) (by omega)
      rw [Nat.min_def]; split; exact h2; exact h1
    have hpow_min : (bitLenNat b) ^ A ≤ 2 ^ A * (min b (bitLenNat (bitLenNat (X / b ^ A)))) ^ A := by
      rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left hblb_le_min A
    have h1 := Nat.mul_le_mul_right (countPred (fun n => ∀ s, bitLenNat n ≤ iter collatz s n) X) hpow_min
    have h2 := Nat.mul_le_mul_left (2 ^ A) hmain
    rw [Nat.mul_assoc] at h1
    rw [← Nat.mul_assoc (2 ^ A) C0 X] at h2
    dsimp only [C]
    exact Nat.le_trans (Nat.le_trans h1 h2) (Nat.mul_le_mul_right X (Nat.le_max_right _ _))

/-- **COROLLARY 5 — ALL-`A` SUPER-POLYNOMIAL NATURAL-DENSITY DECAY FOR ITERATED-LOG ORBITS
    `bitLenNat (bitLenNat n)` (`std_collatz_iterated_bitLen_nat_density_superpoly`)**:
    For EVERY `A : Nat`, `∃ C ≥ 1, ∀ X ≥ 2`,
      `(bitLenNat (bitLenNat (bitLenNat X)))^A * countPred (fun n => ∀ s, bitLenNat (bitLenNat n) ≤ iter collatz s n) X ≤ C * X`! -/
theorem std_collatz_iterated_bitLen_nat_density_superpoly (A : Nat) :
    ∃ C : Nat, 1 ≤ C ∧ ∀ X : Nat, 2 ≤ X →
      (bitLenNat (bitLenNat (bitLenNat X))) ^ A *
        countPred (fun n => ∀ s, bitLenNat (bitLenNat n) ≤ iter collatz s n) X ≤ C * X := by
  obtain ⟨C0, hC0, hmon⟩ := std_collatz_monotone_nat_density_superpoly_unconditional A
  let K1 := max 64 (64 * (A + 1) * (A + 1))
  let C := max (K1 ^ A) (2 ^ A * C0)
  refine ⟨C, Nat.le_trans (Nat.pow_pos (by dsimp only [K1]; omega : 0 < K1)) (Nat.le_max_left _ _), fun X hX => ?_⟩
  by_cases hsmall : bitLenNat X < K1
  · have hbl_le : bitLenNat (bitLenNat (bitLenNat X)) ≤ K1 :=
      Nat.le_trans (bitLenNat_le_self_spnd _) (Nat.le_trans (bitLenNat_le_self_spnd _) (Nat.le_of_lt hsmall))
    dsimp only [C]
    exact Nat.le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left hbl_le A) (countPred_le_self_spnd _ X))
      (Nat.mul_le_mul_right X (Nat.le_max_left _ _))
  · have hbig : K1 ≤ bitLenNat X := by omega
    let b := bitLenNat X
    have hmain := hmon (fun n => bitLenNat (bitLenNat n)) (fun _ _ h => bitLenNat_mono (bitLenNat_mono h)) X hX
    have hb_ge64 : 64 ≤ b := Nat.le_trans (Nat.le_max_left _ _) hbig
    have hblb_ge7 : 7 ≤ bitLenNat b := by
      have h1 := bitLenNat_mono hb_ge64
      have h64 : bitLenNat 64 = 7 := by rw [show (64 : Nat) = 2 ^ 6 by decide, bitLenNat_pow2]
      omega
    have hbl2b_ge3 : 3 ≤ bitLenNat (bitLenNat b) := by
      have h1 := bitLenNat_mono hblb_ge7
      have h4 : bitLenNat 4 = 3 := by rw [show (4 : Nat) = 2 ^ 2 by decide, bitLenNat_pow2]
      have h47 : bitLenNat 4 ≤ bitLenNat 7 := bitLenNat_mono (by decide)
      omega
    have hblb_sq : bitLenNat b * bitLenNat b ≤ b := bitLenNat_sq_le_of_ge64 hb_ge64
    have hAb_le : A * bitLenNat b ≤ b / 4 := by
      have hb_A : 64 * (A + 1) * (A + 1) ≤ b := Nat.le_trans (Nat.le_max_right _ _) hbig
      have hsq : (4 * A * bitLenNat b) * (4 * A * bitLenNat b) ≤ b * b := by
        have h1 : (4 * A * bitLenNat b) * (4 * A * bitLenNat b) =
            (16 * A * A) * (bitLenNat b * bitLenNat b) := by ac_rfl
        rw [h1]
        have h16A : 16 * A * A ≤ b := by
          have : A * A ≤ (A + 1) * (A + 1) := Nat.mul_le_mul (by omega) (by omega)
          have h2 : 16 * A * A = 16 * (A * A) := by ac_rfl
          have h3 : 64 * (A + 1) * (A + 1) = 64 * ((A + 1) * (A + 1)) := by ac_rfl
          omega
        exact Nat.mul_le_mul h16A hblb_sq
      have hle : 4 * A * bitLenNat b ≤ b := Classical.byContradiction fun hgt => by
        have hlt : b < 4 * A * bitLenNat b := by omega
        have h1 := Nat.mul_lt_mul_of_pos_right hlt (by omega : 0 < b)
        have h2 := Nat.mul_lt_mul_of_pos_left hlt (by omega : 0 < 4 * A * bitLenNat b)
        omega
      have h4a : 4 * (A * bitLenNat b) = 4 * A * bitLenNat b := by ac_rfl
      omega
    have hbA_le_pow : b ^ A ≤ 2 ^ (b / 4) := by
      have h1 : b ^ A ≤ (2 ^ bitLenNat b) ^ A := Nat.pow_le_pow_left (Nat.le_of_lt (lt_pow2_bitLenNat b)) _
      rw [← Nat.pow_mul, Nat.mul_comm] at h1
      exact Nat.le_trans h1 (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hAb_le)
    have hY_ge : 2 ^ (b - 1 - b / 4) ≤ X / b ^ A := by
      have hX_ge : 2 ^ (b - 1) ≤ X := pow2_bitLenNat_sub_one_le (by omega)
      have h1 : 2 ^ (b - 1 - b / 4) * b ^ A ≤ X := by
        refine Nat.le_trans (Nat.mul_le_mul_left _ hbA_le_pow) ?_
        rw [← Nat.pow_add, show b - 1 - b / 4 + b / 4 = b - 1 by omega]; exact hX_ge
      exact (Nat.le_div_iff_mul_le (Nat.pow_pos (by omega))).mpr h1
    have hblY : b / 2 ≤ bitLenNat (X / b ^ A) := by
      have h1 := bitLenNat_mono hY_ge; rw [bitLenNat_pow2] at h1; omega
    have hbl2Y : bitLenNat b - 1 ≤ bitLenNat (bitLenNat (X / b ^ A)) := by
      have h1 : 2 ^ (bitLenNat b - 2) ≤ b / 2 := by
        have h := pow2_bitLenNat_sub_one_le (by omega : 1 ≤ b)
        have h2 : 2 ^ (bitLenNat b - 1) = 2 * 2 ^ (bitLenNat b - 2) := by
          rw [show bitLenNat b - 1 = (bitLenNat b - 2) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
        omega
      have h2 := bitLenNat_mono (Nat.le_trans h1 hblY)
      rw [bitLenNat_pow2] at h2; omega
    have hbl3Y : bitLenNat (bitLenNat b) - 1 ≤ bitLenNat (bitLenNat (bitLenNat (X / b ^ A))) := by
      have h1 : 2 ^ (bitLenNat (bitLenNat b) - 2) ≤ bitLenNat b - 1 := by
        have h := pow2_bitLenNat_sub_one_le (by omega : 1 ≤ bitLenNat b)
        have h2 : 2 ^ (bitLenNat (bitLenNat b) - 1) = 2 * 2 ^ (bitLenNat (bitLenNat b) - 2) := by
          rw [show bitLenNat (bitLenNat b) - 1 = (bitLenNat (bitLenNat b) - 2) + 1 by omega,
              Nat.pow_succ, Nat.mul_comm]
        omega
      have h2 := bitLenNat_mono (Nat.le_trans h1 hbl2Y)
      rw [bitLenNat_pow2] at h2; omega
    have hbl2b_le_min : bitLenNat (bitLenNat b) ≤ 2 * min b (bitLenNat (bitLenNat (bitLenNat (X / b ^ A)))) := by
      have h1 : bitLenNat (bitLenNat b) ≤ 2 * bitLenNat (bitLenNat (bitLenNat (X / b ^ A))) := by omega
      have h2 : bitLenNat (bitLenNat b) ≤ 2 * b :=
        Nat.le_trans (bitLenNat_le_self_spnd _) (Nat.le_trans (bitLenNat_le_self_spnd _) (by omega))
      rw [Nat.min_def]; split; exact h2; exact h1
    have hpow_min : (bitLenNat (bitLenNat b)) ^ A ≤
        2 ^ A * (min b (bitLenNat (bitLenNat (bitLenNat (X / b ^ A))))) ^ A := by
      rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left hbl2b_le_min A
    have h1 := Nat.mul_le_mul_right (countPred (fun n => ∀ s, bitLenNat (bitLenNat n) ≤ iter collatz s n) X) hpow_min
    have h2 := Nat.mul_le_mul_left (2 ^ A) hmain
    rw [Nat.mul_assoc] at h1
    rw [← Nat.mul_assoc (2 ^ A) C0 X] at h2
    dsimp only [C]
    exact Nat.le_trans (Nat.le_trans h1 h2) (Nat.mul_le_mul_right X (Nat.le_max_right _ _))

end SuperpolyNaturalDensityOrbits
end CollatzMoonshot
