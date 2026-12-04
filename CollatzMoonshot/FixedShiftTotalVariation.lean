import CollatzMoonshot.AdelicSyracuseMixingAndL32Bridge
import CollatzMoonshot.DensityZero
import CollatzMoonshot.ElemLog
import CollatzMoonshot.ElemReal
import CollatzMoonshot.ElemTrig
import CollatzMoonshot.FixedShiftSyracuseShell
import CollatzMoonshot.JointSyracuseEquidistribution
import CollatzMoonshot.SuperpolySyracuseFourier
import CollatzMoonshot.SuperpolyTiltedAndFixedShift
import CollatzMoonshot.SuperpolyTiltedCore
import CollatzMoonshot.UnconditionalAlmostBoundedOrbits

/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

Module: CollatzMoonshot.FixedShiftTotalVariation
Pure core Lean 4 (zero Mathlib, zero sorry, zero native_decide, zero custom axioms,
zero set_option overrides).

**UNCONDITIONAL QUASI-POLYNOMIAL & SUPER-POLYNOMIAL FIXED-SHIFT 3-ADIC TOTAL-VARIATION MIXING
OF THE SYRACUSE MEASURE**

Combines our 100% original Height-Truncated 2-Adic Injectivity Pigeonhole
(`UnconditionalAlmostBoundedOrbits`) with our unconditional fixed-shift quasi-polynomial
Fourier decay (`SuperpolyTiltedAndFixedShift.fixedShiftProbFourier_quasipoly_decay_unconditional`)
to prove that the **fixed-shift** Syracuse measures `ν_{m, r}` on `ℤ/3^mℤ` satisfy
uniform, all-scale, finite-truncation total-variation mixing:

1. **Exact General-Measure Convolution & Marginal Recurrence**:
   - `fixedShiftCount_eq_sum_liftMeasureConv`:
       `ofNat (fixedShiftCount (m + k) r u) = ∑_{r₂ = 0}^r liftMeasureConv (fixedShiftCount k (r - r₂)) k m r₂ u`
   - `liftCount_marginal_eq_fixedShiftCount`:
       `∑_{q < 3^k} liftCount k m r (w + q * 3^m) = fixedShiftCount m r w`
   - `fixedShiftMargin_eq_conv`:
       `ofNat (fixedShiftMargin M m r w) = ∑_{r₂ = 0}^r ofNat (compCount (m - M) (r - r₂)) * ofNat (fixedShiftCount M r₂ w)`
2. **Exact Finite-Truncation Fixed-Shift TV Subadditivity (`syrFixedTVTrunc_triangle`)**:
   For EVERY `m0 ≤ m1 ≤ m2` and EVERY finite truncation `R : Nat`:
     `syrFixedTVTrunc m0 m2 R ≤ syrFixedTVTrunc m0 m1 R + syrFixedTVTrunc m1 m2 R`.
3. **Unconditional Quasi-Polynomial Single-Shell Fixed-Shift TV Decay
   (`syrFixedTVTrunc_step_quasipoly_unconditional`)**:
   `∃ C c > 0, ∀ n ≥ 2, ∀ R, syrFixedTVTrunc n (n + 1) R ≤ C * exp(-c * (ln n)^2)`.
4. **Unconditional Uniform All-Scale Super-Polynomial & `O(1/M)` Fixed-Shift TV Tail Decay
   (`syrFixedTVTrunc_uniform_superpoly_unconditional`, `syrFixedTVTrunc_uniform_inv_unconditional`)**:
   - `∀ K : Nat, ∃ C > 0, ∀ M ≥ 1, ∀ m ≥ M, ∀ R, M^K * syrFixedTVTrunc M m R ≤ C`
   - `∃ C > 0, ∀ M ≥ 1, ∀ m ≥ M, ∀ R, M * syrFixedTVTrunc M m R ≤ C`.
-/


namespace CollatzMoonshot
namespace FixedShiftTotalVariation

open EReal
open ElemTrig
open ElemTrig.EComplex
open SyracuseEntropy
open SyracuseFourierDecay
open FixedShiftSyracuseShell
open JointSyracuseEquidistribution
open SuperpolySyracuseFourier
open SuperpolyTilted
open SuperpolyTiltedAndFixedShift
open AdelicSyracuseMixing
open UnconditionalAlmostBoundedOrbits
open Classical

/-! ### Part 0: Elementary `Nat` and `EReal` Helpers -/

private theorem ofNat_inj_fstv {a b : Nat} (h : (ofNat a : EReal) = ofNat b) : a = b :=
  Nat.le_antisymm (ofNat_le_iff.mp (by rw [h]; exact le_refl _))
    (ofNat_le_iff.mp (by rw [h]; exact le_refl _))

private theorem abs_zero_fstv : (0 : EReal).abs = 0 := abs_of_nonneg (le_refl 0)

private theorem le_of_eq_fstv {a b : EReal} (h : a = b) : a ≤ b := by rw [h]; exact le_refl _

private theorem revComps_prob_sum_le_one_fstv (m R : Nat) :
    sumRangeR R (fun s => inv (ofNat (2 ^ s)) * ofNat ((revComps m s).length)) ≤ 1 := by
  have h1 := revComps_prob_sum_le_one m R
  have h2 : sumRangeR R (fun s => inv (ofNat (2 ^ s)) * ofNat ((revComps m s).length)) ≤
      sumRangeR (R + 1) (fun s => ofNat ((revComps m s).length) * inv (ofNat (2 ^ s))) := by
    rw [sumRangeR_succ]
    have hcon : sumRangeR R (fun s => inv (ofNat (2 ^ s)) * ofNat ((revComps m s).length)) =
        sumRangeR R (fun s => ofNat ((revComps m s).length) * inv (ofNat (2 ^ s))) :=
      sumRangeR_congr fun _ _ => EReal.mul_comm _ _
    rw [hcon]
    have hnn : 0 ≤ ofNat ((revComps m R).length) * inv (ofNat (2 ^ R)) :=
      mul_nonneg (ofNat_nonneg _) (inv_nonneg (ofNat_nonneg _))
    grind
  exact le_trans h2 h1

private theorem pow2_pos_fstv (n : Nat) : 0 < 2 ^ n := Nat.pow_pos (by decide : 0 < 2)
private theorem pow3_pos_fstv (n : Nat) : 0 < 3 ^ n := Nat.pow_pos (by decide : 0 < 3)

private theorem ofNat_pow_fstv (a n : Nat) : ofNat (a ^ n) = (ofNat a) ^ n := by
  induction n with
  | zero => rw [Nat.pow_zero, ofNat_one]; rfl
  | succ n ih => rw [Nat.pow_succ, ofNat_mul, ih]; rfl

private theorem pow_nonneg_fstv {x : EReal} (hx : 0 ≤ x) (n : Nat) : 0 ≤ x ^ n := by
  induction n with
  | zero => exact le_of_lt zero_lt_one
  | succ n ih => exact mul_nonneg ih hx

private theorem pow_mono_fstv {x y : EReal} (hx : 0 ≤ x) (hxy : x ≤ y) (n : Nat) : x ^ n ≤ y ^ n := by
  induction n with
  | zero => exact le_refl 1
  | succ n ih => exact mul_le_mul ih hxy hx (pow_nonneg_fstv (le_trans hx hxy) n)

private theorem sumRangeR_append_fstv (a b : Nat) (f : Nat → EReal) :
    sumRangeR (a + b) f = sumRangeR a f + sumRangeR b (fun i => f (a + i)) := by
  induction b with
  | zero => rw [Nat.add_zero, sumRangeR_zero, EReal.add_zero]
  | succ b ih =>
    rw [← Nat.add_assoc, sumRangeR_succ, sumRangeR_succ, ih, EReal.add_assoc]

private theorem sumRangeR_mul_decomp_fstv (K M : Nat) (f : Nat → EReal) :
    sumRangeR (K * M) f = sumRangeR M (fun a => sumRangeR K (fun t => f (a + t * M))) := by
  induction K with
  | zero =>
    rw [Nat.zero_mul, sumRangeR_zero]
    symm
    rw [sumRangeR_congr (g := fun _ => 0) (fun _ _ => sumRangeR_zero _), sumRangeR_zero_fn]
  | succ K ih =>
    rw [Nat.succ_mul, sumRangeR_append_fstv, ih]
    have hstep : sumRangeR M (fun a => sumRangeR (K + 1) (fun t => f (a + t * M))) =
        sumRangeR M (fun a => sumRangeR K (fun t => f (a + t * M))) +
        sumRangeR M (fun a => f (a + K * M)) := by
      rw [← sumRangeR_add]
      exact sumRangeR_congr fun a _ => sumRangeR_succ K _
    rw [hstep]
    congr 1
    exact sumRangeR_congr fun a _ => by rw [Nat.add_comm]

private theorem sumRange_mul_decomp_fstv (K M : Nat) (f : Nat → Nat) :
    sumRange (K * M) f = sumRange M (fun a => sumRange K (fun t => f (a + t * M))) := by
  induction K with
  | zero =>
    rw [Nat.zero_mul, sumRange]
    symm
    have hz : ∀ m, sumRange m (fun _ => 0) = 0 := by
      intro m; induction m with | zero => rfl | succ m ih => simp [sumRange, ih]
    simpa [sumRange] using hz M
  | succ K ih =>
    have h_app : ∀ a b (g : Nat → Nat), sumRange (a + b) g = sumRange a g + sumRange b (fun i => g (a + i)) := by
      intro a b g; induction b with
      | zero => simp [sumRange]
      | succ b ihb => rw [← Nat.add_assoc, sumRange, ihb, sumRange, Nat.add_assoc]
    have h_add : ∀ n (g h : Nat → Nat), sumRange n (fun i => g i + h i) = sumRange n g + sumRange n h := by
      intro n g h; induction n with
      | zero => rfl
      | succ n ihn => simp only [sumRange, ihn]; omega
    have h_congr : ∀ n (g h : Nat → Nat), (∀ i, i < n → g i = h i) → sumRange n g = sumRange n h := by
      intro n g h hgh; induction n with
      | zero => rfl
      | succ n ihn => simp only [sumRange, ihn (fun i hi => hgh i (by omega)), hgh n (by omega)]
    rw [Nat.succ_mul, h_app, ih]
    have hstep : sumRange M (fun a => sumRange (K + 1) (fun t => f (a + t * M))) =
        sumRange M (fun a => sumRange K (fun t => f (a + t * M))) +
        sumRange M (fun a => f (a + K * M)) := by
      rw [← h_add]
      exact h_congr M _ _ fun a _ => rfl
    rw [hstep]
    congr 1
    exact h_congr M _ _ fun a _ => by rw [Nat.add_comm]

private theorem sumRangeR_ofNat_fstv (N : Nat) (f : Nat → Nat) :
    sumRangeR N (fun i => ofNat (f i)) = ofNat (sumRange N f) := by
  induction N with
  | zero => rw [sumRangeR_zero, sumRange, ofNat_zero]
  | succ N ih => rw [sumRangeR_succ, ih, sumRange, ofNat_add]

private theorem sumRangeR_mul2_bij_pow3_fstv (e : Nat) (f : Nat → EReal) :
    sumRangeR (3 ^ e) (fun u => f ((2 * u) % 3 ^ e)) = sumRangeR (3 ^ e) f := by
  have hpos : 0 < 3 ^ e := pow3_pos_fstv e
  refine ElemTrig.sumRangeR_bij (3 ^ e) (fun u => (2 * u) % 3 ^ e)
    (fun v => (inv2ModPow3 e * v) % 3 ^ e) f
    (fun _ _ => Nat.mod_lt _ hpos) (fun _ _ => Nat.mod_lt _ hpos) ?_ ?_
  · intro u hu
    rw [Nat.mul_mod (inv2ModPow3 e), Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc,
        Nat.mul_comm (inv2ModPow3 e) 2, Nat.mul_mod (2 * inv2ModPow3 e) u,
        two_mul_inv2ModPow3_mod e, ← Nat.mul_mod, Nat.one_mul, Nat.mod_eq_of_lt hu]
  · intro v hv
    rw [Nat.mul_mod 2, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc,
        Nat.mul_mod (2 * inv2ModPow3 e) v, two_mul_inv2ModPow3_mod e,
        ← Nat.mul_mod, Nat.one_mul, Nat.mod_eq_of_lt hv]

private theorem sumRange_mul2_bij_pow3_fstv (e : Nat) (f : Nat → Nat) :
    sumRange (3 ^ e) (fun u => f ((2 * u) % 3 ^ e)) = sumRange (3 ^ e) f := by
  have hR := sumRangeR_mul2_bij_pow3_fstv e (fun u => ofNat (f u))
  rw [sumRangeR_ofNat_fstv, sumRangeR_ofNat_fstv] at hR
  exact ofNat_inj_fstv hR

private theorem eChar_mul_cancel_fstv {M K : Nat} (hM : 0 < M) (hK : 0 < K) (x : Nat) :
    eChar (M * K) (M * x) = eChar K x := by
  unfold eChar
  congr 1
  rw [ofNat_mul M K, ofNat_mul M x]
  have hMp : (0 : EReal) < ofNat M := ofNat_pos hM
  have hKp : (0 : EReal) < ofNat K := ofNat_pos hK
  have hcM := mul_inv_cancel (ne_of_lt hMp).symm
  have hcK := mul_inv_cancel (ne_of_lt hKp).symm
  simp only [div_eq_mul_inv, inv_mul_rev]; grind

private theorem sumRangeR_abs_le_fstv (N : Nat) (f : Nat → EReal) :
    (sumRangeR N f).abs ≤ sumRangeR N (fun i => (f i).abs) := by
  induction N with
  | zero => rw [sumRangeR_zero, sumRangeR_zero, abs_zero_fstv]; exact le_refl 0
  | succ N ih =>
    rw [sumRangeR_succ, sumRangeR_succ]
    exact le_trans (abs_add_le _ _) (EReal.add_le_add ih (le_refl _))

private theorem sq_le_imp_le_fstv {x y : EReal} (hy : 0 < y) (h : x * x ≤ y * y) : x ≤ y := by
  apply Classical.byContradiction; intro hnot
  have hlt : y < x := by grind
  have h1 := mul_lt_mul_of_pos_left hlt hy
  have h2 := mul_lt_mul_of_pos_right hlt (lt_trans hy hlt)
  exact lt_irrefl _ (lt_of_le_of_lt h (lt_trans h1 h2))

private theorem rpow_half_mul_self_fstv {x : EReal} (hx : 0 < x) :
    rpow x ((1 : EReal) / 2) * rpow x ((1 : EReal) / 2) = x := by
  unfold rpow
  rw [← eexp_add, ← EReal.add_mul]
  have h1 : (1 : EReal) / 2 + (1 : EReal) / 2 = 1 := by
    have h2p : (0 : EReal) < 2 := ofNat_pos (by decide : 0 < 2)
    have hc2 := mul_inv_cancel (ne_of_lt h2p).symm
    rw [div_eq_mul_inv]; grind
  rw [h1, EReal.one_mul, eexp_eln hx]

private theorem eln2_ge_half_fstv : (1 : EReal) / 2 ≤ eln 2 := by
  have h2p : (0 : EReal) < 2 := ofNat_pos (by decide : 0 < 2)
  have hinv := eln_le_sub_one (inv_pos h2p)
  have hc2 := mul_inv_cancel (ne_of_lt h2p).symm
  have hadd : eln 2 + eln (inv 2) = 0 := by
    rw [← eln_mul h2p (inv_pos h2p), hc2, eln_one]
  rw [div_eq_mul_inv]; grind

private theorem eln2_le_one_fstv : eln (2 : EReal) ≤ 1 := by
  have h2p : (0 : EReal) < 2 := ofNat_pos (by decide : 0 < 2)
  have h := eln_le_sub_one h2p
  grind

private theorem ofNat_pow2_le_eexp_fstv (k : Nat) :
    (ofNat (2 ^ k) : EReal) ≤ eexp (ofNat k) := by
  have h2p : (0 : EReal) < 2 := ofNat_pos (by decide : 0 < 2)
  have hpow : (ofNat (2 ^ k) : EReal) = (2 : EReal) ^ k := ofNat_pow_fstv 2 k
  have hln : eln (ofNat (2 ^ k)) = ofNat k * eln 2 := by rw [hpow, eln_pow h2p k]
  have hle : eln (ofNat (2 ^ k)) ≤ ofNat k := by
    rw [hln]
    have hm := mul_le_mul_of_nonneg_left eln2_le_one_fstv (ofNat_nonneg k)
    rwa [EReal.mul_one] at hm
  have he := eexp_mono hle
  rwa [eexp_eln (ofNat_pos (pow2_pos_fstv k))] at he

private theorem eexp_half_le_ofNat_pow2_fstv (k : Nat) :
    eexp (ofNat k / ofNat 2) ≤ (ofNat (2 ^ k) : EReal) := by
  have h2p : (0 : EReal) < 2 := ofNat_pos (by decide : 0 < 2)
  have hpow : (ofNat (2 ^ k) : EReal) = (2 : EReal) ^ k := ofNat_pow_fstv 2 k
  have hln : eln (ofNat (2 ^ k)) = ofNat k * eln 2 := by rw [hpow, eln_pow h2p k]
  have hle : ofNat k / ofNat 2 ≤ eln (ofNat (2 ^ k)) := by
    rw [hln]
    have hm := mul_le_mul_of_nonneg_left eln2_ge_half_fstv (ofNat_nonneg k)
    have h2e : (ofNat 2 : EReal) = 2 := rfl
    rw [h2e]; simp only [div_eq_mul_inv] at hm ⊢; grind
  have he := eexp_mono hle
  rwa [eexp_eln (ofNat_pos (pow2_pos_fstv k))] at he

private theorem pow2_bitLenNat_gt_fstv (n : Nat) : n < 2 ^ bitLenNat n :=
  lt_pow2_bitLenNat n

private theorem pow2_bitLenNat_sub1_le_fstv {n : Nat} (hn : 1 ≤ n) :
    2 ^ (bitLenNat n - 1) ≤ n :=
  pow2_bitLenNat_sub_one_le hn

/-! ### Part 1: Exact General-Measure Convolution `liftMeasureConv` & Fixed-Shift Marginals -/

/-- The `3^m`-scaled, `2^(-r)`-rotated image of an arbitrary measure `q` on `ℤ/3^kℤ` into `ℤ/3^(m+k)ℤ`. -/
noncomputable def shiftedMeasure (q : Nat → EReal) (k m r y : Nat) : EReal :=
  if y % 3 ^ m = 0 then q ((2 ^ r * (y / 3 ^ m)) % 3 ^ k) else 0

theorem shiftedMeasure_nonneg {q : Nat → EReal} (hq : ∀ w, 0 ≤ q w) (k m r y : Nat) :
    0 ≤ shiftedMeasure q k m r y := by
  unfold shiftedMeasure; split
  · exact hq _
  · exact le_refl 0

theorem shiftedMeasure_sum (q : Nat → EReal) (k m r : Nat) :
    sumRangeR (3 ^ (m + k)) (shiftedMeasure q k m r) = sumRangeR (3 ^ k) q := by
  have hN : 3 ^ (m + k) = 3 ^ k * 3 ^ m := by rw [Nat.pow_add, Nat.mul_comm]
  rw [hN, sumRangeR_mul_decomp_fstv (3 ^ k) (3 ^ m)]
  have houter : sumRangeR (3 ^ m) (fun a => sumRangeR (3 ^ k) (fun t => shiftedMeasure q k m r (a + t * 3 ^ m))) =
      sumRangeR (3 ^ m) (fun a => if a = 0 then sumRangeR (3 ^ k) (fun t => q ((2 ^ r * t) % 3 ^ k)) else 0) := by
    apply sumRangeR_congr; intro a ha
    by_cases ha0 : a = 0
    · subst ha0; simp only [↓reduceIte]
      apply sumRangeR_congr; intro t _
      unfold shiftedMeasure
      rw [Nat.zero_add, Nat.mul_mod_left]; simp only [↓reduceIte, Nat.mul_div_cancel _ (pow3_pos_fstv m)]
    · simp only [ha0, ↓reduceIte]
      have hz : sumRangeR (3 ^ k) (fun t => shiftedMeasure q k m r (a + t * 3 ^ m)) =
          sumRangeR (3 ^ k) (fun _ => (0 : EReal)) := by
        apply sumRangeR_congr; intro t _
        unfold shiftedMeasure
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]; simp only [ha0, ↓reduceIte]
      rw [hz, sumRangeR_zero_fn]
  rw [houter, ElemTrig.sumRangeR_ite_eq (3 ^ m) 0 _ (pow3_pos_fstv m)]
  have hK_pos : 0 < 3 ^ k := pow3_pos_fstv k
  refine ElemTrig.sumRangeR_bij (3 ^ k) (fun t => (2 ^ r * t) % 3 ^ k)
    (fun w => ((inv2ModPow3 k) ^ r * w) % 3 ^ k) q
    (fun _ _ => Nat.mod_lt _ hK_pos) (fun _ _ => Nat.mod_lt _ hK_pos) ?_ ?_
  · intro t ht
    rw [Nat.mul_mod ((inv2ModPow3 k) ^ r), Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc,
        Nat.mul_comm ((inv2ModPow3 k) ^ r) (2 ^ r), Nat.mul_mod (2 ^ r * (inv2ModPow3 k) ^ r) t,
        pow2_mul_pow_inv2ModPow3_mod k r, ← Nat.mul_mod, Nat.one_mul, Nat.mod_eq_of_lt ht]
  · intro w hw
    rw [Nat.mul_mod (2 ^ r), Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc,
        Nat.mul_mod (2 ^ r * (inv2ModPow3 k) ^ r) w, pow2_mul_pow_inv2ModPow3_mod k r,
        ← Nat.mul_mod, Nat.one_mul, Nat.mod_eq_of_lt hw]

/-- Exact DFT of `shiftedMeasure q k m r`: equals `dft (3^k) q (((inv2ModPow3 k)^r * ξ) % 3^k)`! -/
theorem dft_shiftedMeasure_eq (q : Nat → EReal) {k m r : Nat} (_hk : 1 ≤ k) (ξ : Nat) :
    dft (3 ^ (m + k)) (shiftedMeasure q k m r) ξ =
      dft (3 ^ k) q (((inv2ModPow3 k) ^ r * ξ) % 3 ^ k) := by
  let M := 3 ^ m
  let K := 3 ^ k
  let N := 3 ^ (m + k)
  have hM_pos : 0 < M := pow3_pos_fstv m
  have hK_pos : 0 < K := pow3_pos_fstv k
  have hN_eq : N = K * M := by dsimp only [N, K, M]; rw [Nat.pow_add, Nat.mul_comm]
  unfold dft
  have hdecomp : sumRangeC N (fun y => scale (shiftedMeasure q k m r y) (eChar N (ξ * y))) =
      sumRangeC M (fun a => sumRangeC K (fun t =>
        scale (shiftedMeasure q k m r (a + t * M)) (eChar N (ξ * (a + t * M))))) := by
    rw [hN_eq]
    exact EComplex.ext (by simp only [sumRangeC_re]; exact sumRangeR_mul_decomp_fstv K M _)
                       (by simp only [sumRangeC_im]; exact sumRangeR_mul_decomp_fstv K M _)
  rw [hdecomp]
  have houter : sumRangeC M (fun a => sumRangeC K (fun t =>
        scale (shiftedMeasure q k m r (a + t * M)) (eChar N (ξ * (a + t * M))))) =
      sumRangeC M (fun a => if a = 0 then
        sumRangeC K (fun t => scale (q ((2 ^ r * t) % K)) (eChar K (ξ * t))) else 0) := by
    apply sumRangeC_congr; intro a ha
    by_cases ha0 : a = 0
    · subst ha0; simp only [↓reduceIte]
      apply sumRangeC_congr; intro t _
      unfold shiftedMeasure
      rw [Nat.zero_add, Nat.mul_mod_left]; simp only [↓reduceIte]
      have hdiv_t : t * M / 3 ^ m = t := Nat.mul_div_cancel t hM_pos
      rw [hdiv_t]
      congr 1
      have hNM : N = M * K := by rw [hN_eq, Nat.mul_comm]
      rw [hNM, show ξ * (t * M) = M * (ξ * t) by ac_rfl]
      exact eChar_mul_cancel_fstv hM_pos hK_pos (ξ * t)
    · simp only [ha0, ↓reduceIte]
      have hz : sumRangeC K (fun t => scale (shiftedMeasure q k m r (a + t * M)) (eChar N (ξ * (a + t * M)))) =
          sumRangeC K (fun _ => (0 : EComplex)) := by
        apply sumRangeC_congr; intro t _
        unfold shiftedMeasure
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]; simp only [ha0, ↓reduceIte]
        exact EComplex.ext (by unfold scale; simp only [zero_re, EReal.zero_mul])
                           (by unfold scale; simp only [zero_im, EReal.zero_mul])
      rw [hz]; exact EComplex.ext (by rw [sumRangeC_re]; exact sumRangeR_zero_fn K)
                                  (by rw [sumRangeC_im]; exact sumRangeR_zero_fn K)
  rw [houter]
  have hsingle : sumRangeC M (fun a => if a = 0 then
        sumRangeC K (fun t => scale (q ((2 ^ r * t) % K)) (eChar K (ξ * t))) else 0) =
      sumRangeC K (fun t => scale (q ((2 ^ r * t) % K)) (eChar K (ξ * t))) := by
    apply EComplex.ext
    · rw [sumRangeC_re]
      have hre : sumRangeR M (fun a => (if a = 0 then sumRangeC K (fun t => scale (q ((2 ^ r * t) % K)) (eChar K (ξ * t))) else 0).re) =
          sumRangeR M (fun a => if a = 0 then (sumRangeC K (fun t => scale (q ((2 ^ r * t) % K)) (eChar K (ξ * t)))).re else 0) :=
        sumRangeR_congr fun a _ => by split <;> rfl
      rw [hre, ElemTrig.sumRangeR_ite_eq M 0 _ hM_pos]
    · rw [sumRangeC_im]
      have him : sumRangeR M (fun a => (if a = 0 then sumRangeC K (fun t => scale (q ((2 ^ r * t) % K)) (eChar K (ξ * t))) else 0).im) =
          sumRangeR M (fun a => if a = 0 then (sumRangeC K (fun t => scale (q ((2 ^ r * t) % K)) (eChar K (ξ * t)))).im else 0) :=
        sumRangeR_congr fun a _ => by split <;> rfl
      rw [him, ElemTrig.sumRangeR_ite_eq M 0 _ hM_pos]
  rw [hsingle]
  let inv2r := (inv2ModPow3 k) ^ r
  have hbij_re : sumRangeR K (fun t => (scale (q ((2 ^ r * t) % K)) (eChar K (ξ * t))).re) =
      sumRangeR K (fun w => (scale (q w) (eChar K (((inv2r * ξ) % K) * w))).re) := by
    have hcon : sumRangeR K (fun t => (scale (q ((2 ^ r * t) % K)) (eChar K (ξ * t))).re) =
        sumRangeR K (fun t => (scale (q ((2 ^ r * t) % K)) (eChar K (((inv2r * ξ) % K) * ((2 ^ r * t) % K)))).re) := by
      apply sumRangeR_congr; intro t _
      congr 1; congr 1
      rw [← eChar_mod hK_pos (ξ * t), ← eChar_mod hK_pos (((inv2r * ξ) % K) * ((2 ^ r * t) % K))]
      congr 1
      rw [Nat.mul_mod ((inv2r * ξ) % K) ((2 ^ r * t) % K), Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod]
      have hassoc : inv2r * ξ * (2 ^ r * t) = (2 ^ r * inv2r) * (ξ * t) := by ac_rfl
      rw [hassoc, Nat.mul_mod (2 ^ r * inv2r), pow2_mul_pow_inv2ModPow3_mod k r, ← Nat.mul_mod, Nat.one_mul]
    rw [hcon]
    refine ElemTrig.sumRangeR_bij K (fun t => (2 ^ r * t) % K) (fun w => (inv2r * w) % K)
      (fun w => (scale (q w) (eChar K (((inv2r * ξ) % K) * w))).re)
      (fun _ _ => Nat.mod_lt _ hK_pos) (fun _ _ => Nat.mod_lt _ hK_pos) ?_ ?_
    · intro t ht
      rw [Nat.mul_mod inv2r, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc,
          Nat.mul_comm inv2r (2 ^ r), Nat.mul_mod (2 ^ r * inv2r) t,
          pow2_mul_pow_inv2ModPow3_mod k r, ← Nat.mul_mod, Nat.one_mul, Nat.mod_eq_of_lt ht]
    · intro w hw
      rw [Nat.mul_mod (2 ^ r), Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc,
          Nat.mul_mod (2 ^ r * inv2r) w, pow2_mul_pow_inv2ModPow3_mod k r,
          ← Nat.mul_mod, Nat.one_mul, Nat.mod_eq_of_lt hw]
  have hbij_im : sumRangeR K (fun t => (scale (q ((2 ^ r * t) % K)) (eChar K (ξ * t))).im) =
      sumRangeR K (fun w => (scale (q w) (eChar K (((inv2r * ξ) % K) * w))).im) := by
    have hcon : sumRangeR K (fun t => (scale (q ((2 ^ r * t) % K)) (eChar K (ξ * t))).im) =
        sumRangeR K (fun t => (scale (q ((2 ^ r * t) % K)) (eChar K (((inv2r * ξ) % K) * ((2 ^ r * t) % K)))).im) := by
      apply sumRangeR_congr; intro t _
      congr 1; congr 1
      rw [← eChar_mod hK_pos (ξ * t), ← eChar_mod hK_pos (((inv2r * ξ) % K) * ((2 ^ r * t) % K))]
      congr 1
      rw [Nat.mul_mod ((inv2r * ξ) % K) ((2 ^ r * t) % K), Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod]
      have hassoc : inv2r * ξ * (2 ^ r * t) = (2 ^ r * inv2r) * (ξ * t) := by ac_rfl
      rw [hassoc, Nat.mul_mod (2 ^ r * inv2r), pow2_mul_pow_inv2ModPow3_mod k r, ← Nat.mul_mod, Nat.one_mul]
    rw [hcon]
    refine ElemTrig.sumRangeR_bij K (fun t => (2 ^ r * t) % K) (fun w => (inv2r * w) % K)
      (fun w => (scale (q w) (eChar K (((inv2r * ξ) % K) * w))).im)
      (fun _ _ => Nat.mod_lt _ hK_pos) (fun _ _ => Nat.mod_lt _ hK_pos) ?_ ?_
    · intro t ht
      rw [Nat.mul_mod inv2r, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc,
          Nat.mul_comm inv2r (2 ^ r), Nat.mul_mod (2 ^ r * inv2r) t,
          pow2_mul_pow_inv2ModPow3_mod k r, ← Nat.mul_mod, Nat.one_mul, Nat.mod_eq_of_lt ht]
    · intro w hw
      rw [Nat.mul_mod (2 ^ r), Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc,
          Nat.mul_mod (2 ^ r * inv2r) w, pow2_mul_pow_inv2ModPow3_mod k r,
          ← Nat.mul_mod, Nat.one_mul, Nat.mod_eq_of_lt hw]
  exact EComplex.ext (by rw [sumRangeC_re, sumRangeC_re]; exact hbij_re)
                     (by rw [sumRangeC_im, sumRangeC_im]; exact hbij_im)

/-- General unnormalized convolution of `liftCount k m r` and `shiftedMeasure q k m r` on `ℤ/3^(m + k)ℤ`. -/
noncomputable def liftMeasureConv (q : Nat → EReal) (k m r u : Nat) : EReal :=
  sumRangeR (3 ^ (m + k)) (fun v =>
    sumRangeR (3 ^ (m + k)) (fun y =>
      if (v + y) % 3 ^ (m + k) = u % 3 ^ (m + k) then
        ofNat (liftCount k m r v) * shiftedMeasure q k m r y
      else 0))

theorem liftMeasureConv_nonneg {q : Nat → EReal} (hq : ∀ w, 0 ≤ q w) (k m r u : Nat) :
    0 ≤ liftMeasureConv q k m r u :=
  sumRangeR_nonneg fun _ _ => sumRangeR_nonneg fun _ _ => by
    split
    · exact mul_nonneg (ofNat_nonneg _) (shiftedMeasure_nonneg hq _ _ _ _)
    · exact le_refl 0

theorem liftMeasureConv_zero_m_zero_r (q : Nat → EReal) (k u : Nat) :
    liftMeasureConv q k 0 0 u = q (u % 3 ^ k) := by
  unfold liftMeasureConv
  simp only [Nat.zero_add]
  have h1 : sumRangeR (3 ^ k) (fun v => sumRangeR (3 ^ k) (fun y =>
        if (v + y) % 3 ^ k = u % 3 ^ k then ofNat (liftCount k 0 0 v) * shiftedMeasure q k 0 0 y else 0)) =
      sumRangeR (3 ^ k) (fun v => if v = 0 then
        sumRangeR (3 ^ k) (fun y => if y = u % 3 ^ k then q y else 0) else 0) := by
    apply sumRangeR_congr; intro v hv
    by_cases hv0 : v = 0
    · subst hv0; simp only [↓reduceIte]
      apply sumRangeR_congr; intro y hy
      simp only [Nat.zero_add, Nat.mod_eq_of_lt hy]
      unfold liftCount shiftedMeasure
      simp only [Nat.zero_mod, ↓reduceIte, ofNat_one, EReal.one_mul, Nat.pow_zero, Nat.mod_one, Nat.div_one,
                 Nat.pow_zero, Nat.one_mul, Nat.mod_eq_of_lt hy]
    · simp only [hv0, ↓reduceIte]
      have hz : sumRangeR (3 ^ k) (fun y =>
          if (v + y) % 3 ^ k = u % 3 ^ k then ofNat (liftCount k 0 0 v) * shiftedMeasure q k 0 0 y else 0) =
          sumRangeR (3 ^ k) (fun _ => (0 : EReal)) := by
        apply sumRangeR_congr; intro y _
        unfold liftCount
        rw [Nat.mod_eq_of_lt hv]; simp only [hv0, ↓reduceIte, ofNat_zero, EReal.zero_mul]
        split <;> rfl
      rw [hz, sumRangeR_zero_fn]
  rw [h1, ElemTrig.sumRangeR_ite_eq (3 ^ k) 0 _ (pow3_pos_fstv k),
      ElemTrig.sumRangeR_ite_eq (3 ^ k) (u % 3 ^ k) _ (Nat.mod_lt u (pow3_pos_fstv k))]

theorem liftMeasureConv_zero_m_succ_r (q : Nat → EReal) (k r u : Nat) :
    liftMeasureConv q k 0 (r + 1) u = 0 := by
  unfold liftMeasureConv
  have hz : sumRangeR (3 ^ (0 + k)) (fun v => sumRangeR (3 ^ (0 + k)) (fun y =>
        if (v + y) % 3 ^ (0 + k) = u % 3 ^ (0 + k) then
          ofNat (liftCount k 0 (r + 1) v) * shiftedMeasure q k 0 (r + 1) y
        else 0)) = sumRangeR (3 ^ (0 + k)) (fun _ => (0 : EReal)) := by
    apply sumRangeR_congr; intro v _
    have hz2 : sumRangeR (3 ^ (0 + k)) (fun y =>
          if (v + y) % 3 ^ (0 + k) = u % 3 ^ (0 + k) then
            ofNat (liftCount k 0 (r + 1) v) * shiftedMeasure q k 0 (r + 1) y
          else 0) = sumRangeR (3 ^ (0 + k)) (fun _ => (0 : EReal)) := by
      apply sumRangeR_congr; intro y _
      simp only [liftCount, ofNat_zero, EReal.zero_mul]; split <;> rfl
    rw [hz2, sumRangeR_zero_fn]
  rw [hz, sumRangeR_zero_fn]

theorem liftMeasureConv_succ_m_zero_r (q : Nat → EReal) (k m u : Nat) :
    liftMeasureConv q k (m + 1) 0 u = 0 := by
  unfold liftMeasureConv
  have hz : sumRangeR (3 ^ (m + 1 + k)) (fun v => sumRangeR (3 ^ (m + 1 + k)) (fun y =>
        if (v + y) % 3 ^ (m + 1 + k) = u % 3 ^ (m + 1 + k) then
          ofNat (liftCount k (m + 1) 0 v) * shiftedMeasure q k (m + 1) 0 y
        else 0)) = sumRangeR (3 ^ (m + 1 + k)) (fun _ => (0 : EReal)) := by
    apply sumRangeR_congr; intro v _
    have hz2 : sumRangeR (3 ^ (m + 1 + k)) (fun y =>
          if (v + y) % 3 ^ (m + 1 + k) = u % 3 ^ (m + 1 + k) then
            ofNat (liftCount k (m + 1) 0 v) * shiftedMeasure q k (m + 1) 0 y
          else 0) = sumRangeR (3 ^ (m + 1 + k)) (fun _ => (0 : EReal)) := by
      apply sumRangeR_congr; intro y _
      simp only [liftCount, ofNat_zero, EReal.zero_mul]; split <;> rfl
    rw [hz2, sumRangeR_zero_fn]
  rw [hz, sumRangeR_zero_fn]

/-- Exact 2-term Pascal recurrence for `liftMeasureConv q` (for ANY measure `q` on `ℤ/3^kℤ`)! -/
theorem liftMeasureConv_succ (q : Nat → EReal) (k m r u : Nat) :
    liftMeasureConv q k (m + 1) (r + 1) u =
      liftMeasureConv q k (m + 1) r ((2 * u) % 3 ^ (m + 1 + k)) +
      (if ((2 * u) % 3 ^ (m + 1 + k)) % 3 = 1 then
        liftMeasureConv q k m r (((2 * u) % 3 ^ (m + 1 + k)) / 3) else 0) := by
  let N1 := 3 ^ (m + 1 + k)
  let N0 := 3 ^ (m + k)
  have hN1_eq : N1 = 3 * N0 := by
    dsimp only [N1, N0]; rw [show m + 1 + k = (m + k) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  have hN1_pos : 0 < N1 := pow3_pos_fstv (m + 1 + k)
  have hN0_pos : 0 < N0 := pow3_pos_fstv (m + k)
  have hsh_step : ∀ y, y < N1 →
      shiftedMeasure q k (m + 1) (r + 1) y = shiftedMeasure q k (m + 1) r ((2 * y) % N1) := by
    intro y _
    unfold shiftedMeasure
    have hdvd : 3 ^ (m + 1) ∣ N1 := ⟨3 ^ k, by dsimp only [N1]; rw [Nat.pow_add]⟩
    have hmod_iff : y % 3 ^ (m + 1) = 0 ↔ ((2 * y) % N1) % 3 ^ (m + 1) = 0 := by
      rw [Nat.mod_mod_of_dvd _ hdvd]
      constructor
      · intro h0; rw [Nat.mul_mod, h0, Nat.mul_zero, Nat.zero_mod]
      · intro h0
        have h1 : (inv2ModPow3 (m + 1) * (2 * y)) % 3 ^ (m + 1) = 0 := by
          rw [Nat.mul_mod, h0, Nat.mul_zero, Nat.zero_mod]
        rw [← Nat.mul_assoc, Nat.mul_comm (inv2ModPow3 (m + 1)) 2, Nat.mul_mod (2 * inv2ModPow3 (m + 1)),
            two_mul_inv2ModPow3_mod (m + 1), ← Nat.mul_mod, Nat.one_mul] at h1
        exact h1
    by_cases h0 : y % 3 ^ (m + 1) = 0
    · have h0' : ((2 * y) % N1) % 3 ^ (m + 1) = 0 := hmod_iff.mp h0
      simp only [h0, h0', ↓reduceIte]
      congr 1
      have hy_eq : y = (y / 3 ^ (m + 1)) * 3 ^ (m + 1) := by
        have := Nat.div_add_mod y (3 ^ (m + 1)); rw [Nat.mul_comm]; omega
      have h2y_div : ((2 * y) % N1) / 3 ^ (m + 1) = (2 * (y / 3 ^ (m + 1))) % 3 ^ k := by
        have hN1_mk : N1 = 3 ^ (m + 1) * 3 ^ k := by dsimp only [N1]; rw [Nat.pow_add]
        have hmul : 2 * y = 3 ^ (m + 1) * (2 * (y / 3 ^ (m + 1))) := by
          conv => lhs; rw [hy_eq]
          ac_rfl
        rw [hmul, hN1_mk, Nat.mul_mod_mul_left, Nat.mul_div_cancel_left _ (pow3_pos_fstv (m + 1))]
      rw [h2y_div, Nat.mul_mod (2 ^ r), Nat.mod_mod, ← Nat.mul_mod, Nat.pow_succ, Nat.mul_assoc]
    · have h0' : ((2 * y) % N1) % 3 ^ (m + 1) ≠ 0 := fun hc => h0 (hmod_iff.mpr hc)
      simp only [h0, h0', ↓reduceIte]
  have hcond_iff : ∀ v y, (v + y) % N1 = u % N1 ↔
      ((2 * v) % N1 + (2 * y) % N1) % N1 = (2 * u) % N1 := by
    intro v y
    rw [← Nat.add_mod, ← Nat.mul_add]
    constructor
    · intro h; rw [Nat.mul_mod 2 (v + y), h, ← Nat.mul_mod]
    · intro h
      have h1 : (inv2ModPow3 (m + 1 + k) * (2 * (v + y))) % N1 =
          (inv2ModPow3 (m + 1 + k) * (2 * u)) % N1 := by
        rw [Nat.mul_mod _ (2 * (v + y)), h, ← Nat.mul_mod]
      rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm (inv2ModPow3 (m + 1 + k)) 2,
          Nat.mul_mod (2 * inv2ModPow3 (m + 1 + k)) (v + y),
          Nat.mul_mod (2 * inv2ModPow3 (m + 1 + k)) u] at h1
      dsimp only [N1] at h1
      rw [two_mul_inv2ModPow3_mod (m + 1 + k), ← Nat.mul_mod, ← Nat.mul_mod, Nat.one_mul, Nat.one_mul] at h1
      exact h1
  have hLHS : liftMeasureConv q k (m + 1) (r + 1) u =
      sumRangeR N1 (fun v' => sumRangeR N1 (fun y' =>
        if (v' + y') % N1 = (2 * u) % N1 then
          ofNat (liftCount k (m + 1) r v') * shiftedMeasure q k (m + 1) r y'
        else 0)) +
      sumRangeR N1 (fun v' => sumRangeR N1 (fun y' =>
        if (v' + y') % N1 = (2 * u) % N1 then
          (if v' % 3 = 1 then ofNat (liftCount k m r (v' / 3)) else 0) * shiftedMeasure q k (m + 1) r y'
        else 0)) := by
    unfold liftMeasureConv
    have hsplit : sumRangeR N1 (fun v => sumRangeR N1 (fun y =>
          if (v + y) % N1 = u % N1 then
            ofNat (liftCount k (m + 1) (r + 1) v) * shiftedMeasure q k (m + 1) (r + 1) y
          else 0)) =
        sumRangeR N1 (fun v => sumRangeR N1 (fun y =>
          if ((2 * v) % N1 + (2 * y) % N1) % N1 = (2 * u) % N1 then
            ofNat (liftCount k (m + 1) r ((2 * v) % N1)) * shiftedMeasure q k (m + 1) r ((2 * y) % N1)
          else 0)) +
        sumRangeR N1 (fun v => sumRangeR N1 (fun y =>
          if ((2 * v) % N1 + (2 * y) % N1) % N1 = (2 * u) % N1 then
            (if ((2 * v) % N1) % 3 = 1 then ofNat (liftCount k m r (((2 * v) % N1) / 3)) else 0) *
              shiftedMeasure q k (m + 1) r ((2 * y) % N1)
          else 0)) := by
      rw [← sumRangeR_add]
      apply sumRangeR_congr; intro v _
      rw [← sumRangeR_add]
      apply sumRangeR_congr; intro y hy
      by_cases hc : (v + y) % N1 = u % N1
      · have hc' := (hcond_iff v y).mp hc
        simp only [hc, hc', ↓reduceIte]
        rw [hsh_step y hy]
        simp only [liftCount, ofNat_add, EReal.add_mul]
        congr 1; split <;> rfl
      · have hc' : ((2 * v) % N1 + (2 * y) % N1) % N1 ≠ (2 * u) % N1 := fun h => hc ((hcond_iff v y).mpr h)
        simp only [hc, hc', ↓reduceIte, EReal.add_zero]
    rw [hsplit]
    congr 1
    · rw [sumRangeR_mul2_bij_pow3_fstv (m + 1 + k) (fun v' => sumRangeR N1 (fun y =>
            if (v' + (2 * y) % N1) % N1 = (2 * u) % N1 then
              ofNat (liftCount k (m + 1) r v') * shiftedMeasure q k (m + 1) r ((2 * y) % N1)
            else 0))]
      apply sumRangeR_congr; intro v' _
      exact sumRangeR_mul2_bij_pow3_fstv (m + 1 + k) (fun y' =>
        if (v' + y') % N1 = (2 * u) % N1 then
          ofNat (liftCount k (m + 1) r v') * shiftedMeasure q k (m + 1) r y'
        else 0)
    · rw [sumRangeR_mul2_bij_pow3_fstv (m + 1 + k) (fun v' => sumRangeR N1 (fun y =>
            if (v' + (2 * y) % N1) % N1 = (2 * u) % N1 then
              (if v' % 3 = 1 then ofNat (liftCount k m r (v' / 3)) else 0) * shiftedMeasure q k (m + 1) r ((2 * y) % N1)
            else 0))]
      apply sumRangeR_congr; intro v' _
      exact sumRangeR_mul2_bij_pow3_fstv (m + 1 + k) (fun y' =>
        if (v' + y') % N1 = (2 * u) % N1 then
          (if v' % 3 = 1 then ofNat (liftCount k m r (v' / 3)) else 0) * shiftedMeasure q k (m + 1) r y'
        else 0)
  rw [hLHS]
  congr 1
  · unfold liftMeasureConv; simp only [Nat.mod_mod]; rfl
  · let z := (2 * u) % N1
    have hterm_eq : sumRangeR N1 (fun v' => sumRangeR N1 (fun y' =>
          if (v' + y') % N1 = z then
            (if v' % 3 = 1 then ofNat (liftCount k m r (v' / 3)) else 0) * shiftedMeasure q k (m + 1) r y'
          else 0)) =
        sumRangeR N0 (fun v0 => sumRangeR N0 (fun y0 =>
          if (1 + 3 * v0 + 3 * y0) % N1 = z then
            ofNat (liftCount k m r v0) * shiftedMeasure q k m r y0
          else 0)) := by
      have hN1_swap : N1 = N0 * 3 := by rw [hN1_eq, Nat.mul_comm]
      have hV : sumRangeR N1 (fun v' => sumRangeR N1 (fun y' =>
            if (v' + y') % N1 = z then
              (if v' % 3 = 1 then ofNat (liftCount k m r (v' / 3)) else 0) * shiftedMeasure q k (m + 1) r y'
            else 0)) =
          sumRangeR N0 (fun v0 => sumRangeR N1 (fun y' =>
            if (1 + 3 * v0 + y') % N1 = z then
              ofNat (liftCount k m r v0) * shiftedMeasure q k (m + 1) r y'
            else 0)) := by
        conv => lhs; arg 1; rw [hN1_swap]
        rw [sumRangeR_mul_decomp_fstv N0 3]
        have h3 : sumRangeR 3 (fun a => sumRangeR N0 (fun v0 => sumRangeR N1 (fun y' =>
              if (a + v0 * 3 + y') % N1 = z then
                (if (a + v0 * 3) % 3 = 1 then ofNat (liftCount k m r ((a + v0 * 3) / 3)) else 0) *
                  shiftedMeasure q k (m + 1) r y'
              else 0))) =
            sumRangeR 3 (fun a => if a = 1 then sumRangeR N0 (fun v0 => sumRangeR N1 (fun y' =>
              if (1 + 3 * v0 + y') % N1 = z then
                ofNat (liftCount k m r v0) * shiftedMeasure q k (m + 1) r y'
              else 0)) else 0) := by
          apply sumRangeR_congr; intro a ha
          by_cases ha1 : a = 1
          · subst ha1; simp only [↓reduceIte]
            apply sumRangeR_congr; intro v0 _
            apply sumRangeR_congr; intro y' _
            rw [Nat.mul_comm v0 3, show (1 + 3 * v0) % 3 = 1 by omega, show (1 + 3 * v0) / 3 = v0 by omega]
            simp only [↓reduceIte]
          · simp only [ha1, ↓reduceIte]
            have hz : sumRangeR N0 (fun v0 => sumRangeR N1 (fun y' =>
                  if (a + v0 * 3 + y') % N1 = z then
                    (if (a + v0 * 3) % 3 = 1 then ofNat (liftCount k m r ((a + v0 * 3) / 3)) else 0) *
                      shiftedMeasure q k (m + 1) r y'
                  else 0)) = sumRangeR N0 (fun _ => (0 : EReal)) := by
              apply sumRangeR_congr; intro v0 _
              have hz2 : sumRangeR N1 (fun y' =>
                    if (a + v0 * 3 + y') % N1 = z then
                      (if (a + v0 * 3) % 3 = 1 then ofNat (liftCount k m r ((a + v0 * 3) / 3)) else 0) *
                        shiftedMeasure q k (m + 1) r y'
                    else 0) = sumRangeR N1 (fun _ => (0 : EReal)) := by
                apply sumRangeR_congr; intro y' _
                have hne1 : (a + v0 * 3) % 3 ≠ 1 := by omega
                simp only [hne1, ↓reduceIte, EReal.zero_mul]; split <;> rfl
              rw [hz2, sumRangeR_zero_fn]
            rw [hz, sumRangeR_zero_fn]
        rw [h3, ElemTrig.sumRangeR_ite_eq 3 1 _ (by decide)]
      rw [hV]
      apply sumRangeR_congr; intro v0 _
      conv => lhs; arg 1; rw [hN1_swap]
      rw [sumRangeR_mul_decomp_fstv N0 3]
      have h3y : sumRangeR 3 (fun b => sumRangeR N0 (fun y0 =>
            if (1 + 3 * v0 + (b + y0 * 3)) % N1 = z then
              ofNat (liftCount k m r v0) * shiftedMeasure q k (m + 1) r (b + y0 * 3)
            else 0)) =
          sumRangeR 3 (fun b => if b = 0 then sumRangeR N0 (fun y0 =>
            if (1 + 3 * v0 + 3 * y0) % N1 = z then
              ofNat (liftCount k m r v0) * shiftedMeasure q k m r y0
            else 0) else 0) := by
        apply sumRangeR_congr; intro b hb
        by_cases hb0 : b = 0
        · subst hb0; simp only [↓reduceIte]
          apply sumRangeR_congr; intro y0 _
          rw [Nat.zero_add, Nat.mul_comm y0 3]
          have hsh3 : shiftedMeasure q k (m + 1) r (3 * y0) = shiftedMeasure q k m r y0 := by
            unfold shiftedMeasure
            rw [Nat.pow_succ, Nat.mul_comm (3 ^ m) 3, Nat.mul_mod_mul_left, Nat.mul_div_mul_left _ _ (by decide : 0 < 3)]
            have hiff : 3 * (y0 % 3 ^ m) = 0 ↔ y0 % 3 ^ m = 0 := by omega
            by_cases h0 : y0 % 3 ^ m = 0
            · rw [ite_eq_left_iff.mpr (fun hn => absurd (hiff.mpr h0) hn), ite_eq_left_iff.mpr (fun hn => absurd h0 hn)]
            · rw [ite_eq_right_iff.mpr (fun h => absurd (hiff.mp h) h0), ite_eq_right_iff.mpr (fun h => absurd h h0)]
          rw [hsh3]
        · simp only [hb0, ↓reduceIte]
          have hz : sumRangeR N0 (fun y0 =>
                if (1 + 3 * v0 + (b + y0 * 3)) % N1 = z then
                  ofNat (liftCount k m r v0) * shiftedMeasure q k (m + 1) r (b + y0 * 3)
                else 0) = sumRangeR N0 (fun _ => (0 : EReal)) := by
            apply sumRangeR_congr; intro y0 _
            have hsh0 : shiftedMeasure q k (m + 1) r (b + y0 * 3) = 0 := by
              unfold shiftedMeasure
              have hne : (b + y0 * 3) % 3 ^ (m + 1) ≠ 0 := by
                intro heq
                have hd : 3 ∣ 3 ^ (m + 1) := ⟨3 ^ m, by rw [Nat.pow_succ, Nat.mul_comm]⟩
                have h30 : (b + y0 * 3) % 3 = 0 := by
                  rw [← Nat.mod_mod_of_dvd (b + y0 * 3) hd, heq, Nat.zero_mod]
                omega
              simp only [hne, ↓reduceIte]
            rw [hsh0, EReal.mul_zero]; split <;> rfl
          rw [hz, sumRangeR_zero_fn]
      rw [h3y, ElemTrig.sumRangeR_ite_eq 3 0 _ (by decide)]
    rw [hterm_eq]
    by_cases hz1 : ((2 * u) % 3 ^ (m + 1 + k)) % 3 = 1
    · simp only [hz1, ↓reduceIte]
      unfold liftMeasureConv
      apply sumRangeR_congr; intro v0 _
      apply sumRangeR_congr; intro y0 _
      have hz_lt : z < N1 := Nat.mod_lt _ hN1_pos
      have hz_div_lt : z / 3 < N0 := by omega
      have hcond2 : (1 + 3 * v0 + 3 * y0) % N1 = z ↔ (v0 + y0) % 3 ^ (m + k) = ((2 * u) % 3 ^ (m + 1 + k)) / 3 % 3 ^ (m + k) := by
        change (1 + 3 * v0 + 3 * y0) % N1 = z ↔ (v0 + y0) % N0 = (z / 3) % N0
        rw [Nat.mod_eq_of_lt hz_div_lt]
        have h1 : 1 + 3 * v0 + 3 * y0 = 1 + 3 * (v0 + y0) := by omega
        have h2 : (1 + 3 * (v0 + y0)) % (3 * N0) = 1 + 3 * ((v0 + y0) % N0) := by
          have hq := Nat.div_add_mod (v0 + y0) N0
          have hmul : 1 + 3 * (v0 + y0) = (1 + 3 * ((v0 + y0) % N0)) + 3 * N0 * ((v0 + y0) / N0) := by
            have h3q : 3 * (N0 * ((v0 + y0) / N0) + (v0 + y0) % N0) = 3 * (v0 + y0) := congrArg (3 * ·) hq
            rw [Nat.mul_add, ← Nat.mul_assoc] at h3q; omega
          rw [hmul, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by have := Nat.mod_lt (v0 + y0) hN0_pos; omega)]
        rw [h1, hN1_eq, h2]
        have hz1' : z % 3 = 1 := hz1
        omega
      by_cases h : (1 + 3 * v0 + 3 * y0) % N1 = z
      · have h' := hcond2.mp h
        rw [ite_eq_left_iff.mpr (fun hn => absurd h hn), ite_eq_left_iff.mpr (fun hn => absurd h' hn)]
      · have h' : (v0 + y0) % 3 ^ (m + k) ≠ ((2 * u) % 3 ^ (m + 1 + k)) / 3 % 3 ^ (m + k) := fun hc => h (hcond2.mpr hc)
        rw [ite_eq_right_iff.mpr (fun hc => absurd hc h), ite_eq_right_iff.mpr (fun hc => absurd hc h')]
    · simp only [hz1, ↓reduceIte]
      have hz0 : sumRangeR N0 (fun v0 => sumRangeR N0 (fun y0 =>
            if (1 + 3 * v0 + 3 * y0) % N1 = z then
              ofNat (liftCount k m r v0) * shiftedMeasure q k m r y0
            else 0)) = sumRangeR N0 (fun _ => (0 : EReal)) := by
        apply sumRangeR_congr; intro v0 _
        have hz2 : sumRangeR N0 (fun y0 =>
              if (1 + 3 * v0 + 3 * y0) % N1 = z then
                ofNat (liftCount k m r v0) * shiftedMeasure q k m r y0
              else 0) = sumRangeR N0 (fun _ => (0 : EReal)) := by
          apply sumRangeR_congr; intro y0 _
          have hne : (1 + 3 * v0 + 3 * y0) % N1 ≠ z := by
            intro heq
            have hd : 3 ∣ N1 := ⟨N0, hN1_eq⟩
            have h3 : z % 3 = (1 + 3 * v0 + 3 * y0) % 3 := by
              rw [← heq, Nat.mod_mod_of_dvd (1 + 3 * v0 + 3 * y0) hd]
            have hz1' : z % 3 ≠ 1 := hz1
            omega
          simp only [hne, ↓reduceIte]
        rw [hz2, sumRangeR_zero_fn]
      rw [hz0, sumRangeR_zero_fn]

/-- **EXACT FIXED-SHIFT CONVOLUTION DECOMPOSITION (`fixedShiftCount_eq_sum_liftMeasureConv`)**:
    For ALL `k, m, r : Nat` and EVERY `u < 3 ^ (m + k)`:
      `ofNat (fixedShiftCount (m + k) r u) = ∑_{r₂ = 0}^r liftMeasureConv (ofNat ∘ fixedShiftCount k (r - r₂)) k m r₂ u`! -/
theorem fixedShiftCount_eq_sum_liftMeasureConv (k : Nat) :
    ∀ s m r u : Nat, m + r ≤ s → u < 3 ^ (m + k) →
      ofNat (fixedShiftCount (m + k) r u) =
        sumRangeR (r + 1) (fun r2 =>
          liftMeasureConv (fun w => ofNat (fixedShiftCount k (r - r2) w)) k m r2 u) := by
  intro s
  induction s with
  | zero =>
    intro m r u hmr hu
    have hm0 : m = 0 := by omega
    have hr0 : r = 0 := by omega
    subst hm0 hr0
    rw [sumRangeR_succ, sumRangeR_zero, EReal.zero_add, Nat.sub_zero,
        liftMeasureConv_zero_m_zero_r, Nat.zero_add]
    rw [Nat.mod_eq_of_lt (by simpa using hu)]
  | succ s ih =>
    intro m r u hmr hu
    cases m with
    | zero =>
      -- `m = 0`: only `r2 = 0` survives in the sum!
      have hsum : sumRangeR (r + 1) (fun r2 =>
            liftMeasureConv (fun w => ofNat (fixedShiftCount k (r - r2) w)) k 0 r2 u) =
          liftMeasureConv (fun w => ofNat (fixedShiftCount k r w)) k 0 0 u := by
        rw [show r + 1 = 1 + r by omega, sumRangeR_append_fstv, sumRangeR_succ, sumRangeR_zero,
            EReal.zero_add, Nat.sub_zero]
        have hz : sumRangeR r (fun i =>
              liftMeasureConv (fun w => ofNat (fixedShiftCount k (r - (1 + i)) w)) k 0 (1 + i) u) =
            sumRangeR r (fun _ => (0 : EReal)) := by
          apply sumRangeR_congr; intro i _
          rw [show 1 + i = i + 1 by omega]
          exact liftMeasureConv_zero_m_succ_r _ k i u
        rw [hz, sumRangeR_zero_fn, EReal.add_zero]
      rw [hsum, liftMeasureConv_zero_m_zero_r, Nat.zero_add, Nat.mod_eq_of_lt (by simpa using hu)]
    | succ m =>
      cases r with
      | zero =>
        rw [sumRangeR_succ, sumRangeR_zero, EReal.zero_add, liftMeasureConv_succ_m_zero_r]
        have hmk : m + 1 + k = (m + k) + 1 := by omega
        rw [hmk]; rfl
      | succ r =>
        -- Both sides satisfy the identical 2-term Pascal recurrence!
        have hsum_split : sumRangeR (r + 1 + 1) (fun r2 =>
              liftMeasureConv (fun w => ofNat (fixedShiftCount k (r + 1 - r2) w)) k (m + 1) r2 u) =
            sumRangeR (r + 1) (fun r2 =>
              liftMeasureConv (fun w => ofNat (fixedShiftCount k (r - r2) w)) k (m + 1) (r2 + 1) u) := by
          rw [show r + 1 + 1 = 1 + (r + 1) by omega, sumRangeR_append_fstv, sumRangeR_succ, sumRangeR_zero,
              EReal.zero_add, liftMeasureConv_succ_m_zero_r, EReal.zero_add]
          apply sumRangeR_congr; intro i _
          rw [show 1 + i = i + 1 by omega, show r + 1 - (i + 1) = r - i by omega]
        rw [hsum_split]
        have hstep : sumRangeR (r + 1) (fun r2 =>
              liftMeasureConv (fun w => ofNat (fixedShiftCount k (r - r2) w)) k (m + 1) (r2 + 1) u) =
            sumRangeR (r + 1) (fun r2 =>
              liftMeasureConv (fun w => ofNat (fixedShiftCount k (r - r2) w)) k (m + 1) r2 ((2 * u) % 3 ^ (m + 1 + k))) +
            (if ((2 * u) % 3 ^ (m + 1 + k)) % 3 = 1 then
              sumRangeR (r + 1) (fun r2 =>
                liftMeasureConv (fun w => ofNat (fixedShiftCount k (r - r2) w)) k m r2 (((2 * u) % 3 ^ (m + 1 + k)) / 3))
             else 0) := by
          have h1 : sumRangeR (r + 1) (fun r2 =>
                liftMeasureConv (fun w => ofNat (fixedShiftCount k (r - r2) w)) k (m + 1) (r2 + 1) u) =
              sumRangeR (r + 1) (fun r2 =>
                liftMeasureConv (fun w => ofNat (fixedShiftCount k (r - r2) w)) k (m + 1) r2 ((2 * u) % 3 ^ (m + 1 + k)) +
                (if ((2 * u) % 3 ^ (m + 1 + k)) % 3 = 1 then
                  liftMeasureConv (fun w => ofNat (fixedShiftCount k (r - r2) w)) k m r2 (((2 * u) % 3 ^ (m + 1 + k)) / 3)
                 else 0)) :=
            sumRangeR_congr fun r2 _ => liftMeasureConv_succ _ k m r2 u
          rw [h1, sumRangeR_add]
          congr 1
          by_cases h13 : ((2 * u) % 3 ^ (m + 1 + k)) % 3 = 1
          · simp only [h13, ↓reduceIte]
          · simp only [h13, ↓reduceIte, sumRangeR_zero_fn]
        rw [hstep]
        have hmk_eq : m + 1 + k = (m + k) + 1 := by omega
        have hN_pos : 0 < 3 ^ (m + 1 + k) := pow3_pos_fstv _
        have h1_lt : (2 * u) % 3 ^ (m + 1 + k) < 3 ^ (m + 1 + k) := Nat.mod_lt _ hN_pos
        have h2_lt : ((2 * u) % 3 ^ (m + 1 + k)) / 3 < 3 ^ (m + k) := by
          have h3 : 3 ^ (m + 1 + k) = 3 * 3 ^ (m + k) := by rw [hmk_eq, Nat.pow_succ, Nat.mul_comm]
          omega
        have ih1 := ih (m + 1) r ((2 * u) % 3 ^ (m + 1 + k)) (by omega) h1_lt
        have ih2 := ih m r (((2 * u) % 3 ^ (m + 1 + k)) / 3) (by omega) h2_lt
        rw [← ih1]
        have hLHS_step : ofNat (fixedShiftCount (m + 1 + k) (r + 1) u) =
            ofNat (fixedShiftCount (m + 1 + k) r ((2 * u) % 3 ^ (m + 1 + k))) +
            (if ((2 * u) % 3 ^ (m + 1 + k)) % 3 = 1 then
              ofNat (fixedShiftCount (m + k) r (((2 * u) % 3 ^ (m + 1 + k)) / 3))
             else 0) := by
          rw [hmk_eq, fixedShiftCount_succ, ofNat_add]
          congr 1; split <;> rfl
        rw [hLHS_step]
        congr 1
        by_cases h13 : ((2 * u) % 3 ^ (m + 1 + k)) % 3 = 1
        · simp only [h13, ↓reduceIte]; exact ih2
        · simp only [h13, ↓reduceIte]

/-- Exact marginal collapse of `liftCount k m r` onto `fixedShiftCount m r`:
    `∑_{q < 3^k} liftCount k m r (w + q * 3^m) = fixedShiftCount m r w`! -/
theorem liftCount_marginal_eq_fixedShiftCount (k : Nat) :
    ∀ s m r w : Nat, m + r ≤ s → w < 3 ^ m →
      sumRange (3 ^ k) (fun q => liftCount k m r (w + q * 3 ^ m)) = fixedShiftCount m r w := by
  intro s
  induction s with
  | zero =>
    intro m r w hmr hw
    have hm0 : m = 0 := by omega
    have hr0 : r = 0 := by omega
    subst hm0 hr0
    have hw0 : w = 0 := by simp at hw; omega
    subst hw0
    have hR : sumRangeR (3 ^ k) (fun q => ofNat (liftCount k 0 0 (0 + q * 3 ^ 0))) = 1 := by
      have hcon : sumRangeR (3 ^ k) (fun q => ofNat (liftCount k 0 0 (0 + q * 3 ^ 0))) =
          sumRangeR (3 ^ k) (fun q => if q = 0 then (1 : EReal) else 0) := by
        apply sumRangeR_congr; intro q hq
        unfold liftCount
        rw [Nat.zero_add, Nat.pow_zero, Nat.mul_one, Nat.mod_eq_of_lt hq]
        by_cases hq0 : q = 0 <;> simp [hq0, ofNat_one, ofNat_zero]
      rw [hcon, ElemTrig.sumRangeR_ite_eq (3 ^ k) 0 _ (pow3_pos_fstv k)]
    rw [sumRangeR_ofNat_fstv, ← ofNat_one] at hR
    exact ofNat_inj_fstv hR
  | succ s ih =>
    intro m r w hmr hw
    have hsum_zero : ∀ N, sumRange N (fun _ => 0) = 0 := by
      intro N; induction N with | zero => rfl | succ N ihn => simp [sumRange, ihn]
    cases m with
    | zero =>
      cases r with
      | zero => exact ih 0 0 w (by omega) hw
      | succ r =>
        have hcon : sumRange (3 ^ k) (fun q => liftCount k 0 (r + 1) (w + q * 3 ^ 0)) =
            sumRange (3 ^ k) (fun _ => 0) := by
          have : ∀ N (f g : Nat → Nat), (∀ i, i < N → f i = g i) → sumRange N f = sumRange N g := by
            intro N f g h; induction N with | zero => rfl | succ N ihn => simp [sumRange, ihn (fun i hi => h i (by omega)), h N (by omega)]
          exact this _ _ _ fun _ _ => rfl
        rw [hcon, hsum_zero]; rfl
    | succ m =>
      cases r with
      | zero =>
        have hcon : sumRange (3 ^ k) (fun q => liftCount k (m + 1) 0 (w + q * 3 ^ (m + 1))) =
            sumRange (3 ^ k) (fun _ => 0) := by
          have : ∀ N (f g : Nat → Nat), (∀ i, i < N → f i = g i) → sumRange N f = sumRange N g := by
            intro N f g h; induction N with | zero => rfl | succ N ihn => simp [sumRange, ihn (fun i hi => h i (by omega)), h N (by omega)]
          exact this _ _ _ fun _ _ => rfl
        rw [hcon, hsum_zero]; rfl
      | succ r =>
        let M := 3 ^ (m + 1)
        let K := 3 ^ k
        let N := 3 ^ (m + 1 + k)
        have hN_eq : N = M * K := by dsimp only [N, M, K]; rw [Nat.pow_add]
        have hM_pos : 0 < M := pow3_pos_fstv (m + 1)
        have hK_pos : 0 < K := pow3_pos_fstv k
        let w' := (2 * w) % M
        let c := (2 * w) / M
        have h2w : 2 * w = w' + c * M := by
          dsimp only [w', c]
          have hdm := Nat.div_add_mod (2 * w) M
          rw [Nat.mul_comm M ((2 * w) / M)] at hdm
          omega
        have hmap : ∀ q, (2 * (w + q * M)) % N = w' + ((c + 2 * q) % K) * M := by
          intro q
          have h1 : 2 * (w + q * M) = w' + (c + 2 * q) * M := by
            rw [Nat.mul_add, h2w, Nat.add_mul, Nat.add_assoc]; congr 2; ac_rfl
          have h2 : (c + 2 * q) = (c + 2 * q) % K + K * ((c + 2 * q) / K) := by
            have := Nat.div_add_mod (c + 2 * q) K; omega
          have h3 : 2 * (w + q * M) = (w' + ((c + 2 * q) % K) * M) + N * ((c + 2 * q) / K) := by
            conv => lhs; rw [h1, h2]
            rw [Nat.add_mul, hN_eq, Nat.add_assoc]; congr 1
            have hrew : K * ((c + 2 * q) / K) * M = M * K * ((c + 2 * q) / K) := by ac_rfl
            rw [hrew]
          rw [h3, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
          have hw'_lt : w' < M := Nat.mod_lt _ hM_pos
          have hq'_lt : (c + 2 * q) % K < K := Nat.mod_lt _ hK_pos
          have : ((c + 2 * q) % K + 1) * M ≤ K * M := Nat.mul_le_mul_right M hq'_lt
          rw [hN_eq, Nat.mul_comm M K]; rw [Nat.add_mul, Nat.one_mul] at this; omega
        have hshift_bij : ∀ (f : Nat → Nat),
            sumRange K (fun q => f ((c + 2 * q) % K)) = sumRange K f := by
          intro f
          have hR : sumRangeR K (fun q => ofNat (f ((c + 2 * q) % K))) = sumRangeR K (fun q => ofNat (f q)) := by
            have hadd : sumRangeR K (fun q => ofNat (f ((c + q) % K))) = sumRangeR K (fun q => ofNat (f q)) := by
              refine ElemTrig.sumRangeR_bij K (fun q => (c + q) % K) (fun y => (y + (K - c % K)) % K)
                (fun q => ofNat (f q)) (fun _ _ => Nat.mod_lt _ hK_pos) (fun _ _ => Nat.mod_lt _ hK_pos) ?_ ?_
              · intro q hq
                rw [Nat.add_mod ((c + q) % K), Nat.mod_mod, ← Nat.add_mod]
                have hcc : c + q + (K - c % K) = q + K * (c / K + 1) := by
                  have := Nat.div_add_mod c K
                  have hcm : c % K < K := Nat.mod_lt c hK_pos
                  rw [Nat.mul_add, Nat.mul_one]; omega
                rw [hcc, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq]
              · intro y hy
                rw [Nat.add_mod c, Nat.mod_mod, ← Nat.add_mod]
                have hcc : c + (y + (K - c % K)) = y + K * (c / K + 1) := by
                  have := Nat.div_add_mod c K
                  have hcm : c % K < K := Nat.mod_lt c hK_pos
                  rw [Nat.mul_add, Nat.mul_one]; omega
                rw [hcc, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy]
            have hcon : sumRangeR K (fun q => ofNat (f ((c + 2 * q) % K))) =
                sumRangeR K (fun q => ofNat (f ((c + (2 * q) % K) % K))) :=
              sumRangeR_congr fun q _ => by rw [Nat.add_mod c (2 * q), Nat.add_mod c ((2 * q) % K), Nat.mod_mod]
            rw [hcon, sumRangeR_mul2_bij_pow3_fstv k (fun x => ofNat (f ((c + x) % K))), hadd]
          rw [sumRangeR_ofNat_fstv, sumRangeR_ofNat_fstv] at hR
          exact ofNat_inj_fstv hR
        -- Split `liftCount` via its 2-term recurrence!
        have hadd_nat : ∀ n (g h : Nat → Nat), sumRange n (fun i => g i + h i) = sumRange n g + sumRange n h := by
          intro n g h; induction n with | zero => rfl | succ n ihn => simp only [sumRange, ihn]; omega
        have hcongr_nat : ∀ n (g h : Nat → Nat), (∀ i, i < n → g i = h i) → sumRange n g = sumRange n h := by
          intro n g h hgh; induction n with | zero => rfl | succ n ihn => simp only [sumRange, ihn (fun i hi => hgh i (by omega)), hgh n (by omega)]
        have hrec : sumRange K (fun q => liftCount k (m + 1) (r + 1) (w + q * M)) =
            sumRange K (fun q => liftCount k (m + 1) r (w' + ((c + 2 * q) % K) * M)) +
            sumRange K (fun q => if (w' + ((c + 2 * q) % K) * M) % 3 = 1 then
              liftCount k m r ((w' + ((c + 2 * q) % K) * M) / 3) else 0) := by
          rw [← hadd_nat]
          apply hcongr_nat; intro q _
          change liftCount k (m + 1) r ((2 * (w + q * M)) % N) + _ = _
          rw [hmap q]
        rw [hrec, hshift_bij (fun q' => liftCount k (m + 1) r (w' + q' * M)),
            hshift_bij (fun q' => if (w' + q' * M) % 3 = 1 then liftCount k m r ((w' + q' * M) / 3) else 0)]
        have ih1 := ih (m + 1) r w' (by omega) (Nat.mod_lt _ hM_pos)
        rw [ih1]
        have hM3 : M = 3 * 3 ^ m := by dsimp only [M]; rw [Nat.pow_succ, Nat.mul_comm]
        have hmod3 : ∀ q', (w' + q' * M) % 3 = w' % 3 := fun q' => by
          rw [hM3, show q' * (3 * 3 ^ m) = 3 * (q' * 3 ^ m) by ac_rfl, Nat.add_mul_mod_self_left]
        have hdiv3 : ∀ q', (w' + q' * M) / 3 = w' / 3 + q' * 3 ^ m := fun q' => by
          rw [hM3, show q' * (3 * 3 ^ m) = 3 * (q' * 3 ^ m) by ac_rfl,
              Nat.add_mul_div_left _ _ (by decide : 0 < 3)]
        rw [fixedShiftCount_succ]
        congr 1
        by_cases hw'3 : ((2 * w) % 3 ^ (m + 1)) % 3 = 1
        · simp only [hw'3, ↓reduceIte]
          have hw'3' : w' % 3 = 1 := hw'3
          have hcon2 : sumRange K (fun q' => if (w' + q' * M) % 3 = 1 then liftCount k m r ((w' + q' * M) / 3) else 0) =
              sumRange K (fun q' => liftCount k m r (w' / 3 + q' * 3 ^ m)) :=
            hcongr_nat K _ _ fun q' _ => by rw [hmod3, hdiv3]; simp only [hw'3', ↓reduceIte]
          rw [hcon2]
          exact ih m r (w' / 3) (by omega) (by have := Nat.mod_lt (2 * w) hM_pos; dsimp only [w']; omega)
        · simp only [hw'3, ↓reduceIte]
          have hw'3' : w' % 3 ≠ 1 := hw'3
          have hcon2 : sumRange K (fun q' => if (w' + q' * M) % 3 = 1 then liftCount k m r ((w' + q' * M) / 3) else 0) =
              sumRange K (fun _ => 0) :=
            hcongr_nat K _ _ fun q' _ => by rw [hmod3]; simp only [hw'3', ↓reduceIte]
          rw [hcon2, hsum_zero]

/-- Exact total count of compositions of `s` into `k` positive parts via `fixedShiftCount`. -/
def compCount (k s : Nat) : Nat :=
  sumRange (3 ^ k) (fixedShiftCount k s)

theorem compCount_eq_binom {k s : Nat} (hk : 1 ≤ k) (hs : 1 ≤ s) :
    compCount k s = binomNat (s - 1) (k - 1) :=
  sumRange_fixedShiftCount hk hs

theorem compCount_prob_sum_le_one (k R : Nat) :
    sumRangeR R (fun s => inv (ofNat (2 ^ s)) * ofNat (compCount k s)) ≤ 1 := by
  cases k with
  | zero =>
    cases R with
    | zero => rw [sumRangeR_zero]; exact le_of_lt zero_lt_one
    | succ R =>
      rw [show R + 1 = 1 + R by omega, sumRangeR_append_fstv, sumRangeR_succ, sumRangeR_zero, EReal.zero_add]
      have h0 : inv (ofNat (2 ^ 0)) * ofNat (compCount 0 0) = 1 := by
        have hc : compCount 0 0 = 1 := rfl
        rw [hc, Nat.pow_zero, ofNat_one, EReal.mul_one]
        have := mul_inv_cancel (ne_of_lt zero_lt_one).symm; rwa [EReal.one_mul] at this
      have hrest : sumRangeR R (fun i => inv (ofNat (2 ^ (1 + i))) * ofNat (compCount 0 (1 + i))) = 0 := by
        have hz : sumRangeR R (fun i => inv (ofNat (2 ^ (1 + i))) * ofNat (compCount 0 (1 + i))) =
            sumRangeR R (fun _ => (0 : EReal)) := by
          apply sumRangeR_congr; intro i _
          have hc : compCount 0 (1 + i) = 0 := by
            unfold compCount; rw [Nat.pow_zero, sumRange, sumRange, Nat.zero_add, show 1 + i = i + 1 by omega]; rfl
          rw [hc, ofNat_zero, EReal.mul_zero]
        rw [hz, sumRangeR_zero_fn]
      rw [h0, hrest, EReal.add_zero]; exact le_refl 1
  | succ k' =>
    have hle : sumRangeR R (fun s => inv (ofNat (2 ^ s)) * ofNat (compCount (k' + 1) s)) ≤
        sumRangeR R (fun s => negBinWeight (k' + 1) s) := by
      apply sumRangeR_le; intro s _
      by_cases hs : k' + 1 ≤ s
      · rw [compCount_eq_binom (by omega) (by omega)]
        unfold negBinWeight
        simp only [hs, ↓reduceIte]; rw [EReal.mul_comm]; exact le_refl _
      · have hc0 : compCount (k' + 1) s = 0 := by
          cases s with
          | zero =>
            unfold compCount
            have : ∀ N, sumRange N (fun u => fixedShiftCount (k' + 1) 0 u) = 0 := by
              intro N; induction N with
              | zero => rfl
              | succ N ih => change sumRange N (fun u => fixedShiftCount (k' + 1) 0 u) + 0 = 0; omega
            exact this _
          | succ s' =>
            rw [compCount_eq_binom (by omega) (by omega), Nat.add_sub_cancel, Nat.add_sub_cancel]
            exact binomNat_zero_of_lt (by omega)
        rw [hc0, ofNat_zero, EReal.mul_zero]
        exact negBinWeight_nonneg (k' + 1) s
    refine le_trans hle ?_
    have hnb_sum := revComps_prob_sum_le_one_fstv (k' + 1) R
    have heq : sumRangeR R (fun s => negBinWeight (k' + 1) s) =
        sumRangeR R (fun s => inv (ofNat (2 ^ s)) * ofNat ((revComps (k' + 1) s).length)) := by
      apply sumRangeR_congr; intro s _
      by_cases hs : k' + 1 ≤ s
      · unfold negBinWeight; simp only [hs, ↓reduceIte]
        rw [revComps_length_eq_binom (by omega) (by omega), EReal.mul_comm]
      · unfold negBinWeight; simp only [hs, ↓reduceIte]
        have hlen0 : (revComps (k' + 1) s).length = 0 := by
          cases s with
          | zero => rfl
          | succ s' =>
            rw [revComps_length_eq_binom (by omega) (by omega), Nat.add_sub_cancel, Nat.add_sub_cancel]
            exact binomNat_zero_of_lt (by omega)
        rw [hlen0, ofNat_zero, EReal.mul_zero]
    rw [heq]; exact hnb_sum

/-- Marginal of `fixedShiftCount m r` onto `ℤ/3^Mℤ` (`M ≤ m`). -/
def fixedShiftMargin (M m r w : Nat) : Nat :=
  sumRange (3 ^ (m - M)) (fun q => fixedShiftCount m r (w + q * 3 ^ M))

/-- **EXACT MARGINAL CONVOLUTION IDENTITY (`fixedShiftMargin_eq_conv`)**:
    For ALL `M ≤ m`, `r : Nat`, and `w < 3 ^ M`:
      `ofNat (fixedShiftMargin M m r w) = ∑_{r₂ = 0}^r ofNat (compCount (m - M) (r - r₂)) * ofNat (fixedShiftCount M r₂ w)`! -/
theorem fixedShiftMargin_eq_conv {M m : Nat} (hMm : M ≤ m) (r w : Nat) (hw : w < 3 ^ M) :
    ofNat (fixedShiftMargin M m r w) =
      sumRangeR (r + 1) (fun r2 =>
        ofNat (compCount (m - M) (r - r2)) * ofNat (fixedShiftCount M r2 w)) := by
  have hm_eq : m = M + (m - M) := by omega
  generalize hk : m - M = k at hm_eq ⊢
  subst hm_eq
  unfold fixedShiftMargin
  rw [Nat.add_sub_cancel_left]
  rw [← sumRangeR_ofNat_fstv]
  have h1 : sumRangeR (3 ^ k) (fun q => ofNat (fixedShiftCount (M + k) r (w + q * 3 ^ M))) =
      sumRangeR (3 ^ k) (fun q => sumRangeR (r + 1) (fun r2 =>
        liftMeasureConv (fun x => ofNat (fixedShiftCount k (r - r2) x)) k M r2 (w + q * 3 ^ M))) := by
    apply sumRangeR_congr; intro q hq
    have hlt : w + q * 3 ^ M < 3 ^ (M + k) := by
      have h1 : (q + 1) * 3 ^ M ≤ 3 ^ k * 3 ^ M := Nat.mul_le_mul_right (3 ^ M) hq
      rw [Nat.add_mul, Nat.one_mul] at h1
      rw [Nat.pow_add, Nat.mul_comm (3 ^ M) (3 ^ k)]; omega
    exact fixedShiftCount_eq_sum_liftMeasureConv k (M + r) M r (w + q * 3 ^ M) (Nat.le_refl _) hlt
  rw [h1, sumRangeR_swap]
  apply sumRangeR_congr; intro r2 _
  -- Evaluate `∑_{q < 3^k} liftMeasureConv q_fn k M r2 (w + q * 3^M)`!
  let q_fn : Nat → EReal := fun x => ofNat (fixedShiftCount k (r - r2) x)
  have hinner : sumRangeR (3 ^ k) (fun q => liftMeasureConv q_fn k M r2 (w + q * 3 ^ M)) =
      ofNat (compCount k (r - r2)) * ofNat (fixedShiftCount M r2 w) := by
    unfold liftMeasureConv
    rw [sumRangeR_swap]
    have hswap2 : sumRangeR (3 ^ (M + k)) (fun v =>
          sumRangeR (3 ^ k) (fun q => sumRangeR (3 ^ (M + k)) (fun y =>
            if (v + y) % 3 ^ (M + k) = (w + q * 3 ^ M) % 3 ^ (M + k) then
              ofNat (liftCount k M r2 v) * shiftedMeasure q_fn k M r2 y
            else 0))) =
        sumRangeR (3 ^ (M + k)) (fun v =>
          if v % 3 ^ M = w then ofNat (liftCount k M r2 v) * sumRangeR (3 ^ k) q_fn else 0) := by
      apply sumRangeR_congr; intro v hv
      rw [sumRangeR_swap]
      have hy_step : sumRangeR (3 ^ (M + k)) (fun y =>
            sumRangeR (3 ^ k) (fun q =>
              if (v + y) % 3 ^ (M + k) = (w + q * 3 ^ M) % 3 ^ (M + k) then
                ofNat (liftCount k M r2 v) * shiftedMeasure q_fn k M r2 y
              else 0)) =
          sumRangeR (3 ^ (M + k)) (fun y =>
            if v % 3 ^ M = w then ofNat (liftCount k M r2 v) * shiftedMeasure q_fn k M r2 y else 0) := by
        apply sumRangeR_congr; intro y hy
        by_cases hy0 : y % 3 ^ M = 0
        · -- Since `y % 3^M = 0`, `(v + y) % 3^M = v % 3^M`.
          have hN_eq : 3 ^ (M + k) = 3 ^ M * 3 ^ k := Nat.pow_add 3 M k
          have hvy_mod : ((v + y) % 3 ^ (M + k)) % 3 ^ M = v % 3 ^ M := by
            have hd : 3 ^ M ∣ 3 ^ (M + k) := ⟨3 ^ k, hN_eq⟩
            rw [Nat.mod_mod_of_dvd _ hd, Nat.add_mod, hy0, Nat.add_zero, Nat.mod_mod]
          by_cases hvw : v % 3 ^ M = w
          · simp only [hvw, ↓reduceIte]
            let q0 := ((v + y) % 3 ^ (M + k)) / 3 ^ M
            have hq0_lt : q0 < 3 ^ k := by
              have hlt : (v + y) % 3 ^ (M + k) < 3 ^ M * 3 ^ k := by
                have h1 := Nat.mod_lt (v + y) (pow3_pos_fstv (M + k))
                rwa [← hN_eq]
              exact Nat.div_lt_of_lt_mul hlt
            have hq0_eq : (v + y) % 3 ^ (M + k) = w + q0 * 3 ^ M := by
              have hdm := Nat.div_add_mod ((v + y) % 3 ^ (M + k)) (3 ^ M)
              rw [hvy_mod, hvw] at hdm
              dsimp only [q0]; rw [Nat.mul_comm]; omega
            have hq_iff : ∀ q, q < 3 ^ k →
                ((v + y) % 3 ^ (M + k) = (w + q * 3 ^ M) % 3 ^ (M + k) ↔ q = q0) := fun q hq => by
              have hlt : w + q * 3 ^ M < 3 ^ (M + k) := by
                have h1 : (q + 1) * 3 ^ M ≤ 3 ^ k * 3 ^ M := Nat.mul_le_mul_right (3 ^ M) hq
                rw [Nat.add_mul, Nat.one_mul] at h1; rw [hN_eq, Nat.mul_comm (3 ^ M) (3 ^ k)]; omega
              rw [Nat.mod_eq_of_lt hlt, hq0_eq]
              constructor
              · intro heq
                have hmul : q0 * 3 ^ M = q * 3 ^ M := by omega
                exact (Nat.eq_of_mul_eq_mul_right (pow3_pos_fstv M) hmul).symm
              · intro heq; rw [heq]
            have hc : sumRangeR (3 ^ k) (fun q =>
                  if (v + y) % 3 ^ (M + k) = (w + q * 3 ^ M) % 3 ^ (M + k) then
                    ofNat (liftCount k M r2 v) * shiftedMeasure q_fn k M r2 y
                  else 0) =
                sumRangeR (3 ^ k) (fun q =>
                  if q = q0 then ofNat (liftCount k M r2 v) * shiftedMeasure q_fn k M r2 y else 0) :=
              sumRangeR_congr fun q hq => by
                by_cases hqq : q = q0
                · rw [ite_eq_left_iff.mpr (fun hn => absurd ((hq_iff q hq).mpr hqq) hn),
                      ite_eq_left_iff.mpr (fun hn => absurd hqq hn)]
                · rw [ite_eq_right_iff.mpr (fun h => absurd ((hq_iff q hq).mp h) hqq),
                      ite_eq_right_iff.mpr (fun h => absurd h hqq)]
            rw [hc, ElemTrig.sumRangeR_ite_eq (3 ^ k) q0 _ hq0_lt]
          · simp only [hvw, ↓reduceIte]
            have hz : sumRangeR (3 ^ k) (fun q =>
                  if (v + y) % 3 ^ (M + k) = (w + q * 3 ^ M) % 3 ^ (M + k) then
                    ofNat (liftCount k M r2 v) * shiftedMeasure q_fn k M r2 y
                  else 0) = sumRangeR (3 ^ k) (fun _ => (0 : EReal)) :=
              sumRangeR_congr fun q hq => by
                have hne : (v + y) % 3 ^ (M + k) ≠ (w + q * 3 ^ M) % 3 ^ (M + k) := by
                  intro heq
                  have hlt : w + q * 3 ^ M < 3 ^ (M + k) := by
                    have h1 : (q + 1) * 3 ^ M ≤ 3 ^ k * 3 ^ M := Nat.mul_le_mul_right (3 ^ M) hq
                    rw [Nat.add_mul, Nat.one_mul] at h1; rw [hN_eq, Nat.mul_comm (3 ^ M) (3 ^ k)]; omega
                  rw [Nat.mod_eq_of_lt hlt] at heq
                  have hm := congrArg (· % 3 ^ M) heq
                  rw [hvy_mod, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hw] at hm
                  exact hvw hm
                simp only [hne, ↓reduceIte]
            rw [hz, sumRangeR_zero_fn]
        · have hsh0 : shiftedMeasure q_fn k M r2 y = 0 := by
            unfold shiftedMeasure; simp only [hy0, ↓reduceIte]
          rw [hsh0, EReal.mul_zero]
          have hz : sumRangeR (3 ^ k) (fun q =>
                if (v + y) % 3 ^ (M + k) = (w + q * 3 ^ M) % 3 ^ (M + k) then (0 : EReal) else 0) =
              sumRangeR (3 ^ k) (fun _ => (0 : EReal)) :=
            sumRangeR_congr fun _ _ => by split <;> rfl
          rw [hz, sumRangeR_zero_fn]; split <;> rfl
      rw [hy_step]
      by_cases hvw : v % 3 ^ M = w
      · simp only [hvw, ↓reduceIte, sumRangeR_mul_left, shiftedMeasure_sum]
      · simp only [hvw, ↓reduceIte, sumRangeR_zero_fn]
    rw [hswap2]
    have hN_swap : 3 ^ (M + k) = 3 ^ k * 3 ^ M := by rw [Nat.pow_add, Nat.mul_comm]
    rw [hN_swap, sumRangeR_mul_decomp_fstv (3 ^ k) (3 ^ M)]
    have hsel : sumRangeR (3 ^ M) (fun a => sumRangeR (3 ^ k) (fun t =>
          if (a + t * 3 ^ M) % 3 ^ M = w then ofNat (liftCount k M r2 (a + t * 3 ^ M)) * sumRangeR (3 ^ k) q_fn else 0)) =
        sumRangeR (3 ^ M) (fun a => if a = w then
          sumRangeR (3 ^ k) (fun t => ofNat (liftCount k M r2 (w + t * 3 ^ M))) * sumRangeR (3 ^ k) q_fn else 0) := by
      apply sumRangeR_congr; intro a ha
      by_cases haw : a = w
      · subst haw; simp only [↓reduceIte]
        rw [← sumRangeR_mul_right]
        apply sumRangeR_congr; intro t _
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]; simp only [↓reduceIte]
      · simp only [haw, ↓reduceIte]
        have hz : sumRangeR (3 ^ k) (fun t =>
              if (a + t * 3 ^ M) % 3 ^ M = w then ofNat (liftCount k M r2 (a + t * 3 ^ M)) * sumRangeR (3 ^ k) q_fn else 0) =
            sumRangeR (3 ^ k) (fun _ => (0 : EReal)) :=
          sumRangeR_congr fun t _ => by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]; simp only [haw, ↓reduceIte]
        rw [hz, sumRangeR_zero_fn]
    rw [hsel, ElemTrig.sumRangeR_ite_eq (3 ^ M) w _ hw, sumRangeR_ofNat_fstv,
        liftCount_marginal_eq_fixedShiftCount k (M + r2) M r2 w (Nat.le_refl _) hw]
    dsimp only [q_fn]; rw [sumRangeR_ofNat_fstv, EReal.mul_comm]; rfl
  exact hinner

/-! ### Part 2: Finite-Truncation Fixed-Shift 3-Adic TV, Subadditivity & Unconditional Decay -/

/-- Single-shift 3-adic total variation between `fixedShiftCount m r` and its lifted `M`-marginal (`M ≤ m`). -/
noncomputable def syrFixedTVAt (M m r : Nat) : EReal :=
  inv (ofNat (2 ^ r)) *
    sumRangeR (3 ^ m) (fun u =>
      (ofNat (fixedShiftCount m r u) -
       ofNat (fixedShiftMargin M m r (u % 3 ^ M)) / ofNat (3 ^ (m - M))).abs)

/-- Finite-truncation (`r < R`) `NegBin`-averaged fixed-shift 3-adic total variation from scale `M` to `m`. -/
noncomputable def syrFixedTVTrunc (M m R : Nat) : EReal :=
  sumRangeR R (fun r => syrFixedTVAt M m r)

theorem syrFixedTVAt_nonneg (M m r : Nat) : 0 ≤ syrFixedTVAt M m r :=
  mul_nonneg (inv_nonneg (ofNat_nonneg _)) (sumRangeR_nonneg fun _ _ => abs_nonneg _)

theorem syrFixedTVTrunc_nonneg (M m R : Nat) : 0 ≤ syrFixedTVTrunc M m R :=
  sumRangeR_nonneg fun _ _ => syrFixedTVAt_nonneg _ _ _

theorem syrFixedTVTrunc_self (m R : Nat) : syrFixedTVTrunc m m R = 0 := by
  unfold syrFixedTVTrunc
  have hz : sumRangeR R (fun r => syrFixedTVAt m m r) = sumRangeR R (fun _ => (0 : EReal)) := by
    apply sumRangeR_congr; intro r _
    unfold syrFixedTVAt
    have hinner : sumRangeR (3 ^ m) (fun u =>
          (ofNat (fixedShiftCount m r u) -
           ofNat (fixedShiftMargin m m r (u % 3 ^ m)) / ofNat (3 ^ (m - m))).abs) =
        sumRangeR (3 ^ m) (fun _ => (0 : EReal)) := by
      apply sumRangeR_congr; intro u hu
      have hm : fixedShiftMargin m m r (u % 3 ^ m) = fixedShiftCount m r u := by
        unfold fixedShiftMargin
        rw [Nat.sub_self, Nat.pow_zero, sumRange, sumRange, Nat.zero_add, Nat.zero_mul, Nat.add_zero, Nat.mod_eq_of_lt hu]
      rw [hm, Nat.sub_self, Nat.pow_zero, ofNat_one]
      have hdiv1 : ofNat (fixedShiftCount m r u) / (1 : EReal) = ofNat (fixedShiftCount m r u) := by
        rw [div_eq_mul_inv]
        have := mul_inv_cancel (ne_of_lt zero_lt_one).symm; rw [EReal.one_mul] at this; rw [this, EReal.mul_one]
      rw [hdiv1]
      have hsub0 : ofNat (fixedShiftCount m r u) - ofNat (fixedShiftCount m r u) = 0 := by grind
      rw [hsub0, abs_zero_fstv]
    rw [hinner, sumRangeR_zero_fn, EReal.mul_zero]
  rw [hz, sumRangeR_zero_fn]

/-- **EXACT FINITE-TRUNCATION SUBADDITIVITY (`syrFixedTVTrunc_triangle`)**:
    For ALL `m0 ≤ m1 ≤ m2` and EVERY finite truncation `R : Nat`:
      `syrFixedTVTrunc m0 m2 R ≤ syrFixedTVTrunc m0 m1 R + syrFixedTVTrunc m1 m2 R`! -/
theorem syrFixedTVTrunc_triangle {m0 m1 m2 : Nat} (h01 : m0 ≤ m1) (h12 : m1 ≤ m2) (R : Nat) :
    syrFixedTVTrunc m0 m2 R ≤ syrFixedTVTrunc m0 m1 R + syrFixedTVTrunc m1 m2 R := by
  let d1 := m1 - m0
  let d2 := m2 - m1
  have hm1_eq : m1 = m0 + d1 := by omega
  have hm2_eq : m2 = m1 + d2 := by omega
  have hd_add : m2 - m0 = d1 + d2 := by omega
  -- Step 1: Pointwise triangle inequality for each `r < R`:
  -- `syrFixedTVAt m0 m2 r ≤ syrFixedTVAt m1 m2 r + projTerm r`.
  have hpoint : ∀ r, syrFixedTVAt m0 m2 r ≤ syrFixedTVAt m1 m2 r +
      inv (ofNat (2 ^ r)) * sumRangeR (3 ^ m1) (fun v =>
        (ofNat (fixedShiftMargin m1 m2 r v) -
         ofNat (fixedShiftMargin m0 m2 r (v % 3 ^ m0)) / ofNat (3 ^ d1)).abs) := by
    intro r
    unfold syrFixedTVAt
    rw [← EReal.mul_add]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg (ofNat_nonneg _))
    -- Decompose `u < 3^m2` as `u = v + q * 3^m1` (`v < 3^m1, q < 3^d2`).
    have hpow_split : ofNat (3 ^ (m2 - m0)) = ofNat (3 ^ d1) * ofNat (3 ^ d2) := by
      rw [← ofNat_mul, ← Nat.pow_add, hd_add]
    have htri : sumRangeR (3 ^ m2) (fun u =>
          (ofNat (fixedShiftCount m2 r u) -
           ofNat (fixedShiftMargin m0 m2 r (u % 3 ^ m0)) / ofNat (3 ^ (m2 - m0))).abs) ≤
        sumRangeR (3 ^ m2) (fun u =>
          (ofNat (fixedShiftCount m2 r u) -
           ofNat (fixedShiftMargin m1 m2 r (u % 3 ^ m1)) / ofNat (3 ^ d2)).abs) +
        sumRangeR (3 ^ m2) (fun u =>
          (ofNat (fixedShiftMargin m1 m2 r (u % 3 ^ m1)) / ofNat (3 ^ d2) -
           ofNat (fixedShiftMargin m0 m2 r (u % 3 ^ m0)) / ofNat (3 ^ (m2 - m0))).abs) := by
      rw [← sumRangeR_add]
      apply sumRangeR_le; intro u _
      have hre : ofNat (fixedShiftCount m2 r u) -
            ofNat (fixedShiftMargin m0 m2 r (u % 3 ^ m0)) / ofNat (3 ^ (m2 - m0)) =
          (ofNat (fixedShiftCount m2 r u) -
            ofNat (fixedShiftMargin m1 m2 r (u % 3 ^ m1)) / ofNat (3 ^ d2)) +
          (ofNat (fixedShiftMargin m1 m2 r (u % 3 ^ m1)) / ofNat (3 ^ d2) -
            ofNat (fixedShiftMargin m0 m2 r (u % 3 ^ m0)) / ofNat (3 ^ (m2 - m0))) := by grind
      rw [hre]; exact abs_add_le _ _
    refine le_trans htri ?_
    apply EReal.add_le_add (le_refl _)
    -- Collapse the second sum over `q < 3^d2`!
    have hN2 : 3 ^ m2 = 3 ^ d2 * 3 ^ m1 := by rw [hm2_eq, Nat.pow_add, Nat.mul_comm]
    rw [hN2, sumRangeR_mul_decomp_fstv (3 ^ d2) (3 ^ m1)]
    apply le_of_eq_fstv
    apply sumRangeR_congr; intro v hv
    have hconst : sumRangeR (3 ^ d2) (fun q =>
          (ofNat (fixedShiftMargin m1 m2 r ((v + q * 3 ^ m1) % 3 ^ m1)) / ofNat (3 ^ d2) -
           ofNat (fixedShiftMargin m0 m2 r ((v + q * 3 ^ m1) % 3 ^ m0)) / ofNat (3 ^ (m2 - m0))).abs) =
        sumRangeR (3 ^ d2) (fun _ =>
          inv (ofNat (3 ^ d2)) *
            (ofNat (fixedShiftMargin m1 m2 r v) -
             ofNat (fixedShiftMargin m0 m2 r (v % 3 ^ m0)) / ofNat (3 ^ d1)).abs) := by
      apply sumRangeR_congr; intro q _
      have hm1 : (v + q * 3 ^ m1) % 3 ^ m1 = v := by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv]
      have hm0 : (v + q * 3 ^ m1) % 3 ^ m0 = v % 3 ^ m0 := by
        have hd : 3 ^ m0 ∣ 3 ^ m1 := ⟨3 ^ d1, by rw [hm1_eq, Nat.pow_add]⟩
        rw [← Nat.mod_mod_of_dvd _ hd, hm1]
      rw [hm1, hm0]
      have hd1_pos : (0 : EReal) < ofNat (3 ^ d1) := ofNat_pos (pow3_pos_fstv d1)
      have hd2_pos : (0 : EReal) < ofNat (3 ^ d2) := ofNat_pos (pow3_pos_fstv d2)
      have hcd1 := mul_inv_cancel (ne_of_lt hd1_pos).symm
      have hcd2 := mul_inv_cancel (ne_of_lt hd2_pos).symm
      have hcd12 := mul_inv_cancel (ne_of_lt (mul_pos hd1_pos hd2_pos)).symm
      have hinv12 : inv (ofNat (3 ^ d1) * ofNat (3 ^ d2)) = inv (ofNat (3 ^ d1)) * inv (ofNat (3 ^ d2)) := by grind
      have hfact : ofNat (fixedShiftMargin m1 m2 r v) / ofNat (3 ^ d2) -
            ofNat (fixedShiftMargin m0 m2 r (v % 3 ^ m0)) / ofNat (3 ^ (m2 - m0)) =
          inv (ofNat (3 ^ d2)) *
            (ofNat (fixedShiftMargin m1 m2 r v) -
             ofNat (fixedShiftMargin m0 m2 r (v % 3 ^ m0)) / ofNat (3 ^ d1)) := by
        rw [hpow_split, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, hinv12]; grind
      rw [hfact, abs_mul, abs_of_nonneg (inv_nonneg (le_of_lt hd2_pos))]
    rw [hconst, sumRangeR_const]
    have hd2_pos : (0 : EReal) < ofNat (3 ^ d2) := ofNat_pos (pow3_pos_fstv d2)
    have hcd2 := mul_inv_cancel (ne_of_lt hd2_pos).symm
    grind
  -- Step 2: Bound `projTerm r` via `fixedShiftMargin_eq_conv`!
  have hproj_le : ∀ r,
      inv (ofNat (2 ^ r)) * sumRangeR (3 ^ m1) (fun v =>
        (ofNat (fixedShiftMargin m1 m2 r v) -
         ofNat (fixedShiftMargin m0 m2 r (v % 3 ^ m0)) / ofNat (3 ^ d1)).abs) ≤
      sumRangeR (r + 1) (fun r2 =>
        (inv (ofNat (2 ^ (r - r2))) * ofNat (compCount d2 (r - r2))) * syrFixedTVAt m0 m1 r2) := by
    intro r
    have hinner : sumRangeR (3 ^ m1) (fun v =>
          (ofNat (fixedShiftMargin m1 m2 r v) -
           ofNat (fixedShiftMargin m0 m2 r (v % 3 ^ m0)) / ofNat (3 ^ d1)).abs) ≤
        sumRangeR (3 ^ m1) (fun v =>
          sumRangeR (r + 1) (fun r2 =>
            ofNat (compCount d2 (r - r2)) *
              (ofNat (fixedShiftCount m1 r2 v) -
               ofNat (fixedShiftMargin m0 m1 r2 (v % 3 ^ m0)) / ofNat (3 ^ d1)).abs)) := by
      apply sumRangeR_le; intro v hv
      have hconv1 := fixedShiftMargin_eq_conv h12 r v hv
      -- Also expand `fixedShiftMargin m0 m2 r (v % 3^m0)` as convolution of `compCount d2` with `fixedShiftMargin m0 m1`!
      have hconv0 : ofNat (fixedShiftMargin m0 m2 r (v % 3 ^ m0)) =
          sumRangeR (r + 1) (fun r2 =>
            ofNat (compCount d2 (r - r2)) * ofNat (fixedShiftMargin m0 m1 r2 (v % 3 ^ m0))) := by
        have hmar_split : fixedShiftMargin m0 m2 r (v % 3 ^ m0) =
            sumRange (3 ^ d1) (fun q1 => fixedShiftMargin m1 m2 r (v % 3 ^ m0 + q1 * 3 ^ m0)) := by
          unfold fixedShiftMargin
          rw [hd_add, Nat.pow_add, Nat.mul_comm (3 ^ d1) (3 ^ d2), sumRange_mul_decomp_fstv (3 ^ d2) (3 ^ d1)]
          have hcongr : ∀ N (f g : Nat → Nat), (∀ i, i < N → f i = g i) → sumRange N f = sumRange N g := by
            intro N f g h; induction N with | zero => rfl | succ N ih => simp [sumRange, ih (fun i hi => h i (by omega)), h N (by omega)]
          apply hcongr; intro q1 _; apply hcongr; intro q2 _
          congr 1; rw [hm1_eq, Nat.pow_add, Nat.add_mul, Nat.add_assoc]; congr 2; ac_rfl
        rw [hmar_split, ← sumRangeR_ofNat_fstv]
        have hstep1 : sumRangeR (3 ^ d1) (fun q1 => ofNat (fixedShiftMargin m1 m2 r (v % 3 ^ m0 + q1 * 3 ^ m0))) =
            sumRangeR (3 ^ d1) (fun q1 => sumRangeR (r + 1) (fun r2 =>
              ofNat (compCount d2 (r - r2)) * ofNat (fixedShiftCount m1 r2 (v % 3 ^ m0 + q1 * 3 ^ m0)))) := by
          apply sumRangeR_congr; intro q1 hq1
          have hlt1 : v % 3 ^ m0 + q1 * 3 ^ m0 < 3 ^ m1 := by
            have hv0 : v % 3 ^ m0 < 3 ^ m0 := Nat.mod_lt _ (pow3_pos_fstv m0)
            have h1 : (q1 + 1) * 3 ^ m0 ≤ 3 ^ d1 * 3 ^ m0 := Nat.mul_le_mul_right (3 ^ m0) hq1
            rw [Nat.add_mul, Nat.one_mul] at h1; rw [hm1_eq, Nat.pow_add, Nat.mul_comm (3 ^ m0) (3 ^ d1)]; omega
          exact fixedShiftMargin_eq_conv h12 r _ hlt1
        rw [hstep1, sumRangeR_swap]
        apply sumRangeR_congr; intro r2 _
        rw [sumRangeR_mul_left, sumRangeR_ofNat_fstv]; rfl
      rw [hconv1, hconv0, div_eq_mul_inv, ← sumRangeR_mul_right, ← sumRangeR_sub]
      refine le_trans (sumRangeR_abs_le_fstv (r + 1) _) (sumRangeR_le fun r2 _ => ?_)
      have hfact : ofNat (compCount d2 (r - r2)) * ofNat (fixedShiftCount m1 r2 v) -
            ofNat (compCount d2 (r - r2)) * ofNat (fixedShiftMargin m0 m1 r2 (v % 3 ^ m0)) * inv (ofNat (3 ^ d1)) =
          ofNat (compCount d2 (r - r2)) *
            (ofNat (fixedShiftCount m1 r2 v) -
             ofNat (fixedShiftMargin m0 m1 r2 (v % 3 ^ m0)) / ofNat (3 ^ d1)) := by
        rw [div_eq_mul_inv]; grind
      rw [hfact, abs_mul, abs_of_nonneg (ofNat_nonneg _)]; exact le_refl _
    have hmul := mul_le_mul_of_nonneg_left hinner (inv_nonneg (ofNat_nonneg (2 ^ r)))
    refine le_trans hmul ?_
    rw [sumRangeR_swap, ← sumRangeR_mul_left]
    apply le_of_eq_fstv
    apply sumRangeR_congr; intro r2 hr2
    rw [sumRangeR_mul_left]
    unfold syrFixedTVAt
    have hpow2 : ofNat (2 ^ r) = ofNat (2 ^ (r - r2)) * ofNat (2 ^ r2) := by
      rw [← ofNat_mul, ← Nat.pow_add, show r - r2 + r2 = r by omega]
    have hp1 : (0 : EReal) < ofNat (2 ^ (r - r2)) := ofNat_pos (pow2_pos_fstv _)
    have hp2 : (0 : EReal) < ofNat (2 ^ r2) := ofNat_pos (pow2_pos_fstv _)
    have hc1 := mul_inv_cancel (ne_of_lt hp1).symm
    have hc2 := mul_inv_cancel (ne_of_lt hp2).symm
    have hc12 := mul_inv_cancel (ne_of_lt (mul_pos hp1 hp2)).symm
    have hinv_p : inv (ofNat (2 ^ r)) = inv (ofNat (2 ^ (r - r2))) * inv (ofNat (2 ^ r2)) := by
      rw [hpow2]; grind
    rw [hinv_p]; grind
  -- Step 3: Sum over `r < R` and swap the triangular sum `r2 ≤ r < R`!
  have hsum_step : syrFixedTVTrunc m0 m2 R ≤
      syrFixedTVTrunc m1 m2 R +
      sumRangeR R (fun r => sumRangeR (r + 1) (fun r2 =>
        (inv (ofNat (2 ^ (r - r2))) * ofNat (compCount d2 (r - r2))) * syrFixedTVAt m0 m1 r2)) := by
    unfold syrFixedTVTrunc
    rw [← sumRangeR_add]
    exact sumRangeR_le fun r _ => le_trans (hpoint r) (EReal.add_le_add (le_refl _) (hproj_le r))
  refine le_trans hsum_step ?_
  rw [EReal.add_comm (syrFixedTVTrunc m0 m1 R) (syrFixedTVTrunc m1 m2 R)]
  apply EReal.add_le_add (le_refl _)
  -- Swap triangular sum: `∑_{r < R} ∑_{r2 ≤ r} f(r - r2) * g(r2) = ∑_{r2 < R} (∑_{s < R - r2} f(s)) * g(r2)`!
  have htri_swap : ∀ (N : Nat) (f g : Nat → EReal),
      sumRangeR N (fun r => sumRangeR (r + 1) (fun r2 => f (r - r2) * g r2)) =
        sumRangeR N (fun r2 => sumRangeR (N - r2) (fun s => f s) * g r2) := by
    intro N f g
    induction N with
    | zero => rw [sumRangeR_zero, sumRangeR_zero]
    | succ N ih =>
      rw [sumRangeR_succ, ih, sumRangeR_succ, Nat.sub_self, ← EReal.add_assoc, ← sumRangeR_add]
      have h1 : sumRangeR (N + 1 - N) (fun s => f s) = f 0 := by
        rw [show N + 1 - N = 1 by omega, sumRangeR_succ, sumRangeR_zero, EReal.zero_add]
      rw [sumRangeR_succ, h1]
      congr 1
      apply sumRangeR_congr; intro r2 hr2
      rw [show N + 1 - r2 = (N - r2) + 1 by omega, sumRangeR_succ, EReal.add_mul]
  rw [htri_swap R (fun s => inv (ofNat (2 ^ s)) * ofNat (compCount d2 s)) (fun r2 => syrFixedTVAt m0 m1 r2)]
  unfold syrFixedTVTrunc
  apply sumRangeR_le; intro r2 _
  have hm := mul_le_mul_of_nonneg_right (compCount_prob_sum_le_one d2 (R - r2)) (syrFixedTVAt_nonneg m0 m1 r2)
  rwa [EReal.one_mul] at hm

/-- Exact finite-step telescoping of `syrFixedTVTrunc`:
    `syrFixedTVTrunc M (M + d) R ≤ ∑_{i < d} syrFixedTVTrunc (M + i) (M + i + 1) R`! -/
theorem syrFixedTVTrunc_telescope (M d R : Nat) :
    syrFixedTVTrunc M (M + d) R ≤
      sumRangeR d (fun i => syrFixedTVTrunc (M + i) (M + i + 1) R) := by
  induction d with
  | zero => rw [Nat.add_zero, syrFixedTVTrunc_self, sumRangeR_zero]; exact le_refl 0
  | succ d ih =>
    rw [sumRangeR_succ, ← Nat.add_assoc]
    exact le_trans (syrFixedTVTrunc_triangle (by omega : M ≤ M + d) (by omega : M + d ≤ M + d + 1) R)
      (EReal.add_le_add ih (le_refl _))

/-! ### Part 2B: Single-Shell Projection Operator `shellDiff`, Exact DFT & Height-Truncated Parseval -/

/-- Single-shell difference operator on `ℤ/3^(n + 1)ℤ`:
    `shellDiff n f u = f u - (1/3) ∑_{j < 3} f (u % 3^n + j * 3^n)`. -/
noncomputable def shellDiff (n : Nat) (f : Nat → EReal) (u : Nat) : EReal :=
  f u - sumRangeR 3 (fun j => f (u % 3 ^ n + j * 3 ^ n)) / ofNat 3

private theorem shellDiff_add (n : Nat) (f g : Nat → EReal) (u : Nat) :
    shellDiff n (fun x => f x + g x) u = shellDiff n f u + shellDiff n g u := by
  unfold shellDiff
  rw [sumRangeR_add, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]; grind

private theorem shellDiff_sumRangeR (n M : Nat) (F : Nat → Nat → EReal) (u : Nat) :
    shellDiff n (fun x => sumRangeR M (fun i => F i x)) u =
      sumRangeR M (fun i => shellDiff n (F i) u) := by
  induction M with
  | zero =>
    unfold shellDiff; dsimp only
    rw [sumRangeR_zero, sumRangeR_zero]
    have hz : sumRangeR 3 (fun j => sumRangeR 0 (fun i => F i (u % 3 ^ n + j * 3 ^ n))) = 0 := by
      rw [sumRangeR_congr (g := fun _ => (0 : EReal)) (fun _ _ => sumRangeR_zero _), sumRangeR_zero_fn]
    rw [hz, div_eq_mul_inv, EReal.zero_mul]; grind
  | succ M ih =>
    rw [sumRangeR_succ, ← ih]
    have hcon : (fun x => sumRangeR (M + 1) (fun i => F i x)) =
        (fun x => sumRangeR M (fun i => F i x) + F M x) := by
      funext x; exact sumRangeR_succ M _
    rw [hcon, shellDiff_add]

private theorem shellDiff_sub (n : Nat) (f g : Nat → EReal) (u : Nat) :
    shellDiff n (fun x => f x - g x) u = shellDiff n f u - shellDiff n g u := by
  unfold shellDiff
  rw [sumRangeR_sub, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]; grind

private theorem shellDiff_l1_le_two_sum {n : Nat} {f : Nat → EReal} (hf : ∀ u, 0 ≤ f u) :
    sumRangeR (3 ^ (n + 1)) (fun u => (shellDiff n f u).abs) ≤
      ofNat 2 * sumRangeR (3 ^ (n + 1)) f := by
  have h1 : sumRangeR (3 ^ (n + 1)) (fun u => (shellDiff n f u).abs) ≤
      sumRangeR (3 ^ (n + 1)) f +
      sumRangeR (3 ^ (n + 1)) (fun u => sumRangeR 3 (fun j => f (u % 3 ^ n + j * 3 ^ n)) / ofNat 3) := by
    rw [← sumRangeR_add]
    apply sumRangeR_le; intro u _
    unfold shellDiff
    have havg_nn : 0 ≤ sumRangeR 3 (fun j => f (u % 3 ^ n + j * 3 ^ n)) / ofNat 3 :=
      div_nonneg (sumRangeR_nonneg fun _ _ => hf _) (ofNat_nonneg 3)
    have htri := abs_add_le (f u) (-(sumRangeR 3 (fun j => f (u % 3 ^ n + j * 3 ^ n)) / ofNat 3))
    rw [abs_neg, abs_of_nonneg (hf u), abs_of_nonneg havg_nn] at htri
    have hsub : f u - sumRangeR 3 (fun j => f (u % 3 ^ n + j * 3 ^ n)) / ofNat 3 =
        f u + -(sumRangeR 3 (fun j => f (u % 3 ^ n + j * 3 ^ n)) / ofNat 3) := by grind
    rwa [hsub]
  refine le_trans h1 ?_
  have havg_sum : sumRangeR (3 ^ (n + 1)) (fun u => sumRangeR 3 (fun j => f (u % 3 ^ n + j * 3 ^ n)) / ofNat 3) =
      sumRangeR (3 ^ (n + 1)) f := by
    have hN : 3 ^ (n + 1) = 3 * 3 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hN, sumRangeR_mul_decomp_fstv 3 (3 ^ n), sumRangeR_mul_decomp_fstv 3 (3 ^ n)]
    apply sumRangeR_congr; intro w hw
    have hcon : sumRangeR 3 (fun t => sumRangeR 3 (fun j => f ((w + t * 3 ^ n) % 3 ^ n + j * 3 ^ n)) / ofNat 3) =
        sumRangeR 3 (fun _ => sumRangeR 3 (fun j => f (w + j * 3 ^ n)) / ofNat 3) :=
      sumRangeR_congr fun t _ => by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hw]
    rw [hcon, sumRangeR_const, div_eq_mul_inv]
    have h3p : (0 : EReal) < ofNat 3 := ofNat_pos (by decide : 0 < 3)
    have hc3 := mul_inv_cancel (ne_of_lt h3p).symm
    grind
  rw [havg_sum]
  have h2e : (ofNat 2 : EReal) = 2 := rfl
  rw [h2e]; grind

/-- Exact DFT of `shellDiff n f`: kills all multiples of `3` and preserves all `3 ∤ ξ`! -/
theorem dft_shellDiff_eq (n : Nat) (f : Nat → EReal) (ξ : Nat) :
    dft (3 ^ (n + 1)) (shellDiff n f) ξ =
      if ξ % 3 = 0 then 0 else dft (3 ^ (n + 1)) f ξ := by
  let N := 3 ^ (n + 1)
  let M := 3 ^ n
  have hM_pos : 0 < M := pow3_pos_fstv n
  have hN_pos : 0 < N := pow3_pos_fstv (n + 1)
  have hN_eq : N = 3 * M := by dsimp only [N, M]; rw [Nat.pow_succ, Nat.mul_comm]
  let avg : Nat → EReal := fun u => sumRangeR 3 (fun j => f (u % M + j * M)) / ofNat 3
  have hlin : dft N (shellDiff n f) ξ = dft N f ξ - dft N avg ξ := by
    unfold dft shellDiff
    apply EComplex.ext
    · rw [sub_re, sumRangeC_re, sumRangeC_re, sumRangeC_re, ← sumRangeR_sub]
      apply sumRangeR_congr; intro u _; dsimp only [avg, scale]; grind
    · rw [sub_im, sumRangeC_im, sumRangeC_im, sumRangeC_im, ← sumRangeR_sub]
      apply sumRangeR_congr; intro u _; dsimp only [avg, scale]; grind
  -- Compute `dft N avg ξ` by decomposing `u = w + t * M` (`w < M, t < 3`)!
  have havg_dft : dft N avg ξ =
      sumRangeC M (fun w =>
        scale (sumRangeR 3 (fun j => f (w + j * M)) / ofNat 3)
          (eChar N (ξ * w) * sumRangeC 3 (fun t => eChar 3 (ξ * t)))) := by
    unfold dft
    have hdecomp : sumRangeC N (fun u => scale (avg u) (eChar N (ξ * u))) =
        sumRangeC M (fun w => sumRangeC 3 (fun t => scale (avg (w + t * M)) (eChar N (ξ * (w + t * M))))) := by
      rw [hN_eq]
      exact EComplex.ext (by simp only [sumRangeC_re]; exact sumRangeR_mul_decomp_fstv 3 M _)
                         (by simp only [sumRangeC_im]; exact sumRangeR_mul_decomp_fstv 3 M _)
    rw [hdecomp]
    apply sumRangeC_congr; intro w hw
    have hterm : sumRangeC 3 (fun t => scale (avg (w + t * M)) (eChar N (ξ * (w + t * M)))) =
        sumRangeC 3 (fun t => scale (sumRangeR 3 (fun j => f (w + j * M)) / ofNat 3) (eChar N (ξ * w) * eChar 3 (ξ * t))) := by
      apply sumRangeC_congr; intro t _
      have hmod : avg (w + t * M) = sumRangeR 3 (fun j => f (w + j * M)) / ofNat 3 := by
        dsimp only [avg]; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hw]
      rw [hmod]
      congr 1
      rw [Nat.mul_add, eChar_add]
      congr 1
      have hNM : N = M * 3 := by rw [hN_eq, Nat.mul_comm]
      rw [hNM, show ξ * (t * M) = M * (ξ * t) by ac_rfl]
      exact eChar_mul_cancel_fstv hM_pos (by decide : 0 < 3) (ξ * t)
    rw [hterm]
    -- Pull constant `scale c (eChar N (ξ * w) * ·)` out of `sumRangeC 3`!
    have hpull : ∀ (a : EReal) (z : EComplex) (g : Nat → EComplex),
        sumRangeC 3 (fun t => scale a (z * g t)) = scale a (z * sumRangeC 3 g) := by
      intro a z g
      simp only [sumRangeC]
      apply EComplex.ext <;> (dsimp only [scale, mul_re, mul_im, add_re, add_im, zero_re, zero_im]; grind)
    exact hpull _ _ _
  -- Evaluate `sumRangeC 3 (fun t => eChar 3 (ξ * t))`!
  have hsum3 : sumRangeC 3 (fun t => eChar 3 (ξ * t)) =
      if ξ % 3 = 0 then ofEReal (ofNat 3) else 0 :=
    ElemTrig.sumRangeC_eChar_ortho (by decide : 0 < 3) ξ
  rw [hlin, havg_dft, hsum3]
  by_cases h3 : ξ % 3 = 0
  · simp only [h3, ↓reduceIte]
    have havg_eq_dft : sumRangeC M (fun w =>
          scale (sumRangeR 3 (fun j => f (w + j * M)) / ofNat 3) (eChar N (ξ * w) * ofEReal (ofNat 3))) =
        dft N f ξ := by
      unfold dft
      have hdecomp : sumRangeC N (fun u => scale (f u) (eChar N (ξ * u))) =
          sumRangeC M (fun w => sumRangeC 3 (fun j => scale (f (w + j * M)) (eChar N (ξ * (w + j * M))))) := by
        rw [hN_eq]
        exact EComplex.ext (by simp only [sumRangeC_re]; exact sumRangeR_mul_decomp_fstv 3 M _)
                           (by simp only [sumRangeC_im]; exact sumRangeR_mul_decomp_fstv 3 M _)
      rw [hdecomp]
      apply sumRangeC_congr; intro w _
      have hec : ∀ j, eChar N (ξ * (w + j * M)) = eChar N (ξ * w) := fun j => by
        rw [Nat.mul_add, eChar_add]
        have hNM : N = M * 3 := by rw [hN_eq, Nat.mul_comm]
        have hmul : ξ * (j * M) = M * (ξ * j) := by ac_rfl
        rw [hNM, hmul, eChar_mul_cancel_fstv hM_pos (by decide : 0 < 3),
            ← eChar_mod (by decide : 0 < 3), Nat.mul_mod, h3, Nat.zero_mul, Nat.zero_mod, eChar_zero]
        apply EComplex.ext <;> (dsimp only [mul_re, mul_im, one_re, one_im]; grind)
      have h3p : (0 : EReal) < ofNat 3 := ofNat_pos (by decide : 0 < 3)
      have hc3 := mul_inv_cancel (ne_of_lt h3p).symm
      apply EComplex.ext
      · rw [sumRangeC_re]
        simp only [hec, scale, mul_re, ofEReal, div_eq_mul_inv, sumRangeR_succ, sumRangeR_zero]
        grind
      · rw [sumRangeC_im]
        simp only [hec, scale, mul_im, ofEReal, div_eq_mul_inv, sumRangeR_succ, sumRangeR_zero]
        grind
    rw [havg_eq_dft]
    apply EComplex.ext <;> (dsimp only [sub_re, sub_im, zero_re, zero_im]; grind)
  · simp only [h3, ↓reduceIte]
    have hz : sumRangeC M (fun w => scale (sumRangeR 3 (fun j => f (w + j * M)) / ofNat 3) (eChar N (ξ * w) * 0)) = 0 := by
      have h0 : ∀ w, scale (sumRangeR 3 (fun j => f (w + j * M)) / ofNat 3) (eChar N (ξ * w) * 0) = 0 := fun w => by
        apply EComplex.ext <;> (dsimp only [scale, mul_re, mul_im, zero_re, zero_im]; grind)
      rw [sumRangeC_congr (fun w _ => h0 w)]
      exact EComplex.ext (by rw [sumRangeC_re]; exact sumRangeR_zero_fn M)
                         (by rw [sumRangeC_im]; exact sumRangeR_zero_fn M)
    rw [hz]
    apply EComplex.ext <;> (dsimp only [sub_re, sub_im, zero_re, zero_im]; grind)

/-- Unnormalized height-truncated fixed-shift convolution `goodWeight k m r2 L * shiftedMeasure (fixedShiftProb k r1) k m r2`. -/
noncomputable def goodFixedConv (k r1 m r2 L u : Nat) : EReal :=
  sumRangeR (3 ^ (m + k)) (fun v =>
    sumRangeR (3 ^ (m + k)) (fun y =>
      if (v + y) % 3 ^ (m + k) = u % 3 ^ (m + k) then
        goodWeight k m r2 L v * shiftedMeasure (fixedShiftProb k r1) k m r2 y
      else 0))

theorem goodFixedConv_nonneg (k r1 m r2 L u : Nat) : 0 ≤ goodFixedConv k r1 m r2 L u :=
  sumRangeR_nonneg fun _ _ => sumRangeR_nonneg fun _ _ => by
    split
    · exact mul_nonneg (goodWeight_nonneg _ _ _ _ _)
        (shiftedMeasure_nonneg (fun w => fixedShiftProb_nonneg k r1 w) _ _ _ _)
    · exact le_refl 0

theorem dft_goodFixedConv_eq {k r1 m r2 L : Nat} (hk : 1 ≤ k) (ξ : Nat) :
    dft (3 ^ (m + k)) (goodFixedConv k r1 m r2 L) ξ =
      dft (3 ^ (m + k)) (goodWeight k m r2 L) ξ *
        fixedShiftProbFourier k r1 (((inv2ModPow3 k) ^ r2 * ξ) % 3 ^ k) := by
  let N := 3 ^ (m + k)
  have hN_pos : 0 < N := pow3_pos_fstv (m + k)
  have hcongr : dft N (goodFixedConv k r1 m r2 L) ξ =
      dft N (fun u => sumRangeR N (fun v => sumRangeR N (fun y =>
        if (v + y) % N = u then
          goodWeight k m r2 L v * shiftedMeasure (fixedShiftProb k r1) k m r2 y
        else 0))) ξ := by
    unfold dft goodFixedConv
    apply sumRangeC_congr; intro u hu
    congr 1
    apply sumRangeR_congr; intro v _
    apply sumRangeR_congr; intro y _
    rw [Nat.mod_eq_of_lt hu]
  rw [hcongr, dft_conv hN_pos, dft_shiftedMeasure_eq (fixedShiftProb k r1) hk]; rfl

private theorem not_dvd3_pow_inv2ModPow3_mul {k r2 ξ : Nat} (hk : 1 ≤ k) (hξ3 : ξ % 3 ≠ 0) :
    (((inv2ModPow3 k) ^ r2 * ξ) % 3 ^ k) % 3 ≠ 0 := by
  have hd : 3 ∣ 3 ^ k := ⟨3 ^ (k - 1), by
    conv => lhs; rw [show k = (k - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]⟩
  rw [Nat.mod_mod_of_dvd _ hd, Nat.mul_mod]
  have ha3 : (inv2ModPow3 k) ^ r2 % 3 ≠ 0 := by
    induction r2 with
    | zero => simp only [Nat.pow_zero]; decide
    | succ r2 ih =>
      rw [Nat.pow_succ, Nat.mul_mod]
      have h1 := inv2ModPow3_not_dvd3 hk
      have hc1 : inv2ModPow3 k ^ r2 % 3 = 1 ∨ inv2ModPow3 k ^ r2 % 3 = 2 := by
        have := Nat.mod_lt (inv2ModPow3 k ^ r2) (by decide : 0 < 3); omega
      have hc2 : inv2ModPow3 k % 3 = 1 ∨ inv2ModPow3 k % 3 = 2 := by
        have := Nat.mod_lt (inv2ModPow3 k) (by decide : 0 < 3); omega
      rcases hc1 with hc1 | hc1 <;> rcases hc2 with hc2 | hc2 <;> rw [hc1, hc2] <;> decide
  have hc1 : inv2ModPow3 k ^ r2 % 3 = 1 ∨ inv2ModPow3 k ^ r2 % 3 = 2 := by
    have := Nat.mod_lt (inv2ModPow3 k ^ r2) (by decide : 0 < 3); omega
  have hc2 : ξ % 3 = 1 ∨ ξ % 3 = 2 := by
    have := Nat.mod_lt ξ (by decide : 0 < 3); omega
  rcases hc1 with hc1 | hc1 <;> rcases hc2 with hc2 | hc2 <;> rw [hc1, hc2] <;> decide

/-- **SINGLE-SHELL MASTER INEQUALITY (`syrFixedTVTrunc_step_le_master`)**:
    For `n + 1 = m + k` (`1 ≤ k`, `30 * k ≤ m`), `1 ≤ L`, and EVERY finite truncation `R : Nat`:
      `syrFixedTVTrunc n (n + 1) R ≤ 18*(3125/3456)^(k/3) + 18*(3125/3456)^(m/3)
                                    + 2*m/(3*L) + m * √((L+1) * C_fs * exp(-c_fs (ln k)^2))`! -/
theorem syrFixedTVTrunc_step_le_master :
    ∃ C_fs c_fs : EReal, 0 < C_fs ∧ 0 < c_fs ∧
      ∀ n k m L R : Nat, n + 1 = m + k → 1 ≤ k → 30 * k ≤ m → 1 ≤ L →
        syrFixedTVTrunc n (n + 1) R ≤
          ofNat 18 * (ofNat 3125 / ofNat 3456) ^ (k / 3) +
          ofNat 18 * (ofNat 3125 / ofNat 3456) ^ (m / 3) +
          ofNat 2 * (ofNat m / (ofNat 3 * ofNat L)) +
          ofNat m * rpow (ofNat (L + 1) * C_fs * eexp (-(c_fs * eln (ofNat k) * eln (ofNat k)))) ((1 : EReal) / 2) := by
  obtain ⟨C_fs, c_fs, hCfs_pos, hcfs_pos, hfour⟩ :=
    fixedShiftProbFourier_quasipoly_decay_unconditional
      (P_c := 5) (Q_c := 3) (K_0 := 3) (by decide) (by decide) (by decide) (by decide)
  refine ⟨C_fs, c_fs, hCfs_pos, hcfs_pos, fun n k m L R hnk hk h30k hL => ?_⟩
  have hm1 : 1 ≤ m := by omega
  let N := 3 ^ (n + 1)
  have hN_eq : N = 3 ^ (m + k) := by dsimp only [N]; rw [hnk]
  have hN_pos : 0 < N := pow3_pos_fstv (n + 1)
  -- Express `syrFixedTVAt n (n + 1) r` in terms of `shellDiff n`!
  have htv_eq : ∀ r, syrFixedTVAt n (n + 1) r =
      sumRangeR N (fun u =>
        (shellDiff n (fun v => inv (ofNat (2 ^ r)) * ofNat (fixedShiftCount (m + k) r v)) u).abs) := by
    intro r
    unfold syrFixedTVAt shellDiff
    rw [← sumRangeR_mul_left]
    apply sumRangeR_congr; intro u hu
    rw [show n + 1 - n = 1 by omega, Nat.pow_one]
    have h2nn : (0 : EReal) ≤ inv (ofNat (2 ^ r)) := inv_nonneg (ofNat_nonneg _)
    rw [← abs_of_nonneg h2nn, ← abs_mul, abs_of_nonneg h2nn]
    congr 1
    have hmar : sumRangeR 3 (fun j => inv (ofNat (2 ^ r)) * ofNat (fixedShiftCount (m + k) r (u % 3 ^ n + j * 3 ^ n))) =
        inv (ofNat (2 ^ r)) * ofNat (fixedShiftMargin n (n + 1) r (u % 3 ^ n)) := by
      rw [sumRangeR_mul_left, sumRangeR_ofNat_fstv]
      unfold fixedShiftMargin
      rw [show n + 1 - n = 1 by omega, Nat.pow_one, hnk]
    rw [hmar, hnk, div_eq_mul_inv, div_eq_mul_inv]; grind
  -- Expand each `r < R` using `fixedShiftCount_eq_sum_liftMeasureConv` and apply triangle inequality!
  let term : Nat → Nat → Nat → EReal := fun r1 r2 u =>
    inv (ofNat (2 ^ r1)) * inv (ofNat (2 ^ r2)) *
      liftMeasureConv (fun w => ofNat (fixedShiftCount k r1 w)) k m r2 u
  have htv_tri : ∀ r, syrFixedTVAt n (n + 1) r ≤
      sumRangeR (r + 1) (fun r2 =>
        sumRangeR N (fun u => (shellDiff n (term (r - r2) r2) u).abs)) := by
    intro r
    rw [htv_eq r]
    have hfn_eq : ∀ v, v < N →
        inv (ofNat (2 ^ r)) * ofNat (fixedShiftCount (m + k) r v) =
          sumRangeR (r + 1) (fun r2 => term (r - r2) r2 v) := by
      intro v hv
      rw [fixedShiftCount_eq_sum_liftMeasureConv k (m + r) m r v (Nat.le_refl _) (by rwa [← hN_eq]),
          ← sumRangeR_mul_left]
      apply sumRangeR_congr; intro r2 hr2
      dsimp only [term]
      have hpow2 : ofNat (2 ^ r) = ofNat (2 ^ (r - r2)) * ofNat (2 ^ r2) := by
        rw [← ofNat_mul, ← Nat.pow_add, show r - r2 + r2 = r by omega]
      have hp1 : (0 : EReal) < ofNat (2 ^ (r - r2)) := ofNat_pos (pow2_pos_fstv _)
      have hp2 : (0 : EReal) < ofNat (2 ^ r2) := ofNat_pos (pow2_pos_fstv _)
      have hc1 := mul_inv_cancel (ne_of_lt hp1).symm
      have hc2 := mul_inv_cancel (ne_of_lt hp2).symm
      have hc12 := mul_inv_cancel (ne_of_lt (mul_pos hp1 hp2)).symm
      have hinv_p : inv (ofNat (2 ^ r)) = inv (ofNat (2 ^ (r - r2))) * inv (ofNat (2 ^ r2)) := by
        rw [hpow2]; grind
      rw [hinv_p]
    have hcon_diff : ∀ u, u < N →
        shellDiff n (fun v => inv (ofNat (2 ^ r)) * ofNat (fixedShiftCount (m + k) r v)) u =
          sumRangeR (r + 1) (fun r2 => shellDiff n (term (r - r2) r2) u) := by
      intro u hu
      rw [← shellDiff_sumRangeR]
      unfold shellDiff; dsimp only
      have hu_lt : u < N := hu
      rw [hfn_eq u hu_lt]
      congr 1; congr 1
      apply sumRangeR_congr; intro j hj
      have hj_lt : u % 3 ^ n + j * 3 ^ n < N := by
        have h1 : u % 3 ^ n < 3 ^ n := Nat.mod_lt _ (pow3_pos_fstv n)
        have h2 : (j + 1) * 3 ^ n ≤ 3 * 3 ^ n := Nat.mul_le_mul_right (3 ^ n) hj
        rw [Nat.add_mul, Nat.one_mul] at h2
        dsimp only [N]; rw [Nat.pow_succ, Nat.mul_comm (3 ^ n) 3]; omega
      exact hfn_eq _ hj_lt
    have hstep1 : sumRangeR N (fun u =>
          (shellDiff n (fun v => inv (ofNat (2 ^ r)) * ofNat (fixedShiftCount (m + k) r v)) u).abs) ≤
        sumRangeR N (fun u => sumRangeR (r + 1) (fun r2 => (shellDiff n (term (r - r2) r2) u).abs)) :=
      sumRangeR_le fun u hu => by rw [hcon_diff u hu]; exact sumRangeR_abs_le_fstv (r + 1) _
    exact le_trans hstep1 (by rw [sumRangeR_swap]; exact le_refl _)
  -- Sum over `r < R` and enlarge triangular sum `r1 + r2 < R` to the full rectangle `r1 < R, r2 < R`!
  let cellTV : Nat → Nat → EReal := fun r1 r2 =>
    sumRangeR N (fun u => (shellDiff n (term r1 r2) u).abs)
  have hcell_nn : ∀ r1 r2, 0 ≤ cellTV r1 r2 := fun _ _ => sumRangeR_nonneg fun _ _ => abs_nonneg _
  have hrect : syrFixedTVTrunc n (n + 1) R ≤
      sumRangeR R (fun r1 => sumRangeR R (fun r2 => cellTV r1 r2)) := by
    unfold syrFixedTVTrunc
    have h1 := sumRangeR_le (n := R) fun r _ => htv_tri r
    refine le_trans h1 ?_
    have htri_swap : ∀ (M : Nat) (F : Nat → Nat → EReal),
        sumRangeR M (fun r => sumRangeR (r + 1) (fun r2 => F (r - r2) r2)) =
          sumRangeR M (fun r2 => sumRangeR (M - r2) (fun r1 => F r1 r2)) := by
      intro M F; induction M with
      | zero => rw [sumRangeR_zero, sumRangeR_zero]
      | succ M ih =>
        rw [sumRangeR_succ, ih, sumRangeR_succ, Nat.sub_self, ← EReal.add_assoc, ← sumRangeR_add]
        have h1 : sumRangeR (M + 1 - M) (fun r1 => F r1 M) = F 0 M := by
          rw [show M + 1 - M = 1 by omega, sumRangeR_succ, sumRangeR_zero, EReal.zero_add]
        rw [sumRangeR_succ, h1]; congr 1
        apply sumRangeR_congr; intro r2 hr2
        rw [show M + 1 - r2 = (M - r2) + 1 by omega, sumRangeR_succ]
    rw [htri_swap R cellTV, sumRangeR_swap]
    apply sumRangeR_le; intro r2 hr2
    have hsplit : sumRangeR R (fun r1 => cellTV r1 r2) =
        sumRangeR (R - r2) (fun r1 => cellTV r1 r2) + sumRangeR r2 (fun i => cellTV (R - r2 + i) r2) := by
      conv => lhs; arg 1; rw [show R = (R - r2) + r2 by omega]
      exact sumRangeR_append_fstv _ _ _
    rw [hsplit]
    have hnn : 0 ≤ sumRangeR r2 (fun i => cellTV (R - r2 + i) r2) := sumRangeR_nonneg fun _ _ => hcell_nn _ _
    grind
  -- Exact sum of `term r1 r2`: `∑_u term r1 r2 u = (2^(-r1) * compCount k r1) * (2^(-r2) * compCount m r2)`.
  have hterm_nn : ∀ r1 r2 u, 0 ≤ term r1 r2 u := fun r1 r2 u =>
    mul_nonneg (mul_nonneg (inv_nonneg (ofNat_nonneg _)) (inv_nonneg (ofNat_nonneg _)))
      (liftMeasureConv_nonneg (fun _ => ofNat_nonneg _) _ _ _ _)
  have hterm_sum : ∀ r1 r2, sumRangeR N (term r1 r2) =
      (inv (ofNat (2 ^ r1)) * ofNat (compCount k r1)) *
      (inv (ofNat (2 ^ r2)) * ofNat (compCount m r2)) := by
    intro r1 r2
    dsimp only [term]
    rw [sumRangeR_mul_left, hN_eq]
    have hconv_sum : sumRangeR (3 ^ (m + k)) (liftMeasureConv (fun w => ofNat (fixedShiftCount k r1 w)) k m r2) =
        ofNat (compCount m r2) * ofNat (compCount k r1) := by
      unfold liftMeasureConv
      rw [sumRangeR_swap]
      have hinner : ∀ v, v < 3 ^ (m + k) →
          sumRangeR (3 ^ (m + k)) (fun u => sumRangeR (3 ^ (m + k)) (fun y =>
            if (v + y) % 3 ^ (m + k) = u % 3 ^ (m + k) then
              ofNat (liftCount k m r2 v) * shiftedMeasure (fun w => ofNat (fixedShiftCount k r1 w)) k m r2 y
            else 0)) = ofNat (liftCount k m r2 v) * ofNat (compCount k r1) := by
        intro v _
        rw [sumRangeR_swap]
        have h1 : sumRangeR (3 ^ (m + k)) (fun y => sumRangeR (3 ^ (m + k)) (fun u =>
              if (v + y) % 3 ^ (m + k) = u % 3 ^ (m + k) then
                ofNat (liftCount k m r2 v) * shiftedMeasure (fun w => ofNat (fixedShiftCount k r1 w)) k m r2 y
              else 0)) =
            sumRangeR (3 ^ (m + k)) (fun y =>
              ofNat (liftCount k m r2 v) * shiftedMeasure (fun w => ofNat (fixedShiftCount k r1 w)) k m r2 y) := by
          apply sumRangeR_congr; intro y _
          have hc : sumRangeR (3 ^ (m + k)) (fun u =>
                if (v + y) % 3 ^ (m + k) = u % 3 ^ (m + k) then
                  ofNat (liftCount k m r2 v) * shiftedMeasure (fun w => ofNat (fixedShiftCount k r1 w)) k m r2 y
                else 0) =
              sumRangeR (3 ^ (m + k)) (fun u =>
                if u = (v + y) % 3 ^ (m + k) then
                  ofNat (liftCount k m r2 v) * shiftedMeasure (fun w => ofNat (fixedShiftCount k r1 w)) k m r2 y
                else 0) :=
            sumRangeR_congr fun u hu => by
              rw [Nat.mod_eq_of_lt hu]
              by_cases he : u = (v + y) % 3 ^ (m + k)
              · rw [ite_eq_left_iff.mpr (fun h => absurd he.symm h), ite_eq_left_iff.mpr (fun h => absurd he h)]
              · rw [ite_eq_right_iff.mpr (fun h => absurd h.symm he), ite_eq_right_iff.mpr (fun h => absurd h he)]
          rw [hc, ElemTrig.sumRangeR_ite_eq _ _ _ (Nat.mod_lt _ (pow3_pos_fstv (m + k)))]
        rw [h1, sumRangeR_mul_left, shiftedMeasure_sum, sumRangeR_ofNat_fstv]; rfl
      rw [sumRangeR_congr hinner, sumRangeR_mul_right, sumRangeR_ofNat_fstv]
      have hlift_sum : sumRange (3 ^ (m + k)) (liftCount k m r2) = compCount m r2 := by
        have hN_sp : 3 ^ (m + k) = 3 ^ k * 3 ^ m := by rw [Nat.pow_add, Nat.mul_comm]
        rw [hN_sp, sumRange_mul_decomp_fstv (3 ^ k) (3 ^ m)]
        have hcon : ∀ A (f g : Nat → Nat), (∀ i, i < A → f i = g i) → sumRange A f = sumRange A g := by
          intro A f g h; induction A with | zero => rfl | succ A ih => simp [sumRange, ih (fun i hi => h i (by omega)), h A (by omega)]
        exact hcon (3 ^ m) _ _ fun w hw => liftCount_marginal_eq_fixedShiftCount k (m + r2) m r2 w (Nat.le_refl _) hw
      rw [hlift_sum]
    rw [hconv_sum]; grind
  -- Elementary trivial bound on `cellTV r1 r2`: `≤ 2 * p_k(r1) * p_m(r2)`!
  have hcell_triv : ∀ r1 r2, cellTV r1 r2 ≤
      ofNat 2 * ((inv (ofNat (2 ^ r1)) * ofNat (compCount k r1)) *
                 (inv (ofNat (2 ^ r2)) * ofNat (compCount m r2))) := fun r1 r2 => by
    have h1 := shellDiff_l1_le_two_sum (n := n) (hterm_nn r1 r2)
    rwa [hterm_sum r1 r2] at h1
  -- Sharp bound on `cellTV r1 r2` inside the good band `5k/3 < r1 ≤ 5k/2` AND `5m/3 < r2 ≤ 5m/2`!
  let F_bd : EReal := rpow (ofNat (L + 1) * C_fs * eexp (-(c_fs * eln (ofNat k) * eln (ofNat k)))) ((1 : EReal) / 2)
  have hFbd_pos : 0 < F_bd := by
    dsimp only [F_bd]; unfold rpow; exact eexp_pos _
  have hcell_good : ∀ r1 r2,
      5 * k / 3 < r1 → r1 ≤ 5 * k / 2 → 5 * m / 3 < r2 → r2 ≤ 5 * m / 2 →
      cellTV r1 r2 ≤
        ofNat 2 * ((inv (ofNat (2 ^ r1)) * ofNat (compCount k r1)) *
                   (inv (ofNat (2 ^ r2)) * ofNat (badCount m r2 L))) +
        (inv (ofNat (2 ^ r1)) * ofNat (compCount k r1)) * F_bd := by
    intro r1 r2 hr1_lo hr1_hi hr2_lo hr2_hi
    have hkr1 : k ≤ r1 := by omega
    have hmr2 : m ≤ r2 := by omega
    have hr1_pos : 1 ≤ r1 := by omega
    have hr2_pos : 1 ≤ r2 := by omega
    have hbin1_pos : 0 < binomNat (r1 - 1) (k - 1) := binomNat_pos_of_le (by omega)
    have hcomp1_eq : compCount k r1 = binomNat (r1 - 1) (k - 1) := compCount_eq_binom hk hr1_pos
    let p1 : EReal := inv (ofNat (2 ^ r1)) * ofNat (compCount k r1)
    have hp1_nn : 0 ≤ p1 := mul_nonneg (inv_nonneg (ofNat_nonneg _)) (ofNat_nonneg _)
    -- Rewrite `term r1 r2 u = p1 * goodFixedConv k r1 m r2 L u + badTerm u` where `badTerm ≥ 0`!
    have hterm_eq_p1 : ∀ u, term r1 r2 u =
        p1 * (inv (ofNat (2 ^ r2)) * liftMeasureConv (fixedShiftProb k r1) k m r2 u) := by
      intro u
      dsimp only [term, p1]
      unfold liftMeasureConv
      rw [← sumRangeR_mul_left, ← sumRangeR_mul_left, ← sumRangeR_mul_left]
      apply sumRangeR_congr; intro v _
      rw [← sumRangeR_mul_left, ← sumRangeR_mul_left, ← sumRangeR_mul_left]
      apply sumRangeR_congr; intro y _
      split
      · unfold shiftedMeasure
        split
        · unfold fixedShiftProb
          rw [hcomp1_eq, div_eq_mul_inv]
          have hbp : (0 : EReal) < ofNat (binomNat (r1 - 1) (k - 1)) := ofNat_pos hbin1_pos
          have hcb := mul_inv_cancel (ne_of_lt hbp).symm
          grind
        · grind
      · grind
    let goodF : Nat → EReal := fun u => p1 * goodFixedConv k r1 m r2 L u
    let badF : Nat → EReal := fun u => term r1 r2 u - goodF u
    have hbadF_nn : ∀ u, 0 ≤ badF u := by
      intro u
      dsimp only [badF, goodF]
      rw [hterm_eq_p1 u]
      have hle : goodFixedConv k r1 m r2 L u ≤ inv (ofNat (2 ^ r2)) * liftMeasureConv (fixedShiftProb k r1) k m r2 u := by
        unfold goodFixedConv liftMeasureConv goodWeight
        rw [← sumRangeR_mul_left]
        apply sumRangeR_le; intro v _
        rw [← sumRangeR_mul_left]
        apply sumRangeR_le; intro y _
        split
        · have hgl := ofNat_le_iff.mpr (goodLiftCount_le_liftCount k m r2 L v)
          have h1 := mul_le_mul_of_nonneg_left hgl (inv_nonneg (ofNat_nonneg (2 ^ r2)))
          have h2 := mul_le_mul_of_nonneg_right h1 (shiftedMeasure_nonneg (fun w => fixedShiftProb_nonneg k r1 w) k m r2 y)
          rw [← EReal.mul_assoc]; exact h2
        · rw [EReal.mul_zero]; exact le_refl 0
      have hm' := mul_le_mul_of_nonneg_left hle hp1_nn
      grind
    -- Split `cellTV r1 r2 ≤ ‖shellDiff n badF‖₁ + ‖shellDiff n goodF‖₁`!
    have hsplit_tv : cellTV r1 r2 ≤
        sumRangeR N (fun u => (shellDiff n badF u).abs) +
        sumRangeR N (fun u => (shellDiff n goodF u).abs) := by
      dsimp only [cellTV]
      rw [← sumRangeR_add]
      apply sumRangeR_le; intro u _
      have hdecomp : term r1 r2 = fun x => badF x + goodF x := by
        funext x; dsimp only [badF]; grind
      rw [hdecomp, shellDiff_add]
      exact abs_add_le _ _
    refine le_trans hsplit_tv (EReal.add_le_add ?_ ?_)
    · -- Bound `‖shellDiff n badF‖₁ ≤ 2 * ∑ badF = 2 * p1 * 2^(-r2) * badCount m r2 L`!
      refine le_trans (shellDiff_l1_le_two_sum hbadF_nn) ?_
      apply mul_le_mul_of_nonneg_left _ (ofNat_nonneg 2)
      dsimp only [badF, goodF]
      rw [sumRangeR_sub, hterm_sum r1 r2, sumRangeR_mul_left]
      have hgood_sum : sumRangeR N (goodFixedConv k r1 m r2 L) = sumRangeR (3 ^ (m + k)) (goodWeight k m r2 L) := by
        rw [hN_eq]
        unfold goodFixedConv
        rw [sumRangeR_swap]
        apply sumRangeR_congr; intro v _
        rw [sumRangeR_swap]
        have h1 : sumRangeR (3 ^ (m + k)) (fun y => sumRangeR (3 ^ (m + k)) (fun u =>
              if (v + y) % 3 ^ (m + k) = u % 3 ^ (m + k) then
                goodWeight k m r2 L v * shiftedMeasure (fixedShiftProb k r1) k m r2 y
              else 0)) =
            sumRangeR (3 ^ (m + k)) (fun y =>
              goodWeight k m r2 L v * shiftedMeasure (fixedShiftProb k r1) k m r2 y) := by
          apply sumRangeR_congr; intro y _
          have hc : sumRangeR (3 ^ (m + k)) (fun u =>
                if (v + y) % 3 ^ (m + k) = u % 3 ^ (m + k) then
                  goodWeight k m r2 L v * shiftedMeasure (fixedShiftProb k r1) k m r2 y
                else 0) =
              sumRangeR (3 ^ (m + k)) (fun u =>
                if u = (v + y) % 3 ^ (m + k) then
                  goodWeight k m r2 L v * shiftedMeasure (fixedShiftProb k r1) k m r2 y
                else 0) :=
            sumRangeR_congr fun u hu => by
              rw [Nat.mod_eq_of_lt hu]
              by_cases he : u = (v + y) % 3 ^ (m + k)
              · rw [ite_eq_left_iff.mpr (fun h => absurd he.symm h), ite_eq_left_iff.mpr (fun h => absurd he h)]
              · rw [ite_eq_right_iff.mpr (fun h => absurd h.symm he), ite_eq_right_iff.mpr (fun h => absurd h he)]
          rw [hc, ElemTrig.sumRangeR_ite_eq _ _ _ (Nat.mod_lt _ (pow3_pos_fstv (m + k)))]
        rw [h1, sumRangeR_mul_left, shiftedMeasure_sum, fixedShiftProb_sum_one hk hkr1, EReal.mul_one]
      rw [hgood_sum]
      have hbad_eq : inv (ofNat (2 ^ r2)) * ofNat (compCount m r2) -
          sumRangeR (3 ^ (m + k)) (goodWeight k m r2 L) =
          inv (ofNat (2 ^ r2)) * ofNat (badCount m r2 L) := by
        unfold goodWeight
        rw [sumRangeR_mul_left, compCount_eq_binom hm1 hr2_pos]
        have hpart := sumRangeR_goodLiftCount_add_badCount k m r2 L
        rw [revComps_length_eq_binom hm1 hr2_pos] at hpart
        grind
      have hfactor : p1 * (inv (ofNat (2 ^ r2)) * ofNat (compCount m r2)) -
          p1 * sumRangeR (3 ^ (m + k)) (goodWeight k m r2 L) =
          p1 * (inv (ofNat (2 ^ r2)) * ofNat (compCount m r2) -
                sumRangeR (3 ^ (m + k)) (goodWeight k m r2 L)) := by grind
      dsimp only [p1] at hfactor ⊢; rw [hfactor, hbad_eq]; exact le_refl _
    · -- Bound `‖shellDiff n goodF‖₁ = p1 * ‖shellDiff n (goodFixedConv)‖₁ ≤ p1 * F_bd` via Cauchy-Schwarz + Parseval!
      have hpull : sumRangeR N (fun u => (shellDiff n goodF u).abs) =
          p1 * sumRangeR N (fun u => (shellDiff n (goodFixedConv k r1 m r2 L) u).abs) := by
        rw [← sumRangeR_mul_left]
        apply sumRangeR_congr; intro u _
        have hlin : shellDiff n goodF u = p1 * shellDiff n (goodFixedConv k r1 m r2 L) u := by
          unfold shellDiff; dsimp only [goodF]
          rw [sumRangeR_mul_left, div_eq_mul_inv, div_eq_mul_inv]; grind
        rw [hlin, abs_mul, abs_of_nonneg hp1_nn]
      rw [hpull]
      apply mul_le_mul_of_nonneg_left _ hp1_nn
      -- Cauchy-Schwarz + Parseval on `shellDiff n (goodFixedConv k r1 m r2 L)`!
      let hfn := shellDiff n (goodFixedConv k r1 m r2 L)
      apply sq_le_imp_le_fstv hFbd_pos
      have hcs : sumRangeR N (fun u => (hfn u).abs) * sumRangeR N (fun u => (hfn u).abs) ≤
          ofNat N * sumRangeR N (fun u => hfn u * hfn u) := by
        have hc := sumRangeR_cauchy_schwarz N (fun _ => (1 : EReal)) (fun u => (hfn u).abs)
        have h1 : sumRangeR N (fun _ => (1 : EReal) * 1) = ofNat N := by
          rw [sumRangeR_congr (g := fun _ => (1 : EReal)) (fun _ _ => EReal.mul_one 1), sumRangeR_const, EReal.mul_one]
        have h2 : sumRangeR N (fun u => (1 : EReal) * (hfn u).abs) = sumRangeR N (fun u => (hfn u).abs) :=
          sumRangeR_congr fun _ _ => EReal.one_mul _
        have h3 : sumRangeR N (fun u => (hfn u).abs * (hfn u).abs) = sumRangeR N (fun u => hfn u * hfn u) :=
          sumRangeR_congr fun u _ => by
            rcases le_total 0 (hfn u) with h | h
            · rw [abs_of_nonneg h]
            · rw [abs_of_nonpos h]; grind
        rw [h1, h2, h3] at hc; exact hc
      refine le_trans hcs ?_
      rw [← parseval_dft hN_pos hfn]
      -- Bound `∑_ξ normSq (dft N hfn ξ)` using `dft_shellDiff_eq`, `dft_goodFixedConv_eq`, `hfour`, and `parseval_goodWeight_le`!
      have hdft_bd : sumRangeR N (fun ξ => normSq (dft N hfn ξ)) ≤
          (C_fs * eexp (-(c_fs * eln (ofNat k) * eln (ofNat k)))) *
          sumRangeR (3 ^ (m + k)) (fun ξ => normSq (dft (3 ^ (m + k)) (goodWeight k m r2 L) ξ)) := by
        rw [hN_eq, ← sumRangeR_mul_left]
        apply sumRangeR_le; intro ξ _
        dsimp only [hfn]
        rw [← hN_eq, dft_shellDiff_eq n (goodFixedConv k r1 m r2 L) ξ]
        by_cases h3 : ξ % 3 = 0
        · simp only [h3, ↓reduceIte]
          have h0 : normSq (0 : EComplex) = 0 := by unfold normSq; simp only [zero_re, zero_im, EReal.mul_zero, EReal.add_zero]
          rw [h0]
          exact mul_nonneg (mul_nonneg (le_of_lt hCfs_pos) (le_of_lt (eexp_pos _))) (normSq_nonneg _)
        · simp only [h3, ↓reduceIte]
          rw [show 3 ^ (n + 1) = 3 ^ (m + k) by rw [hnk], dft_goodFixedConv_eq hk ξ, normSq_mul]
          have hnot3 := not_dvd3_pow_inv2ModPow3_mul (r2 := r2) hk h3
          have hdec := hfour k r1 hk (by omega : 5 * k ≤ 3 * r1) (by omega : r1 ≤ 3 * k)
            (((inv2ModPow3 k) ^ r2 * ξ) % 3 ^ k) hnot3
          rw [hN_eq, EReal.mul_comm (normSq (dft (3 ^ (m + k)) (goodWeight k m r2 L) ξ))]
          exact mul_le_mul_of_nonneg_right hdec (normSq_nonneg _)
      refine le_trans hdft_bd ?_
      have hgw := parseval_goodWeight_le hm1 h30k hr2_lo (L := L)
      have hnb_le1 : negBinWeight m r2 ≤ 1 := by
        have htot := revComps_prob_sum_le_one_fstv m (r2 + 1)
        have hstep : inv (ofNat (2 ^ r2)) * ofNat ((revComps m r2).length) ≤
            sumRangeR (r2 + 1) (fun s => inv (ofNat (2 ^ s)) * ofNat ((revComps m s).length)) := by
          rw [sumRangeR_succ]
          have hnn := sumRangeR_nonneg (n := r2) (f := fun s => inv (ofNat (2 ^ s)) * ofNat ((revComps m s).length))
            (fun _ _ => mul_nonneg (inv_nonneg (ofNat_nonneg _)) (ofNat_nonneg _))
          grind
        have heq : negBinWeight m r2 = inv (ofNat (2 ^ r2)) * ofNat ((revComps m r2).length) := by
          unfold negBinWeight; simp only [hmr2, ↓reduceIte]
          rw [revComps_length_eq_binom hm1 hr2_pos, EReal.mul_comm]
        rw [heq]; exact le_trans hstep htot
      have hgw1 : sumRangeR (3 ^ (m + k)) (fun ξ => normSq (dft (3 ^ (m + k)) (goodWeight k m r2 L) ξ)) ≤
          ofNat (L + 1) := by
        have h := mul_le_mul_of_nonneg_left hnb_le1 (ofNat_nonneg (L + 1))
        rw [EReal.mul_one] at h; exact le_trans hgw h
      have hprod := mul_le_mul_of_nonneg_left hgw1 (mul_nonneg (le_of_lt hCfs_pos) (le_of_lt (eexp_pos (-(c_fs * eln (ofNat k) * eln (ofNat k))))))
      have hFsq : F_bd * F_bd = ofNat (L + 1) * C_fs * eexp (-(c_fs * eln (ofNat k) * eln (ofNat k))) :=
        rpow_half_mul_self_fstv (mul_pos (mul_pos (ofNat_pos (by omega)) hCfs_pos) (eexp_pos (-(c_fs * eln (ofNat k) * eln (ofNat k)))))
      rw [hFsq]; grind
  -- Assemble the full rectangle sum over `r1 < R, r2 < R` by splitting into outside-band and inside-band!
  refine le_trans hrect ?_
  let pk : Nat → EReal := fun r1 => inv (ofNat (2 ^ r1)) * ofNat (compCount k r1)
  let pm : Nat → EReal := fun r2 => inv (ofNat (2 ^ r2)) * ofNat (compCount m r2)
  have hpk_nn : ∀ r1, 0 ≤ pk r1 := fun _ => mul_nonneg (inv_nonneg (ofNat_nonneg _)) (ofNat_nonneg _)
  have hpm_nn : ∀ r2, 0 ≤ pm r2 := fun _ => mul_nonneg (inv_nonneg (ofNat_nonneg _)) (ofNat_nonneg _)
  have hband_bound : sumRangeR R (fun r1 => sumRangeR R (fun r2 => cellTV r1 r2)) ≤
      ofNat 2 * sumRangeR R (fun r1 => if 5 * k / 3 < r1 ∧ r1 ≤ 5 * k / 2 then 0 else pk r1) +
      ofNat 2 * sumRangeR R (fun r2 => if 5 * m / 3 < r2 ∧ r2 ≤ 5 * m / 2 then 0 else pm r2) +
      ofNat 2 * sumRangeR R (fun r2 => if 5 * m / 3 < r2 ∧ r2 ≤ 5 * m / 2 then inv (ofNat (2 ^ r2)) * ofNat (badCount m r2 L) else 0) +
      ofNat m * F_bd := by
    have hpoint_all : ∀ r1 r2,
        cellTV r1 r2 ≤
          ofNat 2 * (if 5 * k / 3 < r1 ∧ r1 ≤ 5 * k / 2 then 0 else pk r1) * pm r2 +
          ofNat 2 * pk r1 * (if 5 * m / 3 < r2 ∧ r2 ≤ 5 * m / 2 then 0 else pm r2) +
          ofNat 2 * pk r1 * (if 5 * m / 3 < r2 ∧ r2 ≤ 5 * m / 2 then inv (ofNat (2 ^ r2)) * ofNat (badCount m r2 L) else 0) +
          pk r1 * (if 5 * m / 3 < r2 ∧ r2 ≤ 5 * m / 2 then F_bd else 0) := by
      intro r1 r2
      by_cases h1 : 5 * k / 3 < r1 ∧ r1 ≤ 5 * k / 2
      · by_cases h2 : 5 * m / 3 < r2 ∧ r2 ≤ 5 * m / 2
        · rw [ite_eq_left_iff.mpr (fun hn => absurd h1 hn), ite_eq_left_iff.mpr (fun hn => absurd h2 hn)]
          have hg := hcell_good r1 r2 h1.1 h1.2 h2.1 h2.2
          dsimp only [pk] at *; grind
        · rw [ite_eq_left_iff.mpr (fun hn => absurd h1 hn), ite_eq_right_iff.mpr (fun hc => absurd hc h2)]
          have ht := hcell_triv r1 r2; dsimp only [pk, pm] at *; grind
      · rw [ite_eq_right_iff.mpr (fun hc => absurd hc h1)]
        have ht := hcell_triv r1 r2
        have hn2 : 0 ≤ ofNat 2 * pk r1 * (if 5 * m / 3 < r2 ∧ r2 ≤ 5 * m / 2 then 0 else pm r2) :=
          mul_nonneg (mul_nonneg (ofNat_nonneg 2) (hpk_nn r1)) (by split; exact le_refl 0; exact hpm_nn r2)
        have hn3 : 0 ≤ ofNat 2 * pk r1 * (if 5 * m / 3 < r2 ∧ r2 ≤ 5 * m / 2 then inv (ofNat (2 ^ r2)) * ofNat (badCount m r2 L) else 0) :=
          mul_nonneg (mul_nonneg (ofNat_nonneg 2) (hpk_nn r1))
            (by split; exact mul_nonneg (inv_nonneg (ofNat_nonneg _)) (ofNat_nonneg _); exact le_refl 0)
        have hn4 : 0 ≤ pk r1 * (if 5 * m / 3 < r2 ∧ r2 ≤ 5 * m / 2 then F_bd else 0) :=
          mul_nonneg (hpk_nn r1) (by split; exact le_of_lt hFbd_pos; exact le_refl 0)
        dsimp only [pk, pm] at *; grind
    have hsum_all := sumRangeR_le (n := R) fun r1 _ => sumRangeR_le (n := R) fun r2 _ => hpoint_all r1 r2
    refine le_trans hsum_all ?_
    have hfact_double : ∀ (a b : Nat → EReal),
        sumRangeR R (fun r1 => sumRangeR R (fun r2 => a r1 * b r2)) = sumRangeR R a * sumRangeR R b := fun a b => by
      have h1 : sumRangeR R (fun r1 => sumRangeR R (fun r2 => a r1 * b r2)) =
          sumRangeR R (fun r1 => a r1 * sumRangeR R b) := sumRangeR_congr fun r1 _ => sumRangeR_mul_left (a r1) R b
      rw [h1, sumRangeR_mul_right]
    have hsp : sumRangeR R (fun r1 => sumRangeR R (fun r2 =>
          ofNat 2 * (if 5 * k / 3 < r1 ∧ r1 ≤ 5 * k / 2 then 0 else pk r1) * pm r2 +
          ofNat 2 * pk r1 * (if 5 * m / 3 < r2 ∧ r2 ≤ 5 * m / 2 then 0 else pm r2) +
          ofNat 2 * pk r1 * (if 5 * m / 3 < r2 ∧ r2 ≤ 5 * m / 2 then inv (ofNat (2 ^ r2)) * ofNat (badCount m r2 L) else 0) +
          pk r1 * (if 5 * m / 3 < r2 ∧ r2 ≤ 5 * m / 2 then F_bd else 0))) =
        (ofNat 2 * sumRangeR R (fun r1 => if 5 * k / 3 < r1 ∧ r1 ≤ 5 * k / 2 then 0 else pk r1)) * sumRangeR R pm +
        (ofNat 2 * sumRangeR R pk) * sumRangeR R (fun r2 => if 5 * m / 3 < r2 ∧ r2 ≤ 5 * m / 2 then 0 else pm r2) +
        (ofNat 2 * sumRangeR R pk) * sumRangeR R (fun r2 => if 5 * m / 3 < r2 ∧ r2 ≤ 5 * m / 2 then inv (ofNat (2 ^ r2)) * ofNat (badCount m r2 L) else 0) +
        sumRangeR R pk * sumRangeR R (fun r2 => if 5 * m / 3 < r2 ∧ r2 ≤ 5 * m / 2 then F_bd else 0) := by
      have hadd1 : ∀ r1, sumRangeR R (fun r2 =>
            ofNat 2 * (if 5 * k / 3 < r1 ∧ r1 ≤ 5 * k / 2 then 0 else pk r1) * pm r2 +
            ofNat 2 * pk r1 * (if 5 * m / 3 < r2 ∧ r2 ≤ 5 * m / 2 then 0 else pm r2) +
            ofNat 2 * pk r1 * (if 5 * m / 3 < r2 ∧ r2 ≤ 5 * m / 2 then inv (ofNat (2 ^ r2)) * ofNat (badCount m r2 L) else 0) +
            pk r1 * (if 5 * m / 3 < r2 ∧ r2 ≤ 5 * m / 2 then F_bd else 0)) =
          sumRangeR R (fun r2 => (ofNat 2 * (if 5 * k / 3 < r1 ∧ r1 ≤ 5 * k / 2 then 0 else pk r1)) * pm r2) +
          sumRangeR R (fun r2 => (ofNat 2 * pk r1) * (if 5 * m / 3 < r2 ∧ r2 ≤ 5 * m / 2 then 0 else pm r2)) +
          sumRangeR R (fun r2 => (ofNat 2 * pk r1) * (if 5 * m / 3 < r2 ∧ r2 ≤ 5 * m / 2 then inv (ofNat (2 ^ r2)) * ofNat (badCount m r2 L) else 0)) +
          sumRangeR R (fun r2 => pk r1 * (if 5 * m / 3 < r2 ∧ r2 ≤ 5 * m / 2 then F_bd else 0)) := fun r1 => by
        simp only [sumRangeR_add]
      rw [sumRangeR_congr (fun r1 _ => hadd1 r1), sumRangeR_add, sumRangeR_add, sumRangeR_add,
          hfact_double, hfact_double, hfact_double, hfact_double,
          sumRangeR_mul_left, sumRangeR_mul_left]
    rw [hsp]
    have hpk1 : sumRangeR R pk ≤ 1 := compCount_prob_sum_le_one k R
    have hpm1 : sumRangeR R pm ≤ 1 := compCount_prob_sum_le_one m R
    have ht1 : (ofNat 2 * sumRangeR R (fun r1 => if 5 * k / 3 < r1 ∧ r1 ≤ 5 * k / 2 then 0 else pk r1)) * sumRangeR R pm ≤
        ofNat 2 * sumRangeR R (fun r1 => if 5 * k / 3 < r1 ∧ r1 ≤ 5 * k / 2 then 0 else pk r1) := by
      have hm' := mul_le_mul_of_nonneg_left hpm1
        (mul_nonneg (ofNat_nonneg 2) (sumRangeR_nonneg (n := R)
          (f := fun r1 => if 5 * k / 3 < r1 ∧ r1 ≤ 5 * k / 2 then 0 else pk r1) (fun r1 _ => by
            by_cases h : 5 * k / 3 < r1 ∧ r1 ≤ 5 * k / 2
            · rw [ite_eq_left_iff.mpr (fun hn => absurd h hn)]; exact le_refl 0
            · rw [ite_eq_right_iff.mpr (fun hc => absurd hc h)]; exact hpk_nn r1)))
      rwa [EReal.mul_one] at hm'
    have ht2 : (ofNat 2 * sumRangeR R pk) * sumRangeR R (fun r2 => if 5 * m / 3 < r2 ∧ r2 ≤ 5 * m / 2 then 0 else pm r2) ≤
        ofNat 2 * sumRangeR R (fun r2 => if 5 * m / 3 < r2 ∧ r2 ≤ 5 * m / 2 then 0 else pm r2) := by
      have h1 := mul_le_mul_of_nonneg_left hpk1 (ofNat_nonneg 2); rw [EReal.mul_one] at h1
      exact mul_le_mul_of_nonneg_right h1 (sumRangeR_nonneg fun r2 _ => by
        by_cases h : 5 * m / 3 < r2 ∧ r2 ≤ 5 * m / 2
        · rw [ite_eq_left_iff.mpr (fun hn => absurd h hn)]; exact le_refl 0
        · rw [ite_eq_right_iff.mpr (fun hc => absurd hc h)]; exact hpm_nn r2)
    have ht3 : (ofNat 2 * sumRangeR R pk) * sumRangeR R (fun r2 => if 5 * m / 3 < r2 ∧ r2 ≤ 5 * m / 2 then inv (ofNat (2 ^ r2)) * ofNat (badCount m r2 L) else 0) ≤
        ofNat 2 * sumRangeR R (fun r2 => if 5 * m / 3 < r2 ∧ r2 ≤ 5 * m / 2 then inv (ofNat (2 ^ r2)) * ofNat (badCount m r2 L) else 0) := by
      have h1 := mul_le_mul_of_nonneg_left hpk1 (ofNat_nonneg 2); rw [EReal.mul_one] at h1
      exact mul_le_mul_of_nonneg_right h1
        (sumRangeR_nonneg fun r2 _ => by
          by_cases h : 5 * m / 3 < r2 ∧ r2 ≤ 5 * m / 2
          · rw [ite_eq_left_iff.mpr (fun hn => absurd h hn)]; exact mul_nonneg (inv_nonneg (ofNat_nonneg _)) (ofNat_nonneg _)
          · rw [ite_eq_right_iff.mpr (fun hc => absurd hc h)]; exact le_refl 0)
    have ht4 : sumRangeR R pk * sumRangeR R (fun r2 => if 5 * m / 3 < r2 ∧ r2 ≤ 5 * m / 2 then F_bd else 0) ≤
        ofNat m * F_bd := by
      have hcnt_le : sumRangeR R (fun r2 => if 5 * m / 3 < r2 ∧ r2 ≤ 5 * m / 2 then F_bd else 0) ≤ ofNat m * F_bd := by
        have hpull : sumRangeR R (fun r2 => if 5 * m / 3 < r2 ∧ r2 ≤ 5 * m / 2 then F_bd else 0) =
            sumRangeR R (fun r2 => ofNat (if 5 * m / 3 < r2 ∧ r2 ≤ 5 * m / 2 then 1 else 0)) * F_bd := by
          rw [← sumRangeR_mul_right]
          exact sumRangeR_congr fun r2 _ => by
            by_cases h : 5 * m / 3 < r2 ∧ r2 ≤ 5 * m / 2
            · rw [ite_eq_left_iff.mpr (fun hn => absurd h hn), ite_eq_left_iff.mpr (fun hn => absurd h hn), ofNat_one, EReal.one_mul]
            · rw [ite_eq_right_iff.mpr (fun hc => absurd hc h), ite_eq_right_iff.mpr (fun hc => absurd hc h), ofNat_zero, EReal.zero_mul]
        rw [hpull, sumRangeR_ofNat_fstv]
        apply mul_le_mul_of_nonneg_right _ (le_of_lt hFbd_pos)
        apply ofNat_le_iff.mpr
        have hband_cnt : ∀ A, sumRange A (fun r2 => if 5 * m / 3 < r2 ∧ r2 ≤ 5 * m / 2 then 1 else 0) ≤
            5 * m / 2 - 5 * m / 3 := by
          intro A
          have hsub : ∀ B, sumRange B (fun r2 => if 5 * m / 3 < r2 ∧ r2 ≤ 5 * m / 2 then 1 else 0) ≤
              min B (5 * m / 2 + 1) - (5 * m / 3 + 1) := by
            intro B; induction B with
            | zero => simp [sumRange]
            | succ B ih =>
              simp only [sumRange]
              by_cases h : 5 * m / 3 < B ∧ B ≤ 5 * m / 2
              · rw [ite_eq_left_iff.mpr (fun hn => absurd h hn)]; omega
              · rw [ite_eq_right_iff.mpr (fun hc => absurd hc h), Nat.add_zero]; omega
          exact Nat.le_trans (hsub A) (by omega)
        exact Nat.le_trans (hband_cnt R) (by omega)
      have h1 := mul_le_mul hpk1 hcnt_le
        (sumRangeR_nonneg fun r2 _ => by
          by_cases h : 5 * m / 3 < r2 ∧ r2 ≤ 5 * m / 2
          · rw [ite_eq_left_iff.mpr (fun hn => absurd h hn)]; exact le_of_lt hFbd_pos
          · rw [ite_eq_right_iff.mpr (fun hc => absurd hc h)]; exact le_refl 0)
        (le_of_lt zero_lt_one)
      rwa [EReal.one_mul] at h1
    exact EReal.add_le_add (EReal.add_le_add (EReal.add_le_add ht1 ht2) ht3) ht4
  refine le_trans hband_bound ?_
  -- Bound the two outside-band NegBin tail sums and the badCount height sum!
  have htail_gen : ∀ (q : Nat), 1 ≤ q →
      sumRangeR R (fun r => if 5 * q / 3 < r ∧ r ≤ 5 * q / 2 then 0 else inv (ofNat (2 ^ r)) * ofNat (compCount q r)) ≤
        ofNat 9 * (ofNat 3125 / ofNat 3456) ^ (q / 3) := by
    intro q hq
    let Rhi := 5 * q / 2
    let Rlo := 5 * q / 3
    let M := max R (Rhi + 1)
    have hM_ge : R ≤ M := Nat.le_max_left _ _
    have hM_ge_hi : Rhi + 1 ≤ M := Nat.le_max_right _ _
    have hmono : sumRangeR R (fun r => if Rlo < r ∧ r ≤ Rhi then 0 else inv (ofNat (2 ^ r)) * ofNat (compCount q r)) ≤
        sumRangeR M (fun r => if Rlo < r ∧ r ≤ Rhi then 0 else inv (ofNat (2 ^ r)) * ofNat (compCount q r)) := by
      have hsp : M = R + (M - R) := by omega
      conv => rhs; arg 1; rw [hsp]
      rw [sumRangeR_append_fstv]
      have hnn := sumRangeR_nonneg (n := M - R) (f := fun i => if Rlo < R + i ∧ R + i ≤ Rhi then 0 else inv (ofNat (2 ^ (R + i))) * ofNat (compCount q (R + i)))
        (fun i _ => by
          by_cases h : Rlo < R + i ∧ R + i ≤ Rhi
          · rw [ite_eq_left_iff.mpr (fun hn => absurd h hn)]; exact le_refl 0
          · rw [ite_eq_right_iff.mpr (fun hc => absurd hc h)]; exact mul_nonneg (inv_nonneg (ofNat_nonneg _)) (ofNat_nonneg _))
      grind
    refine le_trans hmono ?_
    have hadd_band :
        sumRangeR M (fun r => if Rlo < r ∧ r ≤ Rhi then 0 else inv (ofNat (2 ^ r)) * ofNat (compCount q r)) +
        sumRangeR M (fun r => if Rlo < r ∧ r ≤ Rhi then inv (ofNat (2 ^ r)) * ofNat (compCount q r) else 0) =
        sumRangeR M (fun r => inv (ofNat (2 ^ r)) * ofNat (compCount q r)) := by
      rw [← sumRangeR_add]
      exact sumRangeR_congr fun r _ => by split <;> simp [EReal.zero_add, EReal.add_zero]
    have hband_eq : sumRangeR M (fun r => if Rlo < r ∧ r ≤ Rhi then inv (ofNat (2 ^ r)) * ofNat (compCount q r) else 0) =
        negBinBandMass q Rlo Rhi := by
      unfold negBinBandMass
      have hsp1 : M = (Rhi + 1) + (M - (Rhi + 1)) := by omega
      have hsp2 : Rhi + 1 = (Rlo + 1) + (Rhi - Rlo) := by omega
      conv => lhs; arg 1; rw [hsp1]
      rw [sumRangeR_append_fstv]
      have hhi0 : sumRangeR (M - (Rhi + 1)) (fun i =>
            if Rlo < Rhi + 1 + i ∧ Rhi + 1 + i ≤ Rhi then inv (ofNat (2 ^ (Rhi + 1 + i))) * ofNat (compCount q (Rhi + 1 + i)) else 0) = 0 := by
        have hc : sumRangeR (M - (Rhi + 1)) (fun i =>
              if Rlo < Rhi + 1 + i ∧ Rhi + 1 + i ≤ Rhi then inv (ofNat (2 ^ (Rhi + 1 + i))) * ofNat (compCount q (Rhi + 1 + i)) else 0) =
            sumRangeR (M - (Rhi + 1)) (fun _ => (0 : EReal)) :=
          sumRangeR_congr fun i _ => ite_eq_right_iff.mpr fun h => by omega
        rw [hc, sumRangeR_zero_fn]
      rw [hhi0, EReal.add_zero]
      conv => lhs; arg 1; rw [hsp2]
      rw [sumRangeR_append_fstv]
      have hlo0 : sumRangeR (Rlo + 1) (fun r =>
            if Rlo < r ∧ r ≤ Rhi then inv (ofNat (2 ^ r)) * ofNat (compCount q r) else 0) = 0 := by
        have hc : sumRangeR (Rlo + 1) (fun r =>
              if Rlo < r ∧ r ≤ Rhi then inv (ofNat (2 ^ r)) * ofNat (compCount q r) else 0) =
            sumRangeR (Rlo + 1) (fun _ => (0 : EReal)) :=
          sumRangeR_congr fun r hr => ite_eq_right_iff.mpr fun h => by omega
        rw [hc, sumRangeR_zero_fn]
      rw [hlo0, EReal.zero_add]
      apply sumRangeR_congr; intro i hi
      have hcond : Rlo < Rlo + 1 + i ∧ Rlo + 1 + i ≤ Rhi := by omega
      rw [ite_eq_left_iff.mpr (fun hn => absurd hcond hn)]
      have hqle : q ≤ Rlo + 1 + i := by dsimp only [Rlo]; omega
      rw [compCount_eq_binom hq (by omega)]
      unfold negBinWeight; rw [ite_eq_left_iff.mpr (fun hn => absurd hqle hn), EReal.mul_comm]
    have htot1 := compCount_prob_sum_le_one q M
    have hsub : sumRangeR M (fun r => if Rlo < r ∧ r ≤ Rhi then 0 else inv (ofNat (2 ^ r)) * ofNat (compCount q r)) ≤
        1 - negBinBandMass q Rlo Rhi := by
      rw [hband_eq] at hadd_band; grind
    exact le_trans hsub (one_sub_negBinBandMass_le hq)
  have hbad_le : sumRangeR R (fun r2 => if 5 * m / 3 < r2 ∧ r2 ≤ 5 * m / 2 then inv (ofNat (2 ^ r2)) * ofNat (badCount m r2 L) else 0) ≤
      ofNat m / (ofNat 3 * ofNat L) := by
    let Rlo := 5 * m / 3
    let Rhi := 5 * m / 2
    let M := max R (Rhi + 1)
    have hmono : sumRangeR R (fun r2 => if Rlo < r2 ∧ r2 ≤ Rhi then inv (ofNat (2 ^ r2)) * ofNat (badCount m r2 L) else 0) ≤
        sumRangeR M (fun r2 => if Rlo < r2 ∧ r2 ≤ Rhi then inv (ofNat (2 ^ r2)) * ofNat (badCount m r2 L) else 0) := by
      have hsp : M = R + (M - R) := by omega
      conv => rhs; arg 1; rw [hsp]
      rw [sumRangeR_append_fstv]
      have hnn := sumRangeR_nonneg (n := M - R) (f := fun i => if Rlo < R + i ∧ R + i ≤ Rhi then inv (ofNat (2 ^ (R + i))) * ofNat (badCount m (R + i) L) else 0)
        (fun i _ => by
          by_cases h : Rlo < R + i ∧ R + i ≤ Rhi
          · rw [ite_eq_left_iff.mpr (fun hn => absurd h hn)]; exact mul_nonneg (inv_nonneg (ofNat_nonneg _)) (ofNat_nonneg _)
          · rw [ite_eq_right_iff.mpr (fun hc => absurd hc h)]; exact le_refl 0)
      grind
    refine le_trans hmono ?_
    have heq_band : sumRangeR M (fun r2 => if Rlo < r2 ∧ r2 ≤ Rhi then inv (ofNat (2 ^ r2)) * ofNat (badCount m r2 L) else 0) =
        sumRangeR (Rhi - Rlo) (fun i => inv (ofNat (2 ^ (Rlo + 1 + i))) * ofNat (badCount m (Rlo + 1 + i) L)) := by
      have hsp1 : M = (Rhi + 1) + (M - (Rhi + 1)) := by omega
      have hsp2 : Rhi + 1 = (Rlo + 1) + (Rhi - Rlo) := by omega
      conv => lhs; arg 1; rw [hsp1]
      rw [sumRangeR_append_fstv]
      have hhi0 : sumRangeR (M - (Rhi + 1)) (fun i =>
            if Rlo < Rhi + 1 + i ∧ Rhi + 1 + i ≤ Rhi then inv (ofNat (2 ^ (Rhi + 1 + i))) * ofNat (badCount m (Rhi + 1 + i) L) else 0) = 0 := by
        have hc : sumRangeR (M - (Rhi + 1)) (fun i =>
              if Rlo < Rhi + 1 + i ∧ Rhi + 1 + i ≤ Rhi then inv (ofNat (2 ^ (Rhi + 1 + i))) * ofNat (badCount m (Rhi + 1 + i) L) else 0) =
            sumRangeR (M - (Rhi + 1)) (fun _ => (0 : EReal)) :=
          sumRangeR_congr fun i _ => ite_eq_right_iff.mpr fun h => by omega
        rw [hc, sumRangeR_zero_fn]
      rw [hhi0, EReal.add_zero]
      conv => lhs; arg 1; rw [hsp2]
      rw [sumRangeR_append_fstv]
      have hlo0 : sumRangeR (Rlo + 1) (fun r2 =>
            if Rlo < r2 ∧ r2 ≤ Rhi then inv (ofNat (2 ^ r2)) * ofNat (badCount m r2 L) else 0) = 0 := by
        have hc : sumRangeR (Rlo + 1) (fun r2 =>
              if Rlo < r2 ∧ r2 ≤ Rhi then inv (ofNat (2 ^ r2)) * ofNat (badCount m r2 L) else 0) =
            sumRangeR (Rlo + 1) (fun _ => (0 : EReal)) :=
          sumRangeR_congr fun r2 hr2 => ite_eq_right_iff.mpr fun h => by omega
        rw [hc, sumRangeR_zero_fn]
      rw [hlo0, EReal.zero_add]
      exact sumRangeR_congr fun i hi => ite_eq_left_iff.mpr fun hn => absurd (by omega : Rlo < Rlo + 1 + i ∧ Rlo + 1 + i ≤ Rhi) hn
    rw [heq_band]
    exact badCount_band_sum_le hL (by dsimp only [Rlo, Rhi]; omega)
  have h1 := mul_le_mul_of_nonneg_left (htail_gen k hk) (ofNat_nonneg 2)
  have h2 := mul_le_mul_of_nonneg_left (htail_gen m hm1) (ofNat_nonneg 2)
  have h3 := mul_le_mul_of_nonneg_left hbad_le (ofNat_nonneg 2)
  have h18 : (ofNat 2 : EReal) * ofNat 9 = ofNat 18 := by rw [← ofNat_mul]
  rw [← EReal.mul_assoc, h18] at h1 h2
  exact EReal.add_le_add (EReal.add_le_add (EReal.add_le_add h1 h2) h3) (le_refl _)

/-- **HEADLINE THEOREM 1 (`syrFixedTVTrunc_step_quasipoly_unconditional`)**:
    UNCONDITIONAL QUASI-POLYNOMIAL SINGLE-SHELL FIXED-SHIFT 3-ADIC TV DECAY
    (uniform over EVERY finite truncation `R : Nat`)! -/
theorem syrFixedTVTrunc_step_quasipoly_unconditional :
    ∃ C c : EReal, 0 < C ∧ 0 < c ∧
      ∀ n R : Nat, 2 ≤ n →
        syrFixedTVTrunc n (n + 1) R ≤ C * eexp (-(c * eln (ofNat n) * eln (ofNat n))) := by
  obtain ⟨C_fs, c_fs, hCfs_pos, hcfs_pos, hmaster⟩ := syrFixedTVTrunc_step_le_master
  -- Extract a concrete `D : Nat` (`D ≥ 1`) with `1 / ofNat D ≤ c_fs` via Archimedean `exists_nat_gt`!
  obtain ⟨D0, hD0⟩ := exists_nat_gt (inv c_fs)
  let D : Nat := max D0 1
  have hD1 : 1 ≤ D := Nat.le_max_right _ _
  have hD_pos : (0 : EReal) < ofNat D := ofNat_pos hD1
  have h1D_le_cfs : (1 : EReal) / ofNat D ≤ c_fs := by
    have hinv_lt : inv c_fs < ofNat D := lt_of_lt_of_le hD0 (ofNat_le_iff.mpr (Nat.le_max_left _ _))
    have h1 := mul_lt_mul_of_pos_left hinv_lt hcfs_pos
    rw [mul_inv_cancel (ne_of_lt hcfs_pos).symm] at h1
    have h2 := mul_le_mul_of_nonneg_right (le_of_lt h1) (inv_nonneg (le_of_lt hD_pos))
    have hcD := mul_inv_cancel (ne_of_lt hD_pos).symm
    rw [div_eq_mul_inv]; grind
  -- Choose decay rate `c_tv := 1 / ofNat (512 * D)`!
  let c_tv : EReal := 1 / ofNat (512 * D)
  have hctv_pos : 0 < c_tv := div_pos zero_lt_one (ofNat_pos (Nat.mul_pos (by decide) hD1))
  -- Choose threshold `N0 := 2 ^ (160 * D + 64)`!
  -- For `n ≥ N0`: `k = (n + 1) / 31 ≥ 2 ^ (160 * D + 58)` ⇒ `b = bitLenNat k ≥ 160 * D + 58`!
  -- Wait: use `N0 = 31 * 2 ^ (64 * D + 64)` so `k ≥ 2 ^ (64 * D + 64)` ⇒ `b ≥ 64 * D + 65`!
  let B0 : Nat := 128 * D + 64
  let N0 : Nat := 31 * 2 ^ B0
  have hN0_ge2 : 2 ≤ N0 := by
    have h1 : 1 ≤ 2 ^ B0 := pow2_pos_fstv B0
    dsimp only [N0]; omega
  -- Explicit constant `C` covering both `n < N0` and `n ≥ N0`!
  let C_pre : EReal := ofNat 36 + ofNat 1 + rpow (ofNat 2 * C_fs) ((1 : EReal) / 2)
  have hCpre_pos : 0 < C_pre := by
    have h1 : 0 < rpow (ofNat 2 * C_fs) ((1 : EReal) / 2) := by unfold rpow; exact eexp_pos _
    have h36 : (0 : EReal) < ofNat 36 := ofNat_pos (by decide)
    have h1' : (0 : EReal) < ofNat 1 := ofNat_pos (by decide)
    dsimp only [C_pre]; grind
  let C : EReal := C_pre + ofNat 2 * eexp (c_tv * eln (ofNat N0) * eln (ofNat N0))
  have hC_pos : 0 < C := by
    have h1 : 0 < ofNat 2 * eexp (c_tv * eln (ofNat N0) * eln (ofNat N0)) :=
      mul_pos (ofNat_pos (by decide)) (eexp_pos _)
    dsimp only [C]; grind
  refine ⟨C, c_tv, hC_pos, hctv_pos, fun n R hn => ?_⟩
  by_cases hbig : N0 ≤ n
  · -- LARGE `n ≥ N0`: split `n + 1 = m + k` with `k = (n + 1) / 31`, `m = n + 1 - k`!
    let k := (n + 1) / 31
    let m := n + 1 - k
    have hnk : n + 1 = m + k := by dsimp only [m, k]; omega
    have hk_ge_pow : 2 ^ B0 ≤ k := by dsimp only [k, N0] at *; omega
    have hk1 : 1 ≤ k := Nat.le_trans (pow2_pos_fstv B0) hk_ge_pow
    have h30k : 30 * k ≤ m := by dsimp only [m, k]; omega
    have hm_le : m ≤ n + 1 := by omega
    have hk_le_n : k ≤ n := by dsimp only [k]; omega
    have hk_ge30 : 30 ≤ k := Nat.le_trans (by decide : 30 ≤ 2 ^ 5)
      (Nat.le_trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by dsimp only [B0]; omega)) hk_ge_pow)
    have hn_le_32k : n ≤ 32 * k := by dsimp only [k]; omega
    let b := bitLenNat k
    have hb_ge : B0 + 1 ≤ b := by
      have h1 := bitLenNat_mono hk_ge_pow
      rw [bitLenNat_pow2 B0] at h1; exact h1
    have hb_big : 128 * D + 65 ≤ b := by dsimp only [B0] at hb_ge; omega
    -- Choose pure-`Nat` height cutoff `e := b * b / (16 * D)`, `L := 2 ^ e`!
    let e := b * b / (16 * D)
    let L := 2 ^ e
    have hL1 : 1 ≤ L := pow2_pos_fstv e
    have hM := hmaster n k m L R hnk hk1 h30k hL1
    refine le_trans hM ?_
    -- Relate `eln (ofNat n)` and `eln (ofNat k)` to `b = bitLenNat k`!
    have h2bm1 : 2 ^ (b - 1) ≤ k := pow2_bitLenNat_sub1_le_fstv hk1
    have hk_lt_2b : k < 2 ^ b := pow2_bitLenNat_gt_fstv k
    have hln_k_ge : ofNat (b - 1) / ofNat 2 ≤ eln (ofNat k) := by
      have h1 : eln (ofNat (2 ^ (b - 1))) ≤ eln (ofNat k) :=
        eln_mono (ofNat_pos (pow2_pos_fstv _)) (ofNat_le_iff.mpr h2bm1)
      have h2 : ofNat (b - 1) / ofNat 2 ≤ eln (ofNat (2 ^ (b - 1))) := by
        have h2p : (0 : EReal) < 2 := ofNat_pos (by decide : 0 < 2)
        have hpow : (ofNat (2 ^ (b - 1)) : EReal) = (2 : EReal) ^ (b - 1) := ofNat_pow_fstv 2 (b - 1)
        rw [hpow, eln_pow h2p (b - 1)]
        have hm' := mul_le_mul_of_nonneg_left eln2_ge_half_fstv (ofNat_nonneg (b - 1))
        have h2e : (ofNat 2 : EReal) = 2 := rfl
        rw [h2e]; simp only [div_eq_mul_inv] at hm' ⊢; grind
      exact le_trans h2 h1
    have hln_n_le : eln (ofNat n) ≤ ofNat (b + 5) := by
      have hn_lt : n < 2 ^ (b + 5) := by
        rw [Nat.pow_add, show 2 ^ 5 = 32 by decide]
        have : 32 * k < 32 * 2 ^ b := Nat.mul_lt_mul_of_pos_left hk_lt_2b (by decide)
        rw [Nat.mul_comm] at this; omega
      have h1 : eln (ofNat n) ≤ eln (ofNat (2 ^ (b + 5))) :=
        eln_mono (ofNat_pos (by omega)) (ofNat_le_iff.mpr (Nat.le_of_lt hn_lt))
      have h2 : eln (ofNat (2 ^ (b + 5))) ≤ ofNat (b + 5) := by
        have h2p : (0 : EReal) < 2 := ofNat_pos (by decide : 0 < 2)
        have hpow : (ofNat (2 ^ (b + 5)) : EReal) = (2 : EReal) ^ (b + 5) := ofNat_pow_fstv 2 (b + 5)
        rw [hpow, eln_pow h2p (b + 5)]
        have hm' := mul_le_mul_of_nonneg_left eln2_le_one_fstv (ofNat_nonneg (b + 5))
        rwa [EReal.mul_one] at hm'
      exact le_trans h1 h2
    -- Target exponent: `target := c_tv * eln n * eln n ≤ ofNat (b * b) / ofNat (256 * D)`!
    let target : EReal := c_tv * eln (ofNat n) * eln (ofNat n)
    have hlnn_nn : 0 ≤ eln (ofNat n) := by
      have := eln_mono zero_lt_one (ofNat_le_iff.mpr (by omega : 1 ≤ n)); rwa [eln_one] at this
    have hbp5_sq : (b + 5) * (b + 5) ≤ 2 * (b * b) := by
      have hb12 : 12 ≤ b := by omega
      have h1 : 10 * b + 25 ≤ b * b := by
        have h12b : 12 * b ≤ b * b := Nat.mul_le_mul_right b hb12
        omega
      have hexp : (b + 5) * (b + 5) = b * b + (10 * b + 25) := by grind
      omega
    have htarget_le : target ≤ ofNat (b * b) / ofNat (256 * D) := by
      dsimp only [target, c_tv]
      have hsq : eln (ofNat n) * eln (ofNat n) ≤ ofNat ((b + 5) * (b + 5)) := by
        rw [ofNat_mul]
        exact mul_le_mul hln_n_le hln_n_le hlnn_nn (ofNat_nonneg _)
      have hsq2 : eln (ofNat n) * eln (ofNat n) ≤ ofNat (2 * (b * b)) :=
        le_trans hsq (ofNat_le_iff.mpr hbp5_sq)
      have hm1' := mul_le_mul_of_nonneg_left hsq2 (div_nonneg (le_of_lt zero_lt_one) (ofNat_nonneg (512 * D)))
      have h512 : (ofNat (512 * D) : EReal) = ofNat 2 * ofNat (256 * D) := by
        rw [← ofNat_mul]; congr 1; omega
      have h2p : (0 : EReal) < ofNat 2 := ofNat_pos (by decide)
      have h256p : (0 : EReal) < ofNat (256 * D) := ofNat_pos (Nat.mul_pos (by decide) hD1)
      have hc2 := mul_inv_cancel (ne_of_lt h2p).symm
      have hc256 := mul_inv_cancel (ne_of_lt h256p).symm
      have hc512 := mul_inv_cancel (ne_of_lt (mul_pos h2p h256p)).symm
      have hinv512 : inv (ofNat (512 * D)) = inv (ofNat 2) * inv (ofNat (256 * D)) := by rw [h512]; grind
      have hR : (1 : EReal) / ofNat (512 * D) * ofNat (2 * (b * b)) = ofNat (b * b) / ofNat (256 * D) := by
        rw [ofNat_mul 2 (b * b), div_eq_mul_inv, div_eq_mul_inv, hinv512]; grind
      rw [hR] at hm1'
      have hassoc : (1 : EReal) / ofNat (512 * D) * eln (ofNat n) * eln (ofNat n) =
          (1 : EReal) / ofNat (512 * D) * (eln (ofNat n) * eln (ofNat n)) := by grind
      rwa [hassoc]
    -- Helper: `ofNat (b + 6) ≤ ofNat (b * b) / ofNat (128 * D)` (since `128 * D * (b + 6) ≤ b * b`)!
    have hlin_le_sq : 128 * D * (b + 6) ≤ b * b := by
      have h1 : 128 * D * b + 128 * D * 6 = 128 * D * (b + 6) := by rw [Nat.mul_add]
      have h2 : 128 * D + 64 ≤ b := by omega
      have h3 : (128 * D + 64) * b ≤ b * b := Nat.mul_le_mul_right b h2
      rw [Nat.add_mul] at h3
      have h4 : 128 * D * 6 ≤ 64 * b := by
        have h6 : 12 * D ≤ b := by omega
        have := Nat.mul_le_mul_left 64 h6
        have : 64 * (12 * D) = 128 * D * 6 := by omega
        omega
      omega
    -- Term 1 & 2: `(3125/3456)^(k/3) ≤ exp(-target)` and `(3125/3456)^(m/3) ≤ exp(-target)`!
    -- Since `3125/3456 ≤ 1 - 1/12 ≤ exp(-1/12)`, `(3125/3456)^(k/3) ≤ exp(-(k/3)/12) ≤ exp(-target)`!
    have hbase_le : ofNat 3125 / ofNat 3456 ≤ eexp (-(1 / ofNat 12)) := by
      have h3456p : (0 : EReal) < ofNat 3456 := ofNat_pos (by decide)
      have h12p : (0 : EReal) < ofNat 12 := ofNat_pos (by decide)
      have h11 : ofNat 3125 / ofNat 3456 ≤ ofNat 11 / ofNat 12 := by
        rw [div_le_iff h3456p]
        have hnat : ofNat 3125 * ofNat 12 ≤ ofNat 11 * ofNat 3456 := by
          rw [← ofNat_mul, ← ofNat_mul]; exact ofNat_le_iff.mpr (by decide)
        have hm' := mul_le_mul_of_nonneg_right hnat (inv_nonneg (le_of_lt h12p))
        have hc12 := mul_inv_cancel (ne_of_lt h12p).symm
        rw [div_eq_mul_inv]; grind
      have h11_eq : ofNat 11 / ofNat 12 = 1 - 1 / ofNat 12 := by
        have hc12 := mul_inv_cancel (ne_of_lt h12p).symm
        have h12 : (ofNat 12 : EReal) = ofNat 11 + 1 := by rw [← ofNat_one, ← ofNat_add]
        rw [div_eq_mul_inv, div_eq_mul_inv]; grind
      have hexp : 1 - 1 / ofNat 12 ≤ eexp (-(1 / ofNat 12)) := by
        have := one_add_le_eexp (-(1 / ofNat 12)); grind
      exact le_trans h11 (by rw [h11_eq]; exact hexp)
    have hk3_ge : target ≤ ofNat (k / 3) / ofNat 12 := by
      -- `target ≤ b^2 / (256 D) ≤ b^2`, and `b^2 * 36 ≤ 2^(b - 1) ≤ k` since `b ≥ 65`!
      have hsq_le_pow2 : ∀ t, 16 ≤ t → t * t * 36 + 36 ≤ 2 ^ (t - 1) := by
        intro t ht
        induction t with
        | zero => omega
        | succ t iht =>
          by_cases h16 : t < 16
          · have ht16 : t + 1 = 16 := by omega
            rw [ht16]; decide
          · have ih := iht (by omega)
            rw [Nat.add_sub_cancel]
            have hpow_step : 2 ^ t = 2 * 2 ^ (t - 1) := by
              conv => lhs; rw [show t = (t - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
            have hlin : (t + 1) * (t + 1) * 36 + 36 ≤ 2 * (t * t * 36 + 36) := by
              have h1 : 2 * t + 1 ≤ t * t := by
                have := Nat.mul_le_mul_right t (show 3 ≤ t by omega); omega
              have h2 : (t + 1) * (t + 1) = t * t + (2 * t + 1) := by grind
              omega
            omega
      have hkb : b * b * 36 + 36 ≤ k := Nat.le_trans (hsq_le_pow2 b (by omega)) h2bm1
      have h12 : b * b * 12 ≤ k / 3 := by omega
      have hnat : ofNat (b * b) * ofNat 12 ≤ ofNat (k / 3) := by
        rw [← ofNat_mul]; exact ofNat_le_iff.mpr h12
      have h12p : (0 : EReal) < ofNat 12 := ofNat_pos (by decide)
      have hc12 := mul_inv_cancel (ne_of_lt h12p).symm
      have hstep : ofNat (b * b) / ofNat (256 * D) ≤ ofNat (b * b) := by
        rw [div_le_iff (ofNat_pos (Nat.mul_pos (by decide) hD1))]
        have h1 : 1 ≤ 256 * D := by omega
        have := mul_le_mul_of_nonneg_left (ofNat_le_iff.mpr h1) (ofNat_nonneg (b * b))
        rwa [ofNat_one, EReal.mul_one] at this
      have hstep2 : ofNat (b * b) ≤ ofNat (k / 3) / ofNat 12 := by
        have hm' := mul_le_mul_of_nonneg_right hnat (inv_nonneg (le_of_lt h12p))
        rw [div_eq_mul_inv]; grind
      exact le_trans htarget_le (le_trans hstep hstep2)
    have hpow_exp : ∀ q : Nat, target ≤ ofNat (q / 3) / ofNat 12 →
        (ofNat 3125 / ofNat 3456) ^ (q / 3) ≤ eexp (-target) := by
      intro q hq
      have h1 := pow_mono_fstv (div_nonneg (ofNat_nonneg _) (ofNat_nonneg _)) hbase_le (q / 3)
      have he : (eexp (-(1 / ofNat 12))) ^ (q / 3) = eexp (-(ofNat (q / 3) / ofNat 12)) := by
        have hpow_e : ∀ (x : EReal) (s : Nat), (eexp x) ^ s = eexp (ofNat s * x) := by
          intro x s; induction s with
          | zero => rw [ofNat_zero, EReal.zero_mul, eexp_zero]; rfl
          | succ s ihs => change (eexp x) ^ s * eexp x = _; rw [ihs, ← eexp_add, ofNat_add, ofNat_one, EReal.add_mul, EReal.one_mul]
        rw [hpow_e]
        congr 1; simp only [div_eq_mul_inv]; grind
      rw [he] at h1
      exact le_trans h1 (eexp_mono (by grind))
    have hterm1 : ofNat 18 * (ofNat 3125 / ofNat 3456) ^ (k / 3) ≤ ofNat 18 * eexp (-target) :=
      mul_le_mul_of_nonneg_left (hpow_exp k hk3_ge) (ofNat_nonneg 18)
    have hterm2 : ofNat 18 * (ofNat 3125 / ofNat 3456) ^ (m / 3) ≤ ofNat 18 * eexp (-target) :=
      mul_le_mul_of_nonneg_left (hpow_exp m (le_trans hk3_ge (by
        have hkm : k / 3 ≤ m / 3 := by omega
        exact mul_le_mul_of_nonneg_right (ofNat_le_iff.mpr hkm) (inv_nonneg (ofNat_nonneg 12))))) (ofNat_nonneg 18)
    -- Term 3: `2 * m / (3 * L) ≤ eexp (-target)`!
    -- Check: `2 * m / 3 ≤ n + 1 ≤ 2^(b + 6)`, and `L = 2^e` with `e = b^2 / (16 D) ≥ 2 * target + (b + 6)`!
    have hterm3 : ofNat 2 * (ofNat m / (ofNat 3 * ofNat L)) ≤ ofNat 1 * eexp (-target) := by
      have hm_lt : 2 * m ≤ 3 * 2 ^ (b + 6) := by
        have h1 : n < 2 ^ (b + 5) := by
          rw [Nat.pow_add, show 2 ^ 5 = 32 by decide]
          have : 32 * k < 32 * 2 ^ b := Nat.mul_lt_mul_of_pos_left hk_lt_2b (by decide)
          rw [Nat.mul_comm] at this; omega
        have h2 : 2 ^ (b + 6) = 2 * 2 ^ (b + 5) := by rw [show b + 6 = (b + 5) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
        omega
      have hfrac_le : ofNat 2 * (ofNat m / (ofNat 3 * ofNat L)) ≤ ofNat (2 ^ (b + 6)) / ofNat L := by
        have h3p : (0 : EReal) < ofNat 3 := ofNat_pos (by decide)
        have hLp : (0 : EReal) < ofNat L := ofNat_pos hL1
        have hc3 := mul_inv_cancel (ne_of_lt h3p).symm
        have hcL := mul_inv_cancel (ne_of_lt hLp).symm
        have hc3L := mul_inv_cancel (ne_of_lt (mul_pos h3p hLp)).symm
        have hinv3L : inv (ofNat 3 * ofNat L) = inv (ofNat 3) * inv (ofNat L) := by grind
        have hnat := ofNat_le_iff.mpr hm_lt
        rw [ofNat_mul 2 m, ofNat_mul 3 (2 ^ (b + 6))] at hnat
        have hm' := mul_le_mul_of_nonneg_right hnat (mul_nonneg (inv_nonneg (le_of_lt h3p)) (inv_nonneg (le_of_lt hLp)))
        rw [div_eq_mul_inv, div_eq_mul_inv, hinv3L]; grind
      refine le_trans hfrac_le ?_
      -- `ofNat (2^(b+6)) / ofNat (2^e) ≤ eexp (b + 6 - e / 2) ≤ eexp (-target)`!
      have he_lb : ofNat (b + 6) + target ≤ ofNat e / ofNat 2 := by
        have he_nat : b * b ≤ 16 * D * (e + 1) := by
          dsimp only [e]
          have hdm := Nat.div_add_mod (b * b) (16 * D)
          have hmod := Nat.mod_lt (b * b) (Nat.mul_pos (by decide : 0 < 16) hD1)
          rw [Nat.mul_add, Nat.mul_one]; omega
        have hnat_e : 256 * D * (b + 6) + b * b ≤ 128 * D * e := by
          have h1 : 128 * D * e + 128 * D ≥ 8 * (b * b) := by
            have := Nat.mul_le_mul_left 8 he_nat
            rw [show 8 * (16 * D * (e + 1)) = 128 * D * e + 128 * D by grind] at this
            exact this
          have h2 : 128 * D ≤ b * b := by
            have : 128 * D * 1 ≤ 128 * D * (b + 6) := Nat.mul_le_mul_left _ (by omega)
            omega
          have h3 : 256 * D * (b + 6) = 2 * (128 * D * (b + 6)) := by grind
          omega
        have hR := ofNat_le_iff.mpr hnat_e
        rw [ofNat_add, ofNat_mul (256 * D) (b + 6), ofNat_mul (128 * D) e] at hR
        have h256p : (0 : EReal) < ofNat (256 * D) := ofNat_pos (Nat.mul_pos (by decide) hD1)
        have h128p : (0 : EReal) < ofNat (128 * D) := ofNat_pos (Nat.mul_pos (by decide) hD1)
        have h2p : (0 : EReal) < ofNat 2 := ofNat_pos (by decide)
        have hc256 := mul_inv_cancel (ne_of_lt h256p).symm
        have hc128 := mul_inv_cancel (ne_of_lt h128p).symm
        have hc2 := mul_inv_cancel (ne_of_lt h2p).symm
        have h256_eq : (ofNat (256 * D) : EReal) = ofNat 2 * ofNat (128 * D) := by rw [← ofNat_mul]; congr 1; omega
        have hm' := mul_le_mul_of_nonneg_right hR (inv_nonneg (le_of_lt h256p))
        have hinv256 : inv (ofNat (256 * D)) = inv (ofNat 2) * inv (ofNat (128 * D)) := by
          have hc := mul_inv_cancel (ne_of_lt (mul_pos h2p h128p)).symm
          rw [h256_eq]; grind
        have hstep : ofNat (b + 6) + ofNat (b * b) / ofNat (256 * D) ≤ ofNat e / ofNat 2 := by
          rw [div_eq_mul_inv, div_eq_mul_inv]
          have hL : (ofNat (256 * D) * ofNat (b + 6) + ofNat (b * b)) * inv (ofNat (256 * D)) =
              ofNat (b + 6) + ofNat (b * b) * inv (ofNat (256 * D)) := by grind
          have hRt : ofNat (128 * D) * ofNat e * inv (ofNat (256 * D)) = ofNat e * inv (ofNat 2) := by
            rw [hinv256]; grind
          rw [hL, hRt] at hm'; exact hm'
        exact le_trans (EReal.add_le_add (le_refl _) htarget_le) hstep
      have hnum_le := ofNat_pow2_le_eexp_fstv (b + 6)
      have hden_ge := eexp_half_le_ofNat_pow2_fstv e
      have hLp : (0 : EReal) < ofNat L := ofNat_pos hL1
      have hden_inv : inv (ofNat L) ≤ inv (eexp (ofNat e / ofNat 2)) := inv_le_inv (eexp_pos _) hden_ge
      have hdiv_le : ofNat (2 ^ (b + 6)) / ofNat L ≤ eexp (ofNat (b + 6)) * inv (eexp (ofNat e / ofNat 2)) := by
        rw [div_eq_mul_inv]
        exact mul_le_mul hnum_le hden_inv (inv_nonneg (le_of_lt hLp)) (le_of_lt (eexp_pos _))
      have hinv_eexp : inv (eexp (ofNat e / ofNat 2)) = eexp (-(ofNat e / ofNat 2)) := by
        have h1 : eexp (ofNat e / ofNat 2) * eexp (-(ofNat e / ofNat 2)) = 1 := by
          rw [← eexp_add, show ofNat e / ofNat 2 + -(ofNat e / ofNat 2) = 0 by grind, eexp_zero]
        have hc := mul_inv_cancel (ne_of_lt (eexp_pos (ofNat e / ofNat 2))).symm
        grind
      rw [hinv_eexp, ← eexp_add] at hdiv_le
      rw [ofNat_one, EReal.one_mul]
      exact le_trans hdiv_le (eexp_mono (by grind))
    -- Term 4: `m * √((L+1) * C_fs * exp(-c_fs (ln k)^2)) ≤ √(2 * C_fs) * exp(-target)`!
    -- Square both sides: `m^2 * (L+1) * C_fs * exp(-c_fs (ln k)^2) ≤ 2 * C_fs * exp(-2 * target)`,
    -- i.e. `m^2 * L * exp(2 * target) ≤ exp(c_fs * (ln k)^2)` (since `L + 1 ≤ 2 * L`)!
    have hterm4 : ofNat m * rpow (ofNat (L + 1) * C_fs * eexp (-(c_fs * eln (ofNat k) * eln (ofNat k)))) ((1 : EReal) / 2) ≤
        rpow (ofNat 2 * C_fs) ((1 : EReal) / 2) * eexp (-target) := by
      have hRHS_pos : 0 < rpow (ofNat 2 * C_fs) ((1 : EReal) / 2) * eexp (-target) :=
        mul_pos (by unfold rpow; exact eexp_pos _) (eexp_pos _)
      apply sq_le_imp_le_fstv hRHS_pos
      have hsqL : (ofNat m * rpow (ofNat (L + 1) * C_fs * eexp (-(c_fs * eln (ofNat k) * eln (ofNat k)))) ((1 : EReal) / 2)) *
            (ofNat m * rpow (ofNat (L + 1) * C_fs * eexp (-(c_fs * eln (ofNat k) * eln (ofNat k)))) ((1 : EReal) / 2)) =
          (ofNat m * ofNat m) * ofNat (L + 1) * C_fs * eexp (-(c_fs * eln (ofNat k) * eln (ofNat k))) := by
        have hpos := mul_pos (mul_pos (ofNat_pos (by omega : 0 < L + 1)) hCfs_pos) (eexp_pos (-(c_fs * eln (ofNat k) * eln (ofNat k))))
        have hr := rpow_half_mul_self_fstv hpos
        grind
      have hsqR : (rpow (ofNat 2 * C_fs) ((1 : EReal) / 2) * eexp (-target)) *
            (rpow (ofNat 2 * C_fs) ((1 : EReal) / 2) * eexp (-target)) =
          ofNat 2 * C_fs * eexp (-(ofNat 2 * target)) := by
        have hr := rpow_half_mul_self_fstv (mul_pos (ofNat_pos (by decide : 0 < 2)) hCfs_pos)
        have he2 : eexp (-target) * eexp (-target) = eexp (-(ofNat 2 * target)) := by
          rw [← eexp_add]; congr 1; have h2e : (ofNat 2 : EReal) = 2 := rfl; rw [h2e]; grind
        grind
      rw [hsqL, hsqR]
      -- `L + 1 ≤ 2 * L`, `m ≤ 2^(b+6)`, `L = 2^e` ⇒ `m^2 * (L+1) ≤ 2 * 2^(2*(b+6) + e) ≤ 2 * eexp(2*(b+6) + e)`!
      have hm_lt : m ≤ 2 ^ (b + 6) := by
        have h1 : n < 2 ^ (b + 5) := by
          rw [Nat.pow_add, show 2 ^ 5 = 32 by decide]
          have : 32 * k < 32 * 2 ^ b := Nat.mul_lt_mul_of_pos_left hk_lt_2b (by decide)
          rw [Nat.mul_comm] at this; omega
        have h2 : 2 ^ (b + 6) = 2 * 2 ^ (b + 5) := by rw [show b + 6 = (b + 5) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
        omega
      have hml_nat : m * m * (L + 1) ≤ 2 * 2 ^ (2 * (b + 6) + e) := by
        have hL2 : L + 1 ≤ 2 * L := by omega
        have hm2 : m * m ≤ 2 ^ (b + 6) * 2 ^ (b + 6) := Nat.mul_le_mul hm_lt hm_lt
        have h1 : m * m * (L + 1) ≤ (2 ^ (b + 6) * 2 ^ (b + 6)) * (2 * L) := Nat.mul_le_mul hm2 hL2
        have hpow : (2 ^ (b + 6) * 2 ^ (b + 6)) * (2 * 2 ^ e) = 2 * 2 ^ (2 * (b + 6) + e) := by
          rw [← Nat.pow_add, show b + 6 + (b + 6) = 2 * (b + 6) by omega,
              show 2 ^ (2 * (b + 6)) * (2 * 2 ^ e) = 2 * (2 ^ (2 * (b + 6)) * 2 ^ e) by ac_rfl,
              ← Nat.pow_add]
        dsimp only [L] at h1; rw [hpow] at h1; exact h1
      have hml_R : (ofNat m * ofNat m) * ofNat (L + 1) ≤ ofNat 2 * eexp (ofNat (2 * (b + 6) + e)) := by
        have hR := ofNat_le_iff.mpr hml_nat
        rw [ofNat_mul, ofNat_mul, ofNat_mul] at hR
        exact le_trans hR (mul_le_mul_of_nonneg_left (ofNat_pow2_le_eexp_fstv _) (ofNat_nonneg 2))
      -- Compare exponents: `2*(b+6) + e + 2*target ≤ c_fs * (ln k)^2`!
      -- Check: `c_fs * (ln k)^2 ≥ (1/D) * ((b-1)/2)^2 = (b-1)^2 / (4 D) ≥ b^2 / (8 D)`,
      -- while `2*(b+6) ≤ b^2 / (64 D)`, `e ≤ b^2 / (16 D)`, `2*target ≤ b^2 / (128 D)`!
      -- Total: `(1/64 + 1/16 + 1/128) = 11/128 < 16/128 = 1/8`!
      have hexp_cmp : ofNat (2 * (b + 6) + e) + ofNat 2 * target ≤ c_fs * eln (ofNat k) * eln (ofNat k) := by
        have hbm1_sq : b * b ≤ 2 * ((b - 1) * (b - 1)) := by
          have hb10 : 10 ≤ b := by omega
          have h1 : (b - 1) * (b - 1) + (2 * b - 1) = b * b := by
            have : (b - 1 + 1) * (b - 1 + 1) = (b - 1) * (b - 1) + 2 * (b - 1) + 1 := by grind
            rw [show b - 1 + 1 = b by omega] at this; omega
          have h2 : 2 * b - 1 ≤ (b - 1) * (b - 1) := by
            have := Nat.mul_le_mul_right (b - 1) (show 3 ≤ b - 1 by omega); omega
          omega
        have hcfs_lb : ofNat (b * b) / ofNat (8 * D) ≤ c_fs * eln (ofNat k) * eln (ofNat k) := by
          have hsqk : (ofNat (b - 1) / ofNat 2) * (ofNat (b - 1) / ofNat 2) ≤ eln (ofNat k) * eln (ofNat k) :=
            mul_le_mul hln_k_ge hln_k_ge (div_nonneg (ofNat_nonneg _) (ofNat_nonneg 2))
              (le_trans (div_nonneg (ofNat_nonneg _) (ofNat_nonneg 2)) hln_k_ge)
          have h1 := mul_le_mul h1D_le_cfs hsqk
            (mul_nonneg (div_nonneg (ofNat_nonneg _) (ofNat_nonneg 2)) (div_nonneg (ofNat_nonneg _) (ofNat_nonneg 2)))
            (le_of_lt hcfs_pos)
          have hrew : (1 : EReal) / ofNat D * ((ofNat (b - 1) / ofNat 2) * (ofNat (b - 1) / ofNat 2)) =
              ofNat ((b - 1) * (b - 1)) / ofNat (4 * D) := by
            have h2p : (0 : EReal) < ofNat 2 := ofNat_pos (by decide)
            have hc2 := mul_inv_cancel (ne_of_lt h2p).symm
            have hcD := mul_inv_cancel (ne_of_lt hD_pos).symm
            have h4D : (ofNat (4 * D) : EReal) = ofNat 2 * ofNat 2 * ofNat D := by
              rw [← ofNat_mul, ← ofNat_mul]
            have hinv4D : inv (ofNat (4 * D)) = inv (ofNat 2) * inv (ofNat 2) * inv (ofNat D) := by
              have hc := mul_inv_cancel (ne_of_lt (mul_pos (mul_pos h2p h2p) hD_pos)).symm
              rw [h4D]; grind
            rw [ofNat_mul (b - 1) (b - 1), div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, hinv4D]; grind
          rw [hrew] at h1
          have h2 : ofNat (b * b) / ofNat (8 * D) ≤ ofNat ((b - 1) * (b - 1)) / ofNat (4 * D) := by
            have hR := ofNat_le_iff.mpr hbm1_sq
            rw [ofNat_mul 2 ((b - 1) * (b - 1))] at hR
            have h2p : (0 : EReal) < ofNat 2 := ofNat_pos (by decide)
            have h4Dp : (0 : EReal) < ofNat (4 * D) := ofNat_pos (Nat.mul_pos (by decide) hD1)
            have hc2 := mul_inv_cancel (ne_of_lt h2p).symm
            have hc4D := mul_inv_cancel (ne_of_lt h4Dp).symm
            have h8D : (ofNat (8 * D) : EReal) = ofNat 2 * ofNat (4 * D) := by rw [← ofNat_mul]; congr 1; omega
            have hinv8D : inv (ofNat (8 * D)) = inv (ofNat 2) * inv (ofNat (4 * D)) := by
              have hc := mul_inv_cancel (ne_of_lt (mul_pos h2p h4Dp)).symm
              rw [h8D]; grind
            have hm' := mul_le_mul_of_nonneg_right hR (inv_nonneg (le_of_lt (mul_pos h2p h4Dp)))
            rw [div_eq_mul_inv, div_eq_mul_inv, hinv8D]
            have hinv' : inv (ofNat 2 * ofNat (4 * D)) = inv (ofNat 2) * inv (ofNat (4 * D)) := by
              have hc := mul_inv_cancel (ne_of_lt (mul_pos h2p h4Dp)).symm; grind
            rw [hinv'] at hm'; grind
          have hassoc : c_fs * eln (ofNat k) * eln (ofNat k) = c_fs * (eln (ofNat k) * eln (ofNat k)) := by grind
          rw [hassoc]; exact le_trans h2 h1
        have hlhs_le : ofNat (2 * (b + 6) + e) + ofNat 2 * target ≤ ofNat (b * b) / ofNat (8 * D) := by
          -- `128 D * (2 * (b + 6) + e) + b^2 ≤ 16 * b^2`!
          have he_ub : 16 * D * e ≤ b * b := Nat.mul_div_le (b * b) (16 * D)
          have hnat : 128 * D * (2 * (b + 6) + e) + b * b ≤ 16 * (b * b) := by
            have h1 : 128 * D * (2 * (b + 6)) = 2 * (128 * D * (b + 6)) := by grind
            have h2 : 128 * D * e = 8 * (16 * D * e) := by grind
            have h3 := Nat.mul_le_mul_left 8 he_ub
            rw [Nat.mul_add, h1, h2]; omega
          have hR := ofNat_le_iff.mpr hnat
          rw [ofNat_add, ofNat_mul (128 * D), ofNat_mul 16 (b * b)] at hR
          have h128p : (0 : EReal) < ofNat (128 * D) := ofNat_pos (Nat.mul_pos (by decide) hD1)
          have h16p : (0 : EReal) < ofNat 16 := ofNat_pos (by decide)
          have h8Dp : (0 : EReal) < ofNat (8 * D) := ofNat_pos (Nat.mul_pos (by decide) hD1)
          have h2p : (0 : EReal) < ofNat 2 := ofNat_pos (by decide)
          have hc128 := mul_inv_cancel (ne_of_lt h128p).symm
          have hc16 := mul_inv_cancel (ne_of_lt h16p).symm
          have hc8D := mul_inv_cancel (ne_of_lt h8Dp).symm
          have hc2 := mul_inv_cancel (ne_of_lt h2p).symm
          have h128_eq : (ofNat (128 * D) : EReal) = ofNat 16 * ofNat (8 * D) := by rw [← ofNat_mul]; congr 1; omega
          have hinv128 : inv (ofNat (128 * D)) = inv (ofNat 16) * inv (ofNat (8 * D)) := by
            have hc := mul_inv_cancel (ne_of_lt (mul_pos h16p h8Dp)).symm; rw [h128_eq]; grind
          have h256_eq : (ofNat (256 * D) : EReal) = ofNat 2 * ofNat (128 * D) := by rw [← ofNat_mul]; congr 1; omega
          have hinv256 : inv (ofNat (256 * D)) = inv (ofNat 2) * inv (ofNat (128 * D)) := by
            have hc := mul_inv_cancel (ne_of_lt (mul_pos h2p h128p)).symm; rw [h256_eq]; grind
          have h2t : ofNat 2 * target ≤ ofNat (b * b) * inv (ofNat (128 * D)) := by
            have hm' := mul_le_mul_of_nonneg_left htarget_le (ofNat_nonneg 2)
            rw [div_eq_mul_inv, hinv256] at hm'; grind
          have hm' := mul_le_mul_of_nonneg_right hR (inv_nonneg (le_of_lt h128p))
          have hL : (ofNat (128 * D) * ofNat (2 * (b + 6) + e) + ofNat (b * b)) * inv (ofNat (128 * D)) =
              ofNat (2 * (b + 6) + e) + ofNat (b * b) * inv (ofNat (128 * D)) := by grind
          have hRt : ofNat 16 * ofNat (b * b) * inv (ofNat (128 * D)) = ofNat (b * b) / ofNat (8 * D) := by
            rw [div_eq_mul_inv, hinv128]; grind
          rw [hL, hRt] at hm'; grind
        exact le_trans hlhs_le hcfs_lb
      have h1 := mul_le_mul_of_nonneg_right hml_R (mul_nonneg (le_of_lt hCfs_pos) (le_of_lt (eexp_pos (-(c_fs * eln (ofNat k) * eln (ofNat k))))))
      have h2 : ofNat 2 * eexp (ofNat (2 * (b + 6) + e)) * (C_fs * eexp (-(c_fs * eln (ofNat k) * eln (ofNat k)))) =
          ofNat 2 * C_fs * eexp (ofNat (2 * (b + 6) + e) + -(c_fs * eln (ofNat k) * eln (ofNat k))) := by
        rw [eexp_add]; grind
      have h3 : eexp (ofNat (2 * (b + 6) + e) + -(c_fs * eln (ofNat k) * eln (ofNat k))) ≤ eexp (-(ofNat 2 * target)) :=
        eexp_mono (by grind)
      have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg (ofNat_nonneg 2) (le_of_lt hCfs_pos))
      have h1' : (ofNat m * ofNat m) * ofNat (L + 1) * C_fs * eexp (-(c_fs * eln (ofNat k) * eln (ofNat k))) ≤
          ofNat 2 * eexp (ofNat (2 * (b + 6) + e)) * (C_fs * eexp (-(c_fs * eln (ofNat k) * eln (ofNat k)))) := by
        grind
      exact le_trans h1' (by rw [h2]; exact h4)
    -- Sum all 4 terms!
    have hsum4 := EReal.add_le_add (EReal.add_le_add (EReal.add_le_add hterm1 hterm2) hterm3) hterm4
    refine le_trans hsum4 ?_
    have h36 : (ofNat 18 : EReal) * eexp (-target) + ofNat 18 * eexp (-target) = ofNat 36 * eexp (-target) := by
      have h36e : (ofNat 36 : EReal) = ofNat 18 + ofNat 18 := by rw [← ofNat_add]
      rw [h36e, EReal.add_mul]
    have hfact : ofNat 18 * eexp (-target) + ofNat 18 * eexp (-target) +
        ofNat 1 * eexp (-target) + rpow (ofNat 2 * C_fs) ((1 : EReal) / 2) * eexp (-target) =
        C_pre * eexp (-target) := by
      rw [h36]; dsimp only [C_pre]; grind
    rw [hfact]
    have hCpre_le : C_pre ≤ C := by
      have hnn : 0 ≤ ofNat 2 * eexp (c_tv * eln (ofNat N0) * eln (ofNat N0)) :=
        mul_nonneg (ofNat_nonneg 2) (le_of_lt (eexp_pos _))
      dsimp only [C]; grind
    exact mul_le_mul_of_nonneg_right hCpre_le (le_of_lt (eexp_pos _))
  · -- SMALL `2 ≤ n < N0`: trivial bound `syrFixedTVTrunc n (n + 1) R ≤ 2 ≤ C * exp(-c_tv (ln n)^2)`!
    have htriv : syrFixedTVTrunc n (n + 1) R ≤ ofNat 2 := by
      unfold syrFixedTVTrunc
      have h1 : sumRangeR R (fun r => syrFixedTVAt n (n + 1) r) ≤
          sumRangeR R (fun r => ofNat 2 * (inv (ofNat (2 ^ r)) * ofNat (compCount (n + 1) r))) := by
        apply sumRangeR_le; intro r _
        have heq : syrFixedTVAt n (n + 1) r =
            sumRangeR (3 ^ (n + 1)) (fun u =>
              (shellDiff n (fun v => inv (ofNat (2 ^ r)) * ofNat (fixedShiftCount (n + 1) r v)) u).abs) := by
          unfold syrFixedTVAt shellDiff
          rw [← sumRangeR_mul_left]
          apply sumRangeR_congr; intro u _
          have h2nn : (0 : EReal) ≤ inv (ofNat (2 ^ r)) := inv_nonneg (ofNat_nonneg _)
          rw [← abs_of_nonneg h2nn, ← abs_mul, abs_of_nonneg h2nn]
          congr 1
          have hmar : sumRangeR 3 (fun j => inv (ofNat (2 ^ r)) * ofNat (fixedShiftCount (n + 1) r (u % 3 ^ n + j * 3 ^ n))) =
              inv (ofNat (2 ^ r)) * ofNat (fixedShiftMargin n (n + 1) r (u % 3 ^ n)) := by
            rw [sumRangeR_mul_left, sumRangeR_ofNat_fstv]
            unfold fixedShiftMargin
            rw [show n + 1 - n = 1 by omega, Nat.pow_one]
          rw [hmar, show n + 1 - n = 1 by omega, Nat.pow_one, div_eq_mul_inv, div_eq_mul_inv]; grind
        rw [heq]
        have h2 := shellDiff_l1_le_two_sum (n := n) (f := fun v => inv (ofNat (2 ^ r)) * ofNat (fixedShiftCount (n + 1) r v))
          (fun _ => mul_nonneg (inv_nonneg (ofNat_nonneg _)) (ofNat_nonneg _))
        rw [sumRangeR_mul_left, sumRangeR_ofNat_fstv] at h2
        exact h2
      refine le_trans h1 ?_
      rw [sumRangeR_mul_left]
      have h2 := mul_le_mul_of_nonneg_left (compCount_prob_sum_le_one (n + 1) R) (ofNat_nonneg 2)
      rwa [EReal.mul_one] at h2
    refine le_trans htriv ?_
    have hln_mono : eln (ofNat n) ≤ eln (ofNat N0) :=
      eln_mono (ofNat_pos (by omega)) (ofNat_le_iff.mpr (by omega))
    have hln_nn : 0 ≤ eln (ofNat n) := by
      have := eln_mono zero_lt_one (ofNat_le_iff.mpr (by omega : 1 ≤ n)); rwa [eln_one] at this
    have hsq : c_tv * eln (ofNat n) * eln (ofNat n) ≤ c_tv * eln (ofNat N0) * eln (ofNat N0) := by
      have h1 := mul_le_mul hln_mono hln_mono hln_nn (le_trans hln_nn hln_mono)
      have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hctv_pos)
      grind
    have h1le : 1 ≤ eexp (c_tv * eln (ofNat N0) * eln (ofNat N0)) *
        eexp (-(c_tv * eln (ofNat n) * eln (ofNat n))) := by
      rw [← eexp_add, ← eexp_zero]
      exact eexp_mono (by grind)
    have h2le := mul_le_mul_of_nonneg_left h1le (ofNat_nonneg 2)
    rw [EReal.mul_one] at h2le
    have hCge : ofNat 2 * eexp (c_tv * eln (ofNat N0) * eln (ofNat N0)) ≤ C := by
      dsimp only [C]; have := le_of_lt hCpre_pos; grind
    have h3 := mul_le_mul_of_nonneg_right hCge (le_of_lt (eexp_pos (-(c_tv * eln (ofNat n) * eln (ofNat n)))))
    grind

/-- **HEADLINE THEOREM 2 (`syrFixedTVTrunc_step_superpoly_unconditional`)**:
    For EVERY `K : Nat`, there exists `C > 0` such that for EVERY `n ≥ 1` and EVERY `R : Nat`:
      `(ofNat n) ^ K * syrFixedTVTrunc n (n + 1) R ≤ C`! -/
theorem syrFixedTVTrunc_step_superpoly_unconditional (K : Nat) :
    ∃ C : EReal, 0 < C ∧ ∀ n R : Nat, 1 ≤ n →
      (ofNat n) ^ K * syrFixedTVTrunc n (n + 1) R ≤ C := by
  obtain ⟨C0, c, hC0_pos, hc_pos, hqp⟩ := syrFixedTVTrunc_step_quasipoly_unconditional
  let B : EReal := eexp (ofNat K * ofNat K / (4 * c))
  have hB_pos : 0 < B := eexp_pos _
  let C : EReal := C0 * B + ofNat 2
  have hC_pos : 0 < C := by
    have h1 : 0 < C0 * B := mul_pos hC0_pos hB_pos
    have h2 : (0 : EReal) < ofNat 2 := ofNat_pos (by decide)
    dsimp only [C]; grind
  refine ⟨C, hC_pos, fun n R hn => ?_⟩
  by_cases hn2 : 2 ≤ n
  · have h1 := hqp n R hn2
    have hpow_pos : (0 : EReal) < (ofNat n) ^ K := by
      rw [← ofNat_pow_fstv]; exact ofNat_pos (Nat.pow_pos (by omega))
    have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt hpow_pos)
    refine le_trans hmul ?_
    have hpow_eq : (ofNat n) ^ K = eexp (ofNat K * eln (ofNat n)) := by
      rw [← eln_pow (ofNat_pos (by omega : 0 < n)) K, eexp_eln hpow_pos]
    have hre : (ofNat n) ^ K * (C0 * eexp (-(c * eln (ofNat n) * eln (ofNat n)))) =
        C0 * eexp (ofNat K * eln (ofNat n) - c * eln (ofNat n) * eln (ofNat n)) := by
      rw [hpow_eq, show ofNat K * eln (ofNat n) - c * eln (ofNat n) * eln (ofNat n) =
          ofNat K * eln (ofNat n) + -(c * eln (ofNat n) * eln (ofNat n)) by grind, eexp_add]
      grind
    rw [hre]
    have hsq_le : ofNat K * eln (ofNat n) - c * eln (ofNat n) * eln (ofNat n) ≤
        ofNat K * ofNat K / (4 * c) := by
      have h4c_pos : 0 < (4 : EReal) * c := mul_pos (ofNat_pos (by decide : 0 < 4)) hc_pos
      have hc4 := mul_inv_cancel (ne_of_lt h4c_pos).symm
      have hsq : 0 ≤ (2 * c * eln (ofNat n) - ofNat K) * (2 * c * eln (ofNat n) - ofNat K) := sq_nonneg _
      have hm := mul_le_mul_of_nonneg_right hsq (inv_nonneg (le_of_lt h4c_pos))
      rw [EReal.zero_mul] at hm
      have hlin_id : (2 * c * eln (ofNat n) - ofNat K) * (2 * c * eln (ofNat n) - ofNat K) * inv (4 * c) =
          ofNat K * ofNat K * inv (4 * c) - (ofNat K * eln (ofNat n) - c * eln (ofNat n) * eln (ofNat n)) := by
        have h4 : (4 : EReal) * c = 2 * 2 * c := by grind
        grind
      rw [hlin_id] at hm
      rw [div_eq_mul_inv]; clear hqp h1 hmul hre hpow_eq hpow_pos hsq hlin_id; grind
    have he := mul_le_mul_of_nonneg_left (eexp_mono hsq_le) (le_of_lt hC0_pos)
    have h2nn : (0 : EReal) ≤ ofNat 2 := ofNat_nonneg 2
    have hC_ge : C0 * B ≤ C := by dsimp only [C]; grind
    exact le_trans he hC_ge
  · have hn1 : n = 1 := by omega
    subst hn1
    have h1pow : ∀ t : Nat, (ofNat 1 : EReal) ^ t = 1 := by
      intro t; rw [ofNat_one]; induction t with | zero => rfl | succ j ih => change (1 : EReal) ^ j * 1 = 1; rw [ih, EReal.mul_one]
    rw [h1pow K, EReal.one_mul]
    have htriv : syrFixedTVTrunc 1 2 R ≤ ofNat 2 := by
      unfold syrFixedTVTrunc
      have h1 : sumRangeR R (fun r => syrFixedTVAt 1 2 r) ≤
          sumRangeR R (fun r => ofNat 2 * (inv (ofNat (2 ^ r)) * ofNat (compCount 2 r))) := by
        apply sumRangeR_le; intro r _
        have heq : syrFixedTVAt 1 2 r =
            sumRangeR (3 ^ 2) (fun u =>
              (shellDiff 1 (fun v => inv (ofNat (2 ^ r)) * ofNat (fixedShiftCount 2 r v)) u).abs) := by
          unfold syrFixedTVAt shellDiff
          rw [← sumRangeR_mul_left]
          apply sumRangeR_congr; intro u _
          have h2nn : (0 : EReal) ≤ inv (ofNat (2 ^ r)) := inv_nonneg (ofNat_nonneg _)
          rw [← abs_of_nonneg h2nn, ← abs_mul, abs_of_nonneg h2nn]
          congr 1
          have hmar : sumRangeR 3 (fun j => inv (ofNat (2 ^ r)) * ofNat (fixedShiftCount 2 r (u % 3 ^ 1 + j * 3 ^ 1))) =
              inv (ofNat (2 ^ r)) * ofNat (fixedShiftMargin 1 2 r (u % 3 ^ 1)) := by
            rw [sumRangeR_mul_left, sumRangeR_ofNat_fstv]
            unfold fixedShiftMargin; rfl
          rw [hmar, show 2 - 1 = 1 by decide, Nat.pow_one, div_eq_mul_inv, div_eq_mul_inv]; grind
        rw [heq]
        have h2 := shellDiff_l1_le_two_sum (n := 1) (f := fun v => inv (ofNat (2 ^ r)) * ofNat (fixedShiftCount 2 r v))
          (fun _ => mul_nonneg (inv_nonneg (ofNat_nonneg _)) (ofNat_nonneg _))
        rw [sumRangeR_mul_left, sumRangeR_ofNat_fstv] at h2
        exact h2
      refine le_trans h1 ?_
      rw [sumRangeR_mul_left]
      have h2 := mul_le_mul_of_nonneg_left (compCount_prob_sum_le_one 2 R) (ofNat_nonneg 2)
      rwa [EReal.mul_one] at h2
    have hnn : 0 ≤ C0 * B := mul_nonneg (le_of_lt hC0_pos) (le_of_lt hB_pos)
    dsimp only [C]; clear hqp h1pow; grind

/-- **HEADLINE THEOREM 3 (`syrFixedTVTrunc_uniform_superpoly_unconditional`)**:
    UNCONDITIONAL UNIFORM ALL-`m`, ALL-`R` SUPER-POLYNOMIAL FIXED-SHIFT 3-ADIC TV TAIL DECAY!
    For EVERY `K : Nat`, there exists `C > 0` such that for EVERY `1 ≤ M ≤ m` and EVERY `R : Nat`:
      `(ofNat M) ^ K * syrFixedTVTrunc M m R ≤ C`! -/
theorem syrFixedTVTrunc_uniform_superpoly_unconditional (K : Nat) :
    ∃ C : EReal, 0 < C ∧ ∀ M m R : Nat, 1 ≤ M → M ≤ m →
      (ofNat M) ^ K * syrFixedTVTrunc M m R ≤ C := by
  obtain ⟨C0, hC0_pos, hstep⟩ := syrFixedTVTrunc_step_superpoly_unconditional (K + 2)
  refine ⟨ofNat 2 * C0, mul_pos (ofNat_pos (by decide)) hC0_pos, fun M m R hM hMm => ?_⟩
  let d := m - M
  have hm_eq : m = M + d := by omega
  rw [hm_eq]
  have htel := syrFixedTVTrunc_telescope M d R
  have hMp : (0 : EReal) < (ofNat M) ^ K := by rw [← ofNat_pow_fstv]; exact ofNat_pos (Nat.pow_pos hM)
  refine le_trans (mul_le_mul_of_nonneg_left htel (le_of_lt hMp)) ?_
  rw [← sumRangeR_mul_left]
  -- Bound each term `(ofNat M)^K * syrFixedTVTrunc (M+i) (M+i+1) R ≤ 2 * C0 * (1/(M+i) - 1/(M+i+1))`!
  have hterm : ∀ i, (ofNat M) ^ K * syrFixedTVTrunc (M + i) (M + i + 1) R ≤
      ofNat 2 * C0 * (inv (ofNat (M + i)) - inv (ofNat (M + i + 1))) := by
    intro i
    have hMi : 1 ≤ M + i := by omega
    have hsp := hstep (M + i) R hMi
    -- `(M + i) * (M + i + 1) ≤ 2 * (M + i)^2`, and `M^K ≤ (M + i)^K`!
    have hpow_le : (ofNat M) ^ K * (ofNat (M + i) * ofNat (M + i + 1)) ≤
        ofNat 2 * (ofNat (M + i)) ^ (K + 2) := by
      have hnat : M ^ K * ((M + i) * (M + i + 1)) ≤ 2 * (M + i) ^ (K + 2) := by
        have h1 : M ^ K ≤ (M + i) ^ K := Nat.pow_le_pow_left (by omega) K
        have h2 : M + i + 1 ≤ 2 * (M + i) := by omega
        have h3 : (M + i) * (M + i + 1) ≤ 2 * ((M + i) * (M + i)) := by
          have hmul := Nat.mul_le_mul_left (M + i) h2
          have hrew : (M + i) * (2 * (M + i)) = 2 * ((M + i) * (M + i)) := by ac_rfl
          omega
        have h4 := Nat.mul_le_mul h1 h3
        have h5 : (M + i) ^ K * (2 * ((M + i) * (M + i))) = 2 * (M + i) ^ (K + 2) := by
          rw [Nat.pow_add, Nat.pow_succ, Nat.pow_one]; ac_rfl
        rwa [h5] at h4
      have hR := ofNat_le_iff.mpr hnat
      rw [ofNat_mul, ofNat_mul, ofNat_mul, ofNat_pow_fstv, ofNat_pow_fstv] at hR
      exact hR
    have hsub_eq : inv (ofNat (M + i)) - inv (ofNat (M + i + 1)) =
        inv (ofNat (M + i) * ofNat (M + i + 1)) := by
      have hp1 : (0 : EReal) < ofNat (M + i) := ofNat_pos hMi
      have hp2 : (0 : EReal) < ofNat (M + i + 1) := ofNat_pos (by omega)
      have hc1 := mul_inv_cancel (ne_of_lt hp1).symm
      have hc2 := mul_inv_cancel (ne_of_lt hp2).symm
      have hc12 := mul_inv_cancel (ne_of_lt (mul_pos hp1 hp2)).symm
      have hdiff : (ofNat (M + i + 1) : EReal) = ofNat (M + i) + 1 := by rw [ofNat_add, ofNat_one]
      have hinv12 : inv (ofNat (M + i) * ofNat (M + i + 1)) = inv (ofNat (M + i)) * inv (ofNat (M + i + 1)) := by grind
      rw [hinv12]; grind
    rw [hsub_eq]
    have hp12 : (0 : EReal) < ofNat (M + i) * ofNat (M + i + 1) :=
      mul_pos (ofNat_pos hMi) (ofNat_pos (by omega))
    have hc12 := mul_inv_cancel (ne_of_lt hp12).symm
    have htv_nn := syrFixedTVTrunc_nonneg (M + i) (M + i + 1) R
    have h1 := mul_le_mul_of_nonneg_right hpow_le htv_nn
    have h2 := mul_le_mul_of_nonneg_left hsp (ofNat_nonneg 2)
    have h3 : (ofNat M) ^ K * (ofNat (M + i) * ofNat (M + i + 1)) * syrFixedTVTrunc (M + i) (M + i + 1) R ≤
        ofNat 2 * C0 := by
      have hre : ofNat 2 * (ofNat (M + i)) ^ (K + 2) * syrFixedTVTrunc (M + i) (M + i + 1) R =
          ofNat 2 * ((ofNat (M + i)) ^ (K + 2) * syrFixedTVTrunc (M + i) (M + i + 1) R) := by grind
      rw [hre] at h1; exact le_trans h1 h2
    have h4 := mul_le_mul_of_nonneg_right h3 (inv_nonneg (le_of_lt hp12))
    grind
  refine le_trans (sumRangeR_le fun i _ => hterm i) ?_
  rw [sumRangeR_mul_left]
  -- Exact finite telescoping sum: `∑_{i < d} (1/(M+i) - 1/(M+i+1)) = 1/M - 1/(M+d) ≤ 1`!
  have htele_sum : sumRangeR d (fun i => inv (ofNat (M + i)) - inv (ofNat (M + i + 1))) =
      inv (ofNat M) - inv (ofNat (M + d)) := by
    induction d with
    | zero => rw [sumRangeR_zero, Nat.add_zero]; grind
    | succ d ih =>
      rw [sumRangeR_succ, ih, show M + (d + 1) = M + d + 1 by omega]; grind
  rw [htele_sum]
  have hinv_le1 : inv (ofNat M) - inv (ofNat (M + d)) ≤ 1 := by
    have h1 : inv (ofNat M) ≤ inv (1 : EReal) := inv_le_inv zero_lt_one (by rw [← ofNat_one]; exact ofNat_le_iff.mpr hM)
    have hi1 : inv (1 : EReal) = 1 := by have := mul_inv_cancel (ne_of_lt zero_lt_one).symm; rwa [EReal.one_mul] at this
    have hnn : 0 ≤ inv (ofNat (M + d)) := inv_nonneg (ofNat_nonneg _)
    rw [hi1] at h1; grind
  have hm := mul_le_mul_of_nonneg_left hinv_le1 (mul_nonneg (ofNat_nonneg 2) (le_of_lt hC0_pos))
  rwa [EReal.mul_one] at hm

/-- **HEADLINE THEOREM 4 (`syrFixedTVTrunc_uniform_inv_unconditional`)**:
    UNCONDITIONAL UNIFORM `O(1 / M)` FIXED-SHIFT 3-ADIC TV TAIL BOUND
    (valid simultaneously for ALL `1 ≤ M ≤ m` and ALL finite truncations `R : Nat`)! -/
theorem syrFixedTVTrunc_uniform_inv_unconditional :
    ∃ C : EReal, 0 < C ∧ ∀ M m R : Nat, 1 ≤ M → M ≤ m →
      ofNat M * syrFixedTVTrunc M m R ≤ C := by
  obtain ⟨C, hC_pos, hsp⟩ := syrFixedTVTrunc_uniform_superpoly_unconditional 1
  refine ⟨C, hC_pos, fun M m R hM hMm => ?_⟩
  have h1 := hsp M m R hM hMm
  have hp1 : (ofNat M : EReal) ^ 1 = ofNat M := by change (1 : EReal) * ofNat M = ofNat M; rw [EReal.one_mul]
  rwa [hp1] at h1

end FixedShiftTotalVariation
end CollatzMoonshot
