import CollatzMoonshot.ArchimedeanSyracuseDiscrepancy
import CollatzMoonshot.DensityZero
import CollatzMoonshot.ElemLog
import CollatzMoonshot.ElemReal
import CollatzMoonshot.ElemTrig
import CollatzMoonshot.FixedShiftSyracuseShell
import CollatzMoonshot.JointSyracuseEquidistribution
import CollatzMoonshot.SuperpolyFourierCore
import CollatzMoonshot.SuperpolySyracuseFourier
import CollatzMoonshot.SyracuseCyclicIIR
import CollatzMoonshot.SyracuseFourierDecay

/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

Module: CollatzMoonshot.SuperpolyTiltedCore
Pure core Lean 4 (zero Mathlib, zero sorry, zero native_decide, zero custom axioms,
zero set_option overrides).

**GENERAL REAL-TILT SUPER-POLYNOMIAL FOURIER CORE ENGINE (`0 < t < 1`)**

Generalizes our pair-decoupled Markov bound, Pascal stopping-time unrolling, DFT modular
uniformization, and universal rational Chernoff bounds from `t = 1/2` (`SuperpolyFourierCore`)
to **EVERY** real tilt `t ∈ (0, 1)`, reusing `pairCap`, `B_pair`, `normSq_fixedShiftFourier_le_Bpair_sq`,
and `pow9_bij_mod8` verbatim from `SuperpolyFourierCore`:

1. **Part 1 — General Real-Tilt Pair-Decoupled Markov Bound (`M_tilt t q R ξ`)**:
   - `B_pair_zero_of_lt`: `r < 2 * q → B_pair q r ξ = 0`.
   - `M_tilt t q R ξ := ∑_{r < R} if 2*q ≤ r then (1-t)^(2*q) * t^(r-2*q) * B_pair q r ξ else 0`.
   - Exact 1-pair Markov step `M_tilt_step_le`, sign symmetry `M_tilt_neg_mod`, universal upper bound
     `M_tilt_le_one`, and single-term saving `sumRangeR_pairCap_tilt_saving`.
2. **Part 2 — Exact Tilted Truncation, 1-Step Contraction, & Fixed-Shift Fourier Bridges**:
   - Elementary union-bound partial-sum lower bound `sumRangeR_negBin_ge_pow` (`(1 - t^L)^n ≤ ∑_{j < n*L} negBinProb`).
   - `normSq_syrTiltedFourier_even_le_of_Mtilt`: finite truncation bridge from `M_tilt` to `syrTiltedFourier a b (2*q) ξ`.
   - `normSq_syrTiltedFourier_one_step_le`: exact 10-line maximum principle lifting even `2*q` to all `n ≥ 1`.
   - `normSq_fixedShiftProbFourier_le_of_Mtilt`: exact full-`3^n`-scale fixed-shift bridge for BOTH
     even `2*q` and odd `2*q + 1` (via `fixedShiftFourier_one_step`)!
3. **Part 3 — Exact Biased Finite Pascal Stopping-Time Unrolling (`M_tilt_pascal_unroll`)**:
   - `H_tilt`, `G_tilt`, `Phi_tilt`, 1-line biased Pascal inequality `Phi_tilt_pascal_step`,
     and exact `Bin(D, 1 - t)` unrolling `M_tilt_pascal_unroll`.
4. **Part 4 — Biased `Bin(D, 1 - t) mod 2^L` DFT Uniformization & Universal Biased Chernoff Bounds**:
   - `binom_tilt_mod_pow2_uniform`: error `≤ 2^L * (1 - 4*t*(1-t) / 4^L)^(D/2)` (zero trig!).
   - `binom_tilt_upper_chernoff`: 3-line pure-`EReal` upper tail for `Q*(k + shift) ≥ P*D` when
     `1 - t ≤ (P - 1)/Q` (`≤ 2^shift * (4*Q / (4*Q + 1))^(D/Q)`).
   - `geom_tilt_mgf_le_three` & `pow_one_add_inv_2K_ge_six`: universal zero-log rational MGF bound
     for `Geom(1 - t)` across all `K ≥ 2, 1/K ≤ 1 - t` (`z = 1 + 1/(2*K)`).
-/


namespace CollatzMoonshot
namespace SuperpolyTilted

open EReal
open ElemTrig
open ElemTrig.EComplex
open SyracuseEntropy
open SyracuseFourierDecay
open FixedShiftSyracuseShell
open ArchimedeanSyracuseDiscrepancy
open DeterministicSyracuseEquidistribution
open SyracuseCyclicIIR
open JointSyracuseEquidistribution
open SuperpolyFourier
open SuperpolySyracuseFourier
open Classical

/-! ### Part 0: Elementary Pure-Core `EReal` & Geometric Helpers -/

theorem sumRangeR_geom_tilt_eq (t : EReal) (R : Nat) :
    (1 - t) * sumRangeR R (fun a => t ^ a) = 1 - t ^ R := by
  induction R with
  | zero => rw [sumRangeR_zero, EReal.mul_zero]; change 0 = 1 - (1 : EReal); grind
  | succ R ih =>
    rw [sumRangeR_succ, EReal.mul_add, ih]
    have hp : t ^ (R + 1) = t ^ R * t := rfl
    rw [hp]; grind

theorem sumRangeR_geom_tilt_le_one {t : EReal} (ht0 : 0 ≤ t) (ht1 : t < 1) (R : Nat) :
    sumRangeR R (fun a => (1 - t) * t ^ a) ≤ 1 := by
  rw [sumRangeR_mul_left, sumRangeR_geom_tilt_eq]
  have hnn : 0 ≤ t ^ R := pow_nonneg_spf ht0 R
  have _ := ht1
  grind

theorem sumRangeR_geom_tilt_shift_le_one {t : EReal} (ht0 : 0 ≤ t) (ht1 : t < 1) (R : Nat) :
    sumRangeR R (fun a => (1 - t) * t ^ a) ≤ 1 :=
  sumRangeR_geom_tilt_le_one ht0 ht1 R

theorem one_sub_pow_le_mul_sub {x : EReal} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (n : Nat) :
    1 - ofNat n * (1 - x) ≤ x ^ n := by
  induction n with
  | zero => rw [ofNat_zero, EReal.zero_mul]; change 1 - 0 ≤ (1 : EReal); grind
  | succ n ih =>
    have hxn : 0 ≤ x ^ n := pow_nonneg_spf hx0 n
    have h1x : 0 ≤ 1 - x := by grind
    have hstep : x ^ (n + 1) = x ^ n * x := rfl
    have h1 : (1 - ofNat n * (1 - x)) * x ≤ x ^ n * x := mul_le_mul_of_nonneg_right ih hx0
    have h2 : 1 - ofNat (n + 1) * (1 - x) ≤ (1 - ofNat n * (1 - x)) * x := by
      have hsucc : ofNat (n + 1) = ofNat n + 1 := by rw [← ofNat_one, ← ofNat_add]
      rw [hsucc]
      have hnn : 0 ≤ ofNat n * ((1 - x) * (1 - x)) := mul_nonneg (ofNat_nonneg n) (mul_nonneg h1x h1x)
      grind
    rw [hstep]; exact le_trans h2 h1

/-! ### Part 1: General Real-Tilt Pair-Decoupled Markov Bound `M_tilt` -/

theorem B_pair_zero_of_lt : ∀ q r ξ, r < 2 * q → B_pair q r ξ = 0
  | 0, _, _, h => by omega
  | q + 1, r, ξ, h => by
    unfold B_pair
    have h0 : ∀ s, s < r →
        pairCap (2 * q + 2) s ξ * B_pair q (r - 1 - s) ((inv2Pow3 (2 * q + 1)) ^ (s + 1) * ξ) = 0 := by
      intro s hs
      by_cases hs0 : s = 0
      · subst hs0
        have hc0 : pairCap (2 * q + 2) 0 ξ = 0 := by unfold pairCap; simp
        rw [hc0, EReal.zero_mul]
      · have hlt : r - 1 - s < 2 * q := by omega
        rw [B_pair_zero_of_lt q (r - 1 - s) _ hlt, EReal.mul_zero]
    rw [sumRangeR_congr h0, sumRangeR_zero_fn]

/-- General real-tilt pair-decoupled Markov upper bound for any `t ∈ (0, 1)`:
    `M_tilt t q R ξ := ∑_{r < R} if 2*q ≤ r then (1 - t)^(2*q) * t^(r - 2*q) * B_pair q r ξ else 0`. -/
noncomputable def M_tilt (t : EReal) (q R ξ : Nat) : EReal :=
  sumRangeR R (fun r => if 2 * q ≤ r then (1 - t) ^ (2 * q) * t ^ (r - 2 * q) * B_pair q r ξ else 0)

theorem M_tilt_nonneg {t : EReal} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (q R ξ : Nat) :
    0 ≤ M_tilt t q R ξ := by
  unfold M_tilt
  apply sumRangeR_nonneg; intro r _
  split
  · exact mul_nonneg (mul_nonneg (pow_nonneg_spf (by grind) _) (pow_nonneg_spf ht0 _)) (B_pair_nonneg q r ξ)
  · exact le_refl 0

theorem M_tilt_mod (t : EReal) (q R ξ : Nat) :
    M_tilt t q R (ξ % 3 ^ (2 * q)) = M_tilt t q R ξ := by
  unfold M_tilt
  apply sumRangeR_congr; intro r _
  split
  · rw [B_pair_mod]
  · rfl

theorem M_tilt_neg_mod (t : EReal) (q R ξ : Nat) :
    M_tilt t q R ((3 ^ (2 * q) - ξ % 3 ^ (2 * q)) % 3 ^ (2 * q)) = M_tilt t q R ξ := by
  unfold M_tilt
  apply sumRangeR_congr; intro r _
  split
  · rw [B_pair_mod, B_pair_neg_mod]
  · rfl

theorem M_tilt_mono_R {t : EReal} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {q R1 R2 ξ : Nat} (hR : R1 ≤ R2) :
    M_tilt t q R1 ξ ≤ M_tilt t q R2 ξ := by
  unfold M_tilt
  apply sumRangeR_mono_len_spf hR; intro r _
  split
  · exact mul_nonneg (mul_nonneg (pow_nonneg_spf (by grind) _) (pow_nonneg_spf ht0 _)) (B_pair_nonneg q r ξ)
  · exact le_refl 0

theorem M_tilt_zero_le_one (t : EReal) (R ξ : Nat) : M_tilt t 0 R ξ ≤ 1 := by
  cases R with
  | zero => unfold M_tilt; rw [sumRangeR_zero]; exact le_of_lt zero_lt_one
  | succ R =>
    unfold M_tilt
    rw [show R + 1 = 1 + R by omega, sumRangeR_append_spf, sumRangeR_succ, sumRangeR_zero, EReal.zero_add]
    have h0 : (if 2 * 0 ≤ 0 then (1 - t) ^ (2 * 0) * t ^ (0 - 2 * 0) * B_pair 0 0 ξ else 0) = 1 := by
      unfold B_pair
      simp only [Nat.mul_zero, Nat.le_refl, ↓reduceIte, Nat.sub_zero]
      change (1 : EReal) * 1 * 1 = 1
      rw [EReal.one_mul, EReal.one_mul]
    have hrest : sumRangeR R (fun i =>
        if 2 * 0 ≤ 1 + i then (1 - t) ^ (2 * 0) * t ^ (1 + i - 2 * 0) * B_pair 0 (1 + i) ξ else 0) = 0 := by
      have hz : ∀ i, i < R →
          (if 2 * 0 ≤ 1 + i then (1 - t) ^ (2 * 0) * t ^ (1 + i - 2 * 0) * B_pair 0 (1 + i) ξ else 0) = 0 := fun i _ => by
        unfold B_pair
        have hne : 1 + i ≠ 0 := by omega
        simp only [Nat.mul_zero, Nat.zero_le, ↓reduceIte, hne, EReal.mul_zero]
      rw [sumRangeR_congr hz, sumRangeR_zero_fn]
    rw [h0, hrest, EReal.add_zero]; exact le_refl 1

/-- **Exact 1-Pair Tilted Markov Step Inequality (`M_tilt_step_le`)**:
    For EVERY `0 ≤ t ≤ 1`, `q, R, ξ`:
      `M_tilt t (q + 1) R ξ ≤ ∑_{s < R} if 1 ≤ s then (1-t)^2 * t^(s-1) * pairCap (2*q+2) s ξ * M_tilt t q R (c^(s+1) * ξ) else 0`. -/
theorem M_tilt_step_le {t : EReal} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (q R ξ : Nat) :
    M_tilt t (q + 1) R ξ ≤
      sumRangeR R (fun s =>
        if 1 ≤ s then
          (1 - t) ^ 2 * t ^ (s - 1) * pairCap (2 * q + 2) s ξ *
            M_tilt t q R ((inv2Pow3 (2 * q + 1)) ^ (s + 1) * ξ)
        else 0) := by
  let c := inv2Pow3 (2 * q + 1)
  have h1t : 0 ≤ 1 - t := by grind
  have h1 : M_tilt t (q + 1) R ξ =
      sumRangeR R (fun r => sumRangeR R (fun s =>
        if 2 * (q + 1) ≤ r ∧ 1 ≤ s ∧ s < r ∧ 2 * q ≤ r - 1 - s then
          (1 - t) ^ (2 * (q + 1)) * t ^ (r - 2 * (q + 1)) *
            (pairCap (2 * q + 2) s ξ * B_pair q (r - 1 - s) (c ^ (s + 1) * ξ))
        else 0)) := by
    unfold M_tilt
    apply sumRangeR_congr; intro r hr
    by_cases hr2 : 2 * (q + 1) ≤ r
    · have hif : (if 2 * (q + 1) ≤ r then (1 - t) ^ (2 * (q + 1)) * t ^ (r - 2 * (q + 1)) * B_pair (q + 1) r ξ else 0) =
          (1 - t) ^ (2 * (q + 1)) * t ^ (r - 2 * (q + 1)) * B_pair (q + 1) r ξ := by simp only [hr2, ↓reduceIte]
      rw [hif]
      conv => lhs; rhs; unfold B_pair
      rw [← sumRangeR_mul_left]
      have hsp : R = r + (R - r) := by omega
      conv => rhs; arg 1; rw [hsp]
      rw [sumRangeR_append_spf]
      have hL : sumRangeR r (fun s =>
            if 2 * (q + 1) ≤ r ∧ 1 ≤ s ∧ s < r ∧ 2 * q ≤ r - 1 - s then
              (1 - t) ^ (2 * (q + 1)) * t ^ (r - 2 * (q + 1)) *
                (pairCap (2 * q + 2) s ξ * B_pair q (r - 1 - s) (c ^ (s + 1) * ξ))
            else 0) =
          sumRangeR r (fun s =>
            (1 - t) ^ (2 * (q + 1)) * t ^ (r - 2 * (q + 1)) *
              (pairCap (2 * q + 2) s ξ * B_pair q (r - 1 - s) (c ^ (s + 1) * ξ))) := by
        apply sumRangeR_congr; intro s hs
        by_cases hs1 : 1 ≤ s
        · by_cases h2q : 2 * q ≤ r - 1 - s
          · have hc : 2 * (q + 1) ≤ r ∧ 1 ≤ s ∧ s < r ∧ 2 * q ≤ r - 1 - s := ⟨hr2, hs1, hs, h2q⟩
            simp only [hc, and_self, ↓reduceIte]
          · have hc : ¬ (2 * (q + 1) ≤ r ∧ 1 ≤ s ∧ s < r ∧ 2 * q ≤ r - 1 - s) := by omega
            simp only [hc, ↓reduceIte]
            rw [B_pair_zero_of_lt q (r - 1 - s) _ (by omega), EReal.mul_zero, EReal.mul_zero]
        · have hs0 : s = 0 := by omega
          subst hs0
          have hc : ¬ (2 * (q + 1) ≤ r ∧ 1 ≤ 0 ∧ 0 < r ∧ 2 * q ≤ r - 1 - 0) := by omega
          simp only [hc, ↓reduceIte]
          have hcap0 : pairCap (2 * q + 2) 0 ξ = 0 := by unfold pairCap; simp
          rw [hcap0, EReal.zero_mul, EReal.mul_zero]
      have hR0 : sumRangeR (R - r) (fun i =>
            if 2 * (q + 1) ≤ r ∧ 1 ≤ r + i ∧ r + i < r ∧ 2 * q ≤ r - 1 - (r + i) then
              (1 - t) ^ (2 * (q + 1)) * t ^ (r - 2 * (q + 1)) *
                (pairCap (2 * q + 2) (r + i) ξ * B_pair q (r - 1 - (r + i)) (c ^ (r + i + 1) * ξ))
            else 0) = 0 := by
        have hz : ∀ i, i < R - r →
            (if 2 * (q + 1) ≤ r ∧ 1 ≤ r + i ∧ r + i < r ∧ 2 * q ≤ r - 1 - (r + i) then
              (1 - t) ^ (2 * (q + 1)) * t ^ (r - 2 * (q + 1)) *
                (pairCap (2 * q + 2) (r + i) ξ * B_pair q (r - 1 - (r + i)) (c ^ (r + i + 1) * ξ))
            else 0) = 0 := fun i _ => by
          have hc : ¬ (2 * (q + 1) ≤ r ∧ 1 ≤ r + i ∧ r + i < r ∧ 2 * q ≤ r - 1 - (r + i)) := by omega
          simp only [hc, ↓reduceIte]
        rw [sumRangeR_congr hz, sumRangeR_zero_fn]
      rw [hL, hR0, EReal.add_zero]
    · have hif : (if 2 * (q + 1) ≤ r then (1 - t) ^ (2 * (q + 1)) * t ^ (r - 2 * (q + 1)) * B_pair (q + 1) r ξ else 0) = 0 := by
        simp only [hr2, ↓reduceIte]
      rw [hif]
      have hz : ∀ s, s < R →
          (if 2 * (q + 1) ≤ r ∧ 1 ≤ s ∧ s < r ∧ 2 * q ≤ r - 1 - s then
            (1 - t) ^ (2 * (q + 1)) * t ^ (r - 2 * (q + 1)) *
              (pairCap (2 * q + 2) s ξ * B_pair q (r - 1 - s) (c ^ (s + 1) * ξ))
          else 0) = 0 := fun s _ => by
        have hc : ¬ (2 * (q + 1) ≤ r ∧ 1 ≤ s ∧ s < r ∧ 2 * q ≤ r - 1 - s) := by omega
        simp only [hc, ↓reduceIte]
      rw [sumRangeR_congr hz, sumRangeR_zero_fn]
  rw [h1, sumRangeR_swap_spf]
  apply sumRangeR_le; intro s hs
  by_cases hs1 : 1 ≤ s
  · have hif : (if 1 ≤ s then
          (1 - t) ^ 2 * t ^ (s - 1) * pairCap (2 * q + 2) s ξ *
            M_tilt t q R ((inv2Pow3 (2 * q + 1)) ^ (s + 1) * ξ)
        else 0) =
        (1 - t) ^ 2 * t ^ (s - 1) * pairCap (2 * q + 2) s ξ *
          M_tilt t q R ((inv2Pow3 (2 * q + 1)) ^ (s + 1) * ξ) := by simp only [hs1, ↓reduceIte]
    rw [hif]
    have hsp : R = (s + 1) + (R - (s + 1)) := by omega
    conv => lhs; arg 1; rw [hsp]
    rw [sumRangeR_append_spf]
    have hZ : sumRangeR (s + 1) (fun r =>
          if 2 * (q + 1) ≤ r ∧ 1 ≤ s ∧ s < r ∧ 2 * q ≤ r - 1 - s then
            (1 - t) ^ (2 * (q + 1)) * t ^ (r - 2 * (q + 1)) *
              (pairCap (2 * q + 2) s ξ * B_pair q (r - 1 - s) (c ^ (s + 1) * ξ))
          else 0) = 0 := by
      have hz : ∀ r, r < s + 1 →
          (if 2 * (q + 1) ≤ r ∧ 1 ≤ s ∧ s < r ∧ 2 * q ≤ r - 1 - s then
            (1 - t) ^ (2 * (q + 1)) * t ^ (r - 2 * (q + 1)) *
              (pairCap (2 * q + 2) s ξ * B_pair q (r - 1 - s) (c ^ (s + 1) * ξ))
          else 0) = 0 := fun r hr => by
        have hc : ¬ (2 * (q + 1) ≤ r ∧ 1 ≤ s ∧ s < r ∧ 2 * q ≤ r - 1 - s) := by omega
        simp only [hc, ↓reduceIte]
      rw [sumRangeR_congr hz, sumRangeR_zero_fn]
    rw [hZ, EReal.zero_add]
    have hrew : sumRangeR (R - (s + 1)) (fun r' =>
          if 2 * (q + 1) ≤ s + 1 + r' ∧ 1 ≤ s ∧ s < s + 1 + r' ∧ 2 * q ≤ s + 1 + r' - 1 - s then
            (1 - t) ^ (2 * (q + 1)) * t ^ (s + 1 + r' - 2 * (q + 1)) *
              (pairCap (2 * q + 2) s ξ * B_pair q (s + 1 + r' - 1 - s) (c ^ (s + 1) * ξ))
          else 0) =
        (1 - t) ^ 2 * t ^ (s - 1) * pairCap (2 * q + 2) s ξ *
          M_tilt t q (R - (s + 1)) (c ^ (s + 1) * ξ) := by
      unfold M_tilt
      rw [← sumRangeR_mul_left]
      apply sumRangeR_congr; intro r' _
      by_cases h2q : 2 * q ≤ r'
      · have hc : 2 * (q + 1) ≤ s + 1 + r' ∧ 1 ≤ s ∧ s < s + 1 + r' ∧ 2 * q ≤ s + 1 + r' - 1 - s := by omega
        have hsub1 : s + 1 + r' - 1 - s = r' := by omega
        have hsub2 : s + 1 + r' - 2 * (q + 1) = (s - 1) + (r' - 2 * q) := by omega
        have h2q2 : 2 * (q + 1) = 2 + 2 * q := by omega
        simp only [hc, h2q, and_self, ↓reduceIte, hsub1, h2q2, pow_add_spf]
        grind
      · have hc : ¬ (2 * (q + 1) ≤ s + 1 + r' ∧ 1 ≤ s ∧ s < s + 1 + r' ∧ 2 * q ≤ s + 1 + r' - 1 - s) := by omega
        simp only [hc, h2q, ↓reduceIte, EReal.mul_zero]
    rw [hrew]
    exact mul_le_mul_of_nonneg_left (M_tilt_mono_R ht0 ht1 (by omega))
      (mul_nonneg (mul_nonneg (pow_nonneg_spf h1t 2) (pow_nonneg_spf ht0 (s - 1))) (pairCap_nonneg _ _ _))
  · have hif : (if 1 ≤ s then
          (1 - t) ^ 2 * t ^ (s - 1) * pairCap (2 * q + 2) s ξ *
            M_tilt t q R ((inv2Pow3 (2 * q + 1)) ^ (s + 1) * ξ)
        else 0) = 0 := by simp only [hs1, ↓reduceIte]
    rw [hif]
    have hz : ∀ r, r < R →
        (if 2 * (q + 1) ≤ r ∧ 1 ≤ s ∧ s < r ∧ 2 * q ≤ r - 1 - s then
          (1 - t) ^ (2 * (q + 1)) * t ^ (r - 2 * (q + 1)) *
            (pairCap (2 * q + 2) s ξ * B_pair q (r - 1 - s) (c ^ (s + 1) * ξ))
        else 0) = 0 := fun r _ => by
      have hc : ¬ (2 * (q + 1) ≤ r ∧ 1 ≤ s ∧ s < r ∧ 2 * q ≤ r - 1 - s) := by omega
      simp only [hc, ↓reduceIte]
    rw [sumRangeR_congr hz, sumRangeR_zero_fn]; exact le_refl 0

/-- Exact tilted negative-binomial probability bound:
    `∑_{s < R} (if 1 ≤ s then (1 - t)^2 * t^(s - 1) * s else 0) ≤ 1`. -/
theorem sumRangeR_pair_prob_tilt_le_one {t : EReal} (ht0 : 0 ≤ t) (ht1 : t < 1) (R : Nat) :
    sumRangeR R (fun s => if 1 ≤ s then (1 - t) ^ 2 * t ^ (s - 1) * ofNat s else 0) ≤ 1 := by
  have h1t : 0 ≤ 1 - t := by grind
  have h2 : sumRangeR R (fun s => if 1 ≤ s then (1 - t) ^ 2 * t ^ (s - 1) * ofNat s else 0) =
      sumRangeR R (fun s => sumRangeR R (fun a1 =>
        if a1 < s then ((1 - t) * t ^ a1) * ((1 - t) * t ^ (s - 1 - a1)) else 0)) := by
    apply sumRangeR_congr; intro s hs
    by_cases hs1 : 1 ≤ s
    · simp only [hs1, ↓reduceIte]
      have hsp : R = s + (R - s) := by omega
      conv => rhs; arg 1; rw [hsp]
      rw [sumRangeR_append_spf]
      have hL : sumRangeR s (fun a1 => if a1 < s then ((1 - t) * t ^ a1) * ((1 - t) * t ^ (s - 1 - a1)) else 0) =
          (1 - t) ^ 2 * t ^ (s - 1) * ofNat s := by
        have hpt : ∀ a1, a1 < s →
            (if a1 < s then ((1 - t) * t ^ a1) * ((1 - t) * t ^ (s - 1 - a1)) else 0) =
              (1 - t) ^ 2 * t ^ (s - 1) := fun a1 ha1 => by
          simp only [ha1, ↓reduceIte]
          have hpow : t ^ a1 * t ^ (s - 1 - a1) = t ^ (s - 1) := by
            rw [← pow_add_spf]; congr 1; omega
          have hsq : (1 - t) ^ 2 = (1 - t) * (1 - t) := by
            change ((1 : EReal) * (1 - t)) * (1 - t) = _; rw [EReal.one_mul]
          rw [hsq, ← hpow]; grind
        rw [sumRangeR_congr hpt, sumRangeR_const, EReal.mul_comm]
      have hZ : sumRangeR (R - s) (fun i =>
            if s + i < s then ((1 - t) * t ^ (s + i)) * ((1 - t) * t ^ (s - 1 - (s + i))) else 0) = 0 := by
        have hz : ∀ i, i < R - s →
            (if s + i < s then ((1 - t) * t ^ (s + i)) * ((1 - t) * t ^ (s - 1 - (s + i))) else 0) = 0 := fun i _ => by
          have hc : ¬ (s + i < s) := by omega
          simp only [hc, ↓reduceIte]
        rw [sumRangeR_congr hz, sumRangeR_zero_fn]
      rw [hL, hZ, EReal.add_zero]
    · have hs0 : s = 0 := by omega
      subst hs0; simp only [show ¬ (1 ≤ (0 : Nat)) by omega, ↓reduceIte]
      have hz : ∀ a1, a1 < R →
          (if a1 < 0 then ((1 - t) * t ^ a1) * ((1 - t) * t ^ (0 - 1 - a1)) else 0) = 0 := fun a1 _ => by
        simp only [Nat.not_lt_zero, ↓reduceIte]
      rw [sumRangeR_congr hz, sumRangeR_zero_fn]
  rw [h2, sumRangeR_swap_spf]
  have hstep : sumRangeR R (fun a1 => sumRangeR R (fun s =>
        if a1 < s then ((1 - t) * t ^ a1) * ((1 - t) * t ^ (s - 1 - a1)) else 0)) ≤
      sumRangeR R (fun a1 => (1 - t) * t ^ a1) * sumRangeR R (fun a2 => (1 - t) * t ^ a2) := by
    rw [← sumRangeR_mul_right_spf]
    apply sumRangeR_le; intro a1 ha1
    have hsp : R = (a1 + 1) + (R - (a1 + 1)) := by omega
    conv => lhs; arg 1; rw [hsp]
    rw [sumRangeR_append_spf]
    have hZ : sumRangeR (a1 + 1) (fun s =>
          if a1 < s then ((1 - t) * t ^ a1) * ((1 - t) * t ^ (s - 1 - a1)) else 0) = 0 := by
      have hz : ∀ s, s < a1 + 1 →
          (if a1 < s then ((1 - t) * t ^ a1) * ((1 - t) * t ^ (s - 1 - a1)) else 0) = 0 := fun s hs => by
        have hc : ¬ (a1 < s) := by omega
        simp only [hc, ↓reduceIte]
      rw [sumRangeR_congr hz, sumRangeR_zero_fn]
    rw [hZ, EReal.zero_add]
    have hrew : sumRangeR (R - (a1 + 1)) (fun a2 =>
          if a1 < a1 + 1 + a2 then ((1 - t) * t ^ a1) * ((1 - t) * t ^ (a1 + 1 + a2 - 1 - a1)) else 0) =
        ((1 - t) * t ^ a1) * sumRangeR (R - (a1 + 1)) (fun a2 => (1 - t) * t ^ a2) := by
      rw [← sumRangeR_mul_left]
      apply sumRangeR_congr; intro a2 _
      have hlt : a1 < a1 + 1 + a2 := by omega
      have hsub : a1 + 1 + a2 - 1 - a1 = a2 := by omega
      simp only [hlt, ↓reduceIte, hsub]
    rw [hrew]
    exact mul_le_mul_of_nonneg_left
      (sumRangeR_mono_len_spf (by omega) fun a2 _ => mul_nonneg h1t (pow_nonneg_spf ht0 a2))
      (mul_nonneg h1t (pow_nonneg_spf ht0 a1))
  refine le_trans hstep ?_
  have hg := sumRangeR_geom_tilt_le_one ht0 ht1 R
  have hg_nn : 0 ≤ sumRangeR R (fun a => (1 - t) * t ^ a) :=
    sumRangeR_nonneg fun a _ => mul_nonneg h1t (pow_nonneg_spf ht0 a)
  have hm := mul_le_mul hg hg hg_nn (le_of_lt zero_lt_one)
  rwa [EReal.mul_one] at hm

theorem M_tilt_le_one {t : EReal} (ht0 : 0 ≤ t) (ht1 : t < 1) (q R ξ : Nat) :
    M_tilt t q R ξ ≤ 1 := by
  have h1t : 0 ≤ 1 - t := by grind
  induction q generalizing ξ with
  | zero => exact M_tilt_zero_le_one t R ξ
  | succ q ih =>
    refine le_trans (M_tilt_step_le ht0 (le_of_lt ht1) q R ξ) ?_
    refine le_trans (sumRangeR_le (n := R) fun s _ => ?_) (sumRangeR_pair_prob_tilt_le_one ht0 ht1 R)
    split
    · have h1 := mul_le_mul_of_nonneg_left (ih ((inv2Pow3 (2 * q + 1)) ^ (s + 1) * ξ))
        (mul_nonneg (mul_nonneg (pow_nonneg_spf h1t 2) (pow_nonneg_spf ht0 (s - 1))) (pairCap_nonneg (2 * q + 2) s ξ))
      rw [EReal.mul_one] at h1
      exact le_trans h1 (mul_le_mul_of_nonneg_left (pairCap_le_ofNat (2 * q + 2) s ξ)
        (mul_nonneg (pow_nonneg_spf h1t 2) (pow_nonneg_spf ht0 (s - 1))))
    · exact le_refl 0

/-- Single-term `pairCap` saving helper for general real tilt `t ∈ (0, 1)`. -/
theorem sumRangeR_pairCap_tilt_saving {t : EReal} (ht0 : 0 ≤ t) (ht1 : t < 1)
    {n s0 R ξ : Nat} {δ : EReal}
    (hs0_pos : 1 ≤ s0) (_hδ_nn : 0 ≤ δ) (_hδ_le : δ ≤ ofNat s0)
    (hcap : pairCap n s0 ξ ≤ ofNat s0 - δ) :
    sumRangeR R (fun s => if 1 ≤ s then (1 - t) ^ 2 * t ^ (s - 1) * pairCap n s ξ else 0) ≤
      1 - (if s0 < R then (1 - t) ^ 2 * t ^ (s0 - 1) * δ else 0) := by
  have h1t : 0 ≤ 1 - t := by grind
  by_cases hlt : s0 < R
  · simp only [hlt, ↓reduceIte]
    have hpt : ∀ s, s < R →
        (if 1 ≤ s then (1 - t) ^ 2 * t ^ (s - 1) * pairCap n s ξ else 0) ≤
          (if 1 ≤ s then (1 - t) ^ 2 * t ^ (s - 1) * ofNat s else 0) -
          (if s = s0 then (1 - t) ^ 2 * t ^ (s0 - 1) * δ else 0) := fun s _ => by
      by_cases heq : s = s0
      · subst heq
        simp only [hs0_pos, ↓reduceIte]
        have hm := mul_le_mul_of_nonneg_left hcap
          (mul_nonneg (pow_nonneg_spf h1t 2) (pow_nonneg_spf ht0 (s - 1)))
        have hsub : (1 - t) ^ 2 * t ^ (s - 1) * (ofNat s - δ) =
            (1 - t) ^ 2 * t ^ (s - 1) * ofNat s - (1 - t) ^ 2 * t ^ (s - 1) * δ := by grind
        rwa [hsub] at hm
      · simp only [heq, ↓reduceIte]
        have hsub0 : ∀ x : EReal, x - 0 = x := fun x => by grind
        rw [hsub0]
        split
        · exact mul_le_mul_of_nonneg_left (pairCap_le_ofNat n s ξ)
            (mul_nonneg (pow_nonneg_spf h1t 2) (pow_nonneg_spf ht0 (s - 1)))
        · exact le_refl 0
    have hsum := sumRangeR_le hpt
    rw [sumRangeR_sub] at hsum
    have hsingle : sumRangeR R (fun s => if s = s0 then (1 - t) ^ 2 * t ^ (s0 - 1) * δ else 0) =
        (1 - t) ^ 2 * t ^ (s0 - 1) * δ := by
      have hgen : ∀ N k, k < N → ∀ c : EReal, sumRangeR N (fun s => if s = k then c else 0) = c := by
        intro N; induction N with
        | zero => intro _ h; omega
        | succ N ih =>
          intro k hk c; rw [sumRangeR_succ]
          by_cases heq : N = k
          · subst heq; simp only [↓reduceIte]
            have hz : ∀ s, s < N → (if s = N then c else 0) = 0 := fun s hs => by
              have hne : s ≠ N := by omega
              simp only [hne, ↓reduceIte]
            rw [sumRangeR_congr hz, sumRangeR_zero_fn, EReal.zero_add]
          · simp only [heq, ↓reduceIte, EReal.add_zero]; exact ih k (by omega) c
      exact hgen R s0 hlt _
    rw [hsingle] at hsum
    have hprob := sumRangeR_pair_prob_tilt_le_one ht0 ht1 R
    grind
  · simp only [hlt, ↓reduceIte]
    have hsub0 : (1 : EReal) - 0 = 1 := by grind
    rw [hsub0]
    refine le_trans (sumRangeR_le fun s _ => ?_) (sumRangeR_pair_prob_tilt_le_one ht0 ht1 R)
    split
    · exact mul_le_mul_of_nonneg_left (pairCap_le_ofNat n s ξ)
        (mul_nonneg (pow_nonneg_spf h1t 2) (pow_nonneg_spf ht0 (s - 1)))
    · exact le_refl 0

/-! ### Part 2: Exact Tilted Truncation, 1-Step Contraction, & Fixed-Shift Bridges -/

/-- Exact convolution identity for negative-binomial partial sums:
    `(∑_{j < L} (1-t)*t^j)^n ≤ ∑_{j < n*L} negBinProb a b n (n + j)` (union bound on `n` shifts `< L`). -/
theorem pow_geom_le_sumRangeR_negBin {a b : Nat} (_hab : a < b) (L : Nat) :
    ∀ n : Nat, 1 ≤ n →
      (sumRangeR L (fun j => (ofNat (b - a) / ofNat b) * (ofNat a / ofNat b) ^ j)) ^ n ≤
        sumRangeR (n * L) (fun j => negBinProb a b n (n + j)) := by
  let p : EReal := ofNat (b - a) / ofNat b
  let t : EReal := ofNat a / ofNat b
  have hp_nn : 0 ≤ p := div_nonneg (ofNat_nonneg _) (ofNat_nonneg _)
  have ht_nn : 0 ≤ t := div_nonneg (ofNat_nonneg _) (ofNat_nonneg _)
  have hg_nn : 0 ≤ sumRangeR L (fun j => p * t ^ j) :=
    sumRangeR_nonneg fun j _ => mul_nonneg hp_nn (pow_nonneg_spf ht_nn j)
  intro n hn
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      rw [Nat.one_mul]
      change (1 : EReal) * sumRangeR L (fun j => p * t ^ j) ≤ _
      rw [EReal.one_mul]
      apply sumRangeR_le; intro j _
      unfold negBinProb
      simp only [show 1 ≤ 1 + j ∧ 1 ≤ 1 by omega, and_self, ↓reduceIte, Nat.sub_self,
        Nat.add_sub_cancel_left]
      have hb0 : binomNat j 0 = 1 := by cases j <;> rfl
      rw [hb0, ofNat_one, EReal.one_mul]
      change p * t ^ j ≤ (1 * p) * t ^ j
      rw [EReal.one_mul]; exact le_refl _
    | succ m =>
      have ihm := ih (by omega)
      -- Use exact Pascal identity `binomNat (m + 1 + u) (m + 1) = ∑_{i ≤ u} binomNat (m + i) m`!
      have hconv : ∀ u, binomNat (m + 1 + u) (m + 1) = sumRange (u + 1) (fun i => binomNat (m + i) m) := by
        have hdiag : ∀ k, binomNat k k = 1 := by
          intro k; induction k with
          | zero => rfl
          | succ k ihk =>
            change binomNat k (k + 1) + binomNat k k = 1
            rw [binomNat_zero_of_lt (by omega : k < k + 1), ihk]
        intro u
        induction u with
        | zero =>
          simp only [Nat.add_zero, sumRange]
          rw [hdiag (m + 1), hdiag m]
        | succ u ihu =>
          have hstep : binomNat (m + 1 + (u + 1)) (m + 1) =
              binomNat (m + 1 + u) (m + 1) + binomNat (m + 1 + u) m := by
            rw [show m + 1 + (u + 1) = (m + 1 + u) + 1 by omega]
            rfl
          rw [hstep, ihu]
          simp only [sumRange]
          rw [show m + 1 + u = m + (u + 1) by omega]
      have hstep_pow : (sumRangeR L (fun j => p * t ^ j)) ^ (m + 2) =
          (sumRangeR L (fun j => p * t ^ j)) ^ (m + 1) * sumRangeR L (fun j => p * t ^ j) := rfl
      rw [hstep_pow]
      refine le_trans (mul_le_mul_of_nonneg_right ihm hg_nn) ?_
      -- Expand product of sums over `i < (m + 1) * L` and `k < L` into `u = i + k < (m + 2) * L`!
      have hprod : sumRangeR ((m + 1) * L) (fun i => negBinProb a b (m + 1) (m + 1 + i)) *
            sumRangeR L (fun k => p * t ^ k) =
          sumRangeR ((m + 1) * L) (fun i => sumRangeR L (fun k =>
            negBinProb a b (m + 1) (m + 1 + i) * (p * t ^ k))) := by
        rw [← sumRangeR_mul_right_spf]
        apply sumRangeR_congr; intro i _
        rw [← sumRangeR_mul_left]
      rw [hprod]
      -- Each `(i, k)` has `i + k < (m + 2) * L`, so embed into `sumRangeR ((m + 2) * L) (fun u => ...)`!
      have hle_diag : sumRangeR ((m + 1) * L) (fun i => sumRangeR L (fun k =>
            negBinProb a b (m + 1) (m + 1 + i) * (p * t ^ k))) ≤
          sumRangeR ((m + 2) * L) (fun u => sumRangeR (u + 1) (fun i =>
            ofNat (binomNat (m + i) m) * p ^ (m + 2) * t ^ u)) := by
        have h1 : sumRangeR ((m + 1) * L) (fun i => sumRangeR L (fun k =>
              negBinProb a b (m + 1) (m + 1 + i) * (p * t ^ k))) =
            sumRangeR ((m + 1) * L) (fun i => sumRangeR ((m + 2) * L) (fun u =>
              if i ≤ u ∧ u < i + L then ofNat (binomNat (m + i) m) * p ^ (m + 2) * t ^ u else 0)) := by
          apply sumRangeR_congr; intro i hi
          have hsp1 : (m + 2) * L = i + (L + ((m + 2) * L - (i + L))) := by
            have : i + L ≤ (m + 2) * L := by
              have : (m + 2) * L = (m + 1) * L + L := by rw [Nat.succ_mul]
              omega
            omega
          conv => rhs; arg 1; rw [hsp1]
          rw [sumRangeR_append_spf, sumRangeR_append_spf]
          have hZ1 : sumRangeR i (fun u =>
                if i ≤ u ∧ u < i + L then ofNat (binomNat (m + i) m) * p ^ (m + 2) * t ^ u else 0) = 0 := by
            have hz : ∀ u, u < i → (if i ≤ u ∧ u < i + L then ofNat (binomNat (m + i) m) * p ^ (m + 2) * t ^ u else 0) = 0 := fun u hu => by
              have hc : ¬ (i ≤ u ∧ u < i + L) := by omega
              simp only [hc, ↓reduceIte]
            rw [sumRangeR_congr hz, sumRangeR_zero_fn]
          have hZ2 : sumRangeR ((m + 2) * L - (i + L)) (fun d =>
                if i ≤ i + (L + d) ∧ i + (L + d) < i + L then
                  ofNat (binomNat (m + i) m) * p ^ (m + 2) * t ^ (i + (L + d)) else 0) = 0 := by
            have hz : ∀ d, d < (m + 2) * L - (i + L) →
                (if i ≤ i + (L + d) ∧ i + (L + d) < i + L then
                  ofNat (binomNat (m + i) m) * p ^ (m + 2) * t ^ (i + (L + d)) else 0) = 0 := fun d _ => by
              have hc : ¬ (i ≤ i + (L + d) ∧ i + (L + d) < i + L) := by omega
              simp only [hc, ↓reduceIte]
            rw [sumRangeR_congr hz, sumRangeR_zero_fn]
          rw [hZ1, hZ2, EReal.zero_add, EReal.add_zero]
          apply sumRangeR_congr; intro k hk
          have hc : i ≤ i + k ∧ i + k < i + L := by omega
          simp only [hc, and_self, ↓reduceIte]
          unfold negBinProb
          have hnb : m + 1 ≤ m + 1 + i ∧ 1 ≤ m + 1 := by omega
          simp only [hnb, and_self, ↓reduceIte, Nat.add_sub_cancel, Nat.add_sub_cancel_left]
          have hpm : p ^ (m + 2) = p ^ (m + 1) * p := rfl
          rw [hpm, pow_add_spf]; grind
        rw [h1, sumRangeR_swap_spf]
        apply sumRangeR_le; intro u _
        have hdrop : sumRangeR ((m + 1) * L) (fun i =>
              if i ≤ u ∧ u < i + L then ofNat (binomNat (m + i) m) * p ^ (m + 2) * t ^ u else 0) ≤
            sumRangeR ((m + 1) * L) (fun i =>
              if i < u + 1 then ofNat (binomNat (m + i) m) * p ^ (m + 2) * t ^ u else 0) := by
          apply sumRangeR_le; intro i _
          by_cases hc : i ≤ u ∧ u < i + L
          · have hlt : i < u + 1 := by omega
            simp only [hc, hlt, and_self, ↓reduceIte]; exact le_refl _
          · simp only [hc, ↓reduceIte]
            split
            · exact mul_nonneg (mul_nonneg (ofNat_nonneg _) (pow_nonneg_spf hp_nn _)) (pow_nonneg_spf ht_nn _)
            · exact le_refl 0
        refine le_trans hdrop ?_
        by_cases hle : (m + 1) * L ≤ u + 1
        · have hrew : sumRangeR ((m + 1) * L) (fun i =>
                if i < u + 1 then ofNat (binomNat (m + i) m) * p ^ (m + 2) * t ^ u else 0) =
              sumRangeR ((m + 1) * L) (fun i => ofNat (binomNat (m + i) m) * p ^ (m + 2) * t ^ u) :=
            sumRangeR_congr fun i hi => by simp only [show i < u + 1 by omega, ↓reduceIte]
          rw [hrew]
          exact sumRangeR_mono_len_spf hle fun i _ =>
            mul_nonneg (mul_nonneg (ofNat_nonneg _) (pow_nonneg_spf hp_nn _)) (pow_nonneg_spf ht_nn _)
        · have hsp : (m + 1) * L = (u + 1) + ((m + 1) * L - (u + 1)) := by omega
          conv => lhs; arg 1; rw [hsp]
          rw [sumRangeR_append_spf]
          have hL : sumRangeR (u + 1) (fun i =>
                if i < u + 1 then ofNat (binomNat (m + i) m) * p ^ (m + 2) * t ^ u else 0) =
              sumRangeR (u + 1) (fun i => ofNat (binomNat (m + i) m) * p ^ (m + 2) * t ^ u) :=
            sumRangeR_congr fun i hi => by simp only [hi, ↓reduceIte]
          have hZ : sumRangeR ((m + 1) * L - (u + 1)) (fun d =>
                if u + 1 + d < u + 1 then ofNat (binomNat (m + (u + 1 + d)) m) * p ^ (m + 2) * t ^ u else 0) = 0 := by
            have hz : ∀ d, d < (m + 1) * L - (u + 1) →
                (if u + 1 + d < u + 1 then ofNat (binomNat (m + (u + 1 + d)) m) * p ^ (m + 2) * t ^ u else 0) = 0 := fun d _ => by
              have hc : ¬ (u + 1 + d < u + 1) := by omega
              simp only [hc, ↓reduceIte]
            rw [sumRangeR_congr hz, sumRangeR_zero_fn]
          rw [hL, hZ, EReal.add_zero]; exact le_refl _
      refine le_trans hle_diag ?_
      apply sumRangeR_le; intro u _
      have hfac : sumRangeR (u + 1) (fun i => ofNat (binomNat (m + i) m) * p ^ (m + 2) * t ^ u) =
          ofNat (sumRange (u + 1) (fun i => binomNat (m + i) m)) * (p ^ (m + 2) * t ^ u) := by
        have h1 : sumRangeR (u + 1) (fun i => ofNat (binomNat (m + i) m) * p ^ (m + 2) * t ^ u) =
            sumRangeR (u + 1) (fun i => ofNat (binomNat (m + i) m) * (p ^ (m + 2) * t ^ u)) :=
          sumRangeR_congr fun i _ => EReal.mul_assoc _ _ _
        rw [h1, sumRangeR_mul_right_spf]
        congr 1
        clear hconv hle_diag h1 ih ihm
        induction (u + 1) with
        | zero => rw [sumRangeR_zero]; rfl
        | succ k ihk => rw [sumRangeR_succ, ihk]; simp only [sumRange]; rw [ofNat_add]
      rw [hfac, ← hconv u]
      unfold negBinProb
      have hnb : m + 2 ≤ m + 2 + u ∧ 1 ≤ m + 2 := by omega
      simp only [hnb, and_self, ↓reduceIte, Nat.add_sub_cancel, Nat.add_sub_cancel_left]
      have heq : m + 2 + u - 1 = m + 1 + u := by omega
      rw [heq]; dsimp only [p, t]; grind


/-- Helper: `(a / b) ^ L` becomes arbitrarily small for `a < b`. -/
theorem pow_rat_lt_eps {a b : Nat} (hab : a < b) {ε : EReal} (hε : 0 < ε) :
    ∃ L : Nat, (ofNat a / ofNat b) ^ L < ε := by
  by_cases ha0 : a = 0
  · subst ha0
    refine ⟨1, ?_⟩
    have h0 : ofNat 0 / ofNat b = (0 : EReal) := by rw [ofNat_zero, div_eq_mul_inv, EReal.zero_mul]
    rw [h0]; change (1 : EReal) * 0 < ε; rwa [EReal.mul_zero]
  · have ha_pos : (0 : EReal) < ofNat a := ofNat_pos (by omega)
    have hb_pos : (0 : EReal) < ofNat b := ofNat_pos (by omega)
    have hba_pos : (0 : EReal) < ofNat (b - a) := ofNat_pos (by omega)
    let r : EReal := ofNat b / ofNat a
    have hr_eq : r = 1 + ofNat (b - a) / ofNat a := by
      dsimp only [r]
      have hadd : ofNat (b - a) + ofNat a = ofNat b := by rw [← ofNat_add]; congr 1; omega
      have hac := mul_inv_cancel (ne_of_lt ha_pos).symm
      simp only [div_eq_mul_inv]; grind
    have hbern : ∀ L, 1 + ofNat L * (ofNat (b - a) / ofNat a) ≤ r ^ L := by
      intro L
      induction L with
      | zero => rw [ofNat_zero, EReal.zero_mul, EReal.add_zero]; exact le_refl 1
      | succ L ih =>
        have hstep : r ^ (L + 1) = r ^ L * r := rfl
        have hdx : 0 ≤ ofNat (b - a) / ofNat a := div_nonneg (ofNat_nonneg _) (ofNat_nonneg _)
        have hr_nn : 0 ≤ r := div_nonneg (ofNat_nonneg _) (ofNat_nonneg _)
        have h1 : (1 + ofNat L * (ofNat (b - a) / ofNat a)) * r ≤ r ^ L * r :=
          mul_le_mul_of_nonneg_right ih hr_nn
        have hsucc : ofNat (L + 1) = ofNat L + 1 := by rw [← ofNat_one, ← ofNat_add]
        have hnn : 0 ≤ ofNat L * ((ofNat (b - a) / ofNat a) * (ofNat (b - a) / ofNat a)) :=
          mul_nonneg (ofNat_nonneg L) (mul_nonneg hdx hdx)
        have h2 : 1 + (ofNat L + 1) * (ofNat (b - a) / ofNat a) ≤
            (1 + ofNat L * (ofNat (b - a) / ofNat a)) * r := by
          rw [hr_eq]; grind
        rw [hstep, hsucc]; exact le_trans h2 h1
    obtain ⟨L, hL⟩ := exists_nat_gt (ofNat a / (ofNat (b - a) * ε))
    refine ⟨L, ?_⟩
    have hinv : (ofNat a / ofNat b) ^ L * r ^ L = 1 := by
      rw [← mul_pow_spf]
      have h1 : (ofNat a / ofNat b) * r = 1 := by
        dsimp only [r]
        have hac := mul_inv_cancel (ne_of_lt ha_pos).symm
        have hbc := mul_inv_cancel (ne_of_lt hb_pos).symm
        simp only [div_eq_mul_inv]; grind
      rw [h1, one_pow_spf]
    have hbig : inv ε < r ^ L := by
      have hmul := mul_lt_mul_of_pos_right hL (div_pos hba_pos ha_pos)
      have hL_eq : ofNat a / (ofNat (b - a) * ε) * (ofNat (b - a) / ofNat a) = inv ε := by
        have hac := mul_inv_cancel (ne_of_lt ha_pos).symm
        have hbac := mul_inv_cancel (ne_of_lt hba_pos).symm
        simp only [div_eq_mul_inv, inv_mul_rev]; grind
      rw [hL_eq] at hmul
      have hle := hbern L
      grind
    have hmul := mul_lt_mul_of_pos_left hbig (mul_pos (pow_pos_spf (div_pos ha_pos hb_pos) L) hε)
    have hεc := mul_inv_cancel (ne_of_lt hε).symm
    have hL' : (ofNat a / ofNat b) ^ L * ε * inv ε = (ofNat a / ofNat b) ^ L := by grind
    have hR' : (ofNat a / ofNat b) ^ L * ε * r ^ L = ε := by
      have : (ofNat a / ofNat b) ^ L * ε * r ^ L = ((ofNat a / ofNat b) ^ L * r ^ L) * ε := by grind
      rw [this, hinv, EReal.one_mul]
    rwa [hL', hR'] at hmul


/-- Normalized fixed-shift Syracuse Fourier transform on `ℤ/3^nℤ`. -/
noncomputable def fixedShiftProbFourier (n r ξ : Nat) : EComplex :=
  dft (3 ^ n) (fixedShiftProb n r) ξ

theorem fixedShiftProbFourier_eq_scale (n r ξ : Nat) :
    fixedShiftProbFourier n r ξ =
      scale (inv (ofNat (binomNat (r - 1) (n - 1)))) (fixedShiftFourier n r ξ) := by
  unfold fixedShiftProbFourier fixedShiftProb fixedShiftFourier dft
  apply EComplex.ext
  · rw [sumRangeC_re, scale_re, sumRangeC_re, ← sumRangeR_mul_left]
    apply sumRangeR_congr; intro s _
    simp only [scale_re, div_eq_mul_inv]; grind
  · rw [sumRangeC_im, scale_im, sumRangeC_im, ← sumRangeR_mul_left]
    apply sumRangeR_congr; intro s _
    simp only [scale_im, div_eq_mul_inv]; grind

/-- **Exact Full-`3^n`-Scale Fixed-Shift Bridge (`normSq_fixedShiftProbFourier_le_of_Mtilt`)**:
    For ANY `0 < a < b`, ANY `n ≥ 2`, ANY `r ≥ n`, ANY `3 ∤ ξ`, and ANY `B ≥ 0`:
    if `∀ R η, η % 3 ≠ 0 → M_tilt (ofNat a / ofNat b) (n / 2) R η ≤ B`, then
      `(negBinProb a b n r)^2 * normSq (fixedShiftProbFourier n r ξ) ≤ B^2`!
    Covers BOTH even `n = 2*q` and odd `n = 2*q + 1` in one shot! -/
theorem normSq_fixedShiftProbFourier_le_of_Mtilt {a b n r ξ : Nat} {B : EReal}
    (hab : a < b) (hn : 2 ≤ n) (hnr : n ≤ r) (hξ : ξ % 3 ≠ 0) (hB : 0 ≤ B)
    (hM : ∀ R η, η % 3 ≠ 0 → M_tilt (ofNat a / ofNat b) (n / 2) R η ≤ B) :
    (negBinProb a b n r * negBinProb a b n r) * normSq (fixedShiftProbFourier n r ξ) ≤ B * B := by
  let t : EReal := ofNat a / ofNat b
  let p : EReal := ofNat (b - a) / ofNat b
  have hb_pos : (0 : EReal) < ofNat b := ofNat_pos (by omega)
  have ht_nn : 0 ≤ t := div_nonneg (ofNat_nonneg _) (ofNat_nonneg _)
  have ht_lt1 : t < 1 := by
    dsimp only [t]
    have h1 := mul_lt_mul_of_pos_right (ofNat_lt_iff.mpr hab) (inv_pos hb_pos)
    have hbc := mul_inv_cancel (ne_of_lt hb_pos).symm
    rw [div_eq_mul_inv]; rwa [hbc] at h1
  have hp_eq : p = 1 - t := by
    dsimp only [p, t]
    have hadd : ofNat (b - a) + ofNat a = ofNat b := by rw [← ofNat_add]; congr 1; omega
    have hbc := mul_inv_cancel (ne_of_lt hb_pos).symm
    simp only [div_eq_mul_inv]; grind
  have hp_nn : 0 ≤ p := div_nonneg (ofNat_nonneg _) (ofNat_nonneg _)
  have hnb_mul : negBinProb a b n r * inv (ofNat (binomNat (r - 1) (n - 1))) = p ^ n * t ^ (r - n) := by
    unfold negBinProb
    have hc : n ≤ r ∧ 1 ≤ n := by omega
    simp only [hc, and_self, ↓reduceIte]
    have hpos : (0 : EReal) < ofNat (binomNat (r - 1) (n - 1)) := ofNat_pos (binomNat_pos_of_le (by omega))
    have hcan := mul_inv_cancel (ne_of_lt hpos).symm
    dsimp only [p, t]; grind
  rw [fixedShiftProbFourier_eq_scale, normSq_scale]
  have hL : (negBinProb a b n r * negBinProb a b n r) *
        (inv (ofNat (binomNat (r - 1) (n - 1))) * inv (ofNat (binomNat (r - 1) (n - 1))) *
          normSq (fixedShiftFourier n r ξ)) =
      (p ^ n * t ^ (r - n)) * (p ^ n * t ^ (r - n)) * normSq (fixedShiftFourier n r ξ) := by
    have hre : (negBinProb a b n r * negBinProb a b n r) *
          (inv (ofNat (binomNat (r - 1) (n - 1))) * inv (ofNat (binomNat (r - 1) (n - 1)))) =
        (negBinProb a b n r * inv (ofNat (binomNat (r - 1) (n - 1)))) *
        (negBinProb a b n r * inv (ofNat (binomNat (r - 1) (n - 1)))) := by grind
    rw [← EReal.mul_assoc, hre, hnb_mul]
  rw [hL]
  let q := n / 2
  by_cases hev : n % 2 = 0
  · have h2q : n = 2 * q := by dsimp only [q]; omega
    rw [h2q]
    have hbf := normSq_fixedShiftFourier_le_Bpair_sq q r ξ
    have hpt_nn : 0 ≤ p ^ (2 * q) * t ^ (r - 2 * q) := mul_nonneg (pow_nonneg_spf hp_nn _) (pow_nonneg_spf ht_nn _)
    have h1 := mul_le_mul_of_nonneg_left hbf (mul_nonneg hpt_nn hpt_nn)
    have hsingle : p ^ (2 * q) * t ^ (r - 2 * q) * B_pair q r ξ ≤ M_tilt t q (r + 1) ξ := by
      unfold M_tilt
      have hterm := sumRangeR_single_le (n := r + 1) (k := r)
        (f := fun k => if 2 * q ≤ k then (1 - t) ^ (2 * q) * t ^ (k - 2 * q) * B_pair q k ξ else 0)
        (fun k _ => by
          split
          · exact mul_nonneg (mul_nonneg (pow_nonneg_spf (by rw [← hp_eq]; exact hp_nn) _) (pow_nonneg_spf ht_nn _)) (B_pair_nonneg _ _ _)
          · exact le_refl 0)
        (by omega)
      have h2qr : 2 * q ≤ r := by omega
      simp only [h2qr, ↓reduceIte, hp_eq] at hterm ⊢
      exact hterm
    have hleB : p ^ (2 * q) * t ^ (r - 2 * q) * B_pair q r ξ ≤ B :=
      le_trans hsingle (hM (r + 1) ξ hξ)
    have hsq := mul_le_mul hleB hleB (mul_nonneg hpt_nn (B_pair_nonneg q r ξ)) hB
    have hre2 : (p ^ (2 * q) * t ^ (r - 2 * q)) * (p ^ (2 * q) * t ^ (r - 2 * q)) * (B_pair q r ξ * B_pair q r ξ) =
        (p ^ (2 * q) * t ^ (r - 2 * q) * B_pair q r ξ) * (p ^ (2 * q) * t ^ (r - 2 * q) * B_pair q r ξ) := by grind
    exact le_trans h1 (by rw [hre2]; exact hsq)
  · -- Odd `n = 2 * q + 1`: use `fixedShiftFourier_one_step`!
    have h2q1 : n = 2 * q + 1 := by dsimp only [q]; omega
    rw [h2q1, fixedShiftFourier_one_step (2 * q) r ξ]
    have hpt_nn : 0 ≤ p ^ (2 * q + 1) * t ^ (r - (2 * q + 1)) :=
      mul_nonneg (pow_nonneg_spf hp_nn _) (pow_nonneg_spf ht_nn _)
    have htri := normSq_sumRangeC_le_sq (N := r)
      (z := fun j => eChar (3 ^ (2 * q + 1)) ((inv2Pow3 (2 * q)) ^ (j + 1) * ξ) *
          fixedShiftFourier (2 * q) (r - 1 - j) ((inv2Pow3 (2 * q)) ^ (j + 1) * ξ))
      (b := fun j => B_pair q (r - 1 - j) ((inv2Pow3 (2 * q)) ^ (j + 1) * ξ))
      (fun j _ => B_pair_nonneg q _ _)
      (fun j _ => by
        rw [normSq_mul, eChar_normSq, EReal.one_mul]
        exact normSq_fixedShiftFourier_le_Bpair_sq q _ _)
    have hmul1 := mul_le_mul_of_nonneg_left htri (mul_nonneg hpt_nn hpt_nn)
    have hsum_le : p ^ (2 * q + 1) * t ^ (r - (2 * q + 1)) *
        sumRangeR r (fun j => B_pair q (r - 1 - j) ((inv2Pow3 (2 * q)) ^ (j + 1) * ξ)) ≤ B := by
      rw [← sumRangeR_mul_left]
      have hterm_le : ∀ j, j < r →
          p ^ (2 * q + 1) * t ^ (r - (2 * q + 1)) * B_pair q (r - 1 - j) ((inv2Pow3 (2 * q)) ^ (j + 1) * ξ) ≤
            (p * t ^ j) * B := fun j _ => by
        by_cases h2q : 2 * q ≤ r - 1 - j
        · have hsub : r - (2 * q + 1) = j + (r - 1 - j - 2 * q) := by omega
          have hp1 : p ^ (2 * q + 1) = p ^ (2 * q) * p := rfl
          have hrew : p ^ (2 * q + 1) * t ^ (r - (2 * q + 1)) *
                B_pair q (r - 1 - j) ((inv2Pow3 (2 * q)) ^ (j + 1) * ξ) =
              (p * t ^ j) * (p ^ (2 * q) * t ^ (r - 1 - j - 2 * q) *
                B_pair q (r - 1 - j) ((inv2Pow3 (2 * q)) ^ (j + 1) * ξ)) := by
            rw [hp1, hsub, pow_add_spf]; grind
          rw [hrew]
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg hp_nn (pow_nonneg_spf ht_nn j))
          refine le_trans ?_ (hM (r + 1) ((inv2Pow3 (2 * q)) ^ (j + 1) * ξ) (pow_inv2Pow3_mul_not_dvd3 hξ))
          unfold M_tilt
          have hsingle := sumRangeR_single_le (n := r + 1) (k := r - 1 - j)
            (f := fun k => if 2 * q ≤ k then (1 - t) ^ (2 * q) * t ^ (k - 2 * q) * B_pair q k ((inv2Pow3 (2 * q)) ^ (j + 1) * ξ) else 0)
            (fun k _ => by
              split
              · exact mul_nonneg (mul_nonneg (pow_nonneg_spf (by rw [← hp_eq]; exact hp_nn) _) (pow_nonneg_spf ht_nn _)) (B_pair_nonneg _ _ _)
              · exact le_refl 0)
            (by omega)
          simp only [h2q, ↓reduceIte, hp_eq] at hsingle ⊢
          exact hsingle
        · rw [B_pair_zero_of_lt q (r - 1 - j) _ (by omega), EReal.mul_zero]
          exact mul_nonneg (mul_nonneg hp_nn (pow_nonneg_spf ht_nn j)) hB
      refine le_trans (sumRangeR_le hterm_le) ?_
      rw [sumRangeR_mul_right_spf, hp_eq]
      have hg := mul_le_mul_of_nonneg_right (sumRangeR_geom_tilt_le_one ht_nn ht_lt1 r) hB
      rwa [EReal.one_mul] at hg
    have hsum_nn : 0 ≤ p ^ (2 * q + 1) * t ^ (r - (2 * q + 1)) *
        sumRangeR r (fun j => B_pair q (r - 1 - j) ((inv2Pow3 (2 * q)) ^ (j + 1) * ξ)) :=
      mul_nonneg hpt_nn (sumRangeR_nonneg fun j _ => B_pair_nonneg q _ _)
    have hsq := mul_le_mul hsum_le hsum_le hsum_nn hB
    have hre2 : (p ^ (2 * q + 1) * t ^ (r - (2 * q + 1))) * (p ^ (2 * q + 1) * t ^ (r - (2 * q + 1))) *
          (sumRangeR r (fun j => B_pair q (r - 1 - j) ((inv2Pow3 (2 * q)) ^ (j + 1) * ξ)) *
           sumRangeR r (fun j => B_pair q (r - 1 - j) ((inv2Pow3 (2 * q)) ^ (j + 1) * ξ))) =
        (p ^ (2 * q + 1) * t ^ (r - (2 * q + 1)) *
          sumRangeR r (fun j => B_pair q (r - 1 - j) ((inv2Pow3 (2 * q)) ^ (j + 1) * ξ))) *
        (p ^ (2 * q + 1) * t ^ (r - (2 * q + 1)) *
          sumRangeR r (fun j => B_pair q (r - 1 - j) ((inv2Pow3 (2 * q)) ^ (j + 1) * ξ))) := by grind
    exact le_trans hmul1 (by rw [hre2]; exact hsq)

/-! ### Part 3: Exact Biased Finite Pascal Stopping-Time Unrolling (`M_tilt_pascal_unroll`) -/

/-- Second-shift residual function `H_tilt` for general real tilt `t ∈ (0, 1)`. -/
noncomputable def H_tilt (t : EReal) (q R c ξ s : Nat) : EReal :=
  if q = 0 then 1
  else sumRangeR R (fun a => (1 - t) * t ^ a * M_tilt t (q - 1) R (c ^ (s + a + 1) * ξ))

/-- First-shift residual function `G_tilt` for general real tilt `t ∈ (0, 1)`. -/
noncomputable def G_tilt (t : EReal) (q R c ξ s : Nat) : EReal :=
  if q = 0 then 1
  else sumRangeR R (fun a => (1 - t) * t ^ a * H_tilt t q R c ξ (s + a + 1))

/-- Unified stopping-time observable `Phi_tilt t q R c ξ k s`:
    `k` counts completed `Geom(1 - t)` steps, `s` counts total coin flips (shifts). -/
noncomputable def Phi_tilt (t : EReal) (q R c ξ k s : Nat) : EReal :=
  if k % 2 = 0 then G_tilt t (q - k / 2) R c ξ s
  else H_tilt t (q - k / 2) R c ξ s

theorem H_tilt_nonneg {t : EReal} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (q R c ξ s : Nat) :
    0 ≤ H_tilt t q R c ξ s := by
  unfold H_tilt; split
  · exact le_of_lt zero_lt_one
  · exact sumRangeR_nonneg fun a _ =>
      mul_nonneg (mul_nonneg (by grind) (pow_nonneg_spf ht0 a)) (M_tilt_nonneg ht0 ht1 _ _ _)

theorem G_tilt_nonneg {t : EReal} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (q R c ξ s : Nat) :
    0 ≤ G_tilt t q R c ξ s := by
  unfold G_tilt; split
  · exact le_of_lt zero_lt_one
  · exact sumRangeR_nonneg fun a _ =>
      mul_nonneg (mul_nonneg (by grind) (pow_nonneg_spf ht0 a)) (H_tilt_nonneg ht0 ht1 _ _ _ _ _)

theorem Phi_tilt_nonneg {t : EReal} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (q R c ξ k s : Nat) :
    0 ≤ Phi_tilt t q R c ξ k s := by
  unfold Phi_tilt; split
  · exact G_tilt_nonneg ht0 ht1 _ _ _ _ _
  · exact H_tilt_nonneg ht0 ht1 _ _ _ _ _

private theorem H_tilt_step_le {t : EReal} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {q : Nat} (hq : 1 ≤ q) (R c ξ s : Nat) :
    H_tilt t q R c ξ s ≤ (1 - t) * M_tilt t (q - 1) R (c ^ (s + 1) * ξ) + t * H_tilt t q R c ξ (s + 1) := by
  have h1t : 0 ≤ 1 - t := by grind
  unfold H_tilt
  have hqne : q ≠ 0 := by omega
  simp only [hqne, ↓reduceIte]
  cases R with
  | zero =>
    rw [sumRangeR_zero, sumRangeR_zero, EReal.mul_zero, EReal.add_zero]
    exact mul_nonneg h1t (M_tilt_nonneg ht0 ht1 _ _ _)
  | succ R =>
    conv => lhs; arg 1; rw [show R + 1 = 1 + R by omega]
    rw [sumRangeR_append_spf, sumRangeR_succ, sumRangeR_zero, EReal.zero_add]
    apply EReal.add_le_add
    · simp only [Nat.add_zero]
      change (1 - t) * (1 : EReal) * M_tilt t (q - 1) (R + 1) (c ^ (s + 1) * ξ) ≤ _
      rw [EReal.mul_one]; exact le_refl _
    · have hrew : sumRangeR R (fun i => (1 - t) * t ^ (1 + i) * M_tilt t (q - 1) (R + 1) (c ^ (s + (1 + i) + 1) * ξ)) =
          t * sumRangeR R (fun i => (1 - t) * t ^ i * M_tilt t (q - 1) (R + 1) (c ^ (s + 1 + i + 1) * ξ)) := by
        rw [← sumRangeR_mul_left]
        apply sumRangeR_congr; intro i _
        have hp : t ^ (1 + i) = t * t ^ i := by rw [pow_add_spf]; change (1 * t) * t ^ i = _; rw [EReal.one_mul]
        rw [hp, show s + (1 + i) + 1 = s + 1 + i + 1 by omega]; grind
      rw [hrew]
      exact mul_le_mul_of_nonneg_left
        (sumRangeR_mono_len_spf (by omega : R ≤ R + 1) fun i _ =>
          mul_nonneg (mul_nonneg h1t (pow_nonneg_spf ht0 i)) (M_tilt_nonneg ht0 ht1 _ _ _)) ht0

private theorem G_tilt_step_le {t : EReal} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {q : Nat} (hq : 1 ≤ q) (R c ξ s : Nat) :
    G_tilt t q R c ξ s ≤ (1 - t) * H_tilt t q R c ξ (s + 1) + t * G_tilt t q R c ξ (s + 1) := by
  have h1t : 0 ≤ 1 - t := by grind
  unfold G_tilt
  have hqne : q ≠ 0 := by omega
  simp only [hqne, ↓reduceIte]
  cases R with
  | zero =>
    rw [sumRangeR_zero, sumRangeR_zero, EReal.mul_zero, EReal.add_zero]
    exact mul_nonneg h1t (H_tilt_nonneg ht0 ht1 _ _ _ _ _)
  | succ R =>
    conv => lhs; arg 1; rw [show R + 1 = 1 + R by omega]
    rw [sumRangeR_append_spf, sumRangeR_succ, sumRangeR_zero, EReal.zero_add]
    apply EReal.add_le_add
    · simp only [Nat.add_zero]
      change (1 - t) * (1 : EReal) * H_tilt t q (R + 1) c ξ (s + 1) ≤ _
      rw [EReal.mul_one]; exact le_refl _
    · have hrew : sumRangeR R (fun i => (1 - t) * t ^ (1 + i) * H_tilt t q (R + 1) c ξ (s + (1 + i) + 1)) =
          t * sumRangeR R (fun i => (1 - t) * t ^ i * H_tilt t q (R + 1) c ξ (s + 1 + i + 1)) := by
        rw [← sumRangeR_mul_left]
        apply sumRangeR_congr; intro i _
        have hp : t ^ (1 + i) = t * t ^ i := by rw [pow_add_spf]; change (1 * t) * t ^ i = _; rw [EReal.one_mul]
        rw [hp, show s + (1 + i) + 1 = s + 1 + i + 1 by omega]; grind
      rw [hrew]
      exact mul_le_mul_of_nonneg_left
        (sumRangeR_mono_len_spf (by omega : R ≤ R + 1) fun i _ =>
          mul_nonneg (mul_nonneg h1t (pow_nonneg_spf ht0 i)) (H_tilt_nonneg ht0 ht1 _ _ _ _ _)) ht0

theorem M_tilt_le_G_tilt {t : EReal} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {q R q0 : Nat} (hq : 1 ≤ q) (hqq : q ≤ q0) (ξ s : Nat) :
    M_tilt t q R (inv2Pow3 (2 * q0 - 1) ^ s * ξ) ≤
      G_tilt t q R (inv2Pow3 (2 * q0 - 1)) ξ s := by
  let c := inv2Pow3 (2 * q0 - 1)
  have h1t : 0 ≤ 1 - t := by grind
  have hc_mod : (inv2Pow3 (2 * (q - 1) + 1)) % 3 ^ (2 * q) = c % 3 ^ (2 * q) := by
    have h2q : 2 * (q - 1) + 1 + 1 = 2 * q := by omega
    have h2q0 : 2 * q0 - 1 + 1 = 2 * q0 := by omega
    have hM := pow3_pos_spf (2 * q)
    have hdiv : 3 ^ (2 * q) ∣ 3 ^ (2 * q0) :=
      ⟨3 ^ (2 * q0 - 2 * q), by rw [← Nat.pow_add, show 2 * q + (2 * q0 - 2 * q) = 2 * q0 by omega]⟩
    have h1 : (2 * inv2Pow3 (2 * (q - 1) + 1)) % 3 ^ (2 * q) = 1 % 3 ^ (2 * q) := by
      have h := two_mul_inv2Pow3_mod (2 * (q - 1) + 1)
      rw [h2q] at h; rw [h, Nat.mod_eq_of_lt (by have := Nat.pow_le_pow_right (by decide : 1 ≤ 3) (by omega : 1 ≤ 2 * q); omega)]
    have h2 : (2 * c) % 3 ^ (2 * q) = 1 % 3 ^ (2 * q) := by
      have h := two_mul_inv2Pow3_mod (2 * q0 - 1)
      rw [h2q0] at h
      have hm := congrArg (· % 3 ^ (2 * q)) h
      rw [Nat.mod_mod_of_dvd _ hdiv] at hm
      exact hm
    have heq : (inv2Pow3 (2 * (q - 1) + 1) * (2 * c)) % 3 ^ (2 * q) =
        ((2 * inv2Pow3 (2 * (q - 1) + 1)) * c) % 3 ^ (2 * q) := by congr 1; ac_rfl
    rw [Nat.mul_mod, h2, ← Nat.mul_mod, Nat.mul_one] at heq
    rw [Nat.mul_mod (2 * inv2Pow3 _), h1, ← Nat.mul_mod, Nat.one_mul] at heq
    exact heq
  have hstep := M_tilt_step_le ht0 ht1 (q - 1) R (c ^ s * ξ)
  rw [show q - 1 + 1 = q by omega] at hstep
  refine le_trans hstep ?_
  have hdrop : sumRangeR R (fun k =>
        if 1 ≤ k then
          (1 - t) ^ 2 * t ^ (k - 1) * pairCap (2 * (q - 1) + 2) k (c ^ s * ξ) *
            M_tilt t (q - 1) R ((inv2Pow3 (2 * (q - 1) + 1)) ^ (k + 1) * (c ^ s * ξ))
        else 0) ≤
      sumRangeR R (fun k =>
        if 1 ≤ k then
          (1 - t) ^ 2 * t ^ (k - 1) * ofNat k * M_tilt t (q - 1) R (c ^ (s + k + 1) * ξ)
        else 0) := by
    apply sumRangeR_le; intro k _
    split
    · have hM_eq : M_tilt t (q - 1) R ((inv2Pow3 (2 * (q - 1) + 1)) ^ (k + 1) * (c ^ s * ξ)) =
          M_tilt t (q - 1) R (c ^ (s + k + 1) * ξ) := by
        rw [← M_tilt_mod, ← M_tilt_mod (ξ := c ^ (s + k + 1) * ξ)]
        congr 1
        have hdiv : 3 ^ (2 * (q - 1)) ∣ 3 ^ (2 * q) :=
          ⟨9, by rw [show 2 * q = 2 * (q - 1) + 2 by omega, Nat.pow_succ, Nat.pow_succ]; grind⟩
        have hc_sub : (inv2Pow3 (2 * (q - 1) + 1)) % 3 ^ (2 * (q - 1)) = c % 3 ^ (2 * (q - 1)) := by
          have := congrArg (· % 3 ^ (2 * (q - 1))) hc_mod
          rwa [Nat.mod_mod_of_dvd _ hdiv, Nat.mod_mod_of_dvd _ hdiv] at this
        have hpow_mod : ∀ m, (inv2Pow3 (2 * (q - 1) + 1)) ^ m % 3 ^ (2 * (q - 1)) = c ^ m % 3 ^ (2 * (q - 1)) := by
          intro m; induction m with
          | zero => rfl
          | succ m ihm => rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, ihm, hc_sub, ← Nat.mul_mod]
        rw [Nat.mul_mod, hpow_mod (k + 1), ← Nat.mul_mod, ← Nat.mul_assoc, ← Nat.pow_add,
            show k + 1 + s = s + k + 1 by omega]
      rw [hM_eq]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pairCap_le_ofNat _ k _)
          (mul_nonneg (pow_nonneg_spf h1t 2) (pow_nonneg_spf ht0 (k - 1))))
        (M_tilt_nonneg ht0 ht1 _ _ _)
    · exact le_refl 0
  refine le_trans hdrop ?_
  have hrew : sumRangeR R (fun k =>
        if 1 ≤ k then (1 - t) ^ 2 * t ^ (k - 1) * ofNat k * M_tilt t (q - 1) R (c ^ (s + k + 1) * ξ) else 0) =
      sumRangeR R (fun k => sumRangeR R (fun a1 =>
        if a1 < k then
          ((1 - t) * t ^ a1) * ((1 - t) * t ^ (k - 1 - a1) * M_tilt t (q - 1) R (c ^ (s + a1 + 1 + (k - 1 - a1) + 1) * ξ))
        else 0)) := by
    apply sumRangeR_congr; intro k hk
    by_cases hk1 : 1 ≤ k
    · simp only [hk1, ↓reduceIte]
      have hsp : R = k + (R - k) := by omega
      conv => rhs; arg 1; rw [hsp]
      rw [sumRangeR_append_spf]
      have hL : sumRangeR k (fun a1 =>
            if a1 < k then
              ((1 - t) * t ^ a1) * ((1 - t) * t ^ (k - 1 - a1) * M_tilt t (q - 1) R (c ^ (s + a1 + 1 + (k - 1 - a1) + 1) * ξ))
            else 0) =
          (1 - t) ^ 2 * t ^ (k - 1) * ofNat k * M_tilt t (q - 1) R (c ^ (s + k + 1) * ξ) := by
        have hpt : ∀ a1, a1 < k →
            (if a1 < k then
              ((1 - t) * t ^ a1) * ((1 - t) * t ^ (k - 1 - a1) * M_tilt t (q - 1) R (c ^ (s + a1 + 1 + (k - 1 - a1) + 1) * ξ))
            else 0) =
            (1 - t) ^ 2 * t ^ (k - 1) * M_tilt t (q - 1) R (c ^ (s + k + 1) * ξ) := fun a1 ha1 => by
          simp only [ha1, ↓reduceIte]
          have hpow : t ^ a1 * t ^ (k - 1 - a1) = t ^ (k - 1) := by rw [← pow_add_spf]; congr 1; omega
          have hsq : (1 - t) ^ 2 = (1 - t) * (1 - t) := by change ((1 : EReal) * (1 - t)) * (1 - t) = _; rw [EReal.one_mul]
          rw [show s + a1 + 1 + (k - 1 - a1) + 1 = s + k + 1 by omega, hsq, ← hpow]; grind
        rw [sumRangeR_congr hpt, sumRangeR_const]; grind
      have hZ : sumRangeR (R - k) (fun i =>
            if k + i < k then
              ((1 - t) * t ^ (k + i)) * ((1 - t) * t ^ (k - 1 - (k + i)) * M_tilt t (q - 1) R (c ^ (s + (k + i) + 1 + (k - 1 - (k + i)) + 1) * ξ))
            else 0) = 0 := by
        have hz : ∀ i, i < R - k →
            (if k + i < k then
              ((1 - t) * t ^ (k + i)) * ((1 - t) * t ^ (k - 1 - (k + i)) * M_tilt t (q - 1) R (c ^ (s + (k + i) + 1 + (k - 1 - (k + i)) + 1) * ξ))
            else 0) = 0 := fun i _ => by
          have hc : ¬ (k + i < k) := by omega
          simp only [hc, ↓reduceIte]
        rw [sumRangeR_congr hz, sumRangeR_zero_fn]
      rw [hL, hZ, EReal.add_zero]
    · have hk0 : k = 0 := by omega
      subst hk0; simp only [show ¬ (1 ≤ (0 : Nat)) by omega, ↓reduceIte]
      have hz : ∀ a1, a1 < R →
          (if a1 < 0 then
            ((1 - t) * t ^ a1) * ((1 - t) * t ^ (0 - 1 - a1) * M_tilt t (q - 1) R (c ^ (s + a1 + 1 + (0 - 1 - a1) + 1) * ξ))
          else 0) = 0 := fun a1 _ => by simp only [Nat.not_lt_zero, ↓reduceIte]
      rw [sumRangeR_congr hz, sumRangeR_zero_fn]
  rw [hrew, sumRangeR_swap_spf]
  unfold G_tilt H_tilt
  have hqne : q ≠ 0 := by omega
  simp only [hqne, ↓reduceIte]
  apply sumRangeR_le; intro a1 ha1
  have hsp : R = (a1 + 1) + (R - (a1 + 1)) := by omega
  conv => lhs; arg 1; rw [hsp]
  rw [sumRangeR_append_spf]
  have hZ : sumRangeR (a1 + 1) (fun k =>
        if a1 < k then
          ((1 - t) * t ^ a1) * ((1 - t) * t ^ (k - 1 - a1) * M_tilt t (q - 1) R (c ^ (s + a1 + 1 + (k - 1 - a1) + 1) * ξ))
        else 0) = 0 := by
    have hz : ∀ k, k < a1 + 1 →
        (if a1 < k then
          ((1 - t) * t ^ a1) * ((1 - t) * t ^ (k - 1 - a1) * M_tilt t (q - 1) R (c ^ (s + a1 + 1 + (k - 1 - a1) + 1) * ξ))
        else 0) = 0 := fun k hk => by
      have hc : ¬ (a1 < k) := by omega
      simp only [hc, ↓reduceIte]
    rw [sumRangeR_congr hz, sumRangeR_zero_fn]
  rw [hZ, EReal.zero_add]
  have hrew2 : sumRangeR (R - (a1 + 1)) (fun a2 =>
        if a1 < a1 + 1 + a2 then
          ((1 - t) * t ^ a1) * ((1 - t) * t ^ (a1 + 1 + a2 - 1 - a1) * M_tilt t (q - 1) R (c ^ (s + a1 + 1 + (a1 + 1 + a2 - 1 - a1) + 1) * ξ))
        else 0) =
      (1 - t) * t ^ a1 * sumRangeR (R - (a1 + 1)) (fun a2 =>
        (1 - t) * t ^ a2 * M_tilt t (q - 1) R (c ^ (s + a1 + 1 + a2 + 1) * ξ)) := by
    rw [← sumRangeR_mul_left]
    apply sumRangeR_congr; intro a2 _
    have hlt : a1 < a1 + 1 + a2 := by omega
    have hsub : a1 + 1 + a2 - 1 - a1 = a2 := by omega
    simp only [hlt, ↓reduceIte, hsub]
  rw [hrew2]
  exact mul_le_mul_of_nonneg_left
    (sumRangeR_mono_len_spf (by omega) fun a2 _ =>
      mul_nonneg (mul_nonneg h1t (pow_nonneg_spf ht0 a2)) (M_tilt_nonneg ht0 ht1 _ _ _))
    (mul_nonneg h1t (pow_nonneg_spf ht0 a1))

/-- **1-Line Biased Pascal Inequality (`Phi_tilt_pascal_step`)**:
    For EVERY `0 ≤ t ≤ 1` and EVERY `q, R, ξ, k, s : Nat` (ZERO restriction on `k`!):
      `Phi_tilt t q R c ξ k s ≤ (1 - t) * Phi_tilt t q R c ξ (k + 1) (s + 1) + t * Phi_tilt t q R c ξ k (s + 1)`. -/
theorem Phi_tilt_pascal_step {t : EReal} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (q R ξ k s : Nat) :
    Phi_tilt t q R (inv2Pow3 (2 * q - 1)) ξ k s ≤
      (1 - t) * Phi_tilt t q R (inv2Pow3 (2 * q - 1)) ξ (k + 1) (s + 1) +
      t * Phi_tilt t q R (inv2Pow3 (2 * q - 1)) ξ k (s + 1) := by
  let c := inv2Pow3 (2 * q - 1)
  have h1t : 0 ≤ 1 - t := by grind
  unfold Phi_tilt
  by_cases hq0 : q - k / 2 = 0
  · have hq1 : q - (k + 1) / 2 = 0 := by omega
    by_cases hev : k % 2 = 0
    · have hodd : (k + 1) % 2 ≠ 0 := by omega
      simp only [hev, hodd, ↓reduceIte, hq0, hq1]
      unfold G_tilt H_tilt; simp only [↓reduceIte]; grind
    · have hev1 : (k + 1) % 2 = 0 := by omega
      simp only [hev, hev1, ↓reduceIte, hq0, hq1]
      unfold G_tilt H_tilt; simp only [↓reduceIte]; grind
  · have hq_pos : 1 ≤ q - k / 2 := by omega
    by_cases hev : k % 2 = 0
    · have hodd : (k + 1) % 2 ≠ 0 := by omega
      have hdiv : (k + 1) / 2 = k / 2 := by omega
      simp only [hev, hodd, ↓reduceIte, hdiv]
      exact G_tilt_step_le ht0 ht1 hq_pos R c ξ s
    · have hev1 : (k + 1) % 2 = 0 := by omega
      have hdiv : (k + 1) / 2 = k / 2 + 1 := by omega
      have hsub : q - (k / 2 + 1) = (q - k / 2) - 1 := by omega
      simp only [hev, hev1, ↓reduceIte, hdiv, hsub]
      refine le_trans (H_tilt_step_le ht0 ht1 hq_pos R c ξ s) ?_
      apply EReal.add_le_add_right
      apply mul_le_mul_of_nonneg_left _ h1t
      by_cases hsub0 : q - k / 2 - 1 = 0
      · rw [hsub0]; unfold G_tilt; simp only [↓reduceIte]; exact M_tilt_zero_le_one t R _
      · exact M_tilt_le_G_tilt ht0 ht1 (q := q - k / 2 - 1) (q0 := q) (by omega) (by omega) ξ (s + 1)

/-- **Exact Biased Finite Pascal Stopping-Time Unrolling (`M_tilt_pascal_unroll`)**:
    For EVERY `0 ≤ t ≤ 1` and EVERY `q, R, D, ξ : Nat` (ZERO restriction on `D`!):
      `M_tilt t q R ξ ≤ ∑_{k ≤ D} C(D, k) * (1 - t)^k * t^(D - k) * Phi_tilt t q R c ξ k D`! -/
theorem M_tilt_pascal_unroll {t : EReal} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (q R ξ D : Nat) :
    M_tilt t q R ξ ≤
      sumRangeR (D + 1) (fun k =>
        ofNat (binomNat D k) * (1 - t) ^ k * t ^ (D - k) *
          Phi_tilt t q R (inv2Pow3 (2 * q - 1)) ξ k D) := by
  let c := inv2Pow3 (2 * q - 1)
  have h1t : 0 ≤ 1 - t := by grind
  have h0 : M_tilt t q R ξ ≤ Phi_tilt t q R c ξ 0 0 := by
    unfold Phi_tilt
    simp only [Nat.zero_mod, ↓reduceIte, Nat.zero_div, Nat.sub_zero]
    by_cases hq0 : q = 0
    · subst hq0; unfold G_tilt; simp only [↓reduceIte]; exact M_tilt_zero_le_one t R ξ
    · have h1 := M_tilt_le_G_tilt ht0 ht1 (q := q) (R := R) (q0 := q) (by omega) (Nat.le_refl q) ξ 0
      have hc0 : c ^ 0 * ξ = ξ := by rw [Nat.pow_zero, Nat.one_mul]
      rwa [hc0] at h1
  have hunroll : ∀ d,
      Phi_tilt t q R c ξ 0 0 ≤
        sumRangeR (d + 1) (fun k =>
          ofNat (binomNat d k) * (1 - t) ^ k * t ^ (d - k) * Phi_tilt t q R c ξ k d) := by
    intro d
    induction d with
    | zero =>
      rw [sumRangeR_succ, sumRangeR_zero, EReal.zero_add]
      change Phi_tilt t q R c ξ 0 0 ≤ ofNat 1 * 1 * 1 * Phi_tilt t q R c ξ 0 0
      rw [ofNat_one, EReal.one_mul, EReal.one_mul, EReal.one_mul]; exact le_refl _
    | succ d ih =>
      refine le_trans ih ?_
      have hstep : sumRangeR (d + 1) (fun k =>
            ofNat (binomNat d k) * (1 - t) ^ k * t ^ (d - k) * Phi_tilt t q R c ξ k d) ≤
          sumRangeR (d + 1) (fun k =>
            ofNat (binomNat d k) * (1 - t) ^ (k + 1) * t ^ (d - k) * Phi_tilt t q R c ξ (k + 1) (d + 1)) +
          sumRangeR (d + 1) (fun k =>
            ofNat (binomNat d k) * (1 - t) ^ k * t ^ (d + 1 - k) * Phi_tilt t q R c ξ k (d + 1)) := by
        rw [← sumRangeR_add]
        apply sumRangeR_le; intro k hk
        have hp := Phi_tilt_pascal_step ht0 ht1 q R ξ k d
        have hmul := mul_le_mul_of_nonneg_left hp
          (mul_nonneg (mul_nonneg (ofNat_nonneg (binomNat d k)) (pow_nonneg_spf h1t k)) (pow_nonneg_spf ht0 (d - k)))
        have hp1 : (1 - t) ^ (k + 1) = (1 - t) ^ k * (1 - t) := rfl
        have ht1' : t ^ (d + 1 - k) = t ^ (d - k) * t := by
          rw [show d + 1 - k = (d - k) + 1 by omega]; rfl
        rw [hp1, ht1']; grind
      refine le_trans hstep ?_
      -- Pascal recombination into `sumRangeR (d + 2)`!
      let F : Nat → EReal := fun k => (1 - t) ^ k * t ^ (d + 1 - k) * Phi_tilt t q R c ξ k (d + 1)
      have hT1 : sumRangeR (d + 1) (fun k =>
            ofNat (binomNat d k) * (1 - t) ^ (k + 1) * t ^ (d - k) * Phi_tilt t q R c ξ (k + 1) (d + 1)) =
          sumRangeR (d + 2) (fun k => if k = 0 then 0 else ofNat (binomNat d (k - 1)) * F k) := by
        conv => rhs; rw [show d + 2 = 1 + (d + 1) by omega, sumRangeR_append_spf, sumRangeR_succ, sumRangeR_zero, EReal.zero_add]
        have hz0 : (if (0 : Nat) = 0 then (0 : EReal) else ofNat (binomNat d (0 - 1)) * F 0) = 0 := rfl
        rw [hz0, EReal.zero_add]
        apply sumRangeR_congr; intro k _
        have hne : 1 + k ≠ 0 := by omega
        have hsub1 : 1 + k - 1 = k := by omega
        have hsub2 : d + 1 - (k + 1) = d - k := by omega
        simp only [hne, ↓reduceIte, hsub1]
        dsimp only [F]; rw [show 1 + k = k + 1 by omega, hsub2]; grind
      have hT2 : sumRangeR (d + 1) (fun k =>
            ofNat (binomNat d k) * (1 - t) ^ k * t ^ (d + 1 - k) * Phi_tilt t q R c ξ k (d + 1)) =
          sumRangeR (d + 2) (fun k => if k = d + 1 then 0 else ofNat (binomNat d k) * F k) := by
        conv => rhs; rw [sumRangeR_succ]
        have hz1 : (if d + 1 = d + 1 then (0 : EReal) else ofNat (binomNat d (d + 1)) * F (d + 1)) = 0 := by simp
        rw [hz1, EReal.add_zero]
        apply sumRangeR_congr; intro k hk
        have hne : k ≠ d + 1 := by omega
        simp only [hne, ↓reduceIte]; dsimp only [F]; grind
      rw [hT1, hT2, ← sumRangeR_add]
      apply sumRangeR_le; intro k hk
      by_cases hk0 : k = 0
      · subst hk0
        have hne : (0 : Nat) ≠ d + 1 := by omega
        simp only [hne, ↓reduceIte, EReal.zero_add, binomNat_zero_right]
        dsimp only [F]; grind
      · by_cases hkd : k = d + 1
        · subst hkd
          have hne : d + 1 ≠ 0 := by omega
          simp only [hne, ↓reduceIte, EReal.add_zero, Nat.add_sub_cancel]
          have hdiag : ∀ n, binomNat n n = 1 := by
            intro n; induction n with
            | zero => rfl
            | succ j ihj =>
              change binomNat j (j + 1) + binomNat j j = 1
              rw [binomNat_zero_of_lt (by omega : j < j + 1), ihj]
          rw [hdiag d, hdiag (d + 1)]; dsimp only [F]; grind
        · simp only [hk0, hkd, ↓reduceIte]
          have hpas : binomNat (d + 1) k = binomNat d (k - 1) + binomNat d k := by
            cases k with
            | zero => omega
            | succ j =>
              rw [Nat.add_sub_cancel]
              change binomNat d (j + 1) + binomNat d j = binomNat d j + binomNat d (j + 1)
              omega
          rw [hpas, ofNat_add]; dsimp only [F]; grind
  exact le_trans h0 (hunroll D)

/-! ### Part 4: Biased `Bin(D, 1 - t) mod 2^L` DFT Uniformization & Universal Biased Chernoff -/

/-- Exact biased binomial theorem in `EComplex`:
    `∑_{k ≤ D} C(D, k) * (1 - t)^k * t^(D - k) * eChar M (m * k) = (t + (1 - t) * eChar M m)^D`. -/
private theorem sumRangeC_binom_tilt_eChar (t : EReal) {M : Nat} (_hM : 0 < M) (m : Nat) :
    ∀ D : Nat,
      sumRangeC (D + 1) (fun k =>
        scale (ofNat (binomNat D k) * (1 - t) ^ k * t ^ (D - k)) (eChar M (m * k))) =
      (scale t 1 + scale (1 - t) (eChar M m)) ^ D := by
  let w : EComplex := scale t 1 + scale (1 - t) (eChar M m)
  intro D
  induction D with
  | zero =>
    rw [sumRangeC_succ, sumRangeC_zero, EComplex.zero_add, Nat.mul_zero, eChar_zero]
    change scale (ofNat 1 * 1 * 1) 1 = 1
    rw [ofNat_one, EReal.one_mul, EReal.one_mul, scale_one]
  | succ D ih =>
    have hpow : w ^ (D + 1) = w ^ D * w := rfl
    rw [hpow, ← ih]
    have hexp : sumRangeC (D + 1) (fun k =>
          scale (ofNat (binomNat D k) * (1 - t) ^ k * t ^ (D - k)) (eChar M (m * k))) * w =
        sumRangeC (D + 1) (fun k =>
          scale (ofNat (binomNat D k) * (1 - t) ^ k * t ^ (D + 1 - k)) (eChar M (m * k))) +
        sumRangeC (D + 1) (fun k =>
          scale (ofNat (binomNat D k) * (1 - t) ^ (k + 1) * t ^ (D - k)) (eChar M (m * (k + 1)))) := by
      have hdist : ∀ N (f : Nat → EComplex) (z : EComplex),
          sumRangeC N f * z = sumRangeC N (fun k => f k * z) := by
        intro N f z; induction N with
        | zero => rw [sumRangeC_zero, sumRangeC_zero, EComplex.zero_mul]
        | succ N ihN => rw [sumRangeC_succ, sumRangeC_succ, EComplex.add_mul, ihN]
      rw [hdist, ← sumRangeC_add]
      apply sumRangeC_congr; intro k hk
      have ht1 : t ^ (D + 1 - k) = t ^ (D - k) * t := by rw [show D + 1 - k = (D - k) + 1 by omega]; rfl
      have hp1 : (1 - t) ^ (k + 1) = (1 - t) ^ k * (1 - t) := rfl
      have hec : eChar M (m * (k + 1)) = eChar M (m * k) * eChar M m := by
        rw [Nat.mul_add, Nat.mul_one, eChar_add]
      rw [ht1, hp1, hec]
      dsimp only [w]
      apply EComplex.ext <;> (simp only [mul_re, mul_im, add_re, add_im, scale_re, scale_im, one_re, one_im]; grind)
    rw [hexp]
    let F : Nat → EComplex := fun k => scale ((1 - t) ^ k * t ^ (D + 1 - k)) (eChar M (m * k))
    have hT1 : sumRangeC (D + 1) (fun k =>
          scale (ofNat (binomNat D k) * (1 - t) ^ k * t ^ (D + 1 - k)) (eChar M (m * k))) =
        sumRangeC (D + 2) (fun k => if k = D + 1 then 0 else scale (ofNat (binomNat D k)) (F k)) := by
      conv => rhs; rw [sumRangeC_succ]
      have hz1 : (if D + 1 = D + 1 then (0 : EComplex) else scale (ofNat (binomNat D (D + 1))) (F (D + 1))) = 0 := by simp
      rw [hz1, EComplex.add_zero]
      apply sumRangeC_congr; intro k hk
      have hne : k ≠ D + 1 := by omega
      simp only [hne, ↓reduceIte]; dsimp only [F]
      apply EComplex.ext <;> (simp only [scale_re, scale_im]; grind)
    have hT2 : sumRangeC (D + 1) (fun k =>
          scale (ofNat (binomNat D k) * (1 - t) ^ (k + 1) * t ^ (D - k)) (eChar M (m * (k + 1)))) =
        sumRangeC (D + 2) (fun k => if k = 0 then 0 else scale (ofNat (binomNat D (k - 1))) (F k)) := by
      conv => rhs; rw [show D + 2 = 1 + (D + 1) by omega, sumRangeC_append, sumRangeC_succ, sumRangeC_zero, EComplex.zero_add]
      have hz0 : (if (0 : Nat) = 0 then (0 : EComplex) else scale (ofNat (binomNat D (0 - 1))) (F 0)) = 0 := rfl
      rw [hz0, EComplex.zero_add]
      apply sumRangeC_congr; intro k _
      have hne : 1 + k ≠ 0 := by omega
      have hsub1 : 1 + k - 1 = k := by omega
      have hsub2 : D + 1 - (k + 1) = D - k := by omega
      simp only [hne, ↓reduceIte, hsub1]; dsimp only [F]
      rw [show 1 + k = k + 1 by omega, hsub2]
      apply EComplex.ext <;> (simp only [scale_re, scale_im]; grind)
    rw [hT1, hT2, ← sumRangeC_add]
    apply sumRangeC_congr; intro k hk
    by_cases hk0 : k = 0
    · subst hk0
      have hne : (0 : Nat) ≠ D + 1 := by omega
      simp only [hne, ↓reduceIte, EComplex.add_zero, binomNat_zero_right]
      dsimp only [F]; apply EComplex.ext <;> (simp only [scale_re, scale_im]; grind)
    · by_cases hkD : k = D + 1
      · subst hkD
        have hne : D + 1 ≠ 0 := by omega
        simp only [hne, ↓reduceIte, EComplex.zero_add, Nat.add_sub_cancel]
        have hdiag : ∀ n, binomNat n n = 1 := by
          intro n; induction n with
          | zero => rfl
          | succ j ihj =>
            change binomNat j (j + 1) + binomNat j j = 1
            rw [binomNat_zero_of_lt (by omega : j < j + 1), ihj]
        rw [hdiag D, hdiag (D + 1)]; dsimp only [F]; apply EComplex.ext <;> (simp only [scale_re, scale_im]; grind)
      · simp only [hk0, hkD, ↓reduceIte]
        have hpas : binomNat (D + 1) k = binomNat D k + binomNat D (k - 1) := by
          cases k with
          | zero => omega
          | succ j => rw [Nat.add_sub_cancel]; rfl
        rw [hpas, ofNat_add]; dsimp only [F]
        apply EComplex.ext <;> (simp only [add_re, add_im, scale_re, scale_im]; grind)

/-- Exact chord contraction for biased binomial character `t + (1 - t) * eChar M m`:
    `normSq (scale t 1 + scale (1 - t) (eChar M m)) = 1 - t * (1 - t) * normSq (eChar M m - 1)`. -/
theorem normSq_tilt_char_eq (t : EReal) (M m : Nat) :
    normSq (scale t 1 + scale (1 - t) (eChar M m)) =
      1 - t * (1 - t) * normSq (eChar M m + scale (-1) 1) := by
  have h1 : normSq (eChar M m) = 1 := eChar_normSq M m
  unfold normSq at h1 ⊢
  simp only [add_re, add_im, scale_re, scale_im, one_re, one_im]
  grind

/-- **Biased `Bin(D, 1 - t) mod 2^L` DFT Uniformization (`binom_tilt_mod_pow2_uniform`)**:
    For EVERY `0 ≤ t ≤ 1`, `L ≥ 1`, `D : Nat`, and `f : Nat → EReal` with `0 ≤ f ≤ 1`:
      `∑_{k ≤ D} C(D, k) * (1 - t)^k * t^(D - k) * f (k % 2^L)`
      `  ≤ (1 / 2^L) * ∑_{r < 2^L} f r + 2^L * (1 - 4 * t * (1 - t) / 4^L)^(D / 2)`! -/
theorem binom_tilt_mod_pow2_uniform {t : EReal} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {L : Nat} (hL : 1 ≤ L) (D : Nat) {f : Nat → EReal}
    (hf0 : ∀ r, r < 2 ^ L → 0 ≤ f r) (hf1 : ∀ r, r < 2 ^ L → f r ≤ 1) :
    sumRangeR (D + 1) (fun k => ofNat (binomNat D k) * (1 - t) ^ k * t ^ (D - k) * f (k % 2 ^ L)) ≤
      inv (ofNat (2 ^ L)) * sumRangeR (2 ^ L) f +
      ofNat (2 ^ L) * (1 - 4 * t * (1 - t) / ofNat (4 ^ L)) ^ (D / 2) := by
  let M := 2 ^ L
  have hM : 0 < M := pow2_pos_spf L
  have hM2 : 2 ≤ M := by
    have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hL; dsimp only [M]; omega
  have hMpos : (0 : EReal) < ofNat M := ofNat_pos hM
  have h1t : 0 ≤ 1 - t := by grind
  have h4t1t : 4 * t * (1 - t) ≤ 1 := by
    have hsq : 0 ≤ (1 - 2 * t) * (1 - 2 * t) := sq_nonneg (1 - 2 * t)
    grind
  have h4L : ofNat (4 ^ L) = ofNat M * ofNat M := by
    dsimp only [M]; rw [← ofNat_mul, ← Nat.mul_pow]
  -- Exact DFT expansion of `f (k % M)` via finite orthogonality!
  have horth : ∀ k, f (k % M) =
      inv (ofNat M) * (sumRangeC M (fun m =>
        dft M f (if m = 0 then 0 else M - m) * eChar M (m * k))).re := by
    intro k
    have hexp : sumRangeC M (fun m => dft M f (if m = 0 then 0 else M - m) * eChar M (m * k)) =
        sumRangeC M (fun r => scale (f r) (sumRangeC M (fun m => eChar M (m * (k + M - r))))) := by
      unfold dft
      have h1 : sumRangeC M (fun m =>
            sumRangeC M (fun r => scale (f r) (eChar M ((if m = 0 then 0 else M - m) * r))) * eChar M (m * k)) =
          sumRangeC M (fun m =>
            sumRangeC M (fun r => scale (f r) (eChar M (m * (k + M - r))))) := by
        apply sumRangeC_congr; intro m hm
        have hdist : ∀ N (g : Nat → EComplex) (z : EComplex),
            sumRangeC N g * z = sumRangeC N (fun r => g r * z) := by
          intro N g z; induction N with
          | zero => rw [sumRangeC_zero, sumRangeC_zero, EComplex.zero_mul]
          | succ N ihN => rw [sumRangeC_succ, sumRangeC_succ, EComplex.add_mul, ihN]
        rw [hdist]
        apply sumRangeC_congr; intro r hr
        have hec : eChar M ((if m = 0 then 0 else M - m) * r) * eChar M (m * k) =
            eChar M (m * (k + M - r)) := by
          rw [← eChar_add]
          by_cases hm0 : m = 0
          · subst hm0; simp only [↓reduceIte, Nat.zero_mul, Nat.add_zero]
          · simp only [hm0, ↓reduceIte]
            have hmod : ((M - m) * r + m * k) % M = (m * (k + M - r)) % M := by
              have hcong : ((M - m) * r + m * k) + m * M = m * (k + M - r) + r * M := by
                have h1' : (M - m) * r + m * r = M * r := by
                  rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
                have h2' : m * (k + M - r) + m * r = m * (k + M) := by
                  rw [← Nat.mul_add, show k + M - r + r = k + M by omega]
                have h3' : m * (k + M) = m * k + m * M := Nat.mul_add m k M
                have h4' : M * r = r * M := Nat.mul_comm M r
                omega
              have hmod1 : (((M - m) * r + m * k) + m * M) % M = ((M - m) * r + m * k) % M :=
                Nat.add_mul_mod_self_right _ m M
              have hmod2 : (m * (k + M - r) + r * M) % M = (m * (k + M - r)) % M :=
                Nat.add_mul_mod_self_right _ r M
              rw [← hmod1, hcong, hmod2]
            rw [← eChar_mod hM, hmod, eChar_mod hM]
        rw [← hec]
        apply EComplex.ext <;> (simp only [mul_re, mul_im, scale_re, scale_im]; grind)
      rw [h1, sumRangeC_swap]
      apply sumRangeC_congr; intro r _
      apply EComplex.ext
      · rw [sumRangeC_re, scale_re, sumRangeC_re, ← sumRangeR_mul_left]
        exact sumRangeR_congr fun m _ => scale_re _ _
      · rw [sumRangeC_im, scale_im, sumRangeC_im, ← sumRangeR_mul_left]
        exact sumRangeR_congr fun m _ => scale_im _ _
    rw [hexp]
    have hdiag : sumRangeC M (fun r => scale (f r) (sumRangeC M (fun m => eChar M (m * (k + M - r))))) =
        scale (ofNat M * f (k % M)) 1 := by
      have hterm : ∀ r, r < M →
          scale (f r) (sumRangeC M (fun m => eChar M (m * (k + M - r)))) =
          if r = k % M then scale (ofNat M * f (k % M)) 1 else 0 := fun r hr => by
        by_cases heq : r = k % M
        · subst heq; simp only [↓reduceIte]
          have hdvd : (k + M - k % M) % M = 0 := by
            have hdm := Nat.div_add_mod k M
            have h1 : k + M - k % M = (k / M + 1) * M := by
              rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (k / M) M]; omega
            rw [h1, Nat.mul_mod_left]
          have hsumM : sumRangeC M (fun m => eChar M (m * (k + M - k % M))) = scale (ofNat M) 1 := by
            have h1 : ∀ m, m < M → eChar M (m * (k + M - k % M)) = 1 := fun m _ => by
              rw [← eChar_mod hM, Nat.mul_mod, hdvd, Nat.mul_zero, Nat.zero_mod, eChar_zero]
            rw [sumRangeC_congr h1]
            apply EComplex.ext
            · rw [sumRangeC_re, scale_re, one_re, EReal.mul_one]
              rw [sumRangeR_congr (g := fun _ => (1 : EReal)) (fun _ _ => rfl), sumRangeR_const, EReal.mul_one]
            · rw [sumRangeC_im, scale_im, one_im, EReal.mul_zero]
              rw [sumRangeR_congr (g := fun _ => (0 : EReal)) (fun _ _ => rfl), sumRangeR_zero_fn]
          rw [hsumM]
          apply EComplex.ext <;> (simp only [scale_re, scale_im, one_re, one_im]; grind)
        · simp only [heq, ↓reduceIte]
          have hne0 : (k + M - r) % M ≠ 0 := by
            intro h0
            have hdm := Nat.div_add_mod k M
            have hmod : (k + M - r) % M = (k % M + M - r) % M := by
              have h1 : k + M - r = (k % M + M - r) + (k / M) * M := by
                rw [Nat.mul_comm (k / M) M]; omega
              rw [h1, Nat.add_mul_mod_self_right]
            rw [hmod] at h0
            have hkm : k % M < M := Nat.mod_lt k hM
            by_cases hle : r ≤ k % M
            · have h1 : k % M + M - r = (k % M - r) + M := by omega
              rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h0; omega
            · rw [Nat.mod_eq_of_lt (by omega)] at h0; omega
          have hsum0 : sumRangeC M (fun m => eChar M (m * (k + M - r))) = 0 := by
            have hcon : sumRangeC M (fun m => eChar M (m * (k + M - r))) =
                sumRangeC M (fun m => eChar M ((k + M - r) * m)) :=
              sumRangeC_congr fun m _ => by rw [Nat.mul_comm]
            rw [hcon, sumRangeC_eChar_ortho hM (k + M - r)]
            simp only [hne0, ↓reduceIte]
          rw [hsum0]
          apply EComplex.ext <;> simp only [scale_re, scale_im, zero_re, zero_im, EReal.mul_zero]
      rw [sumRangeC_congr hterm]
      have hgen : ∀ N a, a < N → ∀ z : EComplex, sumRangeC N (fun r => if r = a then z else 0) = z := by
        intro N; induction N with
        | zero => intro _ h; omega
        | succ N ih =>
          intro a ha z; rw [sumRangeC_succ]
          by_cases he : N = a
          · subst he; simp only [↓reduceIte]
            have hz : ∀ r, r < N → (if r = N then z else 0) = 0 := fun r hr => by
              have : r ≠ N := by omega
              simp only [this, ↓reduceIte]
            rw [sumRangeC_congr hz, sumRangeC_zero_fn, EComplex.zero_add]
          · simp only [he, ↓reduceIte, EComplex.add_zero]; exact ih a (by omega) z
      exact hgen M (k % M) (Nat.mod_lt k hM) _
    rw [hdiag, scale_re, one_re, EReal.mul_one]
    have hc := mul_inv_cancel (ne_of_lt hMpos).symm
    grind
  -- Substitute `horth` into the binomial expectation and swap sums!
  have hmain : sumRangeR (D + 1) (fun k => ofNat (binomNat D k) * (1 - t) ^ k * t ^ (D - k) * f (k % M)) =
      inv (ofNat M) * (sumRangeC M (fun m =>
        dft M f (if m = 0 then 0 else M - m) * (scale t 1 + scale (1 - t) (eChar M m)) ^ D)).re := by
    have h1 : sumRangeR (D + 1) (fun k => ofNat (binomNat D k) * (1 - t) ^ k * t ^ (D - k) * f (k % M)) =
        inv (ofNat M) * (sumRangeC (D + 1) (fun k =>
          sumRangeC M (fun m =>
            scale (ofNat (binomNat D k) * (1 - t) ^ k * t ^ (D - k))
              (dft M f (if m = 0 then 0 else M - m) * eChar M (m * k))))).re := by
      rw [sumRangeC_re, ← sumRangeR_mul_left]
      apply sumRangeR_congr; intro k _
      rw [horth k, sumRangeC_re, sumRangeC_re]
      have hcomm : ofNat (binomNat D k) * (1 - t) ^ k * t ^ (D - k) *
          (inv (ofNat M) * sumRangeR M (fun m => (dft M f (if m = 0 then 0 else M - m) * eChar M (m * k)).re)) =
          inv (ofNat M) * (ofNat (binomNat D k) * (1 - t) ^ k * t ^ (D - k) *
            sumRangeR M (fun m => (dft M f (if m = 0 then 0 else M - m) * eChar M (m * k)).re)) := by grind
      rw [hcomm, ← sumRangeR_mul_left]
      congr 1
    rw [h1, sumRangeC_swap]
    congr 2
    apply sumRangeC_congr; intro m _
    rw [← sumRangeC_binom_tilt_eChar t hM m D]
    have hdist : ∀ N (g : Nat → EComplex) (z : EComplex),
        z * sumRangeC N g = sumRangeC N (fun k => z * g k) := by
      intro N g z; induction N with
      | zero => rw [sumRangeC_zero, sumRangeC_zero, EComplex.mul_zero]
      | succ N ihN => rw [sumRangeC_succ, sumRangeC_succ, EComplex.mul_add, ihN]
    rw [hdist]
    apply sumRangeC_congr; intro k _
    apply EComplex.ext <;> (simp only [mul_re, mul_im, scale_re, scale_im]; grind)
  rw [hmain]
  -- Peel off `m = 0` (main term `(1/M) * ∑ f`) and bound `m = 1 .. M - 1`!
  have hsp : M = 1 + (M - 1) := by omega
  conv => lhs; rhs; arg 1; arg 1; rw [hsp]
  rw [sumRangeC_append, sumRangeC_succ, sumRangeC_zero, EComplex.zero_add, add_re, EReal.mul_add]
  apply EReal.add_le_add
  · have hm0 : (dft M f (if 0 = 0 then 0 else M - 0) * (scale t 1 + scale (1 - t) (eChar M 0)) ^ D).re =
        sumRangeR M f := by
      simp only [↓reduceIte, eChar_zero]
      have hw1 : scale t 1 + scale (1 - t) 1 = (1 : EComplex) := by
        apply EComplex.ext <;> (simp only [add_re, add_im, scale_re, scale_im, one_re, one_im]; grind)
      have h1pow : (1 : EComplex) ^ D = 1 := by
        clear horth hmain
        induction D with
        | zero => rfl
        | succ D ihD => change (1 : EComplex) ^ D * 1 = 1; rw [ihD, EComplex.mul_one]
      rw [hw1, h1pow, EComplex.mul_one]
      unfold dft; rw [sumRangeC_re]
      exact sumRangeR_congr fun r _ => by rw [Nat.zero_mul, eChar_zero, scale_re, one_re, EReal.mul_one]
    rw [hm0]; exact le_refl _
  · -- Bound each `m = 1 + j` (`1 ≤ m < M`)!
    rw [sumRangeC_re, ← sumRangeR_mul_left]
    let ρ : EReal := 1 - 4 * t * (1 - t) / ofNat (4 ^ L)
    have hρ_nn : 0 ≤ ρ := by
      dsimp only [ρ]
      have h4pos : (0 : EReal) < ofNat (4 ^ L) := ofNat_pos (Nat.pow_pos (by decide : 0 < 4))
      have h1le4 : (1 : EReal) ≤ ofNat (4 ^ L) := by
        have h1 : 4 ^ 1 ≤ 4 ^ L := Nat.pow_le_pow_right (by decide : 1 ≤ 4) hL
        rw [← ofNat_one]; exact ofNat_le_iff.mpr (by omega)
      have hdiv : 4 * t * (1 - t) / ofNat (4 ^ L) ≤ 1 := by
        rw [div_le_iff h4pos, EReal.one_mul]; exact le_trans h4t1t h1le4
      grind
    have hterm_le : ∀ j, j < M - 1 →
        inv (ofNat M) * (dft M f (if 1 + j = 0 then 0 else M - (1 + j)) *
          (scale t 1 + scale (1 - t) (eChar M (1 + j))) ^ D).re ≤
        ρ ^ (D / 2) := fun j hj => by
      let m := 1 + j
      have hm_pos : 1 ≤ m := by omega
      have hm_lt : m < M := by omega
      -- Bound `normSq (dft M f _) ≤ M^2`!
      have hdft_bd : normSq (dft M f (if m = 0 then 0 else M - m)) ≤ ofNat M * ofNat M := by
        unfold dft
        have htri := normSq_sumRangeC_le_sq (N := M)
          (z := fun r => scale (f r) (eChar M ((if m = 0 then 0 else M - m) * r)))
          (b := fun _ => (1 : EReal))
          (fun _ _ => le_of_lt zero_lt_one)
          (fun r hr => by
            rw [normSq_scale, eChar_normSq, EReal.mul_one]
            exact mul_le_mul (hf1 r hr) (hf1 r hr) (hf0 r hr) (le_of_lt zero_lt_one))
        rwa [sumRangeR_const, EReal.mul_one] at htri
      -- Bound `normSq (scale t 1 + scale (1 - t) (eChar M m)) ≤ ρ`!
      have hch_bd : normSq (scale t 1 + scale (1 - t) (eChar M m)) ≤ ρ := by
        rw [normSq_tilt_char_eq]
        have hsub_ge := normSq_eChar_sub_one_ge hM2 hm_pos hm_lt
        have hmd_ge : 1 ≤ min m (M - m) := by omega
        have h1_le : (4 : EReal) / ofNat (4 ^ L) ≤ normSq (eChar M m + scale (-1) 1) := by
          have hsub_eq : eChar M m + scale (-1) 1 = eChar M m - 1 := by
            apply EComplex.ext <;> (simp only [add_re, add_im, sub_re, sub_im, scale_re, scale_im, one_re, one_im]; grind)
          rw [hsub_eq]
          refine le_trans ?_ hsub_ge
          rw [h4L]
          have hM2p : (0 : EReal) < ofNat M * ofNat M := mul_pos hMpos hMpos
          have hmdR : (1 : EReal) ≤ ofNat (min m (M - m)) * ofNat (min m (M - m)) := by
            have : 1 ≤ min m (M - m) * min m (M - m) := Nat.mul_le_mul hmd_ge hmd_ge
            rw [← ofNat_one, ← ofNat_mul]; exact ofNat_le_iff.mpr this
          have hmul := mul_le_mul_of_nonneg_left hmdR (ofNat_nonneg 4)
          rw [EReal.mul_one] at hmul
          exact mul_le_mul_of_nonneg_right hmul (inv_nonneg (le_of_lt hM2p))
        have ht1t_nn : 0 ≤ t * (1 - t) := mul_nonneg ht0 h1t
        have hmul := mul_le_mul_of_nonneg_left h1_le ht1t_nn
        dsimp only [ρ]
        rw [div_eq_mul_inv] at hmul
        rw [div_eq_mul_inv]
        grind
      -- Therefore `normSq ((w)^D) ≤ ρ ^ D ≤ ρ ^ (2 * (D / 2)) = (ρ ^ (D / 2))^2`!
      have hpow_bd : normSq ((scale t 1 + scale (1 - t) (eChar M m)) ^ D) ≤ ρ ^ (D / 2) * ρ ^ (D / 2) := by
        have hnsq_pow : ∀ (k : Nat) (z : EComplex), normSq (z ^ k) = (normSq z) ^ k := by
          intro k z; induction k with
          | zero => exact normSq_one
          | succ k ihk => change normSq (z ^ k * z) = (normSq z) ^ k * normSq z; rw [normSq_mul, ihk]
        rw [hnsq_pow]
        have h1 := pow_mono_spf (normSq_nonneg _) hch_bd D
        have hρ_le1 : ρ ≤ 1 := by
          dsimp only [ρ]
          have hnn : 0 ≤ 4 * t * (1 - t) / ofNat (4 ^ L) :=
            div_nonneg (mul_nonneg (mul_nonneg (ofNat_nonneg 4) ht0) h1t) (ofNat_nonneg _)
          grind
        have h2 : ρ ^ D ≤ ρ ^ (2 * (D / 2)) := by
          have hde : D = 2 * (D / 2) + (D % 2) := by omega
          conv => lhs; rw [hde, pow_add_spf]
          have hrem : ρ ^ (D % 2) ≤ 1 := by
            have := pow_mono_spf hρ_nn hρ_le1 (D % 2); rwa [one_pow_spf] at this
          have hm := mul_le_mul_of_nonneg_left hrem (pow_nonneg_spf hρ_nn (2 * (D / 2)))
          rwa [EReal.mul_one] at hm
        rw [Nat.two_mul, pow_add_spf] at h2
        exact le_trans h1 h2
      -- Combine: `z.re ≤ M * ρ^(D/2)` via `re_sq ≤ normSq`!
      let Z := dft M f (if m = 0 then 0 else M - m) * (scale t 1 + scale (1 - t) (eChar M m)) ^ D
      have hZ_bd : normSq Z ≤ (ofNat M * ρ ^ (D / 2)) * (ofNat M * ρ ^ (D / 2)) := by
        dsimp only [Z]; rw [normSq_mul]
        have hm := mul_le_mul hdft_bd hpow_bd (normSq_nonneg _) (mul_nonneg (ofNat_nonneg M) (ofNat_nonneg M))
        grind
      have hre_le : Z.re ≤ ofNat M * ρ ^ (D / 2) := by
        have hre_sq : Z.re * Z.re ≤ normSq Z := by
          unfold normSq
          have him : 0 ≤ Z.im * Z.im := sq_nonneg Z.im
          grind
        have hsq := le_trans hre_sq hZ_bd
        have hR_nn : 0 ≤ ofNat M * ρ ^ (D / 2) := mul_nonneg (ofNat_nonneg M) (pow_nonneg_spf hρ_nn _)
        exact Classical.byContradiction fun hgt => by
          have hlt := not_le.mp hgt
          have hm1 := mul_lt_mul_of_pos_left hlt (lt_of_le_of_lt hR_nn hlt)
          have hm2 := mul_le_mul_of_nonneg_right (le_of_lt hlt) hR_nn
          grind
      have hmul := mul_le_mul_of_nonneg_left hre_le (le_of_lt (inv_pos hMpos))
      have hc := mul_inv_cancel (ne_of_lt hMpos).symm
      have hR : inv (ofNat M) * (ofNat M * ρ ^ (D / 2)) = ρ ^ (D / 2) := by grind
      rwa [hR] at hmul
    refine le_trans (sumRangeR_le hterm_le) ?_
    rw [sumRangeR_const]
    exact mul_le_mul_of_nonneg_right (ofNat_le_iff.mpr (by omega)) (pow_nonneg_spf hρ_nn _)

/-- **Universal 3-Line Biased Binomial Upper-Tail Chernoff Bound (`binom_tilt_upper_chernoff`)**:
    For ANY `1 ≤ P ≤ Q`, `0 ≤ t ≤ 1` with `1 - t ≤ ofNat (P - 1) / ofNat Q`, and ANY `D, shift : Nat`:
      `∑_{k ≤ D, Q*(k + shift) ≥ P*D} C(D, k) * (1 - t)^k * t^(D - k)`
      `  ≤ 2^(shift + 1) * (ofNat (4 * Q) / ofNat (4 * Q + 1))^(D / Q)`! -/
theorem binom_tilt_upper_chernoff {P Q : Nat} {t : EReal}
    (hP1 : 1 ≤ P) (hPQ : P ≤ Q) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hp_le : 1 - t ≤ ofNat (P - 1) / ofNat Q) (D shift : Nat) :
    sumRangeR (D + 1) (fun k =>
      if Q * (k + shift) ≥ P * D then ofNat (binomNat D k) * (1 - t) ^ k * t ^ (D - k) else 0) ≤
      (2 : EReal) ^ (shift + 1) * (ofNat (4 * Q) / ofNat (4 * Q + 1)) ^ (D / Q) := by
  let p := 1 - t
  have hp_nn : 0 ≤ p := by dsimp only [p]; grind
  have hQ_pos : (0 : EReal) < ofNat Q := ofNat_pos (by omega)
  let lam : EReal := 1 + 1 / ofNat (2 * Q)
  have hlam_pos : 0 < lam := by
    dsimp only [lam]
    have hnn : 0 ≤ 1 / ofNat (2 * Q) := div_nonneg (le_of_lt zero_lt_one) (ofNat_nonneg _)
    grind
  have hlam_ge1 : (1 : EReal) ≤ lam := by
    dsimp only [lam]
    have hnn : 0 ≤ 1 / ofNat (2 * Q) := div_nonneg (le_of_lt zero_lt_one) (ofNat_nonneg _)
    grind
  -- Step 1: Exact binomial MGF `∑_{k ≤ D} C(D, k) * (p * lam)^k * t^(D - k) = (t + p * lam)^D`!
  have hmgf : sumRangeR (D + 1) (fun k => ofNat (binomNat D k) * (p * lam) ^ k * t ^ (D - k)) =
      (t + p * lam) ^ D := by
    clear hp_le hP1 hPQ
    induction D with
    | zero =>
      rw [sumRangeR_succ, sumRangeR_zero, EReal.zero_add]
      change ofNat 1 * 1 * 1 = 1
      rw [ofNat_one, EReal.one_mul, EReal.one_mul]
    | succ D ih =>
      have hstep : (t + p * lam) ^ (D + 1) = (t + p * lam) ^ D * (t + p * lam) := rfl
      rw [hstep, ← ih, EReal.mul_add (sumRangeR (D + 1) fun k => ofNat (binomNat D k) * (p * lam) ^ k * t ^ (D - k)) t (p * lam)]
      rw [← sumRangeR_mul_right_spf (n := D + 1) (c := t), ← sumRangeR_mul_right_spf (n := D + 1) (c := p * lam)]
      let F : Nat → EReal := fun k => (p * lam) ^ k * t ^ (D + 1 - k)
      have hT1 : sumRangeR (D + 1) (fun k => ofNat (binomNat D k) * (p * lam) ^ k * t ^ (D - k) * t) =
          sumRangeR (D + 2) (fun k => if k = D + 1 then 0 else ofNat (binomNat D k) * F k) := by
        conv => rhs; rw [sumRangeR_succ]
        have hz1 : (if D + 1 = D + 1 then (0 : EReal) else ofNat (binomNat D (D + 1)) * F (D + 1)) = 0 := by simp
        rw [hz1, EReal.add_zero]
        apply sumRangeR_congr; intro k hk
        have hne : k ≠ D + 1 := by omega
        simp only [hne, ↓reduceIte]; dsimp only [F]
        have ht1' : t ^ (D + 1 - k) = t ^ (D - k) * t := by rw [show D + 1 - k = (D - k) + 1 by omega]; rfl
        rw [ht1']; grind
      have hT2 : sumRangeR (D + 1) (fun k => ofNat (binomNat D k) * (p * lam) ^ k * t ^ (D - k) * (p * lam)) =
          sumRangeR (D + 2) (fun k => if k = 0 then 0 else ofNat (binomNat D (k - 1)) * F k) := by
        conv => rhs; rw [show D + 2 = 1 + (D + 1) by omega, sumRangeR_append_spf, sumRangeR_succ, sumRangeR_zero, EReal.zero_add]
        have hz0 : (if (0 : Nat) = 0 then (0 : EReal) else ofNat (binomNat D (0 - 1)) * F 0) = 0 := rfl
        rw [hz0, EReal.zero_add]
        apply sumRangeR_congr; intro k _
        have hne : 1 + k ≠ 0 := by omega
        have hsub1 : 1 + k - 1 = k := by omega
        have hsub2 : D + 1 - (k + 1) = D - k := by omega
        simp only [hne, ↓reduceIte, hsub1]; dsimp only [F]
        rw [show 1 + k = k + 1 by omega, hsub2]
        have hp1 : (p * lam) ^ (k + 1) = (p * lam) ^ k * (p * lam) := rfl
        rw [hp1]; grind
      rw [hT1, hT2, ← sumRangeR_add]
      apply sumRangeR_congr; intro k hk
      by_cases hk0 : k = 0
      · subst hk0
        have hne : (0 : Nat) ≠ D + 1 := by omega
        simp only [hne, ↓reduceIte, EReal.add_zero, binomNat_zero_right]; dsimp only [F]; grind
      · by_cases hkD : k = D + 1
        · subst hkD
          have hne : D + 1 ≠ 0 := by omega
          simp only [hne, ↓reduceIte, EReal.zero_add, Nat.add_sub_cancel]
          have hdiag : ∀ n, binomNat n n = 1 := by
            intro n; induction n with
            | zero => rfl
            | succ j ihj =>
              change binomNat j (j + 1) + binomNat j j = 1
              rw [binomNat_zero_of_lt (by omega : j < j + 1), ihj]
          rw [hdiag D, hdiag (D + 1)]; dsimp only [F]; grind
        · simp only [hk0, hkD, ↓reduceIte]
          have hpas : binomNat (D + 1) k = binomNat D k + binomNat D (k - 1) := by
            cases k with | zero => omega | succ j => rw [Nat.add_sub_cancel]; rfl
          rw [hpas, ofNat_add]; dsimp only [F]; grind
  -- Step 2: Core 3-line exponential inequality `(t + p * lam)^Q ≤ (4*Q / (4*Q + 1)) * lam^P`!
  have hcore : (t + p * lam) ^ Q ≤ (ofNat (4 * Q) / ofNat (4 * Q + 1)) * lam ^ P := by
    have h2Q_pos : (0 : EReal) < ofNat (2 * Q) := ofNat_pos (by omega)
    have h2Q1_pos : (0 : EReal) < ofNat (2 * Q + 1) := ofNat_pos (by omega)
    have h4Q1_pos : (0 : EReal) < ofNat (4 * Q + 1) := ofNat_pos (by omega)
    -- `t + p * lam = 1 + p / (2*Q) ≤ 1 + (P - 1) / (2 * Q^2) ≤ eexp ((P - 1) / (2 * Q^2))`
    have hbase : t + p * lam ≤ eexp (ofNat (P - 1) / ofNat (2 * Q * Q)) := by
      have heq : t + p * lam = 1 + p / ofNat (2 * Q) := by
        dsimp only [p, lam]; rw [div_eq_mul_inv, div_eq_mul_inv]; grind
      have hle1 : p / ofNat (2 * Q) ≤ ofNat (P - 1) / ofNat (2 * Q * Q) := by
        have hmul := mul_le_mul_of_nonneg_right hp_le (le_of_lt (inv_pos h2Q_pos))
        have hR : ofNat (P - 1) / ofNat Q * inv (ofNat (2 * Q)) = ofNat (P - 1) / ofNat (2 * Q * Q) := by
          have h2QQ : ofNat (2 * Q * Q) = ofNat (2 * Q) * ofNat Q := by rw [← ofNat_mul]
          rw [h2QQ, div_eq_mul_inv, div_eq_mul_inv, inv_mul_rev]; grind
        rw [div_eq_mul_inv]; rwa [hR] at hmul
      rw [heq]
      exact le_trans (by grind : 1 + p / ofNat (2 * Q) ≤ 1 + ofNat (P - 1) / ofNat (2 * Q * Q))
        (one_add_le_eexp _)
    have hLHS : (t + p * lam) ^ Q ≤ eexp (ofNat (P - 1) / ofNat (2 * Q)) := by
      have htp_nn : 0 ≤ t + p * lam := by have := mul_nonneg hp_nn (le_of_lt hlam_pos); grind
      have hpow := pow_mono_spf htp_nn hbase Q
      have heexp_pow : ∀ k (x : EReal), (eexp x) ^ k = eexp (ofNat k * x) := by
        intro k x; induction k with
        | zero => rw [ofNat_zero, EReal.zero_mul, eexp_zero]; rfl
        | succ k ihk =>
          change (eexp x) ^ k * eexp x = _
          rw [ihk, ← eexp_add, show ofNat (k + 1) = ofNat k + 1 by rw [← ofNat_one, ← ofNat_add]]; grind
      rw [heexp_pow] at hpow
      have hsimp : ofNat Q * (ofNat (P - 1) / ofNat (2 * Q * Q)) = ofNat (P - 1) / ofNat (2 * Q) := by
        have h2QQ : ofNat (2 * Q * Q) = ofNat (2 * Q) * ofNat Q := by rw [← ofNat_mul]
        have hQc := mul_inv_cancel (ne_of_lt hQ_pos).symm
        rw [h2QQ, div_eq_mul_inv, div_eq_mul_inv, inv_mul_rev]; grind
      rwa [hsimp] at hpow
    -- Lower bound `lam ^ P ≥ eexp (ofNat P / ofNat (2 * Q + 1))` using `eln (1 + x) ≥ x / (1 + x)`!
    have hlam_ln : 1 / ofNat (2 * Q + 1) ≤ eln lam := by
      have hinv_pos : 0 < inv lam := inv_pos hlam_pos
      have hln_inv := eln_le_sub_one hinv_pos
      have hlam_c := mul_inv_cancel (ne_of_lt hlam_pos).symm
      have hln_neg : eln (inv lam) = -eln lam := by
        have h1 : eln (lam * inv lam) = eln lam + eln (inv lam) := eln_mul hlam_pos hinv_pos
        rw [hlam_c, eln_one] at h1; grind
      rw [hln_neg] at hln_inv
      have hsub : 1 - inv lam = 1 / ofNat (2 * Q + 1) := by
        have hlam_eq : lam = ofNat (2 * Q + 1) / ofNat (2 * Q) := by
          dsimp only [lam]
          have hadd : ofNat (2 * Q) + 1 = ofNat (2 * Q + 1) := by rw [← ofNat_one, ← ofNat_add]
          have h2Qc := mul_inv_cancel (ne_of_lt h2Q_pos).symm
          simp only [div_eq_mul_inv]; grind
        have hinv_eq : inv lam = ofNat (2 * Q) / ofNat (2 * Q + 1) := by
          have hmul : lam * (ofNat (2 * Q) / ofNat (2 * Q + 1)) = 1 := by
            rw [hlam_eq]
            have h2Qc := mul_inv_cancel (ne_of_lt h2Q_pos).symm
            have h2Q1c := mul_inv_cancel (ne_of_lt h2Q1_pos).symm
            simp only [div_eq_mul_inv]; grind
          grind
        rw [hinv_eq]
        have hadd : ofNat (2 * Q) + 1 = ofNat (2 * Q + 1) := by rw [← ofNat_one, ← ofNat_add]
        have h2Q1c := mul_inv_cancel (ne_of_lt h2Q1_pos).symm
        simp only [div_eq_mul_inv]; grind
      grind
    have hRHS_exp : eexp (ofNat P / ofNat (2 * Q + 1)) ≤ lam ^ P := by
      have h1 : lam ^ P = eexp (ofNat P * eln lam) := by
        have hln := eln_pow hlam_pos P
        have hpos := pow_pos_spf hlam_pos P
        rw [← hln, eexp_eln hpos]
      rw [h1]
      apply eexp_mono
      have hm := mul_le_mul_of_nonneg_left hlam_ln (ofNat_nonneg P)
      have hL' : ofNat P * (1 / ofNat (2 * Q + 1)) = ofNat P / ofNat (2 * Q + 1) := by
        rw [div_eq_mul_inv, div_eq_mul_inv]; grind
      rwa [hL'] at hm
    -- Difference of exponents: `P / (2*Q + 1) - (P - 1) / (2*Q) ≥ 1 / (4*Q)`!
    have hexp_gap : ofNat (P - 1) / ofNat (2 * Q) + 1 / ofNat (4 * Q) ≤ ofNat P / ofNat (2 * Q + 1) := by
      have h4Q_pos : (0 : EReal) < ofNat (4 * Q) := ofNat_pos (by omega)
      have hmul_nat : (2 * (P - 1) + 1) * (2 * Q + 1) ≤ 4 * Q * P := by
        have h1 : 2 * (P - 1) + 1 = 2 * P - 1 := by omega
        rw [h1]
        have h2 : (2 * P - 1) * (2 * Q + 1) + 1 * (2 * Q + 1) = (2 * P) * (2 * Q + 1) := by
          rw [← Nat.add_mul, show 2 * P - 1 + 1 = 2 * P by omega]
        have h3 : (2 * P) * (2 * Q + 1) = 4 * Q * P + 2 * P := by grind
        omega
      have hR := ofNat_le_iff.mpr hmul_nat
      have h4Qc := mul_inv_cancel (ne_of_lt h4Q_pos).symm
      have h2Q1c := mul_inv_cancel (ne_of_lt h2Q1_pos).symm
      have h4Q2Q : ofNat (4 * Q) = 2 * ofNat (2 * Q) := by
        have : 4 * Q = 2 * (2 * Q) := by omega
        rw [this, ofNat_mul]; rfl
      have h2Qc := mul_inv_cancel (ne_of_lt h2Q_pos).symm
      have hmul := mul_le_mul_of_nonneg_right hR (le_of_lt (mul_pos (inv_pos h4Q_pos) (inv_pos h2Q1_pos)))
      rw [ofNat_mul, ofNat_add, ofNat_mul, ofNat_one, ofNat_mul (4 * Q) P] at hmul
      simp only [div_eq_mul_inv] at hmul ⊢
      have h2e : ofNat 2 = (2 : EReal) := rfl
      rw [h2e] at hmul
      have hinv2Q : inv (ofNat (2 * Q)) = 2 * inv (ofNat (4 * Q)) := by
        rw [h4Q2Q, inv_mul_rev]
        have hc2 := mul_inv_cancel (ne_of_lt (ofNat_pos (by decide : 0 < 2))).symm
        grind
      have hL_eq : (2 * ofNat (P - 1) + 1) * ofNat (2 * Q + 1) * (inv (ofNat (4 * Q)) * inv (ofNat (2 * Q + 1))) =
          ofNat (P - 1) * (2 * inv (ofNat (4 * Q))) + 1 * inv (ofNat (4 * Q)) := by grind
      have hR_eq : ofNat (4 * Q) * ofNat P * (inv (ofNat (4 * Q)) * inv (ofNat (2 * Q + 1))) =
          ofNat P * inv (ofNat (2 * Q + 1)) := by grind
      rw [hL_eq, hR_eq] at hmul
      rw [hinv2Q]; exact hmul
    -- And `eexp (-1 / (4*Q)) ≤ inv (1 + 1 / (4*Q)) = 4*Q / (4*Q + 1)`!
    have hgap_eexp : eexp (-(1 / ofNat (4 * Q))) ≤ ofNat (4 * Q) / ofNat (4 * Q + 1) := by
      have h4Q_pos : (0 : EReal) < ofNat (4 * Q) := ofNat_pos (by omega)
      have h1 := eexp_neg_le_inv_one_add (div_nonneg (le_of_lt zero_lt_one) (ofNat_nonneg (4 * Q)))
      have heq : inv (1 + 1 / ofNat (4 * Q)) = ofNat (4 * Q) / ofNat (4 * Q + 1) := by
        have hadd : ofNat (4 * Q) + 1 = ofNat (4 * Q + 1) := by rw [← ofNat_one, ← ofNat_add]
        have h4Qc := mul_inv_cancel (ne_of_lt h4Q_pos).symm
        have h4Q1c := mul_inv_cancel (ne_of_lt h4Q1_pos).symm
        have hmul : (1 + 1 / ofNat (4 * Q)) * (ofNat (4 * Q) / ofNat (4 * Q + 1)) = 1 := by
          simp only [div_eq_mul_inv]; grind
        have hpos1 : (0 : EReal) < 1 + 1 / ofNat (4 * Q) := by
          have := div_nonneg (le_of_lt zero_lt_one) (ofNat_nonneg (4 * Q)); grind
        have hc1 := mul_inv_cancel (ne_of_lt hpos1).symm
        have h2' := congrArg (inv (1 + 1 / ofNat (4 * Q)) * ·) hmul
        rw [← EReal.mul_assoc, EReal.mul_comm (inv _), hc1, EReal.one_mul, EReal.mul_one] at h2'
        exact h2'.symm
      rwa [heq] at h1
    have hchain := eexp_mono hexp_gap
    rw [eexp_add] at hchain
    have hmul := mul_le_mul_of_nonneg_left hchain (le_of_lt (eexp_pos (-(1 / ofNat (4 * Q)))))
    have hcan : eexp (-(1 / ofNat (4 * Q))) * (eexp (ofNat (P - 1) / ofNat (2 * Q)) * eexp (1 / ofNat (4 * Q))) =
        eexp (ofNat (P - 1) / ofNat (2 * Q)) := by
      have h1 : eexp (-(1 / ofNat (4 * Q))) * eexp (1 / ofNat (4 * Q)) = 1 := by
        rw [← eexp_add, show -(1 / ofNat (4 * Q)) + 1 / ofNat (4 * Q) = 0 by grind, eexp_zero]
      grind
    rw [hcan] at hmul
    exact le_trans hLHS (le_trans hmul (mul_le_mul hgap_eexp hRHS_exp (le_of_lt (eexp_pos _))
      (div_nonneg (ofNat_nonneg _) (ofNat_nonneg _))))
  -- Step 3: Markov inequality raised to power `Q`!
  -- Wait: `lam ^ (P * D) * LHS^?` -> simpler! For each `k` with `Q * (k + shift) ≥ P * D`:
  -- `lam ^ (Q * k) * lam ^ (Q * shift) ≥ lam ^ (P * D) ≥ lam ^ (P * (Q * (D / Q)))`!
  -- Actually `lam ^ (D / Q * P) ≤ lam ^ (k + shift)`? Careful with fractional powers:
  -- We have `((t + p * lam) ^ D) ^ Q = ((t + p * lam) ^ Q) ^ D`!
  -- Instead, compare `lam ^ (P * (D / Q))` directly with `lam ^ (k + shift)`!
  -- Since `Q * (k + shift) ≥ P * D ≥ P * (Q * (D / Q)) = Q * (P * (D / Q))`, we get **`k + shift ≥ P * (D / Q)` IN `Nat`!!**
  -- OH! ZERO FRACTIONAL POWERS NEEDED AT ALL!!
  have hlamQ : lam ^ Q ≤ 2 := by
    have h1 : lam ≤ eexp (1 / ofNat (2 * Q)) := one_add_le_eexp _
    have hpow := pow_mono_spf (le_of_lt hlam_pos) h1 Q
    have heexp_pow : ∀ k (x : EReal), (eexp x) ^ k = eexp (ofNat k * x) := by
      intro k x; induction k with
      | zero => rw [ofNat_zero, EReal.zero_mul, eexp_zero]; rfl
      | succ k ihk =>
        change (eexp x) ^ k * eexp x = _
        rw [ihk, ← eexp_add, show ofNat (k + 1) = ofNat k + 1 by rw [← ofNat_one, ← ofNat_add]]; grind
    rw [heexp_pow] at hpow
    have h2Q_pos : (0 : EReal) < ofNat (2 * Q) := ofNat_pos (by omega)
    have hsimp : ofNat Q * (1 / ofNat (2 * Q)) = (1 : EReal) / 2 := by
      have h2Q : ofNat (2 * Q) = 2 * ofNat Q := by rw [ofNat_mul]; rfl
      have hQc := mul_inv_cancel (ne_of_lt hQ_pos).symm
      rw [h2Q, div_eq_mul_inv, div_eq_mul_inv, inv_mul_rev]; grind
    rw [hsimp] at hpow
    have hehalf : eexp ((1 : EReal) / 2) ≤ 2 := by
      have h2p : (0 : EReal) < 2 := ofNat_pos (by decide : 0 < 2)
      have h2c := mul_inv_cancel (ne_of_lt h2p).symm
      have hhalf_lt1 : (1 : EReal) / 2 < 1 := by
        have h1 : (1 : EReal) * inv 2 < 2 * inv 2 := mul_lt_mul_of_pos_right (ofNat_lt_iff.mpr (by decide : 1 < 2)) (inv_pos h2p)
        rw [div_eq_mul_inv]; rwa [h2c] at h1
      have h1' := eexp_le_inv_one_sub hhalf_lt1
      have hinv2 : inv (1 - (1 : EReal) / 2) = 2 := by
        have hsub : 1 - (1 : EReal) / 2 = inv 2 := by rw [div_eq_mul_inv]; grind
        have hmul : (1 - (1 : EReal) / 2) * 2 = 1 := by rw [hsub, EReal.mul_comm, h2c]
        have hne : (1 - (1 : EReal) / 2) ≠ 0 := by grind
        have hc := mul_inv_cancel hne
        grind
      rwa [hinv2] at h1'
    exact le_trans hpow hehalf
  have hlam_le2 : lam ≤ 2 := by
    have h1 : lam ^ 1 ≤ lam ^ Q := by
      have hsub : Q = 1 + (Q - 1) := by omega
      conv => rhs; rw [hsub, pow_add_spf]
      have hge1 : (1 : EReal) ≤ lam ^ (Q - 1) := by
        have := pow_mono_spf (le_of_lt zero_lt_one) hlam_ge1 (Q - 1); rwa [one_pow_spf] at this
      have hm := mul_le_mul_of_nonneg_left hge1 (pow_nonneg_spf (le_of_lt hlam_pos) 1)
      rwa [EReal.mul_one] at hm
    have h1eq : lam ^ 1 = lam := by change (1 : EReal) * lam = lam; exact EReal.one_mul lam
    rw [h1eq] at h1
    exact le_trans h1 hlamQ
  -- Now Markov with `lam ^ k`!
  let m := D / Q
  have hmarkov : lam ^ (P * m) *
      sumRangeR (D + 1) (fun k =>
        if Q * (k + shift) ≥ P * D then ofNat (binomNat D k) * p ^ k * t ^ (D - k) else 0) ≤
      lam ^ shift * (t + p * lam) ^ D := by
    rw [← sumRangeR_mul_left, ← hmgf, ← sumRangeR_mul_left]
    apply sumRangeR_le; intro k _
    split
    · rename_i hge
      have hks : P * m ≤ k + shift := by
        have hQm : Q * m ≤ D := Nat.mul_div_le D Q
        have h1 : Q * (P * m) = P * (Q * m) := by ac_rfl
        have h2 : P * (Q * m) ≤ P * D := Nat.mul_le_mul_left P hQm
        have h3 : Q * (P * m) ≤ Q * (k + shift) := Nat.le_trans (by rw [h1]; exact h2) hge
        exact Nat.le_of_mul_le_mul_left h3 (by omega : 0 < Q)
      have hlam_le : lam ^ (P * m) ≤ lam ^ (k + shift) := by
        have hsub : k + shift = P * m + (k + shift - P * m) := by omega
        conv => rhs; rw [hsub, pow_add_spf]
        have hge1 : (1 : EReal) ≤ lam ^ (k + shift - P * m) := by
          have := pow_mono_spf (le_of_lt zero_lt_one) hlam_ge1 (k + shift - P * m); rwa [one_pow_spf] at this
        have hm := mul_le_mul_of_nonneg_left hge1 (pow_nonneg_spf (le_of_lt hlam_pos) (P * m))
        rwa [EReal.mul_one] at hm
      have hterm_nn : 0 ≤ ofNat (binomNat D k) * p ^ k * t ^ (D - k) :=
        mul_nonneg (mul_nonneg (ofNat_nonneg _) (pow_nonneg_spf hp_nn k)) (pow_nonneg_spf ht0 (D - k))
      have hm := mul_le_mul_of_nonneg_right hlam_le hterm_nn
      rw [pow_add_spf] at hm
      rw [mul_pow_spf]
      grind
    · rw [EReal.mul_zero]
      exact mul_nonneg (pow_nonneg_spf (le_of_lt hlam_pos) shift)
        (mul_nonneg (mul_nonneg (ofNat_nonneg _) (pow_nonneg_spf (mul_nonneg hp_nn (le_of_lt hlam_pos)) k)) (pow_nonneg_spf ht0 (D - k)))
  -- Combine `(t + p * lam) ^ D = ((t + p * lam) ^ Q)^m * (t + p * lam)^(D % Q)` with `hcore` and `lam^Q ≤ 2`!
  have hD_eq : D = Q * m + D % Q := (Nat.div_add_mod D Q).symm
  have hbase_nn : 0 ≤ t + p * lam := by have := mul_nonneg hp_nn (le_of_lt hlam_pos); grind
  have hbase_le_lam : t + p * lam ≤ lam := by
    have h1 : t * 1 ≤ t * lam := mul_le_mul_of_nonneg_left hlam_ge1 ht0
    rw [EReal.mul_one] at h1
    dsimp only [p]; grind
  have hrem_le2 : (t + p * lam) ^ (D % Q) ≤ 2 := by
    have hr_lt : D % Q < Q := Nat.mod_lt D (by omega)
    have h1 : (t + p * lam) ^ (D % Q) ≤ lam ^ (D % Q) := pow_mono_spf hbase_nn hbase_le_lam (D % Q)
    have h2 : lam ^ (D % Q) ≤ lam ^ Q := by
      have hsub : Q = D % Q + (Q - D % Q) := by omega
      conv => rhs; rw [hsub, pow_add_spf]
      have hge1 : (1 : EReal) ≤ lam ^ (Q - D % Q) := by
        have := pow_mono_spf (le_of_lt zero_lt_one) hlam_ge1 (Q - D % Q); rwa [one_pow_spf] at this
      have hm := mul_le_mul_of_nonneg_left hge1 (pow_nonneg_spf (le_of_lt hlam_pos) (D % Q))
      rwa [EReal.mul_one] at hm
    exact le_trans h1 (le_trans h2 hlamQ)
  have hpow_core : (t + p * lam) ^ (Q * m) ≤ (ofNat (4 * Q) / ofNat (4 * Q + 1)) ^ m * lam ^ (P * m) := by
    rw [pow_mul_spf, pow_mul_spf, ← mul_pow_spf]
    exact pow_mono_spf (pow_nonneg_spf hbase_nn Q) hcore m
  have hRHS_bd : lam ^ shift * (t + p * lam) ^ D ≤
      lam ^ (P * m) * ((2 : EReal) ^ (shift + 1) * (ofNat (4 * Q) / ofNat (4 * Q + 1)) ^ m) := by
    have hDpow : (t + p * lam) ^ D = (t + p * lam) ^ (Q * m) * (t + p * lam) ^ (D % Q) := by
      conv => lhs; rw [hD_eq, pow_add_spf]
    rw [hDpow]
    have hlam_sh : lam ^ shift ≤ (2 : EReal) ^ shift := pow_mono_spf (le_of_lt hlam_pos) hlam_le2 shift
    have h1 := mul_le_mul hpow_core hrem_le2 (pow_nonneg_spf hbase_nn (D % Q))
      (mul_nonneg (pow_nonneg_spf (div_nonneg (ofNat_nonneg _) (ofNat_nonneg _)) m) (pow_nonneg_spf (le_of_lt hlam_pos) _))
    have h2 := mul_le_mul hlam_sh h1 (mul_nonneg (pow_nonneg_spf hbase_nn _) (pow_nonneg_spf hbase_nn _))
      (pow_nonneg_spf (ofNat_nonneg 2) shift)
    have h2s : (2 : EReal) ^ (shift + 1) = (2 : EReal) ^ shift * 2 := rfl
    rw [h2s]
    have hR : (2 : EReal) ^ shift * ((ofNat (4 * Q) / ofNat (4 * Q + 1)) ^ m * lam ^ (P * m) * 2) =
        lam ^ (P * m) * ((2 : EReal) ^ shift * 2 * (ofNat (4 * Q) / ofNat (4 * Q + 1)) ^ m) := by grind
    rwa [hR] at h2
  have hcomb := le_trans hmarkov hRHS_bd
  have hlamPm_pos : 0 < lam ^ (P * m) := pow_pos_spf hlam_pos (P * m)
  have hmul := mul_le_mul_of_nonneg_left hcomb (le_of_lt (inv_pos hlamPm_pos))
  have hc := mul_inv_cancel (ne_of_lt hlamPm_pos).symm
  have hL : inv (lam ^ (P * m)) * (lam ^ (P * m) *
      sumRangeR (D + 1) (fun k =>
        if Q * (k + shift) ≥ P * D then ofNat (binomNat D k) * p ^ k * t ^ (D - k) else 0)) =
      sumRangeR (D + 1) (fun k =>
        if Q * (k + shift) ≥ P * D then ofNat (binomNat D k) * p ^ k * t ^ (D - k) else 0) := by
    rw [← EReal.mul_assoc, EReal.mul_comm (inv _), hc, EReal.one_mul]
  have hR : inv (lam ^ (P * m)) * (lam ^ (P * m) *
      ((2 : EReal) ^ (shift + 1) * (ofNat (4 * Q) / ofNat (4 * Q + 1)) ^ m)) =
      (2 : EReal) ^ (shift + 1) * (ofNat (4 * Q) / ofNat (4 * Q + 1)) ^ m := by
    rw [← EReal.mul_assoc, EReal.mul_comm (inv _), hc, EReal.one_mul]
  rwa [hL, hR] at hmul

/-- Universal rational geometric MGF bound for `Geom(1 - t)` with `1 / K ≤ 1 - t` (`K ≥ 2`):
    at `z = 1 + 1 / (2 * K)`, `∑_{j < R} (1 - t) * t^j * z^(j + 1) ≤ 3`! -/
theorem geom_tilt_mgf_le_three {K : Nat} {t : EReal} (hK : 2 ≤ K)
    (ht0 : 0 ≤ t) (hp_ge : 1 / ofNat K ≤ 1 - t) (R : Nat) :
    let z : EReal := 1 + 1 / ofNat (2 * K)
    sumRangeR R (fun j => (1 - t) * t ^ j * z ^ (j + 1)) ≤ 3 := by
  dsimp only
  let z : EReal := 1 + 1 / ofNat (2 * K)
  have hK_pos : (0 : EReal) < ofNat K := ofNat_pos (by omega)
  have h2K_pos : (0 : EReal) < ofNat (2 * K) := ofNat_pos (by omega)
  have hz_pos : 0 < z := by
    dsimp only [z]
    have := div_nonneg (le_of_lt zero_lt_one) (ofNat_nonneg (2 * K)); grind
  have hz_le : z ≤ ofNat 5 / ofNat 4 := by
    dsimp only [z]
    have h4le : ofNat 4 ≤ ofNat (2 * K) := ofNat_le_iff.mpr (by omega)
    have h4p : (0 : EReal) < ofNat 4 := ofNat_pos (by decide : 0 < 4)
    have hinv : 1 / ofNat (2 * K) ≤ 1 / ofNat 4 := by
      rw [div_eq_mul_inv, div_eq_mul_inv, EReal.one_mul, EReal.one_mul]
      exact inv_le_inv h4p h4le
    have h54 : (1 : EReal) + 1 / ofNat 4 = ofNat 5 / ofNat 4 := by
      have h4c := mul_inv_cancel (ne_of_lt h4p).symm
      have h5 : (ofNat 5 : EReal) = ofNat 4 + 1 := by rw [← ofNat_one, ← ofNat_add]
      rw [h5, div_eq_mul_inv, div_eq_mul_inv]; grind
    grind
  have h1tz_ge : (1 - t) / 2 ≤ 1 - t * z := by
    have h2K2 : (1 : EReal) / ofNat (2 * K) = (1 / ofNat K) / 2 := by
      have h2K : ofNat (2 * K) = 2 * ofNat K := by rw [ofNat_mul]; rfl
      rw [h2K, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, inv_mul_rev]; grind
    have htle1 : t ≤ 1 := by
      have hkp : 0 ≤ 1 / ofNat K := div_nonneg (le_of_lt zero_lt_one) (ofNat_nonneg K)
      grind
    have ht_z_sub : 1 - t * z = (1 - t) - t * (1 / ofNat (2 * K)) := by dsimp only [z]; grind
    have htle : t * (1 / ofNat (2 * K)) ≤ 1 / ofNat (2 * K) := by
      have hm := mul_le_mul_of_nonneg_right htle1 (div_nonneg (le_of_lt zero_lt_one) (ofNat_nonneg (2 * K)))
      rwa [EReal.one_mul] at hm
    have h2 : (1 : EReal) / ofNat (2 * K) ≤ (1 - t) / 2 := by
      rw [h2K2, div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right hp_ge (inv_nonneg (ofNat_nonneg 2))
    have hhalf : (1 - t) - (1 - t) / 2 = (1 - t) / 2 := by
      have h2c : (2 : EReal) * inv 2 = 1 := mul_inv_cancel (ne_of_lt (ofNat_pos (by decide : 0 < 2))).symm
      rw [div_eq_mul_inv]; grind
    grind
  have htz_nn : 0 ≤ t * z := mul_nonneg ht0 (le_of_lt hz_pos)
  have h1t_pos : 0 < 1 - t := lt_of_lt_of_le (div_pos zero_lt_one hK_pos) hp_ge
  have h1tz_pos : 0 < 1 - t * z := lt_of_lt_of_le (div_pos h1t_pos (ofNat_pos (by decide : 0 < 2))) h1tz_ge
  have hrew : sumRangeR R (fun j => (1 - t) * t ^ j * z ^ (j + 1)) =
      ((1 - t) * z) * sumRangeR R (fun j => (t * z) ^ j) := by
    rw [← sumRangeR_mul_left]
    apply sumRangeR_congr; intro j _
    have hz1 : z ^ (j + 1) = z ^ j * z := rfl
    rw [hz1, mul_pow_spf]; grind
  rw [hrew]
  have hgeom : (1 - t * z) * sumRangeR R (fun j => (t * z) ^ j) ≤ 1 := by
    rw [sumRangeR_geom_tilt_eq (t * z) R]
    have hnn : 0 ≤ (t * z) ^ R := pow_nonneg_spf htz_nn R
    grind
  have hsum_le : sumRangeR R (fun j => (t * z) ^ j) ≤ 2 / (1 - t) := by
    have hmul := mul_le_mul_of_nonneg_left hgeom (le_of_lt (inv_pos h1tz_pos))
    have hc := mul_inv_cancel (ne_of_lt h1tz_pos).symm
    have hL : inv (1 - t * z) * ((1 - t * z) * sumRangeR R (fun j => (t * z) ^ j)) =
        sumRangeR R (fun j => (t * z) ^ j) := by
      rw [← EReal.mul_assoc, EReal.mul_comm (inv _), hc, EReal.one_mul]
    rw [hL, EReal.mul_one] at hmul
    have hinv : inv (1 - t * z) ≤ inv ((1 - t) / 2) :=
      inv_le_inv (div_pos h1t_pos (ofNat_pos (by decide : 0 < 2))) h1tz_ge
    have heq : inv ((1 - t) / 2) = 2 / (1 - t) := by
      have hc1t := mul_inv_cancel (ne_of_lt h1t_pos).symm
      have hc2 : (2 : EReal) * inv 2 = 1 := mul_inv_cancel (ne_of_lt (ofNat_pos (by decide : 0 < 2))).symm
      have hne : (1 - t) / 2 ≠ 0 := (ne_of_lt (div_pos h1t_pos (ofNat_pos (by decide : 0 < 2)))).symm
      have hcd := mul_inv_cancel hne
      have h1 : ((1 - t) / 2) * (2 / (1 - t)) = 1 := by simp only [div_eq_mul_inv]; grind
      have h2' : inv ((1 - t) / 2) * (((1 - t) / 2) * (2 / (1 - t))) = inv ((1 - t) / 2) * 1 := congrArg _ h1
      rw [← EReal.mul_assoc, EReal.mul_comm (inv _), hcd, EReal.one_mul, EReal.mul_one] at h2'
      exact h2'.symm
    exact le_trans hmul (by rwa [heq] at hinv)
  have hprod := mul_le_mul_of_nonneg_left hsum_le (mul_nonneg (le_of_lt h1t_pos) (le_of_lt hz_pos))
  have hc1t := mul_inv_cancel (ne_of_lt h1t_pos).symm
  have hR : (1 - t) * z * (2 / (1 - t)) = 2 * z := by rw [div_eq_mul_inv]; grind
  rw [hR] at hprod
  have h2z : 2 * z ≤ 3 := by
    have hm := mul_le_mul_of_nonneg_left hz_le (ofNat_nonneg 2)
    have hle : (2 : EReal) * (ofNat 5 / ofNat 4) ≤ 3 := by
      have h4p : (0 : EReal) < ofNat 4 := ofNat_pos (by decide : 0 < 4)
      have h4c := mul_inv_cancel (ne_of_lt h4p).symm
      have h25 : (2 : EReal) * ofNat 5 = ofNat 10 := by change ofNat 2 * ofNat 5 = ofNat 10; rw [← ofNat_mul]
      have h34 : (3 : EReal) * ofNat 4 = ofNat 12 := by change ofNat 3 * ofNat 4 = ofNat 12; rw [← ofNat_mul]
      have hcmp : (ofNat 10 : EReal) ≤ ofNat 12 := ofNat_le_iff.mpr (by decide)
      have hm2 := mul_le_mul_of_nonneg_right hcmp (le_of_lt (inv_pos h4p))
      rw [← h25, ← h34] at hm2
      rw [div_eq_mul_inv]; grind
    exact le_trans hm hle
  exact le_trans hprod h2z

/-- Quadratic binomial lower bound: `(1 + x) ^ n ≥ 1 + n * x + (n * (n - 1) / 2) * x^2` for `x ≥ 0`. -/
theorem one_add_pow_ge_quad {x : EReal} (hx : 0 ≤ x) (n : Nat) :
    1 + ofNat n * x + ofNat (n * (n - 1) / 2) * (x * x) ≤ (1 + x) ^ n := by
  induction n with
  | zero =>
    simp only [Nat.zero_mul, Nat.zero_div, ofNat_zero, EReal.zero_mul, EReal.add_zero]
    exact le_refl 1
  | succ n ih =>
    have hstep : (1 + x) ^ (n + 1) = (1 + x) ^ n * (1 + x) := rfl
    rw [hstep]
    have h1 := mul_le_mul_of_nonneg_right ih (by grind : 0 ≤ 1 + x)
    refine le_trans ?_ h1
    have hsucc : ofNat (n + 1) = ofNat n + 1 := by rw [← ofNat_one, ← ofNat_add]
    have htri : (n + 1) * n / 2 = n * (n - 1) / 2 + n := by
      cases n with
      | zero => decide
      | succ m =>
        have h1' : (m + 1 + 1) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by grind
        rw [h1', Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
        have : (m + 1) * (m + 1 - 1) = (m + 1) * m := by congr 1
        rw [this]
    have htri_sub : (n + 1) * (n + 1 - 1) / 2 = n * (n - 1) / 2 + n := by
      rw [Nat.add_sub_cancel]; exact htri
    rw [hsucc, htri_sub, ofNat_add]
    have hcub : 0 ≤ ofNat (n * (n - 1) / 2) * (x * x) * x :=
      mul_nonneg (mul_nonneg (ofNat_nonneg _) (mul_nonneg hx hx)) hx
    grind

/-- Universal zero-log lower bound `(1 + 1 / (2 * K)) ^ (6 * K) ≥ 6` for ALL `K ≥ 2`! -/
theorem pow_one_add_inv_2K_ge_six {K : Nat} (hK : 2 ≤ K) :
    (6 : EReal) ≤ (1 + 1 / ofNat (2 * K)) ^ (6 * K) := by
  have h2K_pos : (0 : EReal) < ofNat (2 * K) := ofNat_pos (by omega)
  have hx_nn : (0 : EReal) ≤ 1 / ofNat (2 * K) := div_nonneg (le_of_lt zero_lt_one) (ofNat_nonneg _)
  have hq := one_add_pow_ge_quad hx_nn (6 * K)
  refine le_trans ?_ hq
  have hlin : ofNat (6 * K) * (1 / ofNat (2 * K)) = 3 := by
    have h6K : ofNat (6 * K) = 3 * ofNat (2 * K) := by
      rw [show 6 * K = 3 * (2 * K) by omega, ofNat_mul]; rfl
    have hc := mul_inv_cancel (ne_of_lt h2K_pos).symm
    rw [h6K, div_eq_mul_inv]; grind
  have hquad : (2 : EReal) ≤ ofNat (6 * K * (6 * K - 1) / 2) * ((1 / ofNat (2 * K)) * (1 / ofNat (2 * K))) := by
    have hnat : 2 * (2 * K * (2 * K)) ≤ 6 * K * (6 * K - 1) / 2 := by
      have h1 : 6 * K * (6 * K - 1) = 2 * (3 * K * (6 * K - 1)) := by grind
      rw [h1, Nat.mul_div_right _ (by decide : 0 < 2)]
      have h2 : 8 * K * K ≤ 3 * K * (6 * K - 1) := by
        have h3 : 8 * K ≤ 3 * (6 * K - 1) := by omega
        have hm := Nat.mul_le_mul_left K h3
        have hL : K * (8 * K) = 8 * K * K := by ac_rfl
        have hR : K * (3 * (6 * K - 1)) = 3 * K * (6 * K - 1) := by ac_rfl
        rwa [hL, hR] at hm
      have hL2 : 2 * (2 * K * (2 * K)) = 8 * K * K := by ac_rfl
      omega
    have hR := ofNat_le_iff.mpr hnat
    have h4K2_pos : (0 : EReal) < ofNat (2 * K) * ofNat (2 * K) := mul_pos h2K_pos h2K_pos
    have h4K2_c := mul_inv_cancel (ne_of_lt h4K2_pos).symm
    have hm := mul_le_mul_of_nonneg_right hR (le_of_lt (inv_pos h4K2_pos))
    rw [ofNat_mul, ofNat_mul (2 * K) (2 * K), inv_mul_rev] at hm
    simp only [div_eq_mul_inv]
    have h2e : ofNat 2 = (2 : EReal) := rfl
    rw [h2e] at hm
    have h2Kc := mul_inv_cancel (ne_of_lt h2K_pos).symm
    grind
  rw [hlin]; grind

/-- Universal pure-`Nat` strict-gap lemma:
    for ANY `a < b` with `3 ^ (b - a) < 2 ^ b`, there exist `P, Q : Nat` with
    `1 ≤ P`, `P < Q`, `3 ^ P < 2 ^ Q`, and `ofNat (b - a) / ofNat b ≤ ofNat (P - 1) / ofNat Q`! -/
theorem exists_strict_gap_of_pow3_lt_pow2 {a b : Nat} (ha : 1 ≤ a) (hab : a < b)
    (h32 : 3 ^ (b - a) < 2 ^ b) :
    ∃ P Q : Nat, 1 ≤ P ∧ P < Q ∧ 3 ^ P < 2 ^ Q ∧
      ofNat (b - a) / ofNat b ≤ ofNat (P - 1) / ofNat Q := by
  let p := b - a
  let s := 3 * 3 ^ p
  have hs_pos : 1 ≤ s := by dsimp only [s]; have := pow3_pos_spf p; omega
  have h1 : 3 ^ p + 1 ≤ 2 ^ b := h32
  -- By binomial lower bound: `(x + 1)^s ≥ x^s + s * x^(s - 1)` for `s ≥ 1`!
  have hbern : ∀ n x : Nat, 1 ≤ n → x ^ n + n * x ^ (n - 1) ≤ (x + 1) ^ n := by
    intro n x hn
    induction n with
    | zero => omega
    | succ n ih =>
      cases n with
      | zero => simp
      | succ m =>
        have ihm := ih (by omega)
        have hstep : (x + 1) ^ (m + 2) = (x + 1) ^ (m + 1) * (x + 1) := Nat.pow_succ _ _
        rw [hstep]
        have hmul := Nat.mul_le_mul_right (x + 1) ihm
        have hpow1 : x ^ (m + 2) = x ^ (m + 1) * x := Nat.pow_succ _ _
        have hpow2 : x ^ (m + 1) = x ^ m * x := Nat.pow_succ _ _
        have hsub : m + 1 - 1 = m := by omega
        have hsub2 : m + 2 - 1 = m + 1 := by omega
        rw [hsub] at hmul; rw [hsub2]
        have hexp : (x ^ (m + 1) + (m + 1) * x ^ m) * (x + 1) =
            x ^ (m + 1) * x + (m + 1) * (x ^ m * x) + x ^ (m + 1) + (m + 1) * x ^ m := by grind
        rw [hexp, ← hpow1, ← hpow2] at hmul
        have hL : x ^ (m + 2) + (m + 2) * x ^ (m + 1) =
            x ^ (m + 2) + (m + 1) * x ^ (m + 1) + x ^ (m + 1) := by grind
        have hge : x ^ (m + 2) + (m + 1) * x ^ (m + 1) + x ^ (m + 1) ≤
            x ^ (m + 2) + (m + 1) * x ^ (m + 1) + x ^ (m + 1) + (m + 1) * x ^ m :=
          Nat.le_add_right _ _
        rw [hL]; exact Nat.le_trans hge hmul
  have hpow_ge : 3 ^ (s * p + 1) < 2 ^ (s * b) := by
    have hb := hbern s (3 ^ p) hs_pos
    have hpow_le : (3 ^ p + 1) ^ s ≤ (2 ^ b) ^ s := Nat.pow_le_pow_left h1 s
    have hcomb := Nat.le_trans hb hpow_le
    rw [← Nat.pow_mul 3 p s, ← Nat.pow_mul 2 b s, Nat.mul_comm p s, Nat.mul_comm b s] at hcomb
    have hsp1 : 3 ^ (s * p + 1) = 3 * 3 ^ (s * p) := by rw [Nat.pow_succ, Nat.mul_comm]
    have hterm : 3 * 3 ^ (s * p) = s * (3 ^ p) ^ (s - 1) := by
      have hs_eq : s * p = p * (s - 1) + p := by
        have : s = (s - 1) + 1 := by omega
        conv => lhs; rw [this, Nat.add_mul, Nat.one_mul, Nat.mul_comm]
      rw [hs_eq, Nat.pow_add, Nat.pow_mul]
      dsimp only [s]; ac_rfl
    have hpos : 0 < 3 ^ (s * p) := pow3_pos_spf (s * p)
    rw [hsp1]; omega
  refine ⟨s * p + 1, s * b, by omega, ?_, hpow_ge, ?_⟩
  · have hs3 : 3 ≤ s := by dsimp only [s]; have := pow3_pos_spf p; omega
    have hsa : 3 ≤ s * a := Nat.le_trans hs3 (Nat.le_mul_of_pos_right s ha)
    have hsum : s * p + s * a = s * b := by rw [← Nat.mul_add]; congr 1; omega
    omega
  · rw [Nat.add_sub_cancel]
    have hsR_pos : (0 : EReal) < ofNat s := ofNat_pos hs_pos
    have hsc := mul_inv_cancel (ne_of_lt hsR_pos).symm
    have hL : ofNat (s * p) / ofNat (s * b) = ofNat p / ofNat b := by
      rw [ofNat_mul s p, ofNat_mul s b, div_eq_mul_inv, div_eq_mul_inv, inv_mul_rev]; grind
    rw [hL]; exact le_refl _

end SuperpolyTilted
end CollatzMoonshot

