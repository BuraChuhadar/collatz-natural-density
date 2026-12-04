import CollatzMoonshot.Basic
import CollatzMoonshot.DensityZero
import CollatzMoonshot.ElemLog
import CollatzMoonshot.ElemReal
import CollatzMoonshot.KrasikovLagarias
import CollatzMoonshot.SyracuseEntropyCore
import CollatzMoonshot.SyracuseEntropyVanishing

/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

Module: CollatzMoonshot.SubpolyDensityAndPhaseTransition
Pure core Lean 4 (zero Mathlib, zero sorry, zero native_decide, zero custom axioms).

Three major unconditional strengthenings built on top of our original entropy/Minkowski engine:

1. **Quantitative Polynomial Power-Law Decay of the 3-adic Syracuse Shannon Entropy Deficit
   & Total Variation Shell Mixing** (`syrKL_avg_poly_decay_unconditional`,
   `syrDelta_poly_decay_unconditional`, `syrShellTV_poly_decay_unconditional`):
   Upgrades `syracuse_kl_increment_vanishes` from `O(1 / log m)` to an explicit polynomial rate
   `m * (syrDelta (m - 1)) ^ 2000000 ≤ C` and `m * (syrShellTV m) ^ 4000000 ≤ C` via a
   multiplicative `6m`-contraction on `f(m) = syrKL m / m` + Pinsker/Cauchy-Schwarz.

2. **Exact Sharp `L^p` Multifractal Phase Transition at `p_crit = 2`**
   (`syrLpEnergy_lower_step`, `syrLpEnergy_exp_blowup_above_two`):
   Proves directly from the 2-term Syracuse recurrence that for EVERY real `p > 2`,
   the normalized 3-adic `L^p` energy blows up exponentially:
     `syrLpEnergy p m ≥ (3^(p - 1) / (2^p - 1))^m → ∞` (with `3^(p - 1) / (2^p - 1) > 1`),
   hence the Rényi-`p` dimension is strictly `< 1` for EVERY `p > 2`, contrasting sharply
   with our unconditional Shannon dimension `= 1` at `p = 1`!

3. **Unconditional Sub-Polynomial `n^{o(1)}` Natural Density One & Natural-Density
   Arbitrary-Growth Characterization** (`subpoly_natural_density_one_unconditional`,
   `subpoly_log_density_one_unconditional`, `nat_arbitrary_growth_iff_uniform_tail`):
   Constructs a single unbounded, strictly sub-polynomial function `g : Nat → Nat`
   (`g(n) → ∞` and `∀ E ≥ 1, g(n)^E < n` eventually) such that `{n : ∃ k, T^[k](n) < g(n)}`
   has **natural density 1**, and proves the exact natural-density diagonalization theorem
   characterizing Tao's open arbitrary-growth natural-density conjecture.
-/


namespace CollatzMoonshot

open EReal
open SyracuseEntropy
open Classical

/-! ### Part 1: Unconditional Polynomial Power-Law Decay of `syrKL m / m`, `syrDelta`, and `syrShellTV` -/

private theorem pow6_pos (t : Nat) : 0 < 6 ^ t := Nat.pow_pos (by decide)
private theorem pow3_pos_sp (t : Nat) : 0 < 3 ^ t := Nat.pow_pos (by decide)

private theorem syrKL_div_le_eln3_sp (m : Nat) (hm : 1 ≤ m) :
    syrKL m / ofNat m ≤ eln 3 := by
  unfold syrKL
  have hnn := finEnt_nonneg (M := 3 ^ m) (p := syrProb m) (fun s _ => syrProb_nonneg m s) (syrProb_sum_one m)
  rw [div_le_iff (ofNat_pos (by omega : 0 < m))]
  grind

private theorem syrDelta_le_syrKL_avg (m : Nat) (hm : 1 ≤ m) :
    syrDelta (m - 1) ≤ syrKL m / ofNat m := by
  rw [le_div_iff (ofNat_pos (by omega : 0 < m)), syrKL_eq_sum_delta m]
  have hle : ofNat m * syrDelta (m - 1) ≤ sumRangeR m syrDelta := by
    rw [← sumRangeR_const]
    exact sumRangeR_le fun j hj => syrDelta_anti_le (by omega)
  rwa [mul_comm] at hle

/-- The average KL divergence `f(m) = syrKL m / m` is non-increasing for `m ≥ 1`. -/
theorem syrKL_avg_succ_le (m : Nat) (hm : 1 ≤ m) :
    syrKL (m + 1) / ofNat (m + 1) ≤ syrKL m / ofNat m := by
  have hm_pos : (0 : EReal) < ofNat m := ofNat_pos (by omega)
  have hm1_pos : (0 : EReal) < ofNat (m + 1) := ofNat_pos (by omega)
  have hdelta_le : ofNat m * syrDelta m ≤ syrKL m := by
    rw [syrKL_eq_sum_delta m, ← sumRangeR_const]
    exact sumRangeR_le fun j hj => syrDelta_anti_le (by omega)
  have hkl1 : syrKL (m + 1) = syrKL m + syrDelta m := by
    rw [syrKL_eq_sum_delta (m + 1), syrKL_eq_sum_delta m, sumRangeR_succ]
  have hcross : syrKL (m + 1) * ofNat m ≤ syrKL m * ofNat (m + 1) := by
    rw [hkl1, ofNat_add, ofNat_one]; grind
  rw [div_le_iff hm1_pos]
  have hm_mul := mul_le_mul_of_nonneg_right hcross (le_of_lt (inv_pos hm_pos))
  have hcan := mul_inv_cancel (ne_of_lt hm_pos).symm
  rw [div_eq_mul_inv]; grind

theorem syrKL_avg_antitone {m n : Nat} (hm : 1 ≤ m) (hmn : m ≤ n) :
    syrKL n / ofNat n ≤ syrKL m / ofNat m := by
  obtain ⟨d, rfl⟩ : ∃ d, n = m + d := ⟨n - m, by omega⟩
  clear hmn
  induction d with
  | zero => rw [Nat.add_zero]; exact le_refl _
  | succ d ih =>
    rw [← Nat.add_assoc]
    exact le_trans (syrKL_avg_succ_le (m + d) (by omega)) ih

/-- **Exact `6m` Multiplicative Contraction for `f(m) = syrKL m / m`**:
    For every `m ≥ 20000`,
      `f(6 * m) ≤ (1296001 / 1296003) * f(m) + 4 * eln 3 / m`. -/
theorem syrKL_avg_contraction (m : Nat) (hm : 20000 ≤ m) :
    syrKL (6 * m) / ofNat (6 * m) ≤
      ((1296001 : EReal) / 1296003) * (syrKL m / ofNat m) + (4 * eln 3) / ofNat m := by
  have hm_pos : (0 : EReal) < ofNat m := ofNat_pos (by omega)
  have h6m_pos : (0 : EReal) < ofNat (6 * m) := ofNat_pos (by omega)
  have h3m_pos : (0 : EReal) < ofNat (3 * m) := ofNat_pos (by omega)
  have h2m_pos : (0 : EReal) < ofNat (2 * m) := ofNat_pos (by omega)
  have hcanm := mul_inv_cancel (ne_of_lt hm_pos).symm
  have hinv3 := mul_inv_cancel (x := (3 : EReal)) (by grind)
  have hinv6 := mul_inv_cancel (x := (6 : EReal)) (by grind)
  have hinv216k := mul_inv_cancel (x := (216000 : EReal)) (by grind)
  have hinv1296003 := mul_inv_cancel (x := (1296003 : EReal)) (by grind)
  -- Step 1: `syrDelta (2*m - 1) / 216000 ≤ 3 * (f m - f (6*m)) + 10 * eln 3 / m`
  have hsp := syrKL_split_gain m hm
  have h2m := syrKL_two_mul_le m
  have hstep1 : syrDelta (2 * m - 1) / 216000 ≤
      3 * (syrKL m / ofNat m - syrKL (6 * m) / ofNat (6 * m)) + 10 * eln 3 / ofNat m := by
    have hcomb : (syrDelta (2 * m - 1) / 216000) * ofNat m ≤
        3 * syrKL m - syrKL (3 * m) + 10 * eln 3 := by grind
    have hmul := mul_le_mul_of_nonneg_right hcomb (le_of_lt (inv_pos hm_pos))
    have hL : (syrDelta (2 * m - 1) / 216000) * ofNat m * inv (ofNat m) =
        syrDelta (2 * m - 1) / 216000 := by grind
    have hR : (3 * syrKL m - syrKL (3 * m) + 10 * eln 3) * inv (ofNat m) =
        3 * (syrKL m / ofNat m - syrKL (3 * m) / ofNat (3 * m)) + 10 * eln 3 / ofNat m := by
      have h3eq : ofNat (3 * m) = 3 * ofNat m := by rw [ofNat_mul]; rfl
      rw [h3eq]; simp only [div_eq_mul_inv, inv_mul_rev]; grind
    rw [hL, hR] at hmul
    have h63 := syrKL_avg_antitone (m := 3 * m) (n := 6 * m) (by omega) (by omega)
    grind
  -- Step 2: `f (6*m) ≤ (1/3) * f m + (2/3) * syrDelta (2*m - 1)` from `syrDelta_anti_le`
  have hstep2 : syrKL (6 * m) / ofNat (6 * m) ≤
      ((1 : EReal) / 3) * (syrKL m / ofNat m) + ((2 : EReal) / 3) * syrDelta (2 * m - 1) := by
    have hsum6 : syrKL (6 * m) ≤ syrKL (2 * m) + ofNat (4 * m) * syrDelta (2 * m - 1) := by
      rw [syrKL_eq_sum_delta (6 * m), syrKL_eq_sum_delta (2 * m),
          show 6 * m = 2 * m + 4 * m by omega, sumRangeR_append]
      have htail : sumRangeR (4 * m) (fun j => syrDelta (2 * m + j)) ≤
          ofNat (4 * m) * syrDelta (2 * m - 1) := by
        rw [← sumRangeR_const]
        exact sumRangeR_le fun j _ => syrDelta_anti_le (by omega)
      grind
    have hdiv := mul_le_mul_of_nonneg_right hsum6 (le_of_lt (inv_pos h6m_pos))
    have h6eq : ofNat (6 * m) = 6 * ofNat m := by rw [ofNat_mul]; rfl
    have h2eq : ofNat (2 * m) = 2 * ofNat m := by rw [ofNat_mul]; rfl
    have h4eq : ofNat (4 * m) = 4 * ofNat m := by rw [ofNat_mul]; rfl
    have h21 := syrKL_avg_antitone (m := m) (n := 2 * m) (by omega) (by omega)
    have hterm1 : syrKL (2 * m) * inv (ofNat (6 * m)) = ((1 : EReal) / 3) * (syrKL (2 * m) / ofNat (2 * m)) := by
      rw [h6eq, h2eq]; simp only [div_eq_mul_inv, inv_mul_rev]
      have hinv2 := mul_inv_cancel (x := (2 : EReal)) (by grind)
      have h6_23 : (6 : EReal) = 3 * 2 := by grind
      rw [h6_23, inv_mul_rev]; grind
    have hterm2 : ofNat (4 * m) * syrDelta (2 * m - 1) * inv (ofNat (6 * m)) =
        ((2 : EReal) / 3) * syrDelta (2 * m - 1) := by
      rw [h4eq, h6eq]; simp only [div_eq_mul_inv, inv_mul_rev]
      have hinv2 := mul_inv_cancel (x := (2 : EReal)) (by grind)
      have h6_23 : (6 : EReal) = 3 * 2 := by grind
      rw [h6_23, inv_mul_rev]; grind
    have h3nn : (0 : EReal) ≤ (1 : EReal) / 3 := div_nonneg (by grind) (by grind)
    have hmul21 := mul_le_mul_of_nonneg_left h21 h3nn
    rw [← div_eq_mul_inv] at hdiv
    rw [add_mul, hterm1, hterm2] at hdiv
    grind
  -- Step 3: Multiply `hstep2` by `3` and `hstep1` by `432000` and combine!
  have h1_scaled := mul_le_mul_of_nonneg_left hstep1 (by grind : (0 : EReal) ≤ 432000)
  have h2_scaled := mul_le_mul_of_nonneg_left hstep2 (by grind : (0 : EReal) ≤ 3)
  have h1_simp : 2 * syrDelta (2 * m - 1) ≤
      1296000 * (syrKL m / ofNat m - syrKL (6 * m) / ofNat (6 * m)) +
      4320000 * (eln 3 / ofNat m) := by
    simp only [div_eq_mul_inv] at h1_scaled ⊢; grind
  have h2_simp : 3 * (syrKL (6 * m) / ofNat (6 * m)) ≤
      syrKL m / ofNat m + 2 * syrDelta (2 * m - 1) := by
    simp only [div_eq_mul_inv] at h2_scaled ⊢; grind
  have hcomb : 1296003 * (syrKL (6 * m) / ofNat (6 * m)) ≤
      1296001 * (syrKL m / ofNat m) + 4320000 * (eln 3 / ofNat m) := by grind
  have hln3_m_nn : 0 ≤ eln 3 / ofNat m :=
    div_nonneg (by rw [← eln_one]; exact eln_mono (by grind) (by grind)) (le_of_lt hm_pos)
  have h4320 : 4320000 * (eln 3 / ofNat m) ≤ (1296003 * 4) * (eln 3 / ofNat m) :=
    mul_le_mul_of_nonneg_right (by grind) hln3_m_nn
  have hcomb2 : 1296003 * (syrKL (6 * m) / ofNat (6 * m)) ≤
      1296001 * (syrKL m / ofNat m) + (1296003 * 4) * (eln 3 / ofNat m) := le_trans hcomb (by grind)
  have hfin := mul_le_mul_of_nonneg_right hcomb2 (le_of_lt (inv_pos (by grind : (0 : EReal) < 1296003)))
  simp only [div_eq_mul_inv] at hfin ⊢; grind

private theorem syrKL_avg_geom_decay (t : Nat) :
    syrKL (20000 * 6 ^ t) / ofNat (20000 * 6 ^ t) ≤
      (2 * eln 3) * (((1296001 : EReal) / 1296003) ^ t) := by
  let θ : EReal := (1296001 : EReal) / 1296003
  have hln3_nn : 0 ≤ eln 3 := by rw [← eln_one]; exact eln_mono (by grind) (by grind)
  have hinv6 := mul_inv_cancel (x := (6 : EReal)) (by grind)
  have hinv1296003 := mul_inv_cancel (x := (1296003 : EReal)) (by grind)
  have hθ_ge : ((1 : EReal) / 6) + (1 : EReal) / 5000 ≤ θ := by
    have hinv5k := mul_inv_cancel (x := (5000 : EReal)) (by grind)
    have hpos : (0 : EReal) < 6 * 5000 * 1296003 := by grind
    have hnum : (6 * 5000 * 1296003 : EReal) * (((1 : EReal) / 6) + (1 : EReal) / 5000) ≤
        (6 * 5000 * 1296003 : EReal) * θ := by
      dsimp only [θ]; simp only [div_eq_mul_inv]; grind
    have hinv := inv_mul_cancel (ne_of_lt hpos).symm
    have hm := mul_le_mul_of_nonneg_left hnum (le_of_lt (inv_pos hpos))
    grind
  -- Prove stronger shifted bound: `f(20000 * 6^t) + eln 3 * (1/6)^t ≤ (2 * eln 3) * θ^t`
  have hstrong : ∀ k : Nat,
      syrKL (20000 * 6 ^ k) / ofNat (20000 * 6 ^ k) + eln 3 * (((1 : EReal) / 6) ^ k) ≤
      (2 * eln 3) * (θ ^ k) := by
    intro k
    induction k with
    | zero =>
      rw [Nat.pow_zero, Nat.mul_one]
      have h0 : syrKL 20000 / ofNat 20000 ≤ eln 3 := syrKL_div_le_eln3_sp 20000 (by decide)
      have hp0 : ((1 : EReal) / 6) ^ 0 = 1 := rfl
      have hθ0 : θ ^ 0 = 1 := rfl
      rw [hp0, hθ0]; grind
    | succ k ih =>
      have h6eq : 20000 * 6 ^ (k + 1) = 6 * (20000 * 6 ^ k) := by
        rw [Nat.pow_succ]; omega
      rw [h6eq]
      have hmk_ge : 20000 ≤ 20000 * 6 ^ k := by
        have := pow6_pos k; have := Nat.mul_le_mul_left 20000 this; omega
      have hstep := syrKL_avg_contraction (20000 * 6 ^ k) hmk_ge
      have h6pow_eq : inv (ofNat (6 ^ k)) = ((1 : EReal) / 6) ^ k := by
        clear ih hstep h6eq hmk_ge
        induction k with
        | zero =>
          rw [Nat.pow_zero, ofNat_one]
          change inv 1 = 1
          have := mul_inv_cancel (x := (1 : EReal)) (by grind); grind
        | succ k ihk =>
          rw [Nat.pow_succ, ofNat_mul, inv_mul_rev, ihk, mul_comm]
          change ((1 : EReal) / 6) ^ k * inv (ofNat 6) = ((1 : EReal) / 6) ^ k * ((1 : EReal) / 6)
          have h6 : ofNat 6 = (6 : EReal) := rfl; rw [h6, div_eq_mul_inv, one_mul]
      have h4_eq : (4 * eln 3) / ofNat (20000 * 6 ^ k) =
          ((1 : EReal) / 5000) * (eln 3 * (((1 : EReal) / 6) ^ k)) := by
        rw [ofNat_mul, div_eq_mul_inv, inv_mul_rev, h6pow_eq]
        have h20k : ofNat 20000 = (4 : EReal) * 5000 := by
          have h1 : ofNat 20000 = ofNat (4 * 5000) := rfl
          rw [h1, ofNat_mul]; rfl
        rw [h20k, inv_mul_rev]
        have hinv4 := mul_inv_cancel (x := (4 : EReal)) (by grind)
        simp only [div_eq_mul_inv]; grind
      have hθ_nn : 0 ≤ θ := div_nonneg (by grind) (by grind)
      have hih_mul := mul_le_mul_of_nonneg_left ih hθ_nn
      have hp_succ : ((1 : EReal) / 6) ^ (k + 1) = ((1 : EReal) / 6) ^ k * ((1 : EReal) / 6) := rfl
      have hθ_succ : θ ^ (k + 1) = θ ^ k * θ := rfl
      have hshift_nn : 0 ≤ eln 3 * (((1 : EReal) / 6) ^ k) :=
        mul_nonneg hln3_nn (pow_nonneg (div_nonneg (by grind) (by grind)) k)
      have hθ_shift := mul_le_mul_of_nonneg_right hθ_ge hshift_nn
      rw [h4_eq] at hstep
      rw [hp_succ, hθ_succ]
      change syrKL (6 * (20000 * 6 ^ k)) / ofNat (6 * (20000 * 6 ^ k)) +
          eln 3 * (((1 : EReal) / 6) ^ k * ((1 : EReal) / 6)) ≤ (2 * eln 3) * (θ ^ k * θ)
      grind
  have h1 := hstrong t
  have hnn : 0 ≤ eln 3 * (((1 : EReal) / 6) ^ t) :=
    mul_nonneg hln3_nn (pow_nonneg (div_nonneg (by grind) (by grind)) t)
  grind

private theorem theta_pow_le_inv6 (A : Nat) (hA : 1944005 ≤ A) :
    ((1296001 : EReal) / 1296003) ^ A ≤ (1 : EReal) / 6 := by
  let θ : EReal := (1296001 : EReal) / 1296003
  have hθ_pos : 0 < θ := div_pos (by grind) (by grind)
  have hln_le : eln θ ≤ θ - 1 := eln_le_sub_one hθ_pos
  have hinv := mul_inv_cancel (x := (1296003 : EReal)) (by grind)
  have hθ_sub : θ - 1 = (-2 : EReal) / 1296003 := by
    dsimp only [θ]; simp only [div_eq_mul_inv]; grind
  have hmul : ofNat A * eln θ ≤ -3 := by
    have h1 := mul_le_mul_of_nonneg_left hln_le (ofNat_nonneg A)
    rw [hθ_sub] at h1
    have h2 : ofNat A * ((-2 : EReal) / 1296003) ≤ -3 := by
      have hA_ge : (1944005 : EReal) ≤ ofNat A := by
        have : ofNat 1944005 ≤ ofNat A := ofNat_le_iff.mpr hA
        have hlit : ofNat 1944005 = (1944005 : EReal) := rfl; rwa [hlit] at this
      have hpos : (0 : EReal) < 1296003 := by grind
      have hL : 1296003 * (ofNat A * ((-2 : EReal) / 1296003)) = (-2 : EReal) * ofNat A := by
        simp only [div_eq_mul_inv]; grind
      have hnum : 1296003 * (ofNat A * ((-2 : EReal) / 1296003)) ≤ 1296003 * (-3 : EReal) := by
        rw [hL]; grind
      have hinv' := inv_mul_cancel (x := (1296003 : EReal)) (by grind)
      have hm := mul_le_mul_of_nonneg_left hnum (le_of_lt (inv_pos hpos))
      grind
    exact le_trans h1 h2
  have hpow_eq : θ ^ A = eexp (ofNat A * eln θ) := by
    rw [eexp_nat_mul, eexp_eln hθ_pos]
  have hexp_le : eexp (ofNat A * eln θ) ≤ eexp (-3) := eexp_mono hmul
  have he3_ge6 : (6 : EReal) ≤ eexp 3 := by
    have h2le : (2 : EReal) ≤ eexp 1 := by have := one_add_le_eexp (1 : EReal); grind
    have h3eq : eexp 3 = (eexp 1) ^ 3 := by
      have h3 : (3 : EReal) = ofNat 3 * 1 := by
        have : ofNat 3 = (3 : EReal) := rfl; rw [this, mul_one]
      rw [h3, eexp_nat_mul]
    rw [h3eq]
    have h1 : (2 : EReal) * 2 ≤ eexp 1 * eexp 1 := mul_le_mul h2le h2le (by grind) (le_of_lt (eexp_pos 1))
    have h2 : (2 : EReal) * 2 * 2 ≤ eexp 1 * eexp 1 * eexp 1 :=
      mul_le_mul h1 h2le (by grind) (le_of_lt (mul_pos (eexp_pos 1) (eexp_pos 1)))
    have hp3 : (eexp 1) ^ 3 = eexp 1 * eexp 1 * eexp 1 := by
      change ((1 : EReal) * eexp 1) * eexp 1 * eexp 1 = _; rw [one_mul]
    rw [hp3]; grind
  have hinv_le : eexp (-3) ≤ (1 : EReal) / 6 := by
    rw [eexp_neg, div_eq_mul_inv, one_mul]
    exact inv_le_inv (by grind : (0 : EReal) < 6) he3_ge6
  rw [hpow_eq]; exact le_trans hexp_le hinv_le

private theorem exists_pow6_bracket (m : Nat) (hm : 20000 ≤ m) :
    ∃ t : Nat, 20000 * 6 ^ t ≤ m ∧ m < 20000 * 6 ^ (t + 1) := by
  have haux : ∀ k : Nat, ∀ n : Nat, 20000 ≤ n → n ≤ k →
      ∃ t : Nat, 20000 * 6 ^ t ≤ n ∧ n < 20000 * 6 ^ (t + 1) := by
    intro k
    induction k with
    | zero => intro n hn hk; omega
    | succ k ih =>
      intro n hn hk
      by_cases hlt : n ≤ k
      · exact ih n hn hlt
      · have hneq : n = k + 1 := by omega
        by_cases hbase : n < 20000 * 6
        · exact ⟨0, by rw [Nat.pow_zero, Nat.mul_one]; exact hn, by rw [Nat.pow_one]; exact hbase⟩
        · obtain ⟨t, ht1, ht2⟩ := ih (n / 6) (by omega) (by omega)
          refine ⟨t + 1, ?_, ?_⟩
          · rw [Nat.pow_succ]; omega
          · rw [Nat.pow_succ 6 (t + 1)]; omega
  exact haux m m hm (Nat.le_refl m)

private theorem pow_le_pow_left_sp {x y : EReal} (hx : 0 ≤ x) (hxy : x ≤ y) (n : Nat) :
    x ^ n ≤ y ^ n := by
  induction n with
  | zero => exact le_refl 1
  | succ n ih =>
    change x ^ n * x ≤ y ^ n * y
    exact mul_le_mul ih hxy hx (pow_nonneg (le_trans hx hxy) n)

private theorem pow_mul_sp (x : EReal) (a b : Nat) : (x ^ a) ^ b = x ^ (a * b) := by
  have hpow_add : ∀ p q : Nat, x ^ (p + q) = x ^ p * x ^ q := by
    intro p q
    induction q with
    | zero => rw [Nat.add_zero]; change x ^ p = x ^ p * 1; rw [mul_one]
    | succ q ihq =>
      rw [show p + (q + 1) = (p + q) + 1 by omega]
      change x ^ (p + q) * x = x ^ p * (x ^ q * x); rw [ihq, mul_assoc]
  induction b with
  | zero => rw [Nat.mul_zero]; rfl
  | succ b ihb =>
    have hstep : (x ^ a) ^ (b + 1) = (x ^ a) ^ b * x ^ a := rfl
    rw [hstep, ihb, Nat.mul_add, Nat.mul_one, hpow_add]

private theorem mul_pow_sp (x y : EReal) (n : Nat) : (x * y) ^ n = x ^ n * y ^ n := by
  induction n with
  | zero => change (1 : EReal) = 1 * 1; rw [one_mul]
  | succ n ih =>
    change (x * y) ^ n * (x * y) = (x ^ n * x) * (y ^ n * y)
    rw [ih]; grind

private theorem syrKL_avg_poly_of_exp (A : Nat)
    (hθA_bd : ((1296001 : EReal) / 1296003) ^ A ≤ (1 : EReal) / 6) :
    ∃ C : EReal, 0 < C ∧ ∀ m : Nat, 1 ≤ m →
      (syrKL m / ofNat m) ^ A * ofNat m ≤ C := by
  let C : EReal := 120000 * (2 * eln 3) ^ A
  have hln3_pos : 0 < eln 3 := by rw [← eln_one]; exact eln_strictMono (by grind) (by grind)
  have hC_pos : 0 < C := mul_pos (by grind) (pow_pos (by grind) A)
  refine ⟨C, hC_pos, fun m hm => ?_⟩
  by_cases hm20 : m < 20000
  · have hle : syrKL m / ofNat m ≤ 2 * eln 3 :=
      le_trans (syrKL_div_le_eln3_sp m hm) (by grind)
    have hpow := pow_le_pow_left_sp (div_nonneg (syrKL_nonneg m) (ofNat_nonneg m)) hle A
    have hm_le : ofNat m ≤ (120000 : EReal) := by
      have : ofNat m ≤ ofNat 120000 := ofNat_le_iff.mpr (by omega)
      have h120 : ofNat 120000 = (120000 : EReal) := rfl; rwa [h120] at this
    have hprod := mul_le_mul hpow hm_le (ofNat_nonneg m) (pow_nonneg (by grind) A)
    dsimp only [C]; rwa [mul_comm (120000 : EReal)]
  · obtain ⟨t, ht1, ht2⟩ := exists_pow6_bracket m (by omega)
    have hanti := syrKL_avg_antitone (m := 20000 * 6 ^ t) (n := m)
      (by have := pow6_pos t; omega) ht1
    have hdec := syrKL_avg_geom_decay t
    have hle : syrKL m / ofNat m ≤ (2 * eln 3) * (((1296001 : EReal) / 1296003) ^ t) :=
      le_trans hanti hdec
    have hpow := pow_le_pow_left_sp (div_nonneg (syrKL_nonneg m) (ofNat_nonneg m)) hle A
    rw [mul_pow_sp, pow_mul_sp, Nat.mul_comm t A, ← pow_mul_sp] at hpow
    have hθA : (((1296001 : EReal) / 1296003) ^ A) ^ t ≤ ((1 : EReal) / 6) ^ t :=
      pow_le_pow_left_sp (pow_nonneg (div_nonneg (by grind) (by grind)) A) hθA_bd t
    have hm_le : ofNat m ≤ 120000 * ((6 : EReal) ^ t) := by
      have hnat : m ≤ 120000 * 6 ^ t := by rw [Nat.pow_succ] at ht2; omega
      have hr : ofNat m ≤ ofNat (120000 * 6 ^ t) := ofNat_le_iff.mpr hnat
      rw [ofNat_mul, ofNat_pow] at hr
      have h120 : ofNat 120000 = (120000 : EReal) := rfl
      have h6 : ofNat 6 = (6 : EReal) := rfl
      rwa [h120, h6] at hr
    have hcancel : ((1 : EReal) / 6) ^ t * (6 : EReal) ^ t = 1 := by
      rw [← mul_pow_sp]
      have h1 : ((1 : EReal) / 6) * 6 = 1 := div_mul_cancel (x := (1 : EReal)) (by grind)
      rw [h1]
      clear hpow hθA hm_le hle hdec hanti ht1 ht2 h1
      induction t with
      | zero => rfl
      | succ t iht => change (1 : EReal) ^ t * 1 = 1; rw [iht, one_mul]
    have hpow2 : (syrKL m / ofNat m) ^ A ≤ (2 * eln 3) ^ A * ((1 : EReal) / 6) ^ t :=
      le_trans hpow (mul_le_mul_of_nonneg_left hθA (pow_nonneg (by grind) A))
    have hprod := mul_le_mul hpow2 hm_le (ofNat_nonneg m)
      (mul_nonneg (pow_nonneg (by grind) A) (pow_nonneg (div_nonneg (by grind) (by grind)) t))
    have hR_eq : ((2 * eln 3) ^ A * ((1 : EReal) / 6) ^ t) * (120000 * (6 : EReal) ^ t) = C := by
      dsimp only [C]
      have hre : ((2 * eln 3) ^ A * ((1 : EReal) / 6) ^ t) * (120000 * (6 : EReal) ^ t) =
          120000 * (2 * eln 3) ^ A * (((1 : EReal) / 6) ^ t * (6 : EReal) ^ t) := by grind
      rw [hre, hcancel, mul_one]
    rwa [hR_eq] at hprod

/-- **HEADLINE THEOREM (Unconditional Polynomial Power-Law Decay of Average Syracuse KL)**:
    There exists an explicit integer exponent `A` (`1 ≤ A ≤ 2000000`) and constant `C > 0`
    such that for ALL `m ≥ 1`:
      `(syrKL m / m) ^ A * m ≤ C`,
    i.e. `syrKL m / m = O(m^(-1/2000000))` — exponentially sharpening `O(1 / log m)`! -/
theorem syrKL_avg_poly_decay_unconditional :
    ∃ A : Nat, 1 ≤ A ∧ A ≤ 2000000 ∧ ∃ C : EReal, 0 < C ∧ ∀ m : Nat, 1 ≤ m →
      (syrKL m / ofNat m) ^ A * ofNat m ≤ C := by
  have hgen : ∀ A : Nat, 1 ≤ A → A ≤ 2000000 → 1944005 ≤ A →
      ∃ A' : Nat, 1 ≤ A' ∧ A' ≤ 2000000 ∧ ∃ C : EReal, 0 < C ∧ ∀ m : Nat, 1 ≤ m →
        (syrKL m / ofNat m) ^ A' * ofNat m ≤ C :=
    fun A h1 h2 h3 => ⟨A, h1, h2, syrKL_avg_poly_of_exp A (theta_pow_le_inv6 A h3)⟩
  exact hgen 2000000 (by decide) (by decide) (by decide)

/-- **HEADLINE THEOREM (Unconditional Polynomial Power-Law Decay of Syracuse KL Increments)**:
    There exists `1 ≤ A ≤ 2000000` and `C > 0` such that for ALL `m ≥ 1`:
      `(syrDelta (m - 1)) ^ A * m ≤ C`. -/
theorem syrDelta_poly_decay_unconditional :
    ∃ A : Nat, 1 ≤ A ∧ A ≤ 2000000 ∧ ∃ C : EReal, 0 < C ∧ ∀ m : Nat, 1 ≤ m →
      (syrDelta (m - 1)) ^ A * ofNat m ≤ C := by
  obtain ⟨A, hA1, hA2, C, hC, hbound⟩ := syrKL_avg_poly_decay_unconditional
  refine ⟨A, hA1, hA2, C, hC, fun m hm => ?_⟩
  have h1 := pow_le_pow_left_sp (syrDelta_nonneg (m - 1)) (syrDelta_le_syrKL_avg m hm) A
  exact le_trans (mul_le_mul_of_nonneg_right h1 (ofNat_nonneg m)) (hbound m hm)

/-- 3-adic shell total variation `d_1(m) = ∑_{u < 3^(m+1)} |μ_{m+1}(u) - μ_m(u % 3^m) / 3|`. -/
noncomputable def syrShellTV (m : Nat) : EReal :=
  sumRangeR (3 ^ (m + 1)) (fun u => (syrProb (m + 1) u - syrProb m (u % 3 ^ m) / 3).abs)

theorem syrShellTV_nonneg (m : Nat) : 0 ≤ syrShellTV m :=
  sumRangeR_nonneg fun _ _ => abs_nonneg _

/-- Elementary Pinsker bound for `syrShellTV`: `(syrShellTV m) ^ 2 ≤ 3 * syrDelta m`. -/
theorem syrShellTV_sq_le_three_syrDelta (m : Nat) :
    (syrShellTV m) ^ 2 ≤ 3 * syrDelta m := by
  let M1 := 3 ^ (m + 1)
  let M := 3 ^ m
  let P : Nat → EReal := fun u => syrProb (m + 1) u
  let Q : Nat → EReal := fun u => syrProb m (u % M) / 3
  have hM_pos : 0 < M := pow3_pos_sp m
  have hM1_eq : M1 = 3 * M := by dsimp only [M1, M]; rw [Nat.pow_succ, Nat.mul_comm]
  have hP_nn : ∀ u, 0 ≤ P u := fun u => syrProb_nonneg (m + 1) u
  have hQ_nn : ∀ u, 0 ≤ Q u := fun u => div_nonneg (syrProb_nonneg m _) (by grind)
  have hP_sum : sumRangeR M1 P = 1 := syrProb_sum_one (m + 1)
  have hQ_sum : sumRangeR M1 Q = 1 := by
    have hsplit : sumRangeR M1 Q = sumRangeR M (fun w => sumRangeR 3 (fun r => Q (w + r * M))) := by
      rw [hM1_eq, sumRangeR_mul_decomp 3 M Q, sumRangeR_swap]
    rw [hsplit]
    have hinner : sumRangeR M (fun w => sumRangeR 3 (fun r => Q (w + r * M))) =
        sumRangeR M (syrProb m) := by
      apply sumRangeR_congr; intro w hw
      have hmod : ∀ r, (w + r * M) % M = w := fun r => by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hw]
      rw [sumRangeR_three]
      dsimp only [Q]
      rw [hmod 0, hmod 1, hmod 2]
      have h3can := div_mul_cancel (x := syrProb m w) (by grind : (3 : EReal) ≠ 0); grind
    rw [hinner, syrProb_sum_one m]
  -- Support domination: `0 < P u → 0 < Q u`
  have hP_le_3Q : ∀ u, u < M1 → P u ≤ 3 * Q u := by
    intro u hu
    have hmarg := syrProb_marginal m (u % M) (Nat.mod_lt u hM_pos)
    have hq_lt : u / M < 3 := by
      have : u < M * 3 := by rw [Nat.mul_comm, ← hM1_eq]; exact hu
      exact Nat.div_lt_of_lt_mul this
    have hu_eq : u = u % M + (u / M) * M := by
      have h := Nat.div_add_mod u M
      rw [Nat.mul_comm M, Nat.add_comm] at h
      exact h.symm
    have hle : syrProb (m + 1) u ≤ sumRangeR 3 (fun r => syrProb (m + 1) (u % M + r * M)) := by
      rw [sumRangeR_three]
      have h0 := syrProb_nonneg (m + 1) (u % M + 0 * M)
      have h1 := syrProb_nonneg (m + 1) (u % M + 1 * M)
      have h2 := syrProb_nonneg (m + 1) (u % M + 2 * M)
      have hcases : u / M = 0 ∨ u / M = 1 ∨ u / M = 2 := by
        generalize hq : u / M = q at hq_lt ⊢; omega
      rcases hcases with h | h | h
      · rw [hu_eq, h]; grind
      · rw [hu_eq, h]; grind
      · rw [hu_eq, h]; grind
    rw [hmarg] at hle
    have h3can := div_mul_cancel (x := syrProb m (u % M)) (by grind : (3 : EReal) ≠ 0)
    dsimp only [P, Q]; grind
  -- Define Cauchy-Schwarz vectors `a u = sqrt(P u + Q u)`, `b u = |P u - Q u| / sqrt(P u + Q u)`
  let half : EReal := (1 : EReal) / 2
  have hhalf_add : half + half = 1 := by
    dsimp only [half]; have h2can := div_mul_cancel (x := (1 : EReal)) (by grind : (2 : EReal) ≠ 0); grind
  let a : Nat → EReal := fun u => if 0 < P u + Q u then rpow (P u + Q u) half else 0
  let b : Nat → EReal := fun u => if 0 < P u + Q u then (P u - Q u).abs / rpow (P u + Q u) half else 0
  have hab_eq : sumRangeR M1 (fun u => a u * b u) = syrShellTV m := by
    unfold syrShellTV
    apply sumRangeR_congr; intro u _
    by_cases hpos : 0 < P u + Q u
    · dsimp only [a, b]; simp only [hpos, ↓reduceIte]
      have hrp := rpow_pos (P u + Q u) half
      rw [mul_comm, div_mul_cancel (ne_of_lt hrp).symm]
    · dsimp only [a, b]; simp only [hpos, ↓reduceIte, mul_zero]
      have hPu := hP_nn u; have hQu := hQ_nn u
      have h0 : P u - Q u = 0 := by grind
      rw [h0, abs_of_nonneg (le_refl (0 : EReal))]
  have haa_eq : sumRangeR M1 (fun u => a u * a u) = 2 := by
    have hpt : sumRangeR M1 (fun u => a u * a u) = sumRangeR M1 (fun u => P u + Q u) := by
      apply sumRangeR_congr; intro u _
      by_cases hpos : 0 < P u + Q u
      · dsimp only [a]; simp only [hpos, ↓reduceIte]
        rw [← rpow_add, hhalf_add, rpow_one hpos]
      · dsimp only [a]; simp only [hpos, ↓reduceIte, mul_zero]
        have hPu := hP_nn u; have hQu := hQ_nn u; grind
    rw [hpt, sumRangeR_add, hP_sum, hQ_sum]; grind
  -- Bound `∑ (b u)^2 ≤ (3/2) * syrDelta m` via `pinsker_scalar`
  let klTerm : Nat → EReal := fun u =>
    if 0 < P u then P u * eln (P u / Q u) else 0
  have hbb_le : ((2 : EReal) / 3) * sumRangeR M1 (fun u => b u * b u) ≤
      sumRangeR M1 (fun u => klTerm u - (P u - Q u)) := by
    rw [← sumRangeR_mul_left]
    apply sumRangeR_le; intro u hu
    have hPu := hP_nn u; have hQu := hQ_nn u
    by_cases hpos : 0 < P u + Q u
    · dsimp only [b]; simp only [hpos, ↓reduceIte]
      have hrp := rpow_pos (P u + Q u) half
      have hsq_eq : ((P u - Q u).abs / rpow (P u + Q u) half) * ((P u - Q u).abs / rpow (P u + Q u) half) =
          ((P u - Q u) * (P u - Q u)) / (P u + Q u) := by
        have habs_sq : (P u - Q u).abs * (P u - Q u).abs = (P u - Q u) * (P u - Q u) := by
          by_cases hge : 0 ≤ P u - Q u
          · rw [abs_of_nonneg hge]
          · rw [← abs_neg, abs_of_nonneg (by grind : 0 ≤ -(P u - Q u))]; grind
        have hrp_sq : rpow (P u + Q u) half * rpow (P u + Q u) half = P u + Q u := by
          rw [← rpow_add, hhalf_add, rpow_one hpos]
        simp only [div_eq_mul_inv]
        have hinv_eq : inv (rpow (P u + Q u) half) * inv (rpow (P u + Q u) half) = inv (P u + Q u) := by
          rw [← inv_mul_rev, hrp_sq]
        have hre : (P u - Q u).abs * inv (rpow (P u + Q u) half) *
            ((P u - Q u).abs * inv (rpow (P u + Q u) half)) =
            ((P u - Q u).abs * (P u - Q u).abs) *
            (inv (rpow (P u + Q u) half) * inv (rpow (P u + Q u) half)) := by grind
        rw [hre, habs_sq, hinv_eq]
      rw [hsq_eq]
      by_cases hPp : 0 < P u
      · have hQp : 0 < Q u := by have := hP_le_3Q u hu; grind
        dsimp only [klTerm]; simp only [hPp, ↓reduceIte]
        exact pinsker_scalar hPp hQp
      · have hP0 : P u = 0 := by grind
        have hQp : 0 < Q u := by grind
        dsimp only [klTerm]
        have h0lt : ¬ ((0 : EReal) < 0) := by grind
        simp only [hP0, h0lt, ↓reduceIte, zero_add]
        have hneg : ((0 : EReal) - Q u) * (0 - Q u) / Q u = Q u := by
          have hcan := mul_inv_cancel (ne_of_lt hQp).symm
          rw [div_eq_mul_inv]; grind
        rw [hneg]
        have h23 : (2 : EReal) / 3 ≤ 1 := by
          have := div_mul_cancel (x := (2 : EReal)) (by grind : (3 : EReal) ≠ 0); grind
        have hm := mul_le_mul_of_nonneg_right h23 (le_of_lt hQp)
        grind
    · dsimp only [b, klTerm]; simp only [hpos, ↓reduceIte, mul_zero]
      have hP0 : P u = 0 := by grind
      have hQ0 : Q u = 0 := by grind
      have h0lt : ¬ ((0 : EReal) < 0) := by grind
      simp only [hP0, hQ0, h0lt, ↓reduceIte]; grind
  -- Identify `∑ (klTerm u - (P u - Q u)) = syrDelta m`
  have hkl_eq : sumRangeR M1 (fun u => klTerm u - (P u - Q u)) = syrDelta m := by
    have hsub : sumRangeR M1 (fun u => klTerm u - (P u - Q u)) =
        sumRangeR M1 klTerm - (sumRangeR M1 P - sumRangeR M1 Q) := by
      have h1 : sumRangeR M1 (fun u => klTerm u - (P u - Q u)) =
          sumRangeR M1 (fun u => klTerm u + (-(P u - Q u))) :=
        sumRangeR_congr fun u _ => by grind
      rw [h1, sumRangeR_add]
      have h2 : sumRangeR M1 (fun u => -(P u - Q u)) = -(sumRangeR M1 P - sumRangeR M1 Q) := by
        have h3 : sumRangeR M1 (fun u => -(P u - Q u)) = sumRangeR M1 (fun u => (-1 : EReal) * (P u + (-1 : EReal) * Q u)) :=
          sumRangeR_congr fun u _ => by grind
        rw [h3, sumRangeR_mul_left, sumRangeR_add, sumRangeR_mul_left]; grind
      rw [h2]; grind
    have hsz : sumRangeR M1 klTerm - ((1 : EReal) - 1) = sumRangeR M1 klTerm := by grind
    rw [hsub, hP_sum, hQ_sum, hsz]
    -- `sumRangeR M1 klTerm = eln 3 - finEnt M1 P + finEnt M (syrProb m) = syrDelta m`
    have hln3_term : sumRangeR M1 klTerm =
        eln 3 - finEnt M1 P + finEnt M (syrProb m) := by
      have hsplit : sumRangeR M1 klTerm =
          sumRangeR M1 (fun u => (if 0 < P u then P u * eln (P u) else 0) +
            (if 0 < P u then -(P u * eln (syrProb m (u % M))) else 0) +
            P u * eln 3) := by
        apply sumRangeR_congr; intro u hu
        by_cases hPp : 0 < P u
        · have hQp : 0 < Q u := by have := hP_le_3Q u hu; grind
          have hμp : 0 < syrProb m (u % M) := by
            have hm := mul_lt_mul_of_pos_right hQp (by grind : (0 : EReal) < 3)
            dsimp only [Q] at hm
            rwa [zero_mul, div_mul_cancel (by grind : (3 : EReal) ≠ 0)] at hm
          dsimp only [klTerm]; simp only [hPp, ↓reduceIte]
          have hln_div : eln (P u / Q u) = eln (P u) - eln (Q u) := eln_div hPp hQp
          have hln_Q : eln (Q u) = eln (syrProb m (u % M)) - eln 3 := eln_div hμp (by grind)
          rw [hln_div, hln_Q]; grind
        · have hP0 : P u = 0 := by have := hP_nn u; grind
          have h0lt : ¬ ((0 : EReal) < 0) := by grind
          dsimp only [klTerm]; simp only [hP0, h0lt, ↓reduceIte, zero_mul]; grind
      rw [hsplit, sumRangeR_add, sumRangeR_add, sumRangeR_mul_right, hP_sum, one_mul]
      have hT1 : sumRangeR M1 (fun u => if 0 < P u then P u * eln (P u) else 0) = -finEnt M1 P := by
        unfold finEnt xlogx; grind
      have hT2 : sumRangeR M1 (fun u => if 0 < P u then -(P u * eln (syrProb m (u % M))) else 0) =
          finEnt M (syrProb m) := by
        have hdecomp : sumRangeR M1 (fun u => if 0 < P u then -(P u * eln (syrProb m (u % M))) else 0) =
            sumRangeR M (fun w => sumRangeR 3 (fun r =>
              if 0 < P (w + r * M) then -(P (w + r * M) * eln (syrProb m ((w + r * M) % M))) else 0)) := by
          rw [hM1_eq, sumRangeR_mul_decomp 3 M, sumRangeR_swap]
        rw [hdecomp]; unfold finEnt xlogx
        have hneg : -sumRangeR M (fun w => if 0 < syrProb m w then syrProb m w * eln (syrProb m w) else 0) =
            sumRangeR M (fun w => -(if 0 < syrProb m w then syrProb m w * eln (syrProb m w) else 0)) := by
          have h1 : sumRangeR M (fun w => -(if 0 < syrProb m w then syrProb m w * eln (syrProb m w) else 0)) =
              sumRangeR M (fun w => (-1 : EReal) * (if 0 < syrProb m w then syrProb m w * eln (syrProb m w) else 0)) :=
            sumRangeR_congr fun _ _ => by grind
          rw [h1, sumRangeR_mul_left]; grind
        rw [hneg]
        apply sumRangeR_congr; intro w hw
        have hmod : ∀ r, (w + r * M) % M = w := fun r => by
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hw]
        have hmarg := syrProb_marginal m w hw
        by_cases hμp : 0 < syrProb m w
        · simp only [hμp, ↓reduceIte]
          have hinner : sumRangeR 3 (fun r =>
              if 0 < P (w + r * M) then -(P (w + r * M) * eln (syrProb m ((w + r * M) % M))) else 0) =
              sumRangeR 3 (fun r => P (w + r * M) * (-eln (syrProb m w))) := by
            apply sumRangeR_congr; intro r _
            rw [hmod r]
            by_cases hPp : 0 < P (w + r * M)
            · simp only [hPp, ↓reduceIte]; grind
            · have hP0 : P (w + r * M) = 0 := by have := hP_nn (w + r * M); grind
              have h0lt : ¬ ((0 : EReal) < 0) := by grind
              simp only [hP0, h0lt, ↓reduceIte, zero_mul]
          rw [hinner, sumRangeR_mul_right, hmarg]; grind
        · simp only [hμp, ↓reduceIte]
          have hμ0 : syrProb m w = 0 := by have := syrProb_nonneg m w; grind
          have hzero : ∀ r, r < 3 → P (w + r * M) = 0 := by
            intro r hr
            have hle : P (w + r * M) ≤ sumRangeR 3 (fun j => P (w + j * M)) := by
              rw [sumRangeR_three]
              have h0 := hP_nn (w + 0 * M); have h1 := hP_nn (w + 1 * M); have h2 := hP_nn (w + 2 * M)
              have hc : r = 0 ∨ r = 1 ∨ r = 2 := by omega
              rcases hc with rfl | rfl | rfl <;> grind
            have hnn := hP_nn (w + r * M)
            rw [hmarg, hμ0] at hle; grind
          have hz_sum : sumRangeR 3 (fun r =>
              if 0 < P (w + r * M) then -(P (w + r * M) * eln (syrProb m ((w + r * M) % M))) else 0) =
              sumRangeR 3 (fun _ => 0) := by
            apply sumRangeR_congr; intro r hr
            have h0 := hzero r hr; have hnp : ¬ (0 < P (w + r * M)) := by grind
            simp only [hnp, ↓reduceIte]
          rw [hz_sum, sumRangeR_const, mul_zero]; grind
      rw [hT1, hT2]; grind
    rw [hln3_term, syrDelta_eq m]
    dsimp only [M1, M, P]; grind
  -- Combine Cauchy-Schwarz with `hbb_le` and `hkl_eq`!
  have hcs := sumRangeR_cauchy_schwarz M1 a b
  rw [hab_eq, haa_eq] at hcs
  rw [hkl_eq] at hbb_le
  have hsq_eq : (syrShellTV m) ^ 2 = syrShellTV m * syrShellTV m := by
    change ((1 : EReal) * syrShellTV m) * syrShellTV m = _; rw [one_mul]
  rw [hsq_eq]
  have h3can := div_mul_cancel (x := (2 : EReal)) (by grind : (3 : EReal) ≠ 0)
  have hm3 := mul_le_mul_of_nonneg_left hbb_le (by grind : (0 : EReal) ≤ 3)
  grind

private theorem syrShellTV_poly_of_exp (A : Nat)
    (h : ∃ C0 : EReal, 0 < C0 ∧ ∀ m : Nat, 1 ≤ m → (syrDelta (m - 1)) ^ A * ofNat m ≤ C0) :
    ∃ C : EReal, 0 < C ∧ ∀ m : Nat, (syrShellTV m) ^ (2 * A) * ofNat (m + 1) ≤ C := by
  obtain ⟨C0, hC0, hdec⟩ := h
  let C : EReal := (3 : EReal) ^ A * C0
  have hC_pos : 0 < C := mul_pos (pow_pos (by grind : (0 : EReal) < 3) A) hC0
  refine ⟨C, hC_pos, fun m => ?_⟩
  have h1 := syrShellTV_sq_le_three_syrDelta m
  have h2 := pow_le_pow_left_sp (pow_nonneg (syrShellTV_nonneg m) 2) h1 A
  rw [pow_mul_sp, mul_pow_sp] at h2
  have h3 := hdec (m + 1) (by omega)
  have hsub : m + 1 - 1 = m := by omega
  rw [hsub] at h3
  have hm_mul := mul_le_mul_of_nonneg_right h2 (ofNat_nonneg (m + 1))
  have h4 := mul_le_mul_of_nonneg_left h3 (pow_nonneg (by grind : (0 : EReal) ≤ 3) A)
  dsimp only [C]; grind

/-- **HEADLINE THEOREM (Unconditional Polynomial Power-Law Total-Variation Mixing of 3-adic Shells)**:
    There exists an explicit integer exponent `K` (`1 ≤ K ≤ 4000000`) and `C > 0` such that
    `(syrShellTV m) ^ K * (m + 1) ≤ C` for all `m`, and `syrShellTV m → 0` as `m → ∞`! -/
theorem syrShellTV_poly_decay_unconditional :
    ∃ K : Nat, 1 ≤ K ∧ K ≤ 4000000 ∧ ∃ C : EReal, 0 < C ∧ ∀ m : Nat,
      (syrShellTV m) ^ K * ofNat (m + 1) ≤ C := by
  obtain ⟨A, hA1, hA2, C0, hC0, hdec⟩ := syrDelta_poly_decay_unconditional
  obtain ⟨C, hC, hbd⟩ := syrShellTV_poly_of_exp A ⟨C0, hC0, hdec⟩
  exact ⟨2 * A, by omega, by omega, C, hC, hbd⟩

private theorem syrShellTV_vanishes_of_exp (K : Nat)
    (h : ∃ C : EReal, 0 < C ∧ ∀ m : Nat, (syrShellTV m) ^ K * ofNat (m + 1) ≤ C) :
    ∀ ε : EReal, 0 < ε → ∃ M : Nat, ∀ m : Nat, M ≤ m → syrShellTV m < ε := by
  intro ε hε
  obtain ⟨C, _, hdec⟩ := h
  obtain ⟨M, hM⟩ := exists_nat_gt (C / (ε ^ K))
  refine ⟨M, fun m hm => ?_⟩
  apply Classical.byContradiction
  intro hnot
  have hge : ε ≤ syrShellTV m := by grind
  have hpow := pow_le_pow_left_sp (le_of_lt hε) hge K
  have hbd := hdec m
  have hεp : 0 < ε ^ K := pow_pos hε K
  have hMlt : C / (ε ^ K) < ofNat (m + 1) := by
    have h1 : ofNat M ≤ ofNat m := ofNat_le_iff.mpr hm
    have h2 : ofNat m < ofNat (m + 1) := by rw [ofNat_add, ofNat_one]; grind
    exact lt_trans hM (lt_of_le_of_lt h1 h2)
  have hmul := mul_lt_mul_of_pos_left hMlt hεp
  rw [mul_comm (ε ^ K) (C / _), div_mul_cancel (ne_of_lt hεp).symm] at hmul
  have hle2 := le_trans (mul_le_mul_of_nonneg_right hpow (ofNat_nonneg (m + 1))) hbd
  grind

theorem syrShellTV_vanishes :
    ∀ ε : EReal, 0 < ε → ∃ M : Nat, ∀ m : Nat, M ≤ m → syrShellTV m < ε := by
  obtain ⟨K, _, _, C, hC, hbd⟩ := syrShellTV_poly_decay_unconditional
  exact syrShellTV_vanishes_of_exp K ⟨C, hC, hbd⟩

/-! ### Part 2: Exact Sharp `L^p` Multifractal Phase Transition at `p_crit = 2` -/

/-- Extended non-negative real power `x^p` (defined as `0` at `x = 0` for `p > 0`). -/
noncomputable def rpow0 (x p : EReal) : EReal :=
  if 0 < x then rpow x p else 0

private theorem rpow0_nonneg (x p : EReal) : 0 ≤ rpow0 x p := by
  unfold rpow0; split; exact le_of_lt (rpow_pos x p); exact le_refl 0

private theorem rpow0_mul_pos {c x p : EReal} (hc : 0 < c) (hx : 0 ≤ x) :
    rpow0 (c * x) p = rpow c p * rpow0 x p := by
  unfold rpow0
  by_cases hxp : 0 < x
  · have hcx : 0 < c * x := mul_pos hc hxp
    simp only [hxp, hcx, ↓reduceIte]
    exact rpow_mul_base hc hxp p
  · have hx0 : x = 0 := by grind
    have hncx : ¬ (0 < c * x) := by rw [hx0, mul_zero]; grind
    simp only [hxp, hncx, ↓reduceIte, mul_zero]

/-- Superadditivity of `x ↦ x^p` for `p ≥ 1` and `x, y ≥ 0`: `x^p + y^p ≤ (x + y)^p`. -/
theorem rpow0_add_ge {x y p : EReal} (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 1 ≤ p) :
    rpow0 x p + rpow0 y p ≤ rpow0 (x + y) p := by
  by_cases hxp : 0 < x
  · by_cases hyp : 0 < y
    · have hs : 0 < x + y := by grind
      unfold rpow0; simp only [hxp, hyp, hs, ↓reduceIte]
      have htx_pos : 0 < x / (x + y) := div_pos hxp hs
      have hty_pos : 0 < y / (x + y) := div_pos hyp hs
      have htx_le1 : x / (x + y) ≤ 1 := by rw [div_le_iff hs]; grind
      have hty_le1 : y / (x + y) ≤ 1 := by rw [div_le_iff hs]; grind
      have hpow_le_self : ∀ t : EReal, 0 < t → t ≤ 1 → rpow t p ≤ t := by
        intro t ht ht1
        have hlnt : eln t ≤ 0 := by rw [← eln_one]; exact eln_mono ht ht1
        have h1 : p * eln t ≤ 1 * eln t := by
          have := mul_le_mul_of_nonneg_left (by grind : 0 ≤ p - 1) (by grind : 0 ≤ -eln t); grind
        have h2 : rpow t p ≤ rpow t 1 := eexp_mono h1
        rwa [rpow_one ht] at h2
      have hx_eq : rpow x p = rpow (x + y) p * rpow (x / (x + y)) p := by
        rw [← rpow_mul_base hs htx_pos p, mul_comm (x + y), div_mul_cancel (ne_of_lt hs).symm]
      have hy_eq : rpow y p = rpow (x + y) p * rpow (y / (x + y)) p := by
        rw [← rpow_mul_base hs hty_pos p, mul_comm (x + y), div_mul_cancel (ne_of_lt hs).symm]
      have hsum_t : x / (x + y) + y / (x + y) = 1 := by
        rw [div_eq_mul_inv, div_eq_mul_inv, ← add_mul, mul_inv_cancel (ne_of_lt hs).symm]
      have h1 := hpow_le_self _ htx_pos htx_le1
      have h2 := hpow_le_self _ hty_pos hty_le1
      have hsum_le : rpow (x / (x + y)) p + rpow (y / (x + y)) p ≤ 1 := by grind
      have hm := mul_le_mul_of_nonneg_left hsum_le (le_of_lt (rpow_pos (x + y) p))
      rw [hx_eq, hy_eq, ← mul_add]; rwa [mul_one] at hm
    · have hy0 : y = 0 := by grind
      rw [hy0, add_zero]; unfold rpow0
      simp only [show ¬ ((0 : EReal) < 0) by grind, ↓reduceIte, add_zero]; exact le_refl _
  · have hx0 : x = 0 := by grind
    rw [hx0, zero_add]; unfold rpow0
    simp only [show ¬ ((0 : EReal) < 0) by grind, ↓reduceIte, zero_add]; exact le_refl _

/-- Normalized 3-adic `L^p` Syracuse energy `3^{m(p-1)} ∑_{u < 3^m} μ_m(u)^p`. -/
noncomputable def syrLpEnergy (p : EReal) (m : Nat) : EReal :=
  rpow (ofNat (3 ^ m)) (p - 1) * sumRangeR (3 ^ m) (fun u => rpow0 (syrProb m u) p)

theorem syrLpEnergy_zero (p : EReal) : syrLpEnergy p 0 = 1 := by
  unfold syrLpEnergy
  rw [Nat.pow_zero, ofNat_one, sumRangeR_succ, sumRangeR_zero, zero_add]
  have h1 : rpow 1 (p - 1) = 1 := by unfold rpow; rw [eln_one, mul_zero, eexp_zero]
  have h2 : syrProb 0 0 = 1 := by rw [syrProb_zero_eq]; simp
  have h3 : rpow0 1 p = 1 := by
    unfold rpow0; simp only [show (0 : EReal) < 1 by grind, ↓reduceIte]
    unfold rpow; rw [eln_one, mul_zero, eexp_zero]
  rw [h1, h2, h3, one_mul]

/-- **Exact 1-Step `L^p` Lower-Bound Recurrence for ALL `p > 1`**:
    `syrLpEnergy p (m + 1) ≥ (3^(p - 1) / (2^p - 1)) * syrLpEnergy p m`. -/
theorem syrLpEnergy_lower_step {p : EReal} (hp : 1 < p) (m : Nat) :
    (rpow 3 (p - 1) / (rpow 2 p - 1)) * syrLpEnergy p m ≤ syrLpEnergy p (m + 1) := by
  let S1 := sumRangeR (3 ^ (m + 1)) (fun u => rpow0 (syrProb (m + 1) u) p)
  let S0 := sumRangeR (3 ^ m) (fun w => rpow0 (syrProb m w) p)
  have h2p_gt1 : 1 < rpow 2 p := by
    unfold rpow; rw [← eexp_zero]
    have hln2 : 0 < eln 2 := by rw [← eln_one]; exact eln_strictMono (by grind) (by grind)
    exact eexp_strictMono (mul_pos (by grind) hln2)
  have hhalf_pos : (0 : EReal) < (1 : EReal) / 2 := div_pos (by grind) (by grind)
  -- Pointwise superadditivity on `syrProb_two_term`!
  have hpt : ∀ u, u < 3 ^ (m + 1) →
      rpow ((1 : EReal) / 2) p * rpow0 (syrProb (m + 1) ((2 * u) % 3 ^ (m + 1))) p +
      rpow ((1 : EReal) / 2) p * (if ((2 * u) % 3 ^ (m + 1)) % 3 = 1 then
          rpow0 (syrProb m (((2 * u) % 3 ^ (m + 1)) / 3)) p else 0) ≤
      rpow0 (syrProb (m + 1) u) p := by
    intro u _
    rw [syrProb_two_term m u]
    have hA_nn : 0 ≤ ((1 : EReal) / 2) * syrProb (m + 1) ((2 * u) % 3 ^ (m + 1)) :=
      mul_nonneg (le_of_lt hhalf_pos) (syrProb_nonneg _ _)
    have hB_nn : 0 ≤ ((1 : EReal) / 2) *
        (if ((2 * u) % 3 ^ (m + 1)) % 3 = 1 then syrProb m (((2 * u) % 3 ^ (m + 1)) / 3) else 0) := by
      apply mul_nonneg (le_of_lt hhalf_pos); split; exact syrProb_nonneg _ _; exact le_refl 0
    have hsup := rpow0_add_ge hA_nn hB_nn (le_of_lt hp)
    rw [rpow0_mul_pos hhalf_pos (syrProb_nonneg _ _)] at hsup
    rw [rpow0_mul_pos hhalf_pos (by split; exact syrProb_nonneg _ _; exact le_refl 0)] at hsup
    have hite : rpow0 (if ((2 * u) % 3 ^ (m + 1)) % 3 = 1 then syrProb m (((2 * u) % 3 ^ (m + 1)) / 3) else 0) p =
        (if ((2 * u) % 3 ^ (m + 1)) % 3 = 1 then rpow0 (syrProb m (((2 * u) % 3 ^ (m + 1)) / 3)) p else 0) := by
      split
      · rfl
      · unfold rpow0; simp only [show ¬ ((0 : EReal) < 0) by grind, ↓reduceIte]
    rwa [hite] at hsup
  have hsum := sumRangeR_le hpt
  rw [sumRangeR_add, sumRangeR_mul_left, sumRangeR_mul_left] at hsum
  -- Bijection 1: `u ↦ (2 * u) % 3^(m+1)`
  have hbij1 : sumRangeR (3 ^ (m + 1)) (fun u => rpow0 (syrProb (m + 1) ((2 * u) % 3 ^ (m + 1))) p) = S1 := by
    have h := sumRangeR_mul_two_pow_bij m 1 (fun v => rpow0 (syrProb (m + 1) v) p)
    simpa only [Nat.pow_one] using h
  -- Bijection 2: `u ↦ (2 * u) % 3^(m+1)` followed by `v = 3*w + 1`!
  have hbij2 : sumRangeR (3 ^ (m + 1)) (fun u =>
      if ((2 * u) % 3 ^ (m + 1)) % 3 = 1 then rpow0 (syrProb m (((2 * u) % 3 ^ (m + 1)) / 3)) p else 0) = S0 := by
    have h1 := sumRangeR_mul_two_pow_bij m 1 (fun v => if v % 3 = 1 then rpow0 (syrProb m (v / 3)) p else 0)
    simp only [Nat.pow_one] at h1
    rw [h1, show 3 ^ (m + 1) = 3 * 3 ^ m by rw [Nat.pow_succ, Nat.mul_comm], sumRangeR_mul3_split]
    apply sumRangeR_congr; intro w _
    have h0 : (3 * w) % 3 = 0 := by omega
    have h1' : (3 * w + 1) % 3 = 1 := by omega
    have h2 : (3 * w + 2) % 3 = 2 := by omega
    have hd : (3 * w + 1) / 3 = w := by omega
    simp only [h0, h1', h2, hd, ↓reduceIte, show (0 : Nat) ≠ 1 by decide, show (2 : Nat) ≠ 1 by decide,
      zero_add, add_zero]
  rw [hbij1, hbij2] at hsum
  -- Solve `(1 - 2^(-p)) * S1 ≥ 2^(-p) * S0`, i.e., `S1 ≥ S0 / (2^p - 1)`!
  have hhalf_p : rpow ((1 : EReal) / 2) p = inv (rpow 2 p) := by
    unfold rpow; rw [← eexp_neg, div_eq_mul_inv, one_mul, eln_inv (by grind : (0 : EReal) < 2)]; grind
  rw [hhalf_p] at hsum
  have h2p_pos : 0 < rpow 2 p := rpow_pos 2 p
  have hmul2p := mul_le_mul_of_nonneg_left hsum (le_of_lt h2p_pos)
  have hcan2p := mul_inv_cancel (ne_of_lt h2p_pos).symm
  rw [mul_add, ← mul_assoc, ← mul_assoc, hcan2p, one_mul, one_mul] at hmul2p
  have hS_step : S0 ≤ (rpow 2 p - 1) * S1 := by grind
  have hS_div : S0 / (rpow 2 p - 1) ≤ S1 := by
    rw [div_le_iff (by grind : 0 < rpow 2 p - 1)]; rwa [mul_comm] at hS_step
  -- Multiply by `rpow (ofNat (3^(m+1))) (p - 1) = rpow 3 (p - 1) * rpow (ofNat (3^m)) (p - 1)`!
  unfold syrLpEnergy
  have h3pow_eq : rpow (ofNat (3 ^ (m + 1))) (p - 1) =
      rpow 3 (p - 1) * rpow (ofNat (3 ^ m)) (p - 1) := by
    rw [Nat.pow_succ, Nat.mul_comm, ofNat_mul]
    have h3 : ofNat 3 = (3 : EReal) := rfl; rw [h3]
    exact rpow_mul_base (by grind) (ofNat_pos (pow3_pos_sp m)) (p - 1)
  rw [h3pow_eq]
  have hm := mul_le_mul_of_nonneg_left hS_div
    (mul_nonneg (le_of_lt (rpow_pos 3 (p - 1))) (le_of_lt (rpow_pos (ofNat (3 ^ m)) (p - 1))))
  dsimp only [S0, S1] at hm
  simp only [div_eq_mul_inv] at hm ⊢; grind

private theorem lt_div_iff_sp {a b c : EReal} (hc : 0 < c) : a < b / c ↔ a * c < b := by
  constructor
  · intro h
    have hm := mul_lt_mul_of_pos_right h hc
    rwa [div_mul_cancel (ne_of_lt hc).symm] at hm
  · intro h
    have hm := mul_lt_mul_of_pos_right h (inv_pos hc)
    have hcan := mul_inv_cancel (ne_of_lt hc).symm
    rw [div_eq_mul_inv]; grind

/-- **HEADLINE THEOREM (Exact Sharp `L^p` Exponential Blowup Above `p_crit = 2`)**:
    For **EVERY** real `p > 2`, the branching ratio `λ(p) = 3^(p - 1) / (2^p - 1)` is
    strictly greater than `1`, and the normalized 3-adic Syracuse `L^p` energy blows up
    exponentially: `syrLpEnergy p m ≥ λ(p) ^ m` for all `m : Nat`! -/
theorem syrLpEnergy_exp_blowup_above_two {p : EReal} (hp : 2 < p) :
    1 < rpow 3 (p - 1) / (rpow 2 p - 1) ∧
    ∀ m : Nat, (rpow 3 (p - 1) / (rpow 2 p - 1)) ^ m ≤ syrLpEnergy p m := by
  have hx : 0 < p - 2 := by grind
  have h2p_gt1 : 1 < rpow 2 p := by
    unfold rpow; rw [← eexp_zero]
    have hln2 : 0 < eln 2 := by rw [← eln_one]; exact eln_strictMono (by grind) (by grind)
    exact eexp_strictMono (mul_pos (by grind) hln2)
  have hratio_gt1 : 1 < rpow 3 (p - 1) / (rpow 2 p - 1) := by
    rw [lt_div_iff_sp (by grind : 0 < rpow 2 p - 1), one_mul]
    -- Show `rpow 2 p - 1 < rpow 3 (p - 1)` via `3 * (3/2)^x + 2^(-x) > 4` for `x = p - 2 > 0`!
    let x := p - 2
    have h3eq : rpow 3 (p - 1) = 3 * rpow 3 x := by
      have : p - 1 = 1 + x := by dsimp only [x]; grind
      rw [this, rpow_add, rpow_one (by grind : (0 : EReal) < 3)]
    have h2eq : rpow 2 p = 4 * rpow 2 x := by
      have : p = 2 + x := by dsimp only [x]; grind
      rw [this, rpow_add]
      have h22 : rpow 2 2 = 4 := by
        have h1 : rpow 2 (ofNat 2) = (2 : EReal) ^ 2 := rpow_nat (by grind : (0 : EReal) < 2) 2
        have h2 : (2 : EReal) ^ 2 = 4 := by change ((1 : EReal) * 2) * 2 = 4; grind
        exact h1.trans h2
      rw [h22]
    rw [h3eq, h2eq]
    have h2x_pos : 0 < rpow 2 x := rpow_pos 2 x
    -- Multiply `3 * (3/2)^x + 2^(-x) > 4` by `2^x > 0`!
    have hln32 : eln ((3 : EReal) / 2) = eln 3 - eln 2 := eln_div (by grind) (by grind)
    have h32_eq : rpow 3 x * inv (rpow 2 x) = eexp (x * eln ((3 : EReal) / 2)) := by
      unfold rpow; rw [← eexp_neg, ← eexp_add, hln32]; congr 1; grind
    have hinv2x : inv (rpow 2 x) = eexp (-(x * eln 2)) := by unfold rpow; rw [← eexp_neg]
    have h1 := one_add_le_eexp (x * eln ((3 : EReal) / 2))
    have h2 := one_add_le_eexp (-(x * eln 2))
    have h2716 : 0 < 3 * eln ((3 : EReal) / 2) - eln 2 := by
      have hln27 : eln ((27 : EReal) / 16) = 3 * eln ((3 : EReal) / 2) - eln 2 := by
        have h1' : (27 : EReal) / 16 = ((3 : EReal) / 2) ^ 3 / 2 := by
          have h2ne : (2 : EReal) ≠ 0 := by grind
          have h16ne : (16 : EReal) ≠ 0 := by grind
          have hinv2 := mul_inv_cancel h2ne
          have hinv16 := mul_inv_cancel h16ne
          have hp3 : ((3 : EReal) / 2) ^ 3 = ((3 : EReal) / 2) * ((3 : EReal) / 2) * ((3 : EReal) / 2) := by
            change ((1 : EReal) * ((3 : EReal) / 2)) * _ * _ = _; rw [one_mul]
          rw [hp3]
          have hmul : (16 : EReal) * ((27 : EReal) / 16) =
              (16 : EReal) * (((3 : EReal) / 2) * ((3 : EReal) / 2) * ((3 : EReal) / 2) / 2) := by
            simp only [div_eq_mul_inv]; grind
          have hm := congrArg (· * inv (16 : EReal)) hmul
          have hinv16' := inv_mul_cancel h16ne; grind
        rw [h1', eln_div (pow_pos (div_pos (by grind) (by grind)) 3) (by grind)]
        have h3nat : eln (((3 : EReal) / 2) ^ 3) = 3 * eln ((3 : EReal) / 2) := by
          rw [← rpow_nat (div_pos (by grind) (by grind)) 3]
          unfold rpow; rw [eln_eexp]; rfl
        rw [h3nat]
      rw [← hln27, ← eln_one]
      have hgt1 : (1 : EReal) < (27 : EReal) / 16 := by rw [lt_div_iff_sp (by grind : (0 : EReal) < 16)]; grind
      exact eln_strictMono (by grind) hgt1
    have hstrict : (4 : EReal) < 3 * (rpow 3 x * inv (rpow 2 x)) + inv (rpow 2 x) := by
      rw [h32_eq, hinv2x]
      have hprod_pos : 0 < x * (3 * eln ((3 : EReal) / 2) - eln 2) := mul_pos hx h2716
      grind
    have hmul := mul_lt_mul_of_pos_right hstrict h2x_pos
    have hcan := inv_mul_cancel (ne_of_lt h2x_pos).symm
    rw [add_mul, mul_assoc 3, mul_assoc (rpow 3 x), hcan, mul_one] at hmul
    grind
  refine ⟨hratio_gt1, fun m => ?_⟩
  induction m with
  | zero => rw [syrLpEnergy_zero]; exact le_refl 1
  | succ m ih =>
    have hstep := syrLpEnergy_lower_step (by grind : 1 < p) m
    have hpos : 0 ≤ rpow 3 (p - 1) / (rpow 2 p - 1) := le_of_lt (lt_trans (by grind : (0 : EReal) < 1) hratio_gt1)
    have hm := mul_le_mul_of_nonneg_left ih hpos
    change (rpow 3 (p - 1) / (rpow 2 p - 1)) ^ m * (rpow 3 (p - 1) / (rpow 2 p - 1)) ≤ _
    rw [mul_comm] at hm
    exact le_trans hm hstep

/-! ### Part 3: Unconditional Sub-Polynomial `n^{o(1)}` Natural Density One & Natural-Density Tao Equivalence -/

private def findGePow (E n : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | fuel + 1, acc => if n ≤ acc ^ E then acc else findGePow E n fuel (acc + 1)

private theorem findGePow_ge (E n fuel acc : Nat) (hreach : n ≤ (acc + fuel) ^ E) :
    n ≤ (findGePow E n fuel acc) ^ E := by
  induction fuel generalizing acc with
  | zero => simpa only [findGePow, Nat.add_zero] using hreach
  | succ fuel ih =>
    unfold findGePow
    split
    · assumption
    · exact ih (acc + 1) (by rwa [show acc + 1 + fuel = acc + (fuel + 1) by omega])

private theorem findGePow_minimal (E n fuel acc : Nat)
    (hprev : ∀ y, y < acc → y ^ E < n) :
    ∀ y, y < findGePow E n fuel acc → y ^ E < n := by
  induction fuel generalizing acc with
  | zero => exact hprev
  | succ fuel ih =>
    unfold findGePow
    split
    · exact hprev
    · next hnot =>
      apply ih (acc + 1)
      intro y hy
      by_cases hlt : y < acc
      · exact hprev y hlt
      · have heq : y = acc := by omega
        subst heq; omega

private def natCeilRoot (E n : Nat) : Nat := findGePow E n n 0

private theorem nat_le_pow_self (n E : Nat) (hE : 1 ≤ E) : n ≤ n ^ E := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ n =>
    have h1 : 1 ≤ n + 1 := by omega
    calc n + 1 = (n + 1) ^ 1 := (Nat.pow_one _).symm
      _ ≤ (n + 1) ^ E := Nat.pow_le_pow_right h1 hE

private theorem natCeilRoot_spec (E n : Nat) (hE : 1 ≤ E) (hn : 1 ≤ n) :
    1 ≤ natCeilRoot E n ∧ n ≤ (natCeilRoot E n) ^ E ∧ (natCeilRoot E n - 1) ^ E < n := by
  have hge : n ≤ (natCeilRoot E n) ^ E := by
    unfold natCeilRoot
    exact findGePow_ge E n n 0 (by rw [Nat.zero_add]; exact nat_le_pow_self n E hE)
  have hpos : 1 ≤ natCeilRoot E n := by
    apply Classical.byContradiction
    intro h0
    have hz : natCeilRoot E n = 0 := by omega
    rw [hz, Nat.zero_pow (by omega)] at hge; omega
  have hmin := findGePow_minimal E n n 0 (fun y hy => by omega) (natCeilRoot E n - 1) (by unfold natCeilRoot at hpos ⊢; omega)
  exact ⟨hpos, hge, hmin⟩

private theorem le_of_pow_le_pow_sp {a b E : Nat} (hE : 1 ≤ E) (h : a ^ E ≤ b ^ E) : a ≤ b := by
  apply Classical.byContradiction
  intro hgt
  have hlt : b < a := by omega
  have hp : b ^ E < a ^ E := by
    clear h
    induction E with
    | zero => omega
    | succ E ih =>
      by_cases h0 : E = 0
      · subst h0; simpa only [Nat.zero_add, Nat.pow_one] using hlt
      · have ih' := ih (by omega)
        rw [Nat.pow_succ b E, Nat.pow_succ a E]
        have h1 : b ^ E * b ≤ a ^ E * b := Nat.mul_le_mul_right b (Nat.le_of_lt ih')
        have h2 : a ^ E * b < a ^ E * a := Nat.mul_lt_mul_of_pos_left hlt (Nat.pow_pos (by omega))
        exact Nat.lt_of_le_of_lt h1 h2
  omega

/-- Helper: count of indices `k < n` with `S k ≤ n`, using explicit decidable `Nat.ble`. -/
private def stepCount (S : Nat → Nat) (n : Nat) : Nat :=
  sumRange n (fun k => if decide (S k ≤ n) then 1 else 0)

private theorem sumRange_congr_sp {N : Nat} {f g : Nat → Nat}
    (h : ∀ k, k < N → f k = g k) : sumRange N f = sumRange N g := by
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [sumRange, ih (fun k hk => h k (by omega)), h N (by omega)]

private theorem sumRange_le_sp {N : Nat} {f g : Nat → Nat}
    (h : ∀ k, k < N → f k ≤ g k) : sumRange N f ≤ sumRange N g := by
  induction N with
  | zero => exact Nat.le_refl 0
  | succ N ih =>
    simp only [sumRange]
    exact Nat.add_le_add (ih fun k hk => h k (by omega)) (h N (by omega))

private theorem sumRange_const_sp (N c : Nat) : sumRange N (fun _ => c) = N * c := by
  induction N with
  | zero => rw [Nat.zero_mul]; rfl
  | succ N ih => simp only [sumRange, ih, Nat.succ_mul]

private theorem sumRange_add_sp (A B : Nat) (f : Nat → Nat) :
    sumRange (A + B) f = sumRange A f + sumRange B (fun j => f (A + j)) := by
  induction B with
  | zero => rw [Nat.add_zero]; rfl
  | succ B ih =>
    rw [show A + (B + 1) = (A + B) + 1 by omega]
    simp only [sumRange, ih, Nat.add_assoc]

private theorem stepCount_mono (S : Nat → Nat) {a b : Nat} (hab : a ≤ b) :
    stepCount S a ≤ stepCount S b := by
  unfold stepCount
  rw [show b = a + (b - a) by omega, sumRange_add_sp]
  have h1 : sumRange a (fun k => if decide (S k ≤ a) then 1 else 0) ≤
      sumRange a (fun k => if decide (S k ≤ a + (b - a)) then 1 else 0) := by
    apply sumRange_le_sp; intro k _
    by_cases h : S k ≤ a
    · simp only [decide_eq_true h, decide_eq_true (show S k ≤ a + (b - a) by omega), ↓reduceIte]
      exact Nat.le_refl 1
    · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte]; exact Nat.zero_le _
  omega

private theorem stepCount_le_self (S : Nat → Nat) (n : Nat) : stepCount S n ≤ n := by
  unfold stepCount
  calc sumRange n (fun k => if decide (S k ≤ n) then 1 else 0)
      ≤ sumRange n (fun _ => 1) := sumRange_le_sp fun k _ => by split <;> omega
    _ = n := by rw [sumRange_const_sp, Nat.mul_one]

private theorem stepCount_ge_of_mono (S : Nat → Nat)
    (hmono : ∀ a b, a ≤ b → S a ≤ S b) (m n : Nat) (hmn : m ≤ n) (hSm : ∀ k, k < m → S k ≤ n) :
    m ≤ stepCount S n := by
  unfold stepCount
  rw [show n = m + (n - m) by omega, sumRange_add_sp]
  have hfirst : sumRange m (fun k => if decide (S k ≤ m + (n - m)) then 1 else 0) = m := by
    have hc : sumRange m (fun k => if decide (S k ≤ m + (n - m)) then 1 else 0) =
        sumRange m (fun _ => 1) := by
      apply sumRange_congr_sp; intro k hk
      have hle : S k ≤ m + (n - m) := by have := hSm k hk; omega
      simp only [decide_eq_true hle, ↓reduceIte]
    rw [hc, sumRange_const_sp, Nat.mul_one]
  have _ := hmono
  omega

private theorem stepCount_le_of_lt (S : Nat → Nat)
    (hmono : ∀ a b, a ≤ b → S a ≤ S b) (m n : Nat) (hlt : n < S m) :
    stepCount S n ≤ m := by
  by_cases hnm : n ≤ m
  · exact Nat.le_trans (stepCount_le_self S n) hnm
  · unfold stepCount
    rw [show n = m + (n - m) by omega, sumRange_add_sp]
    have h1 : sumRange m (fun k => if decide (S k ≤ m + (n - m)) then 1 else 0) ≤ m := by
      calc sumRange m (fun k => if decide (S k ≤ m + (n - m)) then 1 else 0)
          ≤ sumRange m (fun _ => 1) := sumRange_le_sp fun k _ => by split <;> omega
        _ = m := by rw [sumRange_const_sp, Nat.mul_one]
    have h2 : sumRange (n - m) (fun j => if decide (S (m + j) ≤ m + (n - m)) then 1 else 0) = 0 := by
      have hc : sumRange (n - m) (fun j => if decide (S (m + j) ≤ m + (n - m)) then 1 else 0) =
          sumRange (n - m) (fun _ => 0) := by
        apply sumRange_congr_sp; intro j _
        have hbig : ¬ (S (m + j) ≤ m + (n - m)) := by
          have := hmono m (m + j) (by omega); omega
        simp only [decide_eq_false hbig, Bool.false_eq_true, ↓reduceIte]
      rw [hc, sumRange_const_sp, Nat.mul_zero]
    omega


/-- Natural-density version of `UniformBoundedOrbitMinTail`:
    for every `M ≥ 1`, there exists `B` such that `{n : ∀ k, B ≤ T^[k](n)}` has upper natural
    density `≤ 1 / M`. -/
def UniformNatBoundedOrbitMinTail : Prop :=
  ∀ M ≥ 1, ∃ B, ∃ X0, ∀ X ≥ X0,
    M * countPred (fun n => ∀ k, B ≤ iter T k n) X ≤ X

/-- **Exact Natural-Density Diagonalization Equivalence**:
    Tao's open arbitrary-growth natural-density conjecture
    (`∀ f → ∞, {n : ∃ k, T^[k](n) < f(n)}` has natural density 1)
    is **logically equivalent** to `UniformNatBoundedOrbitMinTail`. -/
theorem nat_arbitrary_growth_iff_uniform_tail :
    (∀ f : Nat → Nat, (∀ B, ∃ N0, ∀ n ≥ N0, B ≤ f n) →
      ∀ M ≥ 1, ∃ X0, ∀ X ≥ X0, M * countPred (fun n => ∀ k, f n ≤ iter T k n) X ≤ X) ↔
    UniformNatBoundedOrbitMinTail := by
  constructor
  · intro hAll
    apply Classical.byContradiction
    intro hnot
    unfold UniformNatBoundedOrbitMinTail at hnot
    have hexM : ∃ M, M ≥ 1 ∧ ∀ B X0, ∃ X, X ≥ X0 ∧
        X < M * countPred (fun n => ∀ k, B ≤ iter T k n) X :=
      Classical.byContradiction fun hnoM => hnot fun M hM =>
        Classical.byContradiction fun hnoB => hnoM ⟨M, hM, fun B X0 =>
          Classical.byContradiction fun hnoX => hnoB ⟨B, X0, fun X hX =>
            Classical.byContradiction fun hgt => hnoX ⟨X, hX, by omega⟩⟩⟩
    obtain ⟨M, hM, hbad⟩ := hexM
    let seq : Nat → Nat :=
      Nat.rec 1 (fun m prev => Classical.choose (hbad (m + 1) (prev + 1)))
    have hseq_step : ∀ m, seq (m + 1) ≥ seq m + 1 ∧
        seq (m + 1) < M * countPred (fun n => ∀ k, m + 1 ≤ iter T k n) (seq (m + 1)) :=
      fun m => Classical.choose_spec (hbad (m + 1) (seq m + 1))
    have hseq_mono : ∀ a b, a ≤ b → seq a ≤ seq b := by
      intro a b hab
      obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
      induction d with
      | zero => exact Nat.le_refl _
      | succ d ih => have := (hseq_step (a + d)).1; rw [← Nat.add_assoc]; omega
    have hseq_ge : ∀ m, m + 1 ≤ seq m := by
      intro m; induction m with
      | zero => exact Nat.le_refl 1
      | succ m ih => have := (hseq_step m).1; omega
    let f : Nat → Nat := fun n => stepCount seq n
    have hf_unb : ∀ B, ∃ N0, ∀ n ≥ N0, B ≤ f n := fun B =>
      ⟨seq B, fun n hn =>
        stepCount_ge_of_mono seq hseq_mono B n (Nat.le_trans (by have := hseq_ge B; omega) hn)
          (fun k hk => Nat.le_trans (hseq_mono k B (by omega)) hn)⟩
    have hf_le : ∀ m n, n < seq (m + 1) → f n ≤ m + 1 := fun m n hlt =>
      stepCount_le_of_lt seq hseq_mono (m + 1) n hlt
    obtain ⟨X1, hX1⟩ := hAll f hf_unb (2 * M) (by omega)
    let m1 := max X1 (2 * M)
    let X' := seq (m1 + 1)
    have hX'_ge : X' ≥ X1 := by
      have h1 := hseq_ge (m1 + 1); dsimp only [X', m1] at *; omega
    have hX'_gt : 2 * M ≤ X' := by
      have h1 := hseq_ge (m1 + 1); dsimp only [X', m1] at *; omega
    have hup' := hX1 X' hX'_ge
    have hlo' := (hseq_step m1).2
    have hcp_le : countPred (fun n => ∀ k, m1 + 1 ≤ iter T k n) X' ≤
        countPred (fun n => ∀ k, f n ≤ iter T k n) X' + 1 := by
      have hX'_pos : 1 ≤ X' := by have := hseq_ge (m1 + 1); dsimp only [X']; omega
      rw [show X' = (X' - 1) + 1 by omega]
      simp only [countPred]
      have hprev : ∀ N, N ≤ X' - 1 →
          countPred (fun n => ∀ k, m1 + 1 ≤ iter T k n) N ≤
          countPred (fun n => ∀ k, f n ≤ iter T k n) N := by
        intro N hN
        induction N with
        | zero => exact Nat.le_refl 0
        | succ N ih =>
          simp only [countPred]
          have h1 := ih (by omega)
          by_cases hp : ∀ k, m1 + 1 ≤ iter T k (N + 1)
          · have hq : ∀ k, f (N + 1) ≤ iter T k (N + 1) := fun k =>
              Nat.le_trans (hf_le m1 (N + 1) (by omega)) (hp k)
            simp only [hp, hq]; omega
          · simp only [hp, ↓reduceIte]; split <;> omega
      have h1 := hprev (X' - 1) (Nat.le_refl _)
      split <;> split <;> omega
    have hmul1 : 2 * M * countPred (fun n => ∀ k, m1 + 1 ≤ iter T k n) X' ≤
        2 * M * countPred (fun n => ∀ k, f n ≤ iter T k n) X' + 2 * M := by
      have := Nat.mul_le_mul_left (2 * M) hcp_le
      rwa [Nat.mul_add, Nat.mul_one] at this
    have hlo2 : 2 * X' < 2 * (M * countPred (fun n => ∀ k, m1 + 1 ≤ iter T k n) X') := by
      dsimp only [X'] at *; omega
    rw [← Nat.mul_assoc] at hlo2
    omega
  · intro hunif f hf_unb M hM
    obtain ⟨B, X1, hX1⟩ := hunif (2 * M) (by omega)
    obtain ⟨N0, hN0⟩ := hf_unb B
    refine ⟨max X1 (2 * M * N0), fun X hX => ?_⟩
    have h1 := hX1 X (Nat.le_trans (Nat.le_max_left _ _) hX)
    have h2 : 2 * M * N0 ≤ X := Nat.le_trans (Nat.le_max_right _ _) hX
    have hsplit : ∀ N, countPred (fun n => ∀ k, f n ≤ iter T k n) N ≤
        N0 + countPred (fun n => ∀ k, B ≤ iter T k n) N := by
      intro N
      induction N with
      | zero => exact Nat.zero_le _
      | succ N ih =>
        simp only [countPred]
        by_cases hlt : N + 1 ≤ N0
        · have hleN : countPred (fun n => ∀ k, f n ≤ iter T k n) (N + 1) ≤ N + 1 := by
            clear ih hlt
            induction (N + 1) with
            | zero => exact Nat.le_refl 0
            | succ r ihr => simp only [countPred]; split <;> omega
          simp only [countPred] at hleN; omega
        · have hgeN : N0 ≤ N + 1 := by omega
          by_cases hp : ∀ k, f (N + 1) ≤ iter T k (N + 1)
          · have hq : ∀ k, B ≤ iter T k (N + 1) := fun k => Nat.le_trans (hN0 (N + 1) hgeN) (hp k)
            simp only [hp, hq]; omega
          · simp only [hp, ↓reduceIte]; split <;> omega
    have hm := Nat.mul_le_mul_left (2 * M) (hsplit X)
    rw [Nat.mul_add] at hm
    have htot : 2 * (M * countPred (fun n => ∀ k, f n ≤ iter T k n) X) ≤ 2 * X := by
      rw [← Nat.mul_assoc]; omega
    exact Nat.le_of_mul_le_mul_left htot (by decide : 0 < 2)

end CollatzMoonshot
