import CollatzMoonshot.ElemLog
import CollatzMoonshot.ElemReal
import CollatzMoonshot.FixedShiftSyracuseShell
import CollatzMoonshot.SuperpolyFourierCore
import CollatzMoonshot.SuperpolySyracuseFourier
import CollatzMoonshot.SuperpolyTiltedAndFixedShift
import CollatzMoonshot.SuperpolyTiltedCore
import CollatzMoonshot.SyracuseFourierDecay

/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

Module: CollatzMoonshot.CriticalTiltedSyracuseFourier
Pure core Lean 4 (zero Mathlib, zero sorry, zero native_decide, zero custom axioms,
zero set_option overrides).

**UNCONDITIONAL CRITICAL-POINT & ALL-BAND (`1/3 ≤ t ≤ 1/2`, INCLUDING `t_crit = 1 - 1/log₂ 3`)
UNIFORM 3-ADIC SYRACUSE FOURIER DECAY VIA ABSORBING STOPPING-TIME PASCAL UNROLLING**

Resolves the exact critical boundary `t_crit = 1 - ln 2 / ln 3 ≈ 0.36907` (where the subcritical
condition `3^P < 2^Q` of `SuperpolyTiltedAndFixedShift` breaks down) by proving 100% unconditionally
that the general real-tilt pair-decoupled Markov upper bound `M_tilt t q R ξ` decays uniformly over
ALL `3 ∤ ξ` across the entire band `1/3 ≤ t ≤ 1/2` (covering subcritical `t = 1/2`, exact critical
`t_crit = 1 - 1/log₂ 3`, and supercritical tilts down to `t = 1/3`!):

1. **Part 1 — Zero-Stirling Binomial Anti-Concentration (`binom_tilt_max_le`, `binom_tilt_window_le_half`)**:
   Elementary Bernoulli-product unimodality proof showing that for every `1/2 ≤ p ≤ 2/3`, `64 ≤ J`,
   and `k ≤ J`:
     `ofNat (binomNat J k) * p^k * (1 - p)^(J - k) ≤ 2 / ofNat (Nat.sqrt J / 4 + 1)`,
   hence every window of `≤ 4 * Δ + 4` integers (`Δ = Nat.sqrt q / 128`, `q ≥ 2^22`, `J ≥ q / 2`)
   carries total `Bin(J, p)` probability `≤ 1 / 2`.

2. **Part 2 — Universal Landing Contraction & Odd-Endpoint Contraction**:
   - `M_tilt_landing_contraction`: for ANY `1/3 ≤ t ≤ 1/2`, `q ≥ 4`, `3 ∤ ξ`, whenever
     `3^(2*q) ≤ 45 * (ξ % 3^(2*q))` and `10 * (ξ % 3^(2*q)) ≤ 9 * 3^(2*q)` (NO `4 ∣` assumption!),
     at most 3 `s = 1` pair-steps (`(9/4)^3 / 45 = 81/320 > 1/4`) force Regime 1 contraction
     `M_tilt t q R ξ ≤ (1 - 1 / 442368) * B`.
   - `H_tilt_odd_endpoint_contraction` & `G_tilt_odd_endpoint_contraction`: at the `s = D` endpoint
     where `u` is odd and `45 * u < 3^(2*q')`, BOTH `H_tilt` and `G_tilt` land directly into
     `M_tilt_landing_contraction` on their leading `(a = 0)` branch, contracting by `1 - 1 / 1769472`.

3. **Part 3 — Absorbing Stopping-Time Pascal Unrolling (`Hit`, `W_stop`, `Phi_tilt_le_W_stop`, `W_stop_le_E_binom`)**:
   Uses the key structural fact that in `Phi_tilt_pascal_step`, the stopping barrier
   `Hit(k, s) :⇔ 3^(2*(q - k/2)) ≤ 45 * (2^(D - s) * u)` can ONLY turn from false to true on the
   `(1 - t)`-branch of an odd `k` step (`H_tilt_step_le`), where the frequency lands directly into
   `M_tilt t (q - k/2 - 1)` inside `[M'/45, M'/10]`!

4. **Part 4 — Universal Critical-Point Decay Profile (`M_tilt_critical_decay_unconditional`)**:
   Strong induction on `q` with pure-`Nat` iterated bit-length profile
   `F_crit q = ρ_crit ^ ((bitLenNat (bitLenNat q) - 6) / 2)` (`ρ_crit = 1 - 1 / 3538944`), proving for EVERY
   `1/3 ≤ t ≤ 1/2` (including `t_crit = 1 - eln 2 / eln 3`), EVERY `q ≥ 1`, EVERY `R`, and EVERY
   `ξ` with `ξ % 3 ≠ 0`:
     `M_tilt t q R ξ ≤ F_crit q`,
   and explicit polylogarithmic decay `(F_crit q) ^ D_crit * eln (ofNat q) ≤ ofNat 128`!
-/


namespace CollatzMoonshot
namespace CriticalTiltedSyracuseFourier

open Classical
open EReal
open ElemTrig
open ElemTrig.EComplex
open SyracuseEntropy
open SyracuseFourierDecay
open FixedShiftSyracuseShell
open SuperpolyFourier
open SuperpolySyracuseFourier
open SuperpolyTilted
open SuperpolyTiltedAndFixedShift

/-! ### Part 0: Elementary Pure-Core `Nat`, `EReal`, and `bitLenNat` Helpers -/

section Part0

private theorem pow3_pos_ct (k : Nat) : 0 < 3 ^ k := Nat.pow_pos (by decide : 0 < 3)
private theorem pow2_pos_ct (k : Nat) : 0 < 2 ^ k := Nat.pow_pos (by decide : 0 < 2)

private theorem pow_nonneg_ct {x : EReal} (hx : 0 ≤ x) (n : Nat) : 0 ≤ x ^ n := by
  induction n with
  | zero => exact le_of_lt zero_lt_one
  | succ k ih => exact mul_nonneg ih hx

private theorem pow_pos_ct {x : EReal} (hx : 0 < x) (n : Nat) : 0 < x ^ n := by
  induction n with
  | zero => exact zero_lt_one
  | succ k ih => exact mul_pos ih hx

private theorem pow_le_pow_ct {x y : EReal} (hx : 0 ≤ x) (hxy : x ≤ y) (n : Nat) :
    x ^ n ≤ y ^ n := by
  induction n with
  | zero => exact le_refl 1
  | succ k ih => exact mul_le_mul ih hxy hx (pow_nonneg_ct (le_trans hx hxy) k)

private theorem pow_anti_ct {x : EReal} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) {a b : Nat} (hab : a ≤ b) :
    x ^ b ≤ x ^ a := by
  have h : b = a + (b - a) := by omega
  rw [h, pow_add_spf]
  have hle : x ^ (b - a) ≤ 1 := by
    have := pow_le_pow_ct hx0 hx1 (b - a)
    have h1 : (1 : EReal) ^ (b - a) = 1 := by
      clear h hab this
      induction (b - a) with
      | zero => rfl
      | succ k ih => change (1 : EReal) ^ k * 1 = 1; rw [ih, EReal.mul_one]
    rwa [h1] at this
  have hm := mul_le_mul_of_nonneg_left hle (pow_nonneg_ct hx0 a)
  rwa [EReal.mul_one] at hm

private theorem pow_two_eq_ct (x : EReal) : x ^ 2 = x * x := by
  change ((1 : EReal) * x) * x = x * x; rw [EReal.one_mul]

private theorem inv_ofNat_pos_ct {n : Nat} (hn : 0 < n) : (0 : EReal) < 1 / ofNat n :=
  div_pos zero_lt_one (ofNat_pos hn)

private theorem half_add_half_eq_one : (1 : EReal) / ofNat 2 + 1 / ofNat 2 = 1 := by
  have h2p : (0 : EReal) < ofNat 2 := ofNat_pos (by decide)
  have hc2 := mul_inv_cancel (ne_of_lt h2p).symm
  have h2e : (ofNat 2 : EReal) = 1 + 1 := by
    change ofNat (1 + 1) = 1 + 1; rw [ofNat_add, ofNat_one]
  rw [div_eq_mul_inv, EReal.one_mul]
  have hadd : (ofNat 2 : EReal).inv + (ofNat 2 : EReal).inv = (1 + 1) * (ofNat 2 : EReal).inv := by grind
  rw [hadd, ← h2e, hc2]

private theorem two_thirds_add_one_third_eq_one :
    (ofNat 2 : EReal) / ofNat 3 + 1 / ofNat 3 = 1 := by
  have h3p : (0 : EReal) < ofNat 3 := ofNat_pos (by decide)
  have hc3 := mul_inv_cancel (ne_of_lt h3p).symm
  have h3e : (ofNat 2 : EReal) + 1 = ofNat 3 := by rw [← ofNat_one, ← ofNat_add]
  rw [div_eq_mul_inv, div_eq_mul_inv]
  have hadd : ofNat 2 * (ofNat 3).inv + 1 * (ofNat 3).inv = (ofNat 2 + 1) * (ofNat 3).inv := by grind
  rw [hadd, h3e, hc3]

private theorem mul_mod3_ne_zero {a b : Nat} (ha : a % 3 ≠ 0) (hb : b % 3 ≠ 0) :
    (a * b) % 3 ≠ 0 := by
  rw [Nat.mul_mod]
  have ha' : a % 3 = 1 ∨ a % 3 = 2 := by omega
  have hb' : b % 3 = 1 ∨ b % 3 = 2 := by omega
  rcases ha' with ha' | ha' <;> rcases hb' with hb' | hb' <;> rw [ha', hb'] <;> decide

private theorem pow_mod3_ne_zero {a : Nat} (ha : a % 3 ≠ 0) (k : Nat) :
    (a ^ k) % 3 ≠ 0 := by
  induction k with
  | zero => rw [Nat.pow_zero]; decide
  | succ k ih => rw [Nat.pow_succ]; exact mul_mod3_ne_zero ih ha

private theorem inv2Pow3_mod3_ne_zero {q : Nat} (hq : 1 ≤ q) :
    (inv2Pow3 (2 * q - 1)) % 3 ≠ 0 := by
  have h2 := two_mul_inv2Pow3_mod (2 * q - 1)
  rw [show 2 * q - 1 + 1 = 2 * q by omega] at h2
  have hdiv : 3 ∣ 3 ^ (2 * q) := ⟨3 ^ (2 * q - 1), by
    conv => lhs; rw [show 2 * q = (2 * q - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]⟩
  have hm := congrArg (· % 3) h2
  rw [Nat.mod_mod_of_dvd _ hdiv] at hm
  intro hc; rw [Nat.mul_mod, hc, Nat.mul_zero] at hm; omega

private theorem inv2Pow3_pow_mul_mod3_ne_zero {q m ξ : Nat} (hq : 1 ≤ q) (hξ : ξ % 3 ≠ 0) :
    ((inv2Pow3 (2 * q - 1)) ^ m * ξ) % 3 ≠ 0 :=
  mul_mod3_ne_zero (pow_mod3_ne_zero (inv2Pow3_mod3_ne_zero hq) m) hξ

private theorem pow2_mul_mod3_ne_zero {D u : Nat} (hu : u % 3 ≠ 0) :
    (2 ^ D * u) % 3 ≠ 0 :=
  mul_mod3_ne_zero (pow_mod3_ne_zero (by decide) D) hu

private theorem M_tilt_sub_eq (t : EReal) (q R r : Nat) (hr : r < 3 ^ (2 * q)) :
    M_tilt t q R (3 ^ (2 * q) - r) = M_tilt t q R r := by
  have h := M_tilt_neg_mod t q R r
  rw [Nat.mod_eq_of_lt hr, M_tilt_mod] at h
  exact h

/-- Exact binomial sum `∑_{k ≤ D} C(D, k) * (1 - t)^k * t^(D - k) = 1`. -/
theorem binom_tilt_sum_one_ct (t : EReal) (D : Nat) :
    sumRangeR (D + 1) (fun k => ofNat (binomNat D k) * (1 - t) ^ k * t ^ (D - k)) = 1 := by
  induction D with
  | zero =>
    rw [sumRangeR_succ, sumRangeR_zero, EReal.zero_add]
    change ofNat 1 * 1 * 1 = 1
    rw [ofNat_one, EReal.one_mul, EReal.one_mul]
  | succ D ih =>
    have hsplit : sumRangeR (D + 2) (fun k => ofNat (binomNat (D + 1) k) * (1 - t) ^ k * t ^ (D + 1 - k)) =
        (1 - t) * sumRangeR (D + 1) (fun k => ofNat (binomNat D k) * (1 - t) ^ k * t ^ (D - k)) +
        t * sumRangeR (D + 1) (fun k => ofNat (binomNat D k) * (1 - t) ^ k * t ^ (D - k)) := by
      rw [← sumRangeR_mul_left, ← sumRangeR_mul_left]
      have h1 : sumRangeR (D + 2) (fun k => ofNat (binomNat (D + 1) k) * (1 - t) ^ k * t ^ (D + 1 - k)) =
          ofNat (binomNat (D + 1) 0) * (1 - t) ^ 0 * t ^ (D + 1) +
          sumRangeR (D + 1) (fun j => ofNat (binomNat (D + 1) (j + 1)) * (1 - t) ^ (j + 1) * t ^ (D - j)) := by
        conv => lhs; arg 1; rw [show D + 2 = 1 + (D + 1) by omega]
        rw [sumRangeR_append_spf, sumRangeR_succ, sumRangeR_zero, EReal.zero_add]
        congr 1
        exact sumRangeR_congr fun j _ => by
          rw [show 1 + j = j + 1 by omega, show D + 1 - (j + 1) = D - j by omega]
      rw [h1]
      have hpas : sumRangeR (D + 1) (fun j => ofNat (binomNat (D + 1) (j + 1)) * (1 - t) ^ (j + 1) * t ^ (D - j)) =
          sumRangeR (D + 1) (fun j => ofNat (binomNat D j) * (1 - t) ^ (j + 1) * t ^ (D - j)) +
          sumRangeR (D + 1) (fun j => ofNat (binomNat D (j + 1)) * (1 - t) ^ (j + 1) * t ^ (D - j)) := by
        rw [← sumRangeR_add]
        exact sumRangeR_congr fun j _ => by
          have hp : binomNat (D + 1) (j + 1) = binomNat D (j + 1) + binomNat D j := rfl
          rw [hp, ofNat_add]; grind
      rw [hpas]
      have hA : sumRangeR (D + 1) (fun j => ofNat (binomNat D j) * (1 - t) ^ (j + 1) * t ^ (D - j)) =
          sumRangeR (D + 1) (fun k => (1 - t) * (ofNat (binomNat D k) * (1 - t) ^ k * t ^ (D - k))) := by
        exact sumRangeR_congr fun j _ => by
          have hp : (1 - t) ^ (j + 1) = (1 - t) ^ j * (1 - t) := rfl
          rw [hp]; grind
      have hB : ofNat (binomNat (D + 1) 0) * (1 - t) ^ 0 * t ^ (D + 1) +
          sumRangeR (D + 1) (fun j => ofNat (binomNat D (j + 1)) * (1 - t) ^ (j + 1) * t ^ (D - j)) =
          sumRangeR (D + 1) (fun k => t * (ofNat (binomNat D k) * (1 - t) ^ k * t ^ (D - k))) := by
        rw [sumRangeR_succ]
        have htop : binomNat D (D + 1) = 0 := binomNat_zero_of_lt (by omega)
        rw [htop, ofNat_zero, EReal.zero_mul, EReal.zero_mul, EReal.add_zero]
        conv => rhs; arg 1; rw [show D + 1 = 1 + D by omega]
        rw [sumRangeR_append_spf, sumRangeR_succ, sumRangeR_zero, EReal.zero_add]
        congr 1
        · rw [binomNat_zero_right, binomNat_zero_right]
          have hp : t ^ (D + 1) = t ^ D * t := rfl
          rw [hp]; change ofNat 1 * 1 * (t ^ D * t) = t * (ofNat 1 * 1 * t ^ D); grind
        · exact sumRangeR_congr fun j hj => by
            have hsub : D - (1 + j) + 1 = D - j := by omega
            have hp : t ^ (D - j) = t ^ (D - (1 + j)) * t := by rw [← hsub]; rfl
            rw [show 1 + j = j + 1 by omega, hp]; grind
      rw [hA]; grind
    rw [hsplit, ih, EReal.mul_one, EReal.mul_one]; grind

/-- Pure-`Nat` characterization of `Nat.sqrt`: `(Nat.sqrt n)^2 ≤ n < (Nat.sqrt n + 1)^2`. -/
private theorem nat_sqrt_le_sq (n : Nat) : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
private theorem nat_lt_succ_sqrt_sq (n : Nat) : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n

private theorem bitLenNat_eq_div2_succ {n : Nat} (hn : 1 ≤ n) :
    bitLenNat n = bitLenNat (n / 2) + 1 := by
  conv => lhs; unfold bitLenNat
  have hne : n ≠ 0 := by omega
  simp only [hne, ↓reduceIte]

/-- For EVERY `q ≥ 2^63` and `Δ = Nat.sqrt q / 128`:
    `2^22 ≤ q`, `11 ≤ Δ - 5`, `Δ - 5 < q`, AND
    `bitLenNat (bitLenNat q) ≤ bitLenNat (bitLenNat (Δ - 5)) + 2`! -/
theorem bitLenNat_iter_drop_ge63 {q : Nat} (hq : 2 ^ 63 ≤ q) :
    let Δ := Nat.sqrt q / 128
    2 ^ 22 ≤ q ∧ 11 ≤ Δ - 5 ∧
    bitLenNat (bitLenNat q) ≤ bitLenNat (bitLenNat (Δ - 5)) + 2 := by
  intro Δ
  have hq22 : 2 ^ 22 ≤ q := by
    have hpow : 2 ^ 22 ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by decide)
    omega
  let b := bitLenNat q
  have hb64 : 64 ≤ b := by
    by_cases h : b ≤ 63
    · exfalso
      have hlt : q < 2 ^ b := lt_pow2_bitLenNat q
      have hp : 2 ^ b ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide : 1 ≤ 2) h
      omega
    · omega
  have h2b1 : 2 ^ (b - 1) ≤ q := pow2_bitLenNat_sub_one_le (by omega)
  have hsq_ge : 2 ^ (b / 2 - 1) ≤ Nat.sqrt q := by
    have hsq_p : 2 ^ (b / 2 - 1) * 2 ^ (b / 2 - 1) ≤ q := by
      rw [← Nat.pow_add]
      exact Nat.le_trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : (b / 2 - 1) + (b / 2 - 1) ≤ b - 1)) h2b1
    by_cases h : Nat.sqrt q < 2 ^ (b / 2 - 1)
    · exfalso
      have h1 : Nat.sqrt q + 1 ≤ 2 ^ (b / 2 - 1) := by omega
      have h2 := Nat.mul_le_mul h1 h1
      have hlt := nat_lt_succ_sqrt_sq q
      omega
    · omega
  have hΔ_ge : 2 ^ (b / 2 - 8) ≤ Δ := by
    have h128 : 128 * 2 ^ (b / 2 - 8) = 2 ^ (b / 2 - 1) := by
      have h7 : (128 : Nat) = 2 ^ 7 := by decide
      rw [h7, ← Nat.pow_add, show 7 + (b / 2 - 8) = b / 2 - 1 by omega]
    dsimp only [Δ]; omega
  have hrem_ge : 2 ^ (b / 4) ≤ Δ - 5 := by
    have hdouble : 2 ^ (b / 2 - 8) = 2 * 2 ^ (b / 2 - 9) := by
      rw [show b / 2 - 8 = (b / 2 - 9) + 1 by omega, Nat.pow_succ]; omega
    have h23 : 2 ^ 23 ≤ 2 ^ (b / 2 - 9) := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
    have h23_gt : 5 ≤ 2 ^ 23 := by decide
    have hq4 : 2 ^ (b / 4) ≤ 2 ^ (b / 2 - 9) := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
    omega
  have hrem11 : 11 ≤ Δ - 5 := by
    have h16 : 2 ^ 16 ≤ 2 ^ (b / 4) := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
    have h11 : 11 ≤ 2 ^ 16 := by decide
    omega
  have hbl_ge : b / 4 ≤ bitLenNat (Δ - 5) := by
    have hlt := lt_pow2_bitLenNat (Δ - 5)
    by_cases h : bitLenNat (Δ - 5) < b / 4
    · exfalso
      have hp := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.le_of_lt h)
      omega
    · omega
  have hbl2_le : bitLenNat b ≤ bitLenNat (bitLenNat (Δ - 5)) + 2 := by
    have hstep1 := bitLenNat_eq_div2_succ (by omega : 1 ≤ b)
    have hstep2 := bitLenNat_eq_div2_succ (by omega : 1 ≤ b / 2)
    have hdiv4 : b / 2 / 2 = b / 4 := by omega
    rw [hdiv4] at hstep2
    have hmono := bitLenNat_mono hbl_ge
    omega
  exact ⟨hq22, hrem11, hbl2_le⟩

/-- `3 ^ (2 * Δ) < 45 * 2 ^ (4 * Δ)` for ALL `Δ : Nat` (since `9 < 16`)! -/
private theorem pow3_two_lt_45_mul_pow2_four (Δ : Nat) :
    3 ^ (2 * Δ) < 45 * 2 ^ (4 * Δ) := by
  have h1 : 3 ^ (2 * Δ) = 9 ^ Δ := by rw [Nat.pow_mul]
  have h2 : 2 ^ (4 * Δ) = 16 ^ Δ := by rw [Nat.pow_mul]
  have hle : 9 ^ Δ ≤ 16 ^ Δ := Nat.pow_le_pow_left (by decide : 9 ≤ 16) Δ
  have hpos : 0 < 16 ^ Δ := Nat.pow_pos (by decide : 0 < 16)
  rw [h1, h2]; omega

/-- `bitLenNat (bitLenNat q) ≤ 6` for `q < 2^63` (since `bitLenNat q ≤ 63 < 64 = 2^6`). -/
private theorem bitLenNat_iter_le_six {q : Nat} (hq : q < 2 ^ 63) :
    bitLenNat (bitLenNat q) ≤ 6 := by
  have h1 : bitLenNat q ≤ 63 := bitLenNat_le_of_lt_pow2 hq
  exact bitLenNat_le_of_lt_pow2 (by omega : bitLenNat q < 2 ^ 6)

end Part0

/-! ### Part 1: Zero-Stirling Binomial Anti-Concentration -/

section Part1

/-- Exact binomial probability `binomProb J p k = C(J, k) * p^k * (1 - p)^(J - k)`. -/
noncomputable def binomProb (J : Nat) (p : EReal) (k : Nat) : EReal :=
  ofNat (binomNat J k) * p ^ k * (1 - p) ^ (J - k)

theorem binomProb_nonneg {p : EReal} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (J k : Nat) :
    0 ≤ binomProb J p k :=
  mul_nonneg (mul_nonneg (ofNat_nonneg _) (pow_nonneg_ct hp0 k)) (pow_nonneg_ct (by grind) (J - k))

/-- Exact adjacent binomial ratio identity:
    `ofNat (k + 1) * (1 - p) * binomProb J p (k + 1) = ofNat (J - k) * p * binomProb J p k` (`k < J`). -/
theorem binomProb_step_eq (J : Nat) (p : EReal) {k : Nat} (hk : k < J) :
    ofNat (k + 1) * (1 - p) * binomProb J p (k + 1) =
      ofNat (J - k) * p * binomProb J p k := by
  -- Prove pure-`Nat` binomial absorption `(k + 1) * binomNat J (k + 1) = (J - k) * binomNat J k`!
  have hnat : (k + 1) * binomNat J (k + 1) = (J - k) * binomNat J k := by
    clear p
    induction J generalizing k with
    | zero => omega
    | succ J ih =>
      cases k with
      | zero =>
        rw [binomNat_zero_right, Nat.sub_zero, Nat.mul_one, Nat.one_mul]
        clear ih hk
        induction J with
        | zero => rfl
        | succ J ihJ =>
          have hp : binomNat (J + 1 + 1) (0 + 1) = binomNat (J + 1) (0 + 1) + binomNat (J + 1) 0 := rfl
          rw [hp, binomNat_zero_right, ihJ]
      | succ k =>
        have hp1 : binomNat (J + 1) (k + 1 + 1) = binomNat J (k + 1 + 1) + binomNat J (k + 1) := rfl
        have hp2 : binomNat (J + 1) (k + 1) = binomNat J (k + 1) + binomNat J k := rfl
        rw [hp1, hp2, Nat.mul_add, Nat.mul_add]
        have h1 : (k + 1 + 1) * binomNat J (k + 1) =
            (k + 1) * binomNat J (k + 1) + binomNat J (k + 1) := by rw [Nat.add_mul, Nat.one_mul]
        have h2 : (J + 1 - (k + 1)) * binomNat J k = (J - k) * binomNat J k := by
          congr 1; omega
        have h3 : (J + 1 - (k + 1)) * binomNat J (k + 1) = (J - k) * binomNat J (k + 1) := by
          congr 1; omega
        rw [h1, h2, h3, ih (k := k) (by omega)]
        by_cases hlt : k + 1 < J
        · have ih2 := ih hlt
          rw [show (k + 1 + 1) * binomNat J (k + 1 + 1) = (J - (k + 1)) * binomNat J (k + 1) from ih2]
          have : (J - (k + 1)) + 1 = J - k := by omega
          have hadd : (J - (k + 1)) * binomNat J (k + 1) + binomNat J (k + 1) =
              (J - k) * binomNat J (k + 1) := by
            conv => rhs; rw [← this, Nat.add_mul, Nat.one_mul]
          omega
        · have hJeq : J = k + 1 := by omega
          subst hJeq
          rw [binomNat_zero_of_lt (by omega : k + 1 < k + 1 + 1), Nat.mul_zero, Nat.add_zero]
          have : (k + 1) - k = 1 := by omega
          rw [this, Nat.one_mul]; omega
  unfold binomProb
  have hp1 : p ^ (k + 1) = p ^ k * p := rfl
  have hsub : J - k = (J - (k + 1)) + 1 := by omega
  have hq1 : (1 - p) ^ (J - k) = (1 - p) ^ (J - (k + 1)) * (1 - p) := by rw [hsub]; rfl
  have hnat_er : ofNat (k + 1) * ofNat (binomNat J (k + 1)) = ofNat (J - k) * ofNat (binomNat J k) := by
    rw [← ofNat_mul, ← ofNat_mul, hnat]
  rw [hp1, hq1]
  have hL : ofNat (k + 1) * (1 - p) * (ofNat (binomNat J (k + 1)) * (p ^ k * p) * (1 - p) ^ (J - (k + 1))) =
      (ofNat (k + 1) * ofNat (binomNat J (k + 1))) * (p ^ k * p * ((1 - p) ^ (J - (k + 1)) * (1 - p))) := by grind
  have hR : ofNat (J - k) * p * (ofNat (binomNat J k) * p ^ k * ((1 - p) ^ (J - (k + 1)) * (1 - p))) =
      (ofNat (J - k) * ofNat (binomNat J k)) * (p ^ k * p * ((1 - p) ^ (J - (k + 1)) * (1 - p))) := by grind
  rw [hL, hR, hnat_er]

/-- **HEADLINE THEOREM 1A — ZERO-STIRLING BINOMIAL ANTI-CONCENTRATION (`binomProb_max_le`)**:
    For EVERY `1/2 ≤ p ≤ 2/3`, EVERY `64 ≤ J`, and EVERY `k ≤ J`:
      `ofNat (Nat.sqrt J / 4 + 1) * binomProb J p k ≤ 2`!
    (Zero Stirling's formula, zero integrals, zero logs — pure unimodality + Bernoulli lower bound!) -/
theorem binomProb_max_le {p : EReal} (hp_lo : 1 / ofNat 2 ≤ p) (hp_hi : p ≤ ofNat 2 / ofNat 3)
    {J : Nat} (hJ : 64 ≤ J) (k : Nat) (hk : k ≤ J) :
    ofNat (Nat.sqrt J / 4 + 1) * binomProb J p k ≤ 2 := by
  have h2p : (0 : EReal) < ofNat 2 := ofNat_pos (by decide)
  have h3p : (0 : EReal) < ofNat 3 := ofNat_pos (by decide)
  have hp_pos : 0 < p := lt_of_lt_of_le (div_pos zero_lt_one h2p) hp_lo
  have h1p_lo : 1 / ofNat 3 ≤ 1 - p := by
    have hc3 := mul_inv_cancel (ne_of_lt h3p).symm
    have h23 : (ofNat 2 : EReal) / ofNat 3 + 1 / ofNat 3 = 1 := by
      have hadd : (ofNat 2 : EReal) + 1 = ofNat 3 := by rw [← ofNat_one, ← ofNat_add]
      rw [div_eq_mul_inv, div_eq_mul_inv]; grind
    grind
  have h1p_pos : 0 < 1 - p := lt_of_lt_of_le (div_pos zero_lt_one h3p) h1p_lo
  have hp0 : 0 ≤ p := le_of_lt hp_pos
  have hp1 : p ≤ 1 := by grind
  -- Find the exact unimodal peak `k0 ≤ J` maximizing `binomProb J p` on `{0, ..., J}`!
  have hex_max : ∃ k0, k0 ≤ J ∧ ∀ j, j ≤ J → binomProb J p j ≤ binomProb J p k0 := by
    clear hk
    have haux : ∀ n, ∃ k0, k0 ≤ n ∧ ∀ j, j ≤ n → binomProb J p j ≤ binomProb J p k0 := by
      intro n; induction n with
      | zero => exact ⟨0, Nat.le_refl 0, fun j hj => by rw [show j = 0 by omega]; exact le_refl _⟩
      | succ n ih =>
        obtain ⟨k0, hk0, hmax⟩ := ih
        rcases le_total (binomProb J p (n + 1)) (binomProb J p k0) with h | h
        · refine ⟨k0, by omega, fun j hj => ?_⟩
          by_cases hjeq : j = n + 1
          · subst hjeq; exact h
          · exact hmax j (by omega)
        · refine ⟨n + 1, Nat.le_refl _, fun j hj => ?_⟩
          by_cases hjeq : j = n + 1
          · subst hjeq; exact le_refl _
          · exact le_trans (hmax j (by omega)) h
    exact haux J
  obtain ⟨k0, hk0_le, hk0_max⟩ := hex_max
  -- Since `binomProb J p k0 > 0` (at least `p^J > 0`), we can locate `k0` via adjacent ratios!
  have hk0_pos : 0 < binomProb J p k0 := by
    have hJpos : 0 < binomProb J p J := by
      unfold binomProb; rw [binomNat_self, ofNat_one, Nat.sub_self, EReal.one_mul]
      change 0 < p ^ J * 1; rw [EReal.mul_one]; exact pow_pos_ct hp_pos J
    exact lt_of_lt_of_le hJpos (hk0_max J (Nat.le_refl J))
  -- Peak localization: `(J - k0) * p ≤ (k0 + 1) * (1 - p)` (if `k0 < J`) and `k0 * (1 - p) ≤ (J - k0 + 1) * p` (if `0 < k0`)!
  have hpeak_hi : k0 < J → ofNat (J - k0) * p ≤ ofNat (k0 + 1) * (1 - p) := by
    intro hlt
    have hstep := binomProb_step_eq J p hlt
    have hle := hk0_max (k0 + 1) (by omega)
    have hmul := mul_le_mul_of_nonneg_left hle (mul_nonneg (ofNat_nonneg (k0 + 1)) (le_of_lt h1p_pos))
    rw [hstep] at hmul
    by_cases h : ofNat (J - k0) * p ≤ ofNat (k0 + 1) * (1 - p)
    · exact h
    · exfalso
      have hgt := EReal.not_le.mp h
      have hstrict := mul_lt_mul_of_pos_right hgt hk0_pos
      exact EReal.not_le.mpr hstrict hmul
  have hpeak_lo : 0 < k0 → ofNat k0 * (1 - p) ≤ ofNat (J - k0 + 1) * p := by
    intro hpos
    have hlt : k0 - 1 < J := by omega
    have hstep := binomProb_step_eq J p hlt
    rw [show k0 - 1 + 1 = k0 by omega, show J - (k0 - 1) = J - k0 + 1 by omega] at hstep
    have hle := hk0_max (k0 - 1) (by omega)
    have hmul := mul_le_mul_of_nonneg_left hle (mul_nonneg (ofNat_nonneg (J - k0 + 1)) hp0)
    rw [← hstep] at hmul
    by_cases h : ofNat k0 * (1 - p) ≤ ofNat (J - k0 + 1) * p
    · exact h
    · exfalso
      have hgt := EReal.not_le.mp h
      have hstrict := mul_lt_mul_of_pos_right hgt hk0_pos
      exact EReal.not_le.mpr hstrict hmul
  -- Deduce `J / 2 - 1 ≤ k0` and `k0 ≤ 2 * J / 3 + 1` (hence `J / 2 ≤ k0 + 1` and `J / 3 - 1 ≤ J - k0`)!
  have hk0_ge : J / 2 ≤ k0 + 1 := by
    by_cases hlt : k0 < J
    · have h1 := hpeak_hi hlt
      have h2 : ofNat (J - k0) * (1 / ofNat 2) ≤ ofNat (J - k0) * p :=
        mul_le_mul_of_nonneg_left hp_lo (ofNat_nonneg _)
      have h3 : ofNat (k0 + 1) * (1 - p) ≤ ofNat (k0 + 1) * (1 / ofNat 2) := by
        have h1m : 1 - p ≤ 1 / ofNat 2 := by
          have hsum := half_add_half_eq_one; grind
        exact mul_le_mul_of_nonneg_left h1m (ofNat_nonneg _)
      have hcomb := le_trans (le_trans h2 h1) h3
      have hm := mul_le_mul_of_nonneg_right hcomb (le_of_lt h2p)
      have hc2 := mul_inv_cancel (ne_of_lt h2p).symm
      simp only [div_eq_mul_inv] at hm
      have hclean : ofNat (J - k0) ≤ ofNat (k0 + 1) := by grind
      have hnat := ofNat_le_iff.mp hclean
      omega
    · omega
  have hk0_le_hi : 3 * k0 ≤ 2 * J + 2 := by
    by_cases hpos : 0 < k0
    · have h1 := hpeak_lo hpos
      have h2 : ofNat k0 * (1 / ofNat 3) ≤ ofNat k0 * (1 - p) :=
        mul_le_mul_of_nonneg_left h1p_lo (ofNat_nonneg _)
      have h3 : ofNat (J - k0 + 1) * p ≤ ofNat (J - k0 + 1) * (ofNat 2 / ofNat 3) :=
        mul_le_mul_of_nonneg_left hp_hi (ofNat_nonneg _)
      have hcomb := le_trans (le_trans h2 h1) h3
      have hm := mul_le_mul_of_nonneg_right hcomb (le_of_lt h3p)
      have hc3 := mul_inv_cancel (ne_of_lt h3p).symm
      simp only [div_eq_mul_inv] at hm
      have hclean : ofNat k0 ≤ ofNat (J - k0 + 1) * ofNat 2 := by grind
      rw [← ofNat_mul] at hclean
      have hnat := ofNat_le_iff.mp hclean
      omega
    · omega
  -- Let `m := Nat.sqrt J / 4`. Note `8 ≤ Nat.sqrt J`, `2 ≤ m`, `k0 + m ≤ J`, and `3 * m * (m + 1) ≤ J / 2`!
  let m := Nat.sqrt J / 4
  have hsq8 : 8 ≤ Nat.sqrt J := by
    have hlt := nat_lt_succ_sqrt_sq J
    by_cases h : Nat.sqrt J < 8
    · have h1 : Nat.sqrt J + 1 ≤ 8 := by omega
      have h2 := Nat.mul_le_mul h1 h1; omega
    · omega
  have hm_sq : 16 * (m * m) ≤ J := by
    have h1 : 4 * m ≤ Nat.sqrt J := by dsimp only [m]; omega
    have h2 := Nat.mul_le_mul h1 h1
    have h3 := nat_sqrt_le_sq J
    have h4 : (4 * m) * (4 * m) = 16 * (m * m) := by
      rw [Nat.mul_assoc, Nat.mul_left_comm m 4 m, ← Nat.mul_assoc]
    omega
  have hm_le_J : k0 + m ≤ J := by
    have hm_le : 4 * m ≤ J / 8 := by
      have h1 : 4 * m ≤ Nat.sqrt J := by dsimp only [m]; omega
      have h2 : 8 * Nat.sqrt J ≤ Nat.sqrt J * Nat.sqrt J := Nat.mul_le_mul_right _ hsq8
      have h3 := nat_sqrt_le_sq J
      omega
    omega
  -- Prove by induction on `j ≤ m` that `(1 - ofNat (4 * j * (j + 1)) / ofNat J) * binomProb J p k0 ≤ binomProb J p (k0 + j)`!
  have hJ_pos : (0 : EReal) < ofNat J := ofNat_pos (by omega)
  have hcJ := mul_inv_cancel (ne_of_lt hJ_pos).symm
  have hlower : ∀ j, j ≤ m →
      (1 - ofNat (4 * j * (j + 1)) / ofNat J) * binomProb J p k0 ≤ binomProb J p (k0 + j) := by
    intro j hj; induction j with
    | zero =>
      simp only [Nat.mul_zero, Nat.zero_mul, Nat.add_zero, ofNat_zero]
      have hz : (0 : EReal) / ofNat J = 0 := by rw [div_eq_mul_inv, EReal.zero_mul]
      rw [hz]; grind
    | succ j ih =>
      have hih := ih (by omega)
      have hkj_lt : k0 + j < J := by omega
      have hstep := binomProb_step_eq J p hkj_lt
      rw [show k0 + j + 1 = k0 + (j + 1) by omega] at hstep
      have hk0_gt0 : 0 < k0 := by omega
      have hlo := hpeak_lo hk0_gt0
      have hdiff_le : ofNat (k0 + j + 1) * (1 - p) - ofNat (J - (k0 + j)) * p ≤ ofNat (j + 1) := by
        have h1 : ofNat (J - k0 + 1) = ofNat (J - k0) + 1 := by rw [← ofNat_one, ← ofNat_add]
        have h2 : ofNat (J - (k0 + j)) + ofNat j = ofNat (J - k0) := by
          rw [← ofNat_add, show J - (k0 + j) + j = J - k0 by omega]
        have h3 : ofNat (k0 + j + 1) = ofNat k0 + ofNat (j + 1) := by
          rw [← ofNat_add, show k0 + (j + 1) = k0 + j + 1 by omega]
        have h4 : ofNat (j + 1) = ofNat j + 1 := by rw [← ofNat_one, ← ofNat_add]
        rw [h1, ← h2, EReal.add_mul, EReal.add_mul, EReal.one_mul] at hlo
        rw [h3, EReal.add_mul, h4]; grind
      -- Also `ofNat J ≤ ofNat 8 * (ofNat (k0 + j + 1) * (1 - p))` (since `3 * J ≤ 8 * (k0 + 1)` and `1/3 ≤ 1 - p`!)
      have hden_ge : ofNat J ≤ ofNat 8 * (ofNat (k0 + j + 1) * (1 - p)) := by
        have hnat : 3 * J ≤ 8 * (k0 + j + 1) := by omega
        have h1 : ofNat 3 * ofNat J ≤ ofNat 8 * ofNat (k0 + j + 1) := by
          rw [← ofNat_mul, ← ofNat_mul]; exact ofNat_le_iff.mpr hnat
        have h3mul : (1 : EReal) ≤ ofNat 3 * (1 - p) := by
          have hm := mul_le_mul_of_nonneg_left h1p_lo (le_of_lt h3p)
          have hc3 := mul_inv_cancel (ne_of_lt h3p).symm
          rw [div_eq_mul_inv, EReal.one_mul, hc3] at hm; exact hm
        have hm1 := mul_le_mul_of_nonneg_right h1 (inv_nonneg (le_of_lt h3p))
        have hc3 := mul_inv_cancel (ne_of_lt h3p).symm
        have hJ_le : ofNat J ≤ ofNat 8 * ofNat (k0 + j + 1) * (ofNat 3).inv := by
          have hL : ofNat 3 * ofNat J * (ofNat 3).inv = ofNat J := by
            rw [EReal.mul_comm (ofNat 3) (ofNat J), EReal.mul_assoc, hc3, EReal.mul_one]
          rwa [hL] at hm1
        have hinv_le : (ofNat 3).inv ≤ 1 - p := by
          simpa only [div_eq_mul_inv, EReal.one_mul] using h1p_lo
        have hm2 := mul_le_mul_of_nonneg_left hinv_le (mul_nonneg (ofNat_nonneg 8) (ofNat_nonneg (k0 + j + 1)))
        rw [EReal.mul_assoc (ofNat 8) (ofNat (k0 + j + 1)) (1 - p)] at hm2
        exact le_trans hJ_le hm2
      -- Hence `ofNat (j + 1) ≤ (ofNat (8 * (j + 1)) / ofNat J) * (ofNat (k0 + j + 1) * (1 - p))`!
      have hratio : (1 - ofNat (8 * (j + 1)) / ofNat J) * (ofNat (k0 + j + 1) * (1 - p)) ≤
          ofNat (J - (k0 + j)) * p := by
        have h8j : ofNat (j + 1) * ofNat J ≤ ofNat (8 * (j + 1)) * (ofNat (k0 + j + 1) * (1 - p)) := by
          have hm := mul_le_mul_of_nonneg_left hden_ge (ofNat_nonneg (j + 1))
          have h8eq : ofNat (8 * (j + 1)) = ofNat (j + 1) * ofNat 8 := by rw [← ofNat_mul, Nat.mul_comm]
          rw [h8eq]; grind
        have hm := mul_le_mul_of_nonneg_right h8j (inv_nonneg (le_of_lt hJ_pos))
        have hL : ofNat (j + 1) * ofNat J * (ofNat J).inv = ofNat (j + 1) := by
          rw [EReal.mul_assoc, hcJ, EReal.mul_one]
        rw [hL] at hm
        have hR : ofNat (8 * (j + 1)) * (ofNat (k0 + j + 1) * (1 - p)) * (ofNat J).inv =
            (ofNat (8 * (j + 1)) / ofNat J) * (ofNat (k0 + j + 1) * (1 - p)) := by
          rw [div_eq_mul_inv]; grind
        rw [hR] at hm; grind
      have hmul1 := mul_le_mul_of_nonneg_right hratio (binomProb_nonneg hp0 hp1 J (k0 + j))
      rw [← hstep] at hmul1
      have hpos_den : 0 < ofNat (k0 + j + 1) * (1 - p) := mul_pos (ofNat_pos (by omega)) h1p_pos
      have hstep_ratio : (1 - ofNat (8 * (j + 1)) / ofNat J) * binomProb J p (k0 + j) ≤
          binomProb J p (k0 + (j + 1)) := by
        have hinv := mul_le_mul_of_nonneg_left hmul1 (inv_nonneg (le_of_lt hpos_den))
        have hc := mul_inv_cancel (ne_of_lt hpos_den).symm
        have hL : (ofNat (k0 + j + 1) * (1 - p)).inv *
            ((1 - ofNat (8 * (j + 1)) / ofNat J) * (ofNat (k0 + j + 1) * (1 - p)) * binomProb J p (k0 + j)) =
            (1 - ofNat (8 * (j + 1)) / ofNat J) * binomProb J p (k0 + j) := by
          have : (ofNat (k0 + j + 1) * (1 - p)).inv *
              ((1 - ofNat (8 * (j + 1)) / ofNat J) * (ofNat (k0 + j + 1) * (1 - p)) * binomProb J p (k0 + j)) =
              (ofNat (k0 + j + 1) * (1 - p) * (ofNat (k0 + j + 1) * (1 - p)).inv) *
              ((1 - ofNat (8 * (j + 1)) / ofNat J) * binomProb J p (k0 + j)) := by grind
          rw [this, hc, EReal.one_mul]
        have hR : (ofNat (k0 + j + 1) * (1 - p)).inv *
            (ofNat (k0 + j + 1) * (1 - p) * binomProb J p (k0 + (j + 1))) =
            binomProb J p (k0 + (j + 1)) := by
          rw [← EReal.mul_assoc, EReal.mul_comm _ (ofNat (k0 + j + 1) * (1 - p)), hc, EReal.one_mul]
        rw [show k0 + (j + 1) = k0 + j + 1 by omega] at hinv hR
        rw [hL, hR] at hinv; exact hinv
      have h8_le1 : 0 ≤ 1 - ofNat (8 * (j + 1)) / ofNat J := by
        have hle : 8 * (j + 1) ≤ J := by
          have h1 : 4 * m ≤ Nat.sqrt J := by dsimp only [m]; omega
          have h2 : Nat.sqrt J * 8 ≤ J := by
            have := nat_sqrt_le_sq J
            have := Nat.mul_le_mul_left (Nat.sqrt J) hsq8; omega
          omega
        have hdiv : ofNat (8 * (j + 1)) / ofNat J ≤ 1 := by
          rw [div_le_iff hJ_pos, EReal.one_mul]; exact ofNat_le_iff.mpr hle
        grind
      have hcomb := le_trans (mul_le_mul_of_nonneg_left hih h8_le1) hstep_ratio
      have hprod_ge : 1 - ofNat (4 * (j + 1) * (j + 1 + 1)) / ofNat J ≤
          (1 - ofNat (8 * (j + 1)) / ofNat J) * (1 - ofNat (4 * j * (j + 1)) / ofNat J) := by
        have hadd : 8 * (j + 1) + 4 * j * (j + 1) = 4 * (j + 1) * (j + 1 + 1) := by grind
        have hadd_er : ofNat (8 * (j + 1)) / ofNat J + ofNat (4 * j * (j + 1)) / ofNat J =
            ofNat (4 * (j + 1) * (j + 1 + 1)) / ofNat J := by
          rw [← hadd, ofNat_add, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]; grind
        have hnn : 0 ≤ (ofNat (8 * (j + 1)) / ofNat J) * (ofNat (4 * j * (j + 1)) / ofNat J) :=
          mul_nonneg (div_nonneg (ofNat_nonneg _) (le_of_lt hJ_pos)) (div_nonneg (ofNat_nonneg _) (le_of_lt hJ_pos))
        grind
      have hfin := mul_le_mul_of_nonneg_right hprod_ge (le_of_lt hk0_pos)
      exact le_trans hfin (by rwa [← EReal.mul_assoc] at hcomb)
  -- For EVERY `j ≤ m`, `4 * j * (j + 1) ≤ J / 2`, so `binomProb J p (k0 + j) ≥ (1 / 2) * binomProb J p k0`!
  have hhalf : ∀ j, j ≤ m → (1 / ofNat 2) * binomProb J p k0 ≤ binomProb J p (k0 + j) := by
    intro j hj
    have hnat : 8 * j * (j + 1) ≤ J := by
      have h1 : j * (j + 1) ≤ m * (m + 1) := Nat.mul_le_mul hj (by omega)
      have h1' : 8 * (j * (j + 1)) ≤ 8 * (m * (m + 1)) := Nat.mul_le_mul_left 8 h1
      have h2 : 2 * m ≤ m * m := by
        have hm2 : 2 ≤ m := by dsimp only [m]; omega
        exact Nat.mul_le_mul_right m hm2
      have h3 : 8 * (m * (m + 1)) = 8 * (m * m) + 8 * m := by grind
      have hassoc : 8 * j * (j + 1) = 8 * (j * (j + 1)) := Nat.mul_assoc 8 j (j + 1)
      omega
    have hle_half : ofNat (4 * j * (j + 1)) / ofNat J ≤ 1 / ofNat 2 := by
      have hc2 := mul_inv_cancel (ne_of_lt h2p).symm
      have h1 : ofNat 2 * ofNat (4 * j * (j + 1)) ≤ ofNat J := by
        rw [← ofNat_mul]; exact ofNat_le_iff.mpr (by
          have : 2 * (4 * j * (j + 1)) = 8 * j * (j + 1) := by grind
          omega)
      have hm := mul_le_mul_of_nonneg_right h1 (inv_nonneg (le_of_lt (mul_pos h2p hJ_pos)))
      simp only [div_eq_mul_inv, inv_mul_rev] at hm ⊢
      have hL : ofNat 2 * ofNat (4 * j * (j + 1)) * ((ofNat J).inv * (ofNat 2).inv) =
          ofNat (4 * j * (j + 1)) * (ofNat J).inv := by
        have : ofNat 2 * ofNat (4 * j * (j + 1)) * ((ofNat J).inv * (ofNat 2).inv) =
            (ofNat 2 * (ofNat 2).inv) * (ofNat (4 * j * (j + 1)) * (ofNat J).inv) := by grind
        rw [this, hc2, EReal.one_mul]
      have hR : ofNat J * ((ofNat J).inv * (ofNat 2).inv) = 1 * (ofNat 2).inv := by
        rw [← EReal.mul_assoc, hcJ]
      rw [hL, hR] at hm; exact hm
    have hcoeff : 1 / ofNat 2 ≤ 1 - ofNat (4 * j * (j + 1)) / ofNat J := by
      have hsum := half_add_half_eq_one; grind
    exact le_trans (mul_le_mul_of_nonneg_right hcoeff (le_of_lt hk0_pos)) (hlower j hj)
  -- Sum over `j = 0 .. m` inside `∑_{r ≤ J} binomProb J p r = 1`!
  have hsum_le1 : sumRangeR (m + 1) (fun j => binomProb J p (k0 + j)) ≤ 1 := by
    have htot : sumRangeR (J + 1) (binomProb J p) = 1 := by
      have := binom_tilt_sum_one_ct (1 - p) J
      have heq : 1 - (1 - p) = p := by grind
      rw [heq] at this
      exact this
    rw [← htot]
    have hsp1 : J + 1 = k0 + (J + 1 - k0) := by omega
    conv => rhs; arg 1; rw [hsp1]
    conv => rhs; rw [sumRangeR_append_spf]
    have hnn_L : 0 ≤ sumRangeR k0 (binomProb J p) :=
      sumRangeR_nonneg fun i _ => binomProb_nonneg hp0 hp1 J i
    have hmono := sumRangeR_mono_len_spf (f := fun j => binomProb J p (k0 + j))
      (by omega : m + 1 ≤ J + 1 - k0) (fun j _ => binomProb_nonneg hp0 hp1 J (k0 + j))
    have hsum_add := add_le_add hnn_L hmono
    rwa [EReal.zero_add] at hsum_add
  have hsum_ge : ofNat (m + 1) * ((1 / ofNat 2) * binomProb J p k0) ≤
      sumRangeR (m + 1) (fun j => binomProb J p (k0 + j)) := by
    have h1 := sumRangeR_le (n := m + 1) (f := fun _ => (1 / ofNat 2) * binomProb J p k0)
      (g := fun j => binomProb J p (k0 + j)) (fun j hj => hhalf j (by omega))
    rwa [sumRangeR_const] at h1
  have hbd_k0 : ofNat (m + 1) * binomProb J p k0 ≤ 2 := by
    have h1 := le_trans hsum_ge hsum_le1
    have hm := mul_le_mul_of_nonneg_left h1 (le_of_lt h2p)
    have hc2 := mul_inv_cancel (ne_of_lt h2p).symm
    have hL : ofNat 2 * (ofNat (m + 1) * ((1 / ofNat 2) * binomProb J p k0)) =
        ofNat (m + 1) * binomProb J p k0 := by
      rw [div_eq_mul_inv, EReal.one_mul]
      have : ofNat 2 * (ofNat (m + 1) * ((ofNat 2).inv * binomProb J p k0)) =
          (ofNat 2 * (ofNat 2).inv) * (ofNat (m + 1) * binomProb J p k0) := by grind
      rw [this, hc2, EReal.one_mul]
    rw [hL, EReal.mul_one] at hm; exact hm
  exact le_trans (mul_le_mul_of_nonneg_left (hk0_max k hk) (ofNat_nonneg (m + 1))) hbd_k0

/-- **Window Anti-Concentration (`binomProb_window_le_half`)**:
    For `1/2 ≤ p ≤ 2/3`, `q ≥ 2^22`, `J ≥ q / 2`, `Δ = Nat.sqrt q / 128`, ANY interval `[a, b]`
    with `b - a + 1 ≤ 4 * Δ + 4` carries total `Bin(J, p)` weight `≤ 1 / 2`! -/
theorem binomProb_window_le_half {p : EReal} (hp_lo : 1 / ofNat 2 ≤ p) (hp_hi : p ≤ ofNat 2 / ofNat 3)
    {q J a b : Nat} (hq : 2 ^ 22 ≤ q) (hJ : q / 2 ≤ J)
    (hwin : b + 1 - a ≤ 4 * (Nat.sqrt q / 128) + 4) :
    sumRangeR (J + 1) (fun k => if a ≤ k ∧ k ≤ b then binomProb J p k else 0) ≤ 1 / ofNat 2 := by
  have hp0 : 0 ≤ p := le_trans (le_of_lt (inv_ofNat_pos_ct (by decide : 0 < 2))) hp_lo
  have hp1 : p ≤ 1 := by
    have h23 : ofNat 2 / ofNat 3 ≤ (1 : EReal) := by
      rw [div_le_iff (ofNat_pos (by decide : 0 < 3)), EReal.one_mul]; exact ofNat_le_iff.mpr (by decide)
    exact le_trans hp_hi h23
  have hJ64 : 64 ≤ J := by omega
  let m := Nat.sqrt J / 4 + 1
  have hm_pos : (0 : EReal) < ofNat m := ofNat_pos (by dsimp only [m]; omega)
  have hpt : ∀ k, k < J + 1 →
      (if a ≤ k ∧ k ≤ b then binomProb J p k else 0) ≤
      (if a ≤ k ∧ k ≤ b then 2 / ofNat m else 0) := fun k hk => by
    split
    · have hmax := binomProb_max_le hp_lo hp_hi hJ64 k (by omega)
      have hm := mul_le_mul_of_nonneg_left hmax (inv_nonneg (le_of_lt hm_pos))
      have hcm := mul_inv_cancel (ne_of_lt hm_pos).symm
      rw [div_eq_mul_inv]
      have hL : (ofNat m).inv * (ofNat m * binomProb J p k) = binomProb J p k := by
        rw [← EReal.mul_assoc, EReal.mul_comm _ (ofNat m), hcm, EReal.one_mul]
      rw [hL, EReal.mul_comm] at hm; exact hm
    · exact le_refl 0
  have hsum1 := sumRangeR_le hpt
  -- Count how many `k < J + 1` satisfy `a ≤ k ∧ k ≤ b`: at most `b + 1 - a`!
  have hcnt_le : sumRangeR (J + 1) (fun k => if a ≤ k ∧ k ≤ b then (2 : EReal) / ofNat m else 0) ≤
      ofNat (b + 1 - a) * (2 / ofNat m) := by
    have h2m_nn : (0 : EReal) ≤ 2 / ofNat m := div_nonneg (by grind) (le_of_lt hm_pos)
    have haux : ∀ N, sumRangeR N (fun k => if a ≤ k ∧ k ≤ b then (2 : EReal) / ofNat m else 0) ≤
        ofNat (min N (b + 1) - min N a) * (2 / ofNat m) := by
      intro N; induction N with
      | zero => simp [sumRangeR_zero, ofNat_zero, EReal.zero_mul]
      | succ N ih =>
        rw [sumRangeR_succ]
        by_cases h : a ≤ N ∧ N ≤ b
        · simp only [h]
          have heq : min (N + 1) (b + 1) - min (N + 1) a = (min N (b + 1) - min N a) + 1 := by omega
          rw [heq, ofNat_add (min N (b + 1) - min N a) 1, ofNat_one, EReal.add_mul, EReal.one_mul]
          exact add_le_add_right ih _
        · simp only [h, ↓reduceIte, EReal.add_zero]
          have hge : min N (b + 1) - min N a ≤ min (N + 1) (b + 1) - min (N + 1) a := by omega
          exact le_trans ih (mul_le_mul_of_nonneg_right (ofNat_le_iff.mpr hge) h2m_nn)
    have h1 := haux (J + 1)
    have hle : min (J + 1) (b + 1) - min (J + 1) a ≤ b + 1 - a := by omega
    exact le_trans h1 (mul_le_mul_of_nonneg_right (ofNat_le_iff.mpr hle) h2m_nn)
  refine le_trans (le_trans hsum1 hcnt_le) ?_
  -- Show `4 * (b + 1 - a) ≤ m`, which gives `(b + 1 - a) * (2 / m) ≤ 1 / 2`!
  have h4_le_m : 4 * (b + 1 - a) ≤ m := by
    have hsq_q : 2048 ≤ Nat.sqrt q := by
      have hlt := nat_lt_succ_sqrt_sq q
      by_cases h : Nat.sqrt q < 2048
      · have h1 : Nat.sqrt q + 1 ≤ 2048 := by omega
        have h2 := Nat.mul_le_mul h1 h1
        have h22 : 2048 * 2048 = 2 ^ 22 := by decide
        omega
      · omega
    have hsq_J : 7 * Nat.sqrt q ≤ 10 * (Nat.sqrt J + 1) := by
      have h1 := nat_sqrt_le_sq q
      have h2 := nat_lt_succ_sqrt_sq J
      have hsq_lt : (7 * Nat.sqrt q) * (7 * Nat.sqrt q) < (10 * (Nat.sqrt J + 1)) * (10 * (Nat.sqrt J + 1)) := by
        have hL : (7 * Nat.sqrt q) * (7 * Nat.sqrt q) = 49 * (Nat.sqrt q * Nat.sqrt q) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm (Nat.sqrt q) 7 (Nat.sqrt q), ← Nat.mul_assoc]
        have hR : (10 * (Nat.sqrt J + 1)) * (10 * (Nat.sqrt J + 1)) = 100 * ((Nat.sqrt J + 1) * (Nat.sqrt J + 1)) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm (Nat.sqrt J + 1) 10 (Nat.sqrt J + 1), ← Nat.mul_assoc]
        omega
      by_cases h : 10 * (Nat.sqrt J + 1) < 7 * Nat.sqrt q
      · exfalso
        have hm := Nat.mul_le_mul (Nat.le_of_lt h) (Nat.le_of_lt h); omega
      · omega
    dsimp only [m]; omega
  have h2p : (0 : EReal) < ofNat 2 := ofNat_pos (by decide)
  have hc2 := mul_inv_cancel (ne_of_lt h2p).symm
  have hcm := mul_inv_cancel (ne_of_lt hm_pos).symm
  have hnat_er : ofNat 4 * ofNat (b + 1 - a) ≤ ofNat m := by rw [← ofNat_mul]; exact ofNat_le_iff.mpr h4_le_m
  have hm_mul := mul_le_mul_of_nonneg_right hnat_er (inv_nonneg (le_of_lt (mul_pos h2p hm_pos)))
  have h4eq : (ofNat 4 : EReal) = 2 * ofNat 2 := by change ofNat (2 * 2) = 2 * ofNat 2; rw [ofNat_mul]; rfl
  simp only [div_eq_mul_inv, inv_mul_rev] at hm_mul ⊢
  rw [h4eq] at hm_mul
  have hL : 2 * ofNat 2 * ofNat (b + 1 - a) * ((ofNat m).inv * (ofNat 2).inv) =
      ofNat (b + 1 - a) * (2 * (ofNat m).inv) := by
    have : 2 * ofNat 2 * ofNat (b + 1 - a) * ((ofNat m).inv * (ofNat 2).inv) =
        (ofNat 2 * (ofNat 2).inv) * (ofNat (b + 1 - a) * (2 * (ofNat m).inv)) := by grind
    rw [this, hc2, EReal.one_mul]
  have hR : ofNat m * ((ofNat m).inv * (ofNat 2).inv) = 1 * (ofNat 2).inv := by
    rw [← EReal.mul_assoc, hcm]
  rw [hL, hR] at hm_mul; exact hm_mul

end Part1

/-! ### Part 2: Universal Landing Contraction & Odd-Endpoint Contraction -/

section Part2

/-- Explicit landing contraction constant `γ_land = 1 - 1 / 442368`. -/
noncomputable def γ_land : EReal := 1 - 1 / ofNat 442368

/-- Explicit odd-endpoint contraction constant `γ_end = 1 - 1 / 1769472`. -/
noncomputable def γ_end : EReal := 1 - 1 / ofNat 1769472

/-- Explicit universal decay base `ρ_crit = (1 + γ_end) / 2 = 1 - 1 / 3538944`. -/
noncomputable def ρ_crit : EReal := 1 - 1 / ofNat 3538944

theorem γ_land_nonneg : 0 ≤ γ_land := by
  unfold γ_land
  have h : 1 / ofNat 442368 ≤ (1 : EReal) := by
    rw [div_le_iff (ofNat_pos (by decide : 0 < 442368)), EReal.one_mul]; exact ofNat_le_iff.mpr (by decide)
  grind

theorem γ_land_le_γ_end : γ_land ≤ γ_end := by
  unfold γ_land γ_end
  have h : (1 : EReal) / ofNat 1769472 ≤ 1 / ofNat 442368 := by
    have h1 := inv_le_inv (ofNat_pos (by decide : 0 < 442368)) (ofNat_le_iff.mpr (by decide : 442368 ≤ 1769472))
    simp only [div_eq_mul_inv, EReal.one_mul]; exact h1
  grind

theorem γ_end_nonneg : 0 ≤ γ_end := le_trans γ_land_nonneg γ_land_le_γ_end

theorem γ_end_le_one : γ_end ≤ 1 := by
  unfold γ_end; have := inv_ofNat_pos_ct (by decide : 0 < 1769472); grind

theorem ρ_crit_pos : 0 < ρ_crit := by
  unfold ρ_crit
  have h : 1 / ofNat 3538944 < (1 : EReal) := by
    have h1 := mul_lt_mul_of_pos_right (ofNat_lt_iff.mpr (by decide : 1 < 3538944))
      (inv_pos (ofNat_pos (by decide : 0 < 3538944)))
    rw [ofNat_one, EReal.one_mul, mul_inv_cancel (ne_of_lt (ofNat_pos (by decide : 0 < 3538944))).symm] at h1
    rwa [div_eq_mul_inv, EReal.one_mul]
  grind

theorem ρ_crit_lt_one : ρ_crit < 1 := by
  unfold ρ_crit; have := inv_ofNat_pos_ct (by decide : 0 < 3538944); grind

theorem half_add_half_γ_end_eq_ρ_crit : (1 / ofNat 2) + (1 / ofNat 2) * γ_end = ρ_crit := by
  unfold γ_end ρ_crit
  have h2p : (0 : EReal) < ofNat 2 := ofNat_pos (by decide)
  have h1p : (0 : EReal) < ofNat 1769472 := ofNat_pos (by decide)
  have h3p : (0 : EReal) < ofNat 3538944 := ofNat_pos (by decide)
  have hc2 := mul_inv_cancel (ne_of_lt h2p).symm
  have hc1 := mul_inv_cancel (ne_of_lt h1p).symm
  have hc3 := mul_inv_cancel (ne_of_lt h3p).symm
  have hmul : (ofNat 3538944 : EReal) = ofNat 2 * ofNat 1769472 := by rw [← ofNat_mul]
  have h2e : (ofNat 2 : EReal) = 2 := rfl
  simp only [div_eq_mul_inv, hmul, inv_mul_rev] at hc3 ⊢
  rw [h2e] at hc2 ⊢; grind

/-- Helper: if `1/3 ≤ t ≤ 1/2`, then `1/3 ≤ 1 - t`, `1/2 ≤ 1 - t`, `0 ≤ t`, and `t < 1`. -/
private theorem band_props {t : EReal} (ht_lo : 1 / ofNat 3 ≤ t) (ht_hi : t ≤ 1 / ofNat 2) :
    0 ≤ t ∧ t < 1 ∧ 1 / ofNat 3 ≤ 1 - t ∧ 1 / ofNat 2 ≤ 1 - t := by
  have h2p : (0 : EReal) < ofNat 2 := ofNat_pos (by decide)
  have h12 := half_add_half_eq_one
  have h13_le_12 : (1 : EReal) / ofNat 3 ≤ 1 / ofNat 2 := by
    simp only [div_eq_mul_inv, EReal.one_mul]
    exact inv_le_inv h2p (ofNat_le_iff.mpr (by decide : 2 ≤ 3))
  have ht0 : 0 ≤ t := le_trans (le_of_lt (inv_ofNat_pos_ct (by decide : 0 < 3))) ht_lo
  have ht1 : t < 1 := lt_of_le_of_lt ht_hi (by have := inv_ofNat_pos_ct (by decide : 0 < 2); grind)
  have h12_le : 1 / ofNat 2 ≤ 1 - t := by grind
  exact ⟨ht0, ht1, le_trans h13_le_12 h12_le, h12_le⟩

/-- Single `s = 1` contraction lift for `M_tilt`:
    if `M_tilt t (q - 1) R ((inv2Pow3 (2*q - 1))^2 * ξ) ≤ (1 - δ) * B` and all `3 ∤ η` satisfy
    `M_tilt t (q - 1) R η ≤ B`, then `M_tilt t q R ξ ≤ (1 - (1 - t)^2 * δ) * B` (for `q ≥ 1, R ≥ 2`,
    and trivially `0 ≤ ...` when `R ≤ 2*q`!). -/
private theorem M_tilt_s1_lift {t B δ : EReal}
    (ht_lo : 1 / ofNat 3 ≤ t) (ht_hi : t ≤ 1 / ofNat 2)
    {q R ξ : Nat} (hq : 1 ≤ q) (hξ : ξ % 3 ≠ 0)
    (hB : 0 ≤ B) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hIH : ∀ η, η % 3 ≠ 0 → M_tilt t (q - 1) R η ≤ B)
    (hs1 : M_tilt t (q - 1) R ((inv2Pow3 (2 * q - 1)) ^ 2 * ξ) ≤ (1 - δ) * B) :
    M_tilt t q R ξ ≤ (1 - (1 - t) ^ 2 * δ) * B := by
  obtain ⟨ht0, ht1, _, h12_le⟩ := band_props ht_lo ht_hi
  have h1t : 0 ≤ 1 - t := by grind
  have h1t_le1 : 1 - t ≤ 1 := by grind
  have hfac_nn : 0 ≤ 1 - (1 - t) ^ 2 * δ := by
    have h1 : (1 - t) ^ 2 ≤ 1 := by
      have := pow_le_pow_ct h1t h1t_le1 2
      have h12 : (1 : EReal) ^ 2 = 1 := by rw [pow_two_eq_ct, EReal.one_mul]
      rwa [h12] at this
    have hm := mul_le_mul h1 hδ1 hδ0 (le_of_lt zero_lt_one)
    rw [EReal.mul_one] at hm; grind
  -- If `R < 2`, then `2 * q ≥ 2 > R`, so `M_tilt t q R ξ = 0`!
  by_cases hR2 : R < 2
  · have hz : M_tilt t q R ξ = 0 := by
      unfold M_tilt
      rw [sumRangeR_congr (g := fun _ => 0) (fun r hr => by
        have : ¬ (2 * q ≤ r) := by omega
        simp only [this, ↓reduceIte]), sumRangeR_zero_fn]
    rw [hz]; exact mul_nonneg hfac_nn hB
  · have h1ltR : 1 < R := by omega
    have hstep := M_tilt_step_le ht0 (le_of_lt ht1) (q - 1) R ξ
    have hqeq : q - 1 + 1 = q := by omega
    have h2q1 : 2 * (q - 1) + 1 = 2 * q - 1 := by omega
    have h2q2 : 2 * (q - 1) + 2 = 2 * q := by omega
    rw [hqeq, h2q1, h2q2] at hstep
    refine le_trans hstep ?_
    have h3pow : ∀ k, ((inv2Pow3 (2 * q - 1)) ^ k * ξ) % 3 ≠ 0 := fun k =>
      inv2Pow3_pow_mul_mod3_ne_zero hq hξ
    have hpt : ∀ s, s < R →
        (if 1 ≤ s then (1 - t) ^ 2 * t ^ (s - 1) * pairCap (2 * q) s ξ *
          M_tilt t (q - 1) R ((inv2Pow3 (2 * q - 1)) ^ (s + 1) * ξ) else 0) ≤
        ((if 1 ≤ s then (1 - t) ^ 2 * t ^ (s - 1) * ofNat s else 0) -
          (if s = 1 then (1 - t) ^ 2 * δ else 0)) * B := fun s _ => by
      by_cases hs1_eq : s = 1
      · subst hs1_eq
        simp only [Nat.le_refl, ↓reduceIte, Nat.sub_self, ofNat_one]
        have hpc1 : pairCap (2 * q) 1 ξ = 1 := by unfold pairCap; simp
        rw [hpc1]
        have h1pow : t ^ 0 = (1 : EReal) := rfl
        rw [h1pow, EReal.mul_one, EReal.mul_one]
        have hm := mul_le_mul_of_nonneg_left hs1 (pow_nonneg_ct h1t 2)
        grind
      · simp only [hs1_eq, ↓reduceIte]
        have hsub0 : ∀ x : EReal, x - 0 = x := fun x => by grind
        rw [hsub0]
        split
        · have hM := hIH _ (h3pow (s + 1))
          have hcap := pairCap_le_ofNat (2 * q) s ξ
          have hw : 0 ≤ (1 - t) ^ 2 * t ^ (s - 1) := mul_nonneg (pow_nonneg_ct h1t 2) (pow_nonneg_ct ht0 (s - 1))
          have h1 := mul_le_mul_of_nonneg_left hM (mul_nonneg hw (pairCap_nonneg (2 * q) s ξ))
          have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcap hw) hB
          exact le_trans h1 h2
        · rw [EReal.zero_mul]; exact le_refl 0
    refine le_trans (sumRangeR_le hpt) ?_
    rw [sumRangeR_mul_right_spf]
    apply mul_le_mul_of_nonneg_right _ hB
    have hsub_sum : sumRangeR R (fun s =>
        (if 1 ≤ s then (1 - t) ^ 2 * t ^ (s - 1) * ofNat s else 0) -
        (if s = 1 then (1 - t) ^ 2 * δ else 0)) =
        sumRangeR R (fun s => if 1 ≤ s then (1 - t) ^ 2 * t ^ (s - 1) * ofNat s else 0) -
        sumRangeR R (fun s => if s = 1 then (1 - t) ^ 2 * δ else 0) := by
      have haux : ∀ n (f g : Nat → EReal), sumRangeR n (fun i => f i - g i) = sumRangeR n f - sumRangeR n g := by
        intro n f g; induction n with
        | zero => simp only [sumRangeR_zero]; grind
        | succ n ih => rw [sumRangeR_succ, sumRangeR_succ, sumRangeR_succ, ih]; grind
      exact haux R _ _
    rw [hsub_sum]
    have hprob := sumRangeR_pair_prob_tilt_le_one ht0 ht1 R
    have hsing : sumRangeR R (fun s => if s = 1 then (1 - t) ^ 2 * δ else 0) = (1 - t) ^ 2 * δ := by
      have hsp : R = 2 + (R - 2) := by omega
      conv => lhs; arg 1; rw [hsp]
      rw [sumRangeR_append_spf, sumRangeR_succ, sumRangeR_succ, sumRangeR_zero]
      simp only [show (0 : Nat) ≠ 1 by decide, ↓reduceIte, EReal.zero_add]
      have hz : sumRangeR (R - 2) (fun i => if 2 + i = 1 then (1 - t) ^ 2 * δ else 0) = 0 := by
        rw [sumRangeR_congr (g := fun _ => 0) (fun i _ => by
          have : 2 + i ≠ 1 := by omega
          simp only [this, ↓reduceIte]), sumRangeR_zero_fn]
      rw [hz, EReal.add_zero]
    rw [hsing]; grind

/-- Pure-`Nat` helper: `u % 4 = 0 → ((inv2Pow3 (2*q - 1))^2 * u) % 3^(2*(q-1)) = (u / 4) % 3^(2*(q-1))`. -/
private theorem inv2Pow3_sq_mul_div4_mod {q u : Nat} (hq : 2 ≤ q) (h4 : u % 4 = 0) :
    ((inv2Pow3 (2 * q - 1)) ^ 2 * u) % 3 ^ (2 * (q - 1)) = (u / 4) % 3 ^ (2 * (q - 1)) := by
  have hdiv : 3 ^ (2 * (q - 1)) ∣ 3 ^ (2 * q) :=
    ⟨9, by rw [show 2 * q = 2 * (q - 1) + 2 by omega, Nat.pow_succ, Nat.pow_succ]; omega⟩
  have h1 : ((inv2Pow3 (2 * q - 1)) ^ 2 * u) % 3 ^ (2 * q) = (u / 4) % 3 ^ (2 * q) := by
    have hu4 : 2 ^ 2 * (u / 4) = u := by change 4 * (u / 4) = u; omega
    conv => lhs; arg 1; arg 2; rw [← hu4]
    exact inv2Pow3_pow_mul_pow2_mod (by omega : 1 ≤ 2 * q) 2 (u / 4)
  rw [← Nat.mod_mod_of_dvd _ hdiv, h1, Nat.mod_mod_of_dvd _ hdiv]

/-- Folded contraction helper on `[M / K_lo, M / 2]`:
    For ANY `1/3 ≤ t ≤ 1/2`, `q ≥ 4`, `3 ∤ u0`, `u0 ≤ M / 2`, and `45 * u0 ≥ M` (`M = 3^(2*q)`):
    `M_tilt t q R u0 ≤ γ_land * B` whenever `M_tilt t q'' R η ≤ B` for all `q - 4 ≤ q'' ≤ q - 1`, `3 ∤ η`! -/
private theorem M_tilt_folded_landing_contraction {t B : EReal}
    (ht_lo : 1 / ofNat 3 ≤ t) (ht_hi : t ≤ 1 / ofNat 2)
    {q R u0 : Nat} (hq : 4 ≤ q) (hu3 : u0 % 3 ≠ 0)
    (hu_lo : 3 ^ (2 * q) ≤ 45 * u0) (hu_hi : 2 * u0 < 3 ^ (2 * q))
    (hB : 0 ≤ B)
    (hIH : ∀ q'', q - 4 ≤ q'' → q'' ≤ q - 1 → ∀ η, η % 3 ≠ 0 → M_tilt t q'' R η ≤ B) :
    M_tilt t q R u0 ≤ γ_land * B := by
  obtain ⟨ht0, ht1, h13_le, h12_le⟩ := band_props ht_lo ht_hi
  have h1t : 0 ≤ 1 - t := by grind
  -- Local helper: `M_tilt_regime1` with `K = 3` gives `1 - 1 / 6912`!
  have hreg1 : ∀ {q' u' : Nat}, q - 3 ≤ q' → q' ≤ q → 1 ≤ u' → 2 * u' < 3 ^ (2 * q') →
      u' % 3 ≠ 0 → (u' % 4 ≠ 0 ∨ 4 * u' ≥ 3 ^ (2 * q')) →
      M_tilt t q' R u' ≤ (1 - 1 / ofNat 6912) * B := fun {q' u'} hq'lo hq'hi hu1 hu2 hu3' hgood => by
    have h := M_tilt_regime1 (K := 3) (q := q') (R := R) (r := u') (t := t) (B := B)
      (by decide) ht_lo h13_le (by omega) hu1 hu2 hu3' hgood hB
      (fun η hη => hIH (q' - 1) (by omega) (by omega) η hη)
    have h6912 : (256 * 3 ^ 3 : Nat) = 6912 := by decide
    rwa [h6912] at h
  -- Local helper: if `δ0 ≥ 1 / D0` and `D0 ≤ 442368`, then `(1 - δ0) * B ≤ γ_land * B`!
  have hmon : ∀ {δ0 : EReal}, 1 / ofNat 442368 ≤ δ0 → (1 - δ0) * B ≤ γ_land * B := fun hδ => by
    unfold γ_land; exact mul_le_mul_of_nonneg_right (by grind) hB
  -- Local helper: `(1 - t)^2 ≥ 1 / 4`!
  have h1t_sq : 1 / ofNat 4 ≤ (1 - t) ^ 2 := by
    rw [pow_two_eq_ct]
    have hm := mul_le_mul h12_le h12_le (le_of_lt (inv_ofNat_pos_ct (by decide : 0 < 2))) h1t
    have h4eq : (1 : EReal) / ofNat 2 * (1 / ofNat 2) = 1 / ofNat 4 := by
      have h4 : (ofNat 4 : EReal) = ofNat 2 * ofNat 2 := by rw [← ofNat_mul]
      rw [h4]; simp only [div_eq_mul_inv, inv_mul_rev]; grind
    rwa [h4eq] at hm
  -- Local helper: 1-step reduction on `u` with `4 ∣ u ∧ 4 * u < M`!
  -- Returns `u1 = min (u / 4) (M1 - u / 4)` with `M_tilt t q' R u` reduced to `M_tilt t (q' - 1) R u1`!
  have hstep_div4 : ∀ {q' u' : Nat} {δ' : EReal},
      q - 2 ≤ q' → q' ≤ q → u' % 3 ≠ 0 → u' % 4 = 0 → 4 * u' < 3 ^ (2 * q') →
      0 ≤ δ' → δ' ≤ 1 →
      M_tilt t (q' - 1) R (min (u' / 4) (3 ^ (2 * (q' - 1)) - u' / 4)) ≤ (1 - δ') * B →
      M_tilt t q' R u' ≤ (1 - (1 / ofNat 4) * δ') * B := by
    intro q' u' δ' hq'lo hq'hi hu3' h4 hlt4 hδ0 hδ1 hsub
    have hM1 : 3 ^ (2 * q') = 9 * 3 ^ (2 * (q' - 1)) := by
      rw [show 2 * q' = 2 * (q' - 1) + 2 by omega, Nat.pow_succ, Nat.pow_succ]; omega
    have hu4_lt : u' / 4 < 3 ^ (2 * (q' - 1)) := by omega
    have heq_freq : M_tilt t (q' - 1) R ((inv2Pow3 (2 * q' - 1)) ^ 2 * u') =
        M_tilt t (q' - 1) R (min (u' / 4) (3 ^ (2 * (q' - 1)) - u' / 4)) := by
      rw [← M_tilt_mod, inv2Pow3_sq_mul_div4_mod (by omega) h4, Nat.mod_eq_of_lt hu4_lt]
      by_cases hcmp : u' / 4 ≤ 3 ^ (2 * (q' - 1)) - u' / 4
      · rw [Nat.min_eq_left hcmp]
      · rw [Nat.min_eq_right (Nat.le_of_not_ge hcmp)]
        exact (M_tilt_sub_eq t (q' - 1) R (u' / 4) hu4_lt).symm
    rw [← heq_freq] at hsub
    have hlift := M_tilt_s1_lift ht_lo ht_hi (by omega : 1 ≤ q') hu3' hB hδ0 hδ1
      (fun η hη => hIH (q' - 1) (by omega) (by omega) η hη) hsub
    refine le_trans hlift (mul_le_mul_of_nonneg_right ?_ hB)
    have hm := mul_le_mul_of_nonneg_right h1t_sq hδ0; grind
  -- Step 0 at `q`:
  have hu0_pos : 1 ≤ u0 := by have := pow3_pos_ct (2 * q); omega
  by_cases hg0 : u0 % 4 ≠ 0 ∨ 4 * u0 ≥ 3 ^ (2 * q)
  · refine le_trans (hreg1 (by omega) (Nat.le_refl q) hu0_pos hu_hi hu3 hg0) (hmon ?_)
    simp only [div_eq_mul_inv, EReal.one_mul]
    exact inv_le_inv (ofNat_pos (by decide : 0 < 6912)) (ofNat_le_iff.mpr (by decide : 6912 ≤ 442368))
  · have h4_0 : u0 % 4 = 0 := by omega
    have hlt4_0 : 4 * u0 < 3 ^ (2 * q) := by omega
    let M1 := 3 ^ (2 * (q - 1))
    have hM01 : 3 ^ (2 * q) = 9 * M1 := by
      dsimp only [M1]; rw [show 2 * q = 2 * (q - 1) + 2 by omega, Nat.pow_succ, Nat.pow_succ]; omega
    let u1 := min (u0 / 4) (M1 - u0 / 4)
    have hu1_3 : u1 % 3 ≠ 0 := by
      have hdiv3 : 3 ∣ M1 := ⟨3 ^ (2 * (q - 1) - 1), by
        dsimp only [M1]; conv => lhs; rw [show 2 * (q - 1) = (2 * (q - 1) - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]⟩
      have hu4_3 : (u0 / 4) % 3 ≠ 0 := by omega
      dsimp only [u1]; by_cases h : u0 / 4 ≤ M1 - u0 / 4
      · rwa [Nat.min_eq_left h]
      · rw [Nat.min_eq_right (Nat.le_of_not_ge h)]; omega
    -- Bound on `u1`: `M1 / 20 ≤ u1` (since `45 * u0 ≥ 9 * M1 ⇒ 20 * (u0/4) ≥ M1` and `u0/4 < 9/16 M1 ⇒ M1 - u0/4 > 7/16 M1`)!
    have hu1_lo : M1 ≤ 20 * u1 := by dsimp only [u1]; omega
    have hu1_hi : 2 * u1 < M1 := by
      have hModd : M1 % 2 = 1 := by
        dsimp only [M1]; clear hM01 hu1_3 hu1_lo u1
        induction (2 * (q - 1)) with | zero => decide | succ k ih => rw [Nat.pow_succ, Nat.mul_mod, ih]
      dsimp only [u1]; omega
    have hu1_pos : 1 ≤ u1 := by have := pow3_pos_ct (2 * (q - 1)); dsimp only [M1] at hu1_lo; omega
    -- Step 1 at `q - 1`:
    by_cases hg1 : u1 % 4 ≠ 0 ∨ 4 * u1 ≥ M1
    · have h1 := hreg1 (by omega : q - 3 ≤ q - 1) (by omega) hu1_pos hu1_hi hu1_3 hg1
      have h2 := hstep_div4 (by omega : q - 2 ≤ q) (Nat.le_refl q) hu3 h4_0 hlt4_0
        (le_of_lt (inv_ofNat_pos_ct (by decide : 0 < 6912)))
        (by rw [div_le_iff (ofNat_pos (by decide : 0 < 6912)), EReal.one_mul]; exact ofNat_le_iff.mpr (by decide))
        h1
      refine le_trans h2 (hmon ?_)
      have heq : (1 : EReal) / ofNat 4 * (1 / ofNat 6912) = 1 / ofNat 27648 := by
        have h : (ofNat 27648 : EReal) = ofNat 4 * ofNat 6912 := by rw [← ofNat_mul]
        rw [h, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, inv_mul_rev]; grind
      rw [heq]; simp only [div_eq_mul_inv, EReal.one_mul]
      exact inv_le_inv (ofNat_pos (by decide : 0 < 27648)) (ofNat_le_iff.mpr (by decide : 27648 ≤ 442368))
    · have h4_1 : u1 % 4 = 0 := by omega
      have hlt4_1 : 4 * u1 < M1 := by omega
      let M2 := 3 ^ (2 * (q - 2))
      have hM12 : M1 = 9 * M2 := by
        dsimp only [M1, M2]; rw [show 2 * (q - 1) = 2 * (q - 2) + 2 by omega, Nat.pow_succ, Nat.pow_succ]; omega
      let u2 := min (u1 / 4) (M2 - u1 / 4)
      have hu2_3 : u2 % 3 ≠ 0 := by
        have hdiv3 : 3 ∣ M2 := ⟨3 ^ (2 * (q - 2) - 1), by
          dsimp only [M2]; conv => lhs; rw [show 2 * (q - 2) = (2 * (q - 2) - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]⟩
        have hu4_3 : (u1 / 4) % 3 ≠ 0 := by omega
        dsimp only [u2]; by_cases h : u1 / 4 ≤ M2 - u1 / 4
        · rwa [Nat.min_eq_left h]
        · rw [Nat.min_eq_right (Nat.le_of_not_ge h)]; omega
      have hu2_lo : 9 * M2 ≤ 80 * u2 := by dsimp only [u2]; omega
      have hu2_hi : 2 * u2 < M2 := by
        have hModd : M2 % 2 = 1 := by
          dsimp only [M2]; clear hM12 hu2_3 hu2_lo u2
          induction (2 * (q - 2)) with | zero => decide | succ k ih => rw [Nat.pow_succ, Nat.mul_mod, ih]
        dsimp only [u2]; omega
      have hu2_pos : 1 ≤ u2 := by have := pow3_pos_ct (2 * (q - 2)); dsimp only [M2] at hu2_lo; omega
      -- Step 2 at `q - 2`:
      by_cases hg2 : u2 % 4 ≠ 0 ∨ 4 * u2 ≥ M2
      · have h1 := hreg1 (by omega : q - 3 ≤ q - 2) (by omega) hu2_pos hu2_hi hu2_3 hg2
        have h2 := hstep_div4 (by omega : q - 2 ≤ q - 1) (by omega) hu1_3 h4_1 hlt4_1
          (le_of_lt (inv_ofNat_pos_ct (by decide : 0 < 6912)))
          (by rw [div_le_iff (ofNat_pos (by decide : 0 < 6912)), EReal.one_mul]; exact ofNat_le_iff.mpr (by decide))
          h1
        have heq1 : (1 : EReal) / ofNat 4 * (1 / ofNat 6912) = 1 / ofNat 27648 := by
          have h : (ofNat 27648 : EReal) = ofNat 4 * ofNat 6912 := by rw [← ofNat_mul]
          rw [h, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, inv_mul_rev]; grind
        rw [heq1] at h2
        have h3 := hstep_div4 (by omega : q - 2 ≤ q) (Nat.le_refl q) hu3 h4_0 hlt4_0
          (le_of_lt (inv_ofNat_pos_ct (by decide : 0 < 27648)))
          (by rw [div_le_iff (ofNat_pos (by decide : 0 < 27648)), EReal.one_mul]; exact ofNat_le_iff.mpr (by decide))
          h2
        refine le_trans h3 (hmon ?_)
        have heq2 : (1 : EReal) / ofNat 4 * (1 / ofNat 27648) = 1 / ofNat 110592 := by
          have h : (ofNat 110592 : EReal) = ofNat 4 * ofNat 27648 := by rw [← ofNat_mul]
          rw [h, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, inv_mul_rev]; grind
        rw [heq2]; simp only [div_eq_mul_inv, EReal.one_mul]
        exact inv_le_inv (ofNat_pos (by decide : 0 < 110592)) (ofNat_le_iff.mpr (by decide : 110592 ≤ 442368))
      · -- Step 3 at `q - 3`: GUARANTEED `4 * u3 ≥ M3` since `(9/4)^3 / 45 = 81 / 320 > 1 / 4`!
        have h4_2 : u2 % 4 = 0 := by omega
        have hlt4_2 : 4 * u2 < M2 := by omega
        let M3 := 3 ^ (2 * (q - 3))
        have hM23 : M2 = 9 * M3 := by
          dsimp only [M2, M3]; rw [show 2 * (q - 2) = 2 * (q - 3) + 2 by omega, Nat.pow_succ, Nat.pow_succ]; omega
        let u3 := min (u2 / 4) (M3 - u2 / 4)
        have hu3_3 : u3 % 3 ≠ 0 := by
          have hdiv3 : 3 ∣ M3 := ⟨3 ^ (2 * (q - 3) - 1), by
            dsimp only [M3]; conv => lhs; rw [show 2 * (q - 3) = (2 * (q - 3) - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]⟩
          have hu4_3 : (u2 / 4) % 3 ≠ 0 := by omega
          dsimp only [u3]; by_cases h : u2 / 4 ≤ M3 - u2 / 4
          · rwa [Nat.min_eq_left h]
          · rw [Nat.min_eq_right (Nat.le_of_not_ge h)]; omega
        have hu3_ge4 : 4 * u3 ≥ M3 := by dsimp only [u3]; omega
        have hu3_hi : 2 * u3 < M3 := by
          have hModd : M3 % 2 = 1 := by
            dsimp only [M3]; clear hM23 hu3_3 hu3_ge4 u3
            induction (2 * (q - 3)) with | zero => decide | succ k ih => rw [Nat.pow_succ, Nat.mul_mod, ih]
          dsimp only [u3]; omega
        have hu3_pos : 1 ≤ u3 := by have := pow3_pos_ct (2 * (q - 3)); dsimp only [M3] at hu3_ge4; omega
        have h1 := hreg1 (by omega : q - 3 ≤ q - 3) (by omega) hu3_pos hu3_hi hu3_3 (Or.inr hu3_ge4)
        have h2 := hstep_div4 (by omega : q - 2 ≤ q - 2) (by omega) hu2_3 h4_2 hlt4_2
          (le_of_lt (inv_ofNat_pos_ct (by decide : 0 < 6912)))
          (by rw [div_le_iff (ofNat_pos (by decide : 0 < 6912)), EReal.one_mul]; exact ofNat_le_iff.mpr (by decide))
          h1
        have heq1 : (1 : EReal) / ofNat 4 * (1 / ofNat 6912) = 1 / ofNat 27648 := by
          have h : (ofNat 27648 : EReal) = ofNat 4 * ofNat 6912 := by rw [← ofNat_mul]
          rw [h, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, inv_mul_rev]; grind
        rw [heq1] at h2
        have h3 := hstep_div4 (by omega : q - 2 ≤ q - 1) (by omega) hu1_3 h4_1 hlt4_1
          (le_of_lt (inv_ofNat_pos_ct (by decide : 0 < 27648)))
          (by rw [div_le_iff (ofNat_pos (by decide : 0 < 27648)), EReal.one_mul]; exact ofNat_le_iff.mpr (by decide))
          h2
        have heq2 : (1 : EReal) / ofNat 4 * (1 / ofNat 27648) = 1 / ofNat 110592 := by
          have h : (ofNat 110592 : EReal) = ofNat 4 * ofNat 27648 := by rw [← ofNat_mul]
          rw [h, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, inv_mul_rev]; grind
        rw [heq2] at h3
        have h4 := hstep_div4 (by omega : q - 2 ≤ q) (Nat.le_refl q) hu3 h4_0 hlt4_0
          (le_of_lt (inv_ofNat_pos_ct (by decide : 0 < 110592)))
          (by rw [div_le_iff (ofNat_pos (by decide : 0 < 110592)), EReal.one_mul]; exact ofNat_le_iff.mpr (by decide))
          h3
        have heq3 : (1 : EReal) / ofNat 4 * (1 / ofNat 110592) = 1 / ofNat 442368 := by
          have h : (ofNat 442368 : EReal) = ofNat 4 * ofNat 110592 := by rw [← ofNat_mul]
          rw [h, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, inv_mul_rev]; grind
        rw [heq3] at h4
        exact h4

/-- **HEADLINE THEOREM 2A — UNIVERSAL LANDING CONTRACTION (`M_tilt_landing_contraction`)**:
    For ANY `1/3 ≤ t ≤ 1/2`, `q ≥ 4`, `3 ∤ ξ`, whenever `r = ξ % 3^(2*q)` satisfies
    `3^(2*q) ≤ 45 * r` and `10 * r ≤ 9 * 3^(2*q)`:
      `M_tilt t q R ξ ≤ γ_land * B`! -/
theorem M_tilt_landing_contraction {t B : EReal}
    (ht_lo : 1 / ofNat 3 ≤ t) (ht_hi : t ≤ 1 / ofNat 2)
    {q R ξ : Nat} (hq : 4 ≤ q) (hξ : ξ % 3 ≠ 0)
    (hr_lo : 3 ^ (2 * q) ≤ 45 * (ξ % 3 ^ (2 * q)))
    (hr_hi : 10 * (ξ % 3 ^ (2 * q)) ≤ 9 * 3 ^ (2 * q))
    (hB : 0 ≤ B)
    (hIH : ∀ q'', q - 4 ≤ q'' → q'' ≤ q - 1 → ∀ η, η % 3 ≠ 0 → M_tilt t q'' R η ≤ B) :
    M_tilt t q R ξ ≤ γ_land * B := by
  let M := 3 ^ (2 * q)
  let r := ξ % M
  let u0 := min r (M - r)
  change M ≤ 45 * r at hr_lo
  change 10 * r ≤ 9 * M at hr_hi
  have hModd : M % 2 = 1 := by
    dsimp only [M]; clear hr_lo hr_hi r u0
    induction (2 * q) with | zero => decide | succ k ih => rw [Nat.pow_succ, Nat.mul_mod, ih]
  have hdiv3 : 3 ∣ M := ⟨3 ^ (2 * q - 1), by
    dsimp only [M]; conv => lhs; rw [show 2 * q = (2 * q - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]⟩
  have hr3 : r % 3 ≠ 0 := by dsimp only [r]; rw [Nat.mod_mod_of_dvd _ hdiv3]; exact hξ
  have hu3 : u0 % 3 ≠ 0 := by
    dsimp only [u0]; by_cases h : r ≤ M - r
    · rwa [Nat.min_eq_left h]
    · rw [Nat.min_eq_right (Nat.le_of_not_ge h)]
      have hM3 : M % 3 = 0 := Nat.mod_eq_zero_of_dvd hdiv3
      omega
  have hu_lo : M ≤ 45 * u0 := by dsimp only [u0]; omega
  have hu_hi : 2 * u0 < M := by dsimp only [u0]; omega
  have heq : M_tilt t q R ξ = M_tilt t q R u0 := by
    rw [← M_tilt_mod]
    change M_tilt t q R r = M_tilt t q R u0
    dsimp only [u0]
    by_cases h : r ≤ M - r
    · rw [Nat.min_eq_left h]
    · rw [Nat.min_eq_right (Nat.le_of_not_ge h)]
      have hr_lt : r < M := Nat.mod_lt _ (pow3_pos_ct (2 * q))
      exact (M_tilt_sub_eq t q R r hr_lt).symm
  rw [heq]
  exact M_tilt_folded_landing_contraction ht_lo ht_hi hq hu3 hu_lo hu_hi hB hIH

/-- Pure-`Nat` helper: `c = inv2Pow3 (2*q0 - 1)`, `q' ≤ q0`, `r0 = 2^D * u` gives
    `(c ^ s * r0) % 3^(2*q') = (2^(D - s) * u) % 3^(2*q')` for `s ≤ D`! -/
private theorem inv2Pow3_pow_mul_shift_mod {q0 q' D u s : Nat}
    (hq' : 1 ≤ q') (hle : q' ≤ q0) (hs : s ≤ D) :
    ((inv2Pow3 (2 * q0 - 1)) ^ s * (2 ^ D * u)) % 3 ^ (2 * q') =
      (2 ^ (D - s) * u) % 3 ^ (2 * q') := by
  have hdiv : 3 ^ (2 * q') ∣ 3 ^ (2 * q0) :=
    ⟨3 ^ (2 * q0 - 2 * q'), by rw [← Nat.pow_add, show 2 * q' + (2 * q0 - 2 * q') = 2 * q0 by omega]⟩
  have hfull : ((inv2Pow3 (2 * q0 - 1)) ^ s * (2 ^ D * u)) % 3 ^ (2 * q0) =
      (2 ^ (D - s) * u) % 3 ^ (2 * q0) := by
    have hsplit : 2 ^ D * u = 2 ^ s * (2 ^ (D - s) * u) := by
      rw [← Nat.mul_assoc, ← Nat.pow_add, show s + (D - s) = D by omega]
    rw [hsplit]
    exact inv2Pow3_pow_mul_pow2_mod (by omega : 1 ≤ 2 * q0) s (2 ^ (D - s) * u)
  rw [← Nat.mod_mod_of_dvd _ hdiv, hfull, Nat.mod_mod_of_dvd _ hdiv]

/-- Pure-`Nat` helper: for `q' ≥ 5`, `u` odd, `3 ∤ u`, `45 * u < 3^(2*q')`, BOTH `(c^(D+1) * (2^D * u))`
    and `(c^(D+2) * (2^D * u))` modulo `M'' = 3^(2*(q' - 1))` lie in `[M'' / 45, 9 * M'' / 10]`! -/
private theorem odd_endpoint_shifts_in_landing_zone {q0 q' D u : Nat}
    (hq' : 5 ≤ q') (hle : q' ≤ q0) (hu_odd : u % 2 = 1) (hu_lt : 45 * u < 3 ^ (2 * q')) :
    let c := inv2Pow3 (2 * q0 - 1)
    let M'' := 3 ^ (2 * (q' - 1))
    (M'' ≤ 45 * ((c ^ (D + 1) * (2 ^ D * u)) % M'') ∧
      10 * ((c ^ (D + 1) * (2 ^ D * u)) % M'') ≤ 9 * M'') ∧
    (M'' ≤ 45 * ((c ^ (D + 2) * (2 ^ D * u)) % M'') ∧
      10 * ((c ^ (D + 2) * (2 ^ D * u)) % M'') ≤ 9 * M'') := by
  intro c M''
  have hM_eq : 3 ^ (2 * q') = 9 * M'' := by
    dsimp only [M'']; rw [show 2 * q' = 2 * (q' - 1) + 2 by omega, Nat.pow_succ, Nat.pow_succ]; omega
  have h5u : 5 * u < M'' := by omega
  have hModd : M'' % 2 = 1 := by
    dsimp only [M'']; clear hM_eq h5u hu_lt
    induction (2 * (q' - 1)) with | zero => decide | succ k ih => rw [Nat.pow_succ, Nat.mul_mod, ih]
  have h2c : (2 * c) % M'' = 1 := by
    have hdiv : M'' ∣ 3 ^ (2 * q0) :=
      ⟨3 ^ (2 * q0 - 2 * (q' - 1)), by dsimp only [M'']; rw [← Nat.pow_add, show 2 * (q' - 1) + (2 * q0 - 2 * (q' - 1)) = 2 * q0 by omega]⟩
    have h1 := two_mul_inv2Pow3_mod (2 * q0 - 1)
    rw [show 2 * q0 - 1 + 1 = 2 * q0 by omega] at h1
    have h2 := congrArg (· % M'') h1
    rw [Nat.mod_mod_of_dvd _ hdiv] at h2
    have hMge2 : 2 ≤ M'' := by dsimp only [M'']; have := Nat.pow_le_pow_right (by decide : 1 ≤ 3) (by omega : 1 ≤ 2 * (q' - 1)); omega
    rwa [Nat.mod_eq_of_lt (by omega : 1 < M'')] at h2
  have hD_mod : (c ^ D * (2 ^ D * u)) % M'' = u := by
    have h1 := inv2Pow3_pow_mul_shift_mod (q0 := q0) (q' := q' - 1) (D := D) (u := u) (s := D) (by omega) (by omega) (Nat.le_refl D)
    rw [Nat.sub_self, Nat.pow_zero, Nat.one_mul, Nat.mod_eq_of_lt (by omega : u < M'')] at h1
    exact h1
  -- (1) `(c^(D+1) * (2^D * u)) % M'' = (M'' + u) / 2`!
  have hu_mod : u % M'' = u := Nat.mod_eq_of_lt (by omega)
  have h1_val : (c ^ (D + 1) * (2 ^ D * u)) % M'' = (M'' + u) / 2 := by
    have hrew : (c ^ (D + 1) * (2 ^ D * u)) % M'' = (c * u) % M'' := by
      rw [Nat.pow_succ, Nat.mul_comm (c ^ D) c, Nat.mul_assoc, Nat.mul_mod c, hD_mod]
      conv => rhs; rw [Nat.mul_mod c u, hu_mod]
    rw [hrew]
    have h2eq : (2 * ((M'' + u) / 2)) % M'' = u % M'' := by
      have : 2 * ((M'' + u) / 2) = M'' + u := by omega
      rw [this, Nat.add_mod_left]
    have hmul : (c * u) % M'' = (c * (2 * ((M'' + u) / 2))) % M'' := by
      rw [Nat.mul_mod c u, ← h2eq, ← Nat.mul_mod]
    rw [hmul, ← Nat.mul_assoc, Nat.mul_comm c 2, Nat.mul_mod (2 * c), h2c, Nat.one_mul, Nat.mod_mod,
        Nat.mod_eq_of_lt (by omega : (M'' + u) / 2 < M'')]
  -- (2) `4 * r2 = m * M'' + u` with `m ∈ {1, 2, 3}`, so `r2 ∈ [M''/4, 4*M''/5]`!
  have h2_bd : M'' ≤ 45 * ((c ^ (D + 2) * (2 ^ D * u)) % M'') ∧
      10 * ((c ^ (D + 2) * (2 ^ D * u)) % M'') ≤ 9 * M'' := by
    let r2 := (c ^ (D + 2) * (2 ^ D * u)) % M''
    have hr2_lt : r2 < M'' := Nat.mod_lt _ (pow3_pos_ct _)
    have h4r2 : (4 * r2) % M'' = u := by
      have hrew : r2 = (c * (c * u)) % M'' := by
        dsimp only [r2]
        rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_comm (c ^ D * c) c, Nat.mul_assoc, Nat.mul_mod c]
        have hstep : (c ^ D * c * (2 ^ D * u)) % M'' = (c * u) % M'' := by
          rw [Nat.mul_comm (c ^ D) c, Nat.mul_assoc, Nat.mul_mod c, hD_mod]
          conv => rhs; rw [Nat.mul_mod c u, hu_mod]
        rw [hstep, ← Nat.mul_mod]
      rw [hrew, Nat.mul_mod 4, Nat.mod_mod, ← Nat.mul_mod]
      have hassoc : 4 * (c * (c * u)) = (2 * c) * ((2 * c) * u) := by
        have h4 : (4 : Nat) = 2 * 2 := rfl
        rw [h4]; ac_rfl
      rw [hassoc, Nat.mul_mod (2 * c), h2c, Nat.one_mul, Nat.mod_mod,
          Nat.mul_mod (2 * c), h2c, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
    have hdm := Nat.div_add_mod (4 * r2) M''
    rw [h4r2] at hdm
    have hq_lt : (4 * r2) / M'' < 4 := by
      have : 4 * r2 < M'' * 4 := by omega
      exact Nat.div_lt_of_lt_mul this
    have hq_ge1 : 1 ≤ (4 * r2) / M'' := by
      by_cases hz : (4 * r2) / M'' = 0
      · rw [hz, Nat.mul_zero, Nat.zero_add] at hdm; omega
      · exact Nat.pos_of_ne_zero hz
    generalize hqm : (4 * r2) / M'' = qm at hdm hq_lt hq_ge1
    have hcases : qm = 1 ∨ qm = 2 ∨ qm = 3 := by omega
    refine ⟨?_, ?_⟩ <;> (rcases hcases with rfl | rfl | rfl <;> (dsimp only [r2] at hdm; omega))
  refine ⟨⟨?_, ?_⟩, h2_bd⟩ <;> (rw [h1_val]; omega)

/-- **HEADLINE THEOREM 2B — ODD-ENDPOINT CONTRACTIONS (`H_tilt_odd_endpoint_contraction`, `G_tilt_odd_endpoint_contraction`)**:
    At `s = D`, whenever `5 ≤ q' ≤ q0`, `u` is odd, `3 ∤ u`, and `45 * u < 3^(2*q')`, BOTH `H_tilt`
    and `G_tilt` contract by `γ_end = 1 - 1 / 1769472`! -/
theorem H_tilt_odd_endpoint_contraction {t B : EReal}
    (ht_lo : 1 / ofNat 3 ≤ t) (ht_hi : t ≤ 1 / ofNat 2)
    {q0 q' R D u : Nat} (hq' : 5 ≤ q') (hle : q' ≤ q0)
    (hu_odd : u % 2 = 1) (hu3 : u % 3 ≠ 0) (hu_lt : 45 * u < 3 ^ (2 * q'))
    (hB : 0 ≤ B)
    (hIH : ∀ q'', q' - 5 ≤ q'' → q'' ≤ q' - 1 → ∀ η, η % 3 ≠ 0 → M_tilt t q'' R η ≤ B) :
    H_tilt t q' R (inv2Pow3 (2 * q0 - 1)) (2 ^ D * u) D ≤ γ_end * B := by
  obtain ⟨ht0, ht1, _, h12_le⟩ := band_props ht_lo ht_hi
  have h1t : 0 ≤ 1 - t := by grind
  let c := inv2Pow3 (2 * q0 - 1)
  have h3pow : ∀ m, (c ^ m * (2 ^ D * u)) % 3 ≠ 0 := fun m =>
    inv2Pow3_pow_mul_mod3_ne_zero (by omega) (pow2_mul_mod3_ne_zero hu3)
  unfold H_tilt
  have hqne : q' ≠ 0 := by omega
  simp only [hqne, ↓reduceIte]
  cases R with
  | zero => rw [sumRangeR_zero]; exact mul_nonneg γ_end_nonneg hB
  | succ R =>
    have ⟨⟨hlo1, hhi1⟩, _⟩ := odd_endpoint_shifts_in_landing_zone (D := D) hq' hle hu_odd hu_lt
    have hland := M_tilt_landing_contraction ht_lo ht_hi (q := q' - 1) (R := R + 1)
      (ξ := c ^ (D + 1) * (2 ^ D * u)) (by omega) (h3pow (D + 1)) hlo1 hhi1 hB
      (fun q'' h1 h2 η hη => hIH q'' (by omega) (by omega) η hη)
    -- Split `sumRangeR (R + 1)` into `a = 0` (`≤ (1 - t) * γ_land * B`) and `a ≥ 1` (`≤ t * B`)!
    conv => lhs; arg 1; rw [show R + 1 = 1 + R by omega]
    rw [sumRangeR_append_spf, sumRangeR_succ, sumRangeR_zero, EReal.zero_add]
    have ha0 : (1 - t) * t ^ 0 * M_tilt t (q' - 1) (R + 1) (c ^ (D + 0 + 1) * (2 ^ D * u)) ≤
        (1 - t) * (γ_land * B) := by
      have hp0 : t ^ 0 = (1 : EReal) := rfl
      rw [hp0, EReal.mul_one, Nat.add_zero]
      exact mul_le_mul_of_nonneg_left hland h1t
    have hrest : sumRangeR R (fun i => (1 - t) * t ^ (1 + i) *
          M_tilt t (q' - 1) (R + 1) (c ^ (D + (1 + i) + 1) * (2 ^ D * u))) ≤ t * B := by
      have h1 : sumRangeR R (fun i => (1 - t) * t ^ (1 + i) *
            M_tilt t (q' - 1) (R + 1) (c ^ (D + (1 + i) + 1) * (2 ^ D * u))) ≤
          sumRangeR R (fun i => (1 - t) * t ^ (1 + i) * B) :=
        sumRangeR_le fun i _ =>
          mul_le_mul_of_nonneg_left (hIH (q' - 1) (by omega) (Nat.le_refl _) _ (h3pow _))
            (mul_nonneg h1t (pow_nonneg_ct ht0 (1 + i)))
      refine le_trans h1 ?_
      rw [sumRangeR_mul_right_spf]
      apply mul_le_mul_of_nonneg_right _ hB
      have hrew : sumRangeR R (fun i => (1 - t) * t ^ (1 + i)) =
          t * sumRangeR R (fun i => (1 - t) * t ^ i) := by
        rw [← sumRangeR_mul_left]
        exact sumRangeR_congr fun i _ => by
          have hp : t ^ (1 + i) = t * t ^ i := by rw [pow_add_spf]; change (1 * t) * t ^ i = _; rw [EReal.one_mul]
          rw [hp]; grind
      rw [hrew]
      have hg := mul_le_mul_of_nonneg_left (sumRangeR_geom_tilt_le_one ht0 ht1 R) ht0
      rwa [EReal.mul_one] at hg
    refine le_trans (add_le_add ha0 hrest) ?_
    have hcomb : (1 - t) * (γ_land * B) + t * B = (1 - (1 - t) * (1 - γ_land)) * B := by grind
    rw [hcomb]
    apply mul_le_mul_of_nonneg_right _ hB
    unfold γ_land γ_end
    have hmul := mul_le_mul_of_nonneg_right h12_le (le_of_lt (inv_ofNat_pos_ct (by decide : 0 < 442368)))
    have hle : (1 : EReal) / ofNat 1769472 ≤ 1 / ofNat 2 * (1 / ofNat 442368) := by
      have h1 : (1 : EReal) / ofNat 2 * (1 / ofNat 442368) = 1 / ofNat 884736 := by
        have h : (ofNat 884736 : EReal) = ofNat 2 * ofNat 442368 := by rw [← ofNat_mul]
        rw [h, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, inv_mul_rev]; grind
      rw [h1]; simp only [div_eq_mul_inv, EReal.one_mul]
      exact inv_le_inv (ofNat_pos (by decide : 0 < 884736)) (ofNat_le_iff.mpr (by decide : 884736 ≤ 1769472))
    grind

theorem G_tilt_odd_endpoint_contraction {t B : EReal}
    (ht_lo : 1 / ofNat 3 ≤ t) (ht_hi : t ≤ 1 / ofNat 2)
    {q0 q' R D u : Nat} (hq' : 5 ≤ q') (hle : q' ≤ q0)
    (hu_odd : u % 2 = 1) (hu3 : u % 3 ≠ 0) (hu_lt : 45 * u < 3 ^ (2 * q'))
    (hB : 0 ≤ B)
    (hIH : ∀ q'', q' - 5 ≤ q'' → q'' ≤ q' - 1 → ∀ η, η % 3 ≠ 0 → M_tilt t q'' R η ≤ B) :
    G_tilt t q' R (inv2Pow3 (2 * q0 - 1)) (2 ^ D * u) D ≤ γ_end * B := by
  obtain ⟨ht0, ht1, _, h12_le⟩ := band_props ht_lo ht_hi
  have h1t : 0 ≤ 1 - t := by grind
  let c := inv2Pow3 (2 * q0 - 1)
  have h3pow : ∀ m, (c ^ m * (2 ^ D * u)) % 3 ≠ 0 := fun m =>
    inv2Pow3_pow_mul_mod3_ne_zero (by omega) (pow2_mul_mod3_ne_zero hu3)
  -- Helper: `H_tilt t q' R c (2^D * u) s ≤ B` for EVERY `s`!
  have hH_le_B : ∀ s, H_tilt t q' R c (2 ^ D * u) s ≤ B := fun s => by
    unfold H_tilt; have hqne : q' ≠ 0 := by omega
    simp only [hqne, ↓reduceIte]
    have h1 : sumRangeR R (fun a => (1 - t) * t ^ a * M_tilt t (q' - 1) R (c ^ (s + a + 1) * (2 ^ D * u))) ≤
        sumRangeR R (fun a => (1 - t) * t ^ a * B) :=
      sumRangeR_le fun a _ =>
        mul_le_mul_of_nonneg_left (hIH (q' - 1) (by omega) (Nat.le_refl _) _ (h3pow _))
          (mul_nonneg h1t (pow_nonneg_ct ht0 a))
    refine le_trans h1 ?_
    rw [sumRangeR_mul_right_spf]
    have hg := mul_le_mul_of_nonneg_right (sumRangeR_geom_tilt_le_one ht0 ht1 R) hB
    rwa [EReal.one_mul] at hg
  unfold G_tilt
  have hqne : q' ≠ 0 := by omega
  simp only [hqne, ↓reduceIte]
  cases R with
  | zero => rw [sumRangeR_zero]; exact mul_nonneg γ_end_nonneg hB
  | succ R =>
    -- Split `a1 = 0` (`(1 - t) * H_tilt ... (D + 1)`) and `a1 ≥ 1` (`≤ t * B`)!
    -- Inside `H_tilt ... (D + 1)`, split `a2 = 0` (`(1 - t) * M_tilt (q' - 1) (c^(D + 2) * (2^D * u)) ≤ (1 - t) * γ_land * B`) and `a2 ≥ 1` (`≤ t * B`)!
    have ⟨_, ⟨hlo2, hhi2⟩⟩ := odd_endpoint_shifts_in_landing_zone (D := D) hq' hle hu_odd hu_lt
    have hland2 := M_tilt_landing_contraction ht_lo ht_hi (q := q' - 1) (R := R + 1)
      (ξ := c ^ (D + 2) * (2 ^ D * u)) (by omega) (h3pow (D + 2)) hlo2 hhi2 hB
      (fun q'' h1 h2 η hη => hIH q'' (by omega) (by omega) η hη)
    have hH_D1 : H_tilt t q' (R + 1) c (2 ^ D * u) (D + 1) ≤ (1 - (1 - t) * (1 - γ_land)) * B := by
      unfold H_tilt; simp only [hqne, ↓reduceIte]
      conv => lhs; arg 1; rw [show R + 1 = 1 + R by omega]
      rw [sumRangeR_append_spf, sumRangeR_succ, sumRangeR_zero, EReal.zero_add]
      have ha0 : (1 - t) * t ^ 0 * M_tilt t (q' - 1) (R + 1) (c ^ (D + 1 + 0 + 1) * (2 ^ D * u)) ≤
          (1 - t) * (γ_land * B) := by
        have hp0 : t ^ 0 = (1 : EReal) := rfl
        rw [hp0, EReal.mul_one, show D + 1 + 0 + 1 = D + 2 by omega]
        exact mul_le_mul_of_nonneg_left hland2 h1t
      have hrest : sumRangeR R (fun i => (1 - t) * t ^ (1 + i) *
            M_tilt t (q' - 1) (R + 1) (c ^ (D + 1 + (1 + i) + 1) * (2 ^ D * u))) ≤ t * B := by
        have h1 := sumRangeR_le (n := R) (g := fun i => (1 - t) * t ^ (1 + i) * B) fun i _ =>
          mul_le_mul_of_nonneg_left
            (hIH (q' - 1) (by omega) (Nat.le_refl _) (c ^ (D + 1 + (1 + i) + 1) * (2 ^ D * u))
              (h3pow (D + 1 + (1 + i) + 1)))
            (mul_nonneg h1t (pow_nonneg_ct ht0 (1 + i)))
        refine le_trans h1 ?_
        rw [sumRangeR_mul_right_spf]
        apply mul_le_mul_of_nonneg_right _ hB
        have hrew : sumRangeR R (fun i => (1 - t) * t ^ (1 + i)) =
            t * sumRangeR R (fun i => (1 - t) * t ^ i) := by
          rw [← sumRangeR_mul_left]
          exact sumRangeR_congr fun i _ => by
            have hp : t ^ (1 + i) = t * t ^ i := by rw [pow_add_spf]; change (1 * t) * t ^ i = _; rw [EReal.one_mul]
            rw [hp]; grind
        rw [hrew]
        have hg := mul_le_mul_of_nonneg_left (sumRangeR_geom_tilt_le_one ht0 ht1 R) ht0
        rwa [EReal.mul_one] at hg
      have hcomb := add_le_add ha0 hrest
      grind
    conv => lhs; arg 1; rw [show R + 1 = 1 + R by omega]
    rw [sumRangeR_append_spf, sumRangeR_succ, sumRangeR_zero, EReal.zero_add]
    have ha0 : (1 - t) * t ^ 0 * H_tilt t q' (R + 1) c (2 ^ D * u) (D + 0 + 1) ≤
        (1 - t) * ((1 - (1 - t) * (1 - γ_land)) * B) := by
      have hp0 : t ^ 0 = (1 : EReal) := rfl
      rw [hp0, EReal.mul_one, Nat.add_zero]
      exact mul_le_mul_of_nonneg_left hH_D1 h1t
    have hrest : sumRangeR R (fun i => (1 - t) * t ^ (1 + i) *
          H_tilt t q' (R + 1) c (2 ^ D * u) (D + (1 + i) + 1)) ≤ t * B := by
      have h1 := sumRangeR_le (n := R) (g := fun i => (1 - t) * t ^ (1 + i) * B) fun i _ =>
        mul_le_mul_of_nonneg_left (hH_le_B (D + (1 + i) + 1)) (mul_nonneg h1t (pow_nonneg_ct ht0 (1 + i)))
      refine le_trans h1 ?_
      rw [sumRangeR_mul_right_spf]
      apply mul_le_mul_of_nonneg_right _ hB
      have hrew : sumRangeR R (fun i => (1 - t) * t ^ (1 + i)) =
          t * sumRangeR R (fun i => (1 - t) * t ^ i) := by
        rw [← sumRangeR_mul_left]
        exact sumRangeR_congr fun i _ => by
          have hp : t ^ (1 + i) = t * t ^ i := by rw [pow_add_spf]; change (1 * t) * t ^ i = _; rw [EReal.one_mul]
          rw [hp]; grind
      rw [hrew]
      have hg := mul_le_mul_of_nonneg_left (sumRangeR_geom_tilt_le_one ht0 ht1 R) ht0
      rwa [EReal.mul_one] at hg
    refine le_trans (add_le_add ha0 hrest) ?_
    have hcomb : (1 - t) * ((1 - (1 - t) * (1 - γ_land)) * B) + t * B =
        (1 - (1 - t) * (1 - t) * (1 - γ_land)) * B := by grind
    rw [hcomb]
    apply mul_le_mul_of_nonneg_right _ hB
    unfold γ_land γ_end
    have h1t2 : 1 / ofNat 4 ≤ (1 - t) * (1 - t) := by
      have hm := mul_le_mul h12_le h12_le (le_of_lt (inv_ofNat_pos_ct (by decide : 0 < 2))) h1t
      have h4eq : (1 : EReal) / ofNat 2 * (1 / ofNat 2) = 1 / ofNat 4 := by
        have h : (ofNat 4 : EReal) = ofNat 2 * ofNat 2 := by rw [← ofNat_mul]
        rw [h]; simp only [div_eq_mul_inv, inv_mul_rev]; grind
      rwa [h4eq] at hm
    have hmul := mul_le_mul_of_nonneg_right h1t2 (le_of_lt (inv_ofNat_pos_ct (by decide : 0 < 442368)))
    have heq : (1 : EReal) / ofNat 4 * (1 / ofNat 442368) = 1 / ofNat 1769472 := by
      have h : (ofNat 1769472 : EReal) = ofNat 4 * ofNat 442368 := by rw [← ofNat_mul]
      rw [h, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, inv_mul_rev]; grind
    grind

end Part2

/-! ### Part 3: Absorbing Stopping-Time Pascal Unrolling -/

section Part3

/-- The exact stopping barrier `Hit q D u k s`: `3^(2*(q - k/2)) ≤ 45 * (2^(D - s) * u)`. -/
def Hit (q D u k s : Nat) : Prop :=
  3 ^ (2 * (q - k / 2)) ≤ 45 * (2 ^ (D - s) * u)

/-- Exact finite-horizon absorbing stopping-time bound `W_stop`:
    starts at `(k, s)`, runs `d` Pascal steps forward (to `s + d`), absorbing permanently at
    `γ_land * B` the moment `Hit` is entered! -/
noncomputable def W_stop (t : EReal) (q R D u : Nat) (B : EReal) : Nat → Nat → Nat → EReal
  | 0, k, s =>
      if Hit q D u k s then γ_land * B
      else Phi_tilt t q R (inv2Pow3 (2 * q - 1)) (2 ^ D * u) k s
  | d + 1, k, s =>
      if Hit q D u k s then γ_land * B
      else (1 - t) * W_stop t q R D u B d (k + 1) (s + 1) +
           t * W_stop t q R D u B d k (s + 1)

/-- Pure binomial expectation `E_binom t d k g = ∑_{j ≤ d} C(d, j) * (1 - t)^j * t^(d - j) * g (k + j)`. -/
noncomputable def E_binom (t : EReal) (d k : Nat) (g : Nat → EReal) : EReal :=
  sumRangeR (d + 1) (fun j => ofNat (binomNat d j) * (1 - t) ^ j * t ^ (d - j) * g (k + j))

/-- Exact Pascal recurrence for `E_binom`. -/
theorem E_binom_succ (t : EReal) (d k : Nat) (g : Nat → EReal) :
    E_binom t (d + 1) k g = (1 - t) * E_binom t d (k + 1) g + t * E_binom t d k g := by
  unfold E_binom
  rw [← sumRangeR_mul_left, ← sumRangeR_mul_left]
  have h1 : sumRangeR (d + 2) (fun j => ofNat (binomNat (d + 1) j) * (1 - t) ^ j * t ^ (d + 1 - j) * g (k + j)) =
      ofNat (binomNat (d + 1) 0) * (1 - t) ^ 0 * t ^ (d + 1) * g k +
      sumRangeR (d + 1) (fun j => ofNat (binomNat (d + 1) (j + 1)) * (1 - t) ^ (j + 1) * t ^ (d - j) * g (k + (j + 1))) := by
    conv => lhs; arg 1; rw [show d + 2 = 1 + (d + 1) by omega]
    rw [sumRangeR_append_spf, sumRangeR_succ, sumRangeR_zero, EReal.zero_add, Nat.add_zero]
    congr 1
    exact sumRangeR_congr fun j _ => by
      rw [show 1 + j = j + 1 by omega, show d + 1 - (j + 1) = d - j by omega]
  rw [h1]
  have hpas : sumRangeR (d + 1) (fun j => ofNat (binomNat (d + 1) (j + 1)) * (1 - t) ^ (j + 1) * t ^ (d - j) * g (k + (j + 1))) =
      sumRangeR (d + 1) (fun j => ofNat (binomNat d j) * (1 - t) ^ (j + 1) * t ^ (d - j) * g (k + (j + 1))) +
      sumRangeR (d + 1) (fun j => ofNat (binomNat d (j + 1)) * (1 - t) ^ (j + 1) * t ^ (d - j) * g (k + (j + 1))) := by
    rw [← sumRangeR_add]
    exact sumRangeR_congr fun j _ => by
      have hp : binomNat (d + 1) (j + 1) = binomNat d (j + 1) + binomNat d j := rfl
      rw [hp, ofNat_add]; grind
  rw [hpas]
  have hA : sumRangeR (d + 1) (fun j => ofNat (binomNat d j) * (1 - t) ^ (j + 1) * t ^ (d - j) * g (k + (j + 1))) =
      sumRangeR (d + 1) (fun j => (1 - t) * (ofNat (binomNat d j) * (1 - t) ^ j * t ^ (d - j) * g (k + 1 + j))) := by
    exact sumRangeR_congr fun j _ => by
      have hp : (1 - t) ^ (j + 1) = (1 - t) ^ j * (1 - t) := rfl
      rw [hp, show k + (j + 1) = k + 1 + j by omega]; grind
  have hB : ofNat (binomNat (d + 1) 0) * (1 - t) ^ 0 * t ^ (d + 1) * g k +
      sumRangeR (d + 1) (fun j => ofNat (binomNat d (j + 1)) * (1 - t) ^ (j + 1) * t ^ (d - j) * g (k + (j + 1))) =
      sumRangeR (d + 1) (fun j => t * (ofNat (binomNat d j) * (1 - t) ^ j * t ^ (d - j) * g (k + j))) := by
    rw [sumRangeR_succ]
    have htop : binomNat d (d + 1) = 0 := binomNat_zero_of_lt (by omega)
    rw [htop, ofNat_zero, EReal.zero_mul, EReal.zero_mul, EReal.zero_mul, EReal.add_zero]
    conv => rhs; arg 1; rw [show d + 1 = 1 + d by omega]
    rw [sumRangeR_append_spf, sumRangeR_succ, sumRangeR_zero, EReal.zero_add, Nat.add_zero]
    congr 1
    · rw [binomNat_zero_right, binomNat_zero_right]
      have hp : t ^ (d + 1) = t ^ d * t := rfl
      rw [hp]; change ofNat 1 * 1 * (t ^ d * t) * g k = t * (ofNat 1 * 1 * t ^ d * g k); grind
    · exact sumRangeR_congr fun j hj => by
        have hsub : d - (1 + j) + 1 = d - j := by omega
        have hp : t ^ (d - j) = t ^ (d - (1 + j)) * t := by rw [← hsub]; rfl
        rw [show 1 + j = j + 1 by omega, hp]; grind
  rw [hA]; grind

/-- If `c ≤ g k'` for all `k'`, then `c ≤ E_binom t d k g`. -/
theorem const_le_E_binom {t c : EReal} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (d k : Nat) {g : Nat → EReal}
    (hg : ∀ k', c ≤ g k') : c ≤ E_binom t d k g := by
  have h1t : 0 ≤ 1 - t := by grind
  unfold E_binom
  have h1 : sumRangeR (d + 1) (fun j => ofNat (binomNat d j) * (1 - t) ^ j * t ^ (d - j) * c) ≤
      sumRangeR (d + 1) (fun j => ofNat (binomNat d j) * (1 - t) ^ j * t ^ (d - j) * g (k + j)) :=
    sumRangeR_le fun j _ =>
      mul_le_mul_of_nonneg_left (hg (k + j))
        (mul_nonneg (mul_nonneg (ofNat_nonneg _) (pow_nonneg_ct h1t j)) (pow_nonneg_ct ht0 (d - j)))
  rw [sumRangeR_mul_right_spf, binom_tilt_sum_one_ct, EReal.one_mul] at h1
  exact h1

/-- **Comparison `W_stop ≤ E_binom`**:
    If `γ_land * B ≤ g k'` for all `k'`, and `Phi_tilt(..., k', s + d) ≤ g k'` whenever `¬ Hit(..., k', s + d)`,
    then `W_stop t q R D u B d k s ≤ E_binom t d k g`! -/
theorem W_stop_le_E_binom {t B : EReal} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {q R D u : Nat} {g : Nat → EReal}
    (hg_lo : ∀ k', γ_land * B ≤ g k') :
    ∀ d k s,
      (∀ k', ¬ Hit q D u k' (s + d) →
        Phi_tilt t q R (inv2Pow3 (2 * q - 1)) (2 ^ D * u) k' (s + d) ≤ g k') →
      W_stop t q R D u B d k s ≤ E_binom t d k g := by
  have h1t : 0 ≤ 1 - t := by grind
  intro d; induction d with
  | zero =>
    intro k s hleaf
    unfold W_stop E_binom
    rw [sumRangeR_succ, sumRangeR_zero, EReal.zero_add, binomNat_zero_right, Nat.add_zero]
    change (if Hit q D u k s then γ_land * B else Phi_tilt t q R (inv2Pow3 (2 * q - 1)) (2 ^ D * u) k s) ≤
      ofNat 1 * 1 * 1 * g k
    rw [ofNat_one, EReal.one_mul, EReal.one_mul, EReal.one_mul]
    split
    · exact hg_lo k
    · rename_i hnh; rw [Nat.add_zero] at hleaf; exact hleaf k hnh
  | succ d ih =>
    intro k s hleaf
    unfold W_stop
    split
    · exact const_le_E_binom ht0 ht1 (d + 1) k hg_lo
    · rw [E_binom_succ]
      have hleaf' : ∀ k', ¬ Hit q D u k' (s + 1 + d) →
          Phi_tilt t q R (inv2Pow3 (2 * q - 1)) (2 ^ D * u) k' (s + 1 + d) ≤ g k' := by
        intro k' hnh
        have heq : s + 1 + d = s + (d + 1) := by omega
        rw [heq] at hnh ⊢
        exact hleaf k' hnh
      exact add_le_add
        (mul_le_mul_of_nonneg_left (ih (k + 1) (s + 1) hleaf') h1t)
        (mul_le_mul_of_nonneg_left (ih k (s + 1) hleaf') ht0)

/-- **HEADLINE THEOREM 3A — EXACT STOPPING-TIME PASCAL INEQUALITY (`Phi_tilt_le_W_stop`)**:
    For `1/3 ≤ t ≤ 1/2`, `u` odd with `3 ∤ u`, `q_min ≥ 5`, and `hIH` valid down to `q_min - 5`,
    whenever `s + d ≤ D`, `¬ Hit q D u k s`, AND every non-Hit state `(k', s')` reachable in `< d` steps
    satisfies `q_min ≤ q - k' / 2`, we have:
      `Phi_tilt t q R (inv2Pow3 (2 * q - 1)) (2 ^ D * u) k s ≤ W_stop t q R D u B d k s`! -/
theorem Phi_tilt_le_W_stop {t B : EReal}
    (ht_lo : 1 / ofNat 3 ≤ t) (ht_hi : t ≤ 1 / ofNat 2)
    {q R D u q_min : Nat} (hq_min : 5 ≤ q_min) (hu3 : u % 3 ≠ 0)
    (hB : 0 ≤ B)
    (hIH : ∀ q'', q_min - 5 ≤ q'' → q'' ≤ q - 1 → ∀ η, η % 3 ≠ 0 → M_tilt t q'' R η ≤ B) :
    ∀ d k s,
      s + d ≤ D →
      ¬ Hit q D u k s →
      (∀ k' s', k ≤ k' → k' ≤ k + d → s ≤ s' → s' < s + d → ¬ Hit q D u k' s' → q_min ≤ q - k' / 2) →
      Phi_tilt t q R (inv2Pow3 (2 * q - 1)) (2 ^ D * u) k s ≤ W_stop t q R D u B d k s := by
  obtain ⟨ht0, ht1, _, _⟩ := band_props ht_lo ht_hi
  have h1t : 0 ≤ 1 - t := by grind
  let c := inv2Pow3 (2 * q - 1)
  intro d; induction d with
  | zero =>
    intro k s _ hnh _
    unfold W_stop; simp only [hnh, ↓reduceIte]; exact le_refl _
  | succ d ih =>
    intro k s hsd hnh hsafe
    have hqk_ge : q_min ≤ q - k / 2 := hsafe k s (Nat.le_refl k) (by omega) (Nat.le_refl s) (by omega) hnh
    have hq_ge5 : 5 ≤ q := by omega
    have h3pow : ∀ m, (c ^ m * (2 ^ D * u)) % 3 ≠ 0 := fun m =>
      inv2Pow3_pow_mul_mod3_ne_zero (by omega) (pow2_mul_mod3_ne_zero hu3)
    -- Helper: `¬ Hit` stays false when `q - k/2` does not decrease and `s` increases by 1!
    have hnh_stay : ¬ Hit q D u k (s + 1) := by
      unfold Hit at hnh ⊢
      have hpow : 2 ^ (D - (s + 1)) ≤ 2 ^ (D - s) := Nat.pow_le_pow_right (by decide) (by omega)
      have hmul := Nat.mul_le_mul_left 45 (Nat.mul_le_mul_right u hpow)
      omega
    have hsafe1 : ∀ k' s', k + 1 ≤ k' → k' ≤ k + 1 + d → s + 1 ≤ s' → s' < s + 1 + d →
        ¬ Hit q D u k' s' → q_min ≤ q - k' / 2 :=
      fun k' s' h1 h2 h3 h4 h5 => hsafe k' s' (by omega) (by omega) (by omega) (by omega) h5
    have hsafe0 : ∀ k' s', k ≤ k' → k' ≤ k + d → s + 1 ≤ s' → s' < s + 1 + d →
        ¬ Hit q D u k' s' → q_min ≤ q - k' / 2 :=
      fun k' s' h1 h2 h3 h4 h5 => hsafe k' s' (by omega) (by omega) (by omega) (by omega) h5
    unfold W_stop; simp only [hnh, ↓reduceIte]
    by_cases hev : k % 2 = 0
    · -- Even `k`: `(k + 1) / 2 = k / 2`, so `Hit` stays FALSE on BOTH branches!
      have hnh_even : ¬ Hit q D u (k + 1) (s + 1) := by
        unfold Hit at hnh_stay ⊢
        rw [show (k + 1) / 2 = k / 2 by omega]; exact hnh_stay
      refine le_trans (Phi_tilt_pascal_step ht0 (le_of_lt ht1) q R (2 ^ D * u) k s) ?_
      exact add_le_add
        (mul_le_mul_of_nonneg_left (ih (k + 1) (s + 1) (by omega) hnh_even hsafe1) h1t)
        (mul_le_mul_of_nonneg_left (ih k (s + 1) (by omega) hnh_stay hsafe0) ht0)
    · -- Odd `k`: `Phi_tilt` is `H_tilt`, whose `(1 - t)` branch enters `M_tilt t (q - k/2 - 1)` directly!
      have hq_pos : 1 ≤ q - k / 2 := by omega
      have hstep_H : H_tilt t (q - k / 2) R c (2 ^ D * u) s ≤
          (1 - t) * M_tilt t (q - k / 2 - 1) R (c ^ (s + 1) * (2 ^ D * u)) +
          t * H_tilt t (q - k / 2) R c (2 ^ D * u) (s + 1) := by
        unfold H_tilt
        have hqne : q - k / 2 ≠ 0 := by omega
        simp only [hqne, ↓reduceIte]
        cases R with
        | zero =>
          rw [sumRangeR_zero, sumRangeR_zero, EReal.mul_zero, EReal.add_zero]
          exact mul_nonneg h1t (M_tilt_nonneg ht0 (le_of_lt ht1) _ _ _)
        | succ R =>
          conv => lhs; arg 1; rw [show R + 1 = 1 + R by omega]
          rw [sumRangeR_append_spf, sumRangeR_succ, sumRangeR_zero, EReal.zero_add]
          apply add_le_add
          · simp only [Nat.add_zero]
            change (1 - t) * (1 : EReal) * M_tilt t (q - k / 2 - 1) (R + 1) (c ^ (s + 1) * (2 ^ D * u)) ≤ _
            rw [EReal.mul_one]; exact le_refl _
          · have hrew : sumRangeR R (fun i => (1 - t) * t ^ (1 + i) *
                  M_tilt t (q - k / 2 - 1) (R + 1) (c ^ (s + (1 + i) + 1) * (2 ^ D * u))) =
                t * sumRangeR R (fun i => (1 - t) * t ^ i *
                  M_tilt t (q - k / 2 - 1) (R + 1) (c ^ (s + 1 + i + 1) * (2 ^ D * u))) := by
              rw [← sumRangeR_mul_left]
              exact sumRangeR_congr fun i _ => by
                have hp : t ^ (1 + i) = t * t ^ i := by rw [pow_add_spf]; change (1 * t) * t ^ i = _; rw [EReal.one_mul]
                rw [hp, show s + (1 + i) + 1 = s + 1 + i + 1 by omega]; grind
            rw [hrew]
            exact mul_le_mul_of_nonneg_left
              (sumRangeR_mono_len_spf (by omega : R ≤ R + 1) fun i _ =>
                mul_nonneg (mul_nonneg h1t (pow_nonneg_ct ht0 i)) (M_tilt_nonneg ht0 (le_of_lt ht1) _ _ _)) ht0
      have hphi_eq : Phi_tilt t q R c (2 ^ D * u) k s = H_tilt t (q - k / 2) R c (2 ^ D * u) s := by
        unfold Phi_tilt; simp only [hev, ↓reduceIte]
      have hphi_stay : Phi_tilt t q R c (2 ^ D * u) k (s + 1) = H_tilt t (q - k / 2) R c (2 ^ D * u) (s + 1) := by
        unfold Phi_tilt; simp only [hev, ↓reduceIte]
      rw [hphi_eq]
      refine le_trans hstep_H (add_le_add ?_ ?_)
      · -- `(1 - t)` branch: case split on `Hit q D u (k + 1) (s + 1)`!
        apply mul_le_mul_of_nonneg_left _ h1t
        by_cases hhit1 : Hit q D u (k + 1) (s + 1)
        · -- `Hit` JUST triggered! `W_stop` returns `γ_land * B`, and `M_tilt_landing_contraction` certifies it!
          have hW_eq : W_stop t q R D u B d (k + 1) (s + 1) = γ_land * B := by
            cases d <;> (unfold W_stop; simp only [hhit1, ↓reduceIte])
          rw [hW_eq]
          let q' := q - k / 2 - 1
          have hq'_eq : q - (k + 1) / 2 = q' := by dsimp only [q']; omega
          have hq'_ge4 : 4 ≤ q' := by dsimp only [q']; omega
          have hM_rel : 3 ^ (2 * (q - k / 2)) = 9 * 3 ^ (2 * q') := by
            have : 2 * (q - k / 2) = 2 * q' + 2 := by dsimp only [q']; omega
            rw [this, Nat.pow_succ, Nat.pow_succ]; omega
          have hr_pow : 2 ^ (D - s) * u = 2 * (2 ^ (D - (s + 1)) * u) := by
            have : D - s = (D - (s + 1)) + 1 := by omega
            rw [this, Nat.pow_succ]; ac_rfl
          have hlo : 3 ^ (2 * q') ≤ 45 * (2 ^ (D - (s + 1)) * u) := by
            unfold Hit at hhit1; rwa [hq'_eq] at hhit1
          have hhi : 90 * (2 ^ (D - (s + 1)) * u) < 9 * 3 ^ (2 * q') := by
            unfold Hit at hnh; rw [hM_rel, hr_pow] at hnh; omega
          have hr_lt : 2 ^ (D - (s + 1)) * u < 3 ^ (2 * q') := by omega
          have hmod_eq : (c ^ (s + 1) * (2 ^ D * u)) % 3 ^ (2 * q') = 2 ^ (D - (s + 1)) * u := by
            rw [inv2Pow3_pow_mul_shift_mod (by omega : 1 ≤ q') (by omega : q' ≤ q) (by omega : s + 1 ≤ D),
                Nat.mod_eq_of_lt hr_lt]
          have hhi_land : 10 * (2 ^ (D - (s + 1)) * u) ≤ 9 * 3 ^ (2 * q') := by omega
          exact M_tilt_landing_contraction ht_lo ht_hi (q := q') hq'_ge4 (h3pow (s + 1))
            (by rw [hmod_eq]; exact hlo)
            (by rw [hmod_eq]; exact hhi_land)
            hB (fun q'' h1 h2 η hη => hIH q'' (by dsimp only [q'] at h1; omega) (by dsimp only [q'] at h2; omega) η hη)
        · -- `¬ Hit`: lift `M_tilt ≤ G_tilt = Phi_tilt(k+1, s+1) ≤ W_stop` via IH!
          have hev1 : (k + 1) % 2 = 0 := by omega
          have hdiv1 : (k + 1) / 2 = k / 2 + 1 := by omega
          have hG := M_tilt_le_G_tilt ht0 (le_of_lt ht1) (q := q - k / 2 - 1) (R := R) (q0 := q)
            (by omega) (by omega) (2 ^ D * u) (s + 1)
          have hphi1 : G_tilt t (q - k / 2 - 1) R c (2 ^ D * u) (s + 1) =
              Phi_tilt t q R c (2 ^ D * u) (k + 1) (s + 1) := by
            unfold Phi_tilt; simp only [hev1, ↓reduceIte, hdiv1, show q - (k / 2 + 1) = q - k / 2 - 1 by omega]
          rw [hphi1] at hG
          exact le_trans hG (ih (k + 1) (s + 1) (by omega) hhit1 hsafe1)
      · -- `t` branch: directly by IH!
        apply mul_le_mul_of_nonneg_left _ ht0
        rw [← hphi_stay]
        exact ih k (s + 1) (by omega) hnh_stay hsafe0

end Part3

/-! ### Part 4: Universal Critical-Point Decay Profile `F_crit` & Headline Theorems -/

section Part4

/-- Pure-`Nat` critical-point decay profile `F_crit q = ρ_crit ^ ((bitLenNat (bitLenNat q) - 6) / 2)`:
    equals `1` for `q < 2^63`, and decays as `O((ln q)^{-β})` for all `q ≥ 2^63`! -/
noncomputable def F_crit (q : Nat) : EReal :=
  ρ_crit ^ ((bitLenNat (bitLenNat q) - 6) / 2)

theorem F_crit_pos (q : Nat) : 0 < F_crit q :=
  pow_pos_ct ρ_crit_pos _

theorem F_crit_nonneg (q : Nat) : 0 ≤ F_crit q := le_of_lt (F_crit_pos q)

theorem F_crit_le_one (q : Nat) : F_crit q ≤ 1 := by
  unfold F_crit
  exact pow_anti_ct (le_of_lt ρ_crit_pos) (le_of_lt ρ_crit_lt_one) (Nat.zero_le _)

theorem F_crit_anti {q1 q2 : Nat} (h12 : q1 ≤ q2) : F_crit q2 ≤ F_crit q1 := by
  unfold F_crit
  have hbl := bitLenNat_mono (bitLenNat_mono h12)
  exact pow_anti_ct (le_of_lt ρ_crit_pos) (le_of_lt ρ_crit_lt_one) (by omega)

/-- Pure-`Nat` factorization `r = 2^D * u` with `u` odd for every `r ≥ 1`. -/
private theorem exists_pow2_mul_odd (r : Nat) (hr : 1 ≤ r) :
    ∃ D u : Nat, u % 2 = 1 ∧ r = 2 ^ D * u := by
  induction r using Nat.strongRecOn with
  | ind r ih =>
    by_cases hodd : r % 2 = 1
    · exact ⟨0, r, hodd, by simp⟩
    · have hhalf : 1 ≤ r / 2 := by omega
      obtain ⟨D, u, hu, heq⟩ := ih (r / 2) (by omega) hhalf
      refine ⟨D + 1, u, hu, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ D) 2, Nat.mul_assoc, ← heq]; omega

/-- **HEADLINE THEOREM 4A — UNCONDITIONAL ALL-BAND (`1/3 ≤ t ≤ 1/2`, INCLUDING CRITICAL `t_crit = 1 - 1/log₂ 3`)
    UNIFORM 3-ADIC FOURIER DECAY (`M_tilt_critical_decay_unconditional`)**:
    For EVERY `t : EReal` with `1 / 3 ≤ t ≤ 1 / 2` (in particular `t_crit = 1 - eln 2 / eln 3`),
    EVERY `q ≥ 1`, EVERY `R : Nat`, and EVERY `ξ` with `ξ % 3 ≠ 0`:
      `M_tilt t q R ξ ≤ F_crit q = ρ_crit ^ ((bitLenNat (bitLenNat q) - 6) / 2)`! -/
theorem M_tilt_critical_decay_unconditional {t : EReal}
    (ht_lo : 1 / ofNat 3 ≤ t) (ht_hi : t ≤ 1 / ofNat 2) :
    ∀ q R ξ : Nat, ξ % 3 ≠ 0 → M_tilt t q R ξ ≤ F_crit q := by
  obtain ⟨ht0, ht1, h13_le, h12_le⟩ := band_props ht_lo ht_hi
  have h1t : 0 ≤ 1 - t := by grind
  intro q
  induction q using Nat.strongRecOn with
  | ind q ih =>
    intro R ξ hξ
    -- Base regime `q < 2^63`: `F_crit q = 1`!
    by_cases hq_sm : q < 2 ^ 63
    · have hbl6 := bitLenNat_iter_le_six hq_sm
      have hF1 : F_crit q = 1 := by
        unfold F_crit; rw [show (bitLenNat (bitLenNat q) - 6) / 2 = 0 by omega]; rfl
      rw [hF1]; exact M_tilt_le_one ht0 ht1 q R ξ
    · have hq63 : 2 ^ 63 ≤ q := by omega
      obtain ⟨hq22, hrem11, hbl2_le⟩ := bitLenNat_iter_drop_ge63 hq63
      let Δ := Nat.sqrt q / 128
      change 11 ≤ Δ - 5 at hrem11
      change bitLenNat (bitLenNat q) ≤ bitLenNat (bitLenNat (Δ - 5)) + 2 at hbl2_le
      let B := F_crit (Δ - 5)
      have hB_nn : 0 ≤ B := F_crit_nonneg _
      have hρB_le_Fq : ρ_crit * B ≤ F_crit q := by
        dsimp only [B]; unfold F_crit
        have hexp : (bitLenNat (bitLenNat q) - 6) / 2 ≤
            (bitLenNat (bitLenNat (Δ - 5)) - 6) / 2 + 1 := by omega
        have hstep : ρ_crit * ρ_crit ^ ((bitLenNat (bitLenNat (Δ - 5)) - 6) / 2) =
            ρ_crit ^ ((bitLenNat (bitLenNat (Δ - 5)) - 6) / 2 + 1) :=
          EReal.mul_comm ρ_crit _
        rw [hstep]
        exact pow_anti_ct (le_of_lt ρ_crit_pos) (le_of_lt ρ_crit_lt_one) hexp
      have hγe_le_ρ : γ_end ≤ ρ_crit := by
        have h := half_add_half_γ_end_eq_ρ_crit
        have hle := γ_end_le_one
        have hsum := half_add_half_eq_one
        have hγ_split : (1 / ofNat 2) * γ_end + (1 / ofNat 2) * γ_end = γ_end := by
          have := congrArg (· * γ_end) hsum
          rwa [EReal.add_mul, EReal.one_mul] at this
        have hnn : 0 ≤ (1 / ofNat 2) * (1 - γ_end) :=
          mul_nonneg (le_of_lt (inv_ofNat_pos_ct (by decide : 0 < 2))) (by grind)
        have hdiff : (1 / ofNat 2) * (1 - γ_end) = ρ_crit - γ_end := by
          rw [← h, EReal.mul_sub, EReal.mul_one]; grind
        grind
      have hIH_B : ∀ q'', Δ - 5 ≤ q'' → q'' ≤ q - 1 → ∀ η, η % 3 ≠ 0 → M_tilt t q'' R η ≤ B := by
        intro q'' hq''lo hq''hi η hη
        exact le_trans (ih q'' (by omega) R η hη) (F_crit_anti hq''lo)
      -- Helper: bound `64 * Δ ≤ q`!
      have hΔ_sm : 64 * Δ ≤ q := by
        dsimp only [Δ]
        have h1 := nat_sqrt_le_sq q
        have hsq_le_q : Nat.sqrt q ≤ q := by
          by_cases h : q < Nat.sqrt q
          · exfalso
            have hlt1 : q ≤ Nat.sqrt q := Nat.le_of_lt h
            have hq2 : 2 ≤ q := by omega
            have hm1 : 2 * Nat.sqrt q ≤ Nat.sqrt q * Nat.sqrt q := Nat.mul_le_mul_right _ (by omega)
            omega
          · omega
        omega
      -- Fold `ξ` to `r = min (ξ % M) (M - ξ % M)` with `1 ≤ r`, `2 * r < M`, `3 ∤ r`!
      let M := 3 ^ (2 * q)
      let r0 := ξ % M
      let r := min r0 (M - r0)
      have hr0_lt : r0 < M := Nat.mod_lt _ (pow3_pos_ct (2 * q))
      have hModd : M % 2 = 1 := by
        dsimp only [M]; clear r0 r hr0_lt
        induction (2 * q) with | zero => decide | succ k ihk => rw [Nat.pow_succ, Nat.mul_mod, ihk]
      have hdiv3 : 3 ∣ M := ⟨3 ^ (2 * q - 1), by
        dsimp only [M]; conv => lhs; rw [show 2 * q = (2 * q - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]⟩
      have hM3 : M % 3 = 0 := Nat.mod_eq_zero_of_dvd hdiv3
      have hr0_3 : r0 % 3 ≠ 0 := by dsimp only [r0]; rw [Nat.mod_mod_of_dvd _ hdiv3]; exact hξ
      have hr3 : r % 3 ≠ 0 := by
        dsimp only [r]; by_cases h : r0 ≤ M - r0
        · rwa [Nat.min_eq_left h]
        · rw [Nat.min_eq_right (Nat.le_of_not_ge h)]; omega
      have hr1 : 1 ≤ r := by
        by_cases hz : r = 0
        · rw [hz] at hr3; exact absurd rfl hr3
        · omega
      have hr2 : 2 * r < M := by dsimp only [r]; omega
      have hM_eq : M_tilt t q R ξ = M_tilt t q R r := by
        rw [← M_tilt_mod]
        change M_tilt t q R r0 = M_tilt t q R r
        dsimp only [r]
        by_cases h : r0 ≤ M - r0
        · rw [Nat.min_eq_left h]
        · rw [Nat.min_eq_right (Nat.le_of_not_ge h)]
          exact (M_tilt_sub_eq t q R r0 hr0_lt).symm
      rw [hM_eq]
      -- **REGIME 1**: `45 * r ≥ M` (includes all `r ∈ [M/45, M/2]`!)
      by_cases hreg1 : M ≤ 45 * r
      · have hland := M_tilt_folded_landing_contraction ht_lo ht_hi (by omega : 4 ≤ q) hr3 hreg1 hr2 hB_nn
          (fun q'' h1 h2 η hη => hIH_B q'' (by omega) h2 η hη)
        exact le_trans hland (le_trans (mul_le_mul_of_nonneg_right (le_trans γ_land_le_γ_end hγe_le_ρ) hB_nn) hρB_le_Fq)
      · -- **REGIME 2**: `45 * r < M`. Factor `r = 2^D * u` with `u` odd!
        obtain ⟨D, u, hu_odd, hr_eq⟩ := exists_pow2_mul_odd r hr1
        have hu3 : u % 3 ≠ 0 := by
          intro hu0
          rw [hr_eq, Nat.mul_mod, hu0, Nat.mul_zero] at hr3
          exact hr3 rfl
        rw [hr_eq]
        have hnh0 : ¬ Hit q D u 0 0 := by
          unfold Hit; simp only [Nat.zero_div, Nat.sub_zero]; rw [← hr_eq]; omega
        have hstart : M_tilt t q R (2 ^ D * u) ≤ Phi_tilt t q R (inv2Pow3 (2 * q - 1)) (2 ^ D * u) 0 0 := by
          unfold Phi_tilt; simp only [Nat.zero_mod, ↓reduceIte, Nat.zero_div, Nat.sub_zero]
          have h1 := M_tilt_le_G_tilt ht0 (le_of_lt ht1) (q := q) (R := R) (q0 := q) (by omega) (Nat.le_refl q) (2 ^ D * u) 0
          rwa [Nat.pow_zero, Nat.one_mul] at h1
        have hPhi_le1 : ∀ k' s', Phi_tilt t q R (inv2Pow3 (2 * q - 1)) (2 ^ D * u) k' s' ≤ 1 := by
          intro k' s'
          have hH1 : ∀ s'', H_tilt t (q - k' / 2) R (inv2Pow3 (2 * q - 1)) (2 ^ D * u) s'' ≤ 1 := by
            intro s''
            unfold H_tilt; split
            · exact le_refl 1
            · refine le_trans (sumRangeR_le fun a2 _ => ?_) (sumRangeR_geom_tilt_le_one ht0 ht1 R)
              have hm := mul_le_mul_of_nonneg_left
                (M_tilt_le_one ht0 ht1 (q - k' / 2 - 1) R (inv2Pow3 (2 * q - 1) ^ (s'' + a2 + 1) * (2 ^ D * u)))
                (mul_nonneg h1t (pow_nonneg_ct ht0 a2))
              rwa [EReal.mul_one] at hm
          unfold Phi_tilt; split
          · unfold G_tilt; split
            · exact le_refl 1
            · refine le_trans (sumRangeR_le fun a _ => ?_) (sumRangeR_geom_tilt_le_one ht0 ht1 R)
              have hm := mul_le_mul_of_nonneg_left (hH1 (s' + a + 1)) (mul_nonneg h1t (pow_nonneg_ct ht0 a))
              rwa [EReal.mul_one] at hm
          · exact hH1 s'
        have hend_bd : ∀ k', ¬ Hit q D u k' D → Δ ≤ q - k' / 2 →
            Phi_tilt t q R (inv2Pow3 (2 * q - 1)) (2 ^ D * u) k' D ≤ γ_end * B := by
          intro k' hnhD hq'Δ
          have hu_lt' : 45 * u < 3 ^ (2 * (q - k' / 2)) := by
            unfold Hit at hnhD; rw [Nat.sub_self, Nat.pow_zero, Nat.one_mul] at hnhD; omega
          unfold Phi_tilt
          by_cases hev : k' % 2 = 0
          · simp only [hev, ↓reduceIte]
            exact G_tilt_odd_endpoint_contraction ht_lo ht_hi (by omega) (Nat.sub_le q _) hu_odd hu3 hu_lt' hB_nn
              (fun q'' h1 h2 η hη => hIH_B q'' (by omega) (by omega) η hη)
          · simp only [hev, ↓reduceIte]
            exact H_tilt_odd_endpoint_contraction ht_lo ht_hi (by omega) (Nat.sub_le q _) hu_odd hu3 hu_lt' hB_nn
              (fun q'' h1 h2 η hη => hIH_B q'' (by omega) (by omega) η hη)
        -- **SUBCASE 2.1**: `D < q`
        by_cases hD_sm : D < q
        · have hW1 := Phi_tilt_le_W_stop ht_lo ht_hi (q := q) (R := R) (D := D) (u := u) (q_min := Δ)
            (by omega) hu3 hB_nn hIH_B D 0 0 (by omega) hnh0 (fun k' s' _ hk' _ _ _ => by omega)
          let g1 : Nat → EReal := fun k' => if k' ≤ D then γ_end * B else 1
          have h1_ge : γ_end * B ≤ 1 := by
            have h1 := mul_le_mul γ_end_le_one (F_crit_le_one (Δ - 5)) hB_nn (le_of_lt zero_lt_one)
            rwa [EReal.mul_one] at h1
          have hg1_lo : ∀ k', γ_land * B ≤ g1 k' := by
            intro k'; dsimp only [g1]; split
            · exact mul_le_mul_of_nonneg_right γ_land_le_γ_end hB_nn
            · exact le_trans (mul_le_mul_of_nonneg_right γ_land_le_γ_end hB_nn) h1_ge
          have hleaf1 : ∀ k', ¬ Hit q D u k' (0 + D) →
              Phi_tilt t q R (inv2Pow3 (2 * q - 1)) (2 ^ D * u) k' (0 + D) ≤ g1 k' := by
            intro k' hnhD
            rw [Nat.zero_add] at hnhD ⊢
            dsimp only [g1]; split
            · rename_i hkD; exact hend_bd k' hnhD (by omega)
            · exact hPhi_le1 k' D
          have hW2 := W_stop_le_E_binom ht0 (le_of_lt ht1) (q := q) (R := R) (D := D) (u := u) (B := B)
            hg1_lo D 0 0 hleaf1
          have hE1 : E_binom t D 0 g1 = γ_end * B := by
            unfold E_binom
            have hcon : sumRangeR (D + 1) (fun j => ofNat (binomNat D j) * (1 - t) ^ j * t ^ (D - j) * g1 (0 + j)) =
                sumRangeR (D + 1) (fun j => ofNat (binomNat D j) * (1 - t) ^ j * t ^ (D - j) * (γ_end * B)) :=
              sumRangeR_congr fun j hj => by
                dsimp only [g1]; rw [Nat.zero_add]
                have hle : j ≤ D := by omega
                simp only [hle, ↓reduceIte]
            rw [hcon, sumRangeR_mul_right_spf, binom_tilt_sum_one_ct, EReal.one_mul]
          rw [hE1] at hW2
          exact le_trans (le_trans hstart (le_trans hW1 hW2))
            (le_trans (mul_le_mul_of_nonneg_right hγe_le_ρ hB_nn) hρB_le_Fq)
        · -- **SUBCASE 2.2**: `q ≤ D` (the critical heart!). Set `J := D - 4 * Δ ≥ q / 2`!
          have hD_ge_q : q ≤ D := by omega
          let J := D - 4 * Δ
          have hJ_ge : q / 2 ≤ J := by dsimp only [J]; omega
          have hJ_add : J + 4 * Δ = D := by dsimp only [J]; omega
          have hnh_to_Δ : ∀ k' s', s' ≤ J → ¬ Hit q D u k' s' → Δ < q - k' / 2 := by
            intro k' s' hs' hnh'
            unfold Hit at hnh'
            have hu1 : 1 ≤ u := by omega
            have hpow : 2 ^ (4 * Δ) ≤ 2 ^ (D - s') := Nat.pow_le_pow_right (by decide) (by omega)
            have hlt_pow := pow3_two_lt_45_mul_pow2_four Δ
            have hlt3 : 3 ^ (2 * Δ) < 3 ^ (2 * (q - k' / 2)) := by
              have h1 : 45 * 2 ^ (4 * Δ) ≤ 45 * (2 ^ (D - s') * u) :=
                Nat.mul_le_mul_left 45 (Nat.le_trans hpow (by
                  have := Nat.mul_le_mul_left (2 ^ (D - s')) hu1; simpa using this))
              omega
            by_cases hle : q - k' / 2 ≤ Δ
            · exfalso
              have := Nat.pow_le_pow_right (by decide : 1 ≤ 3) (by omega : 2 * (q - k' / 2) ≤ 2 * Δ)
              omega
            · omega
          have hW_J := Phi_tilt_le_W_stop ht_lo ht_hi (q := q) (R := R) (D := D) (u := u) (q_min := Δ)
            (by omega) hu3 hB_nn hIH_B J 0 0 (by omega) hnh0
            (fun k' s' _ _ _ hs' hnh' => Nat.le_of_lt (hnh_to_Δ k' s' (by omega) hnh'))
          let aW := 2 * q - 6 * Δ - 2
          let bW := 2 * q - 2 * Δ - 1
          let gJ : Nat → EReal := fun k' => if aW ≤ k' ∧ k' ≤ bW then B else γ_end * B
          have hgJ_lo : ∀ k', γ_land * B ≤ gJ k' := fun k' => by
            dsimp only [gJ]; split
            · have hle := mul_le_mul_of_nonneg_right (le_trans γ_land_le_γ_end γ_end_le_one) hB_nn
              rwa [EReal.one_mul] at hle
            · exact mul_le_mul_of_nonneg_right γ_land_le_γ_end hB_nn
          have hleaf_J : ∀ k', ¬ Hit q D u k' (0 + J) →
              Phi_tilt t q R (inv2Pow3 (2 * q - 1)) (2 ^ D * u) k' (0 + J) ≤ gJ k' := by
            intro k' hnhJ
            rw [Nat.zero_add] at hnhJ ⊢
            have hq'_gt : Δ < q - k' / 2 := hnh_to_Δ k' J (Nat.le_refl J) hnhJ
            dsimp only [gJ]
            by_cases hwin : aW ≤ k' ∧ k' ≤ bW
            · simp only [hwin]
              let c := inv2Pow3 (2 * q - 1)
              have h3pow : ∀ m, (c ^ m * (2 ^ D * u)) % 3 ≠ 0 := fun m =>
                inv2Pow3_pow_mul_mod3_ne_zero (by omega) (pow2_mul_mod3_ne_zero hu3)
              have hH_le : ∀ s, H_tilt t (q - k' / 2) R c (2 ^ D * u) s ≤ B := by
                intro s
                unfold H_tilt
                have hne : q - k' / 2 ≠ 0 := by omega
                simp only [hne, ↓reduceIte]
                have h1 := sumRangeR_le (n := R) (g := fun a => (1 - t) * t ^ a * B) fun a _ =>
                  mul_le_mul_of_nonneg_left
                    (hIH_B (q - k' / 2 - 1) (by omega) (by omega) (c ^ (s + a + 1) * (2 ^ D * u))
                      (h3pow (s + a + 1)))
                    (mul_nonneg h1t (pow_nonneg_ct ht0 a))
                refine le_trans h1 ?_
                rw [sumRangeR_mul_right_spf]
                have hg := mul_le_mul_of_nonneg_right (sumRangeR_geom_tilt_le_one ht0 ht1 R) hB_nn
                rwa [EReal.one_mul] at hg
              unfold Phi_tilt; split
              · unfold G_tilt
                have hne : q - k' / 2 ≠ 0 := by omega
                simp only [hne, ↓reduceIte]
                have h1 := sumRangeR_le (n := R) (g := fun a => (1 - t) * t ^ a * B) fun a _ =>
                  mul_le_mul_of_nonneg_left (hH_le (J + a + 1)) (mul_nonneg h1t (pow_nonneg_ct ht0 a))
                refine le_trans h1 ?_
                rw [sumRangeR_mul_right_spf]
                have hg := mul_le_mul_of_nonneg_right (sumRangeR_geom_tilt_le_one ht0 ht1 R) hB_nn
                rwa [EReal.one_mul] at hg
              · exact hH_le J
            · simp only [hwin, ↓reduceIte]
              have hq'_ge3Δ : 3 * Δ + 2 ≤ q - k' / 2 := by dsimp only [aW, bW] at hwin; omega
              have hW_tail := Phi_tilt_le_W_stop ht_lo ht_hi (q := q) (R := R) (D := D) (u := u) (q_min := Δ)
                (by omega) hu3 hB_nn hIH_B (4 * Δ) k' J (by omega) hnhJ
                (fun k'' s'' hk1 hk2 _ _ _ => by omega)
              let gTail : Nat → EReal := fun k'' => if k'' ≤ k' + 4 * Δ then γ_end * B else 1
              have h1_ge : γ_end * B ≤ 1 := by
                have h1 := mul_le_mul γ_end_le_one (F_crit_le_one (Δ - 5)) hB_nn (le_of_lt zero_lt_one)
                rwa [EReal.mul_one] at h1
              have hgTail_lo : ∀ k'', γ_land * B ≤ gTail k'' := by
                intro k''; dsimp only [gTail]; split
                · exact mul_le_mul_of_nonneg_right γ_land_le_γ_end hB_nn
                · exact le_trans (mul_le_mul_of_nonneg_right γ_land_le_γ_end hB_nn) h1_ge
              have hleaf_tail : ∀ k'', ¬ Hit q D u k'' (J + 4 * Δ) →
                  Phi_tilt t q R (inv2Pow3 (2 * q - 1)) (2 ^ D * u) k'' (J + 4 * Δ) ≤ gTail k'' := by
                intro k'' hnhD
                rw [hJ_add] at hnhD ⊢
                dsimp only [gTail]; split
                · rename_i hkle; exact hend_bd k'' hnhD (by omega)
                · exact hPhi_le1 k'' D
              have hW_tail2 := W_stop_le_E_binom ht0 (le_of_lt ht1) (q := q) (R := R) (D := D) (u := u) (B := B)
                hgTail_lo (4 * Δ) k' J hleaf_tail
              have hE_tail : E_binom t (4 * Δ) k' gTail = γ_end * B := by
                unfold E_binom
                have hcon : sumRangeR (4 * Δ + 1) (fun j => ofNat (binomNat (4 * Δ) j) * (1 - t) ^ j * t ^ (4 * Δ - j) * gTail (k' + j)) =
                    sumRangeR (4 * Δ + 1) (fun j => ofNat (binomNat (4 * Δ) j) * (1 - t) ^ j * t ^ (4 * Δ - j) * (γ_end * B)) :=
                  sumRangeR_congr fun j hj => by
                    dsimp only [gTail]; have hle : k' + j ≤ k' + 4 * Δ := by omega
                    simp only [hle, ↓reduceIte]
                rw [hcon, sumRangeR_mul_right_spf, binom_tilt_sum_one_ct, EReal.one_mul]
              rw [hE_tail] at hW_tail2
              exact le_trans hW_tail hW_tail2
          have hW_J2 := W_stop_le_E_binom ht0 (le_of_lt ht1) (q := q) (R := R) (D := D) (u := u) (B := B)
            hgJ_lo J 0 0 hleaf_J
          have hE_eval : E_binom t J 0 gJ =
              γ_end * B + (1 - γ_end) * B *
                sumRangeR (J + 1) (fun j => if aW ≤ j ∧ j ≤ bW then binomProb J (1 - t) j else 0) := by
            unfold E_binom
            have hsplit : ∀ j, j < J + 1 →
                ofNat (binomNat J j) * (1 - t) ^ j * t ^ (J - j) * gJ (0 + j) =
                ofNat (binomNat J j) * (1 - t) ^ j * t ^ (J - j) * (γ_end * B) +
                (1 - γ_end) * B * (if aW ≤ j ∧ j ≤ bW then binomProb J (1 - t) j else 0) := fun j _ => by
              rw [Nat.zero_add]
              have hbp : binomProb J (1 - t) j = ofNat (binomNat J j) * (1 - t) ^ j * t ^ (J - j) := by
                unfold binomProb
                have h11 : 1 - (1 - t) = t := by grind
                rw [h11]
              dsimp only [gJ]
              by_cases h : aW ≤ j ∧ j ≤ bW
              · simp only [h, hbp]; grind
              · simp only [h, ↓reduceIte, EReal.mul_zero, EReal.add_zero]
            rw [sumRangeR_congr hsplit, sumRangeR_add, sumRangeR_mul_right_spf, binom_tilt_sum_one_ct,
                EReal.one_mul, ← sumRangeR_mul_left]
          rw [hE_eval] at hW_J2
          have hp_hi : 1 - t ≤ ofNat 2 / ofNat 3 := by
            have hsum := two_thirds_add_one_third_eq_one; grind
          have hwin_bd := binomProb_window_le_half h12_le hp_hi hq22 hJ_ge
            (a := aW) (b := bW) (by dsimp only [aW, bW, Δ]; omega)
          have h1m_nn : 0 ≤ (1 - γ_end) * B := mul_nonneg (by have := γ_end_le_one; grind) hB_nn
          have hcomb : γ_end * B + (1 - γ_end) * B *
              sumRangeR (J + 1) (fun j => if aW ≤ j ∧ j ≤ bW then binomProb J (1 - t) j else 0) ≤
              ρ_crit * B := by
            have hm := mul_le_mul_of_nonneg_left hwin_bd h1m_nn
            have hrew : γ_end * B + (1 - γ_end) * B * (1 / ofNat 2) = ((1 / ofNat 2) + (1 / ofNat 2) * γ_end) * B := by
              have hsum := half_add_half_eq_one; grind
            rw [half_add_half_γ_end_eq_ρ_crit] at hrew
            grind
          exact le_trans (le_trans hstart (le_trans hW_J (le_trans hW_J2 hcomb))) hρB_le_Fq

/-- Exact critical Collatz tilt `t_crit = 1 - eln 2 / eln 3`. -/
noncomputable def t_crit : EReal := 1 - eln (ofNat 2) / eln (ofNat 3)

/-- `1 / 3 ≤ t_crit ≤ 1 / 2` (since `2^2 > 3` and `3^2 > 2^3`)! -/
theorem t_crit_in_band : 1 / ofNat 3 ≤ t_crit ∧ t_crit ≤ 1 / ofNat 2 := by
  have hln2_pos : 0 < eln (ofNat 2) := by
    rw [← eln_one]; exact eln_strictMono zero_lt_one (by rw [← ofNat_one]; exact ofNat_lt_iff.mpr (by decide))
  have hln3_pos : 0 < eln (ofNat 3) := by
    rw [← eln_one]; exact eln_strictMono zero_lt_one (by rw [← ofNat_one]; exact ofNat_lt_iff.mpr (by decide))
  have hln_pow : ∀ b : Nat, 0 < b → ∀ n : Nat, eln (ofNat (b ^ n)) = ofNat n * eln (ofNat b) := by
    intro b hb n; induction n with
    | zero => rw [Nat.pow_zero, ofNat_one, eln_one, ofNat_zero, EReal.zero_mul]
    | succ n ih =>
      rw [Nat.pow_succ, ofNat_mul, eln_mul (ofNat_pos (Nat.pow_pos hb)) (ofNat_pos hb), ih,
          ofNat_add, ofNat_one, EReal.add_mul, EReal.one_mul]
  have h3_lt_4 : eln (ofNat 3) < ofNat 2 * eln (ofNat 2) := by
    rw [← hln_pow 2 (by decide) 2]; exact eln_strictMono (ofNat_pos (by decide)) (ofNat_lt_iff.mpr (by decide))
  have h8_lt_9 : ofNat 3 * eln (ofNat 2) < ofNat 2 * eln (ofNat 3) := by
    rw [← hln_pow 2 (by decide) 3, ← hln_pow 3 (by decide) 2]
    exact eln_strictMono (ofNat_pos (by decide)) (ofNat_lt_iff.mpr (by decide))
  have h2p : (0 : EReal) < ofNat 2 := ofNat_pos (by decide)
  have h3p : (0 : EReal) < ofNat 3 := ofNat_pos (by decide)
  have hc2 := mul_inv_cancel (ne_of_lt h2p).symm
  have hc3 := mul_inv_cancel (ne_of_lt h3p).symm
  have hcl3 := mul_inv_cancel (ne_of_lt hln3_pos).symm
  unfold t_crit
  constructor
  · have hm := mul_lt_mul_of_pos_right h8_lt_9 (inv_pos (mul_pos h3p hln3_pos))
    rw [inv_mul_rev] at hm
    have hL : ofNat 3 * eln (ofNat 2) * ((eln (ofNat 3)).inv * (ofNat 3).inv) = eln (ofNat 2) / eln (ofNat 3) := by
      rw [div_eq_mul_inv]
      have : ofNat 3 * eln (ofNat 2) * ((eln (ofNat 3)).inv * (ofNat 3).inv) =
          (ofNat 3 * (ofNat 3).inv) * (eln (ofNat 2) * (eln (ofNat 3)).inv) := by grind
      rw [this, hc3, EReal.one_mul]
    have hR : ofNat 2 * eln (ofNat 3) * ((eln (ofNat 3)).inv * (ofNat 3).inv) = ofNat 2 / ofNat 3 := by
      rw [div_eq_mul_inv]
      have : ofNat 2 * eln (ofNat 3) * ((eln (ofNat 3)).inv * (ofNat 3).inv) =
          (eln (ofNat 3) * (eln (ofNat 3)).inv) * (ofNat 2 * (ofNat 3).inv) := by grind
      rw [this, hcl3, EReal.one_mul]
    rw [hL, hR] at hm
    have hsum := two_thirds_add_one_third_eq_one; grind
  · have hm := mul_lt_mul_of_pos_right h3_lt_4 (inv_pos (mul_pos h2p hln3_pos))
    rw [inv_mul_rev] at hm
    have hL : eln (ofNat 3) * ((eln (ofNat 3)).inv * (ofNat 2).inv) = 1 / ofNat 2 := by
      rw [div_eq_mul_inv, EReal.one_mul, ← EReal.mul_assoc, hcl3, EReal.one_mul]
    have hR : ofNat 2 * eln (ofNat 2) * ((eln (ofNat 3)).inv * (ofNat 2).inv) = eln (ofNat 2) / eln (ofNat 3) := by
      rw [div_eq_mul_inv]
      have : ofNat 2 * eln (ofNat 2) * ((eln (ofNat 3)).inv * (ofNat 2).inv) =
          (ofNat 2 * (ofNat 2).inv) * (eln (ofNat 2) * (eln (ofNat 3)).inv) := by grind
      rw [this, hc2, EReal.one_mul]
    rw [hL, hR] at hm
    have hsum := half_add_half_eq_one; grind

/-- **HEADLINE COROLLARY 4B — EXACT CRITICAL-POINT (`t_crit = 1 - 1/log₂ 3`) UNIFORM 3-ADIC FOURIER DECAY**:
    100% unconditionally, for EVERY `q, R, ξ : Nat` with `ξ % 3 ≠ 0`:
      `M_tilt t_crit q R ξ ≤ F_crit q = ρ_crit ^ ((bitLenNat (bitLenNat q) - 6) / 2)`! -/
theorem M_tilt_t_crit_decay_unconditional (q R ξ : Nat) (hξ : ξ % 3 ≠ 0) :
    M_tilt t_crit q R ξ ≤ F_crit q :=
  M_tilt_critical_decay_unconditional t_crit_in_band.1 t_crit_in_band.2 q R ξ hξ

/-- Explicit polylogarithmic decay exponent `D_crit = 2 * 3538944 = 7077888`. -/
def D_crit : Nat := 2 * 3538944

/-- Abstract Bernoulli-exponential bound `(1 - 1 / N) ^ N ≤ 1 / 2` for EVERY `N ≥ 1`
    (kept abstract in `N` so Lean never expands `^ N` on large literals!). -/
private theorem one_sub_inv_pow_le_half {N : Nat} (hN : 1 ≤ N) :
    (1 - 1 / ofNat N) ^ N ≤ 1 / ofNat 2 := by
  have hNp : (0 : EReal) < ofNat N := ofNat_pos (by omega)
  have hcN := mul_inv_cancel (ne_of_lt hNp).symm
  have hnn : 0 ≤ 1 - 1 / ofNat N := by
    have hle : 1 / ofNat N ≤ (1 : EReal) := by
      rw [div_le_iff hNp, EReal.one_mul]; exact ofNat_le_iff.mpr hN
    grind
  have h1 : 1 - 1 / ofNat N ≤ eexp (-(1 / ofNat N)) := by
    have := one_add_le_eexp (-(1 / ofNat N)); grind
  have hpow : (1 - 1 / ofNat N) ^ N ≤ (eexp (-(1 / ofNat N))) ^ N := pow_le_pow_ct hnn h1 N
  have heexp_pow : ∀ (x : EReal) (n : Nat), (eexp x) ^ n = eexp (ofNat n * x) := by
    intro x n; induction n with
    | zero => rw [ofNat_zero, EReal.zero_mul, eexp_zero]; rfl
    | succ n ih =>
      change (eexp x) ^ n * eexp x = eexp (ofNat (n + 1) * x)
      rw [ih, ← eexp_add, ofNat_add, ofNat_one, EReal.add_mul, EReal.one_mul]
  rw [heexp_pow] at hpow
  have hN_mul : ofNat N * -(1 / ofNat N) = -1 := by
    rw [div_eq_mul_inv]; grind
  rw [hN_mul] at hpow
  have he_ge2 : (ofNat 2 : EReal) ≤ eexp 1 := by
    have h := one_add_le_eexp (1 : EReal)
    have h2e : (ofNat 2 : EReal) = 1 + 1 := by change ofNat (1 + 1) = _; rw [ofNat_add, ofNat_one]
    rw [h2e]; exact h
  have hinv : eexp (-1) ≤ 1 / ofNat 2 := by
    have hm := mul_le_mul_of_nonneg_right he_ge2
      (le_of_lt (mul_pos (eexp_pos (-1)) (inv_pos (ofNat_pos (by decide : 0 < 2)))))
    have hc2 := mul_inv_cancel (ne_of_lt (ofNat_pos (by decide : 0 < 2))).symm
    have hce : eexp 1 * eexp (-1) = 1 := by
      rw [← eexp_add]
      have h0 : (1 : EReal) + -1 = 0 := by grind
      rw [h0, eexp_zero]
    rw [div_eq_mul_inv]
    have hL : ofNat 2 * (eexp (-1) * (ofNat 2).inv) = eexp (-1) := by
      have : ofNat 2 * (eexp (-1) * (ofNat 2).inv) = (ofNat 2 * (ofNat 2).inv) * eexp (-1) := by grind
      rw [this, hc2, EReal.one_mul]
    have hR : eexp 1 * (eexp (-1) * (ofNat 2).inv) = 1 * (ofNat 2).inv := by
      rw [← EReal.mul_assoc, hce]
    rw [hL, hR] at hm; exact hm
  exact le_trans hpow hinv

/-- Abstract polylogarithmic bound helper (opaque in `N, D` to prevent `EReal.^` unfolding). -/
private theorem F_crit_pow_mul_eln_aux {N D : Nat} (hN : 1 ≤ N) (hD : D = 2 * N)
    (hdef : ρ_crit = 1 - 1 / ofNat N) (q : Nat) (hq : 2 ≤ q) :
    (F_crit q) ^ D * eln (ofNat q) ≤ ofNat 128 := by
  subst hD
  have hρ : ρ_crit ^ N ≤ 1 / ofNat 2 := by rw [hdef]; exact one_sub_inv_pow_le_half hN
  have hpow_mul : ∀ (x : EReal) (a b : Nat), (x ^ a) ^ b = x ^ (a * b) := by
    intro x a b; induction b with
    | zero => rw [Nat.mul_zero]; rfl
    | succ b ih => change (x ^ a) ^ b * x ^ a = x ^ (a * (b + 1)); rw [ih, ← pow_add_spf, Nat.mul_succ]
  -- `ρ_crit ^ (2 * N) ≤ 1 / 4`!
  have hρ2 : ρ_crit ^ (2 * N) ≤ 1 / ofNat 4 := by
    rw [Nat.mul_comm, ← hpow_mul]
    have h1 := pow_le_pow_ct (pow_nonneg_ct (le_of_lt ρ_crit_pos) N) hρ 2
    have hsq : (1 / ofNat 2 : EReal) ^ 2 = 1 / ofNat 4 := by
      rw [pow_two_eq_ct]
      have h4 : (ofNat 4 : EReal) = ofNat 2 * ofNat 2 := by rw [← ofNat_mul]
      rw [h4]; simp only [div_eq_mul_inv, inv_mul_rev]; grind
    rwa [hsq] at h1
  let k := (bitLenNat (bitLenNat q) - 6) / 2
  have hpow_comm : (F_crit q) ^ (2 * N) = (ρ_crit ^ (2 * N)) ^ k := by
    unfold F_crit; rw [hpow_mul, hpow_mul, Nat.mul_comm]
  rw [hpow_comm]
  have h1 : (ρ_crit ^ (2 * N)) ^ k ≤ (1 / ofNat 4) ^ k :=
    pow_le_pow_ct (pow_nonneg_ct (le_of_lt ρ_crit_pos) (2 * N)) hρ2 k
  have h4pow_eq : (1 / ofNat 4 : EReal) ^ k = 1 / ofNat (4 ^ k) := by
    induction k with
    | zero =>
      rw [Nat.pow_zero, ofNat_one]; change (1 : EReal) = 1 / 1
      rw [div_eq_mul_inv, EReal.one_mul]
      have h1 := mul_inv_cancel (ne_of_lt zero_lt_one).symm
      rw [EReal.one_mul] at h1
      exact h1.symm
    | succ j ih =>
      change (1 / ofNat 4) ^ j * (1 / ofNat 4) = 1 / ofNat (4 ^ (j + 1))
      rw [ih, Nat.pow_succ, ofNat_mul]; simp only [div_eq_mul_inv, inv_mul_rev]; grind
  rw [h4pow_eq] at h1
  -- `eln (ofNat q) ≤ ofNat (bitLenNat q)`!
  have hln_le_bl : eln (ofNat q) ≤ ofNat (bitLenNat q) := by
    have hq_lt : q < 2 ^ bitLenNat q := lt_pow2_bitLenNat q
    have hln1 := eln_mono (ofNat_pos (by omega)) (ofNat_le_iff.mpr (Nat.le_of_lt hq_lt))
    have hln_pow2 : eln (ofNat (2 ^ bitLenNat q)) = ofNat (bitLenNat q) * eln (ofNat 2) := by
      clear h1 hln1 hq_lt
      induction (bitLenNat q) with
      | zero => rw [Nat.pow_zero, ofNat_one, eln_one, ofNat_zero, EReal.zero_mul]
      | succ n ih =>
        rw [Nat.pow_succ, ofNat_mul, eln_mul (ofNat_pos (pow2_pos_ct n)) (ofNat_pos (by decide)), ih,
            ofNat_add, ofNat_one, EReal.add_mul, EReal.one_mul]
    have hln2_le1 : eln (ofNat 2) ≤ 1 := by
      have he_ge2 : (ofNat 2 : EReal) ≤ eexp 1 := by
        have h := one_add_le_eexp (1 : EReal)
        have h2e : (ofNat 2 : EReal) = 1 + 1 := by change ofNat (1 + 1) = _; rw [ofNat_add, ofNat_one]
        rw [h2e]; exact h
      have hm := eln_mono (ofNat_pos (by decide : 0 < 2)) he_ge2
      rwa [eln_eexp] at hm
    rw [hln_pow2] at hln1
    have h2 := mul_le_mul_of_nonneg_left hln2_le1 (ofNat_nonneg (bitLenNat q))
    rw [EReal.mul_one] at h2
    exact le_trans hln1 h2
  -- `bitLenNat q < 2 ^ (bitLenNat (bitLenNat q)) ≤ 2 ^ (2 * k + 7) = 128 * 4 ^ k`!
  have hbl_le_128 : bitLenNat q ≤ 128 * 4 ^ k := by
    have hlt := lt_pow2_bitLenNat (bitLenNat q)
    have hexp : bitLenNat (bitLenNat q) ≤ 2 * k + 7 := by dsimp only [k]; omega
    have hpow := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hexp
    rw [Nat.pow_add, Nat.pow_mul] at hpow
    have h128 : 2 ^ 7 = 128 := by decide
    have h4eq : 2 ^ 2 = 4 := by decide
    rw [h128, h4eq, Nat.mul_comm] at hpow; omega
  have hln_nn : 0 ≤ eln (ofNat q) := by
    have := eln_mono zero_lt_one (ofNat_le_iff.mpr (by omega : 1 ≤ q))
    rwa [eln_one] at this
  have h4pos : 0 < 4 ^ k := Nat.pow_pos (by decide : 0 < 4)
  have hcomb := mul_le_mul h1 hln_le_bl hln_nn (le_of_lt (inv_ofNat_pos_ct h4pos))
  refine le_trans hcomb ?_
  have h4kp : (0 : EReal) < ofNat (4 ^ k) := ofNat_pos h4pos
  have hc4k := mul_inv_cancel (ne_of_lt h4kp).symm
  have hnat_er : ofNat (bitLenNat q) ≤ ofNat 128 * ofNat (4 ^ k) := by
    rw [← ofNat_mul]; exact ofNat_le_iff.mpr hbl_le_128
  have hm := mul_le_mul_of_nonneg_left hnat_er (le_of_lt (inv_ofNat_pos_ct h4pos))
  rw [div_eq_mul_inv, EReal.one_mul] at hm ⊢
  have hR : (ofNat (4 ^ k)).inv * (ofNat 128 * ofNat (4 ^ k)) = ofNat 128 := by
    have : (ofNat (4 ^ k)).inv * (ofNat 128 * ofNat (4 ^ k)) =
        (ofNat (4 ^ k) * (ofNat (4 ^ k)).inv) * ofNat 128 := by grind
    rw [this, hc4k, EReal.one_mul]
  rwa [hR] at hm

/-- **HEADLINE THEOREM 4C — EXPLICIT POLYLOGARITHMIC CRITICAL-POINT DECAY (`F_crit_pow_mul_eln_of_eq` & `F_crit_pow_mul_eln_le`)**:
    For the explicit exponent `D_crit = 2 * 3538944 = 7077888` and EVERY `q ≥ 2`:
      `(F_crit q) ^ D * eln (ofNat q) ≤ ofNat 128` whenever `D = D_crit`,
    hence unconditionally `∃ D : Nat, 1 ≤ D ∧ ∀ q ≥ 2, (F_crit q) ^ D * eln (ofNat q) ≤ ofNat 128`!
    (Equivalently: `F_crit q ≤ 128^{1/D_crit} / (ln q)^{1/D_crit}`, 100% unconditionally!) -/
theorem F_crit_pow_mul_eln_of_eq (q : Nat) (hq : 2 ≤ q) (D : Nat) (hD : D = D_crit) :
    (F_crit q) ^ D * eln (ofNat q) ≤ ofNat 128 :=
  F_crit_pow_mul_eln_aux (N := 3538944) (D := D)
    (Nat.succ_le_succ (Nat.zero_le 3538943)) hD rfl q hq

private theorem F_crit_pow_mul_eln_exists_aux {N : Nat} (hN : 1 ≤ N)
    (hdef : ρ_crit = 1 - 1 / ofNat N) :
    ∃ D : Nat, 1 ≤ D ∧ ∀ q : Nat, 2 ≤ q → (F_crit q) ^ D * eln (ofNat q) ≤ ofNat 128 :=
  ⟨2 * N, by omega, fun q hq => F_crit_pow_mul_eln_aux hN rfl hdef q hq⟩

theorem F_crit_pow_mul_eln_le :
    ∃ D : Nat, 1 ≤ D ∧ ∀ q : Nat, 2 ≤ q → (F_crit q) ^ D * eln (ofNat q) ≤ ofNat 128 :=
  F_crit_pow_mul_eln_exists_aux (N := 3538944) (Nat.succ_le_succ (Nat.zero_le 3538943)) rfl

end Part4

end CriticalTiltedSyracuseFourier
end CollatzMoonshot
