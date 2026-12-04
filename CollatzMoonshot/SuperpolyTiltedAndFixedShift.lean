import CollatzMoonshot.ArchimedeanSyracuseDiscrepancy
import CollatzMoonshot.Basic
import CollatzMoonshot.DensityZero
import CollatzMoonshot.ElemLog
import CollatzMoonshot.ElemReal
import CollatzMoonshot.ElemTrig
import CollatzMoonshot.FixedShiftSyracuseShell
import CollatzMoonshot.JointSyracuseEquidistribution
import CollatzMoonshot.SuperpolyFourierCore
import CollatzMoonshot.SuperpolySyracuseFourier
import CollatzMoonshot.SuperpolyTiltedCore
import CollatzMoonshot.Syracuse
import CollatzMoonshot.SyracuseCyclicIIR
import CollatzMoonshot.SyracuseEntropyCore
import CollatzMoonshot.SyracuseFourierDecay

/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

Module: CollatzMoonshot.SuperpolyTiltedAndFixedShift
Pure core Lean 4 (zero Mathlib, zero sorry, zero native_decide, zero custom axioms,
zero set_option overrides).

**UNCONDITIONAL ALL-TILT (`3^(b-a) < 2^b`) & FULL-`3^n`-SCALE FIXED-SHIFT QUASI-POLYNOMIAL
(`exp(-c (ln n)^2)`) AND SUPER-POLYNOMIAL (`O(n^{-A})` FOR ALL `A`) 3-ADIC FOURIER DECAY,
ARCHIMEDEAN DISCREPANCY, AND DETERMINISTIC JOINT ORBIT EQUIDISTRIBUTION**

Generalizes our original pair-decoupled martingale-filtration engine from `t = 1/2` to the ENTIRE
contracting/critical/supercritical Collatz phase `t ∈ (1 - log_3 2, 1)` (exact pure-`Nat` condition
`3^(b - a) < 2^b`, equivalently fixed-shift slope `λ = r / n > log_2 3 ≈ 1.58496`) uniformly over
every compact band `(K, P, Q)` (`K ≥ 2`, `1 ≤ P < Q`, `3^P < 2^Q`, `1/K ≤ t`, `1/K ≤ 1 - t`,
`1 - t ≤ (P - 1) / Q`):

1. **Part 0**: `(K, P, Q)`-uniform profile `F_tilt K P Q q`, exact Bernoulli gap `3^(P * R_gap + 1) ≤ 2^(Q * R_gap)`,
   and pure-`Nat` `q_rem ≥ q / S_rem P` lower bound (ZERO logarithms, ZERO case splits!).
2. **Part 1**: Tilted Regimes 1 (`4 ∤ r ∨ 4*r ≥ 3^(2*q)`), 2a (`2 ≤ D < D_thresh Q`), and 2b
   (`D_thresh Q ≤ D ∧ D * D < q`) via biased `M_tilt_pascal_unroll` + `binom_tilt_upper_chernoff`.
3. **Part 2**: Tilted double-pair martingale chain (`chainGood2_tilt`, `chainOver2_tilt`,
   `warmGood_tilt`, `warmOver_tilt`, `phiGoodEven_tilt`, `phiGoodOdd_tilt`) and Regime 3
   (`D * D ≥ q`, `q > 2 ^ Q0_exp_t K P Q`), using `geom_tilt_mgf_le_three`,
   `pow_one_add_inv_2K_ge_six`, `binom_tilt_mod_pow2_uniform`, and `sumRangeR_pow9_bij`.
4. **Part 3**: Uniform profile closure and strong induction `M_tilt_le_F_tilt`, plus general
   completing-the-square `eexp_neg_sq_le_poly`.
5. **Part 4**: Headline unconditional all-tilt (`3^(b - a) < 2^b`) theorems:
   - `syrTiltedFourier_quasipoly_decay_unconditional`
   - `syrTiltedFourier_superpoly_decay_unconditional`
   - `syrTiltedFourier_archimedean_superpoly_decay`
   - `syrProbTilted_l2_discrepancy_superpoly`
   - `syrProbTilted_interval_discrepancy_superpoly`
6. **Part 5**: Headline unconditional **FULL-`3^n`-SCALE** microcanonical fixed-shift & deterministic
   joint `(totalShift n x = r, iter S n x % 3^n)` equidistribution theorems across EVERY compact
   contracting band `P_c * n ≤ Q_c * r ∧ r ≤ K_0 * n` (`3^{Q_c} < 2^{P_c}`):
   - `fixedShiftFourier_mul_pow3` & `normSq_fixedShiftProbFourier_archimedean_le_of_Mtilt`
   - `fixedShiftProbFourier_quasipoly_decay_unconditional`
   - `fixedShiftProbFourier_superpoly_decay_unconditional`
   - `fixedShiftProb_l2_discrepancy_superpoly`
   - `fixedShiftProb_interval_discrepancy_superpoly`
   - `det_fixedShift_weyl_superpoly_unconditional`
   - `det_fixedShift_interval_superpoly_unconditional`
   - `det_fixedShift_interval_superpoly_typical_2n`
-/


namespace CollatzMoonshot
namespace SuperpolyTiltedAndFixedShift

open Classical
open EReal
open ElemTrig
open ElemTrig.EComplex
open SyracuseEntropy
open SyracuseFourierDecay
open FixedShiftSyracuseShell
open FrostmanFourierDecay
open ArchimedeanSyracuseDiscrepancy
open DeterministicSyracuseEquidistribution
open SyracuseCyclicIIR
open SuperpolyFourier
open SuperpolyTilted
open SuperpolySyracuseFourier
open JointSyracuseEquidistribution

/-! ### Part 0: `(K, P, Q)`-Uniform Profile `F_tilt` & Pure-`Nat` Bernoulli Gap Helpers -/

private theorem pow_lt_pow_left_stf {a b k : Nat} (hk : 1 ≤ k) (hab : a < b) : a ^ k < b ^ k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0; simpa using hab
    · have h1 := ih (by omega)
      rw [Nat.pow_succ, Nat.pow_succ]
      have h2 := Nat.mul_lt_mul_of_pos_left hab (Nat.pow_pos (by omega : 0 < b) (n := k))
      have h3 := Nat.mul_le_mul_right a (Nat.le_of_lt h1)
      omega

/-- General pure-`Nat` `3^m < 2^D` comparison:
    if `3^P < 2^Q`, `1 ≤ D`, and `Q * m ≤ P * D`, then `3^m < 2^D` (ZERO logs!). -/
theorem pow3_lt_pow2_of_mul_le {P Q m D : Nat} (_hQ : 1 ≤ Q) (h32 : 3 ^ P < 2 ^ Q)
    (hD : 1 ≤ D) (hm : Q * m ≤ P * D) : 3 ^ m < 2 ^ D := by
  have hQpow : (3 ^ m) ^ Q < (2 ^ D) ^ Q := by
    rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm m Q, Nat.mul_comm D Q]
    have h1 : 3 ^ (Q * m) ≤ 3 ^ (P * D) := Nat.pow_le_pow_right (by decide : 1 ≤ 3) hm
    have h2 : 3 ^ (P * D) = (3 ^ P) ^ D := by rw [Nat.pow_mul]
    have h3 : 2 ^ (Q * D) = (2 ^ Q) ^ D := by rw [Nat.pow_mul]
    have hlt := pow_lt_pow_left_stf hD h32
    exact Nat.lt_of_le_of_lt h1 (by rw [h2, h3]; exact hlt)
  by_cases hlt : 3 ^ m < 2 ^ D
  · exact hlt
  · exfalso
    have hge : (2 ^ D) ^ Q ≤ (3 ^ m) ^ Q := Nat.pow_le_pow_left (by omega) Q
    omega

/-- Pure-`Nat` Bernoulli lower bound `(x + 1)^n ≥ x^n + n * x^(n - 1)` for `1 ≤ n`. -/
private theorem pow_succ_ge_bern_stf (n x : Nat) (hn : 1 ≤ n) :
    x ^ n + n * x ^ (n - 1) ≤ (x + 1) ^ n := by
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

/-- Uniform `(K, P, Q)` profile parameters. -/
def D_thresh (Q : Nat) : Nat := 20 * Q * Q + 2
def B2a (K Q : Nat) : Nat := 3 + (D_thresh Q + 2) * bitLenNat K
def R_gap (P : Nat) : Nat := 2 * 3 ^ P
def S_rem (P : Nat) : Nat := P * R_gap P + 1
def D0_exp_t (K P Q : Nat) : Nat := 7500 * K ^ 4 + 30 * Q + B2a K Q + 2 * P + 10
def Q0_exp_t (K P Q : Nat) : Nat := 2 * D0_exp_t K P Q + 1

noncomputable def c_tilt (K P : Nat) : EReal :=
  1 / ofNat (1000000 * K ^ 5 * (3 * P + 4))

noncomputable def C_tilt (K P Q : Nat) : EReal :=
  eexp (c_tilt K P * (ofNat (Q0_exp_t K P Q) * eln 2) * (ofNat (Q0_exp_t K P Q) * eln 2))

noncomputable def F_tilt (K P Q q : Nat) : EReal :=
  if q = 0 then C_tilt K P Q
  else C_tilt K P Q * eexp (-(c_tilt K P * eln (ofNat q) * eln (ofNat q)))

theorem c_tilt_pos {K : Nat} (hK : 1 ≤ K) (P : Nat) : 0 < c_tilt K P := by
  unfold c_tilt
  have h1 : 0 < K ^ 5 := Nat.pow_pos hK
  exact div_pos zero_lt_one (ofNat_pos (by have := Nat.mul_pos (by decide : 0 < 1000000) h1; exact Nat.mul_pos this (by omega)))

theorem c_tilt_le_one {K : Nat} (hK : 1 ≤ K) (P : Nat) : c_tilt K P ≤ 1 := by
  unfold c_tilt
  have h1 : 1 ≤ K ^ 5 := Nat.pow_pos hK
  have hpos : 1 ≤ 1000000 * K ^ 5 * (3 * P + 4) :=
    Nat.mul_pos (Nat.mul_pos (by decide : 0 < 1000000) h1) (by omega)
  rw [div_le_iff (ofNat_pos hpos), EReal.one_mul]
  exact ofNat_le_iff.mpr hpos

theorem C_tilt_ge_one {K : Nat} (hK : 1 ≤ K) (P Q : Nat) : (1 : EReal) ≤ C_tilt K P Q := by
  unfold C_tilt
  have hnn : 0 ≤ c_tilt K P * (ofNat (Q0_exp_t K P Q) * eln 2) * (ofNat (Q0_exp_t K P Q) * eln 2) :=
    mul_nonneg (mul_nonneg (le_of_lt (c_tilt_pos hK P)) (mul_nonneg (ofNat_nonneg _) eln_two_nonneg))
      (mul_nonneg (ofNat_nonneg _) eln_two_nonneg)
  have h := one_add_le_eexp (c_tilt K P * (ofNat (Q0_exp_t K P Q) * eln 2) * (ofNat (Q0_exp_t K P Q) * eln 2))
  grind

theorem F_tilt_pos (K P Q q : Nat) : 0 < F_tilt K P Q q := by
  unfold F_tilt; split
  · exact eexp_pos _
  · exact mul_pos (eexp_pos _) (eexp_pos _)

theorem F_tilt_nonneg (K P Q q : Nat) : 0 ≤ F_tilt K P Q q := le_of_lt (F_tilt_pos K P Q q)

theorem F_tilt_anti {K P Q q1 q2 : Nat} (hK : 1 ≤ K) (h1 : 1 ≤ q1) (h12 : q1 ≤ q2) :
    F_tilt K P Q q2 ≤ F_tilt K P Q q1 := by
  unfold F_tilt
  have hne1 : q1 ≠ 0 := by omega
  have hne2 : q2 ≠ 0 := by omega
  simp only [hne1, hne2, ↓reduceIte]
  apply mul_le_mul_of_nonneg_left _ (le_of_lt (eexp_pos _))
  apply eexp_mono
  have hl1_nn : 0 ≤ eln (ofNat q1) := by
    have := eln_mono zero_lt_one (ofNat_le_iff.mpr h1); rwa [eln_one] at this
  have hmono : eln (ofNat q1) ≤ eln (ofNat q2) := eln_mono (ofNat_pos (by omega)) (ofNat_le_iff.mpr h12)
  have hsq : eln (ofNat q1) * eln (ofNat q1) ≤ eln (ofNat q2) * eln (ofNat q2) :=
    mul_le_mul hmono hmono hl1_nn (le_trans hl1_nn hmono)
  have hm := mul_le_mul_of_nonneg_left hsq (le_of_lt (c_tilt_pos hK P))
  grind

theorem one_le_F_tilt_of_le_pow2 {K P Q q : Nat} (hK : 1 ≤ K) (hq : 1 ≤ q)
    (hle : q ≤ 2 ^ Q0_exp_t K P Q) : 1 ≤ F_tilt K P Q q := by
  unfold F_tilt C_tilt
  have hne : q ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  rw [← eexp_add]
  have hln_le : eln (ofNat q) ≤ ofNat (Q0_exp_t K P Q) * eln 2 := by
    have h1 : eln (ofNat q) ≤ eln (ofNat (2 ^ Q0_exp_t K P Q)) :=
      eln_mono (ofNat_pos (by omega)) (ofNat_le_iff.mpr hle)
    have h2 : eln (ofNat (2 ^ Q0_exp_t K P Q)) = ofNat (Q0_exp_t K P Q) * eln 2 := by
      have h2e : (2 : EReal) = ofNat 2 := rfl
      have h2p : (0 : EReal) < 2 := ofNat_pos (by decide : 0 < 2)
      rw [ofNat_pow_spf 2 (Q0_exp_t K P Q), ← h2e, eln_pow h2p]
    rwa [h2] at h1
  have hl_nn : 0 ≤ eln (ofNat q) := by
    have := eln_mono zero_lt_one (ofNat_le_iff.mpr hq); rwa [eln_one] at this
  have hsq : eln (ofNat q) * eln (ofNat q) ≤
      (ofNat (Q0_exp_t K P Q) * eln 2) * (ofNat (Q0_exp_t K P Q) * eln 2) :=
    mul_le_mul hln_le hln_le hl_nn (le_trans hl_nn hln_le)
  have hdiff : 0 ≤ c_tilt K P * (ofNat (Q0_exp_t K P Q) * eln 2) * (ofNat (Q0_exp_t K P Q) * eln 2) +
      -(c_tilt K P * eln (ofNat q) * eln (ofNat q)) := by
    have hm := mul_le_mul_of_nonneg_left hsq (le_of_lt (c_tilt_pos hK P)); grind
  have h := eexp_mono hdiff
  rwa [eexp_zero] at h

theorem F_tilt_ratio_eq {K P Q q1 q2 : Nat} (h1 : 1 ≤ q1) (h2 : 1 ≤ q2) :
    F_tilt K P Q q1 =
      F_tilt K P Q q2 * eexp (c_tilt K P * (eln (ofNat q2) - eln (ofNat q1)) * (eln (ofNat q2) + eln (ofNat q1))) := by
  unfold F_tilt
  have hne1 : q1 ≠ 0 := by omega
  have hne2 : q2 ≠ 0 := by omega
  simp only [hne1, hne2, ↓reduceIte]
  conv => rhs; rw [EReal.mul_assoc, ← eexp_add]
  congr 2; grind

/-- **Exact Pure-`Nat` Bernoulli Gap (`pow3_bernoulli_gap`)**:
    For ANY `P, Q` with `3^P < 2^Q`, `3^(P * R_gap P + 1) ≤ 2^(Q * R_gap P)`! -/
theorem pow3_bernoulli_gap {P Q : Nat} (h32 : 3 ^ P < 2 ^ Q) :
    3 ^ (P * R_gap P + 1) ≤ 2 ^ (Q * R_gap P) := by
  have hRpos : 1 ≤ R_gap P := by unfold R_gap; have := pow3_pos_spf P; omega
  have hbern := pow_succ_ge_bern_stf (R_gap P) (3 ^ P) hRpos
  have hpow_le : (3 ^ P + 1) ^ R_gap P ≤ (2 ^ Q) ^ R_gap P := Nat.pow_le_pow_left h32 (R_gap P)
  have hcomb := Nat.le_trans hbern hpow_le
  rw [← Nat.pow_mul 3 P (R_gap P), ← Nat.pow_mul 2 Q (R_gap P)] at hcomb
  have hL : 3 ^ (P * R_gap P + 1) = 3 ^ (P * R_gap P) + R_gap P * (3 ^ P) ^ (R_gap P - 1) := by
    have hsp1 : 3 ^ (P * R_gap P + 1) = 3 ^ (P * R_gap P) + 2 * 3 ^ (P * R_gap P) := by
      rw [Nat.pow_succ]; omega
    have hterm : 2 * 3 ^ (P * R_gap P) = R_gap P * (3 ^ P) ^ (R_gap P - 1) := by
      have hexp : P * R_gap P = P * (R_gap P - 1) + P := by
        have : R_gap P = (R_gap P - 1) + 1 := by omega
        conv => lhs; rw [this, Nat.mul_add, Nat.mul_one]
      rw [hexp, Nat.pow_add, Nat.pow_mul]
      unfold R_gap; ac_rfl
    rw [hsp1, hterm]
  rw [hL]; exact hcomb

/-- **Exact `q_rem` Lower Bound (`q_rem_ge_div_Srem`)**:
    If `1 ≤ P`, `1 ≤ Q`, `3^P < 2^Q`, `2^D < 3^(2*q)`, `Q * (k + (4 * M + 6)) < P * D`, then:
    1. `k / 2 + 2 * M + 3 < q`
    2. `q / S_rem P ≤ q - (k / 2 + 2 * M + 3)`! -/
theorem q_rem_ge_div_Srem {P Q D q k M : Nat} (hP : 1 ≤ P) (hQ : 1 ≤ Q)
    (h32 : 3 ^ P < 2 ^ Q) (h2D : 2 ^ D < 3 ^ (2 * q))
    (hgood : Q * (k + (4 * M + 6)) < P * D) :
    k / 2 + 2 * M + 3 < q ∧ q / S_rem P ≤ q - (k / 2 + 2 * M + 3) := by
  have hRpos : 1 ≤ R_gap P := by unfold R_gap; have := pow3_pos_spf P; omega
  have hUpos : 1 ≤ P * R_gap P := Nat.mul_pos hP hRpos
  have hgap := pow3_bernoulli_gap h32
  have hDpos : 1 ≤ D := by
    by_cases h0 : D = 0
    · subst h0; simp at hgood
    · omega
  -- Step 1: `(P * R_gap P + 1) * D < 2 * Q * R_gap P * q`!
  have hD_bd : (P * R_gap P + 1) * D < 2 * Q * R_gap P * q := by
    have hpow : 3 ^ ((P * R_gap P + 1) * D) < 3 ^ (2 * Q * R_gap P * q) := by
      have h1 : 3 ^ ((P * R_gap P + 1) * D) ≤ 2 ^ (Q * R_gap P * D) := by
        rw [Nat.pow_mul 3, Nat.pow_mul 2]
        exact Nat.pow_le_pow_left hgap D
      have h2 : 2 ^ (Q * R_gap P * D) < 3 ^ (2 * Q * R_gap P * q) := by
        have hQR_pos : 1 ≤ Q * R_gap P := Nat.mul_pos hQ hRpos
        have hlt := pow_lt_pow_left_stf hQR_pos h2D
        rw [← Nat.pow_mul, ← Nat.pow_mul] at hlt
        have hL : D * (Q * R_gap P) = Q * R_gap P * D := by ac_rfl
        have hR : 2 * q * (Q * R_gap P) = 2 * Q * R_gap P * q := by ac_rfl
        rwa [hL, hR] at hlt
      exact Nat.lt_of_le_of_lt h1 h2
    by_cases hlt : (P * R_gap P + 1) * D < 2 * Q * R_gap P * q
    · exact hlt
    · exfalso
      have hge := Nat.pow_le_pow_right (by decide : 1 ≤ 3) (by omega : 2 * Q * R_gap P * q ≤ (P * R_gap P + 1) * D)
      omega
  -- Step 2: `S_rem P * (k + (4 * M + 6)) < 2 * (P * R_gap P) * q`!
  let s := k + (4 * M + 6)
  have hs_bd : S_rem P * s < 2 * (P * R_gap P) * q := by
    have hmul : Q * (S_rem P * s) < Q * (2 * (P * R_gap P) * q) := by
      have h1 : Q * (S_rem P * s) = S_rem P * (Q * s) := by ac_rfl
      have h2 : S_rem P * (Q * s) < S_rem P * (P * D) :=
        Nat.mul_lt_mul_of_pos_left hgood (by unfold S_rem; omega)
      have h3 : S_rem P * (P * D) = P * ((P * R_gap P + 1) * D) := by unfold S_rem; ac_rfl
      have h4 : P * ((P * R_gap P + 1) * D) < P * (2 * Q * R_gap P * q) :=
        Nat.mul_lt_mul_of_pos_left hD_bd hP
      have h5 : P * (2 * Q * R_gap P * q) = Q * (2 * (P * R_gap P) * q) := by ac_rfl
      omega
    exact Nat.lt_of_mul_lt_mul_left hmul
  -- Step 3: `s / 2 = k / 2 + 2 * M + 3`, and `S_rem P * (q - s / 2) > q`!
  have hs2 : k / 2 + 2 * M + 3 = s / 2 := by dsimp only [s]; omega
  have h2s : 2 * (s / 2) ≤ s := by omega
  have hlt_q : s / 2 < q := by
    have h1 : S_rem P * (2 * (s / 2)) ≤ S_rem P * s := Nat.mul_le_mul_left _ h2s
    have h2 : 2 * (P * R_gap P) * q < 2 * S_rem P * q := by
      have : P * R_gap P < S_rem P := by unfold S_rem; omega
      have hqpos : 0 < q := by
        by_cases hq0 : q = 0
        · subst hq0; simp at hs_bd
        · omega
      have := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left this (by decide : 0 < 2)) hqpos
      exact this
    have h3 : (2 * S_rem P) * (s / 2) < (2 * S_rem P) * q := by
      have hL : (2 * S_rem P) * (s / 2) = S_rem P * (2 * (s / 2)) := by ac_rfl
      omega
    exact Nat.lt_of_mul_lt_mul_left h3
  have hSrem_mul : q < S_rem P * (q - s / 2) := by
    have h2sub : 2 * (q - s / 2) ≥ 2 * q - s := by omega
    have h1 : S_rem P * (2 * (q - s / 2)) ≥ S_rem P * (2 * q - s) := Nat.mul_le_mul_left _ h2sub
    have h2 : S_rem P * (2 * q - s) + S_rem P * s = S_rem P * (2 * q) := by
      rw [← Nat.mul_add]; congr 1
      have hlt2 : s < 2 * q := by
        have h1' : S_rem P * s < S_rem P * (2 * q) := by
          have : 2 * (P * R_gap P) ≤ 2 * S_rem P := by unfold S_rem; omega
          have := Nat.mul_le_mul_right q this
          have hR : 2 * S_rem P * q = S_rem P * (2 * q) := by ac_rfl
          omega
        exact Nat.lt_of_mul_lt_mul_left h1'
      omega
    have h3 : S_rem P * (2 * q) = 2 * (P * R_gap P) * q + 2 * q := by unfold S_rem; grind
    have h4 : 2 * q < S_rem P * (2 * (q - s / 2)) := by omega
    have h5 : S_rem P * (2 * (q - s / 2)) = 2 * (S_rem P * (q - s / 2)) := by ac_rfl
    omega
  refine ⟨by rw [hs2]; exact hlt_q, ?_⟩
  rw [hs2]
  exact (Nat.div_le_iff_le_mul_add_pred (by unfold S_rem; omega)).mpr (by omega)

/-- Pure-`Nat` linear upper bound on `bitLenNat`: `2^(2*A + 4) ≤ n → 2^A * bitLenNat n ≤ n`! -/
theorem pow2_mul_bitLen_le {A n : Nat} (hn : 2 ^ (2 * A + 4) ≤ n) :
    2 ^ A * bitLenNat n ≤ n := by
  have hn1 : 1 ≤ n := by have := pow2_pos_spf (2 * A + 4); omega
  have hbl_ge : 2 * A + 5 ≤ bitLenNat n := by
    have h1 := bitLenNat_mono hn; rw [bitLenNat_pow2] at h1; exact h1
  have hpow_le := pow2_bitLenNat_sub_one_le hn1
  have h2k : ∀ k : Nat, 2 ≤ k → 2 * k ≤ 2 ^ k := fun k hk => by
    induction k with
    | zero => omega
    | succ k ihk =>
      by_cases hk2 : k < 2
      · have hk1 : k = 1 := by omega
        subst hk1; decide
      · have := ihk (by omega); rw [Nat.pow_succ]; omega
  let b := bitLenNat n - 1
  have hb_ge : 2 * A + 4 ≤ b := by dsimp only [b]; omega
  let k := b - A
  have hk_ge : A + 4 ≤ k := by dsimp only [k]; omega
  have h1 : bitLenNat n ≤ 2 ^ k := by
    have h2 := h2k k (by omega)
    dsimp only [k, b] at *; omega
  have h2 := Nat.mul_le_mul_left (2 ^ A) h1
  have h3 : 2 ^ A * 2 ^ k = 2 ^ b := by
    rw [← Nat.pow_add]; congr 1; dsimp only [k]; omega
  rw [h3] at h2
  exact Nat.le_trans h2 hpow_le

/-- Pure-`Nat` bound `2 * S_rem P ≤ 2 ^ (3 * P + 3)`. -/
theorem two_mul_Srem_le_pow2 (P : Nat) : 2 * S_rem P ≤ 2 ^ (3 * P + 3) := by
  unfold S_rem R_gap
  have h3le4 : 3 ^ P ≤ 2 ^ (2 * P) := by
    rw [Nat.pow_mul]; exact Nat.pow_le_pow_left (by decide : 3 ≤ 4) P
  have hPle : P ≤ 2 ^ P := by
    have haux : ∀ n, n ≤ 2 ^ n := fun n => by
      induction n with
      | zero => decide
      | succ m ihm => rw [Nat.pow_succ]; have := pow2_pos_spf m; omega
    exact haux P
  have hmul : P * 3 ^ P ≤ 2 ^ (3 * P) := by
    have := Nat.mul_le_mul hPle h3le4
    rw [← Nat.pow_add, show P + 2 * P = 3 * P by omega] at this
    exact this
  have h8 : 2 ^ (3 * P + 3) = 8 * 2 ^ (3 * P) := by
    rw [Nat.pow_add]; change 2 ^ (3 * P) * 8 = 8 * 2 ^ (3 * P); ac_rfl
  have hpos : 1 ≤ 2 ^ (3 * P) := pow2_pos_spf (3 * P)
  have hL : 2 * (P * (2 * 3 ^ P) + 1) = 4 * (P * 3 ^ P) + 2 := by grind
  omega

/-- Pure-`Nat` bound `8 * K ^ (D_thresh Q + 2) ≤ 2 ^ B2a K Q`. -/
theorem E2a_le_pow2_B2a (K Q : Nat) : 8 * K ^ (D_thresh Q + 2) ≤ 2 ^ B2a K Q := by
  unfold B2a
  have hK_lt : K ≤ 2 ^ bitLenNat K := Nat.le_of_lt (lt_pow2_bitLenNat K)
  have hpow : K ^ (D_thresh Q + 2) ≤ (2 ^ bitLenNat K) ^ (D_thresh Q + 2) :=
    Nat.pow_le_pow_left hK_lt _
  rw [← Nat.pow_mul, Nat.mul_comm (bitLenNat K)] at hpow
  conv => rhs; rw [Nat.pow_add]
  change 8 * K ^ (D_thresh Q + 2) ≤ 8 * 2 ^ ((D_thresh Q + 2) * bitLenNat K)
  exact Nat.mul_le_mul_left 8 hpow

/-! ### Part 1: Tilted Regimes 1, 2a, and 2b -/

/-- Helper: `1 / ofNat (a * b) = (1 / ofNat a) * (1 / ofNat b)`. -/
private theorem inv_ofNat_mul_stf {a b : Nat} (_ha : 1 ≤ a) (_hb : 1 ≤ b) :
    (1 : EReal) / ofNat (a * b) = (1 / ofNat a) * (1 / ofNat b) := by
  rw [ofNat_mul, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, inv_mul_rev]; grind

private theorem M_tilt_step_le_eq0 {t : EReal} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (q R ξ : Nat) :
    M_tilt t (q + 1) R ξ ≤
      sumRangeR R (fun s =>
        if s = 0 then 0
        else (1 - t) ^ 2 * t ^ (s - 1) * pairCap (2 * q + 2) s ξ *
          M_tilt t q R ((inv2Pow3 (2 * q + 1)) ^ (s + 1) * ξ)) := by
  refine le_trans (M_tilt_step_le ht0 ht1 q R ξ) ?_
  have hcon := sumRangeR_congr (n := R) fun s _ => by
    show (if 1 ≤ s then (1 - t) ^ 2 * t ^ (s - 1) * pairCap (2 * q + 2) s ξ *
            M_tilt t q R ((inv2Pow3 (2 * q + 1)) ^ (s + 1) * ξ) else 0) =
         (if s = 0 then 0 else (1 - t) ^ 2 * t ^ (s - 1) * pairCap (2 * q + 2) s ξ *
            M_tilt t q R ((inv2Pow3 (2 * q + 1)) ^ (s + 1) * ξ))
    cases s <;> simp
  rw [hcon]; exact le_refl _

private theorem sumRangeR_pair_prob_tilt_le_one_eq0 {t : EReal} (ht0 : 0 ≤ t) (ht1 : t < 1) (R : Nat) :
    sumRangeR R (fun s => if s = 0 then 0 else (1 - t) ^ 2 * t ^ (s - 1) * ofNat s) ≤ 1 := by
  have hcon := sumRangeR_congr (n := R) fun s _ => by
    show (if s = 0 then (0 : EReal) else (1 - t) ^ 2 * t ^ (s - 1) * ofNat s) =
         (if 1 ≤ s then (1 - t) ^ 2 * t ^ (s - 1) * ofNat s else 0)
    cases s <;> simp
  rw [hcon]; exact sumRangeR_pair_prob_tilt_le_one ht0 ht1 R

private theorem sumRangeR_pairCap_tilt_saving_eq0 {t δ : EReal} (ht0 : 0 ≤ t) (ht1 : t < 1)
    {n s0 R ξ : Nat} (hs0 : 1 ≤ s0) (hδ_nn : 0 ≤ δ) (hδ_le : δ ≤ ofNat s0)
    (hcap : pairCap n s0 ξ ≤ ofNat s0 - δ) :
    sumRangeR R (fun s => if s = 0 then 0 else (1 - t) ^ 2 * t ^ (s - 1) * pairCap n s ξ) ≤
      1 - (1 - t) ^ 2 * t ^ (s0 - 1) * δ := by
  have h1t : 0 ≤ 1 - t := by grind
  by_cases hsR : s0 < R
  · have hcon := sumRangeR_congr (n := R) fun s _ => by
      show (if s = 0 then (0 : EReal) else (1 - t) ^ 2 * t ^ (s - 1) * pairCap n s ξ) =
           (if 1 ≤ s then (1 - t) ^ 2 * t ^ (s - 1) * pairCap n s ξ else 0)
      cases s <;> simp
    rw [hcon]
    have h := sumRangeR_pairCap_tilt_saving ht0 ht1 (R := R) hs0 hδ_nn hδ_le hcap
    simpa [hsR] using h
  · have hle1 : sumRangeR R (fun s => if s = 0 then 0 else (1 - t) ^ 2 * t ^ (s - 1) * pairCap n s ξ) ≤
        sumRangeR s0 (fun s => if s = 0 then 0 else (1 - t) ^ 2 * t ^ (s - 1) * ofNat s) := by
      have hpt : sumRangeR R (fun s => if s = 0 then 0 else (1 - t) ^ 2 * t ^ (s - 1) * pairCap n s ξ) ≤
          sumRangeR R (fun s => if s = 0 then 0 else (1 - t) ^ 2 * t ^ (s - 1) * ofNat s) := by
        apply sumRangeR_le; intro s _
        split
        · exact le_refl 0
        · exact mul_le_mul_of_nonneg_left (pairCap_le_ofNat n s ξ) (mul_nonneg (pow_nonneg_spf h1t 2) (pow_nonneg_spf ht0 _))
      exact le_trans hpt (sumRangeR_mono_len_spf (by omega) fun s _ => by
        split
        · exact le_refl 0
        · exact mul_nonneg (mul_nonneg (pow_nonneg_spf h1t 2) (pow_nonneg_spf ht0 _)) (ofNat_nonneg _))
    have hprob := sumRangeR_pair_prob_tilt_le_one_eq0 ht0 ht1 (s0 + 1)
    rw [sumRangeR_succ] at hprob
    have hs0_ne : s0 ≠ 0 := by omega
    simp only [hs0_ne, ↓reduceIte] at hprob
    have hδm := mul_le_mul_of_nonneg_left hδ_le (mul_nonneg (pow_nonneg_spf h1t 2) (pow_nonneg_spf ht0 (s0 - 1)))
    grind

private theorem binom_tilt_sum_one_stf (t : EReal) (D : Nat) :
    sumRangeR (D + 1) (fun k => ofNat (binomNat D k) * (1 - t) ^ k * t ^ (D - k)) = 1 := by
  induction D with
  | zero =>
    rw [sumRangeR_succ, sumRangeR_zero, EReal.zero_add, binomNat_zero_right, ofNat_one]
    change 1 * 1 * 1 = 1; rw [EReal.one_mul, EReal.one_mul]
  | succ d ih =>
    have h1 : sumRangeR (d + 2) (fun k => ofNat (binomNat (d + 1) k) * (1 - t) ^ k * t ^ (d + 1 - k)) =
        (1 - t) * sumRangeR (d + 1) (fun k => ofNat (binomNat d k) * (1 - t) ^ k * t ^ (d - k)) +
        t * sumRangeR (d + 1) (fun k => ofNat (binomNat d k) * (1 - t) ^ k * t ^ (d - k)) := by
      have hA : (1 - t) * sumRangeR (d + 1) (fun k => ofNat (binomNat d k) * (1 - t) ^ k * t ^ (d - k)) =
          sumRangeR (d + 2) (fun k => if k = 0 then 0 else ofNat (binomNat d (k - 1)) * (1 - t) ^ k * t ^ (d + 1 - k)) := by
        conv =>
          rhs
          arg 1
          rw [show d + 2 = 1 + (d + 1) by omega]
        conv =>
          rhs
          rw [sumRangeR_append_spf]
          lhs
          rw [sumRangeR_succ, sumRangeR_zero, EReal.zero_add]
        have hz : (if (0 : Nat) = 0 then (0 : EReal) else ofNat (binomNat d (0 - 1)) * (1 - t) ^ 0 * t ^ (d + 1 - 0)) = 0 := rfl
        rw [hz, EReal.zero_add, ← sumRangeR_mul_left]
        apply sumRangeR_congr; intro k _
        have hne : 1 + k ≠ 0 := by omega
        have hs1 : 1 + k - 1 = k := by omega
        have hs2 : d + 1 - (1 + k) = d - k := by omega
        have hp : (1 - t) ^ (1 + k) = (1 - t) * (1 - t) ^ k := by
          rw [pow_add_spf]; change (1 * (1 - t)) * (1 - t) ^ k = _; rw [EReal.one_mul]
        simp only [hne, ↓reduceIte, hs1, hs2, hp]; grind
      have hB : t * sumRangeR (d + 1) (fun k => ofNat (binomNat d k) * (1 - t) ^ k * t ^ (d - k)) =
          sumRangeR (d + 2) (fun k => if k = d + 1 then 0 else ofNat (binomNat d k) * (1 - t) ^ k * t ^ (d + 1 - k)) := by
        conv => rhs; rw [sumRangeR_succ]
        have hz : (if d + 1 = d + 1 then (0 : EReal) else ofNat (binomNat d (d + 1)) * (1 - t) ^ (d + 1) * t ^ (d + 1 - (d + 1))) = 0 := by simp
        rw [hz, EReal.add_zero, ← sumRangeR_mul_left]
        apply sumRangeR_congr; intro k hk
        have hne : k ≠ d + 1 := by omega
        have hp : t ^ (d + 1 - k) = t * t ^ (d - k) := by
          rw [show d + 1 - k = 1 + (d - k) by omega, pow_add_spf]
          change (1 * t) * t ^ (d - k) = _; rw [EReal.one_mul]
        simp only [hne, ↓reduceIte, hp]; grind
      rw [hA, hB, ← sumRangeR_add]
      apply sumRangeR_congr; intro k hk
      by_cases hk0 : k = 0
      · subst hk0
        have hne : (0 : Nat) ≠ d + 1 := by omega
        simp only [hne, ↓reduceIte, EReal.zero_add, binomNat_zero_right]
      · by_cases hkd : k = d + 1
        · subst hkd
          have hne : d + 1 ≠ 0 := by omega
          simp only [hne, ↓reduceIte, EReal.add_zero, Nat.add_sub_cancel]
          have hdiag : ∀ n, binomNat n n = 1 := fun n => by
            induction n with
            | zero => rfl
            | succ j ihj => change binomNat j (j + 1) + binomNat j j = 1; rw [binomNat_zero_of_lt (by omega), ihj]
          rw [hdiag d, hdiag (d + 1)]
        · simp only [hk0, hkd, ↓reduceIte]
          have hpas : binomNat (d + 1) k = binomNat d (k - 1) + binomNat d k := by
            cases k with
            | zero => omega
            | succ j => rw [Nat.add_sub_cancel]; change binomNat d (j + 1) + binomNat d j = binomNat d j + binomNat d (j + 1); omega
          rw [hpas, ofNat_add]; grind
    rw [h1, ih, EReal.mul_one, EReal.mul_one]; grind

private theorem inv_ofNat_pow_stf {K : Nat} (hK : 1 ≤ K) (m : Nat) :
    ((1 : EReal) / ofNat K) ^ m = 1 / ofNat (K ^ m) := by
  induction m with
  | zero =>
    rw [Nat.pow_zero, ofNat_one]
    have hc := mul_inv_cancel (ne_of_lt zero_lt_one).symm
    change (1 : EReal) = 1 / 1; rw [div_eq_mul_inv]; grind
  | succ m ih =>
    change ((1 : EReal) / ofNat K) ^ m * (1 / ofNat K) = 1 / ofNat (K ^ (m + 1))
    rw [ih, Nat.pow_succ, inv_ofNat_mul_stf (Nat.pow_pos hK) hK]

/-- **Tilted Regime 1 (`M_tilt_regime1`)**:
    For ANY `K ≥ 2`, `1/K ≤ t`, `1/K ≤ 1 - t`, `1 ≤ q`, `1 ≤ r`, `2 * r < 3^(2*q)`, `3 ∤ r`,
    `(4 ∤ r ∨ 4 * r ≥ 3^(2*q))`:
      `M_tilt t q R r ≤ (1 - 1 / ofNat (256 * K ^ 3)) * B`! -/
theorem M_tilt_regime1 {K q R r : Nat} {t B : EReal}
    (hK : 2 ≤ K) (ht_lo : 1 / ofNat K ≤ t) (hp_lo : 1 / ofNat K ≤ 1 - t)
    (hq : 1 ≤ q) (hr1 : 1 ≤ r) (hr2 : 2 * r < 3 ^ (2 * q)) (hr3 : r % 3 ≠ 0)
    (hgood : r % 4 ≠ 0 ∨ 4 * r ≥ 3 ^ (2 * q))
    (hB : 0 ≤ B) (hIH : ∀ ξ', ξ' % 3 ≠ 0 → M_tilt t (q - 1) R ξ' ≤ B) :
    M_tilt t q R r ≤ (1 - 1 / ofNat (256 * K ^ 3)) * B := by
  have hKpos : (0 : EReal) < ofNat K := ofNat_pos (by omega)
  have h1K_pos : (0 : EReal) < 1 / ofNat K := div_pos zero_lt_one hKpos
  have ht0 : 0 ≤ t := le_trans (le_of_lt h1K_pos) ht_lo
  have h1t_pos : 0 < 1 - t := lt_of_lt_of_le h1K_pos hp_lo
  have ht1 : t < 1 := by grind
  let M := 3 ^ (2 * q)
  have hModd : M % 2 = 1 := by
    dsimp only [M]; clear hK ht_lo hp_lo hq hr1 hr2 hr3 hgood hIH ht0 h1t_pos ht1
    induction (2 * q) with | zero => decide | succ k ih => rw [Nat.pow_succ, Nat.mul_mod, ih]
  have h2q : 2 * (q - 1) + 2 = 2 * q := by omega
  have h2q1 : 2 * (q - 1) + 1 = 2 * q - 1 := by omega
  let c := inv2Pow3 (2 * q - 1)
  have h16d : 16 * modDist M (c ^ 2 * r) ≥ M := by
    by_cases h4 : r % 4 = 0
    · have h4r : 4 * r ≥ M := by
        rcases hgood with h | h
        · exact absurd h4 h
        · exact h
      have hdiv4 : 2 ^ 2 * (r / 4) = r := by change 4 * (r / 4) = r; omega
      have hmod : (c ^ 2 * r) % M = r / 4 := by
        conv => lhs; rw [← hdiv4]
        rw [inv2Pow3_pow_mul_pow2_mod (by omega : 1 ≤ 2 * q) 2 (r / 4),
            Nat.mod_eq_of_lt (by omega : r / 4 < M)]
      unfold modDist; rw [hmod]
      have hmin : min (r / 4) (M - r / 4) = r / 4 := by omega
      rw [hmin]; omega
    · by_cases hev : r % 2 = 0
      · let r0 := r / 2
        have hr0_odd : r0 % 2 = 1 := by dsimp only [r0]; omega
        have hr0_lt : r0 < M := by dsimp only [r0]; omega
        have hmod : (c ^ 2 * r) % M = (M + r0) / 2 := by
          have h1 : c ^ 2 * r = c * (c * (2 * r0)) := by
            have : 2 * r0 = r := by dsimp only [r0]; omega
            rw [this, Nat.pow_two]; ac_rfl
          rw [h1, Nat.mul_mod c (c * (2 * r0)), inv2Pow3_mul_even_mod (by omega : 1 ≤ 2 * q) r0,
              ← Nat.mul_mod, inv2Pow3_mul_odd_mod (by omega : 1 ≤ 2 * q) hr0_odd hr0_lt]
        unfold modDist; rw [hmod]
        have hmin : min ((M + r0) / 2) (M - (M + r0) / 2) = M - (M + r0) / 2 := by dsimp only [r0]; omega
        rw [hmin]; dsimp only [r0]; omega
      · have hr_odd : r % 2 = 1 := by omega
        have hstep1 : (c * r) % M = (M + r) / 2 :=
          inv2Pow3_mul_odd_mod (by omega : 1 ≤ 2 * q) hr_odd (by omega)
        let y1 := (M + r) / 2
        have hy1_lt : y1 < M := by dsimp only [y1]; omega
        have hc2 : (c ^ 2 * r) % M = (c * y1) % M := by
          rw [Nat.pow_two, Nat.mul_assoc, Nat.mul_mod c (c * r), hstep1]
          have hy1_mod : (M + r) / 2 = y1 % M := (Nat.mod_eq_of_lt hy1_lt).symm
          rw [hy1_mod, ← Nat.mul_mod]
        by_cases hy1_ev : y1 % 2 = 0
        · have hmod : (c ^ 2 * r) % M = y1 / 2 := by
            have h2y1 : y1 = 2 * (y1 / 2) := by omega
            rw [hc2]; conv => lhs; rw [h2y1]
            rw [inv2Pow3_mul_even_mod (by omega : 1 ≤ 2 * q) (y1 / 2), Nat.mod_eq_of_lt (by omega)]
          unfold modDist; rw [hmod]
          have hmin : min (y1 / 2) (M - y1 / 2) = y1 / 2 := by dsimp only [y1]; omega
          rw [hmin]; dsimp only [y1]; omega
        · have hy1_odd : y1 % 2 = 1 := by omega
          have hmod : (c ^ 2 * r) % M = (M + y1) / 2 := by
            rw [hc2, inv2Pow3_mul_odd_mod (by omega : 1 ≤ 2 * q) hy1_odd hy1_lt]
          unfold modDist; rw [hmod]
          have hmin : min ((M + y1) / 2) (M - (M + y1) / 2) = M - (M + y1) / 2 := by dsimp only [y1]; omega
          rw [hmin]; dsimp only [y1]; omega
  have hcap2 : pairCap (2 * q) 2 r ≤ ofNat 2 - 1 / ofNat 256 := by
    have h511 : ofNat 511 / ofNat 256 = ofNat 2 - 1 / ofNat 256 := by
      have hc := mul_inv_cancel (ne_of_lt (ofNat_pos (by decide : 0 < 256))).symm
      have h512 : (ofNat 2 : EReal) * ofNat 256 = ofNat 511 + 1 := by rw [← ofNat_mul, ← ofNat_one, ← ofNat_add]
      rw [div_eq_mul_inv, div_eq_mul_inv]; grind
    have h49 : ofNat 49 / ofNat 25 ≤ ofNat 511 / ofNat 256 := by
      have h25p : (0 : EReal) < ofNat 25 := ofNat_pos (by decide)
      have h256p : (0 : EReal) < ofNat 256 := ofNat_pos (by decide)
      rw [div_le_iff h25p]
      have hnat : ofNat 49 * ofNat 256 ≤ ofNat 511 * ofNat 25 := by
        rw [← ofNat_mul, ← ofNat_mul]; exact ofNat_le_iff.mpr (by decide)
      have hm := mul_le_mul_of_nonneg_right hnat (inv_nonneg (le_of_lt h256p))
      have hc := mul_inv_cancel (ne_of_lt h256p).symm
      rw [div_eq_mul_inv]; grind
    unfold pairCap; dsimp only
    simp only [show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte]
    split
    · rw [← h511]; exact h49
    · rw [← h511]; exact le_refl _
  have hstep := M_tilt_step_le_eq0 ht0 (le_of_lt ht1) (q - 1) R r
  rw [show q - 1 + 1 = q by omega, h2q, h2q1] at hstep
  refine le_trans hstep ?_
  have h1 : sumRangeR R (fun s =>
        if s = 0 then 0 else (1 - t) ^ 2 * t ^ (s - 1) * pairCap (2 * q) s r * M_tilt t (q - 1) R (c ^ (s + 1) * r)) ≤
      sumRangeR R (fun s => if s = 0 then 0 else (1 - t) ^ 2 * t ^ (s - 1) * pairCap (2 * q) s r) * B := by
    rw [← sumRangeR_mul_right_spf]
    apply sumRangeR_le; intro s _
    split
    · rw [EReal.zero_mul]; exact le_refl 0
    · exact mul_le_mul_of_nonneg_left (hIH _ (pow_inv2Pow3_mul_not_dvd3 hr3))
        (mul_nonneg (mul_nonneg (pow_nonneg_spf (le_of_lt h1t_pos) 2) (pow_nonneg_spf ht0 _)) (pairCap_nonneg _ _ _))
  refine le_trans h1 ?_
  have hsav := sumRangeR_pairCap_tilt_saving_eq0 ht0 ht1 (n := 2 * q) (s0 := 2) (R := R) (ξ := r)
    (δ := 1 / ofNat 256) (by decide) (div_nonneg (le_of_lt zero_lt_one) (ofNat_nonneg 256))
    (by rw [div_le_iff (ofNat_pos (by decide : 0 < 256)), ← ofNat_mul]; exact ofNat_le_iff.mpr (by decide))
    hcap2
  have hlb : 1 / ofNat (256 * K ^ 3) ≤ (1 - t) ^ 2 * t ^ (2 - 1) * (1 / ofNat 256) := by
    have h1K_nn : (0 : EReal) ≤ 1 / ofNat K := le_of_lt h1K_pos
    have hp2 := pow_mono_spf h1K_nn hp_lo 2
    have ht1' : 1 / ofNat K ≤ t ^ (2 - 1) := by change 1 / ofNat K ≤ 1 * t; rwa [EReal.one_mul]
    have hprod := mul_le_mul hp2 ht1' h1K_nn (pow_nonneg_spf (le_of_lt h1t_pos) 2)
    have h3 : ((1 : EReal) / ofNat K) ^ 2 * (1 / ofNat K) = 1 / ofNat (K ^ 3) := by
      rw [← inv_ofNat_pow_stf (by omega : 1 ≤ K) 3]; rfl
    rw [h3] at hprod
    have hm := mul_le_mul_of_nonneg_right hprod (div_nonneg (le_of_lt zero_lt_one) (ofNat_nonneg 256))
    rw [inv_ofNat_mul_stf (by decide : 1 ≤ 256) (Nat.pow_pos (by omega : 0 < K))]
    grind
  have hcoef : sumRangeR R (fun s => if s = 0 then 0 else (1 - t) ^ 2 * t ^ (s - 1) * pairCap (2 * q) s r) ≤
      1 - 1 / ofNat (256 * K ^ 3) := by grind
  exact mul_le_mul_of_nonneg_right hcoef hB

/-- **Tilted Regime 2a (`M_tilt_regime2a`)**:
    For `2 ≤ K`, `1 ≤ Q`, `1/K ≤ t`, `1/K ≤ 1 - t`, `1 ≤ q`, `1 ≤ r`, `4 * r < 3^(2*q)`, `3 ∤ r`,
    `2 ≤ v2Nat r < D_thresh Q`:
      `M_tilt t q R r ≤ (1 - 1 / ofNat (8 * K ^ (D_thresh Q + 2))) * B`! -/
theorem M_tilt_regime2a {K Q q R r : Nat} {t B : EReal}
    (hK : 2 ≤ K) (ht_lo : 1 / ofNat K ≤ t) (hp_lo : 1 / ofNat K ≤ 1 - t)
    (hq : 1 ≤ q) (hr1 : 1 ≤ r) (hr4 : 4 * r < 3 ^ (2 * q)) (hr3 : r % 3 ≠ 0)
    (hD2 : 2 ≤ v2Nat r) (hDlt : v2Nat r < D_thresh Q)
    (hB : 0 ≤ B) (hIH : ∀ ξ', ξ' % 3 ≠ 0 → M_tilt t (q - 1) R ξ' ≤ B) :
    M_tilt t q R r ≤ (1 - 1 / ofNat (8 * K ^ (D_thresh Q + 2))) * B := by
  have hKpos : (0 : EReal) < ofNat K := ofNat_pos (by omega)
  have h1K_pos : (0 : EReal) < 1 / ofNat K := div_pos zero_lt_one hKpos
  have ht0 : 0 ≤ t := le_trans (le_of_lt h1K_pos) ht_lo
  have h1t_pos : 0 < 1 - t := lt_of_lt_of_le h1K_pos hp_lo
  have ht1 : t < 1 := by grind
  let M := 3 ^ (2 * q)
  let D := v2Nat r
  obtain ⟨r0, hr0_odd, hr_eq⟩ := v2Nat_factor hr1
  have hModd : M % 2 = 1 := by
    dsimp only [M]; clear hK ht_lo hp_lo hq hr1 hr4 hr3 hD2 hDlt hIH r0 hr0_odd hr_eq ht0 h1t_pos ht1
    induction (2 * q) with | zero => decide | succ k ih => rw [Nat.pow_succ, Nat.mul_mod, ih]
  have h2q : 2 * (q - 1) + 2 = 2 * q := by omega
  have h2q1 : 2 * (q - 1) + 1 = 2 * q - 1 := by omega
  let c := inv2Pow3 (2 * q - 1)
  have h4r0 : 16 * r0 < M := by
    have h4le : 4 ≤ 2 ^ D := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hD2
    have hm := Nat.mul_le_mul_right r0 h4le
    have : 4 * r0 ≤ r := by rw [hr_eq]; exact hm
    omega
  have h16d : 16 * modDist M (c ^ (D + 1) * r) ≥ 7 * M := by
    have hmod : (c ^ (D + 1) * r) % M = (M + r0) / 2 := by
      have h1 : c ^ (D + 1) * r = c * (c ^ D * (2 ^ D * r0)) := by rw [hr_eq, Nat.pow_succ]; ac_rfl
      rw [h1, Nat.mul_mod c, inv2Pow3_pow_mul_pow2_mod (by omega : 1 ≤ 2 * q) D r0,
          ← Nat.mul_mod, inv2Pow3_mul_odd_mod (by omega : 1 ≤ 2 * q) hr0_odd (by omega)]
    unfold modDist; rw [hmod]
    have hmin : min ((M + r0) / 2) (M - (M + r0) / 2) = M - (M + r0) / 2 := by omega
    rw [hmin]; omega
  have hcapD : pairCap (2 * q) (D + 1) r ≤ ofNat (D + 1) - 1 / ofNat 8 := by
    unfold pairCap
    have hne0 : D + 1 ≠ 0 := by omega
    have hne1 : D + 1 ≠ 1 := by omega
    have hne2 : D + 1 ≠ 2 := by omega
    simp only [hne0, hne1, hne2, ↓reduceIte]
    have h16d' : 16 * modDist (3 ^ (2 * q)) (inv2Pow3 (2 * q - 1) ^ (D + 1) * r) ≥ 7 * 3 ^ (2 * q) := h16d
    simp only [h16d', ↓reduceIte]; exact le_refl _
  have hstep := M_tilt_step_le_eq0 ht0 (le_of_lt ht1) (q - 1) R r
  rw [show q - 1 + 1 = q by omega, h2q, h2q1] at hstep
  refine le_trans hstep ?_
  have h1 : sumRangeR R (fun s =>
        if s = 0 then 0 else (1 - t) ^ 2 * t ^ (s - 1) * pairCap (2 * q) s r * M_tilt t (q - 1) R (c ^ (s + 1) * r)) ≤
      sumRangeR R (fun s => if s = 0 then 0 else (1 - t) ^ 2 * t ^ (s - 1) * pairCap (2 * q) s r) * B := by
    rw [← sumRangeR_mul_right_spf]
    apply sumRangeR_le; intro s _
    split
    · rw [EReal.zero_mul]; exact le_refl 0
    · exact mul_le_mul_of_nonneg_left (hIH _ (pow_inv2Pow3_mul_not_dvd3 hr3))
        (mul_nonneg (mul_nonneg (pow_nonneg_spf (le_of_lt h1t_pos) 2) (pow_nonneg_spf ht0 _)) (pairCap_nonneg _ _ _))
  refine le_trans h1 ?_
  have hsav := sumRangeR_pairCap_tilt_saving_eq0 ht0 ht1 (n := 2 * q) (s0 := D + 1) (R := R) (ξ := r)
    (δ := 1 / ofNat 8) (by omega) (div_nonneg (le_of_lt zero_lt_one) (ofNat_nonneg 8))
    (by rw [div_le_iff (ofNat_pos (by decide : 0 < 8)), ← ofNat_mul, ← ofNat_one]; exact ofNat_le_iff.mpr (by dsimp only [D]; omega))
    hcapD
  have hlb : 1 / ofNat (8 * K ^ (D_thresh Q + 2)) ≤ (1 - t) ^ 2 * t ^ (D + 1 - 1) * (1 / ofNat 8) := by
    have h1K_nn : (0 : EReal) ≤ 1 / ofNat K := le_of_lt h1K_pos
    have hp2 := pow_mono_spf h1K_nn hp_lo 2
    have htD := pow_mono_spf h1K_nn ht_lo D
    rw [show D + 1 - 1 = D by omega]
    have hprod := mul_le_mul hp2 htD (pow_nonneg_spf h1K_nn D) (pow_nonneg_spf (le_of_lt h1t_pos) 2)
    have hadd : ((1 : EReal) / ofNat K) ^ 2 * ((1 : EReal) / ofNat K) ^ D = 1 / ofNat (K ^ (D + 2)) := by
      rw [← pow_add_spf, show 2 + D = D + 2 by omega, inv_ofNat_pow_stf (by omega : 1 ≤ K)]
    rw [hadd] at hprod
    have hKmono : 1 / ofNat (K ^ (D_thresh Q + 2)) ≤ 1 / ofNat (K ^ (D + 2)) := by
      rw [div_eq_mul_inv, div_eq_mul_inv, EReal.one_mul, EReal.one_mul]
      exact inv_le_inv (ofNat_pos (Nat.pow_pos (by omega : 0 < K)))
        (ofNat_le_iff.mpr (Nat.pow_le_pow_right (by omega : 1 ≤ K) (by dsimp only [D]; omega)))
    have hcomb := le_trans hKmono hprod
    have hm := mul_le_mul_of_nonneg_right hcomb (div_nonneg (le_of_lt zero_lt_one) (ofNat_nonneg 8))
    rw [inv_ofNat_mul_stf (by decide : 1 ≤ 8) (Nat.pow_pos (by omega : 0 < K))]
    grind
  have hcoef : sumRangeR R (fun s => if s = 0 then 0 else (1 - t) ^ 2 * t ^ (s - 1) * pairCap (2 * q) s r) ≤
      1 - 1 / ofNat (8 * K ^ (D_thresh Q + 2)) := by grind
  exact mul_le_mul_of_nonneg_right hcoef hB

/-- Helper: exact tilted geometric-sum saving when `a = 0` saves `δ`! -/
private theorem sumRangeR_geom_tilt_save0 {R : Nat} {t B δ : EReal} {f : Nat → EReal}
    (ht0 : 0 ≤ t) (ht1 : t < 1) (hB : 0 ≤ B) (hδ_nn : 0 ≤ δ) (hδ_le : δ ≤ 1)
    (hf : ∀ a, a < R → f a ≤ B) (hf0 : f 0 ≤ (1 - δ) * B) :
    sumRangeR R (fun a => (1 - t) * t ^ a * f a) ≤ (1 - (1 - t) * δ) * B := by
  have h1t_nn : 0 ≤ 1 - t := by grind
  cases R with
  | zero =>
    rw [sumRangeR_zero]
    have h1 : (1 - t) * δ ≤ 1 := by
      have h1t_le1 : 1 - t ≤ 1 := by grind
      have := mul_le_mul h1t_le1 hδ_le hδ_nn (le_of_lt zero_lt_one)
      rwa [EReal.mul_one] at this
    exact mul_nonneg (by grind) hB
  | succ R' =>
    rw [show R' + 1 = 1 + R' by omega, sumRangeR_append_spf, sumRangeR_succ, sumRangeR_zero, EReal.zero_add]
    have h0 : (1 - t) * t ^ 0 * f 0 ≤ (1 - t) * ((1 - δ) * B) := by
      change (1 - t) * 1 * f 0 ≤ _; rw [EReal.mul_one]
      exact mul_le_mul_of_nonneg_left hf0 h1t_nn
    have hrest : sumRangeR R' (fun i => (1 - t) * t ^ (1 + i) * f (1 + i)) ≤ t * B := by
      have h1 : sumRangeR R' (fun i => (1 - t) * t ^ (1 + i) * f (1 + i)) ≤
          t * (sumRangeR R' (fun i => (1 - t) * t ^ i) * B) := by
        rw [← sumRangeR_mul_right_spf, ← sumRangeR_mul_left]
        apply sumRangeR_le; intro i hi
        have hpow : t ^ (1 + i) = t * t ^ i := by
          rw [pow_add_spf]; change (1 * t) * t ^ i = _; rw [EReal.one_mul]
        rw [hpow]
        have hL : (1 - t) * (t * t ^ i) * f (1 + i) = t * ((1 - t) * t ^ i * f (1 + i)) := by grind
        rw [hL]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hf (1 + i) (by omega)) (mul_nonneg h1t_nn (pow_nonneg_spf ht0 i))) ht0
      refine le_trans h1 ?_
      have hg := mul_le_mul_of_nonneg_right (sumRangeR_geom_tilt_le_one ht0 ht1 R') hB
      rw [EReal.one_mul] at hg
      exact mul_le_mul_of_nonneg_left hg ht0
    have hcomb := EReal.add_le_add h0 hrest
    have hR : (1 - t) * ((1 - δ) * B) + t * B = (1 - (1 - t) * δ) * B := by grind
    rwa [hR] at hcomb

/-- **Tilted Regime 2b (`M_tilt_regime2b`)**:
    For `2 ≤ K`, `1 ≤ P < Q`, `3^P < 2^Q`, `1/K ≤ t`, `1/K ≤ 1 - t`, `1 - t ≤ (P - 1)/Q`,
    `1 ≤ r`, `4 * r < 3^(2*q)`, `3 ∤ r`, `D_thresh Q ≤ v2Nat r`, `v2Nat r * v2Nat r < q`:
      `M_tilt t q R r ≤ (1 - 1 / ofNat (512 * K ^ 5)) * F_tilt K P Q (q - v2Nat r / 2 - 2)`! -/
theorem M_tilt_regime2b {K P Q q R r : Nat} {t : EReal}
    (hK : 2 ≤ K) (hP : 1 ≤ P) (hPQ : P < Q) (h32 : 3 ^ P < 2 ^ Q)
    (ht_lo : 1 / ofNat K ≤ t) (hp_lo : 1 / ofNat K ≤ 1 - t)
    (hp_hi : 1 - t ≤ ofNat (P - 1) / ofNat Q)
    (hr1 : 1 ≤ r) (hr4 : 4 * r < 3 ^ (2 * q)) (hr3 : r % 3 ≠ 0)
    (hDlo : D_thresh Q ≤ v2Nat r) (hDsq : v2Nat r * v2Nat r < q)
    (hIH : ∀ q', q' < q → ∀ ξ', ξ' % 3 ≠ 0 → M_tilt t q' R ξ' ≤ F_tilt K P Q q') :
    M_tilt t q R r ≤ (1 - 1 / ofNat (512 * K ^ 5)) * F_tilt K P Q (q - v2Nat r / 2 - 2) := by
  have hKpos : (0 : EReal) < ofNat K := ofNat_pos (by omega)
  have h1K_pos : (0 : EReal) < 1 / ofNat K := div_pos zero_lt_one hKpos
  have ht0 : 0 ≤ t := le_trans (le_of_lt h1K_pos) ht_lo
  have h1t_pos : 0 < 1 - t := lt_of_lt_of_le h1K_pos hp_lo
  have ht1 : t < 1 := by grind
  let D := v2Nat r
  let D' := D - 2
  let c := inv2Pow3 (2 * q - 1)
  obtain ⟨r0, hr0_odd, hr_eq⟩ := v2Nat_factor hr1
  have hr0_not3 : r0 % 3 ≠ 0 := by intro h0; apply hr3; rw [hr_eq, Nat.mul_mod, h0]; simp
  have hD_ge82 : 82 ≤ D := by
    have hQ2 : 2 ≤ Q := by omega
    have hQsq : 4 ≤ Q * Q := Nat.mul_le_mul hQ2 hQ2
    have h20 : 20 * Q * Q = 20 * (Q * Q) := by ac_rfl
    have hDt : 82 ≤ D_thresh Q := by unfold D_thresh; rw [h20]; omega
    exact Nat.le_trans hDt hDlo
  have hq_big : D + 10 < q := by
    have hDsq' : D * D < q := hDsq
    have h1 : D * 82 ≤ D * D := Nat.mul_le_mul_left D hD_ge82
    omega
  let B := F_tilt K P Q (q - D / 2 - 2)
  have hB_nn : 0 ≤ B := F_tilt_nonneg _ _ _ _
  -- Step 1: Every `k ≤ D'` satisfies `Phi_tilt t q R c r k D' ≤ B`!
  have hPhi_all : ∀ k, k < D' + 1 → Phi_tilt t q R c r k D' ≤ B := fun k hk => by
    have hq_k : q - k / 2 - 1 ≥ q - D / 2 - 2 := by omega
    have hq_k1 : 1 ≤ q - D / 2 - 2 := by omega
    have hq_klt : q - k / 2 - 1 < q := by omega
    have hq_ne : q - k / 2 ≠ 0 := by omega
    have hM_bd : ∀ s, M_tilt t (q - k / 2 - 1) R (c ^ s * r) ≤ B := fun s =>
      le_trans (hIH _ hq_klt _ (pow_inv2Pow3_mul_not_dvd3 hr3)) (F_tilt_anti (by omega) hq_k1 hq_k)
    have hH_bd : ∀ s, H_tilt t (q - k / 2) R c r s ≤ B := fun s => by
      unfold H_tilt; simp only [hq_ne, ↓reduceIte]
      have h1 := sumRangeR_le (n := R) fun a _ =>
        mul_le_mul_of_nonneg_left (hM_bd (s + a + 1)) (mul_nonneg (le_of_lt h1t_pos) (pow_nonneg_spf ht0 a))
      rw [sumRangeR_mul_right_spf] at h1
      have h2 := mul_le_mul_of_nonneg_right (sumRangeR_geom_tilt_le_one ht0 ht1 R) hB_nn
      rw [EReal.one_mul] at h2; exact le_trans h1 h2
    unfold Phi_tilt; split
    · unfold G_tilt; simp only [hq_ne, ↓reduceIte]
      have h1 := sumRangeR_le (n := R) fun a _ =>
        mul_le_mul_of_nonneg_left (hH_bd (D' + a + 1)) (mul_nonneg (le_of_lt h1t_pos) (pow_nonneg_spf ht0 a))
      rw [sumRangeR_mul_right_spf] at h1
      have h2 := mul_le_mul_of_nonneg_right (sumRangeR_geom_tilt_le_one ht0 ht1 R) hB_nn
      rw [EReal.one_mul] at h2; exact le_trans h1 h2
    · exact hH_bd D'
  -- Step 2: Every good `k ≤ D'` with `Q * (k + 2) < P * D'` satisfies `Phi_tilt ≤ (1 - 1 / (256 * K^5)) * B`!
  let δ1 : EReal := 1 / ofNat (256 * K ^ 3)
  let δg : EReal := 1 / ofNat (256 * K ^ 5)
  have hS1_pos : 1 ≤ 256 * K ^ 3 := Nat.mul_pos (by decide) (Nat.pow_pos (by omega))
  have hSg_pos : 1 ≤ 256 * K ^ 5 := Nat.mul_pos (by decide) (Nat.pow_pos (by omega))
  have hδ1_nn : 0 ≤ δ1 := div_nonneg (le_of_lt zero_lt_one) (ofNat_nonneg _)
  have hδ1_le1 : δ1 ≤ 1 := by
    dsimp only [δ1]; rw [div_le_iff (ofNat_pos hS1_pos), EReal.one_mul]; exact ofNat_le_iff.mpr hS1_pos
  have hδg_nn : 0 ≤ δg := div_nonneg (le_of_lt zero_lt_one) (ofNat_nonneg _)
  have hPhi_good : ∀ k, k < D' + 1 → ¬ (Q * (k + 2) ≥ P * D') →
      Phi_tilt t q R c r k D' ≤ (1 - δg) * B := fun k hk hgood => by
    let q1 := q - k / 2 - 1
    have hq1_ge2 : 2 ≤ q1 := by dsimp only [q1]; omega
    have hq1_lt : q1 < q := by dsimp only [q1]; omega
    have hq_ne : q - k / 2 ≠ 0 := by omega
    have hq1_sub_ge : q - D / 2 - 2 ≤ q1 - 1 := by dsimp only [q1]; omega
    have hQle : Q * (k + 2) ≤ P * D := by
      have : P * D' ≤ P * D := Nat.mul_le_mul_left P (by dsimp only [D']; omega)
      omega
    have h3lt2 : 3 ^ (k + 2) < 2 ^ D := pow3_lt_pow2_of_mul_le (by omega) h32 (by omega) hQle
    have h4r0_lt : 4 * r0 < 3 ^ (2 * q1) := by
      have hexp : 2 * q = 2 * q1 + (2 * (k / 2) + 2) := by dsimp only [q1]; omega
      have h3le : 3 ^ (2 * (k / 2) + 2) ≤ 3 ^ (k + 2) := Nat.pow_le_pow_right (by decide : 1 ≤ 3) (by omega)
      have hmul1 : 4 * r0 * 2 ^ D < 3 ^ (2 * q1) * 2 ^ D := by
        calc 4 * r0 * 2 ^ D = 4 * (2 ^ D * r0) := by ac_rfl
          _ = 4 * r := by rw [hr_eq]
          _ < 3 ^ (2 * q) := hr4
          _ = 3 ^ (2 * q1) * 3 ^ (2 * (k / 2) + 2) := by rw [hexp, Nat.pow_add]
          _ ≤ 3 ^ (2 * q1) * 3 ^ (k + 2) := Nat.mul_le_mul_left _ h3le
          _ < 3 ^ (2 * q1) * 2 ^ D := Nat.mul_lt_mul_of_pos_left h3lt2 (pow3_pos_spf _)
      exact Nat.lt_of_mul_lt_mul_right hmul1
    have hIH_q1 : ∀ ξ', ξ' % 3 ≠ 0 → M_tilt t (q1 - 1) R ξ' ≤ B := fun ξ' hξ' =>
      le_trans (hIH (q1 - 1) (by omega) ξ' hξ') (F_tilt_anti (by omega) (by omega) hq1_sub_ge)
    have hc_mod : c % 3 ^ (2 * q1) = inv2Pow3 (2 * q1 - 1) := by
      have hle : 2 * q1 - 1 ≤ 2 * q - 1 := by omega
      have h := inv2Pow3_mod_smaller hle
      simpa [show 2 * q1 - 1 + 1 = 2 * q1 by omega] using h
    have hc_mod' : c % 3 ^ (2 * q1) = (inv2Pow3 (2 * q1 - 1)) % 3 ^ (2 * q1) := by
      rw [← hc_mod, Nat.mod_mod]
    have hpow_c_eq : ∀ s, (c ^ s * r) % 3 ^ (2 * q1) = ((inv2Pow3 (2 * q1 - 1)) ^ s * r) % 3 ^ (2 * q1) := fun s => by
      have hpow : (c ^ s) % 3 ^ (2 * q1) = ((inv2Pow3 (2 * q1 - 1)) ^ s) % 3 ^ (2 * q1) := by
        induction s with
        | zero => rfl
        | succ s ihs => rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, ihs, hc_mod', ← Nat.mul_mod]
      rw [Nat.mul_mod, hpow, ← Nat.mul_mod]
    have hM_D : M_tilt t q1 R (c ^ D * r) ≤ (1 - δ1) * B := by
      rw [← M_tilt_mod, hpow_c_eq D, hr_eq, inv2Pow3_pow_mul_pow2_mod (by omega : 1 ≤ 2 * q1) D r0, M_tilt_mod]
      exact M_tilt_regime1 hK ht_lo hp_lo (by omega) (by omega) (by omega) hr0_not3 (Or.inl (by omega)) hB_nn hIH_q1
    have hM_Dm1 : M_tilt t q1 R (c ^ (D - 1) * r) ≤ (1 - δ1) * B := by
      have h2D : 2 ^ D * r0 = 2 ^ (D - 1) * (2 * r0) := by
        have h1 : 2 ^ D = 2 ^ (D - 1) * 2 := by
          conv => lhs; rw [show D = (D - 1) + 1 by omega]; rw [Nat.pow_succ]
        rw [h1]; ac_rfl
      rw [← M_tilt_mod, hpow_c_eq (D - 1), hr_eq, h2D,
          inv2Pow3_pow_mul_pow2_mod (by omega : 1 ≤ 2 * q1) (D - 1) (2 * r0), M_tilt_mod]
      exact M_tilt_regime1 hK ht_lo hp_lo (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega)) hB_nn hIH_q1
    have hM_any : ∀ s, M_tilt t q1 R (c ^ s * r) ≤ B := fun s =>
      le_trans (hIH q1 hq1_lt _ (pow_inv2Pow3_mul_not_dvd3 hr3)) (F_tilt_anti (by omega) (by omega) (by omega))
    have hδg_le_2 : δg ≤ (1 - t) * ((1 - t) * δ1) := by
      have h1K_nn : (0 : EReal) ≤ 1 / ofNat K := le_of_lt h1K_pos
      have hp2 := mul_le_mul hp_lo hp_lo h1K_nn (le_of_lt h1t_pos)
      have hm := mul_le_mul_of_nonneg_right hp2 hδ1_nn
      have hK5 : 256 * K ^ 5 = (K * K) * (256 * K ^ 3) := by
        have h5 : K ^ 5 = K ^ 3 * (K * K) := by rw [Nat.pow_succ, Nat.pow_succ]; ac_rfl
        rw [h5]; ac_rfl
      dsimp only [δg, δ1]
      rw [hK5, inv_ofNat_mul_stf (Nat.mul_pos (by omega) (by omega)) hS1_pos,
          inv_ofNat_mul_stf (by omega) (by omega)]
      grind
    have hδg_le_1 : δg ≤ (1 - t) * δ1 := by
      have h1t_le1 : 1 - t ≤ 1 := by grind
      have h := mul_le_mul_of_nonneg_left h1t_le1 (mul_nonneg (le_of_lt h1t_pos) hδ1_nn)
      rw [EReal.mul_one] at h; grind
    unfold Phi_tilt; split
    · unfold G_tilt; simp only [hq_ne, ↓reduceIte]
      have hH_all : ∀ s, H_tilt t (q - k / 2) R c r s ≤ B := fun s => by
        unfold H_tilt; simp only [hq_ne, ↓reduceIte]
        have h1 := sumRangeR_le (n := R) fun a _ =>
          mul_le_mul_of_nonneg_left (hM_any (s + a + 1)) (mul_nonneg (le_of_lt h1t_pos) (pow_nonneg_spf ht0 a))
        rw [sumRangeR_mul_right_spf] at h1
        have h2 := mul_le_mul_of_nonneg_right (sumRangeR_geom_tilt_le_one ht0 ht1 R) hB_nn
        rw [EReal.one_mul] at h2; exact le_trans h1 h2
      have hH0 : H_tilt t (q - k / 2) R c r (D' + 0 + 1) ≤ (1 - (1 - t) * δ1) * B := by
        unfold H_tilt; simp only [hq_ne, ↓reduceIte]
        exact sumRangeR_geom_tilt_save0 ht0 ht1 hB_nn hδ1_nn hδ1_le1
          (fun a _ => hM_any _) (by rw [show D' + 0 + 1 + 0 + 1 = D by omega]; exact hM_D)
      have h1tδ_le1 : (1 - t) * δ1 ≤ 1 := by
        have h1t_le1 : 1 - t ≤ 1 := by grind
        have := mul_le_mul h1t_le1 hδ1_le1 hδ1_nn (le_of_lt zero_lt_one); rwa [EReal.mul_one] at this
      have hG := sumRangeR_geom_tilt_save0 (R := R) (f := fun a => H_tilt t (q - k / 2) R c r (D' + a + 1))
        ht0 ht1 hB_nn (mul_nonneg (le_of_lt h1t_pos) hδ1_nn) h1tδ_le1
        (fun a _ => hH_all _) hH0
      exact le_trans hG (mul_le_mul_of_nonneg_right (by grind) hB_nn)
    · unfold H_tilt; simp only [hq_ne, ↓reduceIte]
      have hH := sumRangeR_geom_tilt_save0 (R := R) (f := fun a => M_tilt t q1 R (c ^ (D' + a + 1) * r))
        ht0 ht1 hB_nn hδ1_nn hδ1_le1
        (fun a _ => hM_any _) (by rw [show D' + 0 + 1 = D - 1 by omega]; exact hM_Dm1)
      exact le_trans hH (mul_le_mul_of_nonneg_right (by grind) hB_nn)
  -- Step 3: Unroll `M_tilt t q R r` to `D' = D - 2` via `M_tilt_pascal_unroll` and apply `binom_tilt_upper_chernoff`!
  refine le_trans (M_tilt_pascal_unroll ht0 (le_of_lt ht1) q R r D') ?_
  have hsplit : sumRangeR (D' + 1) (fun k =>
        ofNat (binomNat D' k) * (1 - t) ^ k * t ^ (D' - k) * Phi_tilt t q R c r k D') ≤
      ((1 - δg) * sumRangeR (D' + 1) (fun k => ofNat (binomNat D' k) * (1 - t) ^ k * t ^ (D' - k)) +
       δg * sumRangeR (D' + 1) (fun k =>
         if Q * (k + 2) ≥ P * D' then ofNat (binomNat D' k) * (1 - t) ^ k * t ^ (D' - k) else 0)) * B := by
    rw [← sumRangeR_mul_left, ← sumRangeR_mul_left, ← sumRangeR_add, ← sumRangeR_mul_right_spf]
    apply sumRangeR_le; intro k hk
    have hcoeff_nn : 0 ≤ ofNat (binomNat D' k) * (1 - t) ^ k * t ^ (D' - k) :=
      mul_nonneg (mul_nonneg (ofNat_nonneg _) (pow_nonneg_spf (le_of_lt h1t_pos) k)) (pow_nonneg_spf ht0 _)
    by_cases hbad : Q * (k + 2) ≥ P * D'
    · simp only [hbad, ↓reduceIte]
      have hR : ((1 - δg) * (ofNat (binomNat D' k) * (1 - t) ^ k * t ^ (D' - k)) +
          δg * (ofNat (binomNat D' k) * (1 - t) ^ k * t ^ (D' - k))) * B =
          (ofNat (binomNat D' k) * (1 - t) ^ k * t ^ (D' - k)) * B := by grind
      rw [hR]
      exact mul_le_mul_of_nonneg_left (hPhi_all k hk) hcoeff_nn
    · simp only [hbad, ↓reduceIte, EReal.mul_zero, EReal.add_zero]
      have hR : (1 - δg) * (ofNat (binomNat D' k) * (1 - t) ^ k * t ^ (D' - k)) * B =
          (ofNat (binomNat D' k) * (1 - t) ^ k * t ^ (D' - k)) * ((1 - δg) * B) := by grind
      rw [hR]
      exact mul_le_mul_of_nonneg_left (hPhi_good k hk hbad) hcoeff_nn
  refine le_trans hsplit ?_
  -- Total binomial weight `= 1`!
  have htot1 : sumRangeR (D' + 1) (fun k => ofNat (binomNat D' k) * (1 - t) ^ k * t ^ (D' - k)) = 1 :=
    binom_tilt_sum_one_stf t D'
  -- Bad tail `≤ 1 / 2` via `binom_tilt_upper_chernoff` + `one_sub_inv_pow_self_le_half`!
  have htail_half : sumRangeR (D' + 1) (fun k =>
        if Q * (k + 2) ≥ P * D' then ofNat (binomNat D' k) * (1 - t) ^ k * t ^ (D' - k) else 0) ≤ (1 : EReal) / 2 := by
    refine le_trans (binom_tilt_upper_chernoff hP (Nat.le_of_lt hPQ) ht0 (le_of_lt ht1) hp_hi D' 2) ?_
    let A := 4 * Q + 1
    have hA_pos : 1 ≤ A := by dsimp only [A]; omega
    have h4A : 4 * A ≤ D' / Q := by
      have hQ2 : 2 ≤ Q := by omega
      have hD' : 20 * Q * Q ≤ D' := by dsimp only [D', D]; unfold D_thresh at hDlo; omega
      have hmul : (4 * A) * Q ≤ D' := by
        have h1 : 4 * A * Q = 16 * Q * Q + 4 * Q := by dsimp only [A]; grind
        have h2 : 4 * Q ≤ 4 * Q * Q := by
          have : 1 ≤ Q := by omega
          have := Nat.mul_le_mul_left (4 * Q) this
          have hL : 4 * Q * 1 = 4 * Q := Nat.mul_one _
          omega
        have h20 : 20 * Q * Q = 16 * Q * Q + 4 * Q * Q := by grind
        omega
      exact (Nat.le_div_iff_mul_le (by omega : 0 < Q)).mpr hmul
    have hbase_eq : ofNat (4 * Q) / ofNat A = 1 - 1 / ofNat A := by
      have hc := mul_inv_cancel (ne_of_lt (ofNat_pos hA_pos)).symm
      have hA_e : (ofNat A : EReal) = ofNat (4 * Q) + 1 := by
        dsimp only [A]; rw [← ofNat_one, ← ofNat_add]
      rw [div_eq_mul_inv, div_eq_mul_inv]; grind
    have hbase_nn : (0 : EReal) ≤ ofNat (4 * Q) / ofNat A := div_nonneg (ofNat_nonneg _) (ofNat_nonneg _)
    have hbase_le1 : ofNat (4 * Q) / ofNat A ≤ 1 := by
      rw [div_le_iff (ofNat_pos hA_pos), EReal.one_mul]; exact ofNat_le_iff.mpr (by dsimp only [A]; omega)
    have hpow_le : (ofNat (4 * Q) / ofNat A) ^ (D' / Q) ≤ ((1 : EReal) / 2) ^ 4 := by
      have hsp : (ofNat (4 * Q) / ofNat A) ^ (D' / Q) =
          (ofNat (4 * Q) / ofNat A) ^ (A * 4) * (ofNat (4 * Q) / ofNat A) ^ (D' / Q - A * 4) := by
        rw [← pow_add_spf]; congr 1; omega
      rw [hsp]
      have hrem : (ofNat (4 * Q) / ofNat A) ^ (D' / Q - A * 4) ≤ 1 := by
        conv => rhs; rw [← one_pow_spf (D' / Q - A * 4)]
        exact pow_mono_spf hbase_nn hbase_le1 _
      have h1 := mul_le_mul_of_nonneg_left hrem (pow_nonneg_spf hbase_nn (A * 4))
      rw [EReal.mul_one] at h1
      refine le_trans h1 ?_
      rw [pow_mul_spf, hbase_eq]
      exact pow_mono_spf (pow_nonneg_spf (by rw [← hbase_eq]; exact hbase_nn) A)
        (one_sub_inv_pow_self_le_half hA_pos) 4
    have hm := mul_le_mul_of_nonneg_left hpow_le (pow_nonneg_spf (ofNat_nonneg 2) (2 + 1))
    refine le_trans hm ?_
    have h2p : (0 : EReal) < 2 := ofNat_pos (by decide : 0 < 2)
    have hc2 : (2 : EReal) * inv 2 = 1 := mul_inv_cancel (ne_of_lt h2p).symm
    have h2e : (ofNat 2 : EReal) = 2 := rfl
    have hEq : (2 : EReal) ^ (2 + 1) * ((1 : EReal) / 2) ^ 4 = (1 : EReal) / 2 := by
      have h4 : ((1 : EReal) / 2) ^ 4 = ((1 : EReal) / 2) ^ 3 * ((1 : EReal) / 2) := rfl
      rw [h4, ← EReal.mul_assoc, ← mul_pow_spf]
      have h21 : (2 : EReal) * ((1 : EReal) / 2) = 1 := by rw [div_eq_mul_inv]; grind
      rw [h21, one_pow_spf, EReal.one_mul]
    rw [h2e, hEq]; exact le_refl _
  rw [htot1, EReal.mul_one]
  have hcoef_eq : (1 - δg) + δg * ((1 : EReal) / 2) = 1 - 1 / ofNat (512 * K ^ 5) := by
    have h512 : 512 * K ^ 5 = 2 * (256 * K ^ 5) := by omega
    rw [h512, inv_ofNat_mul_stf (by decide : 1 ≤ 2) hSg_pos]
    have h2p : (0 : EReal) < 2 := ofNat_pos (by decide : 0 < 2)
    have hc2 : (2 : EReal) * inv 2 = 1 := mul_inv_cancel (ne_of_lt h2p).symm
    have h2e : (ofNat 2 : EReal) = 2 := rfl
    dsimp only [δg]; rw [h2e, div_eq_mul_inv (1 : EReal) 2]; grind
  have hle_c : (1 - δg) + δg * sumRangeR (D' + 1) (fun k =>
        if Q * (k + 2) ≥ P * D' then ofNat (binomNat D' k) * (1 - t) ^ k * t ^ (D' - k) else 0) ≤
      1 - 1 / ofNat (512 * K ^ 5) := by
    rw [← hcoef_eq]
    exact EReal.add_le_add (le_refl _) (mul_le_mul_of_nonneg_left htail_half hδg_nn)
  exact mul_le_mul_of_nonneg_right hle_c hB_nn

/-! ### Part 2: Tilted Double-Pair Martingale Chain & Regime 3 (`D * D ≥ q`, `q > 2 ^ Q0_exp_t`) -/

/-- Exact tilted double-pair non-overflow chain `chainGood2_tilt t R L base m t0 E x`. -/
noncomputable def chainGood2_tilt (t : EReal) (R L base : Nat) : Nat → Nat → Nat → Nat → EReal
  | 0, _, E, _ => if E ≤ L then 1 else 0
  | m + 1, t0, E, x =>
      sumRangeR R (fun s1 =>
        if s1 = 0 then 0
        else (1 - t) ^ 2 * t ^ (s1 - 1) * winCap (top3At (9 ^ t0 * base) E x) s1 *
          sumRangeR R (fun s2 =>
            if s2 = 0 then 0
            else (1 - t) ^ 2 * t ^ (s2 - 1) * ofNat s2 *
              chainGood2_tilt t R L base m (t0 + 2) (E + (s1 + 1) + (s2 + 1)) x))

/-- Exact tilted double-pair overflow chain `chainOver2_tilt t R L m E` (independent of `x`!). -/
noncomputable def chainOver2_tilt (t : EReal) (R L : Nat) : Nat → Nat → EReal
  | 0, E => if L < E then 1 else 0
  | m + 1, E =>
      sumRangeR R (fun s1 =>
        if s1 = 0 then 0
        else (1 - t) ^ 2 * t ^ (s1 - 1) * ofNat s1 *
          sumRangeR R (fun s2 =>
            if s2 = 0 then 0
            else (1 - t) ^ 2 * t ^ (s2 - 1) * ofNat s2 *
              chainOver2_tilt t R L m (E + (s1 + 1) + (s2 + 1))))

theorem chainGood2_tilt_nonneg {t : EReal} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (R L base m t0 E x : Nat) : 0 ≤ chainGood2_tilt t R L base m t0 E x := by
  have h1t : 0 ≤ 1 - t := by grind
  induction m generalizing t0 E with
  | zero =>
    unfold chainGood2_tilt; split
    · exact le_of_lt zero_lt_one
    · exact le_refl 0
  | succ m ih =>
    unfold chainGood2_tilt
    apply sumRangeR_nonneg; intro s1 _
    split
    · exact le_refl 0
    · apply mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg_spf h1t 2) (pow_nonneg_spf ht0 _)) (winCap_nonneg _ _))
      apply sumRangeR_nonneg; intro s2 _
      split
      · exact le_refl 0
      · exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg_spf h1t 2) (pow_nonneg_spf ht0 _)) (ofNat_nonneg _)) (ih _ _)

theorem chainOver2_tilt_nonneg {t : EReal} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (R L m E : Nat) : 0 ≤ chainOver2_tilt t R L m E := by
  have h1t : 0 ≤ 1 - t := by grind
  induction m generalizing E with
  | zero =>
    unfold chainOver2_tilt; split
    · exact le_of_lt zero_lt_one
    · exact le_refl 0
  | succ m ih =>
    unfold chainOver2_tilt
    apply sumRangeR_nonneg; intro s1 _
    split
    · exact le_refl 0
    · apply mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg_spf h1t 2) (pow_nonneg_spf ht0 _)) (ofNat_nonneg _))
      apply sumRangeR_nonneg; intro s2 _
      split
      · exact le_refl 0
      · exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg_spf h1t 2) (pow_nonneg_spf ht0 _)) (ofNat_nonneg _)) (ih _)

theorem chainGood2_tilt_eq_zero_of_gt {t : EReal} {R L base m t0 E x : Nat} (hgt : L < E) :
    chainGood2_tilt t R L base m t0 E x = 0 := by
  induction m generalizing t0 E with
  | zero =>
    unfold chainGood2_tilt
    have hnot : ¬ (E ≤ L) := by omega
    exact ite_eq_right_of_eq_false _ _ (eq_false hnot)
  | succ m ih =>
    unfold chainGood2_tilt
    have hz : ∀ s1, s1 < R →
        (if s1 = 0 then (0 : EReal)
         else (1 - t) ^ 2 * t ^ (s1 - 1) * winCap (top3At (9 ^ t0 * base) E x) s1 *
           sumRangeR R (fun s2 => if s2 = 0 then 0 else (1 - t) ^ 2 * t ^ (s2 - 1) * ofNat s2 *
             chainGood2_tilt t R L base m (t0 + 2) (E + (s1 + 1) + (s2 + 1)) x)) = 0 := fun s1 _ => by
      split
      · rfl
      · have hz2 : ∀ s2, s2 < R →
            (if s2 = 0 then (0 : EReal)
             else (1 - t) ^ 2 * t ^ (s2 - 1) * ofNat s2 *
               chainGood2_tilt t R L base m (t0 + 2) (E + (s1 + 1) + (s2 + 1)) x) = 0 := fun s2 _ => by
          split
          · rfl
          · rw [ih (by omega), EReal.mul_zero]
        rw [sumRangeR_congr hz2, sumRangeR_zero_fn, EReal.mul_zero]
    rw [sumRangeR_congr hz, sumRangeR_zero_fn]

theorem chainGood2_tilt_le_one {t : EReal} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (R L base m t0 E x : Nat) : chainGood2_tilt t R L base m t0 E x ≤ 1 := by
  have h1t : 0 ≤ 1 - t := by grind
  induction m generalizing t0 E with
  | zero =>
    unfold chainGood2_tilt; split
    · exact le_refl 1
    · exact le_of_lt zero_lt_one
  | succ m ih =>
    unfold chainGood2_tilt
    have hwin_le : ∀ d s, winCap d s ≤ ofNat s := fun d s => by
      unfold winCap; split
      · subst_vars; split
        · rw [div_le_iff (ofNat_pos (by decide : 0 < 25)), ← ofNat_mul]; exact ofNat_le_iff.mpr (by decide)
        · exact le_refl _
      · exact le_refl _
    have hstep1 : sumRangeR R (fun s1 =>
          if s1 = 0 then 0
          else (1 - t) ^ 2 * t ^ (s1 - 1) * winCap (top3At (9 ^ t0 * base) E x) s1 *
            sumRangeR R (fun s2 =>
              if s2 = 0 then 0
              else (1 - t) ^ 2 * t ^ (s2 - 1) * ofNat s2 *
                chainGood2_tilt t R L base m (t0 + 2) (E + (s1 + 1) + (s2 + 1)) x)) ≤
        sumRangeR R (fun s1 => if s1 = 0 then 0 else (1 - t) ^ 2 * t ^ (s1 - 1) * ofNat s1) := by
      apply sumRangeR_le; intro s1 _
      split
      · exact le_refl 0
      · have hinner : sumRangeR R (fun s2 =>
              if s2 = 0 then 0
              else (1 - t) ^ 2 * t ^ (s2 - 1) * ofNat s2 *
                chainGood2_tilt t R L base m (t0 + 2) (E + (s1 + 1) + (s2 + 1)) x) ≤ 1 := by
          refine le_trans (sumRangeR_le fun s2 _ => ?_) (sumRangeR_pair_prob_tilt_le_one_eq0 ht0 ht1 R)
          split
          · exact le_refl 0
          · have h := mul_le_mul_of_nonneg_left (ih (t0 + 2) (E + (s1 + 1) + (s2 + 1)))
              (mul_nonneg (mul_nonneg (pow_nonneg_spf h1t 2) (pow_nonneg_spf ht0 (s2 - 1))) (ofNat_nonneg s2))
            rwa [EReal.mul_one] at h
        have h1 := mul_le_mul_of_nonneg_left hinner
          (mul_nonneg (mul_nonneg (pow_nonneg_spf h1t 2) (pow_nonneg_spf ht0 (s1 - 1))) (winCap_nonneg (top3At (9 ^ t0 * base) E x) s1))
        rw [EReal.mul_one] at h1
        exact le_trans h1 (mul_le_mul_of_nonneg_left (hwin_le _ _) (mul_nonneg (pow_nonneg_spf h1t 2) (pow_nonneg_spf ht0 (s1 - 1))))
    exact le_trans hstep1 (sumRangeR_pair_prob_tilt_le_one_eq0 ht0 ht1 R)

/-- **Tilted Induction 1 (`M_tilt_le_chain2_tilt`)**:
    Unrolls `2 * m` tilted pair steps of `M_tilt` into `(chainGood2_tilt + chainOver2_tilt) * B`! -/
theorem M_tilt_le_chain2_tilt {t B : EReal} {R L base r0 : Nat}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hr0_not3 : r0 % 3 ≠ 0) (hB : 0 ≤ B) :
    ∀ (m q1 t0 E τ : Nat),
      2 * m < q1 → 1 ≤ E →
      (base * 3 ^ (2 * (q1 + t0 + τ)) + r0) % 2 ^ L = 0 →
      r0 < 3 ^ (2 * (q1 - 2 * m)) →
      (∀ ξ', ξ' % 3 ≠ 0 → M_tilt t (q1 - 2 * m) R ξ' ≤ B) →
      M_tilt t q1 R ((inv2Pow3 (2 * q1 - 1)) ^ E * r0) ≤
        (chainGood2_tilt t R L base m t0 E (9 ^ τ % 2 ^ L) + chainOver2_tilt t R L m E) * B := by
  have h1t : 0 ≤ 1 - t := by grind
  intro m; induction m with
  | zero =>
    intro q1 t0 E τ _ _ _ _ hIH
    rw [Nat.mul_zero, Nat.sub_zero] at hIH
    unfold chainGood2_tilt chainOver2_tilt
    by_cases hEL : E ≤ L
    · have hnot : ¬ (L < E) := by omega
      simp only [hEL, hnot, ↓reduceIte, EReal.add_zero, EReal.one_mul]
      exact hIH _ (pow_inv2Pow3_mul_not_dvd3 hr0_not3)
    · have hgt : L < E := by omega
      simp only [hEL, hgt, ↓reduceIte, EReal.zero_add, EReal.one_mul]
      exact hIH _ (pow_inv2Pow3_mul_not_dvd3 hr0_not3)
  | succ m ih =>
    intro q1 t0 E τ hqm hE1 hcong hr0_lt hIH
    let c1 := inv2Pow3 (2 * q1 - 1)
    let c2 := inv2Pow3 (2 * (q1 - 1) - 1)
    let c3 := inv2Pow3 (2 * (q1 - 2) - 1)
    have hq1_eq : q1 - 1 + 1 = q1 := by omega
    have hq2_eq : q1 - 2 + 1 = q1 - 1 := by omega
    have hc1_c2 : c1 % 3 ^ (2 * (q1 - 1)) = c2 := by
      have h := inv2Pow3_mod_smaller (show 2 * (q1 - 1) - 1 ≤ 2 * q1 - 1 by omega)
      simpa [show 2 * (q1 - 1) - 1 + 1 = 2 * (q1 - 1) by omega] using h
    have hc2_c3 : c2 % 3 ^ (2 * (q1 - 2)) = c3 := by
      have h := inv2Pow3_mod_smaller (show 2 * (q1 - 2) - 1 ≤ 2 * (q1 - 1) - 1 by omega)
      simpa [show 2 * (q1 - 2) - 1 + 1 = 2 * (q1 - 2) by omega] using h
    have hpow_mod : ∀ (a b M e : Nat), a % M = b % M → (a ^ e) % M = (b ^ e) % M := fun a b M e hab => by
      induction e with
      | zero => rfl
      | succ e ihe => rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, ihe, hab, ← Nat.mul_mod]
    have hstep1 := M_tilt_step_le_eq0 ht0 ht1 (q1 - 1) R (c1 ^ E * r0)
    rw [hq1_eq, show 2 * (q1 - 1) + 2 = 2 * q1 by omega, show 2 * (q1 - 1) + 1 = 2 * q1 - 1 by omega] at hstep1
    refine le_trans hstep1 ?_
    unfold chainGood2_tilt chainOver2_tilt
    rw [EReal.add_mul, ← sumRangeR_mul_right_spf, ← sumRangeR_mul_right_spf, ← sumRangeR_add]
    apply sumRangeR_le; intro s1 _
    by_cases hs1 : s1 = 0
    · subst hs1; simp only [↓reduceIte, EReal.zero_mul, EReal.add_zero]; exact le_refl 0
    · simp only [hs1, ↓reduceIte]
      have hM1_eq : M_tilt t (q1 - 1) R (c1 ^ (s1 + 1) * (c1 ^ E * r0)) =
          M_tilt t (q1 - 1) R (c2 ^ (E + (s1 + 1)) * r0) := by
        rw [← M_tilt_mod, ← M_tilt_mod (ξ := c2 ^ (E + (s1 + 1)) * r0)]
        congr 1
        rw [← Nat.mul_assoc, ← Nat.pow_add, show s1 + 1 + E = E + (s1 + 1) by omega,
            Nat.mul_mod, hpow_mod c1 c2 (3 ^ (2 * (q1 - 1))) _ (by rw [← hc1_c2, Nat.mod_mod]),
            ← Nat.mul_mod]
      rw [hM1_eq]
      have hstep2 := M_tilt_step_le_eq0 ht0 ht1 (q1 - 2) R (c2 ^ (E + (s1 + 1)) * r0)
      rw [hq2_eq, show 2 * (q1 - 2) + 2 = 2 * (q1 - 1) by omega, show 2 * (q1 - 2) + 1 = 2 * (q1 - 1) - 1 by omega] at hstep2
      have hM1_le : M_tilt t (q1 - 1) R (c2 ^ (E + (s1 + 1)) * r0) ≤
          sumRangeR R (fun s2 =>
            if s2 = 0 then 0
            else (1 - t) ^ 2 * t ^ (s2 - 1) * pairCap (2 * (q1 - 1)) s2 (c2 ^ (E + (s1 + 1)) * r0) *
              ((chainGood2_tilt t R L base m (t0 + 2) (E + (s1 + 1) + (s2 + 1)) (9 ^ τ % 2 ^ L) +
                chainOver2_tilt t R L m (E + (s1 + 1) + (s2 + 1))) * B)) := by
        refine le_trans hstep2 (sumRangeR_le fun s2 _ => ?_)
        split
        · exact le_refl 0
        · apply mul_le_mul_of_nonneg_left _
            (mul_nonneg (mul_nonneg (pow_nonneg_spf h1t 2) (pow_nonneg_spf ht0 _)) (pairCap_nonneg _ _ _))
          have hM2_eq : M_tilt t (q1 - 2) R (c2 ^ (s2 + 1) * (c2 ^ (E + (s1 + 1)) * r0)) =
              M_tilt t (q1 - 2) R (c3 ^ (E + (s1 + 1) + (s2 + 1)) * r0) := by
            rw [← M_tilt_mod, ← M_tilt_mod (ξ := c3 ^ (E + (s1 + 1) + (s2 + 1)) * r0)]
            congr 1
            rw [← Nat.mul_assoc, ← Nat.pow_add, show s2 + 1 + (E + (s1 + 1)) = E + (s1 + 1) + (s2 + 1) by omega,
                Nat.mul_mod, hpow_mod c2 c3 (3 ^ (2 * (q1 - 2))) _ (by rw [← hc2_c3, Nat.mod_mod]),
                ← Nat.mul_mod]
          rw [hM2_eq]
          have hsub_eq : q1 - 2 - 2 * m = q1 - 2 * (m + 1) := by omega
          have hcong2 : (base * 3 ^ (2 * (q1 - 2 + (t0 + 2) + τ)) + r0) % 2 ^ L = 0 := by
            simpa [show q1 - 2 + (t0 + 2) + τ = q1 + t0 + τ by omega] using hcong
          exact ih (q1 - 2) (t0 + 2) (E + (s1 + 1) + (s2 + 1)) τ (by omega) (by omega) hcong2
            (by rwa [hsub_eq]) (by rwa [hsub_eq])
      refine le_trans (mul_le_mul_of_nonneg_left hM1_le
        (mul_nonneg (mul_nonneg (pow_nonneg_spf h1t 2) (pow_nonneg_spf ht0 _)) (pairCap_nonneg _ _ _))) ?_
      have hdist : (1 - t) ^ 2 * t ^ (s1 - 1) * pairCap (2 * q1) s1 (c1 ^ E * r0) *
            sumRangeR R (fun s2 =>
              if s2 = 0 then 0
              else (1 - t) ^ 2 * t ^ (s2 - 1) * pairCap (2 * (q1 - 1)) s2 (c2 ^ (E + (s1 + 1)) * r0) *
                ((chainGood2_tilt t R L base m (t0 + 2) (E + (s1 + 1) + (s2 + 1)) (9 ^ τ % 2 ^ L) +
                  chainOver2_tilt t R L m (E + (s1 + 1) + (s2 + 1))) * B)) =
          (1 - t) ^ 2 * t ^ (s1 - 1) * pairCap (2 * q1) s1 (c1 ^ E * r0) *
            sumRangeR R (fun s2 =>
              if s2 = 0 then 0
              else (1 - t) ^ 2 * t ^ (s2 - 1) * pairCap (2 * (q1 - 1)) s2 (c2 ^ (E + (s1 + 1)) * r0) *
                chainGood2_tilt t R L base m (t0 + 2) (E + (s1 + 1) + (s2 + 1)) (9 ^ τ % 2 ^ L)) * B +
          (1 - t) ^ 2 * t ^ (s1 - 1) * pairCap (2 * q1) s1 (c1 ^ E * r0) *
            sumRangeR R (fun s2 =>
              if s2 = 0 then 0
              else (1 - t) ^ 2 * t ^ (s2 - 1) * pairCap (2 * (q1 - 1)) s2 (c2 ^ (E + (s1 + 1)) * r0) *
                chainOver2_tilt t R L m (E + (s1 + 1) + (s2 + 1))) * B := by
        have hinner : sumRangeR R (fun s2 =>
              if s2 = 0 then 0
              else (1 - t) ^ 2 * t ^ (s2 - 1) * pairCap (2 * (q1 - 1)) s2 (c2 ^ (E + (s1 + 1)) * r0) *
                ((chainGood2_tilt t R L base m (t0 + 2) (E + (s1 + 1) + (s2 + 1)) (9 ^ τ % 2 ^ L) +
                  chainOver2_tilt t R L m (E + (s1 + 1) + (s2 + 1))) * B)) =
            (sumRangeR R (fun s2 =>
              if s2 = 0 then 0
              else (1 - t) ^ 2 * t ^ (s2 - 1) * pairCap (2 * (q1 - 1)) s2 (c2 ^ (E + (s1 + 1)) * r0) *
                chainGood2_tilt t R L base m (t0 + 2) (E + (s1 + 1) + (s2 + 1)) (9 ^ τ % 2 ^ L)) +
             sumRangeR R (fun s2 =>
              if s2 = 0 then 0
              else (1 - t) ^ 2 * t ^ (s2 - 1) * pairCap (2 * (q1 - 1)) s2 (c2 ^ (E + (s1 + 1)) * r0) *
                chainOver2_tilt t R L m (E + (s1 + 1) + (s2 + 1)))) * B := by
          rw [← sumRangeR_add, ← sumRangeR_mul_right_spf]
          apply sumRangeR_congr; intro s2 _
          split
          · rw [EReal.add_zero, EReal.zero_mul]
          · grind
        rw [hinner]; grind
      rw [hdist]
      apply EReal.add_le_add
      · apply mul_le_mul_of_nonneg_right _ hB
        by_cases hEL : E + 2 ≤ L
        · have hcap1 : pairCap (2 * q1) s1 (c1 ^ E * r0) ≤ winCap (top3At (9 ^ t0 * base) E (9 ^ τ % 2 ^ L)) s1 := by
            unfold winCap
            by_cases hs12 : s1 = 2
            · subst hs12; simp only [↓reduceIte]
              split
              · rename_i htop
                have hr0_lt1 : r0 < 3 ^ (2 * q1) :=
                  Nat.lt_of_lt_of_le hr0_lt (Nat.pow_le_pow_right (by decide : 1 ≤ 3) (by omega))
                have h5d := top3_good_imp_five_modDist (q1 := q1) (t0 := t0) (τ := τ) (E := E) (L := L)
                  (base := base) (r0 := r0) (by omega) hE1 hEL hcong hr0_lt1 htop.1 htop.2
                have hrew_mod : modDist (3 ^ (2 * q1)) (c1 ^ 2 * (c1 ^ E * r0)) =
                    modDist (3 ^ (2 * q1)) (c1 ^ (E + 2) * r0) := by
                  rw [← Nat.mul_assoc, ← Nat.pow_add, show 2 + E = E + 2 by omega]
                unfold pairCap
                simp only [show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte]
                have h5d' : 5 * modDist (3 ^ (2 * q1)) (inv2Pow3 (2 * q1 - 1) ^ 2 * (c1 ^ E * r0)) ≥ 3 ^ (2 * q1) := by
                  change 5 * modDist (3 ^ (2 * q1)) (c1 ^ 2 * (c1 ^ E * r0)) ≥ 3 ^ (2 * q1)
                  rw [hrew_mod]; exact h5d
                simp only [h5d', ↓reduceIte]; exact le_refl _
              · exact pairCap_le_ofNat (2 * q1) 2 (c1 ^ E * r0)
            · simp only [hs12, ↓reduceIte]; exact pairCap_le_ofNat (2 * q1) s1 (c1 ^ E * r0)
          exact mul_le_mul
            (mul_le_mul_of_nonneg_left hcap1 (mul_nonneg (pow_nonneg_spf h1t 2) (pow_nonneg_spf ht0 _)))
            (sumRangeR_le fun s2 _ => by
              split
              · exact le_refl 0
              · exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (pairCap_le_ofNat _ _ _) (mul_nonneg (pow_nonneg_spf h1t 2) (pow_nonneg_spf ht0 _)))
                  (chainGood2_tilt_nonneg ht0 ht1 _ _ _ _ _ _ _))
            (sumRangeR_nonneg fun s2 _ => by
              split
              · exact le_refl 0
              · exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg_spf h1t 2) (pow_nonneg_spf ht0 _)) (pairCap_nonneg _ _ _))
                  (chainGood2_tilt_nonneg ht0 ht1 _ _ _ _ _ _ _))
            (mul_nonneg (mul_nonneg (pow_nonneg_spf h1t 2) (pow_nonneg_spf ht0 _)) (winCap_nonneg _ _))
        · have hz : ∀ s2, s2 < R →
              (if s2 = 0 then (0 : EReal)
               else (1 - t) ^ 2 * t ^ (s2 - 1) * pairCap (2 * (q1 - 1)) s2 (c2 ^ (E + (s1 + 1)) * r0) *
                 chainGood2_tilt t R L base m (t0 + 2) (E + (s1 + 1) + (s2 + 1)) (9 ^ τ % 2 ^ L)) = 0 := fun s2 _ => by
            split
            · rfl
            · rw [chainGood2_tilt_eq_zero_of_gt (by omega), EReal.mul_zero]
          rw [sumRangeR_congr hz, sumRangeR_zero_fn, EReal.mul_zero]
          exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg_spf h1t 2) (pow_nonneg_spf ht0 _)) (winCap_nonneg _ _))
            (sumRangeR_nonneg fun s2 _ => by
              split
              · exact le_refl 0
              · exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg_spf h1t 2) (pow_nonneg_spf ht0 _)) (ofNat_nonneg _))
                  (chainGood2_tilt_nonneg ht0 ht1 _ _ _ _ _ _ _))
      · apply mul_le_mul_of_nonneg_right _ hB
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left (pairCap_le_ofNat _ _ _) (mul_nonneg (pow_nonneg_spf h1t 2) (pow_nonneg_spf ht0 _)))
          (sumRangeR_le fun s2 _ => by
            split
            · exact le_refl 0
            · exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (pairCap_le_ofNat _ _ _) (mul_nonneg (pow_nonneg_spf h1t 2) (pow_nonneg_spf ht0 _)))
                (chainOver2_tilt_nonneg ht0 ht1 _ _ _ _))
          (sumRangeR_nonneg fun s2 _ => by
            split
            · exact le_refl 0
            · exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg_spf h1t 2) (pow_nonneg_spf ht0 _)) (pairCap_nonneg _ _ _))
                (chainOver2_tilt_nonneg ht0 ht1 _ _ _ _))
          (mul_nonneg (mul_nonneg (pow_nonneg_spf h1t 2) (pow_nonneg_spf ht0 _)) (ofNat_nonneg _))

/-- **Universal Tilted Pair MGF Bound (`sumRangeR_pair_mgf_tilt_le_nine`)**:
    For ANY `K ≥ 2`, `0 ≤ t`, `1/K ≤ 1 - t`, letting `z := 1 + 1 / ofNat (2 * K)`:
      `∑_{s < R} (if s = 0 then 0 else (1 - t)^2 * t^(s - 1) * ofNat s * z^(s + 1)) ≤ 9`! -/
theorem sumRangeR_pair_mgf_tilt_le_nine {K : Nat} {t : EReal}
    (hK : 2 ≤ K) (ht0 : 0 ≤ t) (hp_lo : 1 / ofNat K ≤ 1 - t) (R : Nat) :
    let z := (1 : EReal) + 1 / ofNat (2 * K)
    sumRangeR R (fun s => if s = 0 then 0 else (1 - t) ^ 2 * t ^ (s - 1) * ofNat s * z ^ (s + 1)) ≤ 9 := by
  intro z
  have h1t_nn : 0 ≤ 1 - t := le_trans (div_nonneg (le_of_lt zero_lt_one) (ofNat_nonneg K)) hp_lo
  have hz_nn : 0 ≤ z := by
    dsimp only [z]; have := div_nonneg (le_of_lt zero_lt_one) (ofNat_nonneg (2 * K)); grind
  let g : Nat → EReal := fun j => (1 - t) * t ^ j * z ^ (j + 1)
  have hg_nn : ∀ j, 0 ≤ g j := fun j =>
    mul_nonneg (mul_nonneg h1t_nn (pow_nonneg_spf ht0 j)) (pow_nonneg_spf hz_nn (j + 1))
  -- Exact convolution upper bound: LHS ≤ `(sumRangeR R g) * (sumRangeR R g)`!
  have hconv : sumRangeR R (fun s => if s = 0 then 0 else (1 - t) ^ 2 * t ^ (s - 1) * ofNat s * z ^ (s + 1)) ≤
      sumRangeR R g * sumRangeR R g := by
    have hprod_eq : sumRangeR R g * sumRangeR R g =
        sumRangeR R (fun a1 => sumRangeR R (fun a2 => g a1 * g a2)) := by
      rw [← sumRangeR_mul_right_spf]
      apply sumRangeR_congr; intro a1 _
      rw [sumRangeR_mul_left]
    rw [hprod_eq]
    -- Every `1 ≤ s < R` equals `∑_{a1 < s} g a1 * g (s - 1 - a1)`!
    have hterm : ∀ s, s < R →
        (if s = 0 then (0 : EReal) else (1 - t) ^ 2 * t ^ (s - 1) * ofNat s * z ^ (s + 1)) =
        sumRangeR R (fun a1 => sumRangeR R (fun a2 => if a1 + a2 + 1 = s then g a1 * g a2 else 0)) := fun s hs => by
      by_cases hs0 : s = 0
      · subst hs0; simp only [↓reduceIte]; symm
        have hz1 : ∀ a1, a1 < R → sumRangeR R (fun a2 => if a1 + a2 + 1 = 0 then g a1 * g a2 else 0) = 0 := fun a1 _ => by
          have hz2 : ∀ a2, a2 < R → (if a1 + a2 + 1 = 0 then g a1 * g a2 else 0) = 0 := fun a2 _ => by
            have hne : a1 + a2 + 1 ≠ 0 := by omega
            simp only [hne, ↓reduceIte]
          rw [sumRangeR_congr hz2, sumRangeR_zero_fn]
        rw [sumRangeR_congr hz1, sumRangeR_zero_fn]
      · simp only [hs0, ↓reduceIte]
        have hsp : R = s + (R - s) := by omega
        conv => rhs; arg 1; rw [hsp]
        rw [sumRangeR_append_spf]
        have htail : sumRangeR (R - s) (fun i =>
              sumRangeR R (fun a2 => if s + i + a2 + 1 = s then g (s + i) * g a2 else 0)) = 0 := by
          have hz1 : ∀ i, i < R - s →
              sumRangeR R (fun a2 => if s + i + a2 + 1 = s then g (s + i) * g a2 else 0) = 0 := fun i _ => by
            have hz2 : ∀ a2, a2 < R → (if s + i + a2 + 1 = s then g (s + i) * g a2 else 0) = 0 := fun a2 _ => by
              have hne : s + i + a2 + 1 ≠ s := by omega
              simp only [hne, ↓reduceIte]
            rw [sumRangeR_congr hz2, sumRangeR_zero_fn]
          rw [sumRangeR_congr hz1, sumRangeR_zero_fn]
        rw [htail, EReal.add_zero]
        have hbody : sumRangeR s (fun a1 =>
              sumRangeR R (fun a2 => if a1 + a2 + 1 = s then g a1 * g a2 else 0)) =
            sumRangeR s (fun _ => (1 - t) ^ 2 * t ^ (s - 1) * z ^ (s + 1)) := by
          apply sumRangeR_congr; intro a1 ha1
          let a0 := s - 1 - a1
          have ha0_lt : a0 < R := by dsimp only [a0]; omega
          have hsp2 : R = a0 + (1 + (R - a0 - 1)) := by omega
          conv => lhs; arg 1; rw [hsp2]
          conv => lhs; rw [sumRangeR_append_spf]; rhs; rw [sumRangeR_append_spf]; lhs; rw [sumRangeR_succ, sumRangeR_zero, EReal.zero_add]
          have hzA : sumRangeR a0 (fun a2 => if a1 + a2 + 1 = s then g a1 * g a2 else 0) = 0 := by
            have hz : ∀ a2, a2 < a0 → (if a1 + a2 + 1 = s then g a1 * g a2 else 0) = 0 := fun a2 ha2 => by
              have hne : a1 + a2 + 1 ≠ s := by dsimp only [a0] at ha2; omega
              exact ite_eq_right_of_eq_false _ _ (eq_false hne)
            rw [sumRangeR_congr hz, sumRangeR_zero_fn]
          have hzB : sumRangeR (R - a0 - 1) (fun i => if a1 + (a0 + (1 + i)) + 1 = s then g a1 * g (a0 + (1 + i)) else 0) = 0 := by
            have hz : ∀ i, i < R - a0 - 1 → (if a1 + (a0 + (1 + i)) + 1 = s then g a1 * g (a0 + (1 + i)) else 0) = 0 := fun i _ => by
              have hne : a1 + (a0 + (1 + i)) + 1 ≠ s := by dsimp only [a0]; omega
              exact ite_eq_right_of_eq_false _ _ (eq_false hne)
            rw [sumRangeR_congr hz, sumRangeR_zero_fn]
          rw [hzA, hzB, EReal.zero_add, EReal.add_zero]
          simp only [Nat.add_zero]
          have heq : a1 + a0 + 1 = s := by dsimp only [a0]; omega
          rw [ite_eq_left_of_eq_true _ _ (eq_true heq)]
          dsimp only [g]
          have hsq : (1 - t) ^ 2 = (1 - t) * (1 - t) := by change (1 * (1 - t)) * (1 - t) = _; rw [EReal.one_mul]
          have htpow : t ^ a1 * t ^ a0 = t ^ (s - 1) := by rw [← pow_add_spf]; congr 1; omega
          have hzpow : z ^ (a1 + 1) * z ^ (a0 + 1) = z ^ (s + 1) := by rw [← pow_add_spf]; congr 1; omega
          rw [hsq, ← htpow, ← hzpow]; grind
        rw [hbody, sumRangeR_const]; grind
    rw [sumRangeR_congr hterm, sumRangeR_swap_spf]
    apply sumRangeR_le; intro a1 _
    rw [sumRangeR_swap_spf]
    apply sumRangeR_le; intro a2 _
    by_cases hlt : a1 + a2 + 1 < R
    · let s0 := a1 + a2 + 1
      have hsp : R = s0 + (1 + (R - s0 - 1)) := by omega
      conv => lhs; arg 1; rw [hsp]
      conv => lhs; rw [sumRangeR_append_spf]; rhs; rw [sumRangeR_append_spf]; lhs; rw [sumRangeR_succ, sumRangeR_zero, EReal.zero_add]
      have hz1 : sumRangeR s0 (fun s => if a1 + a2 + 1 = s then g a1 * g a2 else 0) = 0 := by
        have hz : ∀ s, s < s0 → (if a1 + a2 + 1 = s then g a1 * g a2 else 0) = 0 := fun s hs => by
          have hne : a1 + a2 + 1 ≠ s := by dsimp only [s0] at hs; omega
          exact ite_eq_right_of_eq_false _ _ (eq_false hne)
        rw [sumRangeR_congr hz, sumRangeR_zero_fn]
      have hz2 : sumRangeR (R - s0 - 1) (fun i => if a1 + a2 + 1 = s0 + (1 + i) then g a1 * g a2 else 0) = 0 := by
        have hz : ∀ i, i < R - s0 - 1 → (if a1 + a2 + 1 = s0 + (1 + i) then g a1 * g a2 else 0) = 0 := fun i _ => by
          have hne : a1 + a2 + 1 ≠ s0 + (1 + i) := by dsimp only [s0]; omega
          exact ite_eq_right_of_eq_false _ _ (eq_false hne)
        rw [sumRangeR_congr hz, sumRangeR_zero_fn]
      rw [hz1, hz2, EReal.zero_add, EReal.add_zero]
      simp only [Nat.add_zero]
      have heq : a1 + a2 + 1 = s0 := rfl
      rw [ite_eq_left_of_eq_true _ _ (eq_true heq)]; exact le_refl _
    · have hz : ∀ s, s < R → (if a1 + a2 + 1 = s then g a1 * g a2 else 0) = 0 := fun s hs => by
        have hne : a1 + a2 + 1 ≠ s := by omega
        simp only [hne, ↓reduceIte]
      rw [sumRangeR_congr hz, sumRangeR_zero_fn]
      exact mul_nonneg (hg_nn a1) (hg_nn a2)
  refine le_trans hconv ?_
  have hg3 : sumRangeR R g ≤ 3 := geom_tilt_mgf_le_three hK ht0 hp_lo R
  have hg_sum_nn : 0 ≤ sumRangeR R g := sumRangeR_nonneg fun j _ => hg_nn j
  have hprod := mul_le_mul hg3 hg3 hg_sum_nn (ofNat_nonneg 3)
  have h9 : (3 : EReal) * 3 = 9 := by change ofNat 3 * ofNat 3 = ofNat 9; rw [← ofNat_mul]
  rwa [h9] at hprod

/-- **Tilted Induction 2 (`chainOver2_tilt_le`)**:
    For ANY `K ≥ 2`, `0 ≤ t`, `1/K ≤ 1 - t`, letting `z := 1 + 1 / ofNat (2 * K)`:
      `chainOver2_tilt t R L m E ≤ z ^ E * (ofNat 81) ^ m * (inv z) ^ (L + 1)`! -/
theorem chainOver2_tilt_le {K : Nat} {t : EReal}
    (hK : 2 ≤ K) (ht0 : 0 ≤ t) (hp_lo : 1 / ofNat K ≤ 1 - t) (R L m E : Nat) :
    let z := (1 : EReal) + 1 / ofNat (2 * K)
    chainOver2_tilt t R L m E ≤ z ^ E * (ofNat 81) ^ m * (inv z) ^ (L + 1) := by
  intro z
  have h1t : 0 ≤ 1 - t := le_trans (div_nonneg (le_of_lt zero_lt_one) (ofNat_nonneg K)) hp_lo
  have hz_ge1 : (1 : EReal) ≤ z := by
    dsimp only [z]; have := div_nonneg (le_of_lt zero_lt_one) (ofNat_nonneg (2 * K)); grind
  have hz_pos : 0 < z := lt_of_lt_of_le zero_lt_one hz_ge1
  have hz_nn : 0 ≤ z := le_of_lt hz_pos
  have hinv_nn : 0 ≤ inv z := le_of_lt (inv_pos hz_pos)
  have hrec : z * inv z = 1 := mul_inv_cancel (ne_of_lt hz_pos).symm
  induction m generalizing E with
  | zero =>
    unfold chainOver2_tilt
    change (if L < E then (1 : EReal) else 0) ≤ z ^ E * 1 * (inv z) ^ (L + 1)
    rw [EReal.mul_one]
    split
    · rename_i hlt
      have hsp : z ^ E = z ^ (L + 1) * z ^ (E - (L + 1)) := by rw [← pow_add_spf]; congr 1; omega
      rw [hsp]
      have h1 : z ^ (L + 1) * z ^ (E - (L + 1)) * (inv z) ^ (L + 1) =
          (z * inv z) ^ (L + 1) * z ^ (E - (L + 1)) := by rw [mul_pow_spf]; grind
      rw [h1, hrec, one_pow_spf, EReal.one_mul]
      conv => lhs; rw [← one_pow_spf (E - (L + 1))]
      exact pow_mono_spf (le_of_lt zero_lt_one) hz_ge1 _
    · exact mul_nonneg (pow_nonneg_spf hz_nn E) (pow_nonneg_spf hinv_nn (L + 1))
  | succ m ih =>
    unfold chainOver2_tilt
    have hstep1 : sumRangeR R (fun s1 =>
          if s1 = 0 then 0
          else (1 - t) ^ 2 * t ^ (s1 - 1) * ofNat s1 *
            sumRangeR R (fun s2 =>
              if s2 = 0 then 0
              else (1 - t) ^ 2 * t ^ (s2 - 1) * ofNat s2 *
                chainOver2_tilt t R L m (E + (s1 + 1) + (s2 + 1)))) ≤
        sumRangeR R (fun s1 =>
          if s1 = 0 then 0
          else (1 - t) ^ 2 * t ^ (s1 - 1) * ofNat s1 *
            (z ^ (E + (s1 + 1)) * ofNat 9 * (ofNat 81) ^ m * (inv z) ^ (L + 1))) := by
      apply sumRangeR_le; intro s1 _
      split
      · exact le_refl 0
      · apply mul_le_mul_of_nonneg_left _
          (mul_nonneg (mul_nonneg (pow_nonneg_spf h1t 2) (pow_nonneg_spf ht0 _)) (ofNat_nonneg _))
        have hinner : sumRangeR R (fun s2 =>
              if s2 = 0 then 0
              else (1 - t) ^ 2 * t ^ (s2 - 1) * ofNat s2 *
                chainOver2_tilt t R L m (E + (s1 + 1) + (s2 + 1))) ≤
            sumRangeR R (fun s2 =>
              if s2 = 0 then 0 else (1 - t) ^ 2 * t ^ (s2 - 1) * ofNat s2 * z ^ (s2 + 1)) *
              (z ^ (E + (s1 + 1)) * (ofNat 81) ^ m * (inv z) ^ (L + 1)) := by
          rw [← sumRangeR_mul_right_spf]
          apply sumRangeR_le; intro s2 _
          split
          · rw [EReal.zero_mul]; exact le_refl 0
          · have h := mul_le_mul_of_nonneg_left (ih (E + (s1 + 1) + (s2 + 1)))
              (mul_nonneg (mul_nonneg (pow_nonneg_spf h1t 2) (pow_nonneg_spf ht0 (s2 - 1))) (ofNat_nonneg s2))
            rw [pow_add_spf] at h; grind
        refine le_trans hinner ?_
        have hm := mul_le_mul_of_nonneg_right (sumRangeR_pair_mgf_tilt_le_nine hK ht0 hp_lo R)
          (mul_nonneg (mul_nonneg (pow_nonneg_spf hz_nn (E + (s1 + 1))) (pow_nonneg_spf (ofNat_nonneg 81) m)) (pow_nonneg_spf hinv_nn (L + 1)))
        have h9e : (9 : EReal) = ofNat 9 := rfl
        rw [h9e] at hm; grind
    refine le_trans hstep1 ?_
    have houter : sumRangeR R (fun s1 =>
          if s1 = 0 then 0
          else (1 - t) ^ 2 * t ^ (s1 - 1) * ofNat s1 *
            (z ^ (E + (s1 + 1)) * ofNat 9 * (ofNat 81) ^ m * (inv z) ^ (L + 1))) =
        sumRangeR R (fun s1 =>
          if s1 = 0 then 0 else (1 - t) ^ 2 * t ^ (s1 - 1) * ofNat s1 * z ^ (s1 + 1)) *
          (z ^ E * ofNat 9 * (ofNat 81) ^ m * (inv z) ^ (L + 1)) := by
      rw [← sumRangeR_mul_right_spf]
      apply sumRangeR_congr; intro s1 _
      split
      · rw [EReal.zero_mul]
      · rw [pow_add_spf]; grind
    rw [houter]
    have hm := mul_le_mul_of_nonneg_right (sumRangeR_pair_mgf_tilt_le_nine hK ht0 hp_lo R)
      (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg_spf hz_nn E) (ofNat_nonneg 9)) (pow_nonneg_spf (ofNat_nonneg 81) m))
        (pow_nonneg_spf hinv_nn (L + 1)))
    have h81 : ofNat 9 * ofNat 9 = (ofNat 81 : EReal) := by rw [← ofNat_mul]
    have h9e : (9 : EReal) = ofNat 9 := rfl
    have hpow : (ofNat 81 : EReal) ^ (m + 1) = (ofNat 81) ^ m * ofNat 81 := rfl
    rw [h9e] at hm; rw [hpow, ← h81]; grind

/-- **Exact Single-Step Averaged Tilted Window Contraction (`sumRangeR_winCap_avg_tilt_le`)**:
    For ANY `K ≥ 2`, `1/K ≤ t`, `1/K ≤ 1 - t`, and ANY `R`:
      `∑_{s1 < R} (if s1 = 0 then 0 else (1 - t)^2 * t^(s1 - 1) * ((1/8) * ∑_{d < 8} winCap d s1))`
      `  ≤ 1 - 1 / ofNat (50 * K ^ 3)`! -/
theorem sumRangeR_winCap_avg_tilt_le {K : Nat} {t : EReal}
    (hK : 2 ≤ K) (ht_lo : 1 / ofNat K ≤ t) (hp_lo : 1 / ofNat K ≤ 1 - t) (R : Nat) :
    sumRangeR R (fun s1 =>
      if s1 = 0 then 0 else (1 - t) ^ 2 * t ^ (s1 - 1) * ((1 / ofNat 8) * sumRangeR 8 (fun d => winCap d s1))) ≤
      1 - 1 / ofNat (50 * K ^ 3) := by
  have hKpos : (0 : EReal) < ofNat K := ofNat_pos (by omega)
  have h1K_pos : (0 : EReal) < 1 / ofNat K := div_pos zero_lt_one hKpos
  have ht0 : 0 ≤ t := le_trans (le_of_lt h1K_pos) ht_lo
  have h1t_pos : 0 < 1 - t := lt_of_lt_of_le h1K_pos hp_lo
  have ht1 : t < 1 := by grind
  have h1 : ∀ s1, s1 < R →
      (if s1 = 0 then (0 : EReal)
       else (1 - t) ^ 2 * t ^ (s1 - 1) * ((1 / ofNat 8) * sumRangeR 8 (fun d => winCap d s1))) =
      (if s1 = 0 then 0 else (1 - t) ^ 2 * t ^ (s1 - 1) * (if s1 = 2 then ofNat 99 / ofNat 50 else ofNat s1)) := fun s1 _ => by
    by_cases hs0 : s1 = 0
    · subst hs0; simp only [↓reduceIte]
    · simp only [hs0, ↓reduceIte, winCap_avg8]
      congr 1
      by_cases hs2 : s1 = 2
      · subst hs2; simp only [↓reduceIte]
        have hc8 := mul_inv_cancel (ne_of_lt (ofNat_pos (by decide : 0 < 8))).symm
        have hc25 := mul_inv_cancel (ne_of_lt (ofNat_pos (by decide : 0 < 25))).symm
        have hc50 := mul_inv_cancel (ne_of_lt (ofNat_pos (by decide : 0 < 50))).symm
        have h396 : (ofNat 396 : EReal) = ofNat 4 * ofNat 99 := by rw [← ofNat_mul]
        have h84 : (ofNat 8 : EReal) = ofNat 4 * ofNat 2 := by rw [← ofNat_mul]
        have h50 : (ofNat 50 : EReal) = ofNat 2 * ofNat 25 := by rw [← ofNat_mul]
        have hc4 := mul_inv_cancel (ne_of_lt (ofNat_pos (by decide : 0 < 4))).symm
        have hc2 := mul_inv_cancel (ne_of_lt (ofNat_pos (by decide : 0 < 2))).symm
        rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, h396, h84, h50, inv_mul_rev, inv_mul_rev]; grind
      · simp only [hs2, ↓reduceIte]
        have hc8 := mul_inv_cancel (ne_of_lt (ofNat_pos (by decide : 0 < 8))).symm
        rw [div_eq_mul_inv]; grind
  rw [sumRangeR_congr h1]
  have h99 : ofNat 99 / ofNat 50 = ofNat 2 - 1 / ofNat 50 := by
    have hc := mul_inv_cancel (ne_of_lt (ofNat_pos (by decide : 0 < 50))).symm
    have h100 : (ofNat 2 : EReal) * ofNat 50 = ofNat 99 + 1 := by rw [← ofNat_mul, ← ofNat_one, ← ofNat_add]
    rw [div_eq_mul_inv, div_eq_mul_inv]; grind
  have hmain : sumRangeR R (fun s1 =>
        if s1 = 0 then 0 else (1 - t) ^ 2 * t ^ (s1 - 1) * (if s1 = 2 then ofNat 99 / ofNat 50 else ofNat s1)) ≤
      1 - (1 - t) ^ 2 * t ^ (2 - 1) * (1 / ofNat 50) := by
    by_cases hR3 : 2 < R
    · have hle : sumRangeR R (fun s1 =>
            if s1 = 0 then 0 else (1 - t) ^ 2 * t ^ (s1 - 1) * (if s1 = 2 then ofNat 99 / ofNat 50 else ofNat s1)) +
          (1 - t) ^ 2 * t ^ (2 - 1) * (1 / ofNat 50) ≤
          sumRangeR R (fun s1 => if s1 = 0 then 0 else (1 - t) ^ 2 * t ^ (s1 - 1) * ofNat s1) := by
        have hterm : (1 - t) ^ 2 * t ^ (2 - 1) * (1 / ofNat 50) =
            sumRangeR R (fun s => if s = 2 then (1 - t) ^ 2 * t ^ (2 - 1) * (1 / ofNat 50) else 0) := by
          have hsp : R = 2 + (1 + (R - 3)) := by omega
          conv => rhs; arg 1; rw [hsp]
          conv => rhs; rw [sumRangeR_append_spf, sumRangeR_append_spf]
          conv => rhs; rhs; lhs; rw [sumRangeR_succ, sumRangeR_zero, EReal.zero_add]
          have hz1 : sumRangeR 2 (fun s => if s = 2 then (1 - t) ^ 2 * t ^ (2 - 1) * (1 / ofNat 50) else 0) = 0 := by
            have hz : ∀ s, s < 2 → (if s = 2 then (1 - t) ^ 2 * t ^ (2 - 1) * (1 / ofNat 50) else 0) = 0 := fun s hs => by
              have hne : s ≠ 2 := by omega
              exact ite_eq_right_of_eq_false _ _ (eq_false hne)
            rw [sumRangeR_congr hz, sumRangeR_zero_fn]
          have hz2 : sumRangeR (R - 3) (fun i => if 2 + (1 + i) = 2 then (1 - t) ^ 2 * t ^ (2 - 1) * (1 / ofNat 50) else 0) = 0 := by
            have hz : ∀ i, i < R - 3 → (if 2 + (1 + i) = 2 then (1 - t) ^ 2 * t ^ (2 - 1) * (1 / ofNat 50) else 0) = 0 := fun i _ => by
              have hne : 2 + (1 + i) ≠ 2 := by omega
              exact ite_eq_right_of_eq_false _ _ (eq_false hne)
            rw [sumRangeR_congr hz, sumRangeR_zero_fn]
          rw [hz1, hz2, EReal.zero_add, EReal.add_zero]; simp only [Nat.add_zero, ↓reduceIte]
        rw [hterm, ← sumRangeR_add]
        apply sumRangeR_le; intro s _
        by_cases hs0 : s = 0
        · subst hs0; simp only [show (0 : Nat) ≠ 2 by decide, ↓reduceIte, EReal.add_zero]; exact le_refl 0
        · by_cases hs2 : s = 2
          · subst hs2; simp only [show (2 : Nat) ≠ 0 by decide, ↓reduceIte, h99]; grind
          · simp only [hs0, hs2, ↓reduceIte, EReal.add_zero]; exact le_refl _
      have hprob := sumRangeR_pair_prob_tilt_le_one_eq0 ht0 ht1 R
      grind
    · have hle1 : sumRangeR R (fun s1 =>
            if s1 = 0 then 0 else (1 - t) ^ 2 * t ^ (s1 - 1) * (if s1 = 2 then ofNat 99 / ofNat 50 else ofNat s1)) ≤
          sumRangeR 2 (fun s1 => if s1 = 0 then 0 else (1 - t) ^ 2 * t ^ (s1 - 1) * ofNat s1) := by
        have hpt : sumRangeR R (fun s1 =>
              if s1 = 0 then 0 else (1 - t) ^ 2 * t ^ (s1 - 1) * (if s1 = 2 then ofNat 99 / ofNat 50 else ofNat s1)) ≤
            sumRangeR R (fun s1 => if s1 = 0 then 0 else (1 - t) ^ 2 * t ^ (s1 - 1) * ofNat s1) := by
          apply sumRangeR_le; intro s1 _
          by_cases hs0 : s1 = 0
          · subst hs0; simp only [↓reduceIte]; exact le_refl 0
          · by_cases hs2 : s1 = 2
            · subst hs2; simp only [show (2 : Nat) ≠ 0 by decide, ↓reduceIte, h99]
              have hnn : (0 : EReal) ≤ 1 / ofNat 50 := div_nonneg (le_of_lt zero_lt_one) (ofNat_nonneg 50)
              exact mul_le_mul_of_nonneg_left (by grind) (mul_nonneg (pow_nonneg_spf (le_of_lt h1t_pos) 2) (pow_nonneg_spf ht0 1))
            · simp only [hs0, hs2, ↓reduceIte]; exact le_refl _
        exact le_trans hpt (sumRangeR_mono_len_spf (by omega) fun s1 _ => by
          split
          · exact le_refl 0
          · exact mul_nonneg (mul_nonneg (pow_nonneg_spf (le_of_lt h1t_pos) 2) (pow_nonneg_spf ht0 _)) (ofNat_nonneg _))
      have hprob := sumRangeR_pair_prob_tilt_le_one_eq0 ht0 ht1 3
      rw [sumRangeR_succ] at hprob
      simp only [show (2 : Nat) ≠ 0 by decide, ↓reduceIte] at hprob
      have h50 : (1 : EReal) / ofNat 50 ≤ ofNat 2 := by
        rw [div_le_iff (ofNat_pos (by decide : 0 < 50)), ← ofNat_mul]; exact ofNat_le_iff.mpr (by decide)
      have hm := mul_le_mul_of_nonneg_left h50 (mul_nonneg (pow_nonneg_spf (le_of_lt h1t_pos) 2) (pow_nonneg_spf ht0 1))
      grind
  have hlb : 1 / ofNat (50 * K ^ 3) ≤ (1 - t) ^ 2 * t ^ (2 - 1) * (1 / ofNat 50) := by
    have h1K_nn : (0 : EReal) ≤ 1 / ofNat K := le_of_lt h1K_pos
    have hp2 := pow_mono_spf h1K_nn hp_lo 2
    have ht1' : 1 / ofNat K ≤ t ^ (2 - 1) := by change 1 / ofNat K ≤ 1 * t; rwa [EReal.one_mul]
    have hprod := mul_le_mul hp2 ht1' h1K_nn (pow_nonneg_spf (le_of_lt h1t_pos) 2)
    have h3 : ((1 : EReal) / ofNat K) ^ 2 * (1 / ofNat K) = 1 / ofNat (K ^ 3) := by
      rw [← inv_ofNat_pow_stf (by omega : 1 ≤ K) 3]; rfl
    rw [h3] at hprod
    have hm := mul_le_mul_of_nonneg_right hprod (div_nonneg (le_of_lt zero_lt_one) (ofNat_nonneg 50))
    rw [inv_ofNat_mul_stf (by decide : 1 ≤ 50) (Nat.pow_pos (by omega : 0 < K))]
    grind
  grind

/-- **Tilted Induction 3 — Martingale-Filtration Uniform Average (`chainGood2_tilt_avg_le`)**:
    For EVERY `K ≥ 2`, `1/K ≤ t`, `1/K ≤ 1 - t`, `R, L, base` (`base % 2 = 1`), `m, t0, E, r0` (`4 ≤ E`):
      `∑_{v < 2^(L + 1 - E)} chainGood2_tilt t R L base m t0 E (8 * (r0 + 2^(E - 4) * v) + 1)`
      `  ≤ 2^(L + 1 - E) * (1 - 1 / ofNat (50 * K ^ 3)) ^ m`! -/
theorem chainGood2_tilt_avg_le {K R L base : Nat} {t : EReal}
    (hK : 2 ≤ K) (ht_lo : 1 / ofNat K ≤ t) (hp_lo : 1 / ofNat K ≤ 1 - t)
    (hbase : base % 2 = 1) :
    ∀ (m t0 E r0 : Nat), 4 ≤ E →
      sumRangeR (2 ^ (L + 1 - E))
        (fun v => chainGood2_tilt t R L base m t0 E (8 * (r0 + 2 ^ (E - 4) * v) + 1)) ≤
        ofNat (2 ^ (L + 1 - E)) * (1 - 1 / ofNat (50 * K ^ 3)) ^ m := by
  have hKpos : (0 : EReal) < ofNat K := ofNat_pos (by omega)
  have h1K_pos : (0 : EReal) < 1 / ofNat K := div_pos zero_lt_one hKpos
  have ht0 : 0 ≤ t := le_trans (le_of_lt h1K_pos) ht_lo
  have h1t_pos : 0 < 1 - t := lt_of_lt_of_le h1K_pos hp_lo
  have ht1 : t < 1 := by grind
  have hW_pos : 1 ≤ 50 * K ^ 3 := Nat.mul_pos (by decide) (Nat.pow_pos (by omega))
  let ρ : EReal := 1 - 1 / ofNat (50 * K ^ 3)
  have hρ_nn : 0 ≤ ρ := by
    dsimp only [ρ]
    have h1 : 1 / ofNat (50 * K ^ 3) ≤ 1 := by
      rw [div_le_iff (ofNat_pos hW_pos), EReal.one_mul]; exact ofNat_le_iff.mpr hW_pos
    grind
  have hodd_a : ∀ t0, (9 ^ t0 * base) % 2 = 1 := fun t0 => by
    have h9 : ∀ k, (9 ^ k) % 2 = 1 := fun k => by
      induction k with | zero => decide | succ k ihk => rw [Nat.pow_succ, Nat.mul_mod, ihk]
    rw [Nat.mul_mod, h9 t0, hbase]
  intro m; induction m with
  | zero =>
    intro t0 E r0 _
    change _ ≤ ofNat (2 ^ (L + 1 - E)) * 1
    rw [EReal.mul_one]
    have h1 : sumRangeR (2 ^ (L + 1 - E))
        (fun v => chainGood2_tilt t R L base 0 t0 E (8 * (r0 + 2 ^ (E - 4) * v) + 1)) ≤
        sumRangeR (2 ^ (L + 1 - E)) (fun _ => 1) := by
      apply sumRangeR_le; intro v _
      unfold chainGood2_tilt; split
      · exact le_refl 1
      · exact le_of_lt zero_lt_one
    rwa [sumRangeR_const, EReal.mul_one] at h1
  | succ m ih =>
    intro t0 E r0 hE4
    unfold chainGood2_tilt
    rw [sumRangeR_swap_spf]
    have hstep1 : sumRangeR R (fun s1 =>
          sumRangeR (2 ^ (L + 1 - E)) (fun v =>
            if s1 = 0 then 0
            else (1 - t) ^ 2 * t ^ (s1 - 1) * winCap (top3At (9 ^ t0 * base) E (8 * (r0 + 2 ^ (E - 4) * v) + 1)) s1 *
              sumRangeR R (fun s2 =>
                if s2 = 0 then 0
                else (1 - t) ^ 2 * t ^ (s2 - 1) * ofNat s2 *
                  chainGood2_tilt t R L base m (t0 + 2) (E + (s1 + 1) + (s2 + 1)) (8 * (r0 + 2 ^ (E - 4) * v) + 1)))) ≤
        sumRangeR R (fun s1 =>
          if s1 = 0 then 0
          else (1 - t) ^ 2 * t ^ (s1 - 1) * ((1 / ofNat 8) * sumRangeR 8 (fun d => winCap d s1)) *
            (ofNat (2 ^ (L + 1 - E)) * ρ ^ m)) := by
      apply sumRangeR_le; intro s1 _
      by_cases hs1 : s1 = 0
      · subst hs1; simp only [↓reduceIte, sumRangeR_zero_fn]; exact le_refl 0
      · simp only [hs1, ↓reduceIte]
        by_cases hEL : E ≤ L
        · have hpull : sumRangeR (2 ^ (L + 1 - E)) (fun v =>
                (1 - t) ^ 2 * t ^ (s1 - 1) * winCap (top3At (9 ^ t0 * base) E (8 * (r0 + 2 ^ (E - 4) * v) + 1)) s1 *
                  sumRangeR R (fun s2 =>
                    if s2 = 0 then 0
                    else (1 - t) ^ 2 * t ^ (s2 - 1) * ofNat s2 *
                      chainGood2_tilt t R L base m (t0 + 2) (E + (s1 + 1) + (s2 + 1)) (8 * (r0 + 2 ^ (E - 4) * v) + 1))) =
              (1 - t) ^ 2 * t ^ (s1 - 1) *
                sumRangeR R (fun s2 =>
                  if s2 = 0 then 0
                  else (1 - t) ^ 2 * t ^ (s2 - 1) * ofNat s2 *
                    sumRangeR (2 ^ (L + 1 - E)) (fun v =>
                      winCap (top3At (9 ^ t0 * base) E (8 * (r0 + 2 ^ (E - 4) * v) + 1)) s1 *
                        chainGood2_tilt t R L base m (t0 + 2) (E + (s1 + 1) + (s2 + 1)) (8 * (r0 + 2 ^ (E - 4) * v) + 1))) := by
            have hL : sumRangeR (2 ^ (L + 1 - E)) (fun v =>
                  (1 - t) ^ 2 * t ^ (s1 - 1) * winCap (top3At (9 ^ t0 * base) E (8 * (r0 + 2 ^ (E - 4) * v) + 1)) s1 *
                    sumRangeR R (fun s2 =>
                      if s2 = 0 then 0
                      else (1 - t) ^ 2 * t ^ (s2 - 1) * ofNat s2 *
                        chainGood2_tilt t R L base m (t0 + 2) (E + (s1 + 1) + (s2 + 1)) (8 * (r0 + 2 ^ (E - 4) * v) + 1))) =
                sumRangeR (2 ^ (L + 1 - E)) (fun v => sumRangeR R (fun s2 =>
                  if s2 = 0 then 0
                  else (1 - t) ^ 2 * t ^ (s1 - 1) * ((1 - t) ^ 2 * t ^ (s2 - 1) * ofNat s2 *
                    (winCap (top3At (9 ^ t0 * base) E (8 * (r0 + 2 ^ (E - 4) * v) + 1)) s1 *
                      chainGood2_tilt t R L base m (t0 + 2) (E + (s1 + 1) + (s2 + 1)) (8 * (r0 + 2 ^ (E - 4) * v) + 1))))) := by
              apply sumRangeR_congr; intro v _
              rw [← sumRangeR_mul_left]
              apply sumRangeR_congr; intro s2 _
              split
              · rw [EReal.mul_zero]
              · grind
            rw [hL, sumRangeR_swap_spf, ← sumRangeR_mul_left]
            apply sumRangeR_congr; intro s2 _
            by_cases hs2 : s2 = 0
            · subst hs2; simp only [↓reduceIte, sumRangeR_zero_fn, EReal.mul_zero]
            · simp only [hs2, ↓reduceIte, ← sumRangeR_mul_left]
          rw [hpull]
          have hs2_bd : ∀ s2, s2 < R →
              (if s2 = 0 then (0 : EReal)
               else (1 - t) ^ 2 * t ^ (s2 - 1) * ofNat s2 *
                 sumRangeR (2 ^ (L + 1 - E)) (fun v =>
                   winCap (top3At (9 ^ t0 * base) E (8 * (r0 + 2 ^ (E - 4) * v) + 1)) s1 *
                     chainGood2_tilt t R L base m (t0 + 2) (E + (s1 + 1) + (s2 + 1)) (8 * (r0 + 2 ^ (E - 4) * v) + 1))) ≤
              (if s2 = 0 then 0 else (1 - t) ^ 2 * t ^ (s2 - 1) * ofNat s2) *
                (((1 / ofNat 8) * sumRangeR 8 (fun d => winCap d s1)) *
                  (ofNat (2 ^ (L + 1 - E)) * ρ ^ m)) := fun s2 _ => by
            by_cases hs2 : s2 = 0
            · subst hs2; simp only [↓reduceIte, EReal.zero_mul]; exact le_refl 0
            · simp only [hs2, ↓reduceIte]
              apply mul_le_mul_of_nonneg_left _
                (mul_nonneg (mul_nonneg (pow_nonneg_spf (le_of_lt h1t_pos) 2) (pow_nonneg_spf ht0 _)) (ofNat_nonneg _))
              let E' := E + (s1 + 1) + (s2 + 1)
              have hE'_ge : E + 4 ≤ E' := by dsimp only [E']; omega
              by_cases hE'L : E' ≤ L
              · have hsp_v : 2 ^ (L + 1 - E) = 2 ^ (L + 1 - E') * 2 ^ (E' - E) := by
                  rw [← Nat.pow_add]; congr 1; omega
                rw [hsp_v, sumRangeR_mul_split_ssf]
                have hinner_v : ∀ v_lo, v_lo < 2 ^ (E' - E) →
                    sumRangeR (2 ^ (L + 1 - E')) (fun v' =>
                      winCap (top3At (9 ^ t0 * base) E (8 * (r0 + 2 ^ (E - 4) * (v_lo + 2 ^ (E' - E) * v')) + 1)) s1 *
                        chainGood2_tilt t R L base m (t0 + 2) E' (8 * (r0 + 2 ^ (E - 4) * (v_lo + 2 ^ (E' - E) * v')) + 1)) ≤
                    winCap (top3At (9 ^ t0 * base) E (8 * (r0 + 2 ^ (E - 4) * v_lo) + 1)) s1 *
                      (ofNat (2 ^ (L + 1 - E')) * ρ ^ m) := fun v_lo _ => by
                  let r0' := r0 + 2 ^ (E - 4) * v_lo
                  have harg_eq : ∀ v', r0 + 2 ^ (E - 4) * (v_lo + 2 ^ (E' - E) * v') = r0' + 2 ^ (E' - 4) * v' := fun v' => by
                    dsimp only [r0']
                    have hpow : 2 ^ (E - 4) * 2 ^ (E' - E) = 2 ^ (E' - 4) := by rw [← Nat.pow_add]; congr 1; omega
                    rw [Nat.mul_add, ← Nat.mul_assoc, hpow, Nat.add_assoc]
                  have htop_indep : ∀ v', top3At (9 ^ t0 * base) E (8 * (r0' + 2 ^ (E' - 4) * v') + 1) =
                      top3At (9 ^ t0 * base) E (8 * r0' + 1) := fun v' => by
                    unfold top3At; congr 1
                    have h8 : 8 * (r0' + 2 ^ (E' - 4) * v') + 1 = (8 * r0' + 1) + 2 ^ (E' - 1) * v' := by
                      have h23 : 8 * 2 ^ (E' - 4) = 2 ^ (E' - 1) := by
                        have : (8 : Nat) = 2 ^ 3 := rfl
                        rw [this, ← Nat.pow_add]; congr 1; omega
                      rw [Nat.mul_add, ← Nat.mul_assoc, h23]; omega
                    have hdiv : 2 ^ (E + 2) ∣ 2 ^ (E' - 1) :=
                      ⟨2 ^ (E' - 1 - (E + 2)), by rw [← Nat.pow_add]; congr 1; omega⟩
                    rcases hdiv with ⟨q2, hq2⟩
                    rw [h8, Nat.mul_add, hq2, show (9 ^ t0 * base) * (2 ^ (E + 2) * q2 * v') =
                        2 ^ (E + 2) * ((9 ^ t0 * base) * q2 * v') by ac_rfl, Nat.add_mul_mod_self_left]
                  have hrew : sumRangeR (2 ^ (L + 1 - E')) (fun v' =>
                        winCap (top3At (9 ^ t0 * base) E (8 * (r0 + 2 ^ (E - 4) * (v_lo + 2 ^ (E' - E) * v')) + 1)) s1 *
                          chainGood2_tilt t R L base m (t0 + 2) E' (8 * (r0 + 2 ^ (E - 4) * (v_lo + 2 ^ (E' - E) * v')) + 1)) =
                      winCap (top3At (9 ^ t0 * base) E (8 * r0' + 1)) s1 *
                        sumRangeR (2 ^ (L + 1 - E')) (fun v' =>
                          chainGood2_tilt t R L base m (t0 + 2) E' (8 * (r0' + 2 ^ (E' - 4) * v') + 1)) := by
                    rw [← sumRangeR_mul_left]
                    apply sumRangeR_congr; intro v' _
                    rw [harg_eq v', htop_indep v']
                  rw [hrew]
                  exact mul_le_mul_of_nonneg_left (ih (t0 + 2) E' r0' (by omega)) (winCap_nonneg _ _)
                refine le_trans (sumRangeR_le hinner_v) ?_
                rw [sumRangeR_mul_right_spf]
                have hsp_lo : 2 ^ (E' - E) = 2 ^ (E' - E - 3) * 8 := by
                  have : (8 : Nat) = 2 ^ 3 := rfl; rw [this, ← Nat.pow_add]; congr 1; omega
                have hlo_eq : sumRangeR (2 ^ (E' - E)) (fun v_lo =>
                      winCap (top3At (9 ^ t0 * base) E (8 * (r0 + 2 ^ (E - 4) * v_lo) + 1)) s1) =
                    ofNat (2 ^ (E' - E - 3)) * sumRangeR 8 (fun d => winCap d s1) := by
                  rw [hsp_lo, sumRangeR_mul_split_ssf]
                  have hconst_w : ∀ d, d < 8 →
                      sumRangeR (2 ^ (E' - E - 3)) (fun w =>
                        winCap (top3At (9 ^ t0 * base) E (8 * (r0 + 2 ^ (E - 4) * (d + 8 * w)) + 1)) s1) =
                      ofNat (2 ^ (E' - E - 3)) * winCap (top3At (9 ^ t0 * base) E (8 * (r0 + 2 ^ (E - 4) * d) + 1)) s1 := fun d _ => by
                    have hpt : ∀ w, w < 2 ^ (E' - E - 3) →
                        winCap (top3At (9 ^ t0 * base) E (8 * (r0 + 2 ^ (E - 4) * (d + 8 * w)) + 1)) s1 =
                        winCap (top3At (9 ^ t0 * base) E (8 * (r0 + 2 ^ (E - 4) * d) + 1)) s1 := fun w _ => by
                      congr 1; unfold top3At; congr 1
                      have h8 : 8 * (r0 + 2 ^ (E - 4) * (d + 8 * w)) + 1 =
                          (8 * (r0 + 2 ^ (E - 4) * d) + 1) + 2 ^ (E + 2) * w := by
                        have h64 : 8 * (2 ^ (E - 4) * 8) = 2 ^ (E + 2) := by
                          have : 8 * (2 ^ (E - 4) * 8) = 2 ^ 6 * 2 ^ (E - 4) := by grind
                          rw [this, ← Nat.pow_add]; congr 1; omega
                        have h1 : 8 * (r0 + 2 ^ (E - 4) * (d + 8 * w)) + 1 =
                            (8 * (r0 + 2 ^ (E - 4) * d) + 1) + 8 * (2 ^ (E - 4) * 8) * w := by grind
                        rw [h1, h64]
                      rw [h8, Nat.mul_add, show (9 ^ t0 * base) * (2 ^ (E + 2) * w) =
                          2 ^ (E + 2) * ((9 ^ t0 * base) * w) by ac_rfl, Nat.add_mul_mod_self_left]
                    rw [sumRangeR_congr hpt, sumRangeR_const]
                  rw [sumRangeR_congr hconst_w, sumRangeR_mul_left, sumRangeR_top3At_step8 (hodd_a t0) hE4 r0 (fun d => winCap d s1)]
                rw [hlo_eq]
                have hpow_comb : ofNat (2 ^ (E' - E - 3)) * ofNat (2 ^ (L + 1 - E')) =
                    (1 / ofNat 8) * ofNat (2 ^ (L + 1 - E)) := by
                  have hc8 := mul_inv_cancel (ne_of_lt (ofNat_pos (by decide : 0 < 8))).symm
                  have h8eq : ofNat 8 * (ofNat (2 ^ (E' - E - 3)) * ofNat (2 ^ (L + 1 - E'))) =
                      ofNat (2 ^ (L + 1 - E)) := by
                    rw [← ofNat_mul, ← ofNat_mul, ← Nat.pow_add]; congr 1
                    have : (8 : Nat) = 2 ^ 3 := rfl; rw [this, ← Nat.pow_add]; congr 1; omega
                  rw [div_eq_mul_inv, ← h8eq]; grind
                have hfin : ofNat (2 ^ (E' - E - 3)) * sumRangeR 8 (fun d => winCap d s1) *
                      (ofNat (2 ^ (L + 1 - E')) * ρ ^ m) =
                    (ofNat (2 ^ (E' - E - 3)) * ofNat (2 ^ (L + 1 - E'))) *
                      (sumRangeR 8 (fun d => winCap d s1) * ρ ^ m) := by grind
                rw [hfin, hpow_comb]; grind
              · have hz : ∀ v, v < 2 ^ (L + 1 - E) →
                    winCap (top3At (9 ^ t0 * base) E (8 * (r0 + 2 ^ (E - 4) * v) + 1)) s1 *
                      chainGood2_tilt t R L base m (t0 + 2) E' (8 * (r0 + 2 ^ (E - 4) * v) + 1) = 0 := fun v _ => by
                  rw [chainGood2_tilt_eq_zero_of_gt (by omega), EReal.mul_zero]
                rw [sumRangeR_congr hz, sumRangeR_zero_fn]
                exact mul_nonneg (mul_nonneg (div_nonneg (le_of_lt zero_lt_one) (ofNat_nonneg 8))
                  (sumRangeR_nonneg fun d _ => winCap_nonneg d s1))
                  (mul_nonneg (ofNat_nonneg _) (pow_nonneg_spf hρ_nn m))
          have hsum_s2 := sumRangeR_le hs2_bd
          rw [sumRangeR_mul_right_spf] at hsum_s2
          have hprob1 := mul_le_mul_of_nonneg_right (sumRangeR_pair_prob_tilt_le_one_eq0 ht0 ht1 R)
            (mul_nonneg (mul_nonneg (div_nonneg (le_of_lt zero_lt_one) (ofNat_nonneg 8))
              (sumRangeR_nonneg (n := 8) fun d _ => winCap_nonneg d s1))
              (mul_nonneg (ofNat_nonneg (2 ^ (L + 1 - E))) (pow_nonneg_spf hρ_nn m)))
          rw [EReal.one_mul] at hprob1
          have hcomb := mul_le_mul_of_nonneg_left (le_trans hsum_s2 hprob1)
            (mul_nonneg (pow_nonneg_spf (le_of_lt h1t_pos) 2) (pow_nonneg_spf ht0 (s1 - 1)))
          grind
        · have hz : ∀ v, v < 2 ^ (L + 1 - E) →
              (1 - t) ^ 2 * t ^ (s1 - 1) * winCap (top3At (9 ^ t0 * base) E (8 * (r0 + 2 ^ (E - 4) * v) + 1)) s1 *
                sumRangeR R (fun s2 =>
                  if s2 = 0 then 0
                  else (1 - t) ^ 2 * t ^ (s2 - 1) * ofNat s2 *
                    chainGood2_tilt t R L base m (t0 + 2) (E + (s1 + 1) + (s2 + 1)) (8 * (r0 + 2 ^ (E - 4) * v) + 1)) = 0 := fun v _ => by
            have hz2 : ∀ s2, s2 < R →
                (if s2 = 0 then (0 : EReal)
                 else (1 - t) ^ 2 * t ^ (s2 - 1) * ofNat s2 *
                   chainGood2_tilt t R L base m (t0 + 2) (E + (s1 + 1) + (s2 + 1)) (8 * (r0 + 2 ^ (E - 4) * v) + 1)) = 0 := fun s2 _ => by
              split
              · rfl
              · rw [chainGood2_tilt_eq_zero_of_gt (by omega), EReal.mul_zero]
            rw [sumRangeR_congr hz2, sumRangeR_zero_fn, EReal.mul_zero]
          rw [sumRangeR_congr hz, sumRangeR_zero_fn]
          exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg_spf (le_of_lt h1t_pos) 2) (pow_nonneg_spf ht0 _))
            (mul_nonneg (div_nonneg (le_of_lt zero_lt_one) (ofNat_nonneg 8)) (sumRangeR_nonneg fun d _ => winCap_nonneg d s1)))
            (mul_nonneg (ofNat_nonneg _) (pow_nonneg_spf hρ_nn m))
    refine le_trans hstep1 ?_
    have hfactor : sumRangeR R (fun s1 =>
          if s1 = 0 then 0
          else (1 - t) ^ 2 * t ^ (s1 - 1) * ((1 / ofNat 8) * sumRangeR 8 (fun d => winCap d s1)) *
            (ofNat (2 ^ (L + 1 - E)) * ρ ^ m)) =
        sumRangeR R (fun s1 =>
          if s1 = 0 then 0
          else (1 - t) ^ 2 * t ^ (s1 - 1) * ((1 / ofNat 8) * sumRangeR 8 (fun d => winCap d s1))) *
          (ofNat (2 ^ (L + 1 - E)) * ρ ^ m) := by
      rw [← sumRangeR_mul_right_spf]
      apply sumRangeR_congr; intro s1 _
      split
      · rw [EReal.zero_mul]
      · rfl
    rw [hfactor]
    have havg := sumRangeR_winCap_avg_tilt_le hK ht_lo hp_lo R
    have hm := mul_le_mul_of_nonneg_right havg
      (mul_nonneg (ofNat_nonneg (2 ^ (L + 1 - E))) (pow_nonneg_spf hρ_nn m))
    have hpow : ρ ^ (m + 1) = ρ ^ m * ρ := rfl
    rw [hpow]; grind

/-- Two-pair warm-up wrappers `warmGood_tilt`, `warmOver_tilt`, `phiGoodEven_tilt`, `phiGoodOdd_tilt`. -/
noncomputable def warmGood_tilt (t : EReal) (R L base M S0 x : Nat) : EReal :=
  sumRangeR R (fun s0 =>
    if s0 = 0 then 0 else (1 - t) ^ 2 * t ^ (s0 - 1) * ofNat s0 *
      sumRangeR R (fun s1 =>
        if s1 = 0 then 0 else (1 - t) ^ 2 * t ^ (s1 - 1) * ofNat s1 *
          chainGood2_tilt t R L base M 2 (S0 + (s0 + 1) + (s1 + 1)) x))

noncomputable def warmOver_tilt (t : EReal) (R L M S0 : Nat) : EReal :=
  sumRangeR R (fun s0 =>
    if s0 = 0 then 0 else (1 - t) ^ 2 * t ^ (s0 - 1) * ofNat s0 *
      sumRangeR R (fun s1 =>
        if s1 = 0 then 0 else (1 - t) ^ 2 * t ^ (s1 - 1) * ofNat s1 *
          chainOver2_tilt t R L M (S0 + (s0 + 1) + (s1 + 1))))

noncomputable def phiGoodEven_tilt (t : EReal) (R L base M x : Nat) : EReal :=
  sumRangeR R (fun a1 => (1 - t) * t ^ a1 *
    sumRangeR R (fun a2 => (1 - t) * t ^ a2 * warmGood_tilt t R L base M (a1 + 1 + (a2 + 1)) x))

noncomputable def phiGoodOdd_tilt (t : EReal) (R L base M x : Nat) : EReal :=
  sumRangeR R (fun a => (1 - t) * t ^ a * warmGood_tilt t R L base M (a + 1) x)

theorem warmGood_tilt_nonneg {t : EReal} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (R L base M S0 x : Nat) :
    0 ≤ warmGood_tilt t R L base M S0 x := by
  have h1t : 0 ≤ 1 - t := by grind
  unfold warmGood_tilt
  apply sumRangeR_nonneg; intro s0 _; split
  · exact le_refl 0
  · apply mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg_spf h1t 2) (pow_nonneg_spf ht0 _)) (ofNat_nonneg _))
    apply sumRangeR_nonneg; intro s1 _; split
    · exact le_refl 0
    · exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg_spf h1t 2) (pow_nonneg_spf ht0 _)) (ofNat_nonneg _))
        (chainGood2_tilt_nonneg ht0 ht1 _ _ _ _ _ _ _)

theorem warmGood_tilt_le_one {t : EReal} (ht0 : 0 ≤ t) (ht1 : t < 1) (R L base M S0 x : Nat) :
    warmGood_tilt t R L base M S0 x ≤ 1 := by
  have h1t : 0 ≤ 1 - t := by grind
  unfold warmGood_tilt
  refine le_trans (sumRangeR_le fun s0 _ => ?_) (sumRangeR_pair_prob_tilt_le_one_eq0 ht0 ht1 R)
  split
  · exact le_refl 0
  · have h1 : sumRangeR R (fun s1 =>
          if s1 = 0 then 0 else (1 - t) ^ 2 * t ^ (s1 - 1) * ofNat s1 *
            chainGood2_tilt t R L base M 2 (S0 + (s0 + 1) + (s1 + 1)) x) ≤ 1 := by
      refine le_trans (sumRangeR_le fun s1 _ => ?_) (sumRangeR_pair_prob_tilt_le_one_eq0 ht0 ht1 R)
      split
      · exact le_refl 0
      · have h := mul_le_mul_of_nonneg_left (chainGood2_tilt_le_one ht0 ht1 R L base M 2 (S0 + (s0 + 1) + (s1 + 1)) x)
          (mul_nonneg (mul_nonneg (pow_nonneg_spf h1t 2) (pow_nonneg_spf ht0 (s1 - 1))) (ofNat_nonneg s1))
        rwa [EReal.mul_one] at h
    have h2 := mul_le_mul_of_nonneg_left h1
      (mul_nonneg (mul_nonneg (pow_nonneg_spf h1t 2) (pow_nonneg_spf ht0 (s0 - 1))) (ofNat_nonneg s0))
    rwa [EReal.mul_one] at h2

theorem phiGoodEven_tilt_nonneg {t : EReal} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (R L base M x : Nat) :
    0 ≤ phiGoodEven_tilt t R L base M x := by
  have h1t : 0 ≤ 1 - t := by grind
  unfold phiGoodEven_tilt
  exact sumRangeR_nonneg fun a1 _ => mul_nonneg (mul_nonneg h1t (pow_nonneg_spf ht0 a1))
    (sumRangeR_nonneg fun a2 _ => mul_nonneg (mul_nonneg h1t (pow_nonneg_spf ht0 a2)) (warmGood_tilt_nonneg ht0 ht1 R L base M _ x))

theorem phiGoodOdd_tilt_nonneg {t : EReal} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (R L base M x : Nat) :
    0 ≤ phiGoodOdd_tilt t R L base M x := by
  have h1t : 0 ≤ 1 - t := by grind
  unfold phiGoodOdd_tilt
  exact sumRangeR_nonneg fun a _ => mul_nonneg (mul_nonneg h1t (pow_nonneg_spf ht0 a)) (warmGood_tilt_nonneg ht0 ht1 R L base M _ x)

theorem phiGoodEven_tilt_le_one {t : EReal} (ht0 : 0 ≤ t) (ht1 : t < 1) (R L base M x : Nat) :
    phiGoodEven_tilt t R L base M x ≤ 1 := by
  have h1t : 0 ≤ 1 - t := by grind
  unfold phiGoodEven_tilt
  refine le_trans (sumRangeR_le fun a1 _ => ?_) (sumRangeR_geom_tilt_le_one ht0 ht1 R)
  have h1 : sumRangeR R (fun a2 => (1 - t) * t ^ a2 * warmGood_tilt t R L base M (a1 + 1 + (a2 + 1)) x) ≤ 1 := by
    refine le_trans (sumRangeR_le fun a2 _ => ?_) (sumRangeR_geom_tilt_le_one ht0 ht1 R)
    have h := mul_le_mul_of_nonneg_left (warmGood_tilt_le_one ht0 ht1 R L base M (a1 + 1 + (a2 + 1)) x)
      (mul_nonneg h1t (pow_nonneg_spf ht0 a2))
    rwa [EReal.mul_one] at h
  have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg h1t (pow_nonneg_spf ht0 a1))
  rwa [EReal.mul_one] at h2

theorem phiGoodOdd_tilt_le_one {t : EReal} (ht0 : 0 ≤ t) (ht1 : t < 1) (R L base M x : Nat) :
    phiGoodOdd_tilt t R L base M x ≤ 1 := by
  have h1t : 0 ≤ 1 - t := by grind
  unfold phiGoodOdd_tilt
  refine le_trans (sumRangeR_le fun a _ => ?_) (sumRangeR_geom_tilt_le_one ht0 ht1 R)
  have h := mul_le_mul_of_nonneg_left (warmGood_tilt_le_one ht0 ht1 R L base M (a + 1) x)
    (mul_nonneg h1t (pow_nonneg_spf ht0 a))
  rwa [EReal.mul_one] at h

theorem warmOver_tilt_le {K : Nat} {t : EReal} (hK : 2 ≤ K) (ht0 : 0 ≤ t) (hp_lo : 1 / ofNat K ≤ 1 - t)
    (R L M S0 : Nat) :
    let z := (1 : EReal) + 1 / ofNat (2 * K)
    warmOver_tilt t R L M S0 ≤ z ^ S0 * (ofNat 81) ^ (M + 1) * (inv z) ^ (L + 1) := by
  intro z
  have h1t : 0 ≤ 1 - t := le_trans (div_nonneg (le_of_lt zero_lt_one) (ofNat_nonneg K)) hp_lo
  have hz_pos : 0 < z := by dsimp only [z]; have := div_nonneg (le_of_lt zero_lt_one) (ofNat_nonneg (2 * K)); grind
  have hz_nn : 0 ≤ z := le_of_lt hz_pos
  have hinv_nn : 0 ≤ inv z := le_of_lt (inv_pos hz_pos)
  unfold warmOver_tilt
  have hstep1 : sumRangeR R (fun s0 =>
        if s0 = 0 then 0 else (1 - t) ^ 2 * t ^ (s0 - 1) * ofNat s0 *
          sumRangeR R (fun s1 =>
            if s1 = 0 then 0 else (1 - t) ^ 2 * t ^ (s1 - 1) * ofNat s1 *
              chainOver2_tilt t R L M (S0 + (s0 + 1) + (s1 + 1)))) ≤
      sumRangeR R (fun s0 =>
        if s0 = 0 then 0 else (1 - t) ^ 2 * t ^ (s0 - 1) * ofNat s0 *
          (z ^ (S0 + (s0 + 1)) * ofNat 9 * (ofNat 81) ^ M * (inv z) ^ (L + 1))) := by
    apply sumRangeR_le; intro s0 _; split
    · exact le_refl 0
    · apply mul_le_mul_of_nonneg_left _
        (mul_nonneg (mul_nonneg (pow_nonneg_spf h1t 2) (pow_nonneg_spf ht0 _)) (ofNat_nonneg _))
      have hinner : sumRangeR R (fun s1 =>
            if s1 = 0 then 0 else (1 - t) ^ 2 * t ^ (s1 - 1) * ofNat s1 *
              chainOver2_tilt t R L M (S0 + (s0 + 1) + (s1 + 1))) ≤
          sumRangeR R (fun s1 =>
            if s1 = 0 then 0 else (1 - t) ^ 2 * t ^ (s1 - 1) * ofNat s1 * z ^ (s1 + 1)) *
            (z ^ (S0 + (s0 + 1)) * (ofNat 81) ^ M * (inv z) ^ (L + 1)) := by
        rw [← sumRangeR_mul_right_spf]
        apply sumRangeR_le; intro s1 _; split
        · rw [EReal.zero_mul]; exact le_refl 0
        · have h := mul_le_mul_of_nonneg_left (chainOver2_tilt_le hK ht0 hp_lo R L M (S0 + (s0 + 1) + (s1 + 1)))
            (mul_nonneg (mul_nonneg (pow_nonneg_spf h1t 2) (pow_nonneg_spf ht0 (s1 - 1))) (ofNat_nonneg s1))
          rw [pow_add_spf] at h; grind
      refine le_trans hinner ?_
      have hm := mul_le_mul_of_nonneg_right (sumRangeR_pair_mgf_tilt_le_nine hK ht0 hp_lo R)
        (mul_nonneg (mul_nonneg (pow_nonneg_spf hz_nn (S0 + (s0 + 1))) (pow_nonneg_spf (ofNat_nonneg 81) M)) (pow_nonneg_spf hinv_nn (L + 1)))
      have h9e : (9 : EReal) = ofNat 9 := rfl; rw [h9e] at hm; grind
  refine le_trans hstep1 ?_
  have houter : sumRangeR R (fun s0 =>
        if s0 = 0 then 0 else (1 - t) ^ 2 * t ^ (s0 - 1) * ofNat s0 *
          (z ^ (S0 + (s0 + 1)) * ofNat 9 * (ofNat 81) ^ M * (inv z) ^ (L + 1))) =
      sumRangeR R (fun s0 =>
        if s0 = 0 then 0 else (1 - t) ^ 2 * t ^ (s0 - 1) * ofNat s0 * z ^ (s0 + 1)) *
        (z ^ S0 * ofNat 9 * (ofNat 81) ^ M * (inv z) ^ (L + 1)) := by
    rw [← sumRangeR_mul_right_spf]
    apply sumRangeR_congr; intro s0 _; split
    · rw [EReal.zero_mul]
    · rw [pow_add_spf]; grind
  rw [houter]
  have hm := mul_le_mul_of_nonneg_right (sumRangeR_pair_mgf_tilt_le_nine hK ht0 hp_lo R)
    (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg_spf hz_nn S0) (ofNat_nonneg 9)) (pow_nonneg_spf (ofNat_nonneg 81) M))
      (pow_nonneg_spf hinv_nn (L + 1)))
  have h81 : ofNat 9 * ofNat 9 = (ofNat 81 : EReal) := by rw [← ofNat_mul]
  have h9e : (9 : EReal) = ofNat 9 := rfl
  have hpow : (ofNat 81 : EReal) ^ (M + 1) = (ofNat 81) ^ M * ofNat 81 := rfl
  rw [h9e] at hm; rw [hpow, ← h81]; grind

theorem warmGood_tilt_avg_le {K R L base M S0 : Nat} {t : EReal}
    (hK : 2 ≤ K) (ht_lo : 1 / ofNat K ≤ t) (hp_lo : 1 / ofNat K ≤ 1 - t)
    (hbase : base % 2 = 1) (hL : 4 ≤ L) (hS0 : 1 ≤ S0) :
    sumRangeR (2 ^ (L - 3)) (fun u => warmGood_tilt t R L base M S0 (8 * u + 1)) ≤
      ofNat (2 ^ (L - 3)) * (1 - 1 / ofNat (50 * K ^ 3)) ^ M := by
  have hKpos : (0 : EReal) < ofNat K := ofNat_pos (by omega)
  have h1K_pos : (0 : EReal) < 1 / ofNat K := div_pos zero_lt_one hKpos
  have ht0 : 0 ≤ t := le_trans (le_of_lt h1K_pos) ht_lo
  have h1t_pos : 0 < 1 - t := lt_of_lt_of_le h1K_pos hp_lo
  have ht1 : t < 1 := by grind
  have hW_pos : 1 ≤ 50 * K ^ 3 := Nat.mul_pos (by decide) (Nat.pow_pos (by omega))
  let ρ : EReal := 1 - 1 / ofNat (50 * K ^ 3)
  have hρ_nn : 0 ≤ ρ := by
    dsimp only [ρ]
    have h1 : 1 / ofNat (50 * K ^ 3) ≤ 1 := by
      rw [div_le_iff (ofNat_pos hW_pos), EReal.one_mul]; exact ofNat_le_iff.mpr hW_pos
    grind
  unfold warmGood_tilt
  rw [sumRangeR_swap_spf]
  have hs0_bd : ∀ s0, s0 < R →
      sumRangeR (2 ^ (L - 3)) (fun u =>
        if s0 = 0 then 0 else (1 - t) ^ 2 * t ^ (s0 - 1) * ofNat s0 *
          sumRangeR R (fun s1 =>
            if s1 = 0 then 0 else (1 - t) ^ 2 * t ^ (s1 - 1) * ofNat s1 *
              chainGood2_tilt t R L base M 2 (S0 + (s0 + 1) + (s1 + 1)) (8 * u + 1))) ≤
      (if s0 = 0 then 0 else (1 - t) ^ 2 * t ^ (s0 - 1) * ofNat s0) * (ofNat (2 ^ (L - 3)) * ρ ^ M) := fun s0 _ => by
    by_cases hs0 : s0 = 0
    · subst hs0; simp only [↓reduceIte, sumRangeR_zero_fn, EReal.zero_mul]; exact le_refl 0
    · simp only [hs0, ↓reduceIte]
      rw [sumRangeR_mul_left, sumRangeR_swap_spf]
      apply mul_le_mul_of_nonneg_left _
        (mul_nonneg (mul_nonneg (pow_nonneg_spf (le_of_lt h1t_pos) 2) (pow_nonneg_spf ht0 _)) (ofNat_nonneg _))
      have hs1_bd : ∀ s1, s1 < R →
          sumRangeR (2 ^ (L - 3)) (fun u =>
            if s1 = 0 then 0 else (1 - t) ^ 2 * t ^ (s1 - 1) * ofNat s1 *
              chainGood2_tilt t R L base M 2 (S0 + (s0 + 1) + (s1 + 1)) (8 * u + 1)) ≤
          (if s1 = 0 then 0 else (1 - t) ^ 2 * t ^ (s1 - 1) * ofNat s1) * (ofNat (2 ^ (L - 3)) * ρ ^ M) := fun s1 _ => by
        by_cases hs1 : s1 = 0
        · subst hs1; simp only [↓reduceIte, sumRangeR_zero_fn, EReal.zero_mul]; exact le_refl 0
        · simp only [hs1, ↓reduceIte, sumRangeR_mul_left]
          apply mul_le_mul_of_nonneg_left _
            (mul_nonneg (mul_nonneg (pow_nonneg_spf (le_of_lt h1t_pos) 2) (pow_nonneg_spf ht0 _)) (ofNat_nonneg _))
          let E := S0 + (s0 + 1) + (s1 + 1)
          have hE5 : 5 ≤ E := by dsimp only [E]; omega
          by_cases hEL : E ≤ L
          · have hsp : 2 ^ (L - 3) = 2 ^ (L + 1 - E) * 2 ^ (E - 4) := by rw [← Nat.pow_add]; congr 1; omega
            conv => lhs; arg 1; rw [hsp]
            rw [sumRangeR_mul_split_ssf]
            have hr0_bd : ∀ r0, r0 < 2 ^ (E - 4) →
                sumRangeR (2 ^ (L + 1 - E)) (fun v =>
                  chainGood2_tilt t R L base M 2 E (8 * (r0 + 2 ^ (E - 4) * v) + 1)) ≤
                ofNat (2 ^ (L + 1 - E)) * ρ ^ M := fun r0 _ =>
              chainGood2_tilt_avg_le hK ht_lo hp_lo hbase M 2 E r0 (by omega)
            refine le_trans (sumRangeR_le hr0_bd) ?_
            rw [sumRangeR_const, ← EReal.mul_assoc, ← ofNat_mul, ← Nat.pow_add,
                show E - 4 + (L + 1 - E) = L - 3 by omega]
            exact le_refl _
          · have hz : ∀ u, u < 2 ^ (L - 3) → chainGood2_tilt t R L base M 2 E (8 * u + 1) = 0 := fun u _ =>
              chainGood2_tilt_eq_zero_of_gt (by omega)
            rw [sumRangeR_congr hz, sumRangeR_zero_fn]
            exact mul_nonneg (ofNat_nonneg _) (pow_nonneg_spf hρ_nn M)
      refine le_trans (sumRangeR_le hs1_bd) ?_
      rw [sumRangeR_mul_right_spf]
      have h := mul_le_mul_of_nonneg_right (sumRangeR_pair_prob_tilt_le_one_eq0 ht0 ht1 R)
        (mul_nonneg (ofNat_nonneg (2 ^ (L - 3))) (pow_nonneg_spf hρ_nn M))
      rwa [EReal.one_mul] at h
  refine le_trans (sumRangeR_le hs0_bd) ?_
  rw [sumRangeR_mul_right_spf]
  have h := mul_le_mul_of_nonneg_right (sumRangeR_pair_prob_tilt_le_one_eq0 ht0 ht1 R)
    (mul_nonneg (ofNat_nonneg (2 ^ (L - 3))) (pow_nonneg_spf hρ_nn M))
  rwa [EReal.one_mul] at h

theorem phiGoodEven_tilt_avg_le {K R L base M : Nat} {t : EReal}
    (hK : 2 ≤ K) (ht_lo : 1 / ofNat K ≤ t) (hp_lo : 1 / ofNat K ≤ 1 - t)
    (hbase : base % 2 = 1) (hL : 4 ≤ L) :
    sumRangeR (2 ^ (L - 3)) (fun u => phiGoodEven_tilt t R L base M (8 * u + 1)) ≤
      ofNat (2 ^ (L - 3)) * (1 - 1 / ofNat (50 * K ^ 3)) ^ M := by
  have h1K_pos : (0 : EReal) < 1 / ofNat K := div_pos zero_lt_one (ofNat_pos (by omega))
  have ht0 : 0 ≤ t := le_trans (le_of_lt h1K_pos) ht_lo
  have h1t_pos : 0 < 1 - t := lt_of_lt_of_le h1K_pos hp_lo
  have ht1 : t < 1 := by grind
  have hW_pos : 1 ≤ 50 * K ^ 3 := Nat.mul_pos (by decide) (Nat.pow_pos (by omega))
  let ρ : EReal := 1 - 1 / ofNat (50 * K ^ 3)
  have hρ_nn : 0 ≤ ρ := by
    dsimp only [ρ]; have : 1 / ofNat (50 * K ^ 3) ≤ 1 := by rw [div_le_iff (ofNat_pos hW_pos), EReal.one_mul]; exact ofNat_le_iff.mpr hW_pos
    grind
  unfold phiGoodEven_tilt
  rw [sumRangeR_swap_spf]
  have ha1_bd : ∀ a1, a1 < R →
      sumRangeR (2 ^ (L - 3)) (fun u => (1 - t) * t ^ a1 *
        sumRangeR R (fun a2 => (1 - t) * t ^ a2 * warmGood_tilt t R L base M (a1 + 1 + (a2 + 1)) (8 * u + 1))) ≤
      (1 - t) * t ^ a1 * (ofNat (2 ^ (L - 3)) * ρ ^ M) := fun a1 _ => by
    rw [sumRangeR_mul_left, sumRangeR_swap_spf]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (le_of_lt h1t_pos) (pow_nonneg_spf ht0 _))
    have ha2 : ∀ a2, a2 < R →
        sumRangeR (2 ^ (L - 3)) (fun u => (1 - t) * t ^ a2 * warmGood_tilt t R L base M (a1 + 1 + (a2 + 1)) (8 * u + 1)) ≤
        (1 - t) * t ^ a2 * (ofNat (2 ^ (L - 3)) * ρ ^ M) := fun a2 _ => by
      rw [sumRangeR_mul_left]
      exact mul_le_mul_of_nonneg_left (warmGood_tilt_avg_le hK ht_lo hp_lo hbase hL (by omega))
        (mul_nonneg (le_of_lt h1t_pos) (pow_nonneg_spf ht0 _))
    refine le_trans (sumRangeR_le ha2) ?_
    rw [sumRangeR_mul_right_spf]
    have h := mul_le_mul_of_nonneg_right (sumRangeR_geom_tilt_le_one ht0 ht1 R)
      (mul_nonneg (ofNat_nonneg (2 ^ (L - 3))) (pow_nonneg_spf hρ_nn M))
    rwa [EReal.one_mul] at h
  refine le_trans (sumRangeR_le ha1_bd) ?_
  rw [sumRangeR_mul_right_spf]
  have h := mul_le_mul_of_nonneg_right (sumRangeR_geom_tilt_le_one ht0 ht1 R)
    (mul_nonneg (ofNat_nonneg (2 ^ (L - 3))) (pow_nonneg_spf hρ_nn M))
  rwa [EReal.one_mul] at h

theorem phiGoodOdd_tilt_avg_le {K R L base M : Nat} {t : EReal}
    (hK : 2 ≤ K) (ht_lo : 1 / ofNat K ≤ t) (hp_lo : 1 / ofNat K ≤ 1 - t)
    (hbase : base % 2 = 1) (hL : 4 ≤ L) :
    sumRangeR (2 ^ (L - 3)) (fun u => phiGoodOdd_tilt t R L base M (8 * u + 1)) ≤
      ofNat (2 ^ (L - 3)) * (1 - 1 / ofNat (50 * K ^ 3)) ^ M := by
  have h1K_pos : (0 : EReal) < 1 / ofNat K := div_pos zero_lt_one (ofNat_pos (by omega))
  have ht0 : 0 ≤ t := le_trans (le_of_lt h1K_pos) ht_lo
  have h1t_pos : 0 < 1 - t := lt_of_lt_of_le h1K_pos hp_lo
  have ht1 : t < 1 := by grind
  have hW_pos : 1 ≤ 50 * K ^ 3 := Nat.mul_pos (by decide) (Nat.pow_pos (by omega))
  let ρ : EReal := 1 - 1 / ofNat (50 * K ^ 3)
  have hρ_nn : 0 ≤ ρ := by
    dsimp only [ρ]; have : 1 / ofNat (50 * K ^ 3) ≤ 1 := by rw [div_le_iff (ofNat_pos hW_pos), EReal.one_mul]; exact ofNat_le_iff.mpr hW_pos
    grind
  unfold phiGoodOdd_tilt
  rw [sumRangeR_swap_spf]
  have ha_bd : ∀ a, a < R →
      sumRangeR (2 ^ (L - 3)) (fun u => (1 - t) * t ^ a * warmGood_tilt t R L base M (a + 1) (8 * u + 1)) ≤
      (1 - t) * t ^ a * (ofNat (2 ^ (L - 3)) * ρ ^ M) := fun a _ => by
    rw [sumRangeR_mul_left]
    exact mul_le_mul_of_nonneg_left (warmGood_tilt_avg_le hK ht_lo hp_lo hbase hL (by omega))
      (mul_nonneg (le_of_lt h1t_pos) (pow_nonneg_spf ht0 _))
  refine le_trans (sumRangeR_le ha_bd) ?_
  rw [sumRangeR_mul_right_spf]
  have h := mul_le_mul_of_nonneg_right (sumRangeR_geom_tilt_le_one ht0 ht1 R)
    (mul_nonneg (ofNat_nonneg (2 ^ (L - 3))) (pow_nonneg_spf hρ_nn M))
  rwa [EReal.one_mul] at h

/-- **Tilted Regime 3 Master Bound (`M_tilt_regime3`)**:
    For `2 ≤ K`, `1 ≤ P < Q`, `3^P < 2^Q`, `1/K ≤ t`, `1/K ≤ 1 - t`, `1 - t ≤ (P - 1)/Q`,
    `q > 2 ^ Q0_exp_t K P Q`, `1 ≤ r`, `4 * r < 3^(2*q)`, `3 ∤ r`, `q ≤ (v2Nat r)^2`:
      `M_tilt t q R r ≤ ((1 - 1 / (50*K^3))^M + 9 * 81^(M+1) * (inv z)^(L+1) + (1/2)^(L+2)) * F_tilt K P Q (q / S_rem P)`
      `                 + 2^(shift + 1) * (4*Q / (4*Q + 1))^(D / Q)`! -/
theorem M_tilt_regime3 {K P Q q R r : Nat} {t : EReal}
    (hK : 2 ≤ K) (hP : 1 ≤ P) (hPQ : P < Q) (h32 : 3 ^ P < 2 ^ Q)
    (ht_lo : 1 / ofNat K ≤ t) (hp_lo : 1 / ofNat K ≤ 1 - t)
    (hp_hi : 1 - t ≤ ofNat (P - 1) / ofNat Q)
    (hq : 2 ^ Q0_exp_t K P Q < q) (hr1 : 1 ≤ r) (hr4 : 4 * r < 3 ^ (2 * q)) (hr3 : r % 3 ≠ 0)
    (hDsq : q ≤ v2Nat r * v2Nat r)
    (hIH : ∀ q', q' < q → ∀ ξ', ξ' % 3 ≠ 0 → M_tilt t q' R ξ' ≤ F_tilt K P Q q') :
    let D := v2Nat r
    let L := bitLenNat D / 3
    let M := (L - 36 * K) / (24 * K)
    let shift := 4 * M + 6
    let z := (1 : EReal) + 1 / ofNat (2 * K)
    M_tilt t q R r ≤
      ((1 - 1 / ofNat (50 * K ^ 3)) ^ M +
       ofNat 9 * (ofNat 81) ^ (M + 1) * (inv z) ^ (L + 1) +
       ((1 : EReal) / 2) ^ (L + 2)) * F_tilt K P Q (q / S_rem P) +
      (2 : EReal) ^ (shift + 1) * (ofNat (4 * Q) / ofNat (4 * Q + 1)) ^ (D / Q) := by
  intro D L M shift z
  have hKpos : (0 : EReal) < ofNat K := ofNat_pos (by omega)
  have h1K_pos : (0 : EReal) < 1 / ofNat K := div_pos zero_lt_one hKpos
  have ht0 : 0 ≤ t := le_trans (le_of_lt h1K_pos) ht_lo
  have h1t_pos : 0 < 1 - t := lt_of_lt_of_le h1K_pos hp_lo
  have ht1 : t < 1 := by grind
  have hz_pos : 0 < z := by dsimp only [z]; have := div_nonneg (le_of_lt zero_lt_one) (ofNat_nonneg (2 * K)); grind
  have hz_nn : 0 ≤ z := le_of_lt hz_pos
  have hinv_nn : 0 ≤ inv z := le_of_lt (inv_pos hz_pos)
  obtain ⟨r0, hr0_odd, hr_eq⟩ := v2Nat_factor hr1
  have hr0_not3 : r0 % 3 ≠ 0 := by intro h0; apply hr3; rw [hr_eq, Nat.mul_mod, h0]; simp
  have hD_gt_D0 : 2 ^ D0_exp_t K P Q < D := by
    by_cases hle : D ≤ 2 ^ D0_exp_t K P Q
    · exfalso
      have hsq : D * D ≤ 2 ^ D0_exp_t K P Q * 2 ^ D0_exp_t K P Q := Nat.mul_le_mul hle hle
      have hpow : 2 ^ D0_exp_t K P Q * 2 ^ D0_exp_t K P Q = 2 ^ (2 * D0_exp_t K P Q) := by
        rw [← Nat.pow_add, Nat.two_mul]
      have hlt : 2 ^ (2 * D0_exp_t K P Q) < 2 ^ Q0_exp_t K P Q :=
        Nat.pow_lt_pow_right (by decide : 1 < 2) (by unfold Q0_exp_t; omega)
      have hchain : q < 2 ^ Q0_exp_t K P Q := Nat.lt_of_le_of_lt (Nat.le_trans hDsq (by rwa [hpow] at hsq)) hlt
      exact absurd hq (Nat.not_lt.mpr (Nat.le_of_lt hchain))
    · omega
  have hD_pos : 1 ≤ D := by have := pow2_pos_spf (D0_exp_t K P Q); omega
  have hblD_ge : D0_exp_t K P Q + 1 ≤ bitLenNat D := by
    have h1 := bitLenNat_mono (Nat.le_of_lt hD_gt_D0)
    rw [bitLenNat_pow2] at h1; exact h1
  have hL_ge : 2500 * K ^ 4 + 10 * Q ≤ L := by
    have hD0_def : 7500 * K ^ 4 + 30 * Q + 10 ≤ D0_exp_t K P Q := by unfold D0_exp_t; omega
    dsimp only [L]; omega
  have hK4_ge16 : 16 ≤ K ^ 4 := by
    have := Nat.pow_le_pow_left hK 4; exact Nat.le_trans (by decide : 16 ≤ 2 ^ 4) this
  have hL_ge40000 : 40000 ≤ L := by omega
  have hL4 : 4 ≤ L := by omega
  have h1ltL : 1 < 2 ^ L := by have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hL4; omega
  have hQ0_ge3P : 3 * P + 3 ≤ Q0_exp_t K P Q := by unfold Q0_exp_t D0_exp_t; omega
  have hq_ge_2Srem : 2 * S_rem P ≤ q := by
    have h1 := two_mul_Srem_le_pow2 P
    have h2 := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hQ0_ge3P
    omega
  have hqS_pos : 1 ≤ q / S_rem P := by
    have hSp : 0 < S_rem P := by unfold S_rem; omega
    exact (Nat.le_div_iff_mul_le hSp).mpr (by omega)
  have h2D_lt : 2 ^ D < 3 ^ (2 * q) := by
    have hr0_1 : 1 ≤ r0 := by omega
    have h1 : 2 ^ D ≤ 2 ^ D * r0 := Nat.le_mul_of_pos_right _ hr0_1
    rw [← hr_eq] at h1; omega
  -- Modular inverse `base` of `3^(2*q - 2)` mod `2^L` with `(base * 3^(2*q - 2) + r0) % 2^L = 0`!
  have h3odd : (3 ^ (2 * q - 2)) % 2 = 1 := by
    clear hK hP hPQ h32 ht_lo hp_lo hp_hi hq hr1 hr4 hr3 hDsq hIH hD_gt_D0 hD_pos hblD_ge hL_ge hK4_ge16 hL_ge40000 hL4 h1ltL hQ0_ge3P hq_ge_2Srem hqS_pos h2D_lt
    induction (2 * q - 2) with | zero => decide | succ k ih => rw [Nat.pow_succ, Nat.mul_mod, ih]
  obtain ⟨inv3, hinv3_odd, hinv3⟩ := exists_odd_inv_pow2 h3odd L
  let base := (2 ^ L - (r0 * inv3) % 2 ^ L) % 2 ^ L
  have hbase_odd : base % 2 = 1 := by
    have h2ev : 2 ^ L % 2 = 0 := by
      have hdiv : 2 ∣ 2 ^ L := ⟨2 ^ (L - 1), by conv => lhs; rw [show L = (L - 1) + 1 by omega]; rw [Nat.pow_succ, Nat.mul_comm]⟩
      rcases hdiv with ⟨t0, ht0'⟩; rw [ht0']; omega
    have hprod_odd : ((r0 * inv3) % 2 ^ L) % 2 = 1 := by
      have hdiv : 2 ∣ 2 ^ L := ⟨2 ^ (L - 1), by conv => lhs; rw [show L = (L - 1) + 1 by omega]; rw [Nat.pow_succ, Nat.mul_comm]⟩
      rw [Nat.mod_mod_of_dvd _ hdiv, Nat.mul_mod, hr0_odd, hinv3_odd]
    have hlt : (r0 * inv3) % 2 ^ L < 2 ^ L := Nat.mod_lt _ (pow2_pos_spf L)
    have hpos : 1 ≤ (r0 * inv3) % 2 ^ L := by omega
    have hbase_eq : base = 2 ^ L - (r0 * inv3) % 2 ^ L := Nat.mod_eq_of_lt (by omega)
    rw [hbase_eq]; omega
  have hbase_cong : (base * 3 ^ (2 * q - 2) + r0) % 2 ^ L = 0 := by
    have hlt : (r0 * inv3) % 2 ^ L < 2 ^ L := Nat.mod_lt _ (pow2_pos_spf L)
    have hsum1 : (base + r0 * inv3) % 2 ^ L = 0 := by
      dsimp only [base]
      rw [Nat.add_mod, Nat.mod_mod]
      have hpos_r : 1 ≤ (r0 * inv3) % 2 ^ L := by
        have hdiv : 2 ∣ 2 ^ L := ⟨2 ^ (L - 1), by conv => lhs; rw [show L = (L - 1) + 1 by omega]; rw [Nat.pow_succ, Nat.mul_comm]⟩
        have hodd : ((r0 * inv3) % 2 ^ L) % 2 = 1 := by rw [Nat.mod_mod_of_dvd _ hdiv, Nat.mul_mod, hr0_odd, hinv3_odd]
        omega
      rw [Nat.mod_eq_of_lt (by omega : 2 ^ L - (r0 * inv3) % 2 ^ L < 2 ^ L),
          show 2 ^ L - (r0 * inv3) % 2 ^ L + (r0 * inv3) % 2 ^ L = 2 ^ L by omega, Nat.mod_self]
    have hmul3 : ((base + r0 * inv3) * 3 ^ (2 * q - 2)) % 2 ^ L = 0 := by
      rw [Nat.mul_mod, hsum1, Nat.zero_mul, Nat.zero_mod]
    have hinv_r0 : (r0 * inv3 * 3 ^ (2 * q - 2)) % 2 ^ L = r0 % 2 ^ L := by
      rw [show r0 * inv3 * 3 ^ (2 * q - 2) = r0 * (3 ^ (2 * q - 2) * inv3) by ac_rfl,
          Nat.mul_mod, hinv3, Nat.mod_eq_of_lt h1ltL, Nat.mul_one, Nat.mod_mod]
    rw [Nat.add_mul, Nat.add_mod, hinv_r0, ← Nat.add_mod] at hmul3
    exact hmul3
  let c := inv2Pow3 (2 * q - 1)
  let B := F_tilt K P Q (q / S_rem P)
  have hB_nn : 0 ≤ B := F_tilt_nonneg _ _ _ _
  let ovConst : EReal := ofNat 9 * (ofNat 81) ^ (M + 1) * (inv z) ^ (L + 1)
  have hov_nn : 0 ≤ ovConst :=
    mul_nonneg (mul_nonneg (ofNat_nonneg 9) (pow_nonneg_spf (ofNat_nonneg 81) (M + 1))) (pow_nonneg_spf hinv_nn (L + 1))
  -- Step 1: For EVERY good `k ≤ D` with `Q * (k + shift) < P * D`:
  have hPhi_good : ∀ k, k < D + 1 → ¬ (Q * (k + shift) ≥ P * D) →
      Phi_tilt t q R c r k D ≤
        ((if k % 2 = 0 then phiGoodEven_tilt t R L base M (9 ^ (k / 2) % 2 ^ L)
          else phiGoodOdd_tilt t R L base M (9 ^ (k / 2) % 2 ^ L)) + ovConst) * B := fun k hk hgood => by
    have hgood_lt : Q * (k + (4 * M + 6)) < P * D := by dsimp only [shift] at hgood; omega
    obtain ⟨hq_step_lt, hq_rem_ge⟩ := q_rem_ge_div_Srem hP (by omega) h32 h2D_lt hgood_lt
    let τ := k / 2
    let q1 := q - τ - 1
    have hq_ne : q - τ ≠ 0 := by dsimp only [τ]; omega
    have hq1_lt : q1 < q := by dsimp only [q1]; omega
    have hq_rem_eq : q1 - 2 - 2 * M = q - (k / 2 + 2 * M + 3) := by dsimp only [q1, τ]; omega
    have h3lt2 : 3 ^ (k + shift) < 2 ^ D :=
      pow3_lt_pow2_of_mul_le (by omega) h32 hD_pos (by dsimp only [shift]; omega)
    have hr0_lt_end : r0 < 3 ^ (2 * (q1 - 2 - 2 * M)) := by
      have hexp : 2 * q = 2 * (q1 - 2 - 2 * M) + (2 * τ + 4 * M + 6) := by dsimp only [q1, τ]; omega
      have h3le : 3 ^ (2 * τ + 4 * M + 6) ≤ 3 ^ (k + shift) :=
        Nat.pow_le_pow_right (by decide : 1 ≤ 3) (by dsimp only [τ, shift]; omega)
      have hmul : r0 * 2 ^ D < 3 ^ (2 * (q1 - 2 - 2 * M)) * 2 ^ D := by
        calc r0 * 2 ^ D = 2 ^ D * r0 := Nat.mul_comm _ _
          _ = r := hr_eq.symm
          _ < 3 ^ (2 * q) := by omega
          _ = 3 ^ (2 * (q1 - 2 - 2 * M)) * 3 ^ (2 * τ + 4 * M + 6) := by rw [hexp, Nat.pow_add]
          _ ≤ 3 ^ (2 * (q1 - 2 - 2 * M)) * 3 ^ (k + shift) := Nat.mul_le_mul_left _ h3le
          _ < 3 ^ (2 * (q1 - 2 - 2 * M)) * 2 ^ D := Nat.mul_lt_mul_of_pos_left h3lt2 (pow3_pos_spf _)
      exact Nat.lt_of_mul_lt_mul_right hmul
    have hM_S0 : ∀ S0, 1 ≤ S0 →
        M_tilt t q1 R (c ^ (D + S0) * r) ≤
          (warmGood_tilt t R L base M S0 (9 ^ τ % 2 ^ L) + warmOver_tilt t R L M S0) * B := fun S0 hS0 => by
      let c1 := inv2Pow3 (2 * q1 - 1)
      let c2 := inv2Pow3 (2 * (q1 - 1) - 1)
      let c3 := inv2Pow3 (2 * (q1 - 2) - 1)
      have hc_c1 : c % 3 ^ (2 * q1) = c1 := by
        have h := inv2Pow3_mod_smaller (show 2 * q1 - 1 ≤ 2 * q - 1 by omega)
        simpa [show 2 * q1 - 1 + 1 = 2 * q1 by omega] using h
      have hc1_c2 : c1 % 3 ^ (2 * (q1 - 1)) = c2 := by
        have h := inv2Pow3_mod_smaller (show 2 * (q1 - 1) - 1 ≤ 2 * q1 - 1 by omega)
        simpa [show 2 * (q1 - 1) - 1 + 1 = 2 * (q1 - 1) by omega] using h
      have hc2_c3 : c2 % 3 ^ (2 * (q1 - 2)) = c3 := by
        have h := inv2Pow3_mod_smaller (show 2 * (q1 - 2) - 1 ≤ 2 * (q1 - 1) - 1 by omega)
        simpa [show 2 * (q1 - 2) - 1 + 1 = 2 * (q1 - 2) by omega] using h
      have hpow_mod : ∀ (a b N0 e : Nat), a % N0 = b % N0 → (a ^ e) % N0 = (b ^ e) % N0 := fun a b N0 e hab => by
        induction e with
        | zero => rfl
        | succ e ihe => rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, ihe, hab, ← Nat.mul_mod]
      have hred : M_tilt t q1 R (c ^ (D + S0) * r) = M_tilt t q1 R (c1 ^ S0 * r0) := by
        rw [← M_tilt_mod, ← M_tilt_mod (ξ := c1 ^ S0 * r0)]
        congr 1
        rw [Nat.mul_mod, hpow_mod c c1 (3 ^ (2 * q1)) (D + S0) (by rw [← hc_c1, Nat.mod_mod]),
            ← Nat.mul_mod, Nat.pow_add, Nat.mul_comm (c1 ^ D), Nat.mul_assoc, hr_eq,
            Nat.mul_mod (c1 ^ S0), inv2Pow3_pow_mul_pow2_mod (by omega : 1 ≤ 2 * q1) D r0, ← Nat.mul_mod]
      rw [hred]
      have hstep0 := M_tilt_step_le_eq0 ht0 (le_of_lt ht1) (q1 - 1) R (c1 ^ S0 * r0)
      rw [show q1 - 1 + 1 = q1 by omega, show 2 * (q1 - 1) + 2 = 2 * q1 by omega,
          show 2 * (q1 - 1) + 1 = 2 * q1 - 1 by omega] at hstep0
      refine le_trans hstep0 ?_
      unfold warmGood_tilt warmOver_tilt
      rw [EReal.add_mul, ← sumRangeR_mul_right_spf, ← sumRangeR_mul_right_spf, ← sumRangeR_add]
      apply sumRangeR_le; intro s0 _
      by_cases hs0 : s0 = 0
      · subst hs0; simp only [↓reduceIte, EReal.zero_mul, EReal.add_zero]; exact le_refl 0
      · simp only [hs0, ↓reduceIte]
        have hM1_eq : M_tilt t (q1 - 1) R (c1 ^ (s0 + 1) * (c1 ^ S0 * r0)) =
            M_tilt t (q1 - 1) R (c2 ^ (S0 + (s0 + 1)) * r0) := by
          rw [← M_tilt_mod, ← M_tilt_mod (ξ := c2 ^ (S0 + (s0 + 1)) * r0)]
          congr 1
          rw [← Nat.mul_assoc, ← Nat.pow_add, show s0 + 1 + S0 = S0 + (s0 + 1) by omega,
              Nat.mul_mod, hpow_mod c1 c2 (3 ^ (2 * (q1 - 1))) _ (by rw [← hc1_c2, Nat.mod_mod]),
              ← Nat.mul_mod]
        rw [hM1_eq]
        have hstep1 := M_tilt_step_le_eq0 ht0 (le_of_lt ht1) (q1 - 2) R (c2 ^ (S0 + (s0 + 1)) * r0)
        rw [show q1 - 2 + 1 = q1 - 1 by omega, show 2 * (q1 - 2) + 2 = 2 * (q1 - 1) by omega,
            show 2 * (q1 - 2) + 1 = 2 * (q1 - 1) - 1 by omega] at hstep1
        have hM1_le : M_tilt t (q1 - 1) R (c2 ^ (S0 + (s0 + 1)) * r0) ≤
            sumRangeR R (fun s1 =>
              if s1 = 0 then 0 else (1 - t) ^ 2 * t ^ (s1 - 1) * pairCap (2 * (q1 - 1)) s1 (c2 ^ (S0 + (s0 + 1)) * r0) *
                ((chainGood2_tilt t R L base M 2 (S0 + (s0 + 1) + (s1 + 1)) (9 ^ τ % 2 ^ L) +
                  chainOver2_tilt t R L M (S0 + (s0 + 1) + (s1 + 1))) * B)) := by
          refine le_trans hstep1 (sumRangeR_le fun s1 _ => ?_)
          split
          · exact le_refl 0
          · apply mul_le_mul_of_nonneg_left _
              (mul_nonneg (mul_nonneg (pow_nonneg_spf (le_of_lt h1t_pos) 2) (pow_nonneg_spf ht0 _)) (pairCap_nonneg _ _ _))
            have hM2_eq : M_tilt t (q1 - 2) R (c2 ^ (s1 + 1) * (c2 ^ (S0 + (s0 + 1)) * r0)) =
                M_tilt t (q1 - 2) R (c3 ^ (S0 + (s0 + 1) + (s1 + 1)) * r0) := by
              rw [← M_tilt_mod, ← M_tilt_mod (ξ := c3 ^ (S0 + (s0 + 1) + (s1 + 1)) * r0)]
              congr 1
              rw [← Nat.mul_assoc, ← Nat.pow_add, show s1 + 1 + (S0 + (s0 + 1)) = S0 + (s0 + 1) + (s1 + 1) by omega,
                  Nat.mul_mod, hpow_mod c2 c3 (3 ^ (2 * (q1 - 2))) _ (by rw [← hc2_c3, Nat.mod_mod]),
                  ← Nat.mul_mod]
            rw [hM2_eq]
            have hcong_ch : (base * 3 ^ (2 * (q1 - 2 + 2 + τ)) + r0) % 2 ^ L = 0 := by
              simpa [show q1 - 2 + 2 + τ = q - 1 by dsimp only [q1]; omega,
                     show 2 * (q - 1) = 2 * q - 2 by omega] using hbase_cong
            exact M_tilt_le_chain2_tilt ht0 (le_of_lt ht1) hr0_not3 hB_nn M (q1 - 2) 2
              (S0 + (s0 + 1) + (s1 + 1)) τ (by omega) (by omega) hcong_ch hr0_lt_end
              (fun ξ' hξ' => le_trans (hIH _ (by omega) ξ' hξ')
                (F_tilt_anti (by omega) hqS_pos (by rw [hq_rem_eq]; exact hq_rem_ge)))
        refine le_trans (mul_le_mul_of_nonneg_left hM1_le
          (mul_nonneg (mul_nonneg (pow_nonneg_spf (le_of_lt h1t_pos) 2) (pow_nonneg_spf ht0 _)) (pairCap_nonneg _ _ _))) ?_
        have hdist : (1 - t) ^ 2 * t ^ (s0 - 1) * pairCap (2 * q1) s0 (c1 ^ S0 * r0) *
              sumRangeR R (fun s1 =>
                if s1 = 0 then 0 else (1 - t) ^ 2 * t ^ (s1 - 1) * pairCap (2 * (q1 - 1)) s1 (c2 ^ (S0 + (s0 + 1)) * r0) *
                  ((chainGood2_tilt t R L base M 2 (S0 + (s0 + 1) + (s1 + 1)) (9 ^ τ % 2 ^ L) +
                    chainOver2_tilt t R L M (S0 + (s0 + 1) + (s1 + 1))) * B)) =
            (1 - t) ^ 2 * t ^ (s0 - 1) * pairCap (2 * q1) s0 (c1 ^ S0 * r0) *
              sumRangeR R (fun s1 =>
                if s1 = 0 then 0 else (1 - t) ^ 2 * t ^ (s1 - 1) * pairCap (2 * (q1 - 1)) s1 (c2 ^ (S0 + (s0 + 1)) * r0) *
                  chainGood2_tilt t R L base M 2 (S0 + (s0 + 1) + (s1 + 1)) (9 ^ τ % 2 ^ L)) * B +
            (1 - t) ^ 2 * t ^ (s0 - 1) * pairCap (2 * q1) s0 (c1 ^ S0 * r0) *
              sumRangeR R (fun s1 =>
                if s1 = 0 then 0 else (1 - t) ^ 2 * t ^ (s1 - 1) * pairCap (2 * (q1 - 1)) s1 (c2 ^ (S0 + (s0 + 1)) * r0) *
                  chainOver2_tilt t R L M (S0 + (s0 + 1) + (s1 + 1))) * B := by
          have hinner : sumRangeR R (fun s1 =>
                if s1 = 0 then 0 else (1 - t) ^ 2 * t ^ (s1 - 1) * pairCap (2 * (q1 - 1)) s1 (c2 ^ (S0 + (s0 + 1)) * r0) *
                  ((chainGood2_tilt t R L base M 2 (S0 + (s0 + 1) + (s1 + 1)) (9 ^ τ % 2 ^ L) +
                    chainOver2_tilt t R L M (S0 + (s0 + 1) + (s1 + 1))) * B)) =
              (sumRangeR R (fun s1 =>
                if s1 = 0 then 0 else (1 - t) ^ 2 * t ^ (s1 - 1) * pairCap (2 * (q1 - 1)) s1 (c2 ^ (S0 + (s0 + 1)) * r0) *
                  chainGood2_tilt t R L base M 2 (S0 + (s0 + 1) + (s1 + 1)) (9 ^ τ % 2 ^ L)) +
               sumRangeR R (fun s1 =>
                if s1 = 0 then 0 else (1 - t) ^ 2 * t ^ (s1 - 1) * pairCap (2 * (q1 - 1)) s1 (c2 ^ (S0 + (s0 + 1)) * r0) *
                  chainOver2_tilt t R L M (S0 + (s0 + 1) + (s1 + 1)))) * B := by
            rw [← sumRangeR_add, ← sumRangeR_mul_right_spf]
            apply sumRangeR_congr; intro s1 _; split
            · rw [EReal.add_zero, EReal.zero_mul]
            · grind
          rw [hinner]; grind
        rw [hdist]
        apply EReal.add_le_add
        · apply mul_le_mul_of_nonneg_right _ hB_nn
          exact mul_le_mul
            (mul_le_mul_of_nonneg_left (pairCap_le_ofNat _ _ _) (mul_nonneg (pow_nonneg_spf (le_of_lt h1t_pos) 2) (pow_nonneg_spf ht0 _)))
            (sumRangeR_le fun s1 _ => by
              split
              · exact le_refl 0
              · exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (pairCap_le_ofNat _ _ _) (mul_nonneg (pow_nonneg_spf (le_of_lt h1t_pos) 2) (pow_nonneg_spf ht0 _)))
                  (chainGood2_tilt_nonneg ht0 (le_of_lt ht1) _ _ _ _ _ _ _))
            (sumRangeR_nonneg fun s1 _ => by
              split
              · exact le_refl 0
              · exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg_spf (le_of_lt h1t_pos) 2) (pow_nonneg_spf ht0 _)) (pairCap_nonneg _ _ _))
                  (chainGood2_tilt_nonneg ht0 (le_of_lt ht1) _ _ _ _ _ _ _))
            (mul_nonneg (mul_nonneg (pow_nonneg_spf (le_of_lt h1t_pos) 2) (pow_nonneg_spf ht0 _)) (ofNat_nonneg _))
        · apply mul_le_mul_of_nonneg_right _ hB_nn
          exact mul_le_mul
            (mul_le_mul_of_nonneg_left (pairCap_le_ofNat _ _ _) (mul_nonneg (pow_nonneg_spf (le_of_lt h1t_pos) 2) (pow_nonneg_spf ht0 _)))
            (sumRangeR_le fun s1 _ => by
              split
              · exact le_refl 0
              · exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (pairCap_le_ofNat _ _ _) (mul_nonneg (pow_nonneg_spf (le_of_lt h1t_pos) 2) (pow_nonneg_spf ht0 _)))
                  (chainOver2_tilt_nonneg ht0 (le_of_lt ht1) _ _ _ _))
            (sumRangeR_nonneg fun s1 _ => by
              split
              · exact le_refl 0
              · exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg_spf (le_of_lt h1t_pos) 2) (pow_nonneg_spf ht0 _)) (pairCap_nonneg _ _ _))
                  (chainOver2_tilt_nonneg ht0 (le_of_lt ht1) _ _ _ _))
            (mul_nonneg (mul_nonneg (pow_nonneg_spf (le_of_lt h1t_pos) 2) (pow_nonneg_spf ht0 _)) (ofNat_nonneg _))
    have hq_ne' : q - k / 2 ≠ 0 := hq_ne
    unfold Phi_tilt
    by_cases hev : k % 2 = 0
    · simp only [hev, ↓reduceIte]
      unfold G_tilt H_tilt; simp only [hq_ne', ↓reduceIte]
      have h1 : sumRangeR R (fun a1 => (1 - t) * t ^ a1 *
            sumRangeR R (fun a2 => (1 - t) * t ^ a2 * M_tilt t q1 R (c ^ (D + a1 + 1 + a2 + 1) * r))) ≤
          (phiGoodEven_tilt t R L base M (9 ^ τ % 2 ^ L) +
           sumRangeR R (fun a1 => (1 - t) * t ^ a1 *
             sumRangeR R (fun a2 => (1 - t) * t ^ a2 * warmOver_tilt t R L M (a1 + 1 + (a2 + 1))))) * B := by
        unfold phiGoodEven_tilt
        rw [EReal.add_mul, ← sumRangeR_mul_right_spf, ← sumRangeR_mul_right_spf, ← sumRangeR_add]
        apply sumRangeR_le; intro a1 _
        have hR1 : (1 - t) * t ^ a1 *
              sumRangeR R (fun a2 => (1 - t) * t ^ a2 * warmGood_tilt t R L base M (a1 + 1 + (a2 + 1)) (9 ^ τ % 2 ^ L)) * B +
            (1 - t) * t ^ a1 *
              sumRangeR R (fun a2 => (1 - t) * t ^ a2 * warmOver_tilt t R L M (a1 + 1 + (a2 + 1))) * B =
            (1 - t) * t ^ a1 *
              sumRangeR R (fun a2 => (1 - t) * t ^ a2 *
                ((warmGood_tilt t R L base M (a1 + 1 + (a2 + 1)) (9 ^ τ % 2 ^ L) + warmOver_tilt t R L M (a1 + 1 + (a2 + 1))) * B)) := by
          have h2 : sumRangeR R (fun a2 => (1 - t) * t ^ a2 *
                ((warmGood_tilt t R L base M (a1 + 1 + (a2 + 1)) (9 ^ τ % 2 ^ L) + warmOver_tilt t R L M (a1 + 1 + (a2 + 1))) * B)) =
              (sumRangeR R (fun a2 => (1 - t) * t ^ a2 * warmGood_tilt t R L base M (a1 + 1 + (a2 + 1)) (9 ^ τ % 2 ^ L)) +
               sumRangeR R (fun a2 => (1 - t) * t ^ a2 * warmOver_tilt t R L M (a1 + 1 + (a2 + 1)))) * B := by
            rw [← sumRangeR_add, ← sumRangeR_mul_right_spf]
            exact sumRangeR_congr fun a2 _ => by grind
          rw [h2]; grind
        rw [hR1]
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg (le_of_lt h1t_pos) (pow_nonneg_spf ht0 _))
        apply sumRangeR_le; intro a2 _
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg (le_of_lt h1t_pos) (pow_nonneg_spf ht0 _))
        have hS := hM_S0 (a1 + 1 + (a2 + 1)) (by omega)
        rwa [show D + (a1 + 1 + (a2 + 1)) = D + a1 + 1 + a2 + 1 by omega] at hS
      refine le_trans h1 (mul_le_mul_of_nonneg_right (EReal.add_le_add (le_refl _) ?_) hB_nn)
      have hov : sumRangeR R (fun a1 => (1 - t) * t ^ a1 *
            sumRangeR R (fun a2 => (1 - t) * t ^ a2 * warmOver_tilt t R L M (a1 + 1 + (a2 + 1)))) ≤
          sumRangeR R (fun a1 => (1 - t) * t ^ a1 * z ^ (a1 + 1)) *
          sumRangeR R (fun a2 => (1 - t) * t ^ a2 * z ^ (a2 + 1)) *
          ((ofNat 81) ^ (M + 1) * (inv z) ^ (L + 1)) := by
        have h2 : sumRangeR R (fun a1 => (1 - t) * t ^ a1 *
              sumRangeR R (fun a2 => (1 - t) * t ^ a2 * warmOver_tilt t R L M (a1 + 1 + (a2 + 1)))) ≤
            sumRangeR R (fun a1 => (1 - t) * t ^ a1 * z ^ (a1 + 1) *
              (sumRangeR R (fun a2 => (1 - t) * t ^ a2 * z ^ (a2 + 1)) *
                ((ofNat 81) ^ (M + 1) * (inv z) ^ (L + 1)))) := by
          apply sumRangeR_le; intro a1 _
          have hinner : sumRangeR R (fun a2 => (1 - t) * t ^ a2 * warmOver_tilt t R L M (a1 + 1 + (a2 + 1))) ≤
              z ^ (a1 + 1) * (sumRangeR R (fun a2 => (1 - t) * t ^ a2 * z ^ (a2 + 1)) *
                ((ofNat 81) ^ (M + 1) * (inv z) ^ (L + 1))) := by
            rw [← sumRangeR_mul_right_spf, ← sumRangeR_mul_left]
            apply sumRangeR_le; intro a2 _
            have h := mul_le_mul_of_nonneg_left (warmOver_tilt_le hK ht0 hp_lo R L M (a1 + 1 + (a2 + 1)))
              (mul_nonneg (le_of_lt h1t_pos) (pow_nonneg_spf ht0 a2))
            rw [pow_add_spf] at h; grind
          have hm := mul_le_mul_of_nonneg_left hinner (mul_nonneg (le_of_lt h1t_pos) (pow_nonneg_spf ht0 a1))
          grind
        refine le_trans h2 ?_
        rw [sumRangeR_mul_right_spf]; grind
      refine le_trans hov ?_
      have hg := geom_tilt_mgf_le_three hK ht0 hp_lo R
      have hgnn : 0 ≤ sumRangeR R (fun a => (1 - t) * t ^ a * z ^ (a + 1)) :=
        sumRangeR_nonneg fun a _ => mul_nonneg (mul_nonneg (le_of_lt h1t_pos) (pow_nonneg_spf ht0 _)) (pow_nonneg_spf hz_nn _)
      have h9 : (3 : EReal) * 3 = ofNat 9 := by change ofNat 3 * ofNat 3 = ofNat 9; rw [← ofNat_mul]
      have hprod := mul_le_mul hg hg hgnn (ofNat_nonneg 3)
      rw [h9] at hprod
      have hm := mul_le_mul_of_nonneg_right hprod
        (mul_nonneg (pow_nonneg_spf (ofNat_nonneg 81) (M + 1)) (pow_nonneg_spf hinv_nn (L + 1)))
      dsimp only [ovConst]; grind
    · simp only [hev, ↓reduceIte]
      unfold H_tilt; simp only [hq_ne', ↓reduceIte]
      have h1 : sumRangeR R (fun a => (1 - t) * t ^ a * M_tilt t q1 R (c ^ (D + a + 1) * r)) ≤
          (phiGoodOdd_tilt t R L base M (9 ^ τ % 2 ^ L) +
           sumRangeR R (fun a => (1 - t) * t ^ a * warmOver_tilt t R L M (a + 1))) * B := by
        unfold phiGoodOdd_tilt
        rw [EReal.add_mul, ← sumRangeR_mul_right_spf, ← sumRangeR_mul_right_spf, ← sumRangeR_add]
        apply sumRangeR_le; intro a _
        have hR1 : (1 - t) * t ^ a * warmGood_tilt t R L base M (a + 1) (9 ^ τ % 2 ^ L) * B +
            (1 - t) * t ^ a * warmOver_tilt t R L M (a + 1) * B =
            (1 - t) * t ^ a * ((warmGood_tilt t R L base M (a + 1) (9 ^ τ % 2 ^ L) + warmOver_tilt t R L M (a + 1)) * B) := by grind
        rw [hR1]
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg (le_of_lt h1t_pos) (pow_nonneg_spf ht0 a))
        have hS := hM_S0 (a + 1) (by omega)
        rwa [show D + (a + 1) = D + a + 1 by omega] at hS
      refine le_trans h1 (mul_le_mul_of_nonneg_right (EReal.add_le_add (le_refl _) ?_) hB_nn)
      have hov : sumRangeR R (fun a => (1 - t) * t ^ a * warmOver_tilt t R L M (a + 1)) ≤
          sumRangeR R (fun a => (1 - t) * t ^ a * z ^ (a + 1)) *
            ((ofNat 81) ^ (M + 1) * (inv z) ^ (L + 1)) := by
        rw [← sumRangeR_mul_right_spf]
        apply sumRangeR_le; intro a _
        have h := mul_le_mul_of_nonneg_left (warmOver_tilt_le hK ht0 hp_lo R L M (a + 1))
          (mul_nonneg (le_of_lt h1t_pos) (pow_nonneg_spf ht0 a))
        grind
      refine le_trans hov ?_
      have hg : sumRangeR R (fun a => (1 - t) * t ^ a * z ^ (a + 1)) ≤ ofNat 9 :=
        le_trans (geom_tilt_mgf_le_three hK ht0 hp_lo R) (ofNat_le_iff.mpr (by decide : 3 ≤ 9))
      have hm := mul_le_mul_of_nonneg_right hg
        (mul_nonneg (pow_nonneg_spf (ofNat_nonneg 81) (M + 1)) (pow_nonneg_spf hinv_nn (L + 1)))
      dsimp only [ovConst]; grind
  -- Step 2: Unroll `M_tilt t q R r` to `D` via `M_tilt_pascal_unroll`, split bulk vs Chernoff tail!
  refine le_trans (M_tilt_pascal_unroll ht0 (le_of_lt ht1) q R r D) ?_
  have hPhi_le1 : ∀ k, Phi_tilt t q R c r k D ≤ 1 := fun k => by
    unfold Phi_tilt; split
    · unfold G_tilt; split
      · exact le_refl 1
      · refine le_trans (sumRangeR_le fun a1 _ => ?_) (sumRangeR_geom_tilt_le_one ht0 ht1 R)
        have hH1 : H_tilt t (q - k / 2) R c r (D + a1 + 1) ≤ 1 := by
          unfold H_tilt; split
          · exact le_refl 1
          · refine le_trans (sumRangeR_le fun a2 _ => ?_) (sumRangeR_geom_tilt_le_one ht0 ht1 R)
            have h := mul_le_mul_of_nonneg_left (M_tilt_le_one ht0 ht1 (q - k / 2 - 1) R (c ^ (D + a1 + 1 + a2 + 1) * r))
              (mul_nonneg (le_of_lt h1t_pos) (pow_nonneg_spf ht0 a2))
            rwa [EReal.mul_one] at h
        have h := mul_le_mul_of_nonneg_left hH1 (mul_nonneg (le_of_lt h1t_pos) (pow_nonneg_spf ht0 a1))
        rwa [EReal.mul_one] at h
    · unfold H_tilt; split
      · exact le_refl 1
      · refine le_trans (sumRangeR_le fun a _ => ?_) (sumRangeR_geom_tilt_le_one ht0 ht1 R)
        have h := mul_le_mul_of_nonneg_left (M_tilt_le_one ht0 ht1 (q - k / 2 - 1) R (c ^ (D + a + 1) * r))
          (mul_nonneg (le_of_lt h1t_pos) (pow_nonneg_spf ht0 a))
        rwa [EReal.mul_one] at h
  have hsplit_tail : sumRangeR (D + 1) (fun k =>
        ofNat (binomNat D k) * (1 - t) ^ k * t ^ (D - k) * Phi_tilt t q R c r k D) ≤
      (sumRangeR (D + 1) (fun k => ofNat (binomNat D k) * (1 - t) ^ k * t ^ (D - k) *
          (if k % 2 = 0 then phiGoodEven_tilt t R L base M (9 ^ (k / 2) % 2 ^ L)
           else phiGoodOdd_tilt t R L base M (9 ^ (k / 2) % 2 ^ L))) +
       ovConst) * B +
      sumRangeR (D + 1) (fun k => if Q * (k + shift) ≥ P * D then ofNat (binomNat D k) * (1 - t) ^ k * t ^ (D - k) else 0) := by
    have htot1 : sumRangeR (D + 1) (fun k => ofNat (binomNat D k) * (1 - t) ^ k * t ^ (D - k)) = 1 :=
      binom_tilt_sum_one_stf t D
    have hov_sum : ovConst = sumRangeR (D + 1) (fun k => ofNat (binomNat D k) * (1 - t) ^ k * t ^ (D - k) * ovConst) := by
      rw [sumRangeR_mul_right_spf, htot1, EReal.one_mul]
    conv => rhs; lhs; lhs; rhs; rw [hov_sum]
    rw [← sumRangeR_add, ← sumRangeR_mul_right_spf, ← sumRangeR_add]
    apply sumRangeR_le; intro k hk
    have hcoeff_nn : 0 ≤ ofNat (binomNat D k) * (1 - t) ^ k * t ^ (D - k) :=
      mul_nonneg (mul_nonneg (ofNat_nonneg _) (pow_nonneg_spf (le_of_lt h1t_pos) k)) (pow_nonneg_spf ht0 _)
    have hpg_nn : 0 ≤ (if k % 2 = 0 then phiGoodEven_tilt t R L base M (9 ^ (k / 2) % 2 ^ L)
        else phiGoodOdd_tilt t R L base M (9 ^ (k / 2) % 2 ^ L)) := by
      split
      · exact phiGoodEven_tilt_nonneg ht0 (le_of_lt ht1) _ _ _ _ _
      · exact phiGoodOdd_tilt_nonneg ht0 (le_of_lt ht1) _ _ _ _ _
    by_cases hbad : Q * (k + shift) ≥ P * D
    · simp only [hbad, ↓reduceIte]
      have hle1 := mul_le_mul_of_nonneg_left (hPhi_le1 k) hcoeff_nn
      rw [EReal.mul_one] at hle1
      have hbulk_nn : 0 ≤ (ofNat (binomNat D k) * (1 - t) ^ k * t ^ (D - k) *
          (if k % 2 = 0 then phiGoodEven_tilt t R L base M (9 ^ (k / 2) % 2 ^ L)
           else phiGoodOdd_tilt t R L base M (9 ^ (k / 2) % 2 ^ L)) +
          ofNat (binomNat D k) * (1 - t) ^ k * t ^ (D - k) * ovConst) * B :=
        mul_nonneg (by have := mul_nonneg hcoeff_nn hpg_nn; have := mul_nonneg hcoeff_nn hov_nn; grind) hB_nn
      grind
    · simp only [hbad, ↓reduceIte, EReal.add_zero]
      have hg := hPhi_good k hk hbad
      have hm := mul_le_mul_of_nonneg_left hg hcoeff_nn
      grind
  refine le_trans hsplit_tail ?_
  -- Step 3: Bound the bulk sum by grouping `k % 2^(L - 2)` + `binom_tilt_mod_pow2_uniform` + `sumRangeR_pow9_bij`!
  have hbulk_bd : sumRangeR (D + 1) (fun k => ofNat (binomNat D k) * (1 - t) ^ k * t ^ (D - k) *
        (if k % 2 = 0 then phiGoodEven_tilt t R L base M (9 ^ (k / 2) % 2 ^ L)
         else phiGoodOdd_tilt t R L base M (9 ^ (k / 2) % 2 ^ L))) ≤
      (1 - 1 / ofNat (50 * K ^ 3)) ^ M + ((1 : EReal) / 2) ^ (L + 2) := by
    let Pm := 2 ^ (L - 2)
    let Hm := 2 ^ (L - 3)
    have hP_eq : Pm = 2 * Hm := by
      dsimp only [Pm, Hm]; conv => lhs; rw [show L - 2 = (L - 3) + 1 by omega]; rw [Nat.pow_succ, Nat.mul_comm]
    have hP_pos : 0 < Pm := pow2_pos_spf (L - 2)
    have hH_pos : 0 < Hm := pow2_pos_spf (L - 3)
    have h9per : ∀ k, 9 ^ (k / 2) % 2 ^ L = 9 ^ ((k % Pm) / 2) % 2 ^ L := fun k => by
      obtain ⟨m0, _, hm0⟩ := pow9_two_pow_lte (L - 3)
      have h9H : 9 ^ Hm % 2 ^ L = 1 := by
        dsimp only [Hm]; have hL3 : L - 3 + 3 = L := by omega
        rw [hm0, hL3, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1ltL]
      have h9Hpow : ∀ u, 9 ^ (Hm * u) % 2 ^ L = 1 := fun u => by
        rw [Nat.pow_mul, Nat.pow_mod, h9H, Nat.one_pow]; exact Nat.mod_eq_of_lt h1ltL
      have hdiv_k : k / 2 = Hm * (k / Pm) + (k % Pm) / 2 := by
        have h1 : Pm * (k / Pm) + k % Pm = k := Nat.div_add_mod k Pm
        have h2 : Pm * (k / Pm) = 2 * (Hm * (k / Pm)) := by rw [hP_eq, Nat.mul_assoc]
        omega
      rw [hdiv_k, Nat.pow_add, Nat.mul_mod, h9Hpow (k / Pm), Nat.one_mul, Nat.mod_mod]
    have hpar : ∀ k, k % 2 = (k % Pm) % 2 := fun k => by
      have hdiv2 : 2 ∣ Pm := ⟨Hm, hP_eq⟩
      exact (Nat.mod_mod_of_dvd k hdiv2).symm
    let val : Nat → EReal := fun u =>
      if u % 2 = 0 then phiGoodEven_tilt t R L base M (9 ^ (u / 2) % 2 ^ L)
      else phiGoodOdd_tilt t R L base M (9 ^ (u / 2) % 2 ^ L)
    have hval_nn : ∀ u, 0 ≤ val u := fun u => by
      dsimp only [val]; split
      · exact phiGoodEven_tilt_nonneg ht0 (le_of_lt ht1) _ _ _ _ _
      · exact phiGoodOdd_tilt_nonneg ht0 (le_of_lt ht1) _ _ _ _ _
    have hval_le1 : ∀ u, val u ≤ 1 := fun u => by
      dsimp only [val]; split
      · exact phiGoodEven_tilt_le_one ht0 ht1 _ _ _ _ _
      · exact phiGoodOdd_tilt_le_one ht0 ht1 _ _ _ _ _
    have hcongr_val : sumRangeR (D + 1) (fun k => ofNat (binomNat D k) * (1 - t) ^ k * t ^ (D - k) *
          (if k % 2 = 0 then phiGoodEven_tilt t R L base M (9 ^ (k / 2) % 2 ^ L)
           else phiGoodOdd_tilt t R L base M (9 ^ (k / 2) % 2 ^ L))) =
        sumRangeR (D + 1) (fun k => ofNat (binomNat D k) * (1 - t) ^ k * t ^ (D - k) * val (k % Pm)) :=
      sumRangeR_congr fun k _ => by dsimp only [val]; rw [h9per k, ← hpar k]
    rw [hcongr_val]
    let Au := K * K * 4 ^ (L - 2)
    have hAu_pos : 1 ≤ Au := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.pow_pos (by decide))
    have h4t_ge : 1 / ofNat Au ≤ 4 * t * (1 - t) / ofNat (4 ^ (L - 2)) := by
      have h1K_nn : (0 : EReal) ≤ 1 / ofNat K := le_of_lt h1K_pos
      have htp : 1 / ofNat (K * K) ≤ t * (1 - t) := by
        rw [inv_ofNat_mul_stf (by omega) (by omega)]
        exact mul_le_mul ht_lo hp_lo h1K_nn ht0
      have htp4 : 1 / ofNat (K * K) ≤ 4 * t * (1 - t) := by
        have hnn : 0 ≤ t * (1 - t) := mul_nonneg ht0 (le_of_lt h1t_pos)
        have : t * (1 - t) ≤ 4 * (t * (1 - t)) := by grind
        grind
      have hm := mul_le_mul_of_nonneg_right htp4 (div_nonneg (le_of_lt zero_lt_one) (ofNat_nonneg (4 ^ (L - 2))))
      dsimp only [Au]
      rw [inv_ofNat_mul_stf (Nat.mul_pos (by omega) (by omega)) (Nat.pow_pos (by decide : 0 < 4))]
      simp only [div_eq_mul_inv] at hm ⊢; grind
    have hρ_le : 1 - 4 * t * (1 - t) / ofNat (4 ^ (L - 2)) ≤ 1 - 1 / ofNat Au := by grind
    have hρ_nn : 0 ≤ 1 - 4 * t * (1 - t) / ofNat (4 ^ (L - 2)) := by
      have h4t1 : 4 * t * (1 - t) ≤ 1 := by have := sq_nonneg (2 * t - 1); grind
      have hdiv : 4 * t * (1 - t) / ofNat (4 ^ (L - 2)) ≤ 1 := by
        rw [div_le_iff (ofNat_pos (Nat.pow_pos (by decide))), EReal.one_mul]
        exact le_trans h4t1 (ofNat_le_iff.mpr (Nat.pow_pos (by decide)))
      grind
    have huni : sumRangeR (D + 1) (fun k => ofNat (binomNat D k) * (1 - t) ^ k * t ^ (D - k) * val (k % Pm)) ≤
        (1 / ofNat Pm) * sumRangeR Pm val + ofNat Pm * (1 - 1 / ofNat Au) ^ (D / 2) := by
      have hbu := binom_tilt_mod_pow2_uniform ht0 (le_of_lt ht1) (L := L - 2) (by omega) D
        (fun r _ => hval_nn r) (fun r _ => hval_le1 r)
      have hpow_mono := mul_le_mul_of_nonneg_left (pow_mono_spf hρ_nn hρ_le (D / 2)) (ofNat_nonneg Pm)
      have hdiv_eq : inv (ofNat Pm) = 1 / ofNat Pm := by rw [div_eq_mul_inv, EReal.one_mul]
      dsimp only [Pm] at hdiv_eq hpow_mono ⊢
      rw [hdiv_eq] at hbu
      exact le_trans hbu (EReal.add_le_add (le_refl _) hpow_mono)
    refine le_trans huni (EReal.add_le_add ?_ ?_)
    · have hsplit_par : sumRangeR Pm val =
          sumRangeR Hm (fun s => phiGoodEven_tilt t R L base M (9 ^ s % 2 ^ L)) +
          sumRangeR Hm (fun s => phiGoodOdd_tilt t R L base M (9 ^ s % 2 ^ L)) := by
        rw [hP_eq, show 2 * Hm = Hm * 2 by omega, sumRangeR_mul_split_ssf]
        rw [sumRangeR_succ, sumRangeR_succ, sumRangeR_zero, EReal.zero_add]
        congr 1
        · apply sumRangeR_congr; intro s _; dsimp only [val]
          have h0 : (0 + 2 * s) % 2 = 0 := by omega
          have hd : (0 + 2 * s) / 2 = s := by omega
          simp only [h0, hd, ↓reduceIte]
        · apply sumRangeR_congr; intro s _; dsimp only [val]
          have h1 : (1 + 2 * s) % 2 ≠ 0 := by omega
          have hd : (1 + 2 * s) / 2 = s := by omega
          simp only [h1, hd, ↓reduceIte]
      rw [hsplit_par]
      have hL3 : L - 3 + 3 = L := by omega
      have hbijE : sumRangeR Hm (fun s => phiGoodEven_tilt t R L base M (9 ^ s % 2 ^ L)) =
          sumRangeR Hm (fun u => phiGoodEven_tilt t R L base M (8 * u + 1)) := by
        have h1 := sumRangeR_pow9_bij (L - 3) (fun x => phiGoodEven_tilt t R L base M x)
        rwa [hL3] at h1
      have hbijO : sumRangeR Hm (fun s => phiGoodOdd_tilt t R L base M (9 ^ s % 2 ^ L)) =
          sumRangeR Hm (fun u => phiGoodOdd_tilt t R L base M (8 * u + 1)) := by
        have h1 := sumRangeR_pow9_bij (L - 3) (fun x => phiGoodOdd_tilt t R L base M x)
        rwa [hL3] at h1
      rw [hbijE, hbijO]
      have hsum_le : sumRangeR Hm (fun u => phiGoodEven_tilt t R L base M (8 * u + 1)) +
            sumRangeR Hm (fun u => phiGoodOdd_tilt t R L base M (8 * u + 1)) ≤
          ofNat Pm * (1 - 1 / ofNat (50 * K ^ 3)) ^ M := by
        have h := EReal.add_le_add (phiGoodEven_tilt_avg_le (R := R) (M := M) hK ht_lo hp_lo hbase_odd hL4)
          (phiGoodOdd_tilt_avg_le (R := R) (M := M) hK ht_lo hp_lo hbase_odd hL4)
        have hP2H : ofNat Pm = ofNat Hm + ofNat Hm := by rw [← ofNat_add, hP_eq, Nat.two_mul]
        rw [hP2H]; grind
      have hm := mul_le_mul_of_nonneg_left hsum_le (div_nonneg (le_of_lt zero_lt_one) (ofNat_nonneg Pm))
      have hcP := mul_inv_cancel (ne_of_lt (ofNat_pos hP_pos)).symm
      have hR : 1 / ofNat Pm * (ofNat Pm * (1 - 1 / ofNat (50 * K ^ 3)) ^ M) = (1 - 1 / ofNat (50 * K ^ 3)) ^ M := by
        rw [div_eq_mul_inv]; grind
      rwa [hR] at hm
    · -- DFT uniformization error: `2^(L - 2) * (1 - 1 / Au)^(D / 2) ≤ (1 / 2)^(L + 2)`!
      have hbase_nn : (0 : EReal) ≤ 1 - 1 / ofNat Au := le_trans hρ_nn hρ_le
      have hbase_le1 : (1 : EReal) - 1 / ofNat Au ≤ 1 := by
        have := div_nonneg (le_of_lt zero_lt_one) (ofNat_nonneg Au); grind
      have h2LAu : (2 * L) * Au ≤ D / 2 := by
        have hD_lb : 2 ^ (3 * L - 1) ≤ D := by
          have h1 := pow2_bitLenNat_sub_one_le hD_pos
          have h2 : 3 * L - 1 ≤ bitLenNat D - 1 := by dsimp only [L]; omega
          exact Nat.le_trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2) h2) h1
        have h4eq : 4 ^ (L - 2) = 2 ^ (2 * L - 4) := by
          rw [show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_mul]; congr 1; omega
        have hKle : K ≤ 2 ^ K := by
          have haux : ∀ n, n ≤ 2 ^ n := fun n => by
            induction n with | zero => decide | succ m ihm => rw [Nat.pow_succ]; have := pow2_pos_spf m; omega
          exact haux K
        have hK2 : K * K ≤ 2 ^ (2 * K) := by
          have := Nat.mul_le_mul hKle hKle; rwa [← Nat.pow_add, ← Nat.two_mul] at this
        have h2L_le : 2 * L ≤ 2 ^ (L / 2 + 2) := by
          have haux : ∀ n : Nat, 2 ≤ n → 4 * n + 2 ≤ 2 ^ (n + 2) := fun n hn => by
            induction n with
            | zero => omega
            | succ n ihn =>
              by_cases h2 : n < 2
              · have h1 : n = 1 := by omega
                subst h1; decide
              · have := ihn (by omega); rw [Nat.pow_succ]; omega
          have h := haux (L / 2) (by omega)
          omega
        have hK_small : 2 * K ≤ L / 2 := by
          have h1 : K ≤ K ^ 4 := by
            have hK2' : K ≤ K * K := Nat.le_mul_of_pos_right K (by omega)
            have hK4' : K * K ≤ K ^ 4 := by
              rw [show (4 : Nat) = 2 + 2 by decide, Nat.pow_add, Nat.pow_two]
              exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) (by omega))
            omega
          omega
        have hprod1 : (2 * L) * (K * K) ≤ 2 ^ (L + 2) := by
          have hm := Nat.mul_le_mul h2L_le hK2
          rw [← Nat.pow_add] at hm
          exact Nat.le_trans hm (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega))
        have hprod2 : (2 * L) * Au ≤ 2 ^ (3 * L - 2) := by
          dsimp only [Au]; rw [h4eq, ← Nat.mul_assoc]
          have hm := Nat.mul_le_mul_right (2 ^ (2 * L - 4)) hprod1
          rw [← Nat.pow_add, show L + 2 + (2 * L - 4) = 3 * L - 2 by omega] at hm
          exact hm
        have hhalfD : 2 ^ (3 * L - 2) ≤ D / 2 := by
          have h2 : 2 * 2 ^ (3 * L - 2) = 2 ^ (3 * L - 1) := by
            conv => rhs; rw [show 3 * L - 1 = (3 * L - 2) + 1 by omega]
            rw [Nat.pow_succ, Nat.mul_comm]
          omega
        exact Nat.le_trans hprod2 hhalfD
      have hpow_le : (1 - 1 / ofNat Au) ^ (D / 2) ≤ ((1 : EReal) / 2) ^ (2 * L) := by
        have hsp : (1 - 1 / ofNat Au) ^ (D / 2) =
            (1 - 1 / ofNat Au) ^ (Au * (2 * L)) * (1 - 1 / ofNat Au) ^ (D / 2 - Au * (2 * L)) := by
          rw [← pow_add_spf]; congr 1; rw [Nat.mul_comm Au (2 * L)]; omega
        rw [hsp]
        have hrem1 : (1 - 1 / ofNat Au) ^ (D / 2 - Au * (2 * L)) ≤ 1 := by
          conv => rhs; rw [← one_pow_spf (D / 2 - Au * (2 * L))]
          exact pow_mono_spf hbase_nn hbase_le1 _
        have h1 := mul_le_mul_of_nonneg_left hrem1 (pow_nonneg_spf hbase_nn (Au * (2 * L)))
        rw [EReal.mul_one] at h1
        refine le_trans h1 ?_
        rw [pow_mul_spf]
        exact pow_mono_spf (pow_nonneg_spf hbase_nn Au) (one_sub_inv_pow_self_le_half hAu_pos) (2 * L)
      refine le_trans (mul_le_mul_of_nonneg_left hpow_le (ofNat_nonneg Pm)) ?_
      have hP_half : ofNat Pm * ((1 : EReal) / 2) ^ (2 * L) = ((1 : EReal) / 2) ^ (L + 2) := by
        have h2e : (2 : EReal) = ofNat 2 := rfl
        have hsp : ((1 : EReal) / 2) ^ (2 * L) = ((1 : EReal) / 2) ^ (L - 2) * ((1 : EReal) / 2) ^ (L + 2) := by
          rw [← pow_add_spf]; congr 1; omega
        have hc : ofNat Pm * ((1 : EReal) / 2) ^ (L - 2) = 1 := by
          dsimp only [Pm]
          have h2p : (0 : EReal) < 2 := ofNat_pos (by decide : 0 < 2)
          rw [ofNat_pow_spf 2 (L - 2), ← mul_pow_spf, div_eq_mul_inv, ← h2e, EReal.one_mul,
              mul_inv_cancel (ne_of_lt h2p).symm, one_pow_spf]
        rw [hsp, ← EReal.mul_assoc, hc, EReal.one_mul]
      rw [hP_half]; exact le_refl _
  exact EReal.add_le_add
    (mul_le_mul_of_nonneg_right (by have := EReal.add_le_add hbulk_bd (le_refl ovConst); grind) hB_nn)
    (binom_tilt_upper_chernoff hP (Nat.le_of_lt hPQ) ht0 (le_of_lt ht1) hp_hi D shift)

/-! ### Part 3: Uniform Profile Closure, Strong Induction `M_tilt_le_F_tilt` & Completing-the-Square -/

private theorem eln_ofNat_le_bitLen_stf {n : Nat} (hn : 1 ≤ n) :
    eln (ofNat n) ≤ ofNat (bitLenNat n) * (ofNat 3 / ofNat 4) := by
  have hlt : n < 2 ^ bitLenNat n := lt_pow2_bitLenNat n
  have h1 : eln (ofNat n) ≤ eln (ofNat (2 ^ bitLenNat n)) :=
    eln_mono (ofNat_pos hn) (ofNat_le_iff.mpr (Nat.le_of_lt hlt))
  have h2 : eln (ofNat (2 ^ bitLenNat n)) = ofNat (bitLenNat n) * eln 2 := by
    have h2e : (2 : EReal) = ofNat 2 := rfl
    have h2p : (0 : EReal) < 2 := ofNat_pos (by decide : 0 < 2)
    rw [ofNat_pow_spf 2 (bitLenNat n), ← h2e, eln_pow h2p]
  rw [h2] at h1
  exact le_trans h1 (mul_le_mul_of_nonneg_left eln_two_le_three_quarters (ofNat_nonneg _))

private theorem bitLenNat_sq_le_self_stf {n : Nat} (hn : 2 ^ 20 ≤ n) :
    bitLenNat n * bitLenNat n ≤ n := by
  have hn1 : 1 ≤ n := by have := pow2_pos_spf 20; omega
  have hbl_ge : 21 ≤ bitLenNat n := by
    have h1 := bitLenNat_mono hn; rw [bitLenNat_pow2 20] at h1; exact h1
  have hpow := pow2_bitLenNat_sub_one_le hn1
  have haux : ∀ b : Nat, 6 ≤ b → (b + 1) * (b + 1) ≤ 2 ^ b := fun b hb => by
    induction b with
    | zero => omega
    | succ b ihb =>
      by_cases hb6 : b < 6
      · have : b = 5 := by omega
        subst this; decide
      · have h1 := ihb (by omega)
        rw [Nat.pow_succ]
        have h2 : (b + 1 + 1) * (b + 1 + 1) ≤ (b + 1) * (b + 1) * 2 := by
          have hL : (b + 1 + 1) * (b + 1 + 1) = (b + 1) * (b + 1) + (2 * b + 3) := by grind
          have hR : 2 * b + 3 ≤ (b + 1) * (b + 1) := by
            have : (b + 1) * (b + 1) = b * b + 2 * b + 1 := by grind
            have : 6 * b ≤ b * b := Nat.mul_le_mul_right b (by omega)
            omega
          omega
        omega
  have hb := haux (bitLenNat n - 1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ bitLenNat n)] at hb
  exact Nat.le_trans hb hpow

private theorem pow_div_ofNat_stf (a b k : Nat) (hb : 0 < b) :
    (ofNat a / ofNat b) ^ k = ofNat (a ^ k) / ofNat (b ^ k) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_pow_spf, ← ofNat_pow_spf a k]
  congr 1
  have hbp := ofNat_pos hb
  have hbkp := ofNat_pos (Nat.pow_pos hb (n := k))
  have h1 : ofNat (b ^ k) * inv (ofNat b) ^ k = 1 := by
    rw [ofNat_pow_spf, ← mul_pow_spf, mul_inv_cancel (ne_of_lt hbp).symm, one_pow_spf]
  have hc := mul_inv_cancel (ne_of_lt hbkp).symm
  grind

/-- Uniform Regime 2a profile closure:
    for `q > 2 ^ Q0_exp_t K P Q`, `(1 - 1 / ofNat (8 * K ^ (D_thresh Q + 2))) * F_tilt K P Q (q - 1) ≤ F_tilt K P Q q`. -/
private theorem regime2a_F_tilt_close {K P Q q : Nat} (hK : 2 ≤ K) (_hP : 1 ≤ P) (_hPQ : P < Q)
    (hq : 2 ^ Q0_exp_t K P Q < q) :
    (1 - 1 / ofNat (8 * K ^ (D_thresh Q + 2))) * F_tilt K P Q (q - 1) ≤ F_tilt K P Q q := by
  let E2a := 8 * K ^ (D_thresh Q + 2)
  have hE2a_ge2 : 2 ≤ E2a := by
    dsimp only [E2a]; have := Nat.pow_pos (by omega : 0 < K) (n := D_thresh Q + 2); omega
  have hQ0_ge : 2 * (B2a K Q + 2) + 4 ≤ Q0_exp_t K P Q := by
    unfold Q0_exp_t D0_exp_t; omega
  have hq_ge : 2 ^ (2 * (B2a K Q + 2) + 4) ≤ q :=
    Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hQ0_ge) hq)
  have hq_ge2 : 2 ≤ q := by
    have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 1 ≤ 2 * (B2a K Q + 2) + 4); omega
  have hq_pos : 1 ≤ q := by omega
  have hq1_pos : 1 ≤ q - 1 := by omega
  rw [F_tilt_ratio_eq (K := K) (P := P) (Q := Q) hq1_pos hq_pos]
  let E : EReal := c_tilt K P * (eln (ofNat q) - eln (ofNat (q - 1))) * (eln (ofNat q) + eln (ofNat (q - 1)))
  have hE_le : E ≤ 1 / ofNat E2a := by
    have hqp : (0 : EReal) < ofNat q := ofNat_pos hq_pos
    have hq1p : (0 : EReal) < ofNat (q - 1) := ofNat_pos hq1_pos
    have hdiff : eln (ofNat q) - eln (ofNat (q - 1)) ≤ 1 / ofNat (q - 1) := by
      rw [← eln_div hqp hq1p]
      refine le_trans (eln_le_sub_one (div_pos hqp hq1p)) ?_
      have hqeq : ofNat q = ofNat (q - 1) + 1 := by
        rw [← ofNat_one, ← ofNat_add, Nat.sub_add_cancel hq_pos]
      have hc := mul_inv_cancel (ne_of_lt hq1p).symm
      rw [hqeq, div_eq_mul_inv, div_eq_mul_inv]; grind
    have hdiff_nn : 0 ≤ eln (ofNat q) - eln (ofNat (q - 1)) := by
      have := eln_mono hq1p (ofNat_le_iff.mpr (by omega : q - 1 ≤ q)); grind
    have hsum : eln (ofNat q) + eln (ofNat (q - 1)) ≤ ofNat (2 * bitLenNat q) := by
      have h1 : eln (ofNat (q - 1)) ≤ eln (ofNat q) := eln_mono hq1p (ofNat_le_iff.mpr (by omega : q - 1 ≤ q))
      have h2 := eln_ofNat_le_bitLen_stf hq_pos
      have h34 : ofNat 3 / ofNat 4 ≤ (1 : EReal) := by
        rw [div_le_iff (ofNat_pos (by decide : 0 < 4)), EReal.one_mul]; exact ofNat_le_iff.mpr (by decide)
      have h3 : eln (ofNat q) ≤ ofNat (bitLenNat q) := by
        have hm := mul_le_mul_of_nonneg_left h34 (ofNat_nonneg (bitLenNat q))
        rw [EReal.mul_one] at hm; exact le_trans h2 hm
      rw [ofNat_mul]; have h2e : (ofNat 2 : EReal) = 2 := rfl; rw [h2e]; grind
    have hsum_nn : 0 ≤ eln (ofNat q) + eln (ofNat (q - 1)) := by
      have h1 : 0 ≤ eln (ofNat q) := by have := eln_mono zero_lt_one (ofNat_le_iff.mpr hq_pos); rwa [eln_one] at this
      have h2 : 0 ≤ eln (ofNat (q - 1)) := by have := eln_mono zero_lt_one (ofNat_le_iff.mpr hq1_pos); rwa [eln_one] at this
      grind
    have hE1 : E ≤ (1 / ofNat (q - 1)) * ofNat (2 * bitLenNat q) := by
      dsimp only [E]
      have hprod := mul_le_mul hdiff hsum hsum_nn (div_nonneg (le_of_lt zero_lt_one) (le_of_lt hq1p))
      have hm1 := mul_le_mul_of_nonneg_right (c_tilt_le_one (K := K) (by omega) P) hdiff_nn
      rw [EReal.one_mul] at hm1
      exact le_trans (mul_le_mul hm1 (le_refl _) hsum_nn hdiff_nn) hprod
    refine le_trans hE1 ?_
    have hbl_nat : 2 * bitLenNat q * E2a ≤ q - 1 := by
      have h1 := pow2_mul_bitLen_le (A := B2a K Q + 2) hq_ge
      have h2 := E2a_le_pow2_B2a K Q
      have hmul : 2 * bitLenNat q * E2a ≤ 2 ^ (B2a K Q + 1) * bitLenNat q := by
        have hpow : 2 ^ (B2a K Q + 1) = 2 * 2 ^ B2a K Q := by rw [Nat.pow_succ, Nat.mul_comm]
        have h2' : 2 * bitLenNat q * E2a ≤ 2 * bitLenNat q * 2 ^ B2a K Q := Nat.mul_le_mul_left (2 * bitLenNat q) h2
        rw [hpow]
        have hR : 2 * 2 ^ B2a K Q * bitLenNat q = 2 * bitLenNat q * 2 ^ B2a K Q := by ac_rfl
        rw [hR]; exact h2'
      have h2x : 2 ^ (B2a K Q + 2) * bitLenNat q = 2 * (2 ^ (B2a K Q + 1) * bitLenNat q) := by
        rw [show B2a K Q + 2 = (B2a K Q + 1) + 1 by omega, Nat.pow_succ]; ac_rfl
      have hpos1 : 1 ≤ 2 ^ (B2a K Q + 1) * bitLenNat q :=
        Nat.mul_pos (pow2_pos_spf _) (bitLenNat_pos hq_pos)
      omega
    have hE2ap : (0 : EReal) < ofNat E2a := ofNat_pos (by omega)
    have hnatR : ofNat (2 * bitLenNat q) * ofNat E2a ≤ ofNat (q - 1) := by
      rw [← ofNat_mul]; exact ofNat_le_iff.mpr hbl_nat
    have hm := mul_le_mul_of_nonneg_right hnatR (mul_nonneg (le_of_lt (inv_pos hq1p)) (le_of_lt (inv_pos hE2ap)))
    have hcq1 := mul_inv_cancel (ne_of_lt hq1p).symm
    have hcE := mul_inv_cancel (ne_of_lt hE2ap).symm
    simp only [div_eq_mul_inv]; grind
  have hE2ap : (0 : EReal) < ofNat E2a := ofNat_pos (by omega)
  have hlt1 : 1 / ofNat E2a < (1 : EReal) := by
    have hgt1 : (1 : EReal) < ofNat E2a := by rw [← ofNat_one]; exact ofNat_lt_iff.mpr (by omega)
    have hm := mul_lt_mul_of_pos_right hgt1 (inv_pos hE2ap)
    rw [EReal.one_mul, mul_inv_cancel (ne_of_lt hE2ap).symm] at hm
    rwa [div_eq_mul_inv, EReal.one_mul]
  have h1sub_pos : (0 : EReal) < 1 - 1 / ofNat E2a := by grind
  have hexp_le : eexp E ≤ inv (1 - 1 / ofNat E2a) := le_trans (eexp_mono hE_le) (eexp_le_inv_one_sub hlt1)
  have hprod1 : (1 - 1 / ofNat E2a) * eexp E ≤ 1 := by
    have hm := mul_le_mul_of_nonneg_left hexp_le (le_of_lt h1sub_pos)
    rwa [mul_inv_cancel (ne_of_lt h1sub_pos).symm] at hm
  have hfin := mul_le_mul_of_nonneg_right hprod1 (F_tilt_nonneg K P Q q)
  rw [EReal.one_mul] at hfin
  have hL : (1 - 1 / ofNat E2a) * (F_tilt K P Q q * eexp E) =
      ((1 - 1 / ofNat E2a) * eexp E) * F_tilt K P Q q := by grind
  rw [hL]; exact hfin

/-- Uniform Regime 1 profile closure:
    for `q > 2 ^ Q0_exp_t K P Q`, `(1 - 1 / ofNat (256 * K ^ 3)) * F_tilt K P Q (q - 1) ≤ F_tilt K P Q q`. -/
private theorem regime1_F_tilt_close {K P Q q : Nat} (hK : 2 ≤ K) (hP : 1 ≤ P) (hPQ : P < Q)
    (hq : 2 ^ Q0_exp_t K P Q < q) :
    (1 - 1 / ofNat (256 * K ^ 3)) * F_tilt K P Q (q - 1) ≤ F_tilt K P Q q := by
  have hcmp : 256 * K ^ 3 ≤ 8 * K ^ (D_thresh Q + 2) := by
    have hD8 : 8 ≤ D_thresh Q + 2 := by
      unfold D_thresh
      have hQ2 : 2 ≤ Q := by omega
      have hQ4 : 4 ≤ Q * Q := Nat.mul_le_mul hQ2 hQ2
      rw [Nat.mul_assoc]; omega
    have h32 : 32 ≤ K ^ 5 := Nat.le_trans (by decide : 32 ≤ 2 ^ 5) (Nat.pow_le_pow_left hK 5)
    have hK8 : K ^ 8 ≤ K ^ (D_thresh Q + 2) := Nat.pow_le_pow_right (by omega : 1 ≤ K) hD8
    have hmul : 32 * K ^ 3 ≤ K ^ 8 := by
      rw [show (8 : Nat) = 5 + 3 by decide, Nat.pow_add]; exact Nat.mul_le_mul_right _ h32
    have h8m : 256 * K ^ 3 = 8 * (32 * K ^ 3) := by grind
    rw [h8m]; exact Nat.mul_le_mul_left 8 (Nat.le_trans hmul hK8)
  have h256p : 0 < 256 * K ^ 3 := Nat.mul_pos (by decide) (Nat.pow_pos (by omega))
  have hle : 1 - 1 / ofNat (256 * K ^ 3) ≤ 1 - 1 / ofNat (8 * K ^ (D_thresh Q + 2)) := by
    have hinv : 1 / ofNat (8 * K ^ (D_thresh Q + 2)) ≤ 1 / ofNat (256 * K ^ 3) := by
      rw [div_eq_mul_inv, div_eq_mul_inv, EReal.one_mul, EReal.one_mul]
      exact inv_le_inv (ofNat_pos h256p) (ofNat_le_iff.mpr hcmp)
    grind
  exact le_trans (mul_le_mul_of_nonneg_right hle (F_tilt_nonneg K P Q (q - 1)))
    (regime2a_F_tilt_close hK hP hPQ hq)

/-- Uniform Regime 2b profile closure:
    for `q > 2 ^ Q0_exp_t K P Q`, `D_thresh Q ≤ D`, `D * D < q`,
    `(1 - 1 / ofNat (512 * K ^ 5)) * F_tilt K P Q (q - D / 2 - 2) ≤ F_tilt K P Q q`. -/
private theorem regime2b_F_tilt_close {K P Q q D : Nat} (hK : 2 ≤ K) (hP : 1 ≤ P) (hPQ : P < Q)
    (hq : 2 ^ Q0_exp_t K P Q < q) (hD_lo : D_thresh Q ≤ D) (hDsq : D * D < q) :
    (1 - 1 / ofNat (512 * K ^ 5)) * F_tilt K P Q (q - D / 2 - 2) ≤ F_tilt K P Q q := by
  let q1 := q - D / 2 - 2
  have hD82 : 82 ≤ D := by
    unfold D_thresh at hD_lo
    have hQ2 : 2 ≤ Q := by omega
    have hQ4 : 4 ≤ Q * Q := Nat.mul_le_mul hQ2 hQ2
    rw [Nat.mul_assoc] at hD_lo; omega
  have h82D : 82 * D ≤ D * D := Nat.mul_le_mul_right D hD82
  have h2q1_ge : q ≤ 2 * q1 := by dsimp only [q1]; omega
  have hq1_pos : 1 ≤ q1 := by dsimp only [q1]; omega
  have hq_pos : 1 ≤ q := by omega
  have hqsub_le : q - q1 ≤ D := by dsimp only [q1]; omega
  rw [F_tilt_ratio_eq (K := K) (P := P) (Q := Q) hq1_pos hq_pos]
  let E : EReal := c_tilt K P * (eln (ofNat q) - eln (ofNat q1)) * (eln (ofNat q) + eln (ofNat q1))
  have h512_pos : 0 < 512 * K ^ 5 := Nat.mul_pos (by decide) (Nat.pow_pos (by omega))
  have hE_le : E ≤ 1 / ofNat (512 * K ^ 5) := by
    have hqp : (0 : EReal) < ofNat q := ofNat_pos hq_pos
    have hq1p : (0 : EReal) < ofNat q1 := ofNat_pos hq1_pos
    have hdiff : eln (ofNat q) - eln (ofNat q1) ≤ ofNat (2 * D) / ofNat q := by
      rw [← eln_div hqp hq1p]
      refine le_trans (eln_le_sub_one (div_pos hqp hq1p)) ?_
      have hsub : ofNat q / ofNat q1 - 1 = ofNat (q - q1) / ofNat q1 := by
        have hqeq : ofNat (q - q1) + ofNat q1 = ofNat q := by
          rw [← ofNat_add, Nat.sub_add_cancel (by omega : q1 ≤ q)]
        have hc := mul_inv_cancel (ne_of_lt hq1p).symm
        simp only [div_eq_mul_inv]; grind
      rw [hsub]
      have hnat : (q - q1) * q ≤ (2 * D) * q1 := by
        have h1 := Nat.mul_le_mul hqsub_le h2q1_ge
        rw [show D * (2 * q1) = (2 * D) * q1 by ac_rfl] at h1
        exact h1
      have hR : ofNat (q - q1) * ofNat q ≤ ofNat (2 * D) * ofNat q1 := by
        rw [← ofNat_mul, ← ofNat_mul]; exact ofNat_le_iff.mpr hnat
      have hm := mul_le_mul_of_nonneg_right hR (mul_nonneg (le_of_lt (inv_pos hq1p)) (le_of_lt (inv_pos hqp)))
      have hcq1 := mul_inv_cancel (ne_of_lt hq1p).symm
      have hcq := mul_inv_cancel (ne_of_lt hqp).symm
      simp only [div_eq_mul_inv]; grind
    have hsum : eln (ofNat q) + eln (ofNat q1) ≤ ofNat (2 * bitLenNat q) := by
      have h1 : eln (ofNat q1) ≤ eln (ofNat q) := eln_mono hq1p (ofNat_le_iff.mpr (by omega : q1 ≤ q))
      have h2 := eln_ofNat_le_bitLen_stf hq_pos
      have h34 : ofNat 3 / ofNat 4 ≤ (1 : EReal) := by
        rw [div_le_iff (ofNat_pos (by decide : 0 < 4)), EReal.one_mul]; exact ofNat_le_iff.mpr (by decide)
      have h3 : eln (ofNat q) ≤ ofNat (bitLenNat q) := by
        have hm := mul_le_mul_of_nonneg_left h34 (ofNat_nonneg (bitLenNat q))
        rw [EReal.mul_one] at hm; exact le_trans h2 hm
      rw [ofNat_mul]; have h2e : (ofNat 2 : EReal) = 2 := rfl; rw [h2e]; grind
    have hsum_nn : 0 ≤ eln (ofNat q) + eln (ofNat q1) := by
      have h1 : 0 ≤ eln (ofNat q) := by have := eln_mono zero_lt_one (ofNat_le_iff.mpr hq_pos); rwa [eln_one] at this
      have h2 : 0 ≤ eln (ofNat q1) := by have := eln_mono zero_lt_one (ofNat_le_iff.mpr hq1_pos); rwa [eln_one] at this
      grind
    have hDbl : D * bitLenNat q ≤ q := by
      have hQ0_20 : 20 ≤ Q0_exp_t K P Q := by unfold Q0_exp_t D0_exp_t; omega
      have hq20 : 2 ^ 20 ≤ q :=
        Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hQ0_20) hq)
      have hbl2 := bitLenNat_sq_le_self_stf hq20
      by_cases hle : D * bitLenNat q ≤ q
      · exact hle
      · exfalso
        have hgt : q ≤ D * bitLenNat q := by omega
        have hsq1 : q * q ≤ (D * bitLenNat q) * (D * bitLenNat q) := Nat.mul_le_mul hgt hgt
        have hsq2 : (D * bitLenNat q) * (D * bitLenNat q) = (D * D) * (bitLenNat q * bitLenNat q) := by ac_rfl
        have hlt1 : (D * D) * (bitLenNat q * bitLenNat q) < q * q :=
          Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (D * D) hbl2) (Nat.mul_lt_mul_of_pos_right hDsq hq_pos)
        omega
    have hE1 : E ≤ c_tilt K P * ((ofNat (2 * D) / ofNat q) * ofNat (2 * bitLenNat q)) := by
      dsimp only [E]
      have hprod := mul_le_mul hdiff hsum hsum_nn (div_nonneg (ofNat_nonneg _) (le_of_lt hqp))
      have hm := mul_le_mul_of_nonneg_left hprod (le_of_lt (c_tilt_pos (K := K) (by omega) P))
      rwa [← EReal.mul_assoc] at hm
    have hquot : (ofNat (2 * D) / ofNat q) * ofNat (2 * bitLenNat q) ≤ ofNat 4 := by
      have hnat : (2 * D) * (2 * bitLenNat q) ≤ 4 * q := by
        rw [show (2 * D) * (2 * bitLenNat q) = 4 * (D * bitLenNat q) by ac_rfl]
        exact Nat.mul_le_mul_left 4 hDbl
      have hR : ofNat (2 * D) * ofNat (2 * bitLenNat q) ≤ ofNat 4 * ofNat q := by
        rw [← ofNat_mul, ← ofNat_mul]; exact ofNat_le_iff.mpr hnat
      have hm := mul_le_mul_of_nonneg_right hR (le_of_lt (inv_pos hqp))
      have hcq := mul_inv_cancel (ne_of_lt hqp).symm
      rw [div_eq_mul_inv]; grind
    refine le_trans (le_trans hE1 (mul_le_mul_of_nonneg_left hquot (le_of_lt (c_tilt_pos (K := K) (by omega) P)))) ?_
    unfold c_tilt
    have hden_pos : 0 < 1000000 * K ^ 5 * (3 * P + 4) :=
      Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by omega))) (by omega)
    have hnat : 4 * (512 * K ^ 5) ≤ 1000000 * K ^ 5 * (3 * P + 4) := by
      have h1 : 4 * (512 * K ^ 5) = 2048 * K ^ 5 := by grind
      have h2 : 2048 * K ^ 5 ≤ 1000000 * K ^ 5 := Nat.mul_le_mul_right _ (by decide)
      have h3 : 1000000 * K ^ 5 ≤ 1000000 * K ^ 5 * (3 * P + 4) := Nat.le_mul_of_pos_right _ (by omega)
      omega
    have hR : ofNat 4 * ofNat (512 * K ^ 5) ≤ ofNat (1000000 * K ^ 5 * (3 * P + 4)) := by
      rw [← ofNat_mul]; exact ofNat_le_iff.mpr hnat
    have hdp := ofNat_pos hden_pos
    have h512p := ofNat_pos h512_pos
    have hm := mul_le_mul_of_nonneg_right hR (mul_nonneg (le_of_lt (inv_pos hdp)) (le_of_lt (inv_pos h512p)))
    have hcd := mul_inv_cancel (ne_of_lt hdp).symm
    have hc5 := mul_inv_cancel (ne_of_lt h512p).symm
    simp only [div_eq_mul_inv]; grind
  have h512p : (0 : EReal) < ofNat (512 * K ^ 5) := ofNat_pos h512_pos
  have hlt1 : 1 / ofNat (512 * K ^ 5) < (1 : EReal) := by
    have hgt1 : (1 : EReal) < ofNat (512 * K ^ 5) := by
      rw [← ofNat_one]; exact ofNat_lt_iff.mpr (by have := Nat.pow_pos (by omega : 0 < K) (n := 5); omega)
    have hm := mul_lt_mul_of_pos_right hgt1 (inv_pos h512p)
    rw [EReal.one_mul, mul_inv_cancel (ne_of_lt h512p).symm] at hm
    rwa [div_eq_mul_inv, EReal.one_mul]
  have h1sub_pos : (0 : EReal) < 1 - 1 / ofNat (512 * K ^ 5) := by grind
  have hexp_le : eexp E ≤ inv (1 - 1 / ofNat (512 * K ^ 5)) :=
    le_trans (eexp_mono hE_le) (eexp_le_inv_one_sub hlt1)
  have hprod1 : (1 - 1 / ofNat (512 * K ^ 5)) * eexp E ≤ 1 := by
    have hm := mul_le_mul_of_nonneg_left hexp_le (le_of_lt h1sub_pos)
    rwa [mul_inv_cancel (ne_of_lt h1sub_pos).symm] at hm
  have hfin := mul_le_mul_of_nonneg_right hprod1 (F_tilt_nonneg K P Q q)
  rw [EReal.one_mul] at hfin
  have hL : (1 - 1 / ofNat (512 * K ^ 5)) * (F_tilt K P Q q * eexp E) =
      ((1 - 1 / ofNat (512 * K ^ 5)) * eexp E) * F_tilt K P Q q := by grind
  rw [hL]; exact hfin

/-- Uniform Regime 3 profile closure:
    for `q > 2 ^ Q0_exp_t K P Q` and `q ≤ D * D`, the 4-term tilted Regime 3 bound closes strictly
    below `F_tilt K P Q q` (`1/2 + 3/1000 < 1`)! -/
private theorem regime3_F_tilt_close {K P Q q D : Nat} (hK : 2 ≤ K) (hP : 1 ≤ P) (hPQ : P < Q)
    (hq : 2 ^ Q0_exp_t K P Q < q) (hDsq : q ≤ D * D) :
    let L := bitLenNat D / 3
    let M := (L - 36 * K) / (24 * K)
    let shift := 4 * M + 6
    let z : EReal := 1 + 1 / ofNat (2 * K)
    ((1 - 1 / ofNat (50 * K ^ 3)) ^ M +
     ofNat 9 * (ofNat 81) ^ (M + 1) * (inv z) ^ (L + 1) +
     ((1 : EReal) / 2) ^ (L + 2)) * F_tilt K P Q (q / S_rem P) +
      (2 : EReal) ^ (shift + 1) * (ofNat (4 * Q) / ofNat (4 * Q + 1)) ^ (D / Q) ≤
      F_tilt K P Q q := by
  intro L M shift z
  -- Basic size bounds (`D > 2 ^ D0_exp_t`, `L ≥ 2500*K^4 + 10*Q`, `M ≥ 100*K^3 ≥ 800`, `L ≤ 25*K*M`)!
  have hD_ge : 2 ^ D0_exp_t K P Q < D := by
    by_cases hle : D ≤ 2 ^ D0_exp_t K P Q
    · exfalso
      have hsq : D * D ≤ 2 ^ D0_exp_t K P Q * 2 ^ D0_exp_t K P Q := Nat.mul_le_mul hle hle
      have hpow : 2 ^ D0_exp_t K P Q * 2 ^ D0_exp_t K P Q = 2 ^ (2 * D0_exp_t K P Q) := by
        rw [← Nat.pow_add, Nat.two_mul]
      have hlt : 2 ^ (2 * D0_exp_t K P Q) < 2 ^ Q0_exp_t K P Q :=
        Nat.pow_lt_pow_right (by decide : 1 < 2) (by unfold Q0_exp_t; omega)
      have hchain : q < 2 ^ Q0_exp_t K P Q := Nat.lt_of_le_of_lt (Nat.le_trans hDsq (by rwa [hpow] at hsq)) hlt
      exact absurd hq (Nat.not_lt.mpr (Nat.le_of_lt hchain))
    · omega
  have hD_pos : 1 ≤ D := by have := pow2_pos_spf (D0_exp_t K P Q); omega
  have hq_pos : 1 ≤ q := by have := pow2_pos_spf (Q0_exp_t K P Q); omega
  have hblD_ge : D0_exp_t K P Q + 1 ≤ bitLenNat D := by
    have h1 := bitLenNat_mono (Nat.le_of_lt hD_ge); rw [bitLenNat_pow2] at h1; exact h1
  have hL_ge : 2500 * K ^ 4 + 10 * Q ≤ L := by
    dsimp only [L]; unfold D0_exp_t at hblD_ge; omega
  have hK4_ge16 : 16 ≤ K ^ 4 := Nat.le_trans (by decide : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_left hK 4)
  have hL_ge40k : 40000 ≤ L := by omega
  have hK_le_K4 : K ≤ K ^ 4 := by
    have h1 : K ^ 1 ≤ K ^ 4 := Nat.pow_le_pow_right (by omega : 1 ≤ K) (by decide : 1 ≤ 4)
    rwa [Nat.pow_one] at h1
  have hK4_eq : K ^ 4 = K * K ^ 3 := by rw [show (4 : Nat) = 3 + 1 by decide, Nat.pow_succ, Nat.mul_comm]
  have hK5_eq : K ^ 5 = K * K ^ 4 := by rw [show (5 : Nat) = 4 + 1 by decide, Nat.pow_succ, Nat.mul_comm]
  have hK5_eq2 : K ^ 5 = K ^ 2 * K ^ 3 := by rw [show (5 : Nat) = 2 + 3 by decide, Nat.pow_add]
  have hM_ge : 100 * K ^ 3 ≤ M := by
    dsimp only [M]
    have hmul : (100 * K ^ 3) * (24 * K) ≤ L - 36 * K := by
      have h1 : (100 * K ^ 3) * (24 * K) = 2400 * K ^ 4 := by rw [hK4_eq]; grind
      omega
    exact (Nat.le_div_iff_mul_le (by omega : 0 < 24 * K)).mpr hmul
  have hK3_ge8 : 8 ≤ K ^ 3 := Nat.le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_left hK 3)
  have hM_ge800 : 800 ≤ M := by omega
  have h24KM_le : 24 * K * M + 36 * K ≤ L := by
    have h1 : M * (24 * K) ≤ L - 36 * K := Nat.div_mul_le_self (L - 36 * K) (24 * K)
    rw [Nat.mul_comm M (24 * K)] at h1; omega
  have hL_le_25KM : L ≤ 25 * K * M := by
    have hrem : L - 36 * K < (M + 1) * (24 * K) := by
      have hdm := Nat.div_add_mod (L - 36 * K) (24 * K)
      have hmod := Nat.mod_lt (L - 36 * K) (by omega : 0 < 24 * K)
      dsimp only [M]; rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm _ (24 * K)]; omega
    have h60 : 60 * K ≤ K * M := by
      have := Nat.mul_le_mul_left K (by omega : 60 ≤ M); rw [Nat.mul_comm K 60] at this; exact this
    have h1 : (M + 1) * (24 * K) = 24 * K * M + 24 * K := by grind
    have h2 : 25 * K * M = 24 * K * M + K * M := by grind
    omega
  have hshift_le_L : shift + 1 ≤ L := by
    have h4M : 4 * M ≤ 24 * K * M := by
      have : 4 ≤ 24 * K := by omega
      exact Nat.mul_le_mul_right M this
    dsimp only [shift]; omega
  -- `q / S_rem P ≥ 1` and `2 * S_rem P ≤ 2 ^ (3 * P + 3)`!
  have hQ0_ge3P : 3 * P + 3 ≤ Q0_exp_t K P Q := by unfold Q0_exp_t D0_exp_t; omega
  have hq_ge_2Srem : 2 * S_rem P ≤ q :=
    Nat.le_trans (two_mul_Srem_le_pow2 P)
      (Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hQ0_ge3P) hq))
  have hSrem_pos : 1 ≤ S_rem P := by unfold S_rem; omega
  have hqS_pos : 1 ≤ q / S_rem P := by
    exact (Nat.le_div_iff_mul_le hSrem_pos).mpr (by omega)
  have hblq_le : bitLenNat q ≤ 6 * L + 4 := by
    have h1 := bitLenNat_sq_bound hD_pos hDsq
    have h2 : bitLenNat D ≤ 3 * L + 2 := by dsimp only [L]; omega
    omega
  -- Express `F_tilt K P Q (q / S_rem P) = F_tilt K P Q q * eexp E3` and prove `E3 ≤ ofNat L / ofNat (100000 * K ^ 5)`!
  let E3 : EReal := c_tilt K P * (eln (ofNat q) - eln (ofNat (q / S_rem P))) *
      (eln (ofNat q) + eln (ofNat (q / S_rem P)))
  have hratio : F_tilt K P Q (q / S_rem P) = F_tilt K P Q q * eexp E3 :=
    F_tilt_ratio_eq (K := K) (P := P) (Q := Q) hqS_pos hq_pos
  have hlnq_le_5L : eln (ofNat q) ≤ ofNat (5 * L) := by
    have h1 := eln_ofNat_le_bitLen_stf hq_pos
    have h2 : ofNat (bitLenNat q) ≤ ofNat (6 * L + 4) := ofNat_le_iff.mpr hblq_le
    have h3 := le_trans h1 (mul_le_mul_of_nonneg_right h2 (div_nonneg (ofNat_nonneg 3) (ofNat_nonneg 4)))
    refine le_trans h3 ?_
    rw [div_eq_mul_inv]
    have h4p := ofNat_pos (by decide : 0 < 4)
    have hnat : (6 * L + 4) * 3 ≤ (5 * L) * 4 := by omega
    have hR : ofNat (6 * L + 4) * ofNat 3 ≤ ofNat (5 * L) * ofNat 4 := by
      rw [← ofNat_mul, ← ofNat_mul]; exact ofNat_le_iff.mpr hnat
    have hm := mul_le_mul_of_nonneg_right hR (le_of_lt (inv_pos h4p))
    have hc := mul_inv_cancel (ne_of_lt h4p).symm
    grind
  have hE3_le : E3 ≤ ofNat L / ofNat (100000 * K ^ 5) := by
    have hqp : (0 : EReal) < ofNat q := ofNat_pos hq_pos
    have hqSp : (0 : EReal) < ofNat (q / S_rem P) := ofNat_pos hqS_pos
    have hdiff : eln (ofNat q) - eln (ofNat (q / S_rem P)) ≤ ofNat (3 * P + 4) := by
      rw [← eln_div hqp hqSp]
      have hq_le : ofNat q / ofNat (q / S_rem P) ≤ ofNat (2 ^ (3 * P + 3)) := by
        rw [div_le_iff hqSp, ← ofNat_mul]
        apply ofNat_le_iff.mpr
        have hdm := Nat.div_add_mod q (S_rem P)
        have hmod := Nat.mod_lt q hSrem_pos
        have h2S : q ≤ 2 * S_rem P * (q / S_rem P) := by
          have : S_rem P ≤ S_rem P * (q / S_rem P) := Nat.le_mul_of_pos_right _ hqS_pos
          have hL : 2 * S_rem P * (q / S_rem P) = S_rem P * (q / S_rem P) + S_rem P * (q / S_rem P) := by grind
          omega
        exact Nat.le_trans h2S (Nat.mul_le_mul_right _ (two_mul_Srem_le_pow2 P))
      have h1 := eln_mono (div_pos hqp hqSp) hq_le
      have h2e : (2 : EReal) = ofNat 2 := rfl
      have h2p : (0 : EReal) < 2 := ofNat_pos (by decide : 0 < 2)
      rw [ofNat_pow_spf 2 (3 * P + 3), ← h2e, eln_pow h2p] at h1
      have hln2_le1 : eln 2 ≤ 1 := by
        refine le_trans eln_two_le_three_quarters ?_
        rw [div_le_iff (ofNat_pos (by decide : 0 < 4)), EReal.one_mul]; exact ofNat_le_iff.mpr (by decide)
      have h2 := le_trans h1 (mul_le_mul_of_nonneg_left hln2_le1 (ofNat_nonneg _))
      rw [EReal.mul_one] at h2
      exact le_trans h2 (ofNat_le_iff.mpr (by omega))
    have hsum : eln (ofNat q) + eln (ofNat (q / S_rem P)) ≤ ofNat (10 * L) := by
      have h1 : eln (ofNat (q / S_rem P)) ≤ eln (ofNat q) :=
        eln_mono hqSp (ofNat_le_iff.mpr (Nat.div_le_self q (S_rem P)))
      have h10 : ofNat (10 * L) = ofNat (5 * L) + ofNat (5 * L) := by rw [← ofNat_add]; congr 1; omega
      rw [h10]; grind
    have hsum_nn : 0 ≤ eln (ofNat q) + eln (ofNat (q / S_rem P)) := by
      have h1 : 0 ≤ eln (ofNat q) := by have := eln_mono zero_lt_one (ofNat_le_iff.mpr hq_pos); rwa [eln_one] at this
      have h2 : 0 ≤ eln (ofNat (q / S_rem P)) := by have := eln_mono zero_lt_one (ofNat_le_iff.mpr hqS_pos); rwa [eln_one] at this
      grind
    dsimp only [E3]
    have hprod := mul_le_mul hdiff hsum hsum_nn (ofNat_nonneg (3 * P + 4))
    have hm := mul_le_mul_of_nonneg_left hprod (le_of_lt (c_tilt_pos (K := K) (by omega) P))
    rw [← EReal.mul_assoc] at hm
    refine le_trans hm ?_
    unfold c_tilt
    have h100k_pos : 0 < 100000 * K ^ 5 := Nat.mul_pos (by decide) (Nat.pow_pos (by omega))
    have h1Mp : (0 : EReal) < ofNat (100000 * K ^ 5) := ofNat_pos h100k_pos
    have h3Pp : (0 : EReal) < ofNat (3 * P + 4) := ofNat_pos (by omega)
    have h10p : (0 : EReal) < ofNat 10 := ofNat_pos (by decide)
    have hden : ofNat (1000000 * K ^ 5 * (3 * P + 4)) =
        ofNat 10 * ofNat (100000 * K ^ 5) * ofNat (3 * P + 4) := by
      rw [← ofNat_mul, ← ofNat_mul]; congr 1; grind
    have hc10 := mul_inv_cancel (ne_of_lt h10p).symm
    have hc3P := mul_inv_cancel (ne_of_lt h3Pp).symm
    have hc1M := mul_inv_cancel (ne_of_lt h1Mp).symm
    rw [hden, ofNat_mul 10 L, div_eq_mul_inv, div_eq_mul_inv, inv_mul_rev, inv_mul_rev]
    have heq : (1 * (inv (ofNat (3 * P + 4)) * (inv (ofNat (100000 * K ^ 5)) * inv (ofNat 10)))) *
          (ofNat (3 * P + 4) * (ofNat 10 * ofNat L)) =
        ofNat L * inv (ofNat (100000 * K ^ 5)) := by grind
    rw [heq]; exact le_refl _
  -- Term 1: `(1 - 1 / (50 * K^3)) ^ M * eexp E3 ≤ 1 / 2`!
  have hT1 : (1 - 1 / ofNat (50 * K ^ 3)) ^ M * eexp E3 ≤ (1 : EReal) / 2 := by
    have h50_pos : 0 < 50 * K ^ 3 := Nat.mul_pos (by decide) (Nat.pow_pos (by omega))
    have h50p : (0 : EReal) < ofNat (50 * K ^ 3) := ofNat_pos h50_pos
    have h1sub_nn : (0 : EReal) ≤ 1 - 1 / ofNat (50 * K ^ 3) := by
      have : (1 : EReal) / ofNat (50 * K ^ 3) ≤ 1 := by
        rw [div_le_iff h50p, EReal.one_mul, ← ofNat_one]; exact ofNat_le_iff.mpr h50_pos
      grind
    have hbase : 1 - 1 / ofNat (50 * K ^ 3) ≤ eexp (-(1 / ofNat (50 * K ^ 3))) := by
      have h1 : 1 - 1 / ofNat (50 * K ^ 3) = 1 + -(1 / ofNat (50 * K ^ 3)) := by grind
      rw [h1]; exact one_add_le_eexp _
    have hpow := pow_mono_spf h1sub_nn hbase M
    rw [← eexp_nat_mul] at hpow
    have hmul := mul_le_mul hpow (eexp_mono hE3_le) (le_of_lt (eexp_pos _)) (le_of_lt (eexp_pos _))
    rw [← eexp_add] at hmul
    have hexp_le : ofNat M * -(1 / ofNat (50 * K ^ 3)) + ofNat L / ofNat (100000 * K ^ 5) ≤ -1 := by
      have h100k_pos : 0 < 100000 * K ^ 5 := Nat.mul_pos (by decide) (Nat.pow_pos (by omega))
      have h100kp : (0 : EReal) < ofNat (100000 * K ^ 5) := ofNat_pos h100k_pos
      have hnat : L + 100000 * K ^ 5 ≤ 2000 * K ^ 2 * M := by
        have h1 : 25 * K * M ≤ 25 * K ^ 2 * M := by
          have : K ≤ K ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right K (by omega)
          exact Nat.mul_le_mul_right M (Nat.mul_le_mul_left 25 this)
        have h2 : 100000 * K ^ 5 ≤ 1000 * K ^ 2 * M := by
          have hm := Nat.mul_le_mul_left (1000 * K ^ 2) hM_ge
          have hL' : 1000 * K ^ 2 * (100 * K ^ 3) = 100000 * K ^ 5 := by rw [hK5_eq2]; grind
          rw [hL'] at hm; exact hm
        have hsum_le : 25 * K ^ 2 * M + 1000 * K ^ 2 * M ≤ 2000 * K ^ 2 * M := by
          have hL' : 25 * K ^ 2 * M + 1000 * K ^ 2 * M = 1025 * (K ^ 2 * M) := by grind
          have hR' : 2000 * K ^ 2 * M = 2000 * (K ^ 2 * M) := by grind
          rw [hL', hR']; exact Nat.mul_le_mul_right _ (by decide)
        exact Nat.le_trans (Nat.add_le_add (Nat.le_trans hL_le_25KM h1) h2) hsum_le
      have hR : ofNat L + ofNat (100000 * K ^ 5) ≤ ofNat (2000 * K ^ 2) * ofNat M := by
        rw [← ofNat_add, ← ofNat_mul]; exact ofNat_le_iff.mpr hnat
      have hm := mul_le_mul_of_nonneg_right hR (le_of_lt (inv_pos h100kp))
      have hfac : ofNat (100000 * K ^ 5) = ofNat (2000 * K ^ 2) * ofNat (50 * K ^ 3) := by
        rw [← ofNat_mul]; congr 1; rw [hK5_eq2]; grind
      have hc100k := mul_inv_cancel (ne_of_lt h100kp).symm
      have hc50 := mul_inv_cancel (ne_of_lt h50p).symm
      have hinv2k : ofNat (2000 * K ^ 2) * inv (ofNat (100000 * K ^ 5)) = inv (ofNat (50 * K ^ 3)) := by
        have h1 : ofNat (50 * K ^ 3) * (ofNat (2000 * K ^ 2) * inv (ofNat (100000 * K ^ 5))) = 1 := by
          rw [← EReal.mul_assoc, EReal.mul_comm (ofNat (50 * K ^ 3)), ← hfac, hc100k]
        grind
      have hL1 : (ofNat L + ofNat (100000 * K ^ 5)) * inv (ofNat (100000 * K ^ 5)) =
          ofNat L / ofNat (100000 * K ^ 5) + 1 := by
        rw [EReal.add_mul, hc100k, div_eq_mul_inv]
      have hR1 : ofNat (2000 * K ^ 2) * ofNat M * inv (ofNat (100000 * K ^ 5)) =
          ofNat M * (1 / ofNat (50 * K ^ 3)) := by
        rw [div_eq_mul_inv, EReal.one_mul, ← hinv2k]; grind
      rw [hL1, hR1] at hm
      have hneg : ofNat M * -(1 / ofNat (50 * K ^ 3)) = -(ofNat M * (1 / ofNat (50 * K ^ 3))) := by grind
      rw [hneg]; grind
    refine le_trans hmul (le_trans (eexp_mono hexp_le) (le_trans (eexp_neg_le_inv_one_add (le_of_lt zero_lt_one)) ?_))
    have h11 : (1 : EReal) + 1 = 2 := by grind
    rw [h11, div_eq_mul_inv, EReal.one_mul]; exact le_refl _
  -- Term 2: `9 * 81^(M + 1) * (inv z)^(L + 1) * eexp E3 ≤ 1 / 1000`!
  have hT2 : ofNat 9 * (ofNat 81) ^ (M + 1) * (inv z) ^ (L + 1) * eexp E3 ≤ 1 / ofNat 1000 := by
    have hz_ge1 : (1 : EReal) ≤ z := by
      dsimp only [z]; have := div_nonneg (le_of_lt zero_lt_one) (ofNat_nonneg (2 * K)); grind
    have hz_pos : 0 < z := lt_of_lt_of_le zero_lt_one hz_ge1
    have hinv_nn : 0 ≤ inv z := inv_nonneg (le_of_lt hz_pos)
    have hinv_le1 : inv z ≤ 1 := by
      have hi := inv_le_inv zero_lt_one hz_ge1
      have h1 : inv (1 : EReal) = 1 := by have := mul_inv_cancel (ne_of_lt zero_lt_one).symm; rwa [EReal.one_mul] at this
      rwa [h1] at hi
    -- `(inv z) ^ (6 * K) ≤ 1 / 6` via `pow_one_add_inv_2K_ge_six hK`!
    have hinv6K : (inv z) ^ (6 * K) ≤ 1 / ofNat 6 := by
      have h6 : (6 : EReal) ≤ z ^ (6 * K) := pow_one_add_inv_2K_ge_six hK
      have h6p : (0 : EReal) < 6 := ofNat_pos (by decide : 0 < 6)
      have hinv := inv_le_inv h6p h6
      have h1 : (inv z) ^ (6 * K) = inv (z ^ (6 * K)) := by
        have hzp := pow_pos_spf hz_pos (6 * K)
        have hmul : z ^ (6 * K) * (inv z) ^ (6 * K) = 1 := by
          rw [← mul_pow_spf, mul_inv_cancel (ne_of_lt hz_pos).symm, one_pow_spf]
        have hc := mul_inv_cancel (ne_of_lt hzp).symm
        grind
      rw [h1, div_eq_mul_inv, EReal.one_mul]; exact hinv
    -- `(inv z) ^ (L + 1) ≤ (1 / 6)^6 * ((1 / 6)^4)^M`!
    have hpowL : (inv z) ^ (L + 1) ≤ (1 / ofNat 6) ^ 6 * ((1 / ofNat 6) ^ 4) ^ M := by
      have hexp : (6 * K) * (4 * M + 6) ≤ L + 1 := by
        have : (6 * K) * (4 * M + 6) = 24 * K * M + 36 * K := by grind
        omega
      have hsp : (inv z) ^ (L + 1) = (inv z) ^ ((6 * K) * (4 * M + 6)) * (inv z) ^ (L + 1 - (6 * K) * (4 * M + 6)) := by
        rw [← pow_add_spf]; congr 1; omega
      rw [hsp]
      have hrem : (inv z) ^ (L + 1 - (6 * K) * (4 * M + 6)) ≤ 1 := by
        conv => rhs; rw [← one_pow_spf (L + 1 - (6 * K) * (4 * M + 6))]
        exact pow_mono_spf hinv_nn hinv_le1 _
      have hm := mul_le_mul_of_nonneg_left hrem (pow_nonneg_spf hinv_nn ((6 * K) * (4 * M + 6)))
      rw [EReal.mul_one] at hm
      refine le_trans hm ?_
      rw [pow_mul_spf]
      have h1 := pow_mono_spf (pow_nonneg_spf hinv_nn (6 * K)) hinv6K (4 * M + 6)
      refine le_trans h1 ?_
      rw [pow_add_spf, pow_mul_spf]; grind
    -- `eexp E3 ≤ (11 / 10) ^ M`!
    have he3_M : eexp E3 ≤ (ofNat 11 / ofNat 10) ^ M := by
      have h1 : E3 ≤ ofNat M * (1 / ofNat 1000) := by
        refine le_trans hE3_le ?_
        have h100k_pos : 0 < 100000 * K ^ 5 := Nat.mul_pos (by decide) (Nat.pow_pos (by omega))
        have h100kp : (0 : EReal) < ofNat (100000 * K ^ 5) := ofNat_pos h100k_pos
        have h1000p : (0 : EReal) < ofNat 1000 := ofNat_pos (by decide)
        have hnat : L * 1000 ≤ M * (100000 * K ^ 5) := by
          have h1' : 25 * K * 1000 ≤ 100000 * K ^ 5 := by
            have hA : 100000 * K ^ 5 = (100000 * K ^ 4) * K := by rw [hK5_eq]; ac_rfl
            have hB : 25 * K * 1000 = 25000 * K := by grind
            have hK4_big : 25000 ≤ 100000 * K ^ 4 := by omega
            rw [hA, hB]; exact Nat.mul_le_mul_right K hK4_big
          have h2' := Nat.mul_le_mul_right 1000 hL_le_25KM
          have h3' : 25 * K * M * 1000 = M * (25 * K * 1000) := by ac_rfl
          have h4' := Nat.mul_le_mul_left M h1'
          exact Nat.le_trans h2' (h3' ▸ h4')
        have hR : ofNat L * ofNat 1000 ≤ ofNat M * ofNat (100000 * K ^ 5) := by
          rw [← ofNat_mul, ← ofNat_mul]; exact ofNat_le_iff.mpr hnat
        have hm := mul_le_mul_of_nonneg_right hR (mul_nonneg (le_of_lt (inv_pos h100kp)) (le_of_lt (inv_pos h1000p)))
        have hc1 := mul_inv_cancel (ne_of_lt h100kp).symm
        have hc2 := mul_inv_cancel (ne_of_lt h1000p).symm
        simp only [div_eq_mul_inv]; grind
      refine le_trans (eexp_mono h1) ?_
      rw [eexp_nat_mul]
      have hstep : eexp (1 / ofNat 1000) ≤ ofNat 11 / ofNat 10 := by
        have hlt1 : 1 / ofNat 1000 < (1 : EReal) := by
          have h1000p := ofNat_pos (by decide : 0 < 1000)
          have hgt1 : (1 : EReal) < ofNat 1000 := by rw [← ofNat_one]; exact ofNat_lt_iff.mpr (by decide : 1 < 1000)
          have hm := mul_lt_mul_of_pos_right hgt1 (inv_pos h1000p)
          rw [EReal.one_mul, mul_inv_cancel (ne_of_lt h1000p).symm] at hm
          rwa [div_eq_mul_inv, EReal.one_mul]
        refine le_trans (eexp_le_inv_one_sub hlt1) ?_
        have h999 : 1 - 1 / ofNat 1000 = ofNat 999 / ofNat 1000 := by
          have hc := mul_inv_cancel (ne_of_lt (ofNat_pos (by decide : 0 < 1000))).symm
          have h1000 : (ofNat 1000 : EReal) = ofNat 999 + 1 := by rw [← ofNat_one, ← ofNat_add]
          rw [div_eq_mul_inv, div_eq_mul_inv]; grind
        rw [h999]
        have h999p := ofNat_pos (by decide : 0 < 999)
        have h1000p := ofNat_pos (by decide : 0 < 1000)
        have h10p := ofNat_pos (by decide : 0 < 10)
        have hinv : inv (ofNat 999 / ofNat 1000) = ofNat 1000 / ofNat 999 := by
          have h1 : (ofNat 999 / ofNat 1000) * (ofNat 1000 / ofNat 999) = 1 := by
            have hc1 := mul_inv_cancel (ne_of_lt h999p).symm
            have hc2 := mul_inv_cancel (ne_of_lt h1000p).symm
            rw [div_eq_mul_inv, div_eq_mul_inv]; grind
          have hc := mul_inv_cancel (ne_of_lt (div_pos h999p h1000p)).symm
          grind
        rw [hinv]
        have hnat : ofNat 1000 * ofNat 10 ≤ ofNat 11 * ofNat 999 := by
          rw [← ofNat_mul, ← ofNat_mul]; exact ofNat_le_iff.mpr (by decide)
        have hm := mul_le_mul_of_nonneg_right hnat (mul_nonneg (le_of_lt (inv_pos h999p)) (le_of_lt (inv_pos h10p)))
        have hc1 := mul_inv_cancel (ne_of_lt h999p).symm
        have hc2 := mul_inv_cancel (ne_of_lt h10p).symm
        simp only [div_eq_mul_inv]; grind
      exact pow_mono_spf (le_of_lt (eexp_pos _)) hstep M
    -- Combine: `9 * 81 * (1/6)^6 ≤ 1` and `81 * (1/6)^4 * (11/10) ≤ 1/10`, with `M ≥ 3`!
    have hfront : ofNat 9 * ofNat 81 * (1 / ofNat 6) ^ 6 ≤ 1 := by
      have h1e : (1 : EReal) = ofNat 1 := rfl
      rw [h1e, pow_div_ofNat_stf 1 6 6 (by decide)]
      have h66p := ofNat_pos (by decide : 0 < 6 ^ 6)
      have hnat : ofNat 9 * ofNat 81 * ofNat (1 ^ 6) ≤ ofNat (6 ^ 6) := by
        rw [← ofNat_mul, ← ofNat_mul]; exact ofNat_le_iff.mpr (by decide)
      have hm := mul_le_mul_of_nonneg_right hnat (le_of_lt (inv_pos h66p))
      have hc := mul_inv_cancel (ne_of_lt h66p).symm
      rw [div_eq_mul_inv]; grind
    have hbaseM : ofNat 81 * (1 / ofNat 6) ^ 4 * (ofNat 11 / ofNat 10) ≤ 1 / ofNat 10 := by
      have h1e : (1 : EReal) = ofNat 1 := rfl
      conv => lhs; arg 1; arg 2; rw [h1e, pow_div_ofNat_stf 1 6 4 (by decide)]
      have h64p := ofNat_pos (by decide : 0 < 6 ^ 4)
      have h10p := ofNat_pos (by decide : 0 < 10)
      have hnat : ofNat 81 * ofNat (1 ^ 4) * ofNat 11 ≤ ofNat (6 ^ 4) := by
        rw [← ofNat_mul, ← ofNat_mul]; exact ofNat_le_iff.mpr (by decide)
      have hm := mul_le_mul_of_nonneg_right hnat (mul_nonneg (le_of_lt (inv_pos h64p)) (le_of_lt (inv_pos h10p)))
      have hc1 := mul_inv_cancel (ne_of_lt h64p).symm
      have hc2 := mul_inv_cancel (ne_of_lt h10p).symm
      simp only [div_eq_mul_inv]; grind
    have h16_nn : (0 : EReal) ≤ 1 / ofNat 6 := div_nonneg (le_of_lt zero_lt_one) (ofNat_nonneg 6)
    have hcomb1 : ofNat 9 * (ofNat 81) ^ (M + 1) * (inv z) ^ (L + 1) * eexp E3 ≤
        (ofNat 9 * ofNat 81 * (1 / ofNat 6) ^ 6) *
        (ofNat 81 * (1 / ofNat 6) ^ 4 * (ofNat 11 / ofNat 10)) ^ M := by
      have h1 := mul_le_mul hpowL he3_M (le_of_lt (eexp_pos _))
        (mul_nonneg (pow_nonneg_spf h16_nn 6) (pow_nonneg_spf (pow_nonneg_spf h16_nn 4) M))
      have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (ofNat_nonneg 9) (pow_nonneg_spf (ofNat_nonneg 81) (M + 1)))
      have h81p : (ofNat 81 : EReal) ^ (M + 1) = (ofNat 81) ^ M * ofNat 81 := rfl
      rw [h81p, mul_pow_spf, mul_pow_spf]; grind
    have hM3 : (1 / ofNat 10) ^ M ≤ 1 / ofNat 1000 := by
      have h10_nn : (0 : EReal) ≤ 1 / ofNat 10 := div_nonneg (le_of_lt zero_lt_one) (ofNat_nonneg 10)
      have h10_le1 : (1 : EReal) / ofNat 10 ≤ 1 := by
        rw [div_le_iff (ofNat_pos (by decide : 0 < 10)), EReal.one_mul]; exact ofNat_le_iff.mpr (by decide)
      have hsp : (1 / ofNat 10) ^ M = (1 / ofNat 10) ^ 3 * (1 / ofNat 10) ^ (M - 3) := by
        rw [← pow_add_spf]; congr 1; omega
      rw [hsp]
      have hrem : (1 / ofNat 10) ^ (M - 3) ≤ 1 := by
        conv => rhs; rw [← one_pow_spf (M - 3)]
        exact pow_mono_spf h10_nn h10_le1 _
      have hm := mul_le_mul_of_nonneg_left hrem (pow_nonneg_spf h10_nn 3)
      rw [EReal.mul_one] at hm
      refine le_trans hm ?_
      have h1e : (1 : EReal) = ofNat 1 := rfl
      rw [h1e, pow_div_ofNat_stf 1 10 3 (by decide)]; exact le_refl _
    have hbaseM_nn : (0 : EReal) ≤ ofNat 81 * (1 / ofNat 6) ^ 4 * (ofNat 11 / ofNat 10) :=
      mul_nonneg (mul_nonneg (ofNat_nonneg 81) (pow_nonneg_spf h16_nn 4)) (div_nonneg (ofNat_nonneg 11) (ofNat_nonneg 10))
    have hpowM : (ofNat 81 * (1 / ofNat 6) ^ 4 * (ofNat 11 / ofNat 10)) ^ M ≤ 1 / ofNat 1000 :=
      le_trans (pow_mono_spf hbaseM_nn hbaseM M) hM3
    have hprod2 := mul_le_mul hfront hpowM (pow_nonneg_spf hbaseM_nn M) (le_of_lt zero_lt_one)
    rw [EReal.one_mul] at hprod2
    exact le_trans hcomb1 hprod2
  -- Term 3: `(1/2)^(L + 2) * eexp E3 ≤ 1 / 1000`!
  have hT3 : ((1 : EReal) / 2) ^ (L + 2) * eexp E3 ≤ 1 / ofNat 1000 := by
    have he3_L : eexp E3 ≤ (ofNat 3 / ofNat 2) ^ L := by
      have h1 : E3 ≤ ofNat L * (1 / ofNat 10) := by
        refine le_trans hE3_le ?_
        have h100k_pos : 0 < 100000 * K ^ 5 := Nat.mul_pos (by decide) (Nat.pow_pos (by omega))
        have h100kp : (0 : EReal) < ofNat (100000 * K ^ 5) := ofNat_pos h100k_pos
        have h10p := ofNat_pos (by decide : 0 < 10)
        have hinv : 1 / ofNat (100000 * K ^ 5) ≤ 1 / ofNat 10 := by
          rw [div_eq_mul_inv, div_eq_mul_inv, EReal.one_mul, EReal.one_mul]
          exact inv_le_inv h10p (ofNat_le_iff.mpr (by have := Nat.pow_pos (by omega : 0 < K) (n := 5); omega))
        have hm := mul_le_mul_of_nonneg_left hinv (ofNat_nonneg L)
        rw [div_eq_mul_inv (1 : EReal) (ofNat (100000 * K ^ 5)), EReal.one_mul] at hm
        rw [div_eq_mul_inv (ofNat L)]
        exact hm
      refine le_trans (eexp_mono h1) ?_
      rw [eexp_nat_mul]
      have hstep : eexp (1 / ofNat 10) ≤ ofNat 3 / ofNat 2 := by
        have hlt1 : 1 / ofNat 10 < (1 : EReal) := by
          have h10p := ofNat_pos (by decide : 0 < 10)
          have hgt1 : (1 : EReal) < ofNat 10 := by rw [← ofNat_one]; exact ofNat_lt_iff.mpr (by decide : 1 < 10)
          have hm := mul_lt_mul_of_pos_right hgt1 (inv_pos h10p)
          rw [EReal.one_mul, mul_inv_cancel (ne_of_lt h10p).symm] at hm
          rwa [div_eq_mul_inv, EReal.one_mul]
        refine le_trans (eexp_le_inv_one_sub hlt1) ?_
        have h9 : 1 - 1 / ofNat 10 = ofNat 9 / ofNat 10 := by
          have hc := mul_inv_cancel (ne_of_lt (ofNat_pos (by decide : 0 < 10))).symm
          have h10 : (ofNat 10 : EReal) = ofNat 9 + 1 := by rw [← ofNat_one, ← ofNat_add]
          rw [div_eq_mul_inv, div_eq_mul_inv]; grind
        rw [h9]
        have h9p := ofNat_pos (by decide : 0 < 9)
        have h10p := ofNat_pos (by decide : 0 < 10)
        have h2p := ofNat_pos (by decide : 0 < 2)
        have hinv : inv (ofNat 9 / ofNat 10) = ofNat 10 / ofNat 9 := by
          have h1 : (ofNat 9 / ofNat 10) * (ofNat 10 / ofNat 9) = 1 := by
            have hc1 := mul_inv_cancel (ne_of_lt h9p).symm
            have hc2 := mul_inv_cancel (ne_of_lt h10p).symm
            rw [div_eq_mul_inv, div_eq_mul_inv]; grind
          have hc := mul_inv_cancel (ne_of_lt (div_pos h9p h10p)).symm
          grind
        rw [hinv]
        have hnat : ofNat 10 * ofNat 2 ≤ ofNat 3 * ofNat 9 := by
          rw [← ofNat_mul, ← ofNat_mul]; exact ofNat_le_iff.mpr (by decide)
        have hm := mul_le_mul_of_nonneg_right hnat (mul_nonneg (le_of_lt (inv_pos h9p)) (le_of_lt (inv_pos h2p)))
        have hc1 := mul_inv_cancel (ne_of_lt h9p).symm
        have hc2 := mul_inv_cancel (ne_of_lt h2p).symm
        simp only [div_eq_mul_inv]; grind
      exact pow_mono_spf (le_of_lt (eexp_pos _)) hstep L
    have hm := mul_le_mul_of_nonneg_left he3_L (pow_nonneg_spf half_nonneg_spf (L + 2))
    have hrew : ((1 : EReal) / 2) ^ (L + 2) * (ofNat 3 / ofNat 2) ^ L = (1 / ofNat 4) * (ofNat 3 / ofNat 4) ^ L := by
      rw [pow_add_spf, EReal.mul_comm (((1 : EReal) / 2) ^ L), EReal.mul_assoc, ← mul_pow_spf]
      have h2e : (2 : EReal) = ofNat 2 := rfl
      have h4e : (ofNat 4 : EReal) = ofNat 2 * ofNat 2 := by rw [← ofNat_mul]
      have hsq : ((1 : EReal) / 2) ^ 2 = 1 / ofNat 4 := by
        change (1 * ((1 : EReal) / 2)) * ((1 : EReal) / 2) = _
        rw [div_eq_mul_inv, div_eq_mul_inv, h2e, h4e, inv_mul_rev]; grind
      have h34 : ((1 : EReal) / 2) * (ofNat 3 / ofNat 2) = ofNat 3 / ofNat 4 := by
        rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, h2e, h4e, inv_mul_rev]; grind
      rw [hsq, h34]
    rw [hrew] at hm
    refine le_trans hm ?_
    have h34_nn : (0 : EReal) ≤ ofNat 3 / ofNat 4 := div_nonneg (ofNat_nonneg 3) (ofNat_nonneg 4)
    have h34_le1 : ofNat 3 / ofNat 4 ≤ 1 := by
      rw [div_le_iff (ofNat_pos (by decide : 0 < 4)), EReal.one_mul]; exact ofNat_le_iff.mpr (by decide)
    have hL28 : (ofNat 3 / ofNat 4) ^ L ≤ (ofNat 3 / ofNat 4) ^ 28 := by
      have hsp : (ofNat 3 / ofNat 4) ^ L = (ofNat 3 / ofNat 4) ^ 28 * (ofNat 3 / ofNat 4) ^ (L - 28) := by
        rw [← pow_add_spf]; congr 1; omega
      rw [hsp]
      have hrem : (ofNat 3 / ofNat 4) ^ (L - 28) ≤ 1 := by
        conv => rhs; rw [← one_pow_spf (L - 28)]
        exact pow_mono_spf h34_nn h34_le1 _
      have h1 := mul_le_mul_of_nonneg_left hrem (pow_nonneg_spf h34_nn 28)
      rwa [EReal.mul_one] at h1
    have h4th : (ofNat 3 / ofNat 4) ^ 4 ≤ 1 / ofNat 3 := by
      rw [pow_div_ofNat_stf 3 4 4 (by decide)]
      have h44p := ofNat_pos (by decide : 0 < 4 ^ 4)
      have h3p := ofNat_pos (by decide : 0 < 3)
      have hnat : ofNat (3 ^ 4) * ofNat 3 ≤ ofNat (4 ^ 4) := by
        rw [← ofNat_mul]; exact ofNat_le_iff.mpr (by decide)
      have h1 := mul_le_mul_of_nonneg_right hnat (mul_nonneg (le_of_lt (inv_pos h44p)) (le_of_lt (inv_pos h3p)))
      have hc1 := mul_inv_cancel (ne_of_lt h44p).symm
      have hc2 := mul_inv_cancel (ne_of_lt h3p).symm
      simp only [div_eq_mul_inv]; grind
    have h28 : (ofNat 3 / ofNat 4) ^ 28 ≤ (1 / ofNat 3) ^ 7 := by
      rw [show (28 : Nat) = 4 * 7 by decide, pow_mul_spf]
      exact pow_mono_spf (pow_nonneg_spf h34_nn 4) h4th 7
    have hstep := mul_le_mul_of_nonneg_left (le_trans hL28 h28) (div_nonneg (le_of_lt zero_lt_one) (ofNat_nonneg 4))
    refine le_trans hstep ?_
    have h13_7 : (1 / ofNat 3) ^ 7 = ofNat 1 / ofNat (3 ^ 7) := by
      have h1e : (1 : EReal) = ofNat 1 := rfl; rw [h1e, pow_div_ofNat_stf 1 3 7 (by decide)]
    rw [h13_7]
    have h4p := ofNat_pos (by decide : 0 < 4)
    have h37p := ofNat_pos (by decide : 0 < 3 ^ 7)
    have h1000p := ofNat_pos (by decide : 0 < 1000)
    have hnat : ofNat 1000 ≤ ofNat 4 * ofNat (3 ^ 7) := by
      rw [← ofNat_mul]; exact ofNat_le_iff.mpr (by decide)
    have h1 := mul_le_mul_of_nonneg_right hnat
      (mul_nonneg (mul_nonneg (le_of_lt (inv_pos h4p)) (le_of_lt (inv_pos h37p))) (le_of_lt (inv_pos h1000p)))
    have hc1 := mul_inv_cancel (ne_of_lt h4p).symm
    have hc2 := mul_inv_cancel (ne_of_lt h37p).symm
    have hc3 := mul_inv_cancel (ne_of_lt h1000p).symm
    simp only [div_eq_mul_inv, ofNat_one]; grind
  -- Term 4: `2^(shift + 1) * (4*Q / (4*Q + 1))^(D / Q) ≤ (1 / 1000) * F_tilt K P Q q`!
  have hT4 : (2 : EReal) ^ (shift + 1) * (ofNat (4 * Q) / ofNat (4 * Q + 1)) ^ (D / Q) ≤
      (1 / ofNat 1000) * F_tilt K P Q q := by
    have hFq_lb : eexp (-(ofNat (L * L))) ≤ F_tilt K P Q q := by
      unfold F_tilt
      have hqne : q ≠ 0 := by omega
      simp only [hqne, ↓reduceIte]
      have hlnq_nn : 0 ≤ eln (ofNat q) := by
        have := eln_mono zero_lt_one (ofNat_le_iff.mpr hq_pos); rwa [eln_one] at this
      have hsq : c_tilt K P * eln (ofNat q) * eln (ofNat q) ≤ ofNat (L * L) := by
        have h1 : eln (ofNat q) * eln (ofNat q) ≤ ofNat (5 * L) * ofNat (5 * L) :=
          mul_le_mul hlnq_le_5L hlnq_le_5L hlnq_nn (ofNat_nonneg _)
        have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt (c_tilt_pos (K := K) (by omega) P))
        rw [← EReal.mul_assoc] at h2
        refine le_trans h2 ?_
        unfold c_tilt
        have hden_pos : 0 < 1000000 * K ^ 5 * (3 * P + 4) :=
          Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by omega))) (by omega)
        have hdp := ofNat_pos hden_pos
        have hnat : (5 * L) * (5 * L) ≤ (L * L) * (1000000 * K ^ 5 * (3 * P + 4)) := by
          have h25 : (5 * L) * (5 * L) = (L * L) * 25 := by ac_rfl
          have hbig : 25 ≤ 1000000 * K ^ 5 * (3 * P + 4) :=
            Nat.le_trans (by decide : 25 ≤ 1000000)
              (Nat.le_trans (Nat.le_mul_of_pos_right 1000000 (Nat.pow_pos (by omega : 0 < K)))
                (Nat.le_mul_of_pos_right _ (by omega : 0 < 3 * P + 4)))
          rw [h25]; exact Nat.mul_le_mul_left (L * L) hbig
        have hR : ofNat (5 * L) * ofNat (5 * L) ≤ ofNat (L * L) * ofNat (1000000 * K ^ 5 * (3 * P + 4)) := by
          rw [← ofNat_mul, ← ofNat_mul]; exact ofNat_le_iff.mpr hnat
        have hm := mul_le_mul_of_nonneg_right hR (le_of_lt (inv_pos hdp))
        have hc := mul_inv_cancel (ne_of_lt hdp).symm
        rw [div_eq_mul_inv]; grind
      have hexp := eexp_mono (show -(ofNat (L * L)) ≤ -(c_tilt K P * eln (ofNat q) * eln (ofNat q)) by grind)
      have h1 := mul_le_mul_of_nonneg_right (C_tilt_ge_one (K := K) (by omega) P Q)
        (le_of_lt (eexp_pos (-(c_tilt K P * eln (ofNat q) * eln (ofNat q)))))
      rw [EReal.one_mul] at h1
      exact le_trans hexp h1
    have h2_L : (2 : EReal) ^ (shift + 1) ≤ eexp (ofNat L) := by
      have h2_ge1 : (1 : EReal) ≤ 2 := ofNat_le_iff.mpr (by decide : 1 ≤ 2)
      have h2_le_e : (2 : EReal) ≤ eexp 1 := by have := one_add_le_eexp (1 : EReal); grind
      have hmono : (2 : EReal) ^ (shift + 1) ≤ (2 : EReal) ^ L := by
        have hsp : (2 : EReal) ^ L = (2 : EReal) ^ (shift + 1) * (2 : EReal) ^ (L - (shift + 1)) := by
          rw [← pow_add_spf]; congr 1; omega
        rw [hsp]
        have hge : 1 ≤ (2 : EReal) ^ (L - (shift + 1)) := by
          conv => lhs; rw [← one_pow_spf (L - (shift + 1))]
          exact pow_mono_spf (le_of_lt zero_lt_one) h2_ge1 _
        have hm := mul_le_mul_of_nonneg_left hge (pow_nonneg_spf (ofNat_nonneg 2) (shift + 1))
        rwa [EReal.mul_one] at hm
      refine le_trans hmono ?_
      have hp := pow_mono_spf (ofNat_nonneg 2) h2_le_e L
      rwa [← eexp_nat_mul, EReal.mul_one] at hp
    have hch_exp : (ofNat (4 * Q) / ofNat (4 * Q + 1)) ^ (D / Q) ≤
        eexp (ofNat (D / Q) * -(1 / ofNat (4 * Q + 1))) := by
      have hA_pos : 0 < 4 * Q + 1 := by omega
      have hbase : ofNat (4 * Q) / ofNat (4 * Q + 1) ≤ eexp (-(1 / ofNat (4 * Q + 1))) := by
        have h1 : ofNat (4 * Q) / ofNat (4 * Q + 1) = 1 + -(1 / ofNat (4 * Q + 1)) := by
          have hc := mul_inv_cancel (ne_of_lt (ofNat_pos hA_pos)).symm
          have hA : (ofNat (4 * Q + 1) : EReal) = ofNat (4 * Q) + 1 := by rw [← ofNat_one, ← ofNat_add]
          rw [div_eq_mul_inv, div_eq_mul_inv]; grind
        rw [h1]; exact one_add_le_eexp _
      have hp := pow_mono_spf (div_nonneg (ofNat_nonneg _) (ofNat_nonneg _)) hbase (D / Q)
      rwa [← eexp_nat_mul] at hp
    -- Nat inequality: `(4 * Q + 1) * (L * L + L + 1000) ≤ D / Q`!
    have hDQ_ge : (4 * Q + 1) * (L * L + L + 1000) ≤ D / Q := by
      have hD_lb : 2 ^ (3 * L - 1) ≤ D := by
        have h1 := pow2_bitLenNat_sub_one_le hD_pos
        have h2 : 3 * L - 1 ≤ bitLenNat D - 1 := by dsimp only [L]; omega
        exact Nat.le_trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2) h2) h1
      have hL_half : L ≤ 2 ^ (L / 2) := by
        have haux : ∀ m : Nat, 3 ≤ m → 2 * m + 1 ≤ 2 ^ m := fun m hm => by
          induction m with
          | zero => omega
          | succ m ihm =>
            by_cases hm3 : m < 3
            · have : m = 2 := by omega
              subst this; decide
            · have := ihm (by omega); rw [Nat.pow_succ]; omega
        have := haux (L / 2) (by omega)
        omega
      have hL4_le : L * L * (L * L) ≤ 2 ^ (2 * L) := by
        have hL2 : L * L ≤ 2 ^ (2 * (L / 2)) := by
          have := Nat.mul_le_mul hL_half hL_half; rwa [← Nat.pow_add, ← Nat.two_mul] at this
        have hL4 : L * L * (L * L) ≤ 2 ^ (4 * (L / 2)) := by
          have := Nat.mul_le_mul hL2 hL2
          rwa [← Nat.pow_add, show 2 * (L / 2) + 2 * (L / 2) = 4 * (L / 2) by omega] at this
        exact Nat.le_trans hL4 (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 4 * (L / 2) ≤ 2 * L))
      have h3L4_le : 3 * (L * L * (L * L)) ≤ 2 ^ (3 * L - 1) := by
        have h3 : 3 ≤ 2 ^ (L - 1) :=
          Nat.le_trans (by decide : 3 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 2 ≤ L - 1))
        have hm := Nat.mul_le_mul h3 hL4_le
        rw [← Nat.pow_add, show L - 1 + 2 * L = 3 * L - 1 by omega] at hm
        exact hm
      have hpoly : Q * ((4 * Q + 1) * (L * L + L + 1000)) + Q ≤ 3 * (L * L * (L * L)) := by
        have hQ_le : Q ≤ L := by omega
        have h4Q_le : 4 * Q + 1 ≤ L := by omega
        have hQ4Q : Q * (4 * Q + 1) ≤ L * L := Nat.mul_le_mul hQ_le h4Q_le
        have hmid : L * L + L + 1000 ≤ 2 * (L * L) := by
          have : L + 1000 ≤ L * L := by
            have : 40000 * L ≤ L * L := Nat.mul_le_mul_right L hL_ge40k
            omega
          omega
        have h1 : Q * ((4 * Q + 1) * (L * L + L + 1000)) = (Q * (4 * Q + 1)) * (L * L + L + 1000) := by ac_rfl
        have h2 : (Q * (4 * Q + 1)) * (L * L + L + 1000) ≤ (L * L) * (2 * (L * L)) :=
          Nat.mul_le_mul hQ4Q hmid
        have h3 : Q ≤ L * L * (L * L) := by
          have hL_le_L2 : L ≤ L * L := Nat.le_mul_of_pos_right L (by omega)
          have hL2_le_L4 : L * L ≤ L * L * (L * L) := Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) (by omega))
          omega
        have hR : (L * L) * (2 * (L * L)) + L * L * (L * L) = 3 * (L * L * (L * L)) := by grind
        omega
      have hleD : Q * ((4 * Q + 1) * (L * L + L + 1000)) + Q ≤ D :=
        Nat.le_trans hpoly (Nat.le_trans h3L4_le hD_lb)
      exact (Nat.le_div_iff_mul_le (by omega : 0 < Q)).mpr
        (by rw [Nat.mul_comm _ Q]; exact Nat.le_trans (Nat.le_add_right _ Q) hleD)
    have hprod := mul_le_mul h2_L hch_exp
      (pow_nonneg_spf (div_nonneg (ofNat_nonneg _) (ofNat_nonneg _)) (D / Q)) (le_of_lt (eexp_pos _))
    rw [← eexp_add] at hprod
    have hexp_le : ofNat L + ofNat (D / Q) * -(1 / ofNat (4 * Q + 1)) ≤ -(ofNat 1000) + -(ofNat (L * L)) := by
      have hAp : (0 : EReal) < ofNat (4 * Q + 1) := ofNat_pos (by omega)
      have hR : ofNat (4 * Q + 1) * (ofNat (L * L) + ofNat L + ofNat 1000) ≤ ofNat (D / Q) := by
        rw [← ofNat_add, ← ofNat_add, ← ofNat_mul]; exact ofNat_le_iff.mpr hDQ_ge
      have hm := mul_le_mul_of_nonneg_right hR (le_of_lt (inv_pos hAp))
      have hc := mul_inv_cancel (ne_of_lt hAp).symm
      have hL' : ofNat (4 * Q + 1) * (ofNat (L * L) + ofNat L + ofNat 1000) * inv (ofNat (4 * Q + 1)) =
          ofNat (L * L) + ofNat L + ofNat 1000 := by
        rw [EReal.mul_comm (ofNat (4 * Q + 1)), EReal.mul_assoc, hc, EReal.mul_one]
      rw [hL'] at hm
      clear hq hDsq hD_ge hratio hlnq_le_5L hE3_le hT1 hT2 hT3 hFq_lb h2_L hch_exp hprod hR hL'
      rw [div_eq_mul_inv]; grind
    have h1 := le_trans hprod (eexp_mono hexp_le)
    rw [eexp_add] at h1
    have he1000 : eexp (-(ofNat 1000)) ≤ 1 / ofNat 1000 := by
      refine le_trans (eexp_neg_le_inv_one_add (ofNat_nonneg 1000)) ?_
      rw [div_eq_mul_inv, EReal.one_mul]
      exact inv_le_inv (ofNat_pos (by decide : 0 < 1000)) (by grind : ofNat 1000 ≤ 1 + ofNat 1000)
    exact le_trans h1 (mul_le_mul he1000 hFq_lb (le_of_lt (eexp_pos _))
      (div_nonneg (le_of_lt zero_lt_one) (ofNat_nonneg 1000)))
  -- Combine all 4 terms: `(1/2 + 1/1000 + 1/1000 + 1/1000) * F_tilt ≤ F_tilt`!
  rw [hratio]
  have hbulk : ((1 - 1 / ofNat (50 * K ^ 3)) ^ M +
      ofNat 9 * (ofNat 81) ^ (M + 1) * (inv z) ^ (L + 1) +
      ((1 : EReal) / 2) ^ (L + 2)) * (F_tilt K P Q q * eexp E3) ≤
      ((1 : EReal) / 2 + 1 / ofNat 1000 + 1 / ofNat 1000) * F_tilt K P Q q := by
    have hdist : ((1 - 1 / ofNat (50 * K ^ 3)) ^ M +
        ofNat 9 * (ofNat 81) ^ (M + 1) * (inv z) ^ (L + 1) +
        ((1 : EReal) / 2) ^ (L + 2)) * (F_tilt K P Q q * eexp E3) =
        ((1 - 1 / ofNat (50 * K ^ 3)) ^ M * eexp E3 +
         ofNat 9 * (ofNat 81) ^ (M + 1) * (inv z) ^ (L + 1) * eexp E3 +
         ((1 : EReal) / 2) ^ (L + 2) * eexp E3) * F_tilt K P Q q := by grind
    rw [hdist]
    exact mul_le_mul_of_nonneg_right (EReal.add_le_add (EReal.add_le_add hT1 hT2) hT3) (F_tilt_nonneg K P Q q)
  have hsum4 := EReal.add_le_add hbulk hT4
  refine le_trans hsum4 ?_
  have hlt1 : ((1 : EReal) / 2 + 1 / ofNat 1000 + 1 / ofNat 1000) + 1 / ofNat 1000 ≤ 1 := by
    have h2p := ofNat_pos (by decide : 0 < 2)
    have h1000p := ofNat_pos (by decide : 0 < 1000)
    have hc2 : (2 : EReal) * inv 2 = 1 := mul_inv_cancel (ne_of_lt h2p).symm
    have hc1k := mul_inv_cancel (ne_of_lt h1000p).symm
    have hnat : ofNat 503 ≤ ofNat 1000 := ofNat_le_iff.mpr (by decide)
    have hm := mul_le_mul_of_nonneg_right hnat (le_of_lt (inv_pos h1000p))
    have h1000e : (ofNat 1000 : EReal) = 2 * ofNat 500 := by
      have h2e : (2 : EReal) = ofNat 2 := rfl; rw [h2e, ← ofNat_mul]
    have h503e : (ofNat 503 : EReal) = ofNat 500 + 1 + 1 + 1 := by
      rw [← ofNat_one, ← ofNat_add, ← ofNat_add, ← ofNat_add]
    clear hq hDsq hD_ge hratio hlnq_le_5L hE3_le hT1 hT2 hT3 hT4 hbulk hsum4
    rw [h503e, hc1k] at hm
    have hhalf_eq : (1 : EReal) / 2 = ofNat 500 * inv (ofNat 1000) := by
      have h1 : (2 : EReal) * (ofNat 500 * inv (ofNat 1000)) = 1 := by rw [← EReal.mul_assoc, ← h1000e, hc1k]
      rw [div_eq_mul_inv]; grind
    rw [hhalf_eq]; simp only [div_eq_mul_inv]; grind
  have hm := mul_le_mul_of_nonneg_right hlt1 (F_tilt_nonneg K P Q q)
  rw [EReal.one_mul] at hm
  grind

/-- **MASTER UNIFORM STRONG-INDUCTION THEOREM (`M_tilt_le_F_tilt`)**:
    For ANY compact contracting band `(K, P, Q)` (`K ≥ 2`, `1 ≤ P < Q`, `3^P < 2^Q`),
    ANY tilt `t` with `1 / K ≤ t`, `1 / K ≤ 1 - t`, `1 - t ≤ (P - 1) / Q`,
    EVERY `q ≥ 1`, EVERY truncation `R`, and EVERY `ξ` with `3 ∤ ξ`:
      `M_tilt t q R ξ ≤ F_tilt K P Q q`! -/
theorem M_tilt_le_F_tilt {K P Q : Nat} {t : EReal}
    (hK : 2 ≤ K) (hP : 1 ≤ P) (hPQ : P < Q) (h32 : 3 ^ P < 2 ^ Q)
    (ht_lo : 1 / ofNat K ≤ t) (hp_lo : 1 / ofNat K ≤ 1 - t)
    (hp_hi : 1 - t ≤ ofNat (P - 1) / ofNat Q) :
    ∀ q R ξ : Nat, 1 ≤ q → ξ % 3 ≠ 0 → M_tilt t q R ξ ≤ F_tilt K P Q q := by
  have hKpos : (0 : EReal) < ofNat K := ofNat_pos (by omega)
  have h1K_pos : (0 : EReal) < 1 / ofNat K := div_pos zero_lt_one hKpos
  have ht0 : 0 ≤ t := le_trans (le_of_lt h1K_pos) ht_lo
  have ht1 : t < 1 := by have : 0 < 1 - t := lt_of_lt_of_le h1K_pos hp_lo; grind
  intro q
  induction q using Nat.strongRecOn with
  | ind q ih =>
    intro R ξ hq hξ
    by_cases hbase : q ≤ 2 ^ Q0_exp_t K P Q
    · exact le_trans (M_tilt_le_one ht0 ht1 q R ξ) (one_le_F_tilt_of_le_pow2 (by omega) hq hbase)
    · have hq_gt : 2 ^ Q0_exp_t K P Q < q := by omega
      let M := 3 ^ (2 * q)
      have hM_pos : 0 < M := pow3_pos_spf (2 * q)
      have hM_dvd3 : 3 ∣ M := ⟨3 ^ (2 * q - 1), by
        dsimp only [M]; conv => lhs; rw [show 2 * q = (2 * q - 1) + 1 by omega]; rw [Nat.pow_succ, Nat.mul_comm]⟩
      have hM_odd : M % 2 = 1 := by
        clear hq hbase hq_gt hM_pos hM_dvd3 ih
        dsimp only [M]
        induction (2 * q) with
        | zero => decide
        | succ k ihk => rw [Nat.pow_succ, Nat.mul_mod, ihk]
      let u := ξ % M
      have hu_lt : u < M := Nat.mod_lt ξ hM_pos
      have hu_not3 : u % 3 ≠ 0 := by dsimp only [u]; rw [Nat.mod_mod_of_dvd ξ hM_dvd3]; exact hξ
      have hu_pos : 1 ≤ u := by omega
      let r0 := modDist M ξ
      have hr_eq_cases : r0 = u ∨ r0 = M - u := by
        dsimp only [r0, u]; unfold modDist
        by_cases h : ξ % M ≤ M - ξ % M
        · left; omega
        · right; omega
      have hMt_eq : M_tilt t q R ξ = M_tilt t q R r0 := by
        rcases hr_eq_cases with h | h
        · rw [h]; dsimp only [u]; exact (M_tilt_mod t q R ξ).symm
        · rw [h]
          have hltM : M - u < M := by omega
          have hneg := M_tilt_neg_mod t q R ξ
          have hmod_eq : (3 ^ (2 * q) - ξ % 3 ^ (2 * q)) % 3 ^ (2 * q) = M - u := by
            dsimp only [M, u]; exact Nat.mod_eq_of_lt hltM
          rw [hmod_eq] at hneg; exact hneg.symm
      rw [hMt_eq]
      have hr1 : 1 ≤ r0 := by rcases hr_eq_cases with h | h <;> rw [h] <;> omega
      have hr2 : 2 * r0 < 3 ^ (2 * q) := by dsimp only [r0, M]; unfold modDist; omega
      have hr3 : r0 % 3 ≠ 0 := by
        rcases hr_eq_cases with h | h
        · rw [h]; exact hu_not3
        · rw [h]; rcases hM_dvd3 with ⟨k3, hk3⟩; omega
      have hIH_all : ∀ q', q' < q → ∀ ξ', ξ' % 3 ≠ 0 → M_tilt t q' R ξ' ≤ F_tilt K P Q q' := fun q' hq' ξ' hξ' => by
        by_cases hq'0 : q' = 0
        · subst hq'0
          exact le_trans (M_tilt_zero_le_one t R ξ')
            (by unfold F_tilt; simp only [↓reduceIte]; exact C_tilt_ge_one (K := K) (by omega) P Q)
        · exact ih q' hq' R ξ' (by omega) hξ'
      -- Abstract `r0` to a plain `Nat` variable `r` so `v2Nat r` never unfolds `modDist (3^(2*q)) ξ`!
      have hdispatch : ∀ r : Nat, 1 ≤ r → 2 * r < 3 ^ (2 * q) → r % 3 ≠ 0 → M_tilt t q R r ≤ F_tilt K P Q q := by
        intro r hr1' hr2' hr3'
        by_cases hreg1 : r % 4 ≠ 0 ∨ 4 * r ≥ 3 ^ (2 * q)
        · have h1 := M_tilt_regime1 (K := K) (R := R) hK ht_lo hp_lo hq hr1' hr2' hr3' hreg1
            (F_tilt_nonneg K P Q (q - 1)) (hIH_all (q - 1) (by omega))
          exact le_trans h1 (regime1_F_tilt_close hK hP hPQ hq_gt)
        · have hr4 : 4 * r < 3 ^ (2 * q) := by omega
          have hr_div4 : r % 4 = 0 := by
            by_cases h : r % 4 = 0
            · exact h
            · exact absurd (Or.inl h) hreg1
          have hD2 : 2 ≤ v2Nat r := by
            obtain ⟨r_odd, hr_odd, hr_eq⟩ := v2Nat_factor hr1'
            by_cases hlt : v2Nat r < 2
            · exfalso
              have hv01 : v2Nat r = 0 ∨ v2Nat r = 1 := by omega
              rcases hv01 with hv | hv
              · rw [hv, Nat.pow_zero, Nat.one_mul] at hr_eq; omega
              · rw [hv, Nat.pow_one] at hr_eq; omega
            · omega
          by_cases hreg2a : v2Nat r < D_thresh Q
          · have h1 := M_tilt_regime2a (K := K) (Q := Q) (R := R) hK ht_lo hp_lo hq hr1' hr4 hr3' hD2 hreg2a
              (F_tilt_nonneg K P Q (q - 1)) (hIH_all (q - 1) (by omega))
            exact le_trans h1 (regime2a_F_tilt_close hK hP hPQ hq_gt)
          · have hD_lo : D_thresh Q ≤ v2Nat r := by omega
            by_cases hreg2b : v2Nat r * v2Nat r < q
            · have h1 := M_tilt_regime2b (K := K) (P := P) (Q := Q) (R := R)
                hK hP hPQ h32 ht_lo hp_lo hp_hi hr1' hr4 hr3' hD_lo hreg2b hIH_all
              exact le_trans h1 (regime2b_F_tilt_close hK hP hPQ hq_gt hD_lo hreg2b)
            · have hDsq : q ≤ v2Nat r * v2Nat r := by omega
              have h1 := M_tilt_regime3 (K := K) (P := P) (Q := Q) (R := R)
                hK hP hPQ h32 ht_lo hp_lo hp_hi hq_gt hr1' hr4 hr3' hDsq hIH_all
              exact le_trans h1 (regime3_F_tilt_close hK hP hPQ hq_gt hDsq)
      exact hdispatch r0 hr1 hr2 hr3

/-- **Universal Zero-Square-Root Completing-the-Square Super-Polynomial Domination (`eexp_neg_sq_le_poly`)**:
    For EVERY `c > 0`, EVERY `A : Nat`, and EVERY `n ≥ 1`:
      `(ofNat n) ^ A * eexp (-(c * eln (ofNat n) * eln (ofNat n))) ≤ eexp (ofNat A * ofNat A / (4 * c))`! -/
theorem eexp_neg_sq_le_poly {c : EReal} (hc : 0 < c) (A : Nat) {n : Nat} (hn : 1 ≤ n) :
    (ofNat n) ^ A * eexp (-(c * eln (ofNat n) * eln (ofNat n))) ≤
      eexp (ofNat A * ofNat A / (4 * c)) := by
  have hnp : (0 : EReal) < ofNat n := ofNat_pos hn
  have hnA : (ofNat n) ^ A = eexp (ofNat A * eln (ofNat n)) := by
    rw [eexp_nat_mul, eexp_eln hnp]
  rw [hnA, ← eexp_add]
  apply eexp_mono
  let x := eln (ofNat n)
  have h4c_pos : (0 : EReal) < 4 * c := mul_pos (ofNat_pos (by decide : 0 < 4)) hc
  have h4cc := mul_inv_cancel (ne_of_lt h4c_pos).symm
  have hsq : 0 ≤ (2 * c * x - ofNat A) * (2 * c * x - ofNat A) := sq_nonneg _
  have hmul : 4 * c * (ofNat A * x + -(c * x * x)) ≤ ofNat A * ofNat A := by grind
  have hm := mul_le_mul_of_nonneg_right hmul (le_of_lt (inv_pos h4c_pos))
  rw [div_eq_mul_inv]; grind

/-! ### Part 4: Headline Unconditional All-Tilt (`3^(b - a) < 2^b`) Quasi- & Super-Polynomial Theorems -/


/-! #### Reusable Super-Polynomial Sobolev & Interval Discrepancy Engines -/

private theorem sumRangeR_inv_sq_tail_stf {a : Nat} (ha : 2 ≤ a) (k : Nat) :
    sumRangeR k (fun i => (1 : EReal) / (ofNat (a + i) * ofNat (a + i))) ≤ 1 / ofNat (a - 1) := by
  have htel : sumRangeR k (fun i => 1 / ofNat (a + i - 1) - 1 / ofNat (a + i)) =
      1 / ofNat (a - 1) - 1 / ofNat (a + k - 1) := by
    induction k with
    | zero => rw [sumRangeR_zero, Nat.add_zero]; grind
    | succ k ih =>
      rw [sumRangeR_succ, ih]
      have h1 : a + (k + 1) - 1 = a + k := by omega
      rw [h1]; grind
  have hle : sumRangeR k (fun i => (1 : EReal) / (ofNat (a + i) * ofNat (a + i))) ≤
      sumRangeR k (fun i => 1 / ofNat (a + i - 1) - 1 / ofNat (a + i)) := by
    apply sumRangeR_le; intro i _
    have hp1 : (0 : EReal) < ofNat (a + i - 1) := ofNat_pos (by omega)
    have hp2 : (0 : EReal) < ofNat (a + i) := ofNat_pos (by omega)
    have hdiff : 1 / ofNat (a + i - 1) - 1 / ofNat (a + i) =
        1 / (ofNat (a + i - 1) * ofNat (a + i)) := by
      have h1 : ofNat (a + i) = ofNat (a + i - 1) + 1 := by
        rw [← ofNat_one, ← ofNat_add]; congr 1; omega
      have hc1 := mul_inv_cancel (ne_of_lt hp1).symm
      have hc2 := mul_inv_cancel (ne_of_lt hp2).symm
      rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, inv_mul_rev]; grind
    rw [hdiff, div_eq_mul_inv, div_eq_mul_inv, EReal.one_mul, EReal.one_mul]
    apply inv_le_inv (mul_pos hp1 hp2)
    exact mul_le_mul_of_nonneg_right (ofNat_le_iff.mpr (by omega)) (le_of_lt hp2)
  have hnn : (0 : EReal) ≤ 1 / ofNat (a + k - 1) := div_nonneg (le_of_lt zero_lt_one) (ofNat_nonneg _)
  rw [htel] at hle; grind

private theorem sumRangeR_inv_sq_le_two_stf (N : Nat) :
    sumRangeR N (fun h => if h = 0 then (0 : EReal) else 1 / (ofNat h * ofNat h)) ≤ 2 := by
  by_cases hN2 : N ≤ 2
  · have hcases : N = 0 ∨ N = 1 ∨ N = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · rw [sumRangeR_zero]; exact ofNat_nonneg 2
    · rw [sumRangeR_succ, sumRangeR_zero]; simp only [↓reduceIte, EReal.zero_add]; exact ofNat_nonneg 2
    · rw [sumRangeR_succ, sumRangeR_succ, sumRangeR_zero]
      simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte, EReal.zero_add, ofNat_one, EReal.mul_one]
      have h1 : (1 : EReal) / 1 = 1 := by
        rw [div_eq_mul_inv, EReal.one_mul]; have := mul_inv_cancel (ne_of_lt zero_lt_one).symm; rwa [EReal.one_mul] at this
      rw [h1]; exact ofNat_le_iff.mpr (by decide : 1 ≤ 2)
  · have hsp : N = 2 + (N - 2) := by omega
    conv => lhs; arg 1; rw [hsp]
    rw [sumRangeR_append_spf]
    have hfront : sumRangeR 2 (fun h => if h = 0 then (0 : EReal) else 1 / (ofNat h * ofNat h)) = 1 := by
      rw [sumRangeR_succ, sumRangeR_succ, sumRangeR_zero]
      simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte, EReal.zero_add, ofNat_one, EReal.mul_one]
      rw [div_eq_mul_inv, EReal.one_mul]; have := mul_inv_cancel (ne_of_lt zero_lt_one).symm; rwa [EReal.one_mul] at this
    have htail : sumRangeR (N - 2) (fun i => if 2 + i = 0 then (0 : EReal) else 1 / (ofNat (2 + i) * ofNat (2 + i))) ≤ 1 := by
      have hcongr : sumRangeR (N - 2) (fun i => if 2 + i = 0 then (0 : EReal) else 1 / (ofNat (2 + i) * ofNat (2 + i))) =
          sumRangeR (N - 2) (fun i => 1 / (ofNat (2 + i) * ofNat (2 + i))) :=
        sumRangeR_congr fun i _ => by simp only [show 2 + i ≠ 0 by omega, ↓reduceIte]
      rw [hcongr]
      have h := sumRangeR_inv_sq_tail_stf (a := 2) (by decide) (N - 2)
      have h1 : (1 : EReal) / ofNat (2 - 1) = 1 := by
        change (1 : EReal) / ofNat 1 = 1
        rw [ofNat_one, div_eq_mul_inv, EReal.one_mul]
        have := mul_inv_cancel (ne_of_lt zero_lt_one).symm; rwa [EReal.one_mul] at this
      rwa [h1] at h
    rw [hfront]; grind

private theorem poly_le_const_mul_pow3_half_stf (A : Nat) {n : Nat} (hn : 2 ≤ n) :
    (ofNat n) ^ A ≤ (ofNat (6 * A + 1)) ^ A * ofNat (3 ^ (n / 2)) := by
  by_cases hA0 : A = 0
  · subst hA0; change (1 : EReal) ≤ 1 * ofNat (3 ^ (n / 2))
    rw [EReal.one_mul, ← ofNat_one]; exact ofNat_le_iff.mpr (pow3_pos_spf (n / 2))
  · have hA1 : 1 ≤ A := by omega
    have hhalf_le_ln2 : (1 : EReal) / 2 ≤ eln 2 := by
      have h2p : (0 : EReal) < 2 := ofNat_pos (by decide : 0 < 2)
      have hlt1 : (1 : EReal) / 2 < 1 := by
        have hgt1 : (1 : EReal) < 2 := by rw [← ofNat_one]; exact ofNat_lt_iff.mpr (by decide : 1 < 2)
        have hm := mul_lt_mul_of_pos_right hgt1 (inv_pos h2p)
        rw [EReal.one_mul, mul_inv_cancel (ne_of_lt h2p).symm] at hm
        rwa [div_eq_mul_inv, EReal.one_mul]
      have h1 := eexp_le_inv_one_sub hlt1
      have h2eq : inv ((1 : EReal) - 1 / 2) = 2 := by
        have hc2 := mul_inv_cancel (ne_of_lt h2p).symm
        have hsub : (1 : EReal) - 1 / 2 = 1 / 2 := by rw [div_eq_mul_inv]; grind
        rw [hsub]
        have h1' : ((1 : EReal) / 2) * 2 = 1 := by rw [div_eq_mul_inv]; grind
        have hc := mul_inv_cancel (ne_of_lt (div_pos zero_lt_one h2p)).symm
        grind
      rw [h2eq] at h1
      have hm := eln_mono (eexp_pos _) h1
      rwa [eln_eexp] at hm
    let K := 6 * A
    have hK_pos : 0 < K := by dsimp only [K]; omega
    have hKp : (0 : EReal) < ofNat K := ofNat_pos hK_pos
    have hstep1 : ofNat n / ofNat K ≤ eexp (ofNat n / ofNat K) := by
      have h := one_add_le_eexp (ofNat n / ofNat K); grind
    have hpow := pow_mono_spf (div_nonneg (ofNat_nonneg n) (le_of_lt hKp)) hstep1 A
    rw [← eexp_nat_mul] at hpow
    have hexp_le : ofNat A * (ofNat n / ofNat K) ≤ ofNat (n / 2) * eln 2 := by
      have hA_K : ofNat A * (ofNat n / ofNat K) = ofNat n / ofNat 6 := by
        dsimp only [K]; rw [ofNat_mul 6 A]
        have hcA := mul_inv_cancel (ne_of_lt (ofNat_pos hA1)).symm
        rw [div_eq_mul_inv, div_eq_mul_inv, inv_mul_rev]; grind
      rw [hA_K]
      have h3m : n ≤ 3 * (n / 2) := by omega
      have h1 : ofNat n / ofNat 6 ≤ ofNat (n / 2) * ((1 : EReal) / 2) := by
        have h6p := ofNat_pos (by decide : 0 < 6)
        have h62 : (ofNat 6 : EReal) = ofNat 3 * 2 := by
          have h2e : (2 : EReal) = ofNat 2 := rfl; rw [h2e, ← ofNat_mul]
        have hR : ofNat n ≤ ofNat 3 * ofNat (n / 2) := by rw [← ofNat_mul]; exact ofNat_le_iff.mpr h3m
        have hm := mul_le_mul_of_nonneg_right hR (le_of_lt (inv_pos h6p))
        have hc3 := mul_inv_cancel (ne_of_lt (ofNat_pos (by decide : 0 < 3))).symm
        simp only [div_eq_mul_inv]; rw [h62, inv_mul_rev] at hm ⊢; grind
      exact le_trans h1 (mul_le_mul_of_nonneg_left hhalf_le_ln2 (ofNat_nonneg (n / 2)))
    have h2m : eexp (ofNat (n / 2) * eln 2) = ofNat (2 ^ (n / 2)) := by
      have h2p : (0 : EReal) < 2 := ofNat_pos (by decide : 0 < 2)
      have h2e : (2 : EReal) = ofNat 2 := rfl
      rw [eexp_nat_mul, eexp_eln h2p, h2e, ← ofNat_pow_spf]
    have h23 : ofNat (2 ^ (n / 2)) ≤ ofNat (3 ^ (n / 2)) :=
      ofNat_le_iff.mpr (Nat.pow_le_pow_left (by decide : 2 ≤ 3) (n / 2))
    have hchain : (ofNat n / ofNat K) ^ A ≤ ofNat (3 ^ (n / 2)) :=
      le_trans hpow (le_trans (eexp_mono hexp_le) (by rwa [h2m]))
    rw [pow_div_ofNat_stf n K A hK_pos] at hchain
    have hKAp : (0 : EReal) < ofNat (K ^ A) := ofNat_pos (Nat.pow_pos hK_pos (n := A))
    have hm := mul_le_mul_of_nonneg_left hchain (le_of_lt hKAp)
    have hL : ofNat (K ^ A) * (ofNat (n ^ A) / ofNat (K ^ A)) = (ofNat n) ^ A := by
      have hc := mul_inv_cancel (ne_of_lt hKAp).symm
      rw [div_eq_mul_inv, ofNat_pow_spf n A]; grind
    rw [hL, ofNat_pow_spf] at hm
    have hK_le : (ofNat K) ^ A ≤ (ofNat (6 * A + 1)) ^ A :=
      pow_mono_spf (ofNat_nonneg K) (ofNat_le_iff.mpr (by dsimp only [K]; omega)) A
    exact le_trans hm (mul_le_mul_of_nonneg_right hK_le (ofNat_nonneg _))

/-- Generic low-`v3` Fourier-to-`l2Discrepancy` bridge on `ℤ/3^nℤ`:
    if `prob` is a probability distribution on `ℤ/3^nℤ` whose low-valuation frequencies (`1 ≤ h`, `v3 h ≤ n / 2`)
    satisfy `(ofNat n) ^ A * normSq (dft (3 ^ n) prob h) ≤ C0`, then
      `(ofNat n) ^ A * l2Discrepancy (3 ^ n) prob ≤ C0 + (ofNat (6 * A + 1)) ^ A + 1`! -/
private theorem l2Discrepancy_superpoly_of_low_v3 {n A : Nat} {prob : Nat → EReal} {C0 : EReal}
    (hn : 1 ≤ n) (hC0 : 0 < C0)
    (hp_nn : ∀ i, i < 3 ^ n → 0 ≤ prob i)
    (hp_sum1 : sumRangeR (3 ^ n) prob = 1)
    (hlow : ∀ h, 1 ≤ h → v3 h ≤ n / 2 → (ofNat n) ^ A * normSq (dft (3 ^ n) prob h) ≤ C0) :
    (ofNat n) ^ A * l2Discrepancy (3 ^ n) prob ≤ C0 + (ofNat (6 * A + 1)) ^ A + 1 := by
  have hM2 : 2 ≤ 3 ^ n := by have := Nat.pow_le_pow_right (by decide : 1 ≤ 3) hn; omega
  have hsob := discrete_sobolev_l2_discrepancy hM2 hp_sum1
  have hdft_le1 : ∀ h, normSq (dft (3 ^ n) prob h) ≤ 1 := fun h => by
    unfold dft
    have hcs := normSq_sumRangeC_scale_le (3 ^ n) prob (fun s => eChar (3 ^ n) (h * s)) hp_nn
    rw [hp_sum1, EReal.one_mul] at hcs
    have h1 : sumRangeR (3 ^ n) (fun s => prob s * normSq (eChar (3 ^ n) (h * s))) = 1 := by
      rw [sumRangeR_congr (fun s _ => by rw [eChar_normSq, EReal.mul_one]), hp_sum1]
    rwa [h1] at hcs
  let f : Nat → EReal := fun h => if h = 0 then 0 else normSq (dft (3 ^ n) prob h) / (ofNat h * ofNat h)
  by_cases hn1 : n = 1
  · subst hn1
    have hsum1 : ((1 : EReal) / 2) * sumRangeR (3 ^ 1 / 2 + 1) f ≤ 1 := by
      have h1 : sumRangeR 2 f ≤ sumRangeR 2 (fun h => if h = 0 then (0 : EReal) else 1 / (ofNat h * ofNat h)) := by
        apply sumRangeR_le; intro h _
        dsimp only [f]; split
        · exact le_refl 0
        · exact div_le_div_of_nonneg_right (hdft_le1 h) (mul_nonneg (ofNat_nonneg h) (ofNat_nonneg h))
      have h2 := le_trans h1 (sumRangeR_inv_sq_le_two_stf 2)
      have hm := mul_le_mul_of_nonneg_left h2 half_nonneg_spf
      have h2p : (0 : EReal) < 2 := ofNat_pos (by decide : 0 < 2)
      have hc : ((1 : EReal) / 2) * 2 = 1 := by
        rw [div_eq_mul_inv, EReal.one_mul, EReal.mul_comm, mul_inv_cancel (ne_of_lt h2p).symm]
      rwa [hc] at hm
    have h1A : (ofNat 1 : EReal) ^ A = 1 := by rw [ofNat_one, one_pow_spf]
    rw [h1A, EReal.one_mul]
    have hnn2 : 0 ≤ (ofNat (6 * A + 1)) ^ A := pow_nonneg_spf (ofNat_nonneg _) A
    have hstep := le_trans hsob hsum1
    grind
  · have hn2 : 2 ≤ n := by omega
    let m := n / 2
    have hm1 : 1 ≤ m := by dsimp only [m]; omega
    have h3m_ge2 : 2 ≤ 3 ^ m := by have := Nat.pow_le_pow_right (by decide : 1 ≤ 3) hm1; omega
    have h3m_le : 3 ^ m ≤ 3 ^ n / 2 + 1 := by
      have h1 : 3 ^ (m + 1) ≤ 3 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 3) (by dsimp only [m]; omega)
      rw [Nat.pow_succ] at h1; omega
    have hsplit : sumRangeR (3 ^ n / 2 + 1) f =
        sumRangeR (3 ^ m) f + sumRangeR (3 ^ n / 2 + 1 - 3 ^ m) (fun i => f (3 ^ m + i)) := by
      have hsp : 3 ^ n / 2 + 1 = 3 ^ m + (3 ^ n / 2 + 1 - 3 ^ m) := by omega
      conv => lhs; arg 1; rw [hsp]
      exact sumRangeR_append_spf _ _ f
    have hlo : (ofNat n) ^ A * (((1 : EReal) / 2) * sumRangeR (3 ^ m) f) ≤ C0 := by
      have h1 : (ofNat n) ^ A * sumRangeR (3 ^ m) f ≤
          sumRangeR (3 ^ m) (fun h => C0 * (if h = 0 then (0 : EReal) else 1 / (ofNat h * ofNat h))) := by
        rw [← sumRangeR_mul_left]
        apply sumRangeR_le; intro h hh
        dsimp only [f]
        by_cases hh0 : h = 0
        · subst hh0; simp only [↓reduceIte, EReal.mul_zero]; exact le_refl 0
        · simp only [hh0, ↓reduceIte]
          have hv_lt : v3 h < m := by
            obtain ⟨hfact, _⟩ := mul_pow3_v3_free3 (by omega : 1 ≤ h)
            have hfree_pos : 1 ≤ free3 h := by
              by_cases h0 : free3 h = 0
              · rw [h0, Nat.mul_zero] at hfact; omega
              · omega
            have h3v_le : 3 ^ v3 h ≤ h := by
              conv => rhs; rw [← hfact]
              exact Nat.le_mul_of_pos_right _ hfree_pos
            have h3v_lt : 3 ^ v3 h < 3 ^ m := Nat.lt_of_le_of_lt h3v_le hh
            by_cases hge : m ≤ v3 h
            · have := Nat.pow_le_pow_right (by decide : 1 ≤ 3) hge; omega
            · omega
          have hns_bd := hlow h (by omega) (by dsimp only [m] at hv_lt; omega)
          have hm := mul_le_mul_of_nonneg_right hns_bd (inv_nonneg (mul_nonneg (ofNat_nonneg h) (ofNat_nonneg h)))
          simp only [div_eq_mul_inv]; grind
      rw [sumRangeR_mul_left] at h1
      have h2 := le_trans h1 (mul_le_mul_of_nonneg_left (sumRangeR_inv_sq_le_two_stf (3 ^ m)) (le_of_lt hC0))
      have hm := mul_le_mul_of_nonneg_left h2 half_nonneg_spf
      have h2p : (0 : EReal) < 2 := ofNat_pos (by decide : 0 < 2)
      have hc : ((1 : EReal) / 2) * 2 = 1 := by
        rw [div_eq_mul_inv, EReal.one_mul, EReal.mul_comm, mul_inv_cancel (ne_of_lt h2p).symm]
      grind
    have hhi : (ofNat n) ^ A * (((1 : EReal) / 2) * sumRangeR (3 ^ n / 2 + 1 - 3 ^ m) (fun i => f (3 ^ m + i))) ≤
        (ofNat (6 * A + 1)) ^ A := by
      have htail1 : sumRangeR (3 ^ n / 2 + 1 - 3 ^ m) (fun i => f (3 ^ m + i)) ≤ 1 / ofNat (3 ^ m - 1) := by
        refine le_trans (sumRangeR_le fun i _ => ?_) (sumRangeR_inv_sq_tail_stf h3m_ge2 _)
        dsimp only [f]
        simp only [show 3 ^ m + i ≠ 0 by omega, ↓reduceIte]
        exact div_le_div_of_nonneg_right (hdft_le1 (3 ^ m + i)) (mul_nonneg (ofNat_nonneg _) (ofNat_nonneg _))
      have hhalf_tail : ((1 : EReal) / 2) * sumRangeR (3 ^ n / 2 + 1 - 3 ^ m) (fun i => f (3 ^ m + i)) ≤ 1 / ofNat (3 ^ m) := by
        refine le_trans (mul_le_mul_of_nonneg_left htail1 half_nonneg_spf) ?_
        have h2p : (0 : EReal) < 2 := ofNat_pos (by decide : 0 < 2)
        have hp1 : (0 : EReal) < ofNat (3 ^ m - 1) := ofNat_pos (by omega)
        have hp2 : (0 : EReal) < ofNat (3 ^ m) := ofNat_pos (by omega)
        have hden : ofNat (3 ^ m) ≤ 2 * ofNat (3 ^ m - 1) := by
          have h2e : (2 : EReal) = ofNat 2 := rfl; rw [h2e, ← ofNat_mul]; exact ofNat_le_iff.mpr (by omega)
        have hm := mul_le_mul_of_nonneg_right hden
          (mul_nonneg (mul_nonneg (le_of_lt (inv_pos h2p)) (le_of_lt (inv_pos hp1))) (le_of_lt (inv_pos hp2)))
        have hc1 := mul_inv_cancel (ne_of_lt h2p).symm
        have hc2 := mul_inv_cancel (ne_of_lt hp1).symm
        have hc3 := mul_inv_cancel (ne_of_lt hp2).symm
        simp only [div_eq_mul_inv]; grind
      refine le_trans (mul_le_mul_of_nonneg_left hhalf_tail (pow_nonneg_spf (ofNat_nonneg n) A)) ?_
      have hpoly := poly_le_const_mul_pow3_half_stf A hn2
      have hp3m : (0 : EReal) < ofNat (3 ^ m) := ofNat_pos (by omega)
      have hm := mul_le_mul_of_nonneg_right hpoly (le_of_lt (inv_pos hp3m))
      have hc := mul_inv_cancel (ne_of_lt hp3m).symm
      rw [div_eq_mul_inv]; grind
    have hmain := mul_le_mul_of_nonneg_left (by rw [hsplit] at hsob; exact hsob) (pow_nonneg_spf (ofNat_nonneg n) A)
    have hsum := EReal.add_le_add hlo hhi
    grind

/-- Generic cube-root extraction from `l2Discrepancy` to interval discrepancy. -/
private theorem interval_discrepancy_of_l2_stf {n A α β : Nat} {prob : Nat → EReal} {C3 : EReal}
    (hn : 1 ≤ n) (hαβ : α ≤ β) (hβ : β ≤ 3 ^ n)
    (hp_nn : ∀ i, i < 3 ^ n → 0 ≤ prob i) (hp_sum1 : sumRangeR (3 ^ n) prob = 1)
    (hC3_pos : 0 < C3)
    (hL2 : (ofNat n) ^ (3 * A) * l2Discrepancy (3 ^ n) prob ≤ C3) :
    (ofNat n) ^ A * ((sumRangeR β prob - sumRangeR α prob) - ofNat (β - α) / ofNat (3 ^ n)).abs ≤
      ofNat 64 * C3 + 1 := by
  let C : EReal := ofNat 64 * C3 + 1
  have hC_ge1 : (1 : EReal) ≤ C := by
    have hnn : 0 ≤ ofNat 64 * C3 := mul_nonneg (ofNat_nonneg 64) (le_of_lt hC3_pos)
    dsimp only [C]; grind
  have hM2 : 2 ≤ 3 ^ n := by have := Nat.pow_le_pow_right (by decide : 1 ≤ 3) hn; omega
  let Δ := ((sumRangeR β prob - sumRangeR α prob) - ofNat (β - α) / ofNat (3 ^ n)).abs
  have h3 := interval_discrepancy_pow3_le_l2 hM2 hp_nn hp_sum1 hαβ hβ
  have hcubed : ((ofNat n) ^ A * Δ) ^ 3 ≤ C ^ 3 := by
    rw [mul_pow_spf, ← pow_mul_spf, Nat.mul_comm A 3]
    have hm1 := mul_le_mul_of_nonneg_left h3 (pow_nonneg_spf (ofNat_nonneg n) (3 * A))
    have hm2 := mul_le_mul_of_nonneg_left hL2 (ofNat_nonneg 64)
    have h64e : (64 : EReal) = ofNat 64 := rfl
    have hleC : (ofNat n) ^ (3 * A) * Δ ^ 3 ≤ C := by rw [h64e] at hm1; dsimp only [C]; grind
    have hC_le_C3 : C ≤ C ^ 3 := by
      change C ≤ ((1 * C) * C) * C; rw [EReal.one_mul]
      have hC2 : C ≤ C * C := by
        have hm := mul_le_mul_of_nonneg_left hC_ge1 (le_trans (le_of_lt zero_lt_one) hC_ge1)
        rwa [EReal.mul_one] at hm
      have hC3' : C * C ≤ (C * C) * C := by
        have hm := mul_le_mul_of_nonneg_left hC_ge1 (sq_nonneg C)
        rwa [EReal.mul_one] at hm
      exact le_trans hC2 hC3'
    exact le_trans hleC hC_le_C3
  rcases le_total ((ofNat n) ^ A * Δ) C with hle | hgt
  · exact hle
  · by_cases heq : (ofNat n) ^ A * Δ = C
    · rw [heq]; exact le_refl C
    · exfalso
      have hstrict : C < (ofNat n) ^ A * Δ := ⟨hgt, fun h => heq h.symm⟩
      have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC_ge1
      have hsq : C * C < ((ofNat n) ^ A * Δ) * ((ofNat n) ^ A * Δ) :=
        lt_of_lt_of_le (mul_lt_mul_of_pos_left hstrict hC_pos)
          (mul_le_mul_of_nonneg_right hgt (le_trans (le_of_lt hC_pos) hgt))
      have hcub : C ^ 3 < ((ofNat n) ^ A * Δ) ^ 3 := by
        change ((1 * C) * C) * C < ((1 * ((ofNat n) ^ A * Δ)) * ((ofNat n) ^ A * Δ)) * ((ofNat n) ^ A * Δ)
        rw [EReal.one_mul, EReal.one_mul]
        exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hsq hC_pos)
          (mul_le_mul_of_nonneg_left hgt (sq_nonneg _))
      exact (lt_iff_le_not_ge.mp hcub).2 hcubed


/-! ### Part 5: Headline Unconditional FULL-`3^n`-Scale Fixed-Shift & Deterministic Joint Orbit Theorems -/

private theorem sumRangeR_ofNat_stf (N : Nat) (f : Nat → Nat) :
    sumRangeR N (fun k => ofNat (f k)) = ofNat (sumRange N f) := by
  induction N with
  | zero => rfl
  | succ k ih => rw [sumRangeR_succ, ih]; simp only [sumRange]; rw [ofNat_add]

private theorem sumRangeC_mul_decomp_stf (A B : Nat) (f : Nat → EComplex) :
    sumRangeC (A * B) f = sumRangeC B (fun s0 => sumRangeC A (fun j => f (s0 + j * B))) := by
  induction A with
  | zero =>
    rw [Nat.zero_mul, sumRangeC_zero]
    symm
    apply EComplex.ext
    · rw [sumRangeC_re]
      have hcon : sumRangeR B (fun s0 => (sumRangeC 0 (fun j => f (s0 + j * B))).re) = sumRangeR B (fun _ => 0) :=
        sumRangeR_congr fun _ _ => rfl
      rw [hcon, sumRangeR_zero_fn]; rfl
    · rw [sumRangeC_im]
      have hcon : sumRangeR B (fun s0 => (sumRangeC 0 (fun j => f (s0 + j * B))).im) = sumRangeR B (fun _ => 0) :=
        sumRangeR_congr fun _ _ => rfl
      rw [hcon, sumRangeR_zero_fn]; rfl
  | succ A ih =>
    rw [Nat.succ_mul, sumRangeC_append, ih]
    have hstep : sumRangeC B (fun s0 => sumRangeC (A + 1) (fun j => f (s0 + j * B))) =
        sumRangeC B (fun s0 => sumRangeC A (fun j => f (s0 + j * B))) +
        sumRangeC B (fun s0 => f (s0 + A * B)) := by
      rw [← sumRangeC_add]
      exact sumRangeC_congr fun s0 _ => sumRangeC_succ A _
    rw [hstep]; congr 1
    exact sumRangeC_congr fun s0 _ => by rw [Nat.add_comm]

/-- **Exact Fixed-Shift Archimedean Valuation Projection Identity (`fixedShiftFourier_mul_pow3`)**:
    For EVERY `m, d, r, η : Nat` with `1 ≤ d`:
      `fixedShiftFourier (m + d) r (3 ^ d * η) =
        ∑_{k < r + 1 - d} C(r - k - 1, d - 1) * fixedShiftFourier m k η`! -/
theorem fixedShiftFourier_mul_pow3 (m d r η : Nat) (hd : 1 ≤ d) :
    fixedShiftFourier (m + d) r (3 ^ d * η) =
      sumRangeC (r + 1 - d) (fun k =>
        scale (ofNat (binomNat (r - k - 1) (d - 1))) (fixedShiftFourier m k η)) := by
  unfold fixedShiftFourier dft
  have h3pow : 3 ^ (m + d) = 3 ^ d * 3 ^ m := by rw [Nat.add_comm m d, Nat.pow_add]
  have h3pos : 0 < 3 ^ (m + d) := pow3_pos_spf (m + d)
  have hechar_eq : ∀ s0 j : Nat,
      eChar (3 ^ (m + d)) (3 ^ d * η * (s0 + j * 3 ^ m)) = eChar (3 ^ m) (η * s0) := by
    intro s0 j
    have hlin : 3 ^ d * η * (s0 + j * 3 ^ m) = 3 ^ d * (η * s0) + 3 ^ (m + d) * (η * j) := by
      rw [h3pow]; grind
    rw [hlin, ← eChar_mod h3pos, Nat.add_mul_mod_self_left, eChar_mod h3pos]
    unfold eChar; congr 1
    have h3dp : (0 : EReal) < ofNat (3 ^ d) := ofNat_pos (pow3_pos_spf d)
    have h3dc := mul_inv_cancel (ne_of_lt h3dp).symm
    rw [h3pow, ofNat_mul (3 ^ d) (η * s0), ofNat_mul (3 ^ d) (3 ^ m),
        div_eq_mul_inv, div_eq_mul_inv, inv_mul_rev]
    grind
  have hLHS : sumRangeC (3 ^ (m + d)) (fun s => scale (ofNat (fixedShiftCount (m + d) r s))
        (eChar (3 ^ (m + d)) (3 ^ d * η * s))) =
      sumRangeC (3 ^ m) (fun s0 =>
        scale (ofNat (sumRange (r + 1 - d) (fun k => binomNat (r - k - 1) (d - 1) * fixedShiftCount m k s0)))
          (eChar (3 ^ m) (η * s0))) := by
    conv => lhs; arg 1; rw [h3pow]
    rw [sumRangeC_mul_decomp_stf (3 ^ d) (3 ^ m)]
    apply sumRangeC_congr; intro s0 hs0
    rw [← sumRange_fixedShiftCount_marginal m d hd r s0 hs0]
    apply EComplex.ext
    · rw [sumRangeC_re, scale_re, ← sumRangeR_ofNat_stf, ← sumRangeR_mul_right_spf]
      exact sumRangeR_congr fun j _ => by rw [hechar_eq s0 j]; rfl
    · rw [sumRangeC_im, scale_im, ← sumRangeR_ofNat_stf, ← sumRangeR_mul_right_spf]
      exact sumRangeR_congr fun j _ => by rw [hechar_eq s0 j]; rfl
  rw [hLHS]
  apply EComplex.ext
  · rw [sumRangeC_re, sumRangeC_re]
    have h1 : sumRangeR (3 ^ m) (fun s0 =>
          (scale (ofNat (sumRange (r + 1 - d) (fun k => binomNat (r - k - 1) (d - 1) * fixedShiftCount m k s0)))
            (eChar (3 ^ m) (η * s0))).re) =
        sumRangeR (3 ^ m) (fun s0 =>
          sumRangeR (r + 1 - d) (fun k =>
            ofNat (binomNat (r - k - 1) (d - 1)) * (ofNat (fixedShiftCount m k s0) * (eChar (3 ^ m) (η * s0)).re))) := by
      apply sumRangeR_congr; intro s0 _
      simp only [scale_re]
      rw [← sumRangeR_ofNat_stf, ← sumRangeR_mul_right_spf]
      apply sumRangeR_congr; intro k _
      rw [ofNat_mul]; grind
    rw [h1, sumRangeR_swap_spf]
    apply sumRangeR_congr; intro k _
    simp only [scale_re, sumRangeC_re, ← sumRangeR_mul_left]
  · rw [sumRangeC_im, sumRangeC_im]
    have h1 : sumRangeR (3 ^ m) (fun s0 =>
          (scale (ofNat (sumRange (r + 1 - d) (fun k => binomNat (r - k - 1) (d - 1) * fixedShiftCount m k s0)))
            (eChar (3 ^ m) (η * s0))).im) =
        sumRangeR (3 ^ m) (fun s0 =>
          sumRangeR (r + 1 - d) (fun k =>
            ofNat (binomNat (r - k - 1) (d - 1)) * (ofNat (fixedShiftCount m k s0) * (eChar (3 ^ m) (η * s0)).im))) := by
      apply sumRangeR_congr; intro s0 _
      simp only [scale_im]
      rw [← sumRangeR_ofNat_stf, ← sumRangeR_mul_right_spf]
      apply sumRangeR_congr; intro k _
      rw [ofNat_mul]; grind
    rw [h1, sumRangeR_swap_spf]
    apply sumRangeR_congr; intro k _
    simp only [scale_im, sumRangeC_im, ← sumRangeR_mul_left]

/-- **Exact Full-`3^n`-Scale Archimedean Fixed-Shift Bridge (`normSq_fixedShiftProbFourier_archimedean_le_of_Mtilt`)**:
    For ANY `a < b`, ANY `n ≤ r`, ANY `1 ≤ ξ` with `v3 ξ + 2 ≤ n`, and ANY `B ≥ 0`:
    if `∀ R η, η % 3 ≠ 0 → M_tilt (ofNat a / ofNat b) ((n - v3 ξ) / 2) R η ≤ B`, then
      `(negBinProb a b n r)^2 * normSq (fixedShiftProbFourier n r ξ) ≤ B^2`!
    Eliminates ALL microcanonical-to-canonical `L¹` ensemble error at FULL `3^n` resolution! -/
theorem normSq_fixedShiftProbFourier_archimedean_le_of_Mtilt {a b n r ξ : Nat} {B : EReal}
    (hab : a < b) (hnr : n ≤ r) (hξ : 1 ≤ ξ) (hm2 : v3 ξ + 2 ≤ n) (hB : 0 ≤ B)
    (hM : ∀ R η, η % 3 ≠ 0 → M_tilt (ofNat a / ofNat b) ((n - v3 ξ) / 2) R η ≤ B) :
    (negBinProb a b n r * negBinProb a b n r) * normSq (fixedShiftProbFourier n r ξ) ≤ B * B := by
  let d := v3 ξ
  let m := n - d
  let η := free3 ξ
  obtain ⟨hfact, hη3⟩ := mul_pow3_v3_free3 hξ
  by_cases hd0 : d = 0
  · have hmn : m = n := by dsimp only [m]; omega
    have hηξ : η = ξ := by
      have h1 : 3 ^ 0 * η = ξ := by dsimp only [d, η] at *; rwa [hd0] at hfact
      simpa using h1
    have hξ3 : ξ % 3 ≠ 0 := by rwa [← hηξ]
    have hM' : ∀ R η', η' % 3 ≠ 0 → M_tilt (ofNat a / ofNat b) (n / 2) R η' ≤ B := by
      have : n - v3 ξ = n := hmn
      rwa [this] at hM
    exact normSq_fixedShiftProbFourier_le_of_Mtilt hab (by omega) hnr hξ3 hB hM'
  · have hd1 : 1 ≤ d := by omega
    have hmd : m + d = n := by dsimp only [m]; omega
    let t : EReal := ofNat a / ofNat b
    let p : EReal := ofNat (b - a) / ofNat b
    have hb_pos : (0 : EReal) < ofNat b := ofNat_pos (by omega)
    have ht_nn : 0 ≤ t := div_nonneg (ofNat_nonneg _) (ofNat_nonneg _)
    have hp_nn : 0 ≤ p := div_nonneg (ofNat_nonneg _) (ofNat_nonneg _)
    have hnb_mul : ∀ k1 r1 : Nat, 1 ≤ k1 → k1 ≤ r1 →
        negBinProb a b k1 r1 * inv (ofNat (binomNat (r1 - 1) (k1 - 1))) = p ^ k1 * t ^ (r1 - k1) := by
      intro k1 r1 hk1 hkr1
      unfold negBinProb
      have hc : k1 ≤ r1 ∧ 1 ≤ k1 := ⟨hkr1, hk1⟩
      simp only [hc, and_self, ↓reduceIte]
      have hpos : (0 : EReal) < ofNat (binomNat (r1 - 1) (k1 - 1)) := ofNat_pos (binomNat_pos_of_le (by omega))
      have hcan := mul_inv_cancel (ne_of_lt hpos).symm
      dsimp only [p, t]; grind
    have hscale_eq : ∀ k1 r1 ζ : Nat, 1 ≤ k1 → k1 ≤ r1 →
        (negBinProb a b k1 r1 * negBinProb a b k1 r1) * normSq (fixedShiftProbFourier k1 r1 ζ) =
          (p ^ k1 * t ^ (r1 - k1)) * (p ^ k1 * t ^ (r1 - k1)) * normSq (fixedShiftFourier k1 r1 ζ) := by
      intro k1 r1 ζ hk1 hkr1
      rw [fixedShiftProbFourier_eq_scale, normSq_scale]
      have hre : (negBinProb a b k1 r1 * negBinProb a b k1 r1) *
            (inv (ofNat (binomNat (r1 - 1) (k1 - 1))) * inv (ofNat (binomNat (r1 - 1) (k1 - 1)))) =
          (negBinProb a b k1 r1 * inv (ofNat (binomNat (r1 - 1) (k1 - 1)))) *
          (negBinProb a b k1 r1 * inv (ofNat (binomNat (r1 - 1) (k1 - 1)))) := by grind
      rw [← EReal.mul_assoc, hre, hnb_mul k1 r1 hk1 hkr1]
    rw [hscale_eq n r ξ (by omega) hnr]
    have hproj : fixedShiftFourier n r ξ =
        sumRangeC (r + 1 - d) (fun k =>
          scale (ofNat (binomNat (r - k - 1) (d - 1))) (fixedShiftFourier m k η)) := by
      have h1 : fixedShiftFourier n r ξ = fixedShiftFourier (m + d) r (3 ^ d * η) := by
        rw [hmd, hfact]
      rw [h1]; exact fixedShiftFourier_mul_pow3 m d r η hd1
    rw [hproj, ← normSq_scale]
    have hpush : scale (p ^ n * t ^ (r - n))
          (sumRangeC (r + 1 - d) (fun k => scale (ofNat (binomNat (r - k - 1) (d - 1))) (fixedShiftFourier m k η))) =
        sumRangeC (r + 1 - d) (fun k =>
          scale (p ^ n * t ^ (r - n) * ofNat (binomNat (r - k - 1) (d - 1))) (fixedShiftFourier m k η)) := by
      apply EComplex.ext
      · rw [scale_re, sumRangeC_re, sumRangeC_re, ← sumRangeR_mul_left]
        apply sumRangeR_congr; intro k _; simp only [scale_re]; grind
      · rw [scale_im, sumRangeC_im, sumRangeC_im, ← sumRangeR_mul_left]
        apply sumRangeR_congr; intro k _; simp only [scale_im]; grind
    rw [hpush]
    let b_fn : Nat → EReal := fun k => if m ≤ k then negBinProb a b d (r - k) * B else 0
    have hb_nn : ∀ k, k < r + 1 - d → 0 ≤ b_fn k := fun k _ => by
      dsimp only [b_fn]; split
      · exact mul_nonneg (negBinProb_nonneg _ _ _ _) hB
      · exact le_refl 0
    have htri := normSq_sumRangeC_le_sq (N := r + 1 - d)
      (z := fun k => scale (p ^ n * t ^ (r - n) * ofNat (binomNat (r - k - 1) (d - 1))) (fixedShiftFourier m k η))
      (b := b_fn) hb_nn (fun k hk => by
        dsimp only [b_fn]
        by_cases hmk : m ≤ k
        · simp only [hmk, ↓reduceIte]
          have hcoef : p ^ n * t ^ (r - n) * ofNat (binomNat (r - k - 1) (d - 1)) =
              negBinProb a b d (r - k) * (p ^ m * t ^ (k - m)) := by
            unfold negBinProb
            have hc : d ≤ r - k ∧ 1 ≤ d := ⟨by omega, hd1⟩
            simp only [hc, and_self, ↓reduceIte]
            have hp_sp : p ^ n = p ^ d * p ^ m := by rw [← pow_add_spf, show d + m = n by omega]
            have ht_sp : t ^ (r - n) = t ^ (r - k - d) * t ^ (k - m) := by
              rw [← pow_add_spf]; congr 1; omega
            rw [hp_sp, ht_sp]; dsimp only [p, t]; grind
          rw [hcoef, normSq_scale]
          have hmk_bd := normSq_fixedShiftProbFourier_le_of_Mtilt hab (n := m) (r := k) (ξ := η)
            (by dsimp only [m]; omega) hmk hη3 hB hM
          rw [hscale_eq m k η (by dsimp only [m]; omega) hmk] at hmk_bd
          have hre : (negBinProb a b d (r - k) * (p ^ m * t ^ (k - m))) *
                (negBinProb a b d (r - k) * (p ^ m * t ^ (k - m))) * normSq (fixedShiftFourier m k η) =
              (negBinProb a b d (r - k) * negBinProb a b d (r - k)) *
                ((p ^ m * t ^ (k - m)) * (p ^ m * t ^ (k - m)) * normSq (fixedShiftFourier m k η)) := by grind
          rw [hre]
          have hm := mul_le_mul_of_nonneg_left hmk_bd (mul_nonneg (negBinProb_nonneg a b d (r - k)) (negBinProb_nonneg a b d (r - k)))
          grind
        · simp only [hmk, ↓reduceIte, EReal.mul_zero]
          have hzero : fixedShiftFourier m k η = 0 := by
            unfold fixedShiftFourier dft
            apply EComplex.ext
            · rw [sumRangeC_re]
              have hcon : sumRangeR (3 ^ m) (fun s => (scale (ofNat (fixedShiftCount m k s)) (eChar (3 ^ m) (η * s))).re) =
                  sumRangeR (3 ^ m) (fun _ => 0) :=
                sumRangeR_congr fun s _ => by
                  simp only [scale_re, fixedShiftCount_zero_of_lt (by omega : k < m) s, ofNat_zero, EReal.zero_mul]
              rw [hcon, sumRangeR_zero_fn]; rfl
            · rw [sumRangeC_im]
              have hcon : sumRangeR (3 ^ m) (fun s => (scale (ofNat (fixedShiftCount m k s)) (eChar (3 ^ m) (η * s))).im) =
                  sumRangeR (3 ^ m) (fun _ => 0) :=
                sumRangeR_congr fun s _ => by
                  simp only [scale_im, fixedShiftCount_zero_of_lt (by omega : k < m) s, ofNat_zero, EReal.zero_mul]
              rw [hcon, sumRangeR_zero_fn]; rfl
          rw [hzero, normSq_scale]
          have hzns : normSq (0 : EComplex) = 0 := by unfold normSq; change 0 * 0 + 0 * 0 = 0; grind
          rw [hzns, EReal.mul_zero]; exact le_refl 0)
    refine le_trans htri ?_
    have hsum_le : sumRangeR (r + 1 - d) b_fn ≤ B := by
      have h1 : sumRangeR (r + 1 - d) b_fn ≤ sumRangeR (r + 1 - d) (fun k => negBinProb a b d (r - k)) * B := by
        rw [← sumRangeR_mul_right_spf]
        apply sumRangeR_le; intro k _
        dsimp only [b_fn]; split
        · exact le_refl _
        · exact mul_nonneg (negBinProb_nonneg _ _ _ _) hB
      have hnb_sum1 : sumRangeR (r + 1 - d) (fun k => negBinProb a b d (r - k)) ≤ 1 := by
        let N := r + 1 - d
        have hbij : sumRangeR N (fun k => negBinProb a b d (r - k)) =
            sumRangeR N (fun j => negBinProb a b d (d + j)) := by
          have h := SyracuseEntropy.sumRangeR_bij N (fun k => r - d - k) (fun j => r - d - j)
            (fun j => negBinProb a b d (d + j))
            (fun k hk => by dsimp only [N] at hk; omega)
            (fun j hj => by dsimp only [N] at hj; omega)
            (fun k hk => by dsimp only [N] at hk; omega)
            (fun j hj => by dsimp only [N] at hj; omega)
          rw [← h]
          apply sumRangeR_congr; intro k hk
          congr 1; dsimp only [N] at hk; omega
        rw [hbij]
        have htot := negBinProb_add_binom_tail_eq_one hab hd1 r
        have hsp : r + 1 = d + N := by dsimp only [N]; omega
        rw [hsp, sumRangeR_append_spf] at htot
        have hnn1 : 0 ≤ sumRangeR d (negBinProb a b d) := sumRangeR_nonneg fun _ _ => negBinProb_nonneg _ _ _ _
        have hnn2 : 0 ≤ sumRangeR d (binomProb a b r) := sumRangeR_nonneg fun _ _ => binomProb_nonneg _ _ _ _
        grind
      have hm := mul_le_mul_of_nonneg_right hnb_sum1 hB
      rw [EReal.one_mul] at hm
      exact le_trans h1 hm
    exact mul_le_mul hsum_le hsum_le (sumRangeR_nonneg hb_nn) hB

/-- Uniform saddle-point `(K, P, Q)`-band certificate across `P_c * n ≤ Q_c * r ∧ r ≤ K_0 * n`. -/
private theorem band_saddle_Mtilt_bound {P_c Q_c K_0 : Nat}
    (hQc : 1 ≤ Q_c) (hQP : Q_c < P_c) (h32c : 3 ^ Q_c < 2 ^ P_c) (hK0 : 2 ≤ K_0) :
    ∃ K P Q : Nat, 2 ≤ K ∧ 1 ≤ P ∧ P < Q ∧ 3 ^ P < 2 ^ Q ∧
      ∀ n r : Nat, 2 ≤ n → P_c * n ≤ Q_c * r → r ≤ K_0 * n →
        n < r ∧
        ∀ q R η : Nat, 1 ≤ q → η % 3 ≠ 0 →
          M_tilt (ofNat (r - n) / ofNat (r - 1)) q R η ≤ F_tilt K P Q q := by
  let a0 := P_c - Q_c
  have ha0 : 1 ≤ a0 := by dsimp only [a0]; omega
  have ha0b : a0 < P_c := by dsimp only [a0]; omega
  have h32' : 3 ^ (P_c - a0) < 2 ^ P_c := by
    have : P_c - a0 = Q_c := by dsimp only [a0]; omega
    rwa [this]
  obtain ⟨P, Q, hP, hPQ, h32PQ, hp_gap⟩ := exists_strict_gap_of_pow3_lt_pow2 ha0 ha0b h32'
  have hPc_a0 : P_c - a0 = Q_c := by dsimp only [a0]; omega
  rw [hPc_a0] at hp_gap
  let K := max (2 * K_0) P_c
  have hK : 2 ≤ K := by dsimp only [K]; omega
  refine ⟨K, P, Q, hK, hP, hPQ, h32PQ, fun n r hn hlo hhi => ?_⟩
  have hnr : n < r := by
    have h1 : Q_c * n < P_c * n := Nat.mul_lt_mul_of_pos_right hQP (by omega)
    have h2 : Q_c * n < Q_c * r := Nat.lt_of_lt_of_le h1 hlo
    exact Nat.lt_of_mul_lt_mul_left h2
  refine ⟨hnr, ?_⟩
  let t : EReal := ofNat (r - n) / ofNat (r - 1)
  have hr1_pos : (0 : EReal) < ofNat (r - 1) := ofNat_pos (by omega)
  have h1mt : 1 - t = ofNat (n - 1) / ofNat (r - 1) := by
    dsimp only [t]
    have hadd : ofNat (n - 1) + ofNat (r - n) = ofNat (r - 1) := by rw [← ofNat_add]; congr 1; omega
    have hc := mul_inv_cancel (ne_of_lt hr1_pos).symm
    simp only [div_eq_mul_inv]; grind
  have ht_lo : 1 / ofNat K ≤ t := by
    dsimp only [t]
    have hKpos : (0 : EReal) < ofNat K := ofNat_pos (by omega)
    have hnat : r - 1 ≤ K * (r - n) := by
      have h1 : (P_c - Q_c) * r ≤ P_c * (r - n) := by
        have hL : (P_c - Q_c) * r + Q_c * r = P_c * r := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        have hR : P_c * (r - n) + P_c * n = P_c * r := by rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
        omega
      have h2 : r - 1 ≤ (P_c - Q_c) * r := by
        have : 1 * r ≤ (P_c - Q_c) * r := Nat.mul_le_mul_right r (by omega)
        omega
      have h3 : P_c * (r - n) ≤ K * (r - n) := Nat.mul_le_mul_right _ (by dsimp only [K]; omega)
      omega
    have hR : ofNat (r - 1) ≤ ofNat K * ofNat (r - n) := by rw [← ofNat_mul]; exact ofNat_le_iff.mpr hnat
    have hm := mul_le_mul_of_nonneg_right hR (mul_nonneg (le_of_lt (inv_pos hKpos)) (le_of_lt (inv_pos hr1_pos)))
    have hc1 := mul_inv_cancel (ne_of_lt hKpos).symm
    have hc2 := mul_inv_cancel (ne_of_lt hr1_pos).symm
    simp only [div_eq_mul_inv]; grind
  have hp_lo : 1 / ofNat K ≤ 1 - t := by
    rw [h1mt]
    have hKpos : (0 : EReal) < ofNat K := ofNat_pos (by omega)
    have hnat : r - 1 ≤ K * (n - 1) := by
      have h1 : n ≤ 2 * (n - 1) := by omega
      have h2 : K_0 * n ≤ K_0 * (2 * (n - 1)) := Nat.mul_le_mul_left K_0 h1
      have h3 : K_0 * (2 * (n - 1)) = (2 * K_0) * (n - 1) := by ac_rfl
      have h4 : (2 * K_0) * (n - 1) ≤ K * (n - 1) := Nat.mul_le_mul_right _ (by dsimp only [K]; omega)
      omega
    have hR : ofNat (r - 1) ≤ ofNat K * ofNat (n - 1) := by rw [← ofNat_mul]; exact ofNat_le_iff.mpr hnat
    have hm := mul_le_mul_of_nonneg_right hR (mul_nonneg (le_of_lt (inv_pos hKpos)) (le_of_lt (inv_pos hr1_pos)))
    have hc1 := mul_inv_cancel (ne_of_lt hKpos).symm
    have hc2 := mul_inv_cancel (ne_of_lt hr1_pos).symm
    simp only [div_eq_mul_inv]; grind
  have hp_hi : 1 - t ≤ ofNat (P - 1) / ofNat Q := by
    rw [h1mt]
    refine le_trans ?_ hp_gap
    have hPcp : (0 : EReal) < ofNat P_c := ofNat_pos (by omega)
    have hnat : (n - 1) * P_c ≤ Q_c * (r - 1) := by
      have h1 : (n - 1) * P_c + P_c = P_c * n := by
        conv => rhs; rw [show n = (n - 1) + 1 by omega, Nat.mul_add, Nat.mul_one]
        rw [Nat.mul_comm (n - 1) P_c]
      have h2 : Q_c * (r - 1) + Q_c = Q_c * r := by
        conv => rhs; rw [show r = (r - 1) + 1 by omega, Nat.mul_add, Nat.mul_one]
      omega
    have hR : ofNat (n - 1) * ofNat P_c ≤ ofNat Q_c * ofNat (r - 1) := by
      rw [← ofNat_mul, ← ofNat_mul]; exact ofNat_le_iff.mpr hnat
    have hm := mul_le_mul_of_nonneg_right hR (mul_nonneg (le_of_lt (inv_pos hr1_pos)) (le_of_lt (inv_pos hPcp)))
    have hc1 := mul_inv_cancel (ne_of_lt hr1_pos).symm
    have hc2 := mul_inv_cancel (ne_of_lt hPcp).symm
    simp only [div_eq_mul_inv]; grind
  exact M_tilt_le_F_tilt hK hP hPQ h32PQ ht_lo hp_lo hp_hi

private theorem fixedShiftProbFourier_normSq_le_one_stf {n r : Nat} (hn : 1 ≤ n) (hnr : n ≤ r) (ξ : Nat) :
    normSq (fixedShiftProbFourier n r ξ) ≤ 1 := by
  unfold fixedShiftProbFourier dft
  have hcs := normSq_sumRangeC_scale_le (3 ^ n) (fixedShiftProb n r)
    (fun s => eChar (3 ^ n) (ξ * s)) (fun s _ => fixedShiftProb_nonneg n r s)
  rw [fixedShiftProb_sum_one hn hnr, EReal.one_mul] at hcs
  have h1 : sumRangeR (3 ^ n) (fun s => fixedShiftProb n r s * normSq (eChar (3 ^ n) (ξ * s))) = 1 := by
    rw [sumRangeR_congr (fun s _ => by rw [eChar_normSq, EReal.mul_one]), fixedShiftProb_sum_one hn hnr]
  rwa [h1] at hcs

/-- **HEADLINE THEOREM 6 — UNCONDITIONAL FULL-`3^n`-SCALE FIXED-SHIFT QUASI-POLYNOMIAL `exp(-c (ln n)^2)`
    FOURIER DECAY (`fixedShiftProbFourier_quasipoly_decay_unconditional`)**:
    For EVERY compact contracting slope band `P_c * n ≤ Q_c * r ∧ r ≤ K_0 * n` (`1 ≤ Q_c < P_c`,
    `3 ^ Q_c < 2 ^ P_c`, `2 ≤ K_0`), there exist `C > 0` and `c > 0` such that for EVERY `n ≥ 1`,
    EVERY `r` in the band, and EVERY primitive frequency `ξ` (`3 ∤ ξ`):
      `normSq (fixedShiftProbFourier n r ξ) ≤ C * eexp (-(c * eln (ofNat n) * eln (ofNat n)))`! -/
theorem fixedShiftProbFourier_quasipoly_decay_unconditional {P_c Q_c K_0 : Nat}
    (hQc : 1 ≤ Q_c) (hQP : Q_c < P_c) (h32c : 3 ^ Q_c < 2 ^ P_c) (hK0 : 2 ≤ K_0) :
    ∃ C c : EReal, 0 < C ∧ 0 < c ∧ ∀ n r : Nat, 1 ≤ n → P_c * n ≤ Q_c * r → r ≤ K_0 * n →
      ∀ ξ : Nat, ξ % 3 ≠ 0 →
        normSq (fixedShiftProbFourier n r ξ) ≤ C * eexp (-(c * eln (ofNat n) * eln (ofNat n))) := by
  obtain ⟨K, P, Q, hK, hP, hPQ, h32PQ, hband⟩ := band_saddle_Mtilt_bound hQc hQP h32c hK0
  let c0 : EReal := c_tilt K P
  have hc0_pos : 0 < c0 := c_tilt_pos (K := K) (by omega) P
  let c : EReal := c0 / 2
  have hc_pos : 0 < c := div_pos hc0_pos (ofNat_pos (by decide : 0 < 2))
  let C_poly : EReal := eexp (ofNat 2 * ofNat 2 / (4 * c))
  let C_big : EReal := (ofNat (32 * K_0)) * (ofNat (32 * K_0)) *
      (C_tilt K P Q * C_tilt K P Q) * eexp (ofNat 8 * c0) * C_poly + 1
  have hC_pos : 0 < C_big := by
    have h1 : 0 < (ofNat (32 * K_0)) * (ofNat (32 * K_0)) * (C_tilt K P Q * C_tilt K P Q) *
        eexp (ofNat 8 * c0) * C_poly :=
      mul_pos (mul_pos (mul_pos (mul_pos (ofNat_pos (by omega)) (ofNat_pos (by omega)))
        (mul_pos (eexp_pos _) (eexp_pos _))) (eexp_pos _)) (eexp_pos _)
    dsimp only [C_big]; grind
  refine ⟨C_big, c, hC_pos, hc_pos, fun n r hn hlo hhi ξ hξ => ?_⟩
  have hnr_le : n ≤ r := by
    have h1 : Q_c * n ≤ P_c * n := Nat.mul_le_mul_right n (by omega)
    exact Nat.le_of_mul_le_mul_left (Nat.le_trans h1 hlo) (by omega)
  by_cases hn1 : n = 1
  · subst hn1
    rw [ofNat_one, eln_one, EReal.mul_zero]
    have hneg0 : -(0 : EReal) = 0 := by grind
    rw [hneg0, eexp_zero, EReal.mul_one]
    have h1le : 1 ≤ C_big := by
      have h1 : 0 ≤ (ofNat (32 * K_0)) * (ofNat (32 * K_0)) * (C_tilt K P Q * C_tilt K P Q) *
          eexp (ofNat 8 * c0) * C_poly :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (ofNat_nonneg _) (ofNat_nonneg _))
          (mul_nonneg (le_of_lt (eexp_pos _)) (le_of_lt (eexp_pos _)))) (le_of_lt (eexp_pos _))) (le_of_lt (eexp_pos _))
      dsimp only [C_big]; grind
    exact le_trans (fixedShiftProbFourier_normSq_le_one_stf (by decide) hnr_le ξ) h1le
  · have hn2 : 2 ≤ n := by omega
    obtain ⟨hnr, hMt⟩ := hband n r hn2 hlo hhi
    let q := n / 2
    have hq1 : 1 ≤ q := by dsimp only [q]; omega
    have hnb_bd := normSq_fixedShiftProbFourier_le_of_Mtilt (a := r - n) (b := r - 1) (n := n) (r := r) (ξ := ξ)
      (by omega) hn2 (by omega) hξ (F_tilt_nonneg K P Q q) (fun R η hη => hMt q R η hq1 hη)
    have hsad := negBinProb_saddle_lower_bound hn2 hnr
    have hr_le : 32 * ofNat r ≤ ofNat (32 * K_0) * ofNat n := by
      have hnat : 32 * r ≤ (32 * K_0) * n := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 32 hhi
      have hR := ofNat_le_iff.mpr hnat
      have h32e : ofNat 32 = (32 : EReal) := rfl
      rwa [ofNat_mul, ofNat_mul, h32e] at hR
    have hnb_lb : 1 / (ofNat (32 * K_0) * ofNat n) ≤ negBinProb (r - n) (r - 1) n r := by
      refine le_trans ?_ hsad
      have h1p : (0 : EReal) < 32 * ofNat r := mul_pos (ofNat_pos (by decide : 0 < 32)) (ofNat_pos (by omega))
      rw [div_eq_mul_inv, div_eq_mul_inv, EReal.one_mul, EReal.one_mul]
      exact inv_le_inv h1p hr_le
    let S : EReal := ofNat (32 * K_0) * ofNat n
    have hS_pos : 0 < S := mul_pos (ofNat_pos (by omega)) (ofNat_pos hn)
    have hSc := mul_inv_cancel (ne_of_lt hS_pos).symm
    have h1le : 1 ≤ (S * negBinProb (r - n) (r - 1) n r) := by
      have hm := mul_le_mul_of_nonneg_left hnb_lb (le_of_lt hS_pos)
      have hL : S * (1 / S) = 1 := by rw [div_eq_mul_inv]; grind
      rwa [hL] at hm
    have h1le_sq : 1 ≤ (S * S) * (negBinProb (r - n) (r - 1) n r * negBinProb (r - n) (r - 1) n r) := by
      have hsq := mul_le_mul h1le h1le (le_of_lt zero_lt_one) (le_trans (le_of_lt zero_lt_one) h1le)
      rw [EReal.one_mul] at hsq; grind
    have hns_le : normSq (fixedShiftProbFourier n r ξ) ≤ (S * S) * (F_tilt K P Q q * F_tilt K P Q q) := by
      have h1 := mul_le_mul_of_nonneg_right h1le_sq (normSq_nonneg (fixedShiftProbFourier n r ξ))
      rw [EReal.one_mul] at h1
      have h2 := mul_le_mul_of_nonneg_left hnb_bd (mul_nonneg (le_of_lt hS_pos) (le_of_lt hS_pos))
      grind
    refine le_trans hns_le ?_
    have hqne : q ≠ 0 := by omega
    have hFq_eq : F_tilt K P Q q * F_tilt K P Q q =
        C_tilt K P Q * C_tilt K P Q * eexp (-(2 * c0 * eln (ofNat q) * eln (ofNat q))) := by
      unfold F_tilt; simp only [hqne, ↓reduceIte]
      have hmul : (C_tilt K P Q * eexp (-(c0 * eln (ofNat q) * eln (ofNat q)))) *
          (C_tilt K P Q * eexp (-(c0 * eln (ofNat q) * eln (ofNat q)))) =
          C_tilt K P Q * C_tilt K P Q *
          (eexp (-(c0 * eln (ofNat q) * eln (ofNat q))) * eexp (-(c0 * eln (ofNat q) * eln (ofNat q)))) := by grind
      rw [hmul, ← eexp_add]; congr 2; grind
    rw [hFq_eq]
    have hln_le : eln (ofNat n) ≤ eln (ofNat q) + 2 := by
      have h1 : eln (ofNat n) ≤ eln (ofNat (4 * q)) :=
        eln_mono (ofNat_pos hn) (ofNat_le_iff.mpr (by dsimp only [q]; omega))
      have h4q : eln (ofNat (4 * q)) = eln (ofNat 4) + eln (ofNat q) := by
        rw [ofNat_mul, eln_mul (ofNat_pos (by decide : 0 < 4)) (ofNat_pos hq1)]
      have hln4 : eln (ofNat 4) ≤ 2 := by
        have h4 : (ofNat 4 : EReal) = (2 : EReal) ^ 2 := by
          change ofNat 4 = (1 * ofNat 2) * ofNat 2; rw [EReal.one_mul, ← ofNat_mul]
        have h2p : (0 : EReal) < 2 := ofNat_pos (by decide : 0 < 2)
        rw [h4, eln_pow h2p 2]
        have hm := mul_le_mul_of_nonneg_left eln_two_le_three_quarters (ofNat_nonneg 2)
        refine le_trans hm ?_
        have h4p := ofNat_pos (by decide : 0 < 4)
        have hc4 := mul_inv_cancel (ne_of_lt h4p).symm
        have hnat : ofNat 2 * ofNat 3 ≤ ofNat 2 * ofNat 4 := by
          rw [← ofNat_mul, ← ofNat_mul]; exact ofNat_le_iff.mpr (by decide)
        have h2 := mul_le_mul_of_nonneg_right hnat (le_of_lt (inv_pos h4p))
        have h2e : (ofNat 2 : EReal) = 2 := rfl
        rw [div_eq_mul_inv]; rw [h2e] at h2 ⊢; grind
      rw [h4q] at h1; grind
    have hlnn_nn : 0 ≤ eln (ofNat n) := by
      have := eln_mono zero_lt_one (ofNat_le_iff.mpr hn); rwa [eln_one] at this
    have hlnq_nn : 0 ≤ eln (ofNat q) := by
      have := eln_mono zero_lt_one (ofNat_le_iff.mpr hq1); rwa [eln_one] at this
    have hsq_le : eln (ofNat n) * eln (ofNat n) ≤ 2 * (eln (ofNat q) * eln (ofNat q)) + 8 := by
      have h1 := mul_le_mul hln_le hln_le hlnn_nn (by grind : 0 ≤ eln (ofNat q) + 2)
      have hsq2 : 0 ≤ (eln (ofNat q) - 2) * (eln (ofNat q) - 2) := sq_nonneg _
      grind
    have hc_add : c + c = c0 := by
      dsimp only [c]
      have h2p : (0 : EReal) < 2 := ofNat_pos (by decide : 0 < 2)
      have hc2 := mul_inv_cancel (ne_of_lt h2p).symm
      rw [div_eq_mul_inv]; grind
    have hexp_le : -(2 * c0 * eln (ofNat q) * eln (ofNat q)) ≤
        ofNat 8 * c0 + (-(c * eln (ofNat n) * eln (ofNat n)) + -(c * eln (ofNat n) * eln (ofNat n))) := by
      have hm := mul_le_mul_of_nonneg_left hsq_le (le_of_lt hc0_pos)
      have h8e : (ofNat 8 : EReal) = 8 := rfl
      have hcc : c * eln (ofNat n) * eln (ofNat n) + c * eln (ofNat n) * eln (ofNat n) =
          c0 * (eln (ofNat n) * eln (ofNat n)) := by rw [← hc_add]; grind
      rw [h8e]; grind
    have hmono := eexp_mono hexp_le
    rw [eexp_add, eexp_add] at hmono
    have hpoly := eexp_neg_sq_le_poly hc_pos 2 hn
    have hn2_eq : (ofNat n) ^ 2 = ofNat n * ofNat n := by change (1 * ofNat n) * ofNat n = _; rw [EReal.one_mul]
    rw [hn2_eq] at hpoly
    have hCnn : 0 ≤ C_tilt K P Q := le_trans (le_of_lt zero_lt_one) (C_tilt_ge_one (K := K) (by omega) P Q)
    have hstep1 := mul_le_mul_of_nonneg_left hmono (mul_nonneg (mul_nonneg (le_of_lt hS_pos) (le_of_lt hS_pos)) (mul_nonneg hCnn hCnn))
    have hpref_nn : 0 ≤ (ofNat (32 * K_0) * ofNat (32 * K_0)) * (C_tilt K P Q * C_tilt K P Q) * eexp (ofNat 8 * c0) *
        eexp (-(c * eln (ofNat n) * eln (ofNat n))) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (ofNat_nonneg _) (ofNat_nonneg _)) (mul_nonneg hCnn hCnn))
        (le_of_lt (eexp_pos _))) (le_of_lt (eexp_pos _))
    have hstep2 := mul_le_mul_of_nonneg_left hpoly hpref_nn
    have hrew1 : S * S * (C_tilt K P Q * C_tilt K P Q *
          (eexp (ofNat 8 * c0) * (eexp (-(c * eln (ofNat n) * eln (ofNat n))) * eexp (-(c * eln (ofNat n) * eln (ofNat n)))))) =
        (ofNat (32 * K_0) * ofNat (32 * K_0)) * (C_tilt K P Q * C_tilt K P Q) * eexp (ofNat 8 * c0) *
          eexp (-(c * eln (ofNat n) * eln (ofNat n))) *
          (ofNat n * ofNat n * eexp (-(c * eln (ofNat n) * eln (ofNat n)))) := by dsimp only [S]; grind
    have hrew2 : (ofNat (32 * K_0) * ofNat (32 * K_0)) * (C_tilt K P Q * C_tilt K P Q) * eexp (ofNat 8 * c0) *
          eexp (-(c * eln (ofNat n) * eln (ofNat n))) * C_poly ≤
        C_big * eexp (-(c * eln (ofNat n) * eln (ofNat n))) := by
      have hpos_e := le_of_lt (eexp_pos (-(c * eln (ofNat n) * eln (ofNat n))))
      dsimp only [C_big]; grind
    have hstep1' : S * S * (C_tilt K P Q * C_tilt K P Q * eexp (-(2 * c0 * eln (ofNat q) * eln (ofNat q)))) ≤
        S * S * (C_tilt K P Q * C_tilt K P Q *
          (eexp (ofNat 8 * c0) * (eexp (-(c * eln (ofNat n) * eln (ofNat n))) * eexp (-(c * eln (ofNat n) * eln (ofNat n)))))) := by
      grind
    exact le_trans hstep1' (by rw [hrew1]; exact le_trans hstep2 hrew2)

/-- **HEADLINE THEOREM 7 — UNCONDITIONAL FULL-`3^n`-SCALE FIXED-SHIFT SUPER-POLYNOMIAL `O(n^{-A})`
    LOW-VALUATION FOURIER DECAY (`fixedShiftProbFourier_low_v3_superpoly_decay`)**:
    For EVERY compact contracting slope band `P_c * n ≤ Q_c * r ∧ r ≤ K_0 * n` (`1 ≤ Q_c < P_c`,
    `3 ^ Q_c < 2 ^ P_c`, `2 ≤ K_0`) and EVERY `A : Nat`, there exists `C > 0` such that for
    EVERY `n ≥ 1`, EVERY `r` in the band, and EVERY `ξ ≥ 1` with `v3 ξ ≤ n / 2`:
      `(ofNat n) ^ A * normSq (fixedShiftProbFourier n r ξ) ≤ C`! -/
theorem fixedShiftProbFourier_low_v3_superpoly_decay {P_c Q_c K_0 : Nat}
    (hQc : 1 ≤ Q_c) (hQP : Q_c < P_c) (h32c : 3 ^ Q_c < 2 ^ P_c) (hK0 : 2 ≤ K_0) (A : Nat) :
    ∃ C : EReal, 0 < C ∧ ∀ n r : Nat, 1 ≤ n → P_c * n ≤ Q_c * r → r ≤ K_0 * n →
      ∀ ξ : Nat, 1 ≤ ξ → v3 ξ ≤ n / 2 →
        (ofNat n) ^ A * normSq (fixedShiftProbFourier n r ξ) ≤ C := by
  obtain ⟨K, P, Q, hK, hP, hPQ, h32PQ, hband⟩ := band_saddle_Mtilt_bound hQc hQP h32c hK0
  let c0 : EReal := c_tilt K P
  have hc0_pos : 0 < c0 := c_tilt_pos (K := K) (by omega) P
  let C_poly : EReal := eexp (ofNat (A + 2) * ofNat (A + 2) / (4 * c0))
  let C_big : EReal := (ofNat (32 * K_0)) * (ofNat (32 * K_0)) *
      (C_tilt K P Q * C_tilt K P Q) * eexp (ofNat 18 * c0) * C_poly + (ofNat 3) ^ A + 1
  have hC_pos : 0 < C_big := by
    have h1 : 0 < (ofNat (32 * K_0)) * (ofNat (32 * K_0)) * (C_tilt K P Q * C_tilt K P Q) *
        eexp (ofNat 18 * c0) * C_poly :=
      mul_pos (mul_pos (mul_pos (mul_pos (ofNat_pos (by omega)) (ofNat_pos (by omega)))
        (mul_pos (eexp_pos _) (eexp_pos _))) (eexp_pos _)) (eexp_pos _)
    have h2 : 0 ≤ (ofNat 3) ^ A := pow_nonneg_spf (ofNat_nonneg 3) A
    dsimp only [C_big]; grind
  refine ⟨C_big, hC_pos, fun n r hn hlo hhi ξ hξ hv => ?_⟩
  have hnr_le : n ≤ r := by
    have h1 : Q_c * n ≤ P_c * n := Nat.mul_le_mul_right n (by omega)
    exact Nat.le_of_mul_le_mul_left (Nat.le_trans h1 hlo) (by omega)
  by_cases hn4 : n < 4
  · have h1 := fixedShiftProbFourier_normSq_le_one_stf hn hnr_le ξ
    have h2 : (ofNat n) ^ A ≤ (ofNat 3) ^ A := pow_mono_spf (ofNat_nonneg n) (ofNat_le_iff.mpr (by omega)) A
    have h3 := mul_le_mul h2 h1 (normSq_nonneg _) (pow_nonneg_spf (ofNat_nonneg 3) A)
    rw [EReal.mul_one] at h3
    have hpos1 : 0 ≤ (ofNat (32 * K_0)) * (ofNat (32 * K_0)) * (C_tilt K P Q * C_tilt K P Q) *
        eexp (ofNat 18 * c0) * C_poly :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (ofNat_nonneg _) (ofNat_nonneg _))
        (mul_nonneg (le_of_lt (eexp_pos _)) (le_of_lt (eexp_pos _)))) (le_of_lt (eexp_pos _))) (le_of_lt (eexp_pos _))
    dsimp only [C_big]; grind
  · have hn_ge4 : 4 ≤ n := by omega
    obtain ⟨hnr, hMt⟩ := hband n r (by omega) hlo hhi
    let q := (n - v3 ξ) / 2
    have hm2 : v3 ξ + 2 ≤ n := by omega
    have hq1 : 1 ≤ q := by dsimp only [q]; omega
    have hnb_bd := normSq_fixedShiftProbFourier_archimedean_le_of_Mtilt
      (a := r - n) (b := r - 1) (n := n) (r := r) (ξ := ξ)
      (by omega) (by omega) hξ hm2 (F_tilt_nonneg K P Q q) (fun R η hη => hMt q R η hq1 hη)
    have hsad := negBinProb_saddle_lower_bound (by omega : 2 ≤ n) hnr
    have hr_le : 32 * ofNat r ≤ ofNat (32 * K_0) * ofNat n := by
      have hnat : 32 * r ≤ (32 * K_0) * n := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 32 hhi
      have hR := ofNat_le_iff.mpr hnat
      have h32e : ofNat 32 = (32 : EReal) := rfl
      rwa [ofNat_mul, ofNat_mul, h32e] at hR
    have hnb_lb : 1 / (ofNat (32 * K_0) * ofNat n) ≤ negBinProb (r - n) (r - 1) n r := by
      refine le_trans ?_ hsad
      have h1p : (0 : EReal) < 32 * ofNat r := mul_pos (ofNat_pos (by decide : 0 < 32)) (ofNat_pos (by omega))
      rw [div_eq_mul_inv, div_eq_mul_inv, EReal.one_mul, EReal.one_mul]
      exact inv_le_inv h1p hr_le
    let S : EReal := ofNat (32 * K_0) * ofNat n
    have hS_pos : 0 < S := mul_pos (ofNat_pos (by omega)) (ofNat_pos hn)
    have hSc := mul_inv_cancel (ne_of_lt hS_pos).symm
    have h1le : 1 ≤ S * negBinProb (r - n) (r - 1) n r := by
      have hm := mul_le_mul_of_nonneg_left hnb_lb (le_of_lt hS_pos)
      have hL : S * (1 / S) = 1 := by rw [div_eq_mul_inv]; grind
      rwa [hL] at hm
    have h1le_sq : 1 ≤ (S * S) * (negBinProb (r - n) (r - 1) n r * negBinProb (r - n) (r - 1) n r) := by
      have hsq := mul_le_mul h1le h1le (le_of_lt zero_lt_one) (le_trans (le_of_lt zero_lt_one) h1le)
      rw [EReal.one_mul] at hsq; grind
    have hns_le : normSq (fixedShiftProbFourier n r ξ) ≤ (S * S) * (F_tilt K P Q q * F_tilt K P Q q) := by
      have h1 := mul_le_mul_of_nonneg_right h1le_sq (normSq_nonneg (fixedShiftProbFourier n r ξ))
      rw [EReal.one_mul] at h1
      have h2 := mul_le_mul_of_nonneg_left hnb_bd (mul_nonneg (le_of_lt hS_pos) (le_of_lt hS_pos))
      grind
    have hmA := mul_le_mul_of_nonneg_left hns_le (pow_nonneg_spf (ofNat_nonneg n) A)
    refine le_trans hmA ?_
    have hqne : q ≠ 0 := by omega
    have hFq_eq : F_tilt K P Q q * F_tilt K P Q q =
        C_tilt K P Q * C_tilt K P Q * eexp (-(2 * c0 * eln (ofNat q) * eln (ofNat q))) := by
      unfold F_tilt; simp only [hqne, ↓reduceIte]
      have hmul : (C_tilt K P Q * eexp (-(c0 * eln (ofNat q) * eln (ofNat q)))) *
          (C_tilt K P Q * eexp (-(c0 * eln (ofNat q) * eln (ofNat q)))) =
          C_tilt K P Q * C_tilt K P Q *
          (eexp (-(c0 * eln (ofNat q) * eln (ofNat q))) * eexp (-(c0 * eln (ofNat q) * eln (ofNat q)))) := by grind
      rw [hmul, ← eexp_add]; congr 2; grind
    rw [hFq_eq]
    -- `n ≤ 8 * q` ⇒ `eln n ≤ eln q + 3` ⇒ `(eln n)^2 ≤ 2 * (eln q)^2 + 18`!
    have hn_le_8q : n ≤ 8 * q := by dsimp only [q]; omega
    have hln_le : eln (ofNat n) ≤ eln (ofNat q) + 3 := by
      have h1 : eln (ofNat n) ≤ eln (ofNat (8 * q)) := eln_mono (ofNat_pos hn) (ofNat_le_iff.mpr hn_le_8q)
      have h8q : eln (ofNat (8 * q)) = eln (ofNat 8) + eln (ofNat q) := by
        rw [ofNat_mul, eln_mul (ofNat_pos (by decide : 0 < 8)) (ofNat_pos hq1)]
      have hln8 : eln (ofNat 8) ≤ 3 := by
        have h8 : (ofNat 8 : EReal) = (2 : EReal) ^ 3 := by
          change ofNat 8 = ((1 * ofNat 2) * ofNat 2) * ofNat 2; rw [EReal.one_mul, ← ofNat_mul, ← ofNat_mul]
        have h2p : (0 : EReal) < 2 := ofNat_pos (by decide : 0 < 2)
        rw [h8, eln_pow h2p 3]
        have hln2_le1 : eln 2 ≤ 1 := by
          refine le_trans eln_two_le_three_quarters ?_
          rw [div_le_iff (ofNat_pos (by decide : 0 < 4)), EReal.one_mul]; exact ofNat_le_iff.mpr (by decide)
        have hm := mul_le_mul_of_nonneg_left hln2_le1 (ofNat_nonneg 3)
        rw [EReal.mul_one] at hm; exact hm
      rw [h8q] at h1; grind
    have hlnn_nn : 0 ≤ eln (ofNat n) := by
      have := eln_mono zero_lt_one (ofNat_le_iff.mpr hn); rwa [eln_one] at this
    have hlnq_nn : 0 ≤ eln (ofNat q) := by
      have := eln_mono zero_lt_one (ofNat_le_iff.mpr hq1); rwa [eln_one] at this
    have hsq_le : eln (ofNat n) * eln (ofNat n) ≤ 2 * (eln (ofNat q) * eln (ofNat q)) + 18 := by
      have h1 := mul_le_mul hln_le hln_le hlnn_nn (by grind : 0 ≤ eln (ofNat q) + 3)
      have hsq2 : 0 ≤ (eln (ofNat q) - 3) * (eln (ofNat q) - 3) := sq_nonneg _
      grind
    have hexp_le : -(2 * c0 * eln (ofNat q) * eln (ofNat q)) ≤
        ofNat 18 * c0 + -(c0 * eln (ofNat n) * eln (ofNat n)) := by
      have hm := mul_le_mul_of_nonneg_left hsq_le (le_of_lt hc0_pos)
      have h18e : (ofNat 18 : EReal) = 18 := rfl
      rw [h18e]; grind
    have hmono := eexp_mono hexp_le
    rw [eexp_add] at hmono
    have hpoly := eexp_neg_sq_le_poly hc0_pos (A + 2) hn
    have hApow : (ofNat n) ^ (A + 2) = (ofNat n) ^ A * (ofNat n * ofNat n) := by
      rw [pow_add_spf]; congr 1; change (1 * ofNat n) * ofNat n = _; rw [EReal.one_mul]
    rw [hApow] at hpoly
    have hCnn : 0 ≤ C_tilt K P Q := le_trans (le_of_lt zero_lt_one) (C_tilt_ge_one (K := K) (by omega) P Q)
    have hpref_nn : 0 ≤ (ofNat (32 * K_0) * ofNat (32 * K_0)) * (C_tilt K P Q * C_tilt K P Q) * eexp (ofNat 18 * c0) :=
      mul_nonneg (mul_nonneg (mul_nonneg (ofNat_nonneg _) (ofNat_nonneg _)) (mul_nonneg hCnn hCnn)) (le_of_lt (eexp_pos _))
    have hstep1 := mul_le_mul_of_nonneg_left hmono
      (mul_nonneg (pow_nonneg_spf (ofNat_nonneg n) A)
        (mul_nonneg (mul_nonneg (le_of_lt hS_pos) (le_of_lt hS_pos)) (mul_nonneg hCnn hCnn)))
    have hstep2 := mul_le_mul_of_nonneg_left hpoly hpref_nn
    have hrew1 : (ofNat n) ^ A * (S * S * (C_tilt K P Q * C_tilt K P Q *
          (eexp (ofNat 18 * c0) * eexp (-(c0 * eln (ofNat n) * eln (ofNat n)))))) =
        (ofNat (32 * K_0) * ofNat (32 * K_0)) * (C_tilt K P Q * C_tilt K P Q) * eexp (ofNat 18 * c0) *
          ((ofNat n) ^ A * (ofNat n * ofNat n) * eexp (-(c0 * eln (ofNat n) * eln (ofNat n)))) := by
      dsimp only [S]; grind
    have h3A_nn : 0 ≤ (ofNat 3) ^ A := pow_nonneg_spf (ofNat_nonneg 3) A
    have hstep1' : (ofNat n) ^ A * (S * S * (C_tilt K P Q * C_tilt K P Q * eexp (-(2 * c0 * eln (ofNat q) * eln (ofNat q))))) ≤
        (ofNat n) ^ A * (S * S * (C_tilt K P Q * C_tilt K P Q *
          (eexp (ofNat 18 * c0) * eexp (-(c0 * eln (ofNat n) * eln (ofNat n)))))) := by grind
    refine le_trans hstep1' ?_
    rw [hrew1]
    refine le_trans hstep2 ?_
    dsimp only [C_big]; grind

/-- **HEADLINE THEOREM 8 — UNCONDITIONAL FULL-`3^n`-SCALE FIXED-SHIFT SUPER-POLYNOMIAL `O(n^{-A})`
    $L^2$ ARCHIMEDEAN DISCREPANCY (`fixedShiftProb_l2_discrepancy_superpoly`)**:
    For EVERY compact contracting slope band `P_c * n ≤ Q_c * r ∧ r ≤ K_0 * n` (`1 ≤ Q_c < P_c`,
    `3 ^ Q_c < 2 ^ P_c`, `2 ≤ K_0`) and EVERY `A : Nat`, there exists `C > 0` such that for
    EVERY `n ≥ 1` and EVERY `r` in the band:
      `(ofNat n) ^ A * l2Discrepancy (3 ^ n) (fixedShiftProb n r) ≤ C`! -/
theorem fixedShiftProb_l2_discrepancy_superpoly {P_c Q_c K_0 : Nat}
    (hQc : 1 ≤ Q_c) (hQP : Q_c < P_c) (h32c : 3 ^ Q_c < 2 ^ P_c) (hK0 : 2 ≤ K_0) (A : Nat) :
    ∃ C : EReal, 0 < C ∧ ∀ n r : Nat, 1 ≤ n → P_c * n ≤ Q_c * r → r ≤ K_0 * n →
      (ofNat n) ^ A * l2Discrepancy (3 ^ n) (fixedShiftProb n r) ≤ C := by
  obtain ⟨C0, hC0_pos, hlow⟩ := fixedShiftProbFourier_low_v3_superpoly_decay hQc hQP h32c hK0 A
  refine ⟨C0 + (ofNat (6 * A + 1)) ^ A + 1, by
      have := pow_nonneg_spf (ofNat_nonneg (6 * A + 1)) A; grind, fun n r hn hlo hhi => ?_⟩
  have hnr_le : n ≤ r := by
    have h1 : Q_c * n ≤ P_c * n := Nat.mul_le_mul_right n (by omega)
    exact Nat.le_of_mul_le_mul_left (Nat.le_trans h1 hlo) (by omega)
  exact l2Discrepancy_superpoly_of_low_v3 hn hC0_pos
    (fun i _ => fixedShiftProb_nonneg n r i) (fixedShiftProb_sum_one hn hnr_le)
    (fun h hh1 hv => hlow n r hn hlo hhi h hh1 hv)

/-- **HEADLINE THEOREM 9 — UNCONDITIONAL FULL-`3^n`-SCALE FIXED-SHIFT SUPER-POLYNOMIAL `O(n^{-A})`
    INTERVAL & STAR DISCREPANCY (`fixedShiftProb_interval_discrepancy_superpoly`)**:
    For EVERY compact contracting slope band `P_c * n ≤ Q_c * r ∧ r ≤ K_0 * n` (`1 ≤ Q_c < P_c`,
    `3 ^ Q_c < 2 ^ P_c`, `2 ≤ K_0`) and EVERY `A : Nat`, there exists `C > 0` such that for
    EVERY `n ≥ 1`, EVERY `r` in the band, and EVERY interval `[α, β) ⊆ [0, 3^n)`:
      `(ofNat n) ^ A * ((sumRangeR β (fixedShiftProb n r) - sumRangeR α (fixedShiftProb n r)) -
          ofNat (β - α) / ofNat (3 ^ n)).abs ≤ C`! -/
theorem fixedShiftProb_interval_discrepancy_superpoly {P_c Q_c K_0 : Nat}
    (hQc : 1 ≤ Q_c) (hQP : Q_c < P_c) (h32c : 3 ^ Q_c < 2 ^ P_c) (hK0 : 2 ≤ K_0) (A : Nat) :
    ∃ C : EReal, 0 < C ∧ ∀ n r : Nat, 1 ≤ n → P_c * n ≤ Q_c * r → r ≤ K_0 * n →
      ∀ α β : Nat, α ≤ β → β ≤ 3 ^ n →
        (ofNat n) ^ A * ((sumRangeR β (fixedShiftProb n r) - sumRangeR α (fixedShiftProb n r)) -
            ofNat (β - α) / ofNat (3 ^ n)).abs ≤ C := by
  obtain ⟨C3, hC3_pos, hL2⟩ := fixedShiftProb_l2_discrepancy_superpoly hQc hQP h32c hK0 (3 * A)
  refine ⟨ofNat 64 * C3 + 1, by
      have := mul_pos (ofNat_pos (by decide : 0 < 64)) hC3_pos; grind, fun n r hn hlo hhi α β hαβ hβ => ?_⟩
  have hnr_le : n ≤ r := by
    have h1 : Q_c * n ≤ P_c * n := Nat.mul_le_mul_right n (by omega)
    exact Nat.le_of_mul_le_mul_left (Nat.le_trans h1 hlo) (by omega)
  exact interval_discrepancy_of_l2_stf hn hαβ hβ
    (fun i _ => fixedShiftProb_nonneg n r i) (fixedShiftProb_sum_one hn hnr_le) hC3_pos (hL2 n r hn hlo hhi)

private theorem fixedShiftMarginal_self_eq (n r s0 : Nat) :
    fixedShiftMarginal n n r s0 = fixedShiftProb n r s0 := by
  unfold fixedShiftMarginal
  rw [Nat.sub_self, Nat.pow_zero, sumRangeR_succ, sumRangeR_zero, EReal.zero_add, Nat.zero_mul, Nat.add_zero]

/-- **HEADLINE THEOREM 10 — UNCONDITIONAL FULL-`3^n`-SCALE DETERMINISTIC FIXED-SHIFT WEYL
    EXPONENTIAL-SUM SUPER-POLYNOMIAL `O(n^{-A})` DECAY (`det_fixedShift_weyl_superpoly_unconditional`)**:
    For EVERY compact contracting slope band `P_c * n ≤ Q_c * r ∧ r ≤ K_0 * n` (`1 ≤ Q_c < P_c`,
    `3 ^ Q_c < 2 ^ P_c`, `2 ≤ K_0`) and EVERY `A : Nat`, there exists `C > 0` such that for EVERY
    `n ≥ 1`, EVERY `r` in the band, and EVERY frequency `ξ ≥ 1` with `v3 ξ ≤ n / 2`, there exists
    `N0 ≥ 2^r` such that for ALL `N ≥ N0`, `1 ≤ detShiftCount n r N` AND:
      `(ofNat n) ^ A * normSq (scale (1 / ofNat (detShiftCount n r N))
          (sumRangeC N (fun k => if totalShift n (2 * k + 1) = r
            then eChar (3 ^ n) (ξ * iter S n (2 * k + 1)) else 0))) ≤ C`! -/
theorem det_fixedShift_weyl_superpoly_unconditional {P_c Q_c K_0 : Nat}
    (hQc : 1 ≤ Q_c) (hQP : Q_c < P_c) (h32c : 3 ^ Q_c < 2 ^ P_c) (hK0 : 2 ≤ K_0) (A : Nat) :
    ∃ C : EReal, 0 < C ∧ ∀ n r : Nat, 1 ≤ n → P_c * n ≤ Q_c * r → r ≤ K_0 * n →
      ∀ ξ : Nat, 1 ≤ ξ → v3 ξ ≤ n / 2 →
        ∃ N0 : Nat, 2 ^ r ≤ N0 ∧ ∀ N : Nat, N0 ≤ N →
          1 ≤ detShiftCount n r N ∧
          (ofNat n) ^ A *
            normSq (scale (1 / ofNat (detShiftCount n r N))
              (sumRangeC N (fun k => if totalShift n (2 * k + 1) = r
                then eChar (3 ^ n) (ξ * iter S n (2 * k + 1)) else 0))) ≤ C := by
  obtain ⟨C0, hC0_pos, hlow⟩ := fixedShiftProbFourier_low_v3_superpoly_decay hQc hQP h32c hK0 A
  refine ⟨ofNat 2 * C0 + ofNat 4, by
      have h1 := mul_pos (ofNat_pos (by decide : 0 < 2)) hC0_pos
      have h2 := ofNat_pos (by decide : 0 < 4)
      grind, fun n r hn hlo hhi ξ hξ hv => ?_⟩
  have hnr_le : n ≤ r := by
    have h1 : Q_c * n ≤ P_c * n := Nat.mul_le_mul_right n (by omega)
    exact Nat.le_of_mul_le_mul_left (Nat.le_trans h1 hlo) (by omega)
  have hnA_pos : (0 : EReal) < (ofNat n) ^ A := pow_pos_spf (ofNat_pos hn) A
  let δ : EReal := inv (1 + (ofNat n) ^ A)
  have hδ_pos : 0 < δ := inv_pos (by grind : (0 : EReal) < 1 + (ofNat n) ^ A)
  have hδ_le1 : δ ≤ 1 := by
    dsimp only [δ]
    have h1 := inv_le_inv zero_lt_one (by grind : (1 : EReal) ≤ 1 + (ofNat n) ^ A)
    have hi1 : inv (1 : EReal) = 1 := by have := mul_inv_cancel (ne_of_lt zero_lt_one).symm; rwa [EReal.one_mul] at this
    rwa [hi1] at h1
  have hδ2_bd : (ofNat n) ^ A * (δ * δ) ≤ 1 := by
    have hδ_m : (ofNat n) ^ A * δ ≤ 1 := by
      have h1 : (ofNat n) ^ A ≤ 1 + (ofNat n) ^ A := by grind
      have hm := mul_le_mul_of_nonneg_right h1 (le_of_lt hδ_pos)
      rwa [mul_inv_cancel (ne_of_lt (by grind : (0 : EReal) < 1 + (ofNat n) ^ A)).symm] at hm
    have h2 := mul_le_mul hδ_m hδ_le1 (le_of_lt hδ_pos) (le_of_lt zero_lt_one)
    rw [EReal.mul_one] at h2; grind
  let fre : Nat → EReal := fun s0 => (eChar (3 ^ n) (ξ * s0)).re
  let fim : Nat → EReal := fun s0 => (eChar (3 ^ n) (ξ * s0)).im
  obtain ⟨N1, hN1, hre_ces⟩ := det_fixedShift_cesaro_eq_marginal (n := n) (m := n) (r := r) (Nat.le_refl n) hn hnr_le fre hδ_pos
  obtain ⟨N2, hN2, him_ces⟩ := det_fixedShift_cesaro_eq_marginal (n := n) (m := n) (r := r) (Nat.le_refl n) hn hnr_le fim hδ_pos
  refine ⟨max N1 N2, by omega, fun N hN => ?_⟩
  obtain ⟨hcnt1, hreN⟩ := hre_ces N (by omega)
  obtain ⟨_, himN⟩ := him_ces N (by omega)
  refine ⟨hcnt1, ?_⟩
  let W := scale (1 / ofNat (detShiftCount n r N))
    (sumRangeC N (fun k => if totalShift n (2 * k + 1) = r
      then eChar (3 ^ n) (ξ * iter S n (2 * k + 1)) else 0))
  let F := fixedShiftProbFourier n r ξ
  have hW_re : W.re = (1 / ofNat (detShiftCount n r N)) *
      sumRangeR N (fun k => if totalShift n (2 * k + 1) = r then fre (iter S n (2 * k + 1) % 3 ^ n) else 0) := by
    dsimp only [W, fre]; change (1 / ofNat (detShiftCount n r N)) * (sumRangeC N _).re = _
    rw [sumRangeC_re]; congr 1; apply sumRangeR_congr; intro k _
    by_cases ht : totalShift n (2 * k + 1) = r
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ht), ite_eq_left_of_eq_true _ _ (eq_true ht)]
      have hmod : eChar (3 ^ n) (ξ * iter S n (2 * k + 1)) = eChar (3 ^ n) (ξ * (iter S n (2 * k + 1) % 3 ^ n)) := by
        rw [← eChar_mod (pow3_pos_spf n), ← eChar_mod (pow3_pos_spf n) (ξ * (iter S n (2 * k + 1) % 3 ^ n)), Nat.mul_mod_mod]
      rw [hmod]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false ht), ite_eq_right_of_eq_false _ _ (eq_false ht)]; rfl
  have hW_im : W.im = (1 / ofNat (detShiftCount n r N)) *
      sumRangeR N (fun k => if totalShift n (2 * k + 1) = r then fim (iter S n (2 * k + 1) % 3 ^ n) else 0) := by
    dsimp only [W, fim]; change (1 / ofNat (detShiftCount n r N)) * (sumRangeC N _).im = _
    rw [sumRangeC_im]; congr 1; apply sumRangeR_congr; intro k _
    by_cases ht : totalShift n (2 * k + 1) = r
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ht), ite_eq_left_of_eq_true _ _ (eq_true ht)]
      have hmod : eChar (3 ^ n) (ξ * iter S n (2 * k + 1)) = eChar (3 ^ n) (ξ * (iter S n (2 * k + 1) % 3 ^ n)) := by
        rw [← eChar_mod (pow3_pos_spf n), ← eChar_mod (pow3_pos_spf n) (ξ * (iter S n (2 * k + 1) % 3 ^ n)), Nat.mul_mod_mod]
      rw [hmod]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false ht), ite_eq_right_of_eq_false _ _ (eq_false ht)]; rfl
  have hF_re : F.re = sumRangeR (3 ^ n) (fun s0 => fixedShiftMarginal n n r s0 * fre s0) := by
    dsimp only [F, fixedShiftProbFourier, dft, fre]; rw [sumRangeC_re]
    exact sumRangeR_congr fun s0 _ => by rw [fixedShiftMarginal_self_eq]; rfl
  have hF_im : F.im = sumRangeR (3 ^ n) (fun s0 => fixedShiftMarginal n n r s0 * fim s0) := by
    dsimp only [F, fixedShiftProbFourier, dft, fim]; rw [sumRangeC_im]
    exact sumRangeR_congr fun s0 _ => by rw [fixedShiftMarginal_self_eq]; rfl
  rw [← hW_re, ← hF_re] at hreN
  rw [← hW_im, ← hF_im] at himN
  have hns_le : normSq W ≤ ofNat 4 * (δ * δ) + ofNat 2 * normSq F := by
    have hsq_re : (W.re - F.re) * (W.re - F.re) ≤ δ * δ := by
      have habs := mul_le_mul (le_of_lt hreN) (le_of_lt hreN) (abs_nonneg _) (le_of_lt hδ_pos)
      have ha2 : (W.re - F.re).abs * (W.re - F.re).abs = (W.re - F.re) * (W.re - F.re) := by
        rcases le_total 0 (W.re - F.re) with h | h
        · rw [abs_of_nonneg h]
        · rw [abs_of_nonpos h]; grind
      rwa [ha2] at habs
    have hsq_im : (W.im - F.im) * (W.im - F.im) ≤ δ * δ := by
      have habs := mul_le_mul (le_of_lt himN) (le_of_lt himN) (abs_nonneg _) (le_of_lt hδ_pos)
      have ha2 : (W.im - F.im).abs * (W.im - F.im).abs = (W.im - F.im) * (W.im - F.im) := by
        rcases le_total 0 (W.im - F.im) with h | h
        · rw [abs_of_nonneg h]
        · rw [abs_of_nonpos h]; grind
      rwa [ha2] at habs
    have hre2 : W.re * W.re ≤ 2 * ((W.re - F.re) * (W.re - F.re)) + 2 * (F.re * F.re) := by
      have := sq_nonneg (W.re - 2 * F.re); grind
    have him2 : W.im * W.im ≤ 2 * ((W.im - F.im) * (W.im - F.im)) + 2 * (F.im * F.im) := by
      have := sq_nonneg (W.im - 2 * F.im); grind
    have h2e : (ofNat 2 : EReal) = 2 := rfl
    have h4e : (ofNat 4 : EReal) = 4 := rfl
    rw [h2e, h4e]; unfold normSq; grind
  have hm := mul_le_mul_of_nonneg_left hns_le (le_of_lt hnA_pos)
  have hF_bd := hlow n r hn hlo hhi ξ hξ hv
  have h2F := mul_le_mul_of_nonneg_left hF_bd (ofNat_nonneg 2)
  have h4δ := mul_le_mul_of_nonneg_left hδ2_bd (ofNat_nonneg 4)
  rw [EReal.mul_one] at h4δ
  grind

/-- **HEADLINE THEOREM 11 — UNCONDITIONAL FULL-`3^n`-SCALE DETERMINISTIC FIXED-SHIFT INTERVAL
    EQUIDISTRIBUTION AT SUPER-POLYNOMIAL RATE `O(n^{-A})` (`det_fixedShift_interval_superpoly_unconditional`)**:
    For EVERY compact contracting slope band `P_c * n ≤ Q_c * r ∧ r ≤ K_0 * n` (`1 ≤ Q_c < P_c`,
    `3 ^ Q_c < 2 ^ P_c`, `2 ≤ K_0`) and EVERY `A : Nat`, there exists `C > 0` such that for EVERY
    `n ≥ 1`, EVERY `r` in the band, and EVERY interval `[α, β) ⊆ [0, 3^n)`, there exists `N0 ≥ 2^r`
    such that for ALL `N ≥ N0`, `1 ≤ detShiftCount n r N` AND:
      `(ofNat n) ^ A *
        ((ofNat (detJointIntervalCount n n r α β N) / ofNat (detShiftCount n r N)) -
          ofNat (β - α) / ofNat (3 ^ n)).abs ≤ C`! -/
theorem det_fixedShift_interval_superpoly_unconditional {P_c Q_c K_0 : Nat}
    (hQc : 1 ≤ Q_c) (hQP : Q_c < P_c) (h32c : 3 ^ Q_c < 2 ^ P_c) (hK0 : 2 ≤ K_0) (A : Nat) :
    ∃ C : EReal, 0 < C ∧ ∀ n r : Nat, 1 ≤ n → P_c * n ≤ Q_c * r → r ≤ K_0 * n →
      ∀ α β : Nat, α ≤ β → β ≤ 3 ^ n →
        ∃ N0 : Nat, 2 ^ r ≤ N0 ∧ ∀ N : Nat, N0 ≤ N →
          1 ≤ detShiftCount n r N ∧
          (ofNat n) ^ A *
            ((ofNat (detJointIntervalCount n n r α β N) / ofNat (detShiftCount n r N)) -
              ofNat (β - α) / ofNat (3 ^ n)).abs ≤ C := by
  obtain ⟨C0, hC0_pos, hI⟩ := fixedShiftProb_interval_discrepancy_superpoly hQc hQP h32c hK0 A
  refine ⟨C0 + 1, by have := hC0_pos; grind, fun n r hn hlo hhi α β hαβ hβ => ?_⟩
  have hnr_le : n ≤ r := by
    have h1 : Q_c * n ≤ P_c * n := Nat.mul_le_mul_right n (by omega)
    exact Nat.le_of_mul_le_mul_left (Nat.le_trans h1 hlo) (by omega)
  have hnA_pos : (0 : EReal) < (ofNat n) ^ A := pow_pos_spf (ofNat_pos hn) A
  let ε : EReal := inv ((ofNat n) ^ A)
  have hε_pos : 0 < ε := inv_pos hnA_pos
  let f : Nat → EReal := fun s0 => if α ≤ s0 ∧ s0 < β then 1 else 0
  obtain ⟨N0, hN0, hces⟩ := det_fixedShift_cesaro_eq_marginal (n := n) (m := n) (r := r) (Nat.le_refl n) hn hnr_le f hε_pos
  refine ⟨N0, hN0, fun N hN => ?_⟩
  obtain ⟨hcnt1, hcesN⟩ := hces N hN
  refine ⟨hcnt1, ?_⟩
  have hemp_eq : (1 / ofNat (detShiftCount n r N)) *
        sumRangeR N (fun k => if totalShift n (2 * k + 1) = r then f (iter S n (2 * k + 1) % 3 ^ n) else 0) =
      ofNat (detJointIntervalCount n n r α β N) / ofNat (detShiftCount n r N) := by
    unfold detJointIntervalCount
    rw [← sumRangeR_ofNat_stf]
    have hcon : sumRangeR N (fun k => if totalShift n (2 * k + 1) = r then f (iter S n (2 * k + 1) % 3 ^ n) else 0) =
        sumRangeR N (fun k => ofNat (if totalShift n (2 * k + 1) = r ∧
          α ≤ iter S n (2 * k + 1) % 3 ^ n ∧ iter S n (2 * k + 1) % 3 ^ n < β then 1 else 0)) :=
      sumRangeR_congr fun k _ => by
        dsimp only [f]
        by_cases ht : totalShift n (2 * k + 1) = r
        · by_cases hi : α ≤ iter S n (2 * k + 1) % 3 ^ n ∧ iter S n (2 * k + 1) % 3 ^ n < β
          · rw [ite_eq_left_of_eq_true _ _ (eq_true ht), ite_eq_left_of_eq_true _ _ (eq_true hi),
                ite_eq_left_of_eq_true _ _ (eq_true ⟨ht, hi⟩), ofNat_one]
          · rw [ite_eq_left_of_eq_true _ _ (eq_true ht), ite_eq_right_of_eq_false _ _ (eq_false hi),
                ite_eq_right_of_eq_false _ _ (eq_false (fun h => hi h.2)), ofNat_zero]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false ht),
              ite_eq_right_of_eq_false _ _ (eq_false (fun h => ht h.1)), ofNat_zero]
    rw [hcon]; simp only [div_eq_mul_inv]; grind
  have hint_eq : sumRangeR (3 ^ n) (fun s0 => fixedShiftMarginal n n r s0 * f s0) =
      sumRangeR β (fixedShiftProb n r) - sumRangeR α (fixedShiftProb n r) := by
    have hcon_mar : sumRangeR (3 ^ n) (fun s0 => fixedShiftMarginal n n r s0 * f s0) =
        sumRangeR (3 ^ n) (fun s0 => fixedShiftProb n r s0 * f s0) :=
      sumRangeR_congr fun s0 _ => by rw [fixedShiftMarginal_self_eq]
    rw [hcon_mar]
    have hsp1 : 3 ^ n = β + (3 ^ n - β) := by omega
    have hsp2 : β = α + (β - α) := by omega
    conv => lhs; arg 1; rw [hsp1]
    rw [sumRangeR_append_spf]
    have hhi0 : sumRangeR (3 ^ n - β) (fun i => fixedShiftProb n r (β + i) * f (β + i)) = 0 := by
      rw [sumRangeR_congr (g := fun _ => 0) (fun i _ => by
        dsimp only [f]; rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), EReal.mul_zero]), sumRangeR_zero_fn]
    rw [hhi0, EReal.add_zero]
    conv => lhs; arg 1; rw [hsp2]
    rw [sumRangeR_append_spf]
    have hlo0 : sumRangeR α (fun s0 => fixedShiftProb n r s0 * f s0) = 0 := by
      rw [sumRangeR_congr (g := fun _ => 0) (fun s0 hs0 => by
        dsimp only [f]; rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), EReal.mul_zero]), sumRangeR_zero_fn]
    rw [hlo0, EReal.zero_add]
    have hmid : sumRangeR (β - α) (fun i => fixedShiftProb n r (α + i) * f (α + i)) =
        sumRangeR (β - α) (fun i => fixedShiftProb n r (α + i)) :=
      sumRangeR_congr fun i hi => by dsimp only [f]; rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega)), EReal.mul_one]
    rw [hmid]
    have hsum_b : sumRangeR β (fixedShiftProb n r) =
        sumRangeR α (fixedShiftProb n r) + sumRangeR (β - α) (fun i => fixedShiftProb n r (α + i)) := by
      conv => lhs; arg 1; rw [hsp2]
      exact sumRangeR_append_spf _ _ _
    grind
  rw [hemp_eq, hint_eq] at hcesN
  have htri : (ofNat (detJointIntervalCount n n r α β N) / ofNat (detShiftCount n r N) - ofNat (β - α) / ofNat (3 ^ n)).abs ≤
      (ofNat (detJointIntervalCount n n r α β N) / ofNat (detShiftCount n r N) -
        (sumRangeR β (fixedShiftProb n r) - sumRangeR α (fixedShiftProb n r))).abs +
      ((sumRangeR β (fixedShiftProb n r) - sumRangeR α (fixedShiftProb n r)) - ofNat (β - α) / ofNat (3 ^ n)).abs := by
    have hre : ofNat (detJointIntervalCount n n r α β N) / ofNat (detShiftCount n r N) - ofNat (β - α) / ofNat (3 ^ n) =
        (ofNat (detJointIntervalCount n n r α β N) / ofNat (detShiftCount n r N) -
          (sumRangeR β (fixedShiftProb n r) - sumRangeR α (fixedShiftProb n r))) +
        ((sumRangeR β (fixedShiftProb n r) - sumRangeR α (fixedShiftProb n r)) - ofNat (β - α) / ofNat (3 ^ n)) := by grind
    rw [hre]; exact abs_add_le _ _
  have hm := mul_le_mul_of_nonneg_left htri (le_of_lt hnA_pos)
  have h1 : (ofNat n) ^ A * (ofNat (detJointIntervalCount n n r α β N) / ofNat (detShiftCount n r N) -
        (sumRangeR β (fixedShiftProb n r) - sumRangeR α (fixedShiftProb n r))).abs ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left (le_of_lt hcesN) (le_of_lt hnA_pos)
    dsimp only [ε] at h
    rwa [mul_inv_cancel (ne_of_lt hnA_pos).symm] at h
  have h2 := hI n r hn hlo hhi α β hαβ hβ
  grind

/-- **HEADLINE COROLLARY 12a — FULL-`3^n`-SCALE `O(n^{-A})` DETERMINISTIC INTERVAL EQUIDISTRIBUTION
    ON THE EXACT TYPICAL COLLATZ SLICE `totalShift n x = 2 * n` (`det_fixedShift_interval_superpoly_typical_2n`)**! -/
theorem det_fixedShift_interval_superpoly_typical_2n (A : Nat) :
    ∃ C : EReal, 0 < C ∧ ∀ n : Nat, 1 ≤ n → ∀ α β : Nat, α ≤ β → β ≤ 3 ^ n →
      ∃ N0 : Nat, 2 ^ (2 * n) ≤ N0 ∧ ∀ N : Nat, N0 ≤ N →
        1 ≤ detShiftCount n (2 * n) N ∧
        (ofNat n) ^ A *
          ((ofNat (detJointIntervalCount n n (2 * n) α β N) / ofNat (detShiftCount n (2 * n) N)) -
            ofNat (β - α) / ofNat (3 ^ n)).abs ≤ C := by
  obtain ⟨C, hC, hbd⟩ := det_fixedShift_interval_superpoly_unconditional
    (P_c := 2) (Q_c := 1) (K_0 := 2) (by decide) (by decide) (by decide) (by decide) A
  exact ⟨C, hC, fun n hn α β hαβ hβ => hbd n (2 * n) hn (by omega) (by omega) α β hαβ hβ⟩

/-- **HEADLINE COROLLARY 12b — FULL-`3^n`-SCALE `O(n^{-A})` DETERMINISTIC INTERVAL EQUIDISTRIBUTION
    ON NEAR-CRITICAL SLOW-CONTRACTING SLICES `8 * n ≤ 5 * r ∧ r ≤ 2 * n` (`λ ∈ [1.60, 2.00]`,
    approaching `log_2 3 ≈ 1.58496`!) (`det_fixedShift_interval_superpoly_near_critical_8_5`)**! -/
theorem det_fixedShift_interval_superpoly_near_critical_8_5 (A : Nat) :
    ∃ C : EReal, 0 < C ∧ ∀ n r : Nat, 1 ≤ n → 8 * n ≤ 5 * r → r ≤ 2 * n →
      ∀ α β : Nat, α ≤ β → β ≤ 3 ^ n →
        ∃ N0 : Nat, 2 ^ r ≤ N0 ∧ ∀ N : Nat, N0 ≤ N →
          1 ≤ detShiftCount n r N ∧
          (ofNat n) ^ A *
            ((ofNat (detJointIntervalCount n n r α β N) / ofNat (detShiftCount n r N)) -
              ofNat (β - α) / ofNat (3 ^ n)).abs ≤ C :=
  det_fixedShift_interval_superpoly_unconditional
    (P_c := 8) (Q_c := 5) (K_0 := 2) (by decide) (by decide) (by decide) (by decide) A

end SuperpolyTiltedAndFixedShift
end CollatzMoonshot
