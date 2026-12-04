import CollatzMoonshot.ArchimedeanSyracuseDiscrepancy
import CollatzMoonshot.Basic
import CollatzMoonshot.DensityZero
import CollatzMoonshot.DeterministicSyracuseEquidistribution
import CollatzMoonshot.ElemLog
import CollatzMoonshot.ElemReal
import CollatzMoonshot.ElemTrig
import CollatzMoonshot.FixedShiftSyracuseShell
import CollatzMoonshot.SuperpolyFourierCore
import CollatzMoonshot.Syracuse
import CollatzMoonshot.SyracuseEntropyCore
import CollatzMoonshot.SyracuseFourierDecay

/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

Module: CollatzMoonshot.SuperpolySyracuseFourier
Pure core Lean 4 (zero Mathlib, zero sorry, zero native_decide, zero custom axioms,
zero set_option overrides).

**UNCONDITIONAL QUASI-POLYNOMIAL (`exp(-c (ln n)^2)`) & SUPER-POLYNOMIAL (`O(n^{-A})` FOR ALL `A`)
3-ADIC FOURIER DECAY & ARCHIMEDEAN / DETERMINISTIC EQUIDISTRIBUTION OF THE SYRACUSE MAP**

Provides a 100% original, completely elementary proof (zero renewal theory, zero measure theory,
zero square roots, zero trigonometry beyond `ElemTrig.eChar` chord length) of unconditional
quasi-polynomial `exp(-c (ln n)^2)` and super-polynomial `O(n^{-A})` (`∀ A : Nat`) decay of
the untilted 3-adic Syracuse Fourier transform `syrFourier n ξ`, upgrading our entire
Archimedean discrepancy and deterministic Syracuse orbit equidistribution stack from
`O(n^{-11/72})` to `O(n^{-A})` for EVERY `A : Nat`:

1. **Part 0**: Elementary `bitLenNat`, `v2Nat`, 5th-power `2/3` comparisons, `inv_odd_pow2`,
   exact `eexp`/`eln` helpers (`eln 2 ≤ 3/4`, `eexp x ≤ inv (1 - x)`), and the smooth
   quasi-polynomial profile `F_decay q = C_decay * eexp (-c_decay * (eln q)^2)`.
2. **Part 1**: Sign symmetry `M_bound_neg_mod`, Regime 1 (`4 ∤ r ∨ 4*r ≥ 3^(2*q)`),
   Regime 2a (`2 ≤ D < 200`), and Regime 2b (`200 ≤ D ∧ D*D < q` via `M_bound_pascal_unroll`).
3. **Part 2**: Exact double-pair chain `chainGood2` / `chainOver2`, martingale-filtration
   uniform averaging (`chainGood2_avg_le`), and Regime 3 (`D*D ≥ q`, `q > 2^601`).
4. **Part 3**: Strong induction on `q`, lifting even `2*q` to all `n ≥ 1` via `syrFourier_one_step`,
   and headline theorems:
   - `syrFourier_quasipoly_decay_unconditional`
   - `syrFourier_superpoly_decay_unconditional`
   - `syrFourier_archimedean_superpoly_decay`
5. **Part 4**: Super-polynomial upgrades (`O(n^{-A})` for ALL `A : Nat`) of:
   - `syrProb_l2_discrepancy_superpoly`
   - `syrProb_interval_discrepancy_superpoly`
   - `det_syrIter_weyl_superpoly_unconditional`
   - `det_syrIter_interval_superpoly_unconditional`
-/


namespace CollatzMoonshot
namespace SuperpolySyracuseFourier

open EReal
open ElemTrig
open ElemTrig.EComplex
open SyracuseEntropy
open SyracuseFourierDecay
open FrostmanFourierDecay
open FixedShiftSyracuseShell
open ArchimedeanSyracuseDiscrepancy
open DeterministicSyracuseEquidistribution
open SyracuseCyclicIIR
open SuperpolyFourier

/-! ### Part 0: Elementary `Nat` / `EReal` / `ElemLog` Helpers & Smooth Profile `F_decay` -/

/-- Exact binary bit length of a natural number (`bitLenNat 0 = 0`, `bitLenNat 1 = 1`, etc.). -/
def bitLenNat (n : Nat) : Nat :=
  if n = 0 then 0 else bitLenNat (n / 2) + 1

theorem bitLenNat_zero : bitLenNat 0 = 0 := by unfold bitLenNat; rfl

theorem bitLenNat_pos {n : Nat} (hn : 1 ≤ n) : 1 ≤ bitLenNat n := by
  unfold bitLenNat
  have hne : n ≠ 0 := by omega
  simp only [hne, ↓reduceIte]; omega

theorem pow2_bitLenNat_sub_one_le {n : Nat} (hn : 1 ≤ n) :
    2 ^ (bitLenNat n - 1) ≤ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold bitLenNat
    have hne : n ≠ 0 := by omega
    simp only [hne, ↓reduceIte, Nat.add_sub_cancel]
    by_cases h1 : n = 1
    · subst h1
      have hb0 : bitLenNat (1 / 2) = 0 := by change bitLenNat 0 = 0; exact bitLenNat_zero
      rw [hb0]; decide
    · have hdiv_pos : 1 ≤ n / 2 := by omega
      have hdiv_lt : n / 2 < n := by omega
      have hbl_pos : 1 ≤ bitLenNat (n / 2) := bitLenNat_pos hdiv_pos
      have hih := ih (n / 2) hdiv_lt hdiv_pos
      have hpow : 2 ^ bitLenNat (n / 2) = 2 ^ (bitLenNat (n / 2) - 1) * 2 := by
        conv => lhs; rw [show bitLenNat (n / 2) = (bitLenNat (n / 2) - 1) + 1 by omega]
        rw [Nat.pow_succ]
      rw [hpow]; omega

theorem lt_pow2_bitLenNat (n : Nat) : n < 2 ^ bitLenNat n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold bitLenNat
    by_cases h0 : n = 0
    · subst h0; decide
    · simp only [h0, ↓reduceIte]
      have hlt := ih (n / 2) (by omega)
      rw [Nat.pow_succ]; omega

theorem bitLenNat_mono {a b : Nat} (hab : a ≤ b) : bitLenNat a ≤ bitLenNat b := by
  induction a using Nat.strongRecOn generalizing b with
  | ind a ih =>
    by_cases ha : a = 0
    · subst ha; rw [bitLenNat_zero]; exact Nat.zero_le _
    · have hb : b ≠ 0 := by omega
      unfold bitLenNat
      simp only [ha, hb, ↓reduceIte]
      have hrec := ih (a / 2) (by omega) (b := b / 2) (by omega)
      omega

theorem bitLenNat_pow2 (k : Nat) : bitLenNat (2 ^ k) = k + 1 := by
  induction k with
  | zero =>
    change bitLenNat 1 = 1
    unfold bitLenNat; simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
    change bitLenNat 0 + 1 = 1; rw [bitLenNat_zero]
  | succ k ih =>
    unfold bitLenNat
    have hne : 2 ^ (k + 1) ≠ 0 := by have := pow2_pos_spf (k + 1); omega
    simp only [hne, ↓reduceIte]
    have hdiv : 2 ^ (k + 1) / 2 = 2 ^ k := by rw [Nat.pow_succ]; omega
    rw [hdiv, ih]

theorem bitLenNat_le_of_lt_pow2 {n k : Nat} (h : n < 2 ^ k) : bitLenNat n ≤ k := by
  by_cases hn0 : n = 0
  · subst hn0; rw [bitLenNat_zero]; exact Nat.zero_le k
  · have h1 := pow2_bitLenNat_sub_one_le (by omega : 1 ≤ n)
    have hlt : 2 ^ (bitLenNat n - 1) < 2 ^ k := Nat.lt_of_le_of_lt h1 h
    by_cases hle : bitLenNat n ≤ k
    · exact hle
    · exfalso
      have hge := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : k ≤ bitLenNat n - 1)
      omega

theorem bitLenNat_sq_bound {D q : Nat} (_hD : 1 ≤ D) (hq : q ≤ D * D) :
    bitLenNat q ≤ 2 * bitLenNat D := by
  have h1 : D < 2 ^ bitLenNat D := lt_pow2_bitLenNat D
  have hsq : D * D < 2 ^ (2 * bitLenNat D) := by
    rw [Nat.two_mul, Nat.pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt h1 h1
  exact bitLenNat_le_of_lt_pow2 (Nat.lt_of_le_of_lt hq hsq)

/-- Exact 2-adic valuation of a natural number (`v2Nat 0 = 0`, `v2Nat (2^D * r0) = D`). -/
def v2Nat (n : Nat) : Nat :=
  if n = 0 then 0 else if n % 2 = 0 then v2Nat (n / 2) + 1 else 0

theorem v2Nat_factor {n : Nat} (hn : 1 ≤ n) :
    ∃ r0 : Nat, r0 % 2 = 1 ∧ n = 2 ^ v2Nat n * r0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold v2Nat
    have hne : n ≠ 0 := by omega
    simp only [hne, ↓reduceIte]
    by_cases hev : n % 2 = 0
    · simp only [hev, ↓reduceIte]
      obtain ⟨r0, hr0, heq⟩ := ih (n / 2) (by omega) (by omega)
      refine ⟨r0, hr0, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ v2Nat (n / 2)) 2, Nat.mul_assoc, ← heq]; omega
    · simp only [hev, ↓reduceIte, Nat.pow_zero, Nat.one_mul]
      exact ⟨n, by omega, rfl⟩

/-- Exact 5th-power comparison: `1 ≤ D → 5 * m ≤ 3 * D → 3 ^ m < 2 ^ D` (ZERO logs!). -/
theorem pow3_lt_pow2_of_five_mul_le {m D : Nat} (hD : 1 ≤ D) (hm : 5 * m ≤ 3 * D) :
    3 ^ m < 2 ^ D := by
  have h5 : (3 ^ m) ^ 5 < (2 ^ D) ^ 5 := by
    rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm m 5, Nat.mul_comm D 5]
    have hle : 3 ^ (5 * m) ≤ 3 ^ (3 * D) := Nat.pow_le_pow_right (by decide : 1 ≤ 3) hm
    have h27 : 3 ^ (3 * D) = 27 ^ D := by rw [Nat.pow_mul]
    have h32 : 2 ^ (5 * D) = 32 ^ D := by rw [Nat.pow_mul]
    have hlt : 27 ^ D < 32 ^ D := by
      have haux : ∀ k, 1 ≤ k → 27 ^ k < 32 ^ k := fun k hk => by
        induction k with
        | zero => omega
        | succ k ihk =>
          by_cases hk0 : k = 0
          · subst hk0; decide
          · have h1 := ihk (by omega)
            rw [Nat.pow_succ, Nat.pow_succ]
            have h27pos : 0 < 27 ^ k := Nat.pow_pos (by decide)
            have := Nat.mul_lt_mul_of_pos_right h1 (by decide : 0 < 27)
            have := Nat.mul_lt_mul_of_pos_left (by decide : 27 < 32) (Nat.pow_pos (by decide : 0 < 32) (n := k))
            omega
      exact haux D hD
    exact Nat.lt_of_le_of_lt hle (by rw [h27, h32]; exact hlt)
  by_cases hlt : 3 ^ m < 2 ^ D
  · exact hlt
  · exfalso
    have hge : (2 ^ D) ^ 5 ≤ (3 ^ m) ^ 5 := Nat.pow_le_pow_left (by omega) 5
    omega

/-- Exact 5th-power comparison: `1 ≤ q → 2 ^ D < 3 ^ (2 * q) → 5 * D < 16 * q` (ZERO logs!). -/
theorem five_mul_lt_sixteen_of_pow2_lt_pow3 {D q : Nat} (hq : 1 ≤ q) (h : 2 ^ D < 3 ^ (2 * q)) :
    5 * D < 16 * q := by
  have h5 : 2 ^ (5 * D) < 2 ^ (16 * q) := by
    have h1 : (2 ^ D) ^ 5 < (3 ^ (2 * q)) ^ 5 := by
      have hmono : ∀ a b, a < b → a ^ 5 < b ^ 5 := fun a b hab => by
        have h2 : a * a < b * b := Nat.mul_lt_mul_of_lt_of_lt hab hab
        have h4 : (a * a) * (a * a) < (b * b) * (b * b) := Nat.mul_lt_mul_of_lt_of_lt h2 h2
        have h5' : (a * a) * (a * a) * a < (b * b) * (b * b) * b := Nat.mul_lt_mul_of_lt_of_lt h4 hab
        have h5eq : ∀ x : Nat, x ^ 5 = (x * x) * (x * x) * x := fun x => by
          rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
        rw [h5eq a, h5eq b]; exact h5'
      exact hmono _ _ h
    rw [← Nat.pow_mul, Nat.mul_comm D 5] at h1
    have hR : (3 ^ (2 * q)) ^ 5 < 2 ^ (16 * q) := by
      have h9 : (3 ^ (2 * q)) ^ 5 = 59049 ^ q := by
        rw [← Nat.pow_mul, show 2 * q * 5 = 10 * q by omega, Nat.pow_mul]
      have h65 : 2 ^ (16 * q) = 65536 ^ q := by
        rw [Nat.pow_mul]
      rw [h9, h65]
      have haux : ∀ k, 1 ≤ k → 59049 ^ k < 65536 ^ k := fun k hk => by
        induction k with
        | zero => omega
        | succ k ihk =>
          by_cases hk0 : k = 0
          · subst hk0; simp
          · have hlt := ihk (by omega)
            rw [Nat.pow_succ, Nat.pow_succ]
            have hA := Nat.mul_lt_mul_of_pos_right hlt (by omega : 0 < 59049)
            have hB := Nat.mul_lt_mul_of_pos_left (by omega : 59049 < 65536) (Nat.pow_pos (by omega : 0 < 65536) (n := k))
            exact Nat.lt_trans hA hB
      exact haux q hq
    exact Nat.lt_trans h1 hR
  by_cases hlt : 5 * D < 16 * q
  · exact hlt
  · exfalso
    have hge := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 16 * q ≤ 5 * D)
    omega

/-- Pure-algebraic Bernoulli bound: for EVERY `A ≥ 1`, `(1 - 1 / A) ^ A ≤ 1 / 2`! -/
theorem one_sub_inv_pow_self_le_half {A : Nat} (hA : 1 ≤ A) :
    (1 - 1 / ofNat A) ^ A ≤ (1 : EReal) / 2 := by
  have hAp : (0 : EReal) < ofNat A := ofNat_pos hA
  have hAc := mul_inv_cancel (ne_of_lt hAp).symm
  have hinv_nn : (0 : EReal) ≤ 1 / ofNat A := div_nonneg (le_of_lt zero_lt_one) (le_of_lt hAp)
  have hinv_le1 : 1 / ofNat A ≤ 1 := by
    rw [div_le_iff hAp, EReal.one_mul]; exact ofNat_le_iff.mpr hA
  have hsub_nn : (0 : EReal) ≤ 1 - 1 / ofNat A := by grind
  -- Bernoulli: `1 + k * x ≤ (1 + x) ^ k` for `x ≥ 0`!
  have hbern : ∀ (x : EReal), 0 ≤ x → ∀ k : Nat, 1 + ofNat k * x ≤ (1 + x) ^ k := by
    intro x hx k; induction k with
    | zero => rw [ofNat_zero, EReal.zero_mul, EReal.add_zero]; exact le_refl 1
    | succ k ih =>
      change _ ≤ (1 + x) ^ k * (1 + x)
      have hm := mul_le_mul_of_nonneg_right ih (by grind : 0 ≤ 1 + x)
      have hkx_nn : 0 ≤ ofNat k * x * x := mul_nonneg (mul_nonneg (ofNat_nonneg k) hx) hx
      rw [ofNat_add, ofNat_one]; grind
  have h2_le : (2 : EReal) ≤ (1 + 1 / ofNat A) ^ A := by
    have h := hbern (1 / ofNat A) hinv_nn A
    have h1 : ofNat A * (1 / ofNat A) = 1 := by rw [div_eq_mul_inv]; grind
    rw [h1] at h; grind
  have hprod_le : (1 - 1 / ofNat A) ^ A * (1 + 1 / ofNat A) ^ A ≤ 1 := by
    rw [← mul_pow_spf]
    have hsq : (1 - 1 / ofNat A) * (1 + 1 / ofNat A) ≤ 1 := by
      have hnn := mul_nonneg hinv_nn hinv_nn; grind
    have hnn' : 0 ≤ (1 - 1 / ofNat A) * (1 + 1 / ofNat A) := mul_nonneg hsub_nn (by grind)
    conv => rhs; rw [← one_pow_spf A]
    exact pow_mono_spf hnn' hsq A
  have h2m : (1 - 1 / ofNat A) ^ A * 2 ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_left h2_le (pow_nonneg_spf hsub_nn A)) hprod_le
  have h2p : (0 : EReal) < 2 := ofNat_pos (by decide : 0 < 2)
  rw [le_div_iff h2p]; exact h2m

/-- Existence of odd modular inverse modulo `2 ^ m` for any odd `a`. -/
theorem exists_odd_inv_pow2 {a : Nat} (ha : a % 2 = 1) (m : Nat) :
    ∃ x : Nat, x % 2 = 1 ∧ (a * x) % 2 ^ m = 1 % 2 ^ m := by
  induction m with
  | zero => exact ⟨1, by decide, by rw [Nat.pow_zero, Nat.mul_one, Nat.mod_one, Nat.mod_one]⟩
  | succ k ih =>
    obtain ⟨x, hx_odd, hx⟩ := ih
    have h2k : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    have hlt : (a * x) % 2 ^ (k + 1) < 2 ^ (k + 1) := Nat.mod_lt _ (pow2_pos_spf (k + 1))
    have hmodk : ((a * x) % 2 ^ (k + 1)) % 2 ^ k = 1 % 2 ^ k := by
      have hdiv : 2 ^ k ∣ 2 ^ (k + 1) := ⟨2, Nat.pow_succ 2 k⟩
      rw [Nat.mod_mod_of_dvd _ hdiv, hx]
    by_cases hk0 : k = 0
    · subst hk0; exact ⟨1, by decide, by rw [Nat.mul_one]; exact ha⟩
    · have h1lt : 1 < 2 ^ k := by have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 1 ≤ k); omega
      have h1lt' : 1 < 2 ^ (k + 1) := by omega
      rw [Nat.mod_eq_of_lt h1lt] at hmodk
      rw [Nat.mod_eq_of_lt h1lt']
      have hcases : (a * x) % 2 ^ (k + 1) = 1 ∨ (a * x) % 2 ^ (k + 1) = 1 + 2 ^ k := by
        have hdiv := Nat.div_add_mod ((a * x) % 2 ^ (k + 1)) (2 ^ k)
        rw [hmodk] at hdiv
        let qv := ((a * x) % 2 ^ (k + 1)) / 2 ^ k
        have hq_lt : qv < 2 := by
          by_cases hge : 2 ≤ qv
          · have hm := Nat.mul_le_mul_left (2 ^ k) hge
            change 2 ^ k * 2 ≤ 2 ^ k * (((a * x) % 2 ^ (k + 1)) / 2 ^ k) at hm
            omega
          · omega
        have hq : ((a * x) % 2 ^ (k + 1)) / 2 ^ k = 0 ∨ ((a * x) % 2 ^ (k + 1)) / 2 ^ k = 1 := by
          have hgen : ∀ n : Nat, n < 2 → n = 0 ∨ n = 1 := fun n hn => by omega
          exact hgen _ hq_lt
        rcases hq with h0 | h1
        · rw [h0, Nat.mul_zero, Nat.zero_add] at hdiv; left; exact hdiv.symm
        · rw [h1, Nat.mul_one] at hdiv; right; omega
      rcases hcases with h1 | h2
      · exact ⟨x, hx_odd, h1⟩
      · refine ⟨x + 2 ^ k, ?_, ?_⟩
        · have h2ev : 2 ^ k % 2 = 0 := by
            have hdiv : 2 ∣ 2 ^ k := ⟨2 ^ (k - 1), by conv => lhs; rw [show k = (k - 1) + 1 by omega]; rw [Nat.pow_succ, Nat.mul_comm]⟩
            rcases hdiv with ⟨t, ht⟩; rw [ht]; omega
          rw [Nat.add_mod, hx_odd, h2ev]
        · rw [Nat.mul_add, Nat.add_mod, h2]
          have ha2 : a = 2 * (a / 2) + 1 := by omega
          have h2a : (a * 2 ^ k) % 2 ^ (k + 1) = 2 ^ k := by
            rw [ha2, Nat.add_mul, Nat.one_mul,
                show 2 * (a / 2) * 2 ^ k = 2 ^ (k + 1) * (a / 2) by rw [Nat.pow_succ]; ac_rfl,
                Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 2 ^ k < 2 ^ (k + 1))]
          rw [h2a, show 1 + 2 ^ k + 2 ^ k = 1 + 2 ^ (k + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt h1lt']

/-- Elementary `eexp` upper bound: for EVERY `x < 1`, `eexp x ≤ inv (1 - x)` (2 lines from `one_add_le_eexp (-x)`!). -/
theorem eexp_le_inv_one_sub {x : EReal} (hx : x < 1) : eexp x ≤ inv (1 - x) := by
  have h1 : 1 - x ≤ eexp (-x) := by have := one_add_le_eexp (-x); grind
  have hpos : 0 < 1 - x := by grind
  rw [eexp_neg] at h1
  have h2 := inv_le_inv hpos h1
  rwa [inv_inv (ne_of_lt (eexp_pos x)).symm] at h2

/-- Elementary `eexp (-x)` upper bound: for EVERY `0 ≤ x`, `eexp (-x) ≤ inv (1 + x)`! -/
theorem eexp_neg_le_inv_one_add {x : EReal} (hx : 0 ≤ x) : eexp (-x) ≤ inv (1 + x) := by
  rw [eexp_neg]
  exact inv_le_inv (by grind : 0 < 1 + x) (one_add_le_eexp x)

/-- Elementary `eln 2 ≤ 3 / 4` (5 lines via `(23 / 20)^5 > 2`, ZERO power-series unpacking!). -/
theorem eln_two_le_three_quarters : eln 2 ≤ ofNat 3 / ofNat 4 := by
  have h1 : ofNat 23 / ofNat 20 ≤ eexp (ofNat 3 / ofNat 20) := by
    have h23 : ofNat 23 / ofNat 20 = 1 + ofNat 3 / ofNat 20 := by
      have hc20 := mul_inv_cancel (ne_of_lt (ofNat_pos (by decide : 0 < 20))).symm
      have h23e : (ofNat 23 : EReal) = ofNat 20 + ofNat 3 := by rw [← ofNat_add]
      rw [div_eq_mul_inv, div_eq_mul_inv, h23e]; grind
    rw [h23]; exact one_add_le_eexp _
  have h5 := pow_mono_spf (div_nonneg (ofNat_nonneg 23) (ofNat_nonneg 20)) h1 5
  have he5 : (eexp (ofNat 3 / ofNat 20)) ^ 5 = eexp (ofNat 3 / ofNat 4) := by
    rw [← eexp_nat_mul]
    congr 1
    have h20 : (ofNat 20 : EReal) = ofNat 5 * ofNat 4 := by rw [← ofNat_mul]
    have hc5 := mul_inv_cancel (ne_of_lt (ofNat_pos (by decide : 0 < 5))).symm
    have hc4 := mul_inv_cancel (ne_of_lt (ofNat_pos (by decide : 0 < 4))).symm
    rw [div_eq_mul_inv, div_eq_mul_inv, h20, inv_mul_rev]; grind
  rw [he5] at h5
  have h2_le : (2 : EReal) ≤ (ofNat 23 / ofNat 20) ^ 5 := by
    have h20p : (0 : EReal) < ofNat (20 ^ 5) := ofNat_pos (by decide)
    have hpow_div : (ofNat 23 / ofNat 20) ^ 5 = ofNat (23 ^ 5) / ofNat (20 ^ 5) := by
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_pow_spf, ← ofNat_pow_spf 23 5]
      congr 1
      have h1' : ofNat (20 ^ 5) * inv (ofNat 20) ^ 5 = 1 := by
        rw [ofNat_pow_spf, ← mul_pow_spf, mul_inv_cancel (ne_of_lt (ofNat_pos (by decide : 0 < 20))).symm, one_pow_spf]
      have hc := mul_inv_cancel (ne_of_lt h20p).symm
      grind
    rw [hpow_div, le_div_iff h20p]
    have h2e : (2 : EReal) = ofNat 2 := rfl
    rw [h2e, ← ofNat_mul]; exact ofNat_le_iff.mpr (by decide)
  have h2_eexp : (2 : EReal) ≤ eexp (ofNat 3 / ofNat 4) := le_trans h2_le h5
  have hmono := eln_mono (ofNat_pos (by decide : 0 < 2)) h2_eexp
  rwa [eln_eexp] at hmono

theorem eln_two_nonneg : (0 : EReal) ≤ eln 2 := by
  have h := eln_mono zero_lt_one (ofNat_le_iff.mpr (by decide : 1 ≤ 2))
  rwa [eln_one] at h

/-- Smooth quasi-polynomial decay profile parameters (`Q0_exp = 601`, `c_decay = 10^{-6}`). -/
def Q0_exp : Nat := 601
noncomputable def c_decay : EReal := 1 / ofNat 1000000
noncomputable def C_decay : EReal :=
  eexp (c_decay * (ofNat Q0_exp * eln 2) * (ofNat Q0_exp * eln 2))

noncomputable def F_decay (q : Nat) : EReal :=
  if q = 0 then C_decay
  else C_decay * eexp (-(c_decay * eln (ofNat q) * eln (ofNat q)))

theorem c_decay_pos : 0 < c_decay := div_pos zero_lt_one (ofNat_pos (by decide))
theorem C_decay_ge_one : (1 : EReal) ≤ C_decay := by
  unfold C_decay
  have hnn : 0 ≤ c_decay * (ofNat Q0_exp * eln 2) * (ofNat Q0_exp * eln 2) :=
    mul_nonneg (mul_nonneg (le_of_lt c_decay_pos) (mul_nonneg (ofNat_nonneg _) eln_two_nonneg))
      (mul_nonneg (ofNat_nonneg _) eln_two_nonneg)
  have h := one_add_le_eexp (c_decay * (ofNat Q0_exp * eln 2) * (ofNat Q0_exp * eln 2))
  grind

theorem F_decay_pos (q : Nat) : 0 < F_decay q := by
  unfold F_decay; split
  · exact eexp_pos _
  · exact mul_pos (eexp_pos _) (eexp_pos _)

theorem F_decay_nonneg (q : Nat) : 0 ≤ F_decay q := le_of_lt (F_decay_pos q)

theorem F_decay_anti {q1 q2 : Nat} (h1 : 1 ≤ q1) (h12 : q1 ≤ q2) :
    F_decay q2 ≤ F_decay q1 := by
  unfold F_decay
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
  have hm := mul_le_mul_of_nonneg_left hsq (le_of_lt c_decay_pos)
  grind

theorem one_le_F_decay_of_le_pow2 {q : Nat} (hq : 1 ≤ q) (hle : q ≤ 2 ^ Q0_exp) :
    1 ≤ F_decay q := by
  unfold F_decay C_decay
  have hne : q ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  rw [← eexp_add]
  have hln_le : eln (ofNat q) ≤ ofNat Q0_exp * eln 2 := by
    have h1 : eln (ofNat q) ≤ eln (ofNat (2 ^ Q0_exp)) :=
      eln_mono (ofNat_pos (by omega)) (ofNat_le_iff.mpr hle)
    have h2 : eln (ofNat (2 ^ Q0_exp)) = ofNat Q0_exp * eln 2 := by
      have h2e : (2 : EReal) = ofNat 2 := rfl
      have h2p : (0 : EReal) < 2 := ofNat_pos (by decide : 0 < 2)
      rw [ofNat_pow_spf 2 Q0_exp, ← h2e, eln_pow h2p Q0_exp]
    rwa [h2] at h1
  have hl_nn : 0 ≤ eln (ofNat q) := by
    have := eln_mono zero_lt_one (ofNat_le_iff.mpr hq); rwa [eln_one] at this
  have hsq : eln (ofNat q) * eln (ofNat q) ≤ (ofNat Q0_exp * eln 2) * (ofNat Q0_exp * eln 2) :=
    mul_le_mul hln_le hln_le hl_nn (le_trans hl_nn hln_le)
  have hdiff : 0 ≤ c_decay * (ofNat Q0_exp * eln 2) * (ofNat Q0_exp * eln 2) +
      -(c_decay * eln (ofNat q) * eln (ofNat q)) := by
    have hm := mul_le_mul_of_nonneg_left hsq (le_of_lt c_decay_pos); grind
  have h := eexp_mono hdiff
  rwa [eexp_zero] at h

theorem F_decay_ratio_eq {q1 q2 : Nat} (h1 : 1 ≤ q1) (h2 : 1 ≤ q2) :
    F_decay q1 = F_decay q2 * eexp (c_decay * (eln (ofNat q2) - eln (ofNat q1)) * (eln (ofNat q2) + eln (ofNat q1))) := by
  unfold F_decay
  have hne1 : q1 ≠ 0 := by omega
  have hne2 : q2 ≠ 0 := by omega
  simp only [hne1, hne2, ↓reduceIte]
  conv => rhs; rw [EReal.mul_assoc, ← eexp_add]
  congr 2; grind

theorem eln_ofNat_le_bitLen {q : Nat} (hq : 1 ≤ q) :
    eln (ofNat q) ≤ ofNat (bitLenNat q) * (ofNat 3 / ofNat 4) := by
  have hlt : q ≤ 2 ^ bitLenNat q := Nat.le_of_lt (lt_pow2_bitLenNat q)
  have h1 : eln (ofNat q) ≤ eln (ofNat (2 ^ bitLenNat q)) :=
    eln_mono (ofNat_pos (by omega)) (ofNat_le_iff.mpr hlt)
  have h2e : (2 : EReal) = ofNat 2 := rfl
  have h2p : (0 : EReal) < 2 := ofNat_pos (by decide : 0 < 2)
  rw [ofNat_pow_spf 2 (bitLenNat q), ← h2e, eln_pow h2p] at h1
  exact le_trans h1 (mul_le_mul_of_nonneg_left eln_two_le_three_quarters (ofNat_nonneg _))

/-! ### Part 1: Sign Symmetry (`M_bound_neg_mod`) & Regimes 1, 2a, 2b -/

/-- Exact `modDist` negation symmetry: `modDist M (M - u % M) = modDist M u`! -/
theorem modDist_neg_mod {M : Nat} (hM : 1 ≤ M) (u : Nat) :
    modDist M (M - u % M) = modDist M u := by
  unfold modDist
  by_cases h0 : u % M = 0
  · rw [h0, Nat.sub_zero, Nat.mod_self]; simp
  · have hlt : u % M < M := Nat.mod_lt u (by omega)
    have hlt' : M - u % M < M := by omega
    rw [Nat.mod_eq_of_lt hlt', show M - (M - u % M) = u % M by omega, Nat.min_comm]

theorem modDist_mul_neg_mod {M : Nat} (hM : 1 ≤ M) (a u : Nat) :
    modDist M (a * (M - u % M)) = modDist M (a * u) := by
  have hsum : (a * (M - u % M) + a * u) % M = 0 := by
    have hlt : u % M ≤ M := Nat.le_of_lt (Nat.mod_lt u (by omega))
    have h1 : (a * (M - u % M) + a * (u % M)) % M = 0 := by
      rw [← Nat.mul_add, show M - u % M + u % M = M by omega, Nat.mul_mod_left]
    have hmod : (a * u) % M = (a * (u % M)) % M := by
      rw [Nat.mul_mod a u, Nat.mul_mod a (u % M), Nat.mod_mod]
    rw [Nat.add_mod, hmod, ← Nat.add_mod]
    exact h1
  have hmod_eq : (a * (M - u % M)) % M = (M - (a * u) % M) % M := by
    have hltA := Nat.mod_lt (a * (M - u % M)) (by omega : 0 < M)
    have hltB := Nat.mod_lt (a * u) (by omega : 0 < M)
    rw [Nat.add_mod] at hsum
    by_cases hB0 : (a * u) % M = 0
    · rw [hB0, Nat.add_zero, Nat.mod_mod] at hsum
      rw [hsum, hB0, Nat.sub_zero, Nat.mod_self]
    · have hlt' : M - (a * u) % M < M := by omega
      rw [Nat.mod_eq_of_lt hlt']
      by_cases hA0 : (a * (M - u % M)) % M = 0
      · rw [hA0, Nat.zero_add, Nat.mod_mod] at hsum; omega
      · have hsum_lt : (a * (M - u % M)) % M + (a * u) % M < 2 * M := by omega
        have hsum_pos : 0 < (a * (M - u % M)) % M + (a * u) % M := by omega
        by_cases hge : M ≤ (a * (M - u % M)) % M + (a * u) % M
        · have hsub : ((a * (M - u % M)) % M + (a * u) % M) % M =
              (a * (M - u % M)) % M + (a * u) % M - M := by
            have heq : (a * (M - u % M)) % M + (a * u) % M =
                ((a * (M - u % M)) % M + (a * u) % M - M) + M := by omega
            conv => lhs; rw [heq, Nat.add_mod_right]
            exact Nat.mod_eq_of_lt (by omega)
          rw [hsub] at hsum; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hsum; omega
  unfold modDist
  rw [hmod_eq]
  exact modDist_neg_mod hM (a * u)

theorem pairCap_neg_mod (n s ξ : Nat) :
    pairCap n s (3 ^ n - ξ % 3 ^ n) = pairCap n s ξ := by
  unfold pairCap
  have hmd := modDist_mul_neg_mod (pow3_pos_spf n) ((inv2Pow3 (n - 1)) ^ s) ξ
  simp only [hmd]

theorem B_pair_neg_mod (q r ξ : Nat) :
    B_pair q r (3 ^ (2 * q) - ξ % 3 ^ (2 * q)) = B_pair q r ξ := by
  induction q generalizing r ξ with
  | zero => rfl
  | succ q ih =>
    unfold B_pair
    apply sumRangeR_congr; intro s _
    have hM : 3 ^ (2 * (q + 1)) = 3 ^ (2 * q + 2) := rfl
    rw [hM, pairCap_neg_mod]
    congr 1
    let c := inv2Pow3 (2 * q + 1)
    have hdiv : 3 ^ (2 * q) ∣ 3 ^ (2 * q + 2) := ⟨9, by rw [Nat.pow_succ, Nat.pow_succ]; grind⟩
    -- Show `(c^(s+1) * (3^(2*q+2) - ξ % 3^(2*q+2))) % 3^(2*q) = (3^(2*q) - (c^(s+1) * ξ) % 3^(2*q)) % 3^(2*q)`!
    have hsum0 : (c ^ (s + 1) * (3 ^ (2 * q + 2) - ξ % 3 ^ (2 * q + 2)) + c ^ (s + 1) * ξ) % 3 ^ (2 * q) = 0 := by
      have h1 : (c ^ (s + 1) * (3 ^ (2 * q + 2) - ξ % 3 ^ (2 * q + 2)) + c ^ (s + 1) * ξ) % 3 ^ (2 * q + 2) = 0 := by
        have hlt : ξ % 3 ^ (2 * q + 2) ≤ 3 ^ (2 * q + 2) := Nat.le_of_lt (Nat.mod_lt ξ (pow3_pos_spf _))
        have hmod : (c ^ (s + 1) * ξ) % 3 ^ (2 * q + 2) =
            (c ^ (s + 1) * (ξ % 3 ^ (2 * q + 2))) % 3 ^ (2 * q + 2) := by
          rw [Nat.mul_mod (c ^ (s + 1)) ξ, Nat.mul_mod (c ^ (s + 1)) (ξ % 3 ^ (2 * q + 2)), Nat.mod_mod]
        rw [Nat.add_mod, hmod, ← Nat.add_mod, ← Nat.mul_add,
            show 3 ^ (2 * q + 2) - ξ % 3 ^ (2 * q + 2) + ξ % 3 ^ (2 * q + 2) = 3 ^ (2 * q + 2) by omega,
            Nat.mul_mod_left]
      have h2 := Nat.mod_mod_of_dvd (c ^ (s + 1) * (3 ^ (2 * q + 2) - ξ % 3 ^ (2 * q + 2)) + c ^ (s + 1) * ξ) hdiv
      rw [h1, Nat.zero_mod] at h2; exact h2.symm
    have hmod_eq : (c ^ (s + 1) * (3 ^ (2 * q + 2) - ξ % 3 ^ (2 * q + 2))) % 3 ^ (2 * q) =
        (3 ^ (2 * q) - (c ^ (s + 1) * ξ) % 3 ^ (2 * q)) % 3 ^ (2 * q) := by
      let M0 := 3 ^ (2 * q)
      have hM0 : 0 < M0 := pow3_pos_spf (2 * q)
      let A := (c ^ (s + 1) * (3 ^ (2 * q + 2) - ξ % 3 ^ (2 * q + 2))) % M0
      let B0 := (c ^ (s + 1) * ξ) % M0
      have hltA : A < M0 := Nat.mod_lt _ hM0
      have hltB : B0 < M0 := Nat.mod_lt _ hM0
      have hsum0' : (A + B0) % M0 = 0 := by
        change ((c ^ (s + 1) * (3 ^ (2 * q + 2) - ξ % 3 ^ (2 * q + 2))) % M0 + (c ^ (s + 1) * ξ) % M0) % M0 = 0
        rw [← Nat.add_mod]; exact hsum0
      change A = (M0 - B0) % M0
      by_cases hB0 : B0 = 0
      · rw [hB0, Nat.add_zero, Nat.mod_eq_of_lt hltA] at hsum0'
        rw [hsum0', hB0, Nat.sub_zero, Nat.mod_self]
      · have hlt' : M0 - B0 < M0 := by omega
        rw [Nat.mod_eq_of_lt hlt']
        by_cases hA0 : A = 0
        · rw [hA0, Nat.zero_add, Nat.mod_eq_of_lt hltB] at hsum0'; omega
        · by_cases hge : M0 ≤ A + B0
          · have hsub : (A + B0) % M0 = A + B0 - M0 := by
              have heq : A + B0 = (A + B0 - M0) + M0 := by omega
              conv => lhs; rw [heq, Nat.add_mod_right]
              exact Nat.mod_eq_of_lt (by omega)
            rw [hsub] at hsum0'; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at hsum0'; omega
    rw [← B_pair_mod q (r - 1 - s), hmod_eq, B_pair_mod, ih]

/-- **Exact Negation Symmetry of `M_bound`**: allows WLOG assuming `1 ≤ r`, `2 * r < 3^(2*q)`! -/
theorem M_bound_neg_mod (q R ξ : Nat) :
    M_bound q R (3 ^ (2 * q) - ξ % 3 ^ (2 * q)) = M_bound q R ξ := by
  unfold M_bound
  exact sumRangeR_congr fun r _ => by rw [B_pair_neg_mod]

/-- Exact coprimality to 3 under multiplication by `inv2Pow3`. -/
theorem inv2Pow3_not_dvd3 (k : Nat) : inv2Pow3 k % 3 ≠ 0 := by
  have h := two_mul_inv2Pow3_mod k
  have hdiv : 3 ∣ 3 ^ (k + 1) := ⟨3 ^ k, by rw [Nat.pow_succ, Nat.mul_comm]⟩
  have hmod3 := Nat.mod_mod_of_dvd (2 * inv2Pow3 k) hdiv
  rw [h] at hmod3
  have h13 : 1 % 3 = 1 := rfl
  rw [h13] at hmod3
  intro h0
  rw [Nat.mul_mod, h0] at hmod3
  omega

theorem pow_inv2Pow3_mul_not_dvd3 {k s ξ : Nat} (hξ : ξ % 3 ≠ 0) :
    ((inv2Pow3 k) ^ s * ξ) % 3 ≠ 0 := by
  have hc := inv2Pow3_not_dvd3 k
  have hpow : ∀ e, ((inv2Pow3 k) ^ e) % 3 ≠ 0 := fun e => by
    induction e with
    | zero => simp
    | succ e ihe =>
      rw [Nat.pow_succ, Nat.mul_mod]
      have h1 : (inv2Pow3 k ^ e) % 3 = 1 ∨ (inv2Pow3 k ^ e) % 3 = 2 := by omega
      have h2 : inv2Pow3 k % 3 = 1 ∨ inv2Pow3 k % 3 = 2 := by omega
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] <;> decide
  rw [Nat.mul_mod]
  have h1 : ((inv2Pow3 k) ^ s) % 3 = 1 ∨ ((inv2Pow3 k) ^ s) % 3 = 2 := by have := hpow s; omega
  have h2 : ξ % 3 = 1 ∨ ξ % 3 = 2 := by omega
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] <;> decide

/-- Exact multiplication by `c = inv2Pow3 (n - 1)` on an odd/even residue `u < M = 3^n`. -/
theorem inv2Pow3_mul_even_mod {n : Nat} (hn : 1 ≤ n) (u : Nat) :
    (inv2Pow3 (n - 1) * (2 * u)) % 3 ^ n = u % 3 ^ n := by
  have hn1 : (n - 1) + 1 = n := by omega
  have h2c : (2 * inv2Pow3 (n - 1)) % 3 ^ n = 1 := by
    have h := two_mul_inv2Pow3_mod (n - 1); rwa [hn1] at h
  rw [show inv2Pow3 (n - 1) * (2 * u) = (2 * inv2Pow3 (n - 1)) * u by ac_rfl,
      Nat.mul_mod, h2c, Nat.one_mul, Nat.mod_mod]

theorem inv2Pow3_pow_mul_pow2_mod {n : Nat} (hn : 1 ≤ n) (s u : Nat) :
    ((inv2Pow3 (n - 1)) ^ s * (2 ^ s * u)) % 3 ^ n = u % 3 ^ n := by
  induction s generalizing u with
  | zero => simp
  | succ s ih =>
    have hrew : inv2Pow3 (n - 1) ^ (s + 1) * (2 ^ (s + 1) * u) =
        inv2Pow3 (n - 1) ^ s * (2 ^ s * (inv2Pow3 (n - 1) * (2 * u))) := by
      rw [Nat.pow_succ, Nat.pow_succ]; ac_rfl
    rw [hrew, ih, inv2Pow3_mul_even_mod hn u]

theorem inv2Pow3_mul_odd_mod {n : Nat} (hn : 1 ≤ n) {r0 : Nat} (hr0_odd : r0 % 2 = 1)
    (hr0_lt : r0 < 3 ^ n) :
    (inv2Pow3 (n - 1) * r0) % 3 ^ n = (3 ^ n + r0) / 2 := by
  let M := 3 ^ n
  have hModd : M % 2 = 1 := by
    dsimp only [M]; clear hn hr0_odd hr0_lt
    induction n with | zero => decide | succ k ih => rw [Nat.pow_succ, Nat.mul_mod, ih]
  have h2y : 2 * ((M + r0) / 2) = M + r0 := by omega
  have hylt : (M + r0) / 2 < M := by omega
  have h2eq : (2 * ((M + r0) / 2)) % M = r0 % M := by
    rw [h2y, Nat.add_mod_left]
  have h1 := inv2Pow3_mul_even_mod hn ((M + r0) / 2)
  rw [Nat.mul_mod (inv2Pow3 (n - 1)), h2eq, ← Nat.mul_mod] at h1
  rw [h1, Nat.mod_eq_of_lt hylt]

/-- **Helper**: single-term saving in `sumRangeR R (fun s => (1/2)^(s+1) * pairCap n s ξ)`!
    If at a specific `s0 : Nat`, `pairCap n s0 ξ ≤ ofNat s0 - δ` (`0 ≤ δ`) and `s0 < R`,
    then `sumRangeR R (fun s => (1/2)^(s+1) * pairCap n s ξ) ≤ 1 - (1/2)^(s0+1) * δ`!
    Even better, works for ALL `R : Nat` (if `R ≤ s0`, the tail missing `s0` ALREADY saves `(1/2)^(s0+1) * s0 ≥ (1/2)^(s0+1) * δ`!!)! -/
theorem sumRangeR_pairCap_saving {n s0 R ξ : Nat} {δ : EReal}
    (_hδ_nn : 0 ≤ δ) (hδ_le : δ ≤ ofNat s0)
    (hcap : pairCap n s0 ξ ≤ ofNat s0 - δ) :
    sumRangeR R (fun s => ((1 : EReal) / 2) ^ (s + 1) * pairCap n s ξ) ≤
      1 - ((1 : EReal) / 2) ^ (s0 + 1) * δ := by
  by_cases hsR : s0 < R
  · have hle : sumRangeR R (fun s => ((1 : EReal) / 2) ^ (s + 1) * pairCap n s ξ) +
        ((1 : EReal) / 2) ^ (s0 + 1) * δ ≤
        sumRangeR R (fun s => ((1 : EReal) / 2) ^ (s + 1) * ofNat s) := by
      have hterm : ((1 : EReal) / 2) ^ (s0 + 1) * δ =
          sumRangeR R (fun s => if s = s0 then ((1 : EReal) / 2) ^ (s0 + 1) * δ else 0) := by
        have hsp : R = s0 + (1 + (R - s0 - 1)) := by omega
        conv => rhs; arg 1; rw [hsp]
        rw [sumRangeR_append_spf, sumRangeR_append_spf, sumRangeR_succ, sumRangeR_zero, EReal.zero_add]
        have h1 : sumRangeR s0 (fun s => if s = s0 then ((1 : EReal) / 2) ^ (s0 + 1) * δ else 0) = 0 := by
          have hz : ∀ s, s < s0 → (if s = s0 then ((1 : EReal) / 2) ^ (s0 + 1) * δ else 0) = 0 := fun s hs => by
            have hne : s ≠ s0 := by omega
            simp only [hne, ↓reduceIte]
          rw [sumRangeR_congr hz, sumRangeR_zero_fn]
        have h2 : sumRangeR (R - s0 - 1) (fun i => if s0 + (1 + i) = s0 then ((1 : EReal) / 2) ^ (s0 + 1) * δ else 0) = 0 := by
          have hz : ∀ i, i < R - s0 - 1 → (if s0 + (1 + i) = s0 then ((1 : EReal) / 2) ^ (s0 + 1) * δ else 0) = 0 := fun i _ => by
            have hne : s0 + (1 + i) ≠ s0 := by omega
            simp only [hne, ↓reduceIte]
          rw [sumRangeR_congr hz, sumRangeR_zero_fn]
        rw [h1, h2, EReal.zero_add, EReal.add_zero]
        simp only [Nat.add_zero, ↓reduceIte]
      rw [hterm, ← sumRangeR_add]
      apply sumRangeR_le; intro s _
      by_cases heq : s = s0
      · subst heq; simp only [↓reduceIte]
        have hm := mul_le_mul_of_nonneg_left hcap (pow_nonneg_spf half_nonneg_spf (s + 1))
        grind
      · simp only [heq, ↓reduceIte, EReal.add_zero]
        exact mul_le_mul_of_nonneg_left (pairCap_le_ofNat n s ξ) (pow_nonneg_spf half_nonneg_spf (s + 1))
    have h1 := le_trans hle (sumRangeR_pair_prob_le_one R)
    grind
  · -- `R ≤ s0`: the sum `sumRangeR (s0 + 1)` splits into `sumRangeR R` + missing terms including `s0`!
    have hle1 : sumRangeR R (fun s => ((1 : EReal) / 2) ^ (s + 1) * pairCap n s ξ) ≤
        sumRangeR s0 (fun s => ((1 : EReal) / 2) ^ (s + 1) * ofNat s) := by
      refine le_trans (sumRangeR_le fun s _ =>
        mul_le_mul_of_nonneg_left (pairCap_le_ofNat n s ξ) (pow_nonneg_spf half_nonneg_spf (s + 1))) ?_
      exact sumRangeR_mono_len_spf (by omega) fun s _ => mul_nonneg (pow_nonneg_spf half_nonneg_spf (s + 1)) (ofNat_nonneg s)
    have hprob := sumRangeR_pair_prob_le_one (s0 + 1)
    rw [sumRangeR_succ] at hprob
    have hδm := mul_le_mul_of_nonneg_left hδ_le (pow_nonneg_spf half_nonneg_spf (s0 + 1))
    grind

/-- **Regime 1 (`M_bound_regime1`)**:
    For `1 ≤ q`, `1 ≤ r`, `2 * r < 3^(2*q)`, `r % 3 ≠ 0`, and `(r % 4 ≠ 0 ∨ 4 * r ≥ 3^(2*q))`:
    if `∀ ξ', ξ' % 3 ≠ 0 → M_bound (q - 1) R ξ' ≤ B` (`0 ≤ B`), then
      `M_bound q R r ≤ (ofNat 2047 / ofNat 2048) * B`! -/
theorem M_bound_regime1 {q R r : Nat} {B : EReal} (hq : 1 ≤ q) (hr1 : 1 ≤ r)
    (hr2 : 2 * r < 3 ^ (2 * q)) (hr3 : r % 3 ≠ 0)
    (hgood : r % 4 ≠ 0 ∨ 4 * r ≥ 3 ^ (2 * q))
    (hB : 0 ≤ B) (hIH : ∀ ξ', ξ' % 3 ≠ 0 → M_bound (q - 1) R ξ' ≤ B) :
    M_bound q R r ≤ (ofNat 2047 / ofNat 2048) * B := by
  let M := 3 ^ (2 * q)
  have hModd : M % 2 = 1 := by
    dsimp only [M]; clear hq hr1 hr2 hr3 hgood hIH
    induction (2 * q) with | zero => decide | succ k ih => rw [Nat.pow_succ, Nat.mul_mod, ih]
  have h2q : 2 * (q - 1) + 2 = 2 * q := by omega
  have h2q1 : 2 * (q - 1) + 1 = 2 * q - 1 := by omega
  let c := inv2Pow3 (2 * q - 1)
  -- Show `16 * modDist M (c ^ 2 * r) ≥ M` in ALL 3 subcases!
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
      · -- `r = 2 * r0` with `r0` odd and `4 * r0 < M`!
        let r0 := r / 2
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
      · -- `r` odd (`r < M / 2`)!
        have hr_odd : r % 2 = 1 := by omega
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
            rw [hc2]
            conv => lhs; rw [h2y1]
            rw [inv2Pow3_mul_even_mod (by omega : 1 ≤ 2 * q) (y1 / 2),
                Nat.mod_eq_of_lt (by omega)]
          unfold modDist; rw [hmod]
          have hmin : min (y1 / 2) (M - y1 / 2) = y1 / 2 := by dsimp only [y1]; omega
          rw [hmin]; dsimp only [y1]; omega
        · have hy1_odd : y1 % 2 = 1 := by omega
          have hmod : (c ^ 2 * r) % M = (M + y1) / 2 := by
            rw [hc2, inv2Pow3_mul_odd_mod (by omega : 1 ≤ 2 * q) hy1_odd hy1_lt]
          unfold modDist; rw [hmod]
          have hmin : min ((M + y1) / 2) (M - (M + y1) / 2) = M - (M + y1) / 2 := by dsimp only [y1]; omega
          rw [hmin]; dsimp only [y1]; omega
  -- Hence `pairCap (2 * q) 2 r ≤ 511 / 256 = 2 - 1 / 256`!
  have hcap2 : pairCap (2 * q) 2 r ≤ ofNat 2 - 1 / ofNat 256 := by
    have h511 : ofNat 511 / ofNat 256 = ofNat 2 - 1 / ofNat 256 := by
      have hc := mul_inv_cancel (ne_of_lt (ofNat_pos (by decide : 0 < 256))).symm
      have h512 : (ofNat 2 : EReal) * ofNat 256 = ofNat 511 + 1 := by
        rw [← ofNat_mul, ← ofNat_one, ← ofNat_add]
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
  -- Apply `M_bound_step_le` + `hIH` + `sumRangeR_pairCap_saving`!
  have hstep := M_bound_step_le (q - 1) R r
  rw [show q - 1 + 1 = q by omega, h2q, h2q1] at hstep
  refine le_trans hstep ?_
  have h1 : sumRangeR R (fun s => ((1 : EReal) / 2) ^ (s + 1) * pairCap (2 * q) s r *
        M_bound (q - 1) R (c ^ (s + 1) * r)) ≤
      sumRangeR R (fun s => ((1 : EReal) / 2) ^ (s + 1) * pairCap (2 * q) s r) * B := by
    rw [← sumRangeR_mul_right_spf]
    apply sumRangeR_le; intro s _
    exact mul_le_mul_of_nonneg_left (hIH _ (pow_inv2Pow3_mul_not_dvd3 hr3))
      (mul_nonneg (pow_nonneg_spf half_nonneg_spf (s + 1)) (pairCap_nonneg _ _ _))
  refine le_trans h1 ?_
  have hsav := sumRangeR_pairCap_saving (n := 2 * q) (s0 := 2) (R := R) (ξ := r) (δ := 1 / ofNat 256)
    (div_nonneg (le_of_lt zero_lt_one) (ofNat_nonneg 256))
    (by rw [div_le_iff (ofNat_pos (by decide : 0 < 256)), ← ofNat_mul]; exact ofNat_le_iff.mpr (by decide))
    hcap2
  have h2047 : 1 - ((1 : EReal) / 2) ^ (2 + 1) * (1 / ofNat 256) = ofNat 2047 / ofNat 2048 := by
    have h2e : (2 : EReal) = ofNat 2 := rfl
    have h8 : ((1 : EReal) / 2) ^ (2 + 1) = 1 / ofNat 8 := by
      have hc2 : (2 : EReal) * inv 2 = 1 := mul_inv_cancel (ne_of_lt (ofNat_pos (by decide : 0 < 2))).symm
      have hc8 := mul_inv_cancel (ne_of_lt (ofNat_pos (by decide : 0 < 8))).symm
      have h8e : (ofNat 8 : EReal) = 2 * 2 * 2 := by rw [h2e, ← ofNat_mul, ← ofNat_mul]
      change ((1 * ((1 : EReal) / 2)) * ((1 : EReal) / 2)) * ((1 : EReal) / 2) = _
      rw [div_eq_mul_inv, div_eq_mul_inv, h8e, inv_mul_rev, inv_mul_rev]; grind
    have h2048 : (ofNat 2048 : EReal) = ofNat 8 * ofNat 256 := by rw [← ofNat_mul]
    have h2047e : (ofNat 2048 : EReal) = ofNat 2047 + 1 := by rw [← ofNat_one, ← ofNat_add]
    have hc8 := mul_inv_cancel (ne_of_lt (ofNat_pos (by decide : 0 < 8))).symm
    have hc256 := mul_inv_cancel (ne_of_lt (ofNat_pos (by decide : 0 < 256))).symm
    rw [h8, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, h2048, inv_mul_rev]
    rw [h2048] at h2047e; grind
  rw [h2047] at hsav
  exact mul_le_mul_of_nonneg_right hsav hB

/-- **Regime 2a (`M_bound_regime2a`)**:
    For `1 ≤ q`, `1 ≤ r`, `4 * r < 3^(2*q)`, `r % 3 ≠ 0`, `2 ≤ v2Nat r`, `v2Nat r < 200`:
    if `∀ ξ', ξ' % 3 ≠ 0 → M_bound (q - 1) R ξ' ≤ B` (`0 ≤ B`), then
      `M_bound q R r ≤ (1 - 1 / ofNat (2 ^ 205)) * B`! -/
theorem M_bound_regime2a {q R r : Nat} {B : EReal} (hq : 1 ≤ q) (hr1 : 1 ≤ r)
    (hr4 : 4 * r < 3 ^ (2 * q)) (hr3 : r % 3 ≠ 0)
    (hD2 : 2 ≤ v2Nat r) (hD200 : v2Nat r < 200)
    (hB : 0 ≤ B) (hIH : ∀ ξ', ξ' % 3 ≠ 0 → M_bound (q - 1) R ξ' ≤ B) :
    M_bound q R r ≤ (1 - 1 / ofNat (2 ^ 205)) * B := by
  let M := 3 ^ (2 * q)
  let D := v2Nat r
  obtain ⟨r0, hr0_odd, hr_eq⟩ := v2Nat_factor hr1
  have hModd : M % 2 = 1 := by
    dsimp only [M]; clear hq hr1 hr4 hr3 hD2 hD200 hIH r0 hr0_odd hr_eq
    induction (2 * q) with | zero => decide | succ k ih => rw [Nat.pow_succ, Nat.mul_mod, ih]
  have h2q : 2 * (q - 1) + 2 = 2 * q := by omega
  have h2q1 : 2 * (q - 1) + 1 = 2 * q - 1 := by omega
  let c := inv2Pow3 (2 * q - 1)
  have h4r0 : 16 * r0 < M := by
    have h4le : 4 ≤ 2 ^ D := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hD2
    have hm := Nat.mul_le_mul_right r0 h4le
    have : 4 * r0 ≤ r := by rw [hr_eq]; exact hm
    omega
  -- At `s0 = D + 1 ≥ 3`: `(c^(D+1) * r) % M = (M + r0) / 2`, so `16 * modDist ≥ 7 * M`!
  have h16d : 16 * modDist M (c ^ (D + 1) * r) ≥ 7 * M := by
    have hmod : (c ^ (D + 1) * r) % M = (M + r0) / 2 := by
      have h1 : c ^ (D + 1) * r = c * (c ^ D * (2 ^ D * r0)) := by
        rw [hr_eq, Nat.pow_succ]; ac_rfl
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
  have hstep := M_bound_step_le (q - 1) R r
  rw [show q - 1 + 1 = q by omega, h2q, h2q1] at hstep
  refine le_trans hstep ?_
  have h1 : sumRangeR R (fun s => ((1 : EReal) / 2) ^ (s + 1) * pairCap (2 * q) s r *
        M_bound (q - 1) R (c ^ (s + 1) * r)) ≤
      sumRangeR R (fun s => ((1 : EReal) / 2) ^ (s + 1) * pairCap (2 * q) s r) * B := by
    rw [← sumRangeR_mul_right_spf]
    apply sumRangeR_le; intro s _
    exact mul_le_mul_of_nonneg_left (hIH _ (pow_inv2Pow3_mul_not_dvd3 hr3))
      (mul_nonneg (pow_nonneg_spf half_nonneg_spf (s + 1)) (pairCap_nonneg _ _ _))
  refine le_trans h1 ?_
  have hD2' : 2 ≤ D := hD2
  have hD200' : D < 200 := hD200
  have hsav := sumRangeR_pairCap_saving (n := 2 * q) (s0 := D + 1) (R := R) (ξ := r) (δ := 1 / ofNat 8)
    (div_nonneg (le_of_lt zero_lt_one) (ofNat_nonneg 8))
    (by rw [div_le_iff (ofNat_pos (by decide : 0 < 8)), ← ofNat_mul, ← ofNat_one]; exact ofNat_le_iff.mpr (by dsimp only [D]; omega))
    hcapD
  have hpow_ge : 1 / ofNat (2 ^ 205) ≤ ((1 : EReal) / 2) ^ (D + 1 + 1) * (1 / ofNat 8) := by
    have hpow_eq : ((1 : EReal) / 2) ^ (D + 1 + 1) * (1 / ofNat 8) = 1 / ofNat (2 ^ (D + 5)) := by
      have h2e : (2 : EReal) = ofNat 2 := rfl
      have hc2 : (2 : EReal) * inv 2 = 1 := mul_inv_cancel (ne_of_lt (ofNat_pos (by decide : 0 < 2))).symm
      have h8 : (ofNat 8 : EReal) = ofNat (2 ^ 3) := rfl
      have hhalf_pow : ∀ k, ((1 : EReal) / 2) ^ k = inv (ofNat (2 ^ k)) := fun k => by
        have hkp : (0 : EReal) < ofNat (2 ^ k) := ofNat_pos (pow2_pos_spf k)
        have h1' : ofNat (2 ^ k) * ((1 : EReal) / 2) ^ k = 1 := by
          rw [ofNat_pow_spf 2 k, ← mul_pow_spf, div_eq_mul_inv, ← h2e, EReal.one_mul, hc2, one_pow_spf]
        have hc := mul_inv_cancel (ne_of_lt hkp).symm
        grind
      rw [hhalf_pow, h8, div_eq_mul_inv (1 : EReal), div_eq_mul_inv (1 : EReal), EReal.one_mul, EReal.one_mul,
          ← inv_mul_rev, ← ofNat_mul, ← Nat.pow_add, show 3 + (D + 1 + 1) = D + 5 by omega]
    rw [hpow_eq, div_eq_mul_inv, div_eq_mul_inv, EReal.one_mul, EReal.one_mul]
    exact inv_le_inv (ofNat_pos (pow2_pos_spf (D + 5)))
      (ofNat_le_iff.mpr (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : D + 5 ≤ 205)))
  have hcoef : sumRangeR R (fun s => ((1 : EReal) / 2) ^ (s + 1) * pairCap (2 * q) s r) ≤
      1 - 1 / ofNat (2 ^ 205) := by grind
  exact mul_le_mul_of_nonneg_right hcoef hB

/-- Helper: exact geometric-sum saving when `a = 0` saves `δ` (`∑_{a < R} (1/2)^(a+1) f a`). -/
private theorem sumRangeR_geom_save0 {R : Nat} {f : Nat → EReal} {B δ : EReal}
    (hB : 0 ≤ B) (hδ_nn : 0 ≤ δ) (hδ_le : δ ≤ 1)
    (hf : ∀ a, a < R → f a ≤ B)
    (hf0 : f 0 ≤ (1 - δ) * B) :
    sumRangeR R (fun a => ((1 : EReal) / 2) ^ (a + 1) * f a) ≤ (1 - ((1 : EReal) / 2) * δ) * B := by
  cases R with
  | zero =>
    rw [sumRangeR_zero]
    have h2 : (1 : EReal) / 2 * δ ≤ 1 := by
      have h2p : (0 : EReal) < 2 := ofNat_pos (by decide : 0 < 2)
      have hhalf : (1 : EReal) / 2 ≤ 1 := by
        rw [div_le_iff h2p, EReal.one_mul]; exact ofNat_le_iff.mpr (by decide)
      have := mul_le_mul hhalf hδ_le hδ_nn (le_of_lt zero_lt_one); rwa [EReal.mul_one] at this
    exact mul_nonneg (by grind) hB
  | succ R' =>
    rw [show R' + 1 = 1 + R' by omega, sumRangeR_append_spf, sumRangeR_succ, sumRangeR_zero, EReal.zero_add]
    have h0 : ((1 : EReal) / 2) ^ (0 + 1) * f 0 ≤ ((1 : EReal) / 2) * ((1 - δ) * B) := by
      change (1 * ((1 : EReal) / 2)) * f 0 ≤ _; rw [EReal.one_mul]
      exact mul_le_mul_of_nonneg_left hf0 half_nonneg_spf
    have hrest : sumRangeR R' (fun i => ((1 : EReal) / 2) ^ (1 + i + 1) * f (1 + i)) ≤ ((1 : EReal) / 2) * B := by
      have h1 : sumRangeR R' (fun i => ((1 : EReal) / 2) ^ (1 + i + 1) * f (1 + i)) ≤
          ((1 : EReal) / 2) * (sumRangeR R' (fun i => ((1 : EReal) / 2) ^ (i + 1)) * B) := by
        rw [← sumRangeR_mul_right_spf, ← sumRangeR_mul_left]
        apply sumRangeR_le; intro i hi
        have hpow : ((1 : EReal) / 2) ^ (1 + i + 1) = ((1 : EReal) / 2) * ((1 : EReal) / 2) ^ (i + 1) := by
          rw [show 1 + i + 1 = 1 + (i + 1) by omega, pow_add_spf]
          have h1p : ((1 : EReal) / 2) ^ 1 = (1 : EReal) / 2 := by
            change (1 : EReal) * ((1 : EReal) / 2) = _; rw [EReal.one_mul]
          rw [h1p]
        rw [hpow, EReal.mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hf (1 + i) (by omega)) (pow_nonneg_spf half_nonneg_spf (i + 1)))
          half_nonneg_spf
      refine le_trans h1 ?_
      have hg := mul_le_mul_of_nonneg_right (sumRangeR_geom_half_le_one R') hB
      rw [EReal.one_mul] at hg
      exact mul_le_mul_of_nonneg_left hg half_nonneg_spf
    have hcomb := EReal.add_le_add h0 hrest
    have hR : ((1 : EReal) / 2) * ((1 - δ) * B) + ((1 : EReal) / 2) * B = (1 - ((1 : EReal) / 2) * δ) * B := by
      have hc2 : (2 : EReal) * inv 2 = 1 := mul_inv_cancel (ne_of_lt (ofNat_pos (by decide : 0 < 2))).symm
      rw [div_eq_mul_inv]; grind
    rwa [hR] at hcomb

/-- **Regime 2b (`M_bound_regime2b`)**:
    For `q > 2 ^ Q0_exp`, `1 ≤ r`, `4 * r < 3^(2*q)`, `r % 3 ≠ 0`, `200 ≤ D := v2Nat r`, `D * D < q`:
    if `∀ q' < q, ∀ ξ', ξ' % 3 ≠ 0 → M_bound q' R ξ' ≤ F_decay q'`, then
      `M_bound q R r ≤ (ofNat 16383 / ofNat 16384) * F_decay (q - D / 2 - 2)`! -/
theorem M_bound_regime2b {q R r : Nat} (_hq : 2 ^ Q0_exp < q) (hr1 : 1 ≤ r)
    (hr4 : 4 * r < 3 ^ (2 * q)) (hr3 : r % 3 ≠ 0)
    (hD200 : 200 ≤ v2Nat r) (hDsq : v2Nat r * v2Nat r < q)
    (hIH : ∀ q', q' < q → ∀ ξ', ξ' % 3 ≠ 0 → M_bound q' R ξ' ≤ F_decay q') :
    M_bound q R r ≤ (ofNat 16383 / ofNat 16384) * F_decay (q - v2Nat r / 2 - 2) := by
  let D := v2Nat r
  let D' := D - 2
  let c := inv2Pow3 (2 * q - 1)
  obtain ⟨r0, hr0_odd, hr_eq⟩ := v2Nat_factor hr1
  have hr0_not3 : r0 % 3 ≠ 0 := by
    intro h0; apply hr3; rw [hr_eq, Nat.mul_mod, h0]; simp
  have hq_big : D + 10 < q := by
    have hD2 : 200 ≤ D := hD200
    have hDsq' : D * D < q := hDsq
    have h1 : D * 200 ≤ D * D := Nat.mul_le_mul_left D hD2
    omega
  let B := F_decay (q - D / 2 - 2)
  have hB_nn : 0 ≤ B := F_decay_nonneg _
  -- Step 1: Every `k ≤ D'` satisfies `Phi_unroll q R c r k D' ≤ B`!
  have hPhi_all : ∀ k, k < D' + 1 → Phi_unroll q R c r k D' ≤ B := fun k hk => by
    have hq_k : q - k / 2 - 1 ≥ q - D / 2 - 2 := by omega
    have hq_k1 : 1 ≤ q - D / 2 - 2 := by omega
    have hq_klt : q - k / 2 - 1 < q := by omega
    have hq_ne : q - k / 2 ≠ 0 := by omega
    have hM_bd : ∀ s, M_bound (q - k / 2 - 1) R (c ^ s * r) ≤ B := fun s =>
      le_trans (hIH _ hq_klt _ (pow_inv2Pow3_mul_not_dvd3 hr3)) (F_decay_anti hq_k1 hq_k)
    have hH_bd : ∀ s, H_unroll (q - k / 2) R c r s ≤ B := fun s => by
      unfold H_unroll; simp only [hq_ne, ↓reduceIte]
      have h1 := sumRangeR_le (n := R) fun a _ =>
        mul_le_mul_of_nonneg_left (hM_bd (s + a + 1)) (pow_nonneg_spf half_nonneg_spf (a + 1))
      rw [sumRangeR_mul_right_spf] at h1
      have h2 := mul_le_mul_of_nonneg_right (sumRangeR_geom_half_le_one R) hB_nn
      rw [EReal.one_mul] at h2; exact le_trans h1 h2
    unfold Phi_unroll; split
    · unfold G_unroll; simp only [hq_ne, ↓reduceIte]
      have h1 := sumRangeR_le (n := R) fun a _ =>
        mul_le_mul_of_nonneg_left (hH_bd (D' + a + 1)) (pow_nonneg_spf half_nonneg_spf (a + 1))
      rw [sumRangeR_mul_right_spf] at h1
      have h2 := mul_le_mul_of_nonneg_right (sumRangeR_geom_half_le_one R) hB_nn
      rw [EReal.one_mul] at h2; exact le_trans h1 h2
    · exact hH_bd D'
  -- Step 2: Every good `k ≤ D'` with `5 * (k + 2) < 3 * D'` satisfies `Phi_unroll q R c r k D' ≤ (8191 / 8192) * B`!
  have hPhi_good : ∀ k, k < D' + 1 → ¬ (5 * (k + 2) ≥ 3 * D') →
      Phi_unroll q R c r k D' ≤ (ofNat 8191 / ofNat 8192) * B := fun k hk hgood => by
    let q1 := q - k / 2 - 1
    have hq1_ge2 : 2 ≤ q1 := by dsimp only [q1]; omega
    have hq1_lt : q1 < q := by dsimp only [q1]; omega
    have hq_ne : q - k / 2 ≠ 0 := by omega
    have hq1_sub_ge : q - D / 2 - 2 ≤ q1 - 1 := by dsimp only [q1]; omega
    have h5le : 5 * (k + 2) ≤ 3 * D := by omega
    have h3lt2 : 3 ^ (k + 2) < 2 ^ D := pow3_lt_pow2_of_five_mul_le (by omega) h5le
    -- Zero-wrap: `4 * r0 < 3 ^ (2 * q1)`!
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
    -- For EVERY `ξ'` with `ξ' % 3 ≠ 0`, `M_bound (q1 - 1) R ξ' ≤ B`!
    have hIH_q1 : ∀ ξ', ξ' % 3 ≠ 0 → M_bound (q1 - 1) R ξ' ≤ B := fun ξ' hξ' =>
      le_trans (hIH (q1 - 1) (by omega) ξ' hξ') (F_decay_anti (by omega) hq1_sub_ge)
    -- Modular reduction of `c ^ s * r` mod `3 ^ (2 * q1)` for `s = D - 1` and `s = D`!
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
    have hM_D : M_bound q1 R (c ^ D * r) ≤ (ofNat 2047 / ofNat 2048) * B := by
      rw [← M_bound_mod, hpow_c_eq D, hr_eq, inv2Pow3_pow_mul_pow2_mod (by omega : 1 ≤ 2 * q1) D r0, M_bound_mod]
      exact M_bound_regime1 (by omega) (by omega) (by omega) hr0_not3 (Or.inl (by omega)) hB_nn hIH_q1
    have hM_Dm1 : M_bound q1 R (c ^ (D - 1) * r) ≤ (ofNat 2047 / ofNat 2048) * B := by
      have h2D : 2 ^ D * r0 = 2 ^ (D - 1) * (2 * r0) := by
        have h1 : 2 ^ D = 2 ^ (D - 1) * 2 := by
          conv => lhs; rw [show D = (D - 1) + 1 by omega]
          rw [Nat.pow_succ]
        rw [h1]; ac_rfl
      rw [← M_bound_mod, hpow_c_eq (D - 1), hr_eq, h2D,
          inv2Pow3_pow_mul_pow2_mod (by omega : 1 ≤ 2 * q1) (D - 1) (2 * r0), M_bound_mod]
      have h2r0_not3 : (2 * r0) % 3 ≠ 0 := by omega
      exact M_bound_regime1 (by omega) (by omega) (by omega) h2r0_not3 (Or.inl (by omega)) hB_nn hIH_q1
    have hM_any : ∀ s, M_bound q1 R (c ^ s * r) ≤ B := fun s =>
      le_trans (hIH q1 hq1_lt _ (pow_inv2Pow3_mul_not_dvd3 hr3)) (F_decay_anti (by omega) (by omega))
    have h2047_eq : ofNat 2047 / ofNat 2048 = 1 - 1 / ofNat 2048 := by
      have hc := mul_inv_cancel (ne_of_lt (ofNat_pos (by decide : 0 < 2048))).symm
      have h2048 : (ofNat 2048 : EReal) = ofNat 2047 + 1 := by rw [← ofNat_one, ← ofNat_add]
      rw [div_eq_mul_inv, div_eq_mul_inv]; grind
    have h1_4096 : 1 - ((1 : EReal) / 2) * (1 / ofNat 2048) = 1 - 1 / ofNat 4096 := by
      have h2e : (2 : EReal) = ofNat 2 := rfl
      have h4096 : (ofNat 4096 : EReal) = 2 * ofNat 2048 := by rw [h2e, ← ofNat_mul]
      rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, h4096, inv_mul_rev]; grind
    have h8191 : 1 - ((1 : EReal) / 2) * (1 / ofNat 4096) = ofNat 8191 / ofNat 8192 := by
      have h2e : (2 : EReal) = ofNat 2 := rfl
      have h8192 : (ofNat 8192 : EReal) = 2 * ofNat 4096 := by rw [h2e, ← ofNat_mul]
      have h8191e : (ofNat 8192 : EReal) = ofNat 8191 + 1 := by rw [← ofNat_one, ← ofNat_add]
      have hc2 : (2 : EReal) * inv 2 = 1 := mul_inv_cancel (ne_of_lt (ofNat_pos (by decide : 0 < 2))).symm
      have hc4096 := mul_inv_cancel (ne_of_lt (ofNat_pos (by decide : 0 < 4096))).symm
      rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, h8192, inv_mul_rev]
      rw [h8192] at h8191e; grind
    have h4096_le : 1 - 1 / ofNat 4096 ≤ ofNat 8191 / ofNat 8192 := by
      rw [← h8191]
      have hhalf : (1 : EReal) / 2 ≤ 1 := by
        have h2p : (0 : EReal) < 2 := ofNat_pos (by decide : 0 < 2)
        rw [div_le_iff h2p, EReal.one_mul]; exact ofNat_le_iff.mpr (by decide : 1 ≤ 2)
      have hm := mul_le_mul_of_nonneg_right hhalf (div_nonneg (le_of_lt zero_lt_one) (ofNat_nonneg 4096))
      rw [EReal.one_mul] at hm; grind
    unfold Phi_unroll; split
    · -- Even `k`: `G_unroll` at `D' = D - 2`, `a1 = 0` calls `H_unroll` at `D - 1`, whose `a2 = 0` hits `c^D * r`!
      unfold G_unroll; simp only [hq_ne, ↓reduceIte]
      have hH_all : ∀ s, H_unroll (q - k / 2) R c r s ≤ B := fun s => by
        unfold H_unroll; simp only [hq_ne, ↓reduceIte]
        have h1 := sumRangeR_le (n := R) fun a _ =>
          mul_le_mul_of_nonneg_left (hM_any (s + a + 1)) (pow_nonneg_spf half_nonneg_spf (a + 1))
        rw [sumRangeR_mul_right_spf] at h1
        have h2 := mul_le_mul_of_nonneg_right (sumRangeR_geom_half_le_one R) hB_nn
        rw [EReal.one_mul] at h2; exact le_trans h1 h2
      have hH0 : H_unroll (q - k / 2) R c r (D' + 0 + 1) ≤ (1 - 1 / ofNat 4096) * B := by
        unfold H_unroll; simp only [hq_ne, ↓reduceIte]
        have h := sumRangeR_geom_save0 (R := R) (f := fun a => M_bound q1 R (c ^ (D' + 0 + 1 + a + 1) * r))
          hB_nn (div_nonneg (le_of_lt zero_lt_one) (ofNat_nonneg 2048))
          (by rw [div_le_iff (ofNat_pos (by decide : 0 < 2048)), EReal.one_mul]; exact ofNat_le_iff.mpr (by decide))
          (fun a _ => hM_any _)
          (by rw [show D' + 0 + 1 + 0 + 1 = D by omega, ← h2047_eq]; exact hM_D)
        rwa [h1_4096] at h
      have hG := sumRangeR_geom_save0 (R := R) (f := fun a => H_unroll (q - k / 2) R c r (D' + a + 1))
        hB_nn (div_nonneg (le_of_lt zero_lt_one) (ofNat_nonneg 4096))
        (by rw [div_le_iff (ofNat_pos (by decide : 0 < 4096)), EReal.one_mul]; exact ofNat_le_iff.mpr (by decide))
        (fun a _ => hH_all _) hH0
      rwa [h8191] at hG
    · -- Odd `k`: `H_unroll` at `D' = D - 2`, `a = 0` hits `c^(D - 1) * r`!
      unfold H_unroll; simp only [hq_ne, ↓reduceIte]
      have hH := sumRangeR_geom_save0 (R := R) (f := fun a => M_bound q1 R (c ^ (D' + a + 1) * r))
        hB_nn (div_nonneg (le_of_lt zero_lt_one) (ofNat_nonneg 2048))
        (by rw [div_le_iff (ofNat_pos (by decide : 0 < 2048)), EReal.one_mul]; exact ofNat_le_iff.mpr (by decide))
        (fun a _ => hM_any _)
        (by rw [show D' + 0 + 1 = D - 1 by omega, ← h2047_eq]; exact hM_Dm1)
      rw [h1_4096] at hH
      exact le_trans hH (mul_le_mul_of_nonneg_right h4096_le hB_nn)
  -- Step 3: Unroll `M_bound q R r` to `D' = D - 2` via `M_bound_pascal_unroll` and combine!
  refine le_trans (M_bound_pascal_unroll q R r D') ?_
  have hsplit : sumRangeR (D' + 1) (fun k => ofNat (binomNat D' k) * ((1 : EReal) / 2) ^ D' * Phi_unroll q R c r k D') ≤
      ((ofNat 8191 / ofNat 8192) * sumRangeR (D' + 1) (fun k => ofNat (binomNat D' k) * ((1 : EReal) / 2) ^ D') +
       (1 / ofNat 8192) * sumRangeR (D' + 1) (fun k =>
         if 5 * (k + 2) ≥ 3 * D' then ofNat (binomNat D' k) * ((1 : EReal) / 2) ^ D' else 0)) * B := by
    rw [← sumRangeR_mul_left, ← sumRangeR_mul_left, ← sumRangeR_add, ← sumRangeR_mul_right_spf]
    apply sumRangeR_le; intro k hk
    have hcoeff_nn : 0 ≤ ofNat (binomNat D' k) * ((1 : EReal) / 2) ^ D' :=
      mul_nonneg (ofNat_nonneg _) (pow_nonneg_spf half_nonneg_spf D')
    by_cases hbad : 5 * (k + 2) ≥ 3 * D'
    · simp only [hbad, ↓reduceIte]
      have hsum1 : ofNat 8191 / ofNat 8192 + 1 / ofNat 8192 = 1 := by
        have hc := mul_inv_cancel (ne_of_lt (ofNat_pos (by decide : 0 < 8192))).symm
        have h8192 : (ofNat 8192 : EReal) = ofNat 8191 + 1 := by rw [← ofNat_one, ← ofNat_add]
        rw [div_eq_mul_inv, div_eq_mul_inv]; grind
      have hR : (ofNat 8191 / ofNat 8192 * (ofNat (binomNat D' k) * ((1 : EReal) / 2) ^ D') +
          1 / ofNat 8192 * (ofNat (binomNat D' k) * ((1 : EReal) / 2) ^ D')) * B =
          (ofNat (binomNat D' k) * ((1 : EReal) / 2) ^ D') * B := by
        have : ofNat 8191 / ofNat 8192 * (ofNat (binomNat D' k) * ((1 : EReal) / 2) ^ D') +
            1 / ofNat 8192 * (ofNat (binomNat D' k) * ((1 : EReal) / 2) ^ D') =
            (ofNat 8191 / ofNat 8192 + 1 / ofNat 8192) * (ofNat (binomNat D' k) * ((1 : EReal) / 2) ^ D') := by grind
        rw [this, hsum1, EReal.one_mul]
      rw [hR]
      exact mul_le_mul_of_nonneg_left (hPhi_all k hk) hcoeff_nn
    · simp only [hbad, ↓reduceIte, EReal.mul_zero, EReal.add_zero]
      have hR : ofNat 8191 / ofNat 8192 * (ofNat (binomNat D' k) * ((1 : EReal) / 2) ^ D') * B =
          (ofNat (binomNat D' k) * ((1 : EReal) / 2) ^ D') * ((ofNat 8191 / ofNat 8192) * B) := by grind
      rw [hR]
      exact mul_le_mul_of_nonneg_left (hPhi_good k hk hbad) hcoeff_nn
  refine le_trans hsplit ?_
  -- Total binomial weight `= 1`, bad tail `≤ (3/2)^5 * (3125/3456)^39 ≤ 1/2`!
  have htot1 : sumRangeR (D' + 1) (fun k => ofNat (binomNat D' k) * ((1 : EReal) / 2) ^ D') = 1 := by
    have h := binom_mgf_eq D' 1
    have h1 : sumRangeR (D' + 1) (fun k => ofNat (binomNat D' k) * ((1 : EReal) / 2) ^ D' * (1 : EReal) ^ k) =
        sumRangeR (D' + 1) (fun k => ofNat (binomNat D' k) * ((1 : EReal) / 2) ^ D') :=
      sumRangeR_congr fun k _ => by rw [one_pow_spf, EReal.mul_one]
    have h2 : ((1 : EReal) + 1) / 2 = 1 := by
      have hc2 : (2 : EReal) * inv 2 = 1 := mul_inv_cancel (ne_of_lt (ofNat_pos (by decide : 0 < 2))).symm
      rw [div_eq_mul_inv]; grind
    rw [h1, h2, one_pow_spf] at h; exact h
  have htail_half : sumRangeR (D' + 1) (fun k =>
        if 5 * (k + 2) ≥ 3 * D' then ofNat (binomNat D' k) * ((1 : EReal) / 2) ^ D' else 0) ≤ (1 : EReal) / 2 := by
    refine le_trans (binom_chernoff_3_5_tail D' 2) ?_
    have hD39 : 39 ≤ D' / 5 := by dsimp only [D', D]; omega
    have hbase_le1 : ofNat 3125 / ofNat 3456 ≤ 1 := by
      rw [div_le_iff (ofNat_pos (by decide : 0 < 3456)), EReal.one_mul]; exact ofNat_le_iff.mpr (by decide)
    have hbase_nn : (0 : EReal) ≤ ofNat 3125 / ofNat 3456 := div_nonneg (ofNat_nonneg _) (ofNat_nonneg _)
    have hpow_le : (ofNat 3125 / ofNat 3456) ^ (D' / 5) ≤ (ofNat 3125 / ofNat 3456) ^ 39 := by
      have hsp : (ofNat 3125 / ofNat 3456) ^ (D' / 5) =
          (ofNat 3125 / ofNat 3456) ^ 39 * (ofNat 3125 / ofNat 3456) ^ (D' / 5 - 39) := by
        rw [← pow_add_spf]; congr 1; omega
      rw [hsp]
      have hle1 : (ofNat 3125 / ofNat 3456) ^ (D' / 5 - 39) ≤ 1 := by
        conv => rhs; rw [← one_pow_spf (D' / 5 - 39)]
        exact pow_mono_spf hbase_nn hbase_le1 _
      have hm := mul_le_mul_of_nonneg_left hle1 (pow_nonneg_spf hbase_nn 39)
      rwa [EReal.mul_one] at hm
    refine le_trans (mul_le_mul_of_nonneg_left hpow_le (pow_nonneg_spf (div_nonneg (ofNat_nonneg 3) (ofNat_nonneg 2)) 5)) ?_
    -- Bound `(3125 / 3456) ^ 39 ≤ (1 - 1/12) ^ 39 ≤ eexp (-39 / 12) = eexp (-13 / 4)` and `(3/2)^5 = 243/32 ≤ 8`!
    -- Even cleaner, ZERO `eexp`: `(3125 / 3456)^13 ≤ (10/11)^13`? Check `(3125/3456)^3 = 0.7396 < 3/4`!
    -- YES!! `3125^3 * 4 < 3 * 3456^3` (`30517578125 * 4 = 122070312500 < 123834728448 = 3 * 41278242816`)!!
    -- So `(3125 / 3456) ^ 39 = ((3125 / 3456)^3) ^ 13 ≤ (3/4)^13 = 1594323 / 67108864`!
    -- And `(3/2)^5 * (3/4)^13 = 3^18 / (2^5 * 4^13) = 3^18 / 2^31 < 1 / 2` (since `2 * 3^18 = 774840978 < 2147483648 = 2^31`)!!
    have hcube : (ofNat 3125 / ofNat 3456) ^ 3 ≤ ofNat 3 / ofNat 4 := by
      have hpow_div : (ofNat 3125 / ofNat 3456) ^ 3 = ofNat (3125 ^ 3) / ofNat (3456 ^ 3) := by
        rw [div_eq_mul_inv, div_eq_mul_inv, mul_pow_spf, ← ofNat_pow_spf 3125 3]
        congr 1
        have h1' : ofNat (3456 ^ 3) * inv (ofNat 3456) ^ 3 = 1 := by
          rw [ofNat_pow_spf, ← mul_pow_spf, mul_inv_cancel (ne_of_lt (ofNat_pos (by decide : 0 < 3456))).symm, one_pow_spf]
        have hc := mul_inv_cancel (ne_of_lt (ofNat_pos (by decide : 0 < 3456 ^ 3))).symm
        grind
      rw [hpow_div, div_le_iff (ofNat_pos (by decide : 0 < 3456 ^ 3))]
      have h4p : (0 : EReal) < ofNat 4 := ofNat_pos (by decide)
      have hnat : ofNat (3125 ^ 3) * ofNat 4 ≤ ofNat 3 * ofNat (3456 ^ 3) := by
        rw [← ofNat_mul, ← ofNat_mul]; exact ofNat_le_iff.mpr (by decide)
      have hm := mul_le_mul_of_nonneg_right hnat (inv_nonneg (le_of_lt h4p))
      have hc := mul_inv_cancel (ne_of_lt h4p).symm
      rw [div_eq_mul_inv]; grind
    have h39 : (ofNat 3125 / ofNat 3456) ^ 39 ≤ (ofNat 3 / ofNat 4) ^ 13 := by
      rw [show (39 : Nat) = 3 * 13 by decide, pow_mul_spf]
      exact pow_mono_spf (pow_nonneg_spf hbase_nn 3) hcube 13
    refine le_trans (mul_le_mul_of_nonneg_left h39 (pow_nonneg_spf (div_nonneg (ofNat_nonneg 3) (ofNat_nonneg 2)) 5)) ?_
    have hpow_div : ∀ (a b k : Nat), 0 < b → (ofNat a / ofNat b) ^ k = ofNat (a ^ k) / ofNat (b ^ k) := fun a b k hb => by
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_pow_spf, ← ofNat_pow_spf a k]
      congr 1
      have h1' : ofNat (b ^ k) * inv (ofNat b) ^ k = 1 := by
        rw [ofNat_pow_spf, ← mul_pow_spf, mul_inv_cancel (ne_of_lt (ofNat_pos hb)).symm, one_pow_spf]
      have hc := mul_inv_cancel (ne_of_lt (ofNat_pos (Nat.pow_pos hb (n := k)))).symm
      grind
    rw [hpow_div 3 2 5 (by decide), hpow_div 3 4 13 (by decide)]
    have h2p : (0 : EReal) < 2 := ofNat_pos (by decide : 0 < 2)
    have h32p : (0 : EReal) < ofNat (2 ^ 5) := ofNat_pos (by decide)
    have h413p : (0 : EReal) < ofNat (4 ^ 13) := ofNat_pos (by decide)
    have hnat : ofNat (3 ^ 5) * ofNat (3 ^ 13) * ofNat 2 ≤ ofNat (2 ^ 5) * ofNat (4 ^ 13) := by
      rw [← ofNat_mul, ← ofNat_mul, ← ofNat_mul]; exact ofNat_le_iff.mpr (by decide)
    have hm := mul_le_mul_of_nonneg_right hnat
      (mul_nonneg (mul_nonneg (inv_nonneg (le_of_lt h32p)) (inv_nonneg (le_of_lt h413p))) (inv_nonneg (le_of_lt h2p)))
    have hc2 : (2 : EReal) * inv 2 = 1 := mul_inv_cancel (ne_of_lt h2p).symm
    have hc32 := mul_inv_cancel (ne_of_lt h32p).symm
    have hc413 := mul_inv_cancel (ne_of_lt h413p).symm
    have h2e : (ofNat 2 : EReal) = 2 := rfl
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]; rw [h2e] at hm; grind
  rw [htot1, EReal.mul_one]
  have hcoef : ofNat 8191 / ofNat 8192 + 1 / ofNat 8192 * ((1 : EReal) / 2) = ofNat 16383 / ofNat 16384 := by
    have h2e : (2 : EReal) = ofNat 2 := rfl
    have h16384 : (ofNat 16384 : EReal) = 2 * ofNat 8192 := by rw [h2e, ← ofNat_mul]
    have h16383 : (ofNat 16383 : EReal) = 2 * ofNat 8191 + 1 := by rw [h2e, ← ofNat_mul, ← ofNat_one, ← ofNat_add]
    have hc2 : (2 : EReal) * inv 2 = 1 := mul_inv_cancel (ne_of_lt (ofNat_pos (by decide : 0 < 2))).symm
    have hc8192 := mul_inv_cancel (ne_of_lt (ofNat_pos (by decide : 0 < 8192))).symm
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, h16384, h16383, inv_mul_rev]; grind
  have hle_c : ofNat 8191 / ofNat 8192 + 1 / ofNat 8192 * sumRangeR (D' + 1) (fun k =>
        if 5 * (k + 2) ≥ 3 * D' then ofNat (binomNat D' k) * ((1 : EReal) / 2) ^ D' else 0) ≤
      ofNat 16383 / ofNat 16384 := by
    rw [← hcoef]
    exact EReal.add_le_add (le_refl _) (mul_le_mul_of_nonneg_left htail_half (div_nonneg (le_of_lt zero_lt_one) (ofNat_nonneg 8192)))
  exact mul_le_mul_of_nonneg_right hle_c hB_nn

/-! ### Part 2: Double-Pair Martingale Chain & Regime 3 (`D * D ≥ q`, `q > 2 ^ Q0_exp`) -/

/-- Per-window 3-bit cap: at `s = 2` and `2 ≤ top3 ≤ 5`, contracts to `49/25` (else `2` or `s`). -/
noncomputable def winCap (top3 s : Nat) : EReal :=
  if s = 2 then (if 2 ≤ top3 ∧ top3 ≤ 5 then ofNat 49 / ofNat 25 else 2) else ofNat s

theorem winCap_nonneg (top3 s : Nat) : 0 ≤ winCap top3 s := by
  unfold winCap; split
  · split
    · exact div_nonneg (ofNat_nonneg 49) (ofNat_nonneg 25)
    · exact ofNat_nonneg 2
  · exact ofNat_nonneg s

theorem winCap_avg8 (s : Nat) :
    sumRangeR 8 (fun d => winCap d s) = if s = 2 then ofNat 396 / ofNat 25 else ofNat 8 * ofNat s := by
  unfold winCap
  by_cases hs : s = 2
  · subst hs; simp only [↓reduceIte]
    -- `8` terms: `d ∈ {0, 1, 6, 7}` give `2`, `d ∈ {2, 3, 4, 5}` give `49/25`! Total `8 + 196/25 = 396/25`!
    simp only [sumRangeR_succ, sumRangeR_zero, EReal.zero_add]
    have hfalse0 : ¬ (2 ≤ 0 ∧ 0 ≤ 5) := by decide
    have hfalse1 : ¬ (2 ≤ 1 ∧ 1 ≤ 5) := by decide
    have htrue2 : 2 ≤ 2 ∧ 2 ≤ 5 := by decide
    have htrue3 : 2 ≤ 3 ∧ 3 ≤ 5 := by decide
    have htrue4 : 2 ≤ 4 ∧ 4 ≤ 5 := by decide
    have htrue5 : 2 ≤ 5 ∧ 5 ≤ 5 := by decide
    have hfalse6 : ¬ (2 ≤ 6 ∧ 6 ≤ 5) := by decide
    have hfalse7 : ¬ (2 ≤ 7 ∧ 7 ≤ 5) := by decide
    simp only [hfalse0, hfalse1, htrue2, htrue3, htrue4, htrue5, hfalse6, hfalse7, ↓reduceIte]
    have hc25 := mul_inv_cancel (ne_of_lt (ofNat_pos (by decide : 0 < 25))).symm
    have h396 : (ofNat 396 : EReal) = 4 * ofNat 49 + 8 * ofNat 25 := by
      have h4e : (4 : EReal) = ofNat 4 := rfl
      have h8e : (8 : EReal) = ofNat 8 := rfl
      rw [h4e, h8e, ← ofNat_mul, ← ofNat_mul, ← ofNat_add]
    rw [div_eq_mul_inv, div_eq_mul_inv, h396]; grind
  · simp only [hs, ↓reduceIte, sumRangeR_const]

/-- Exact 3-line integer bridge: if `m = (base * 9^(t0 + τ)) % 2^(E + 2)` satisfies
    `(base * 3^(2*(q1 + t0 + τ)) + r0) % 2^L = 0`, `E + 2 ≤ L`, `1 ≤ E`, `r0 < 3^(2*q1)`,
    and `2 ≤ top3At (9^t0 * base) E (9^τ % 2^L) ≤ 5`, then
      `5 * modDist (3^(2*q1)) ((inv2Pow3 (2*q1 - 1))^(E + 2) * r0) ≥ 3^(2*q1)`! -/
theorem top3_good_imp_five_modDist {q1 t0 τ E L base r0 : Nat}
    (hq1 : 1 ≤ q1) (hE1 : 1 ≤ E) (hEL : E + 2 ≤ L)
    (hcong : (base * 3 ^ (2 * (q1 + t0 + τ)) + r0) % 2 ^ L = 0)
    (hr0_lt : r0 < 3 ^ (2 * q1))
    (htop_lo : 2 ≤ top3At (9 ^ t0 * base) E (9 ^ τ % 2 ^ L))
    (htop_hi : top3At (9 ^ t0 * base) E (9 ^ τ % 2 ^ L) ≤ 5) :
    5 * modDist (3 ^ (2 * q1)) ((inv2Pow3 (2 * q1 - 1)) ^ (E + 2) * r0) ≥ 3 ^ (2 * q1) := by
  let S := E + 2
  let N := 3 ^ (2 * q1)
  have hS3 : 3 ≤ S := by dsimp only [S]; omega
  have hdiv_SL : 2 ^ S ∣ 2 ^ L := ⟨2 ^ (L - S), by rw [← Nat.pow_add]; congr 1; omega⟩
  let m := ((9 ^ t0 * base) * (9 ^ τ % 2 ^ L)) % 2 ^ S
  have hm_eq : m = (base * 9 ^ (t0 + τ)) % 2 ^ S := by
    dsimp only [m]
    rw [Nat.mul_mod, Nat.mod_mod_of_dvd _ hdiv_SL, ← Nat.mul_mod,
        show 9 ^ t0 * base * 9 ^ τ = base * (9 ^ t0 * 9 ^ τ) by ac_rfl, ← Nat.pow_add]
  have hdiv_S : 2 ^ S ∣ (r0 + m * N) := by
    have h0S : (base * 3 ^ (2 * (q1 + t0 + τ)) + r0) % 2 ^ S = 0 := by
      have h1 := Nat.mod_mod_of_dvd (base * 3 ^ (2 * (q1 + t0 + τ)) + r0) hdiv_SL
      rw [hcong, Nat.zero_mod] at h1; exact h1.symm
    have hpow9 : 3 ^ (2 * (q1 + t0 + τ)) = 9 ^ (t0 + τ) * N := by
      dsimp only [N]
      rw [show 2 * (q1 + t0 + τ) = 2 * (t0 + τ) + 2 * q1 by omega, Nat.pow_add, Nat.pow_mul]
    have heq_mod : (r0 + m * N) % 2 ^ S = (base * 3 ^ (2 * (q1 + t0 + τ)) + r0) % 2 ^ S := by
      rw [hm_eq, hpow9, Nat.add_comm r0, Nat.add_mod, Nat.mul_mod ((base * 9 ^ (t0 + τ)) % 2 ^ S),
          Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod, Nat.mul_assoc]
    exact Nat.dvd_of_mod_eq_zero (by rw [heq_mod, h0S])
  let y := (r0 + m * N) / 2 ^ S
  have h2Sy : 2 ^ S * y = r0 + m * N := Nat.mul_div_cancel' hdiv_S
  have hm_lt : m < 2 ^ S := Nat.mod_lt _ (pow2_pos_spf S)
  have hy_lt : y < N := by
    have h1 : r0 + m * N < N + (2 ^ S - 1) * N := by
      have hle : m * N ≤ (2 ^ S - 1) * N := Nat.mul_le_mul_right N (by omega)
      omega
    have h2 : N + (2 ^ S - 1) * N = 2 ^ S * N := by
      have hpos := pow2_pos_spf S
      rw [show N + (2 ^ S - 1) * N = (1 + (2 ^ S - 1)) * N by grind, show 1 + (2 ^ S - 1) = 2 ^ S by omega]
    have h3 : 2 ^ S * y < 2 ^ S * N := by omega
    exact Nat.lt_of_mul_lt_mul_left h3
  have hy_eq : ((inv2Pow3 (2 * q1 - 1)) ^ S * r0) % N = y := by
    have h1 : (2 ^ S * y) % N = r0 % N := by rw [h2Sy, Nat.add_mul_mod_self_right]
    have h2 := inv2Pow3_pow_mul_pow2_mod (n := 2 * q1) (by omega) S y
    rw [Nat.mul_mod ((inv2Pow3 (2 * q1 - 1)) ^ S), h1, ← Nat.mul_mod] at h2
    rw [h2, Nat.mod_eq_of_lt hy_lt]
  -- Extract bounds on `m` from `2 ≤ m / 2^(E - 1) ≤ 5` (`S - 3 = E - 1`, `2^S = 8 * 2^(E-1)`)!
  have htop_def : m / 2 ^ (E - 1) = top3At (9 ^ t0 * base) E (9 ^ τ % 2 ^ L) := rfl
  have hdiv_m := Nat.div_add_mod m (2 ^ (E - 1))
  have hmod_m := Nat.mod_lt m (pow2_pos_spf (E - 1))
  have h2S_eq : 2 ^ S = 4 * (2 * 2 ^ (E - 1)) := by
    dsimp only [S]
    have h8 : 2 ^ (E + 2) = 8 * 2 ^ (E - 1) := by
      have : (8 : Nat) = 2 ^ 3 := rfl
      rw [this, ← Nat.pow_add]; congr 1; omega
    omega
  have hm_ge : 2 * 2 ^ (E - 1) ≤ m := by
    have h1 := Nat.mul_le_mul_left (2 ^ (E - 1)) htop_lo
    rw [← htop_def] at h1; omega
  have hm_le : m + 1 ≤ 3 * (2 * 2 ^ (E - 1)) := by
    have h1 := Nat.mul_le_mul_left (2 ^ (E - 1)) htop_hi
    rw [← htop_def] at h1; omega
  have hy_ge : N ≤ 4 * y := by
    have h1 : 2 ^ (E - 1) * 2 * N ≤ 2 ^ S * y := by
      rw [h2Sy]
      have := Nat.mul_le_mul_right N hm_ge
      have hcomm : 2 ^ (E - 1) * 2 = 2 * 2 ^ (E - 1) := Nat.mul_comm _ _
      rw [hcomm]; omega
    have h2 : 2 ^ S * y = (2 ^ (E - 1) * 2) * (4 * y) := by rw [h2S_eq]; ac_rfl
    have h3 : (2 ^ (E - 1) * 2) * N ≤ (2 ^ (E - 1) * 2) * (4 * y) := by omega
    exact Nat.le_of_mul_le_mul_left h3 (by have := pow2_pos_spf (E - 1); omega)
  have hy_le : 4 * y < 3 * N := by
    have h1 : 2 ^ S * y < (3 * (2 * 2 ^ (E - 1))) * N := by
      rw [h2Sy]
      have h2 := Nat.mul_le_mul_right N hm_le
      rw [Nat.add_mul, Nat.one_mul] at h2
      omega
    have h2 : 2 ^ S * y = (2 * 2 ^ (E - 1)) * (4 * y) := by rw [h2S_eq]; ac_rfl
    have h3 : (3 * (2 * 2 ^ (E - 1))) * N = (2 * 2 ^ (E - 1)) * (3 * N) := by ac_rfl
    rw [h2, h3] at h1
    exact Nat.lt_of_mul_lt_mul_left h1
  unfold modDist
  rw [hy_eq]
  omega

/-- Exact double-pair non-overflow chain `chainGood2 R L base m t0 E x` (`m` double-pairs). -/
noncomputable def chainGood2 (R L base : Nat) : Nat → Nat → Nat → Nat → EReal
  | 0, _, E, _ => if E ≤ L then 1 else 0
  | m + 1, t0, E, x =>
      sumRangeR R (fun s1 =>
        if s1 = 0 then 0
        else ((1 : EReal) / 2) ^ (s1 + 1) * winCap (top3At (9 ^ t0 * base) E x) s1 *
          sumRangeR R (fun s2 =>
            if s2 = 0 then 0
            else ((1 : EReal) / 2) ^ (s2 + 1) * ofNat s2 *
              chainGood2 R L base m (t0 + 2) (E + (s1 + 1) + (s2 + 1)) x))

/-- Exact double-pair overflow chain `chainOver2 R L m E` (independent of `x`!). -/
noncomputable def chainOver2 (R L : Nat) : Nat → Nat → EReal
  | 0, E => if L < E then 1 else 0
  | m + 1, E =>
      sumRangeR R (fun s1 =>
        ((1 : EReal) / 2) ^ (s1 + 1) * ofNat s1 *
          sumRangeR R (fun s2 =>
            ((1 : EReal) / 2) ^ (s2 + 1) * ofNat s2 *
              chainOver2 R L m (E + (s1 + 1) + (s2 + 1))))

theorem chainGood2_nonneg (R L base m t0 E x : Nat) : 0 ≤ chainGood2 R L base m t0 E x := by
  induction m generalizing t0 E with
  | zero =>
    unfold chainGood2; split
    · exact le_of_lt zero_lt_one
    · exact le_refl 0
  | succ m ih =>
    unfold chainGood2
    apply sumRangeR_nonneg; intro s1 _
    split
    · exact le_refl 0
    · apply mul_nonneg (mul_nonneg (pow_nonneg_spf half_nonneg_spf _) (winCap_nonneg _ _))
      apply sumRangeR_nonneg; intro s2 _
      split
      · exact le_refl 0
      · exact mul_nonneg (mul_nonneg (pow_nonneg_spf half_nonneg_spf _) (ofNat_nonneg _)) (ih _ _)

theorem chainOver2_nonneg (R L m E : Nat) : 0 ≤ chainOver2 R L m E := by
  induction m generalizing E with
  | zero =>
    unfold chainOver2; split
    · exact le_of_lt zero_lt_one
    · exact le_refl 0
  | succ m ih =>
    unfold chainOver2
    apply sumRangeR_nonneg; intro s1 _
    apply mul_nonneg (mul_nonneg (pow_nonneg_spf half_nonneg_spf _) (ofNat_nonneg _))
    apply sumRangeR_nonneg; intro s2 _
    exact mul_nonneg (mul_nonneg (pow_nonneg_spf half_nonneg_spf _) (ofNat_nonneg _)) (ih _)

theorem chainGood2_eq_zero_of_gt {R L base m t0 E x : Nat} (hgt : L < E) :
    chainGood2 R L base m t0 E x = 0 := by
  induction m generalizing t0 E with
  | zero =>
    unfold chainGood2
    have hnot : ¬ (E ≤ L) := by omega
    simp only [hnot, ↓reduceIte]
  | succ m ih =>
    unfold chainGood2
    have hz : ∀ s1, s1 < R →
        (if s1 = 0 then (0 : EReal)
         else ((1 : EReal) / 2) ^ (s1 + 1) * winCap (top3At (9 ^ t0 * base) E x) s1 *
           sumRangeR R (fun s2 => if s2 = 0 then 0 else ((1 : EReal) / 2) ^ (s2 + 1) * ofNat s2 *
             chainGood2 R L base m (t0 + 2) (E + (s1 + 1) + (s2 + 1)) x)) = 0 := fun s1 _ => by
      split
      · rfl
      · have hz2 : ∀ s2, s2 < R →
            (if s2 = 0 then (0 : EReal)
             else ((1 : EReal) / 2) ^ (s2 + 1) * ofNat s2 *
               chainGood2 R L base m (t0 + 2) (E + (s1 + 1) + (s2 + 1)) x) = 0 := fun s2 _ => by
          split
          · rfl
          · rw [ih (by omega), EReal.mul_zero]
        rw [sumRangeR_congr hz2, sumRangeR_zero_fn, EReal.mul_zero]
    rw [sumRangeR_congr hz, sumRangeR_zero_fn]

/-- **Induction 1 (`M_bound_le_chain2`)**:
    Unrolls `2 * m` pair steps of `M_bound` into `(chainGood2 + chainOver2) * B`! -/
theorem M_bound_le_chain2 {R L base r0 : Nat} {B : EReal}
    (hr0_not3 : r0 % 3 ≠ 0) (hB : 0 ≤ B) :
    ∀ (m q1 t0 E τ : Nat),
      2 * m < q1 → 1 ≤ E →
      (base * 3 ^ (2 * (q1 + t0 + τ)) + r0) % 2 ^ L = 0 →
      r0 < 3 ^ (2 * (q1 - 2 * m)) →
      (∀ ξ', ξ' % 3 ≠ 0 → M_bound (q1 - 2 * m) R ξ' ≤ B) →
      M_bound q1 R ((inv2Pow3 (2 * q1 - 1)) ^ E * r0) ≤
        (chainGood2 R L base m t0 E (9 ^ τ % 2 ^ L) + chainOver2 R L m E) * B := by
  intro m
  induction m with
  | zero =>
    intro q1 t0 E τ _ _ _ _ hIH
    rw [Nat.mul_zero, Nat.sub_zero] at hIH
    unfold chainGood2 chainOver2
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
    -- Modular compatibility of `c1, c2, c3`:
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
    have hstep1 := M_bound_step_le (q1 - 1) R (c1 ^ E * r0)
    rw [hq1_eq, show 2 * (q1 - 1) + 2 = 2 * q1 by omega, show 2 * (q1 - 1) + 1 = 2 * q1 - 1 by omega] at hstep1
    refine le_trans hstep1 ?_
    unfold chainGood2 chainOver2
    rw [EReal.add_mul, ← sumRangeR_mul_right_spf, ← sumRangeR_mul_right_spf, ← sumRangeR_add]
    apply sumRangeR_le; intro s1 _
    -- Rewrite `M_bound (q1 - 1) R (c1 ^ (s1 + 1) * (c1 ^ E * r0))` using `c2 ^ (E + s1 + 1) * r0`!
    have hM1_eq : M_bound (q1 - 1) R (c1 ^ (s1 + 1) * (c1 ^ E * r0)) =
        M_bound (q1 - 1) R (c2 ^ (E + (s1 + 1)) * r0) := by
      rw [← M_bound_mod, ← M_bound_mod (ξ := c2 ^ (E + (s1 + 1)) * r0)]
      congr 1
      rw [← Nat.mul_assoc, ← Nat.pow_add, show s1 + 1 + E = E + (s1 + 1) by omega,
          Nat.mul_mod, hpow_mod c1 c2 (3 ^ (2 * (q1 - 1))) (E + (s1 + 1)) (by rw [← hc1_c2, Nat.mod_mod]),
          ← Nat.mul_mod]
    rw [hM1_eq]
    have hstep2 := M_bound_step_le (q1 - 2) R (c2 ^ (E + (s1 + 1)) * r0)
    rw [hq2_eq, show 2 * (q1 - 2) + 2 = 2 * (q1 - 1) by omega, show 2 * (q1 - 2) + 1 = 2 * (q1 - 1) - 1 by omega] at hstep2
    have hM1_le : M_bound (q1 - 1) R (c2 ^ (E + (s1 + 1)) * r0) ≤
        sumRangeR R (fun s2 =>
          ((1 : EReal) / 2) ^ (s2 + 1) * pairCap (2 * (q1 - 1)) s2 (c2 ^ (E + (s1 + 1)) * r0) *
            ((chainGood2 R L base m (t0 + 2) (E + (s1 + 1) + (s2 + 1)) (9 ^ τ % 2 ^ L) +
              chainOver2 R L m (E + (s1 + 1) + (s2 + 1))) * B)) := by
      refine le_trans hstep2 (sumRangeR_le fun s2 _ => ?_)
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (pow_nonneg_spf half_nonneg_spf _) (pairCap_nonneg _ _ _))
      have hM2_eq : M_bound (q1 - 2) R (c2 ^ (s2 + 1) * (c2 ^ (E + (s1 + 1)) * r0)) =
          M_bound (q1 - 2) R (c3 ^ (E + (s1 + 1) + (s2 + 1)) * r0) := by
        rw [← M_bound_mod, ← M_bound_mod (ξ := c3 ^ (E + (s1 + 1) + (s2 + 1)) * r0)]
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
    refine le_trans (mul_le_mul_of_nonneg_left hM1_le (mul_nonneg (pow_nonneg_spf half_nonneg_spf _) (pairCap_nonneg _ _ _))) ?_
    -- Split `chainGood2 + chainOver2`!
    have hdist : ((1 : EReal) / 2) ^ (s1 + 1) * pairCap (2 * q1) s1 (c1 ^ E * r0) *
          sumRangeR R (fun s2 =>
            ((1 : EReal) / 2) ^ (s2 + 1) * pairCap (2 * (q1 - 1)) s2 (c2 ^ (E + (s1 + 1)) * r0) *
              ((chainGood2 R L base m (t0 + 2) (E + (s1 + 1) + (s2 + 1)) (9 ^ τ % 2 ^ L) +
                chainOver2 R L m (E + (s1 + 1) + (s2 + 1))) * B)) =
        ((1 : EReal) / 2) ^ (s1 + 1) * pairCap (2 * q1) s1 (c1 ^ E * r0) *
          sumRangeR R (fun s2 =>
            ((1 : EReal) / 2) ^ (s2 + 1) * pairCap (2 * (q1 - 1)) s2 (c2 ^ (E + (s1 + 1)) * r0) *
              chainGood2 R L base m (t0 + 2) (E + (s1 + 1) + (s2 + 1)) (9 ^ τ % 2 ^ L)) * B +
        ((1 : EReal) / 2) ^ (s1 + 1) * pairCap (2 * q1) s1 (c1 ^ E * r0) *
          sumRangeR R (fun s2 =>
            ((1 : EReal) / 2) ^ (s2 + 1) * pairCap (2 * (q1 - 1)) s2 (c2 ^ (E + (s1 + 1)) * r0) *
              chainOver2 R L m (E + (s1 + 1) + (s2 + 1))) * B := by
      have hinner : sumRangeR R (fun s2 =>
            ((1 : EReal) / 2) ^ (s2 + 1) * pairCap (2 * (q1 - 1)) s2 (c2 ^ (E + (s1 + 1)) * r0) *
              ((chainGood2 R L base m (t0 + 2) (E + (s1 + 1) + (s2 + 1)) (9 ^ τ % 2 ^ L) +
                chainOver2 R L m (E + (s1 + 1) + (s2 + 1))) * B)) =
          (sumRangeR R (fun s2 =>
            ((1 : EReal) / 2) ^ (s2 + 1) * pairCap (2 * (q1 - 1)) s2 (c2 ^ (E + (s1 + 1)) * r0) *
              chainGood2 R L base m (t0 + 2) (E + (s1 + 1) + (s2 + 1)) (9 ^ τ % 2 ^ L)) +
           sumRangeR R (fun s2 =>
            ((1 : EReal) / 2) ^ (s2 + 1) * pairCap (2 * (q1 - 1)) s2 (c2 ^ (E + (s1 + 1)) * r0) *
              chainOver2 R L m (E + (s1 + 1) + (s2 + 1)))) * B := by
        rw [← sumRangeR_add, ← sumRangeR_mul_right_spf]
        exact sumRangeR_congr fun s2 _ => by grind
      rw [hinner]; grind
    rw [hdist]
    apply EReal.add_le_add
    · -- Good part: if `s1 = 0`, `pairCap = 0`; if `E + 2 > L`, every `chainGood2 = 0`; else `pairCap ≤ winCap`!
      by_cases hs1 : s1 = 0
      · subst hs1
        have hp0 : pairCap (2 * q1) 0 (c1 ^ E * r0) = 0 := by unfold pairCap; rfl
        simp only [↓reduceIte, hp0, EReal.mul_zero, EReal.zero_mul]; exact le_refl 0
      · simp only [hs1, ↓reduceIte]
        apply mul_le_mul_of_nonneg_right _ hB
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
          have hinner_le : sumRangeR R (fun s2 =>
                ((1 : EReal) / 2) ^ (s2 + 1) * pairCap (2 * (q1 - 1)) s2 (c2 ^ (E + (s1 + 1)) * r0) *
                  chainGood2 R L base m (t0 + 2) (E + (s1 + 1) + (s2 + 1)) (9 ^ τ % 2 ^ L)) ≤
              sumRangeR R (fun s2 =>
                if s2 = 0 then 0 else ((1 : EReal) / 2) ^ (s2 + 1) * ofNat s2 *
                  chainGood2 R L base m (t0 + 2) (E + (s1 + 1) + (s2 + 1)) (9 ^ τ % 2 ^ L)) := by
            apply sumRangeR_le; intro s2 _
            by_cases hs2 : s2 = 0
            · subst hs2; have hp0 : pairCap (2 * (q1 - 1)) 0 (c2 ^ (E + (s1 + 1)) * r0) = 0 := by unfold pairCap; rfl
              simp only [↓reduceIte, hp0, EReal.mul_zero, EReal.zero_mul]; exact le_refl 0
            · simp only [hs2, ↓reduceIte]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (pairCap_le_ofNat _ _ _) (pow_nonneg_spf half_nonneg_spf _))
                (chainGood2_nonneg _ _ _ _ _ _ _)
          exact mul_le_mul
            (mul_le_mul_of_nonneg_left hcap1 (pow_nonneg_spf half_nonneg_spf _))
            hinner_le
            (sumRangeR_nonneg fun s2 _ => mul_nonneg (mul_nonneg (pow_nonneg_spf half_nonneg_spf _) (pairCap_nonneg _ _ _)) (chainGood2_nonneg _ _ _ _ _ _ _))
            (mul_nonneg (pow_nonneg_spf half_nonneg_spf _) (winCap_nonneg _ _))
        · -- `L < E + 2`: every `E + (s1 + 1) + (s2 + 1) > L`, so LHS is `0`!
          have hz : ∀ s2, s2 < R →
              ((1 : EReal) / 2) ^ (s2 + 1) * pairCap (2 * (q1 - 1)) s2 (c2 ^ (E + (s1 + 1)) * r0) *
                chainGood2 R L base m (t0 + 2) (E + (s1 + 1) + (s2 + 1)) (9 ^ τ % 2 ^ L) = 0 := fun s2 _ => by
            rw [chainGood2_eq_zero_of_gt (by omega), EReal.mul_zero]
          rw [sumRangeR_congr hz, sumRangeR_zero_fn, EReal.mul_zero]
          exact mul_nonneg (mul_nonneg (pow_nonneg_spf half_nonneg_spf _) (winCap_nonneg _ _))
            (sumRangeR_nonneg fun s2 _ => by
              split
              · exact le_refl 0
              · exact mul_nonneg (mul_nonneg (pow_nonneg_spf half_nonneg_spf _) (ofNat_nonneg _)) (chainGood2_nonneg _ _ _ _ _ _ _))
    · -- Overflow part: bound BOTH `pairCap`s by `ofNat s1`, `ofNat s2`!
      apply mul_le_mul_of_nonneg_right _ hB
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (pairCap_le_ofNat _ _ _) (pow_nonneg_spf half_nonneg_spf _))
        (sumRangeR_le fun s2 _ => mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pairCap_le_ofNat _ _ _) (pow_nonneg_spf half_nonneg_spf _))
          (chainOver2_nonneg _ _ _ _))
        (sumRangeR_nonneg fun s2 _ => mul_nonneg (mul_nonneg (pow_nonneg_spf half_nonneg_spf _) (pairCap_nonneg _ _ _)) (chainOver2_nonneg _ _ _ _))
        (mul_nonneg (pow_nonneg_spf half_nonneg_spf _) (ofNat_nonneg _))

/-- **Induction 2 (`chainOver2_le`)**:
    Exact rational Chernoff overflow bound:
      `chainOver2 R L m E ≤ (4/3)^E * 16^m * (3/4)^(L + 1)`! -/
theorem chainOver2_le (R L m E : Nat) :
    chainOver2 R L m E ≤
      (ofNat 4 / ofNat 3) ^ E * (ofNat 16) ^ m * (ofNat 3 / ofNat 4) ^ (L + 1) := by
  have h43_ge1 : (1 : EReal) ≤ ofNat 4 / ofNat 3 := by
    have h := ofNat_le_iff.mpr (by decide : 3 ≤ 4)
    have hm := mul_le_mul_of_nonneg_right h (inv_nonneg (le_of_lt (ofNat_pos (by decide : 0 < 3))))
    rwa [mul_inv_cancel (ne_of_lt (ofNat_pos (by decide : 0 < 3))).symm, ← div_eq_mul_inv] at hm
  have h43_nn : (0 : EReal) ≤ ofNat 4 / ofNat 3 := le_trans (le_of_lt zero_lt_one) h43_ge1
  have h34_nn : (0 : EReal) ≤ ofNat 3 / ofNat 4 := div_nonneg (ofNat_nonneg 3) (ofNat_nonneg 4)
  have hrec : (ofNat 4 / ofNat 3) * (ofNat 3 / ofNat 4) = 1 := by
    have hc3 := mul_inv_cancel (ne_of_lt (ofNat_pos (by decide : 0 < 3))).symm
    have hc4 := mul_inv_cancel (ne_of_lt (ofNat_pos (by decide : 0 < 4))).symm
    rw [div_eq_mul_inv, div_eq_mul_inv]; grind
  induction m generalizing E with
  | zero =>
    unfold chainOver2
    change (if L < E then (1 : EReal) else 0) ≤ (ofNat 4 / ofNat 3) ^ E * 1 * (ofNat 3 / ofNat 4) ^ (L + 1)
    rw [EReal.mul_one]
    split
    · rename_i hlt
      have hsp : (ofNat 4 / ofNat 3) ^ E = (ofNat 4 / ofNat 3) ^ (L + 1) * (ofNat 4 / ofNat 3) ^ (E - (L + 1)) := by
        rw [← pow_add_spf]; congr 1; omega
      rw [hsp]
      have h1 : (ofNat 4 / ofNat 3) ^ (L + 1) * (ofNat 4 / ofNat 3) ^ (E - (L + 1)) * (ofNat 3 / ofNat 4) ^ (L + 1) =
          ((ofNat 4 / ofNat 3) * (ofNat 3 / ofNat 4)) ^ (L + 1) * (ofNat 4 / ofNat 3) ^ (E - (L + 1)) := by
        rw [mul_pow_spf]; grind
      rw [h1, hrec, one_pow_spf, EReal.one_mul]
      conv => lhs; rw [← one_pow_spf (E - (L + 1))]
      exact pow_mono_spf (le_of_lt zero_lt_one) h43_ge1 _
    · exact mul_nonneg (pow_nonneg_spf h43_nn E) (pow_nonneg_spf h34_nn (L + 1))
  | succ m ih =>
    unfold chainOver2
    have hstep1 : sumRangeR R (fun s1 =>
          ((1 : EReal) / 2) ^ (s1 + 1) * ofNat s1 *
            sumRangeR R (fun s2 =>
              ((1 : EReal) / 2) ^ (s2 + 1) * ofNat s2 *
                chainOver2 R L m (E + (s1 + 1) + (s2 + 1)))) ≤
        sumRangeR R (fun s1 =>
          ((1 : EReal) / 2) ^ (s1 + 1) * ofNat s1 *
            ((ofNat 4 / ofNat 3) ^ (E + (s1 + 1)) * ofNat 4 * (ofNat 16) ^ m * (ofNat 3 / ofNat 4) ^ (L + 1))) := by
      apply sumRangeR_le; intro s1 _
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (pow_nonneg_spf half_nonneg_spf _) (ofNat_nonneg _))
      have hinner : sumRangeR R (fun s2 =>
            ((1 : EReal) / 2) ^ (s2 + 1) * ofNat s2 * chainOver2 R L m (E + (s1 + 1) + (s2 + 1))) ≤
          sumRangeR R (fun s2 =>
            ((1 : EReal) / 2) ^ (s2 + 1) * ofNat s2 * (ofNat 4 / ofNat 3) ^ (s2 + 1)) *
            ((ofNat 4 / ofNat 3) ^ (E + (s1 + 1)) * (ofNat 16) ^ m * (ofNat 3 / ofNat 4) ^ (L + 1)) := by
        rw [← sumRangeR_mul_right_spf]
        apply sumRangeR_le; intro s2 _
        have h := mul_le_mul_of_nonneg_left (ih (E + (s1 + 1) + (s2 + 1)))
          (mul_nonneg (pow_nonneg_spf half_nonneg_spf (s2 + 1)) (ofNat_nonneg s2))
        rw [pow_add_spf] at h; grind
      refine le_trans hinner ?_
      have hm := mul_le_mul_of_nonneg_right (sumRangeR_pair_mgf_4_3 R)
        (mul_nonneg (mul_nonneg (pow_nonneg_spf h43_nn (E + (s1 + 1))) (pow_nonneg_spf (ofNat_nonneg 16) m)) (pow_nonneg_spf h34_nn (L + 1)))
      grind
    refine le_trans hstep1 ?_
    have houter : sumRangeR R (fun s1 =>
          ((1 : EReal) / 2) ^ (s1 + 1) * ofNat s1 *
            ((ofNat 4 / ofNat 3) ^ (E + (s1 + 1)) * ofNat 4 * (ofNat 16) ^ m * (ofNat 3 / ofNat 4) ^ (L + 1))) =
        sumRangeR R (fun s1 => ((1 : EReal) / 2) ^ (s1 + 1) * ofNat s1 * (ofNat 4 / ofNat 3) ^ (s1 + 1)) *
          ((ofNat 4 / ofNat 3) ^ E * ofNat 4 * (ofNat 16) ^ m * (ofNat 3 / ofNat 4) ^ (L + 1)) := by
      rw [← sumRangeR_mul_right_spf]
      apply sumRangeR_congr; intro s1 _
      rw [pow_add_spf]; grind
    rw [houter]
    have hm := mul_le_mul_of_nonneg_right (sumRangeR_pair_mgf_4_3 R)
      (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg_spf h43_nn E) (ofNat_nonneg 4)) (pow_nonneg_spf (ofNat_nonneg 16) m)) (pow_nonneg_spf h34_nn (L + 1)))
    have h16 : ofNat 4 * ofNat 4 = (ofNat 16 : EReal) := by rw [← ofNat_mul]
    have hpow : (ofNat 16 : EReal) ^ (m + 1) = (ofNat 16) ^ m * ofNat 16 := rfl
    rw [hpow, ← h16]; grind

/-- Exact single-step averaged window sum `≤ 399 / 400` for EVERY `R : Nat`! -/
theorem sumRangeR_winCap_avg_le (R : Nat) :
    sumRangeR R (fun s1 =>
      if s1 = 0 then 0 else ((1 : EReal) / 2) ^ (s1 + 1) * ((1 / ofNat 8) * sumRangeR 8 (fun d => winCap d s1))) ≤
      ofNat 399 / ofNat 400 := by
  have h1 : ∀ s1, s1 < R →
      (if s1 = 0 then (0 : EReal)
       else ((1 : EReal) / 2) ^ (s1 + 1) * ((1 / ofNat 8) * sumRangeR 8 (fun d => winCap d s1))) =
      ((1 : EReal) / 2) ^ (s1 + 1) * (if s1 = 2 then ofNat 99 / ofNat 50 else ofNat s1) := fun s1 _ => by
    by_cases hs0 : s1 = 0
    · subst hs0
      have hne02 : (0 : Nat) ≠ 2 := by decide
      simp only [hne02, ↓reduceIte, ofNat_zero, EReal.mul_zero]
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
  have h399 : 1 - ((1 : EReal) / 2) ^ (2 + 1) * (1 / ofNat 50) = ofNat 399 / ofNat 400 := by
    have h2e : (2 : EReal) = ofNat 2 := rfl
    have h8 : ((1 : EReal) / 2) ^ (2 + 1) = 1 / ofNat 8 := by
      have hc2 : (2 : EReal) * inv 2 = 1 := mul_inv_cancel (ne_of_lt (ofNat_pos (by decide : 0 < 2))).symm
      have h8e : (ofNat 8 : EReal) = 2 * 2 * 2 := by rw [h2e, ← ofNat_mul, ← ofNat_mul]
      change ((1 * ((1 : EReal) / 2)) * ((1 : EReal) / 2)) * ((1 : EReal) / 2) = _
      rw [div_eq_mul_inv, div_eq_mul_inv, h8e, inv_mul_rev, inv_mul_rev]; grind
    have h400 : (ofNat 400 : EReal) = ofNat 8 * ofNat 50 := by rw [← ofNat_mul]
    have h399e : (ofNat 400 : EReal) = ofNat 399 + 1 := by rw [← ofNat_one, ← ofNat_add]
    have hc8 := mul_inv_cancel (ne_of_lt (ofNat_pos (by decide : 0 < 8))).symm
    have hc50 := mul_inv_cancel (ne_of_lt (ofNat_pos (by decide : 0 < 50))).symm
    rw [h8, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, h400, inv_mul_rev]
    rw [h400] at h399e; grind
  rw [← h399]
  by_cases hR3 : 2 < R
  · have hle : sumRangeR R (fun s1 => ((1 : EReal) / 2) ^ (s1 + 1) * (if s1 = 2 then ofNat 99 / ofNat 50 else ofNat s1)) +
        ((1 : EReal) / 2) ^ (2 + 1) * (1 / ofNat 50) ≤
        sumRangeR R (fun s1 => ((1 : EReal) / 2) ^ (s1 + 1) * ofNat s1) := by
      have hterm : ((1 : EReal) / 2) ^ (2 + 1) * (1 / ofNat 50) =
          sumRangeR R (fun s => if s = 2 then ((1 : EReal) / 2) ^ (2 + 1) * (1 / ofNat 50) else 0) := by
        have hsp : R = 2 + (1 + (R - 3)) := by omega
        conv => rhs; arg 1; rw [hsp]
        conv => rhs; rw [sumRangeR_append_spf, sumRangeR_append_spf]
        conv => rhs; rhs; lhs; rw [sumRangeR_succ, sumRangeR_zero, EReal.zero_add]
        have hz1 : sumRangeR 2 (fun s => if s = 2 then ((1 : EReal) / 2) ^ (2 + 1) * (1 / ofNat 50) else 0) = 0 := by
          have hz : ∀ s, s < 2 → (if s = 2 then ((1 : EReal) / 2) ^ (2 + 1) * (1 / ofNat 50) else 0) = 0 := fun s hs => by
            have hne : s ≠ 2 := by omega
            simp only [hne, ↓reduceIte]
          rw [sumRangeR_congr hz, sumRangeR_zero_fn]
        have hz2 : sumRangeR (R - 3) (fun i => if 2 + (1 + i) = 2 then ((1 : EReal) / 2) ^ (2 + 1) * (1 / ofNat 50) else 0) = 0 := by
          have hz : ∀ i, i < R - 3 → (if 2 + (1 + i) = 2 then ((1 : EReal) / 2) ^ (2 + 1) * (1 / ofNat 50) else 0) = 0 := fun i _ => by
            have hne : 2 + (1 + i) ≠ 2 := by omega
            simp only [hne, ↓reduceIte]
          rw [sumRangeR_congr hz, sumRangeR_zero_fn]
        rw [hz1, hz2, EReal.zero_add, EReal.add_zero]
        simp only [Nat.add_zero, ↓reduceIte]
      rw [hterm, ← sumRangeR_add]
      apply sumRangeR_le; intro s _
      by_cases hs2 : s = 2
      · subst hs2; simp only [↓reduceIte, h99]; grind
      · simp only [hs2, ↓reduceIte, EReal.add_zero]; exact le_refl _
    have hprob := sumRangeR_pair_prob_le_one R
    grind
  · have hle1 : sumRangeR R (fun s1 => ((1 : EReal) / 2) ^ (s1 + 1) * (if s1 = 2 then ofNat 99 / ofNat 50 else ofNat s1)) ≤
        sumRangeR 2 (fun s1 => ((1 : EReal) / 2) ^ (s1 + 1) * ofNat s1) := by
      have hpt : sumRangeR R (fun s1 => ((1 : EReal) / 2) ^ (s1 + 1) * (if s1 = 2 then ofNat 99 / ofNat 50 else ofNat s1)) ≤
          sumRangeR R (fun s1 => ((1 : EReal) / 2) ^ (s1 + 1) * ofNat s1) := by
        apply sumRangeR_le; intro s1 _
        by_cases hs2 : s1 = 2
        · subst hs2; simp only [↓reduceIte, h99]
          have hnn : (0 : EReal) ≤ 1 / ofNat 50 := div_nonneg (le_of_lt zero_lt_one) (ofNat_nonneg 50)
          exact mul_le_mul_of_nonneg_left (by grind) (pow_nonneg_spf half_nonneg_spf 3)
        · simp only [hs2, ↓reduceIte]; exact le_refl _
      exact le_trans hpt (sumRangeR_mono_len_spf (by omega) fun s1 _ =>
        mul_nonneg (pow_nonneg_spf half_nonneg_spf (s1 + 1)) (ofNat_nonneg s1))
    have hprob := sumRangeR_pair_prob_le_one 3
    rw [sumRangeR_succ] at hprob
    have h50 : (1 : EReal) / ofNat 50 ≤ ofNat 2 := by
      rw [div_le_iff (ofNat_pos (by decide : 0 < 50)), ← ofNat_mul]; exact ofNat_le_iff.mpr (by decide)
    have hm := mul_le_mul_of_nonneg_left h50 (pow_nonneg_spf half_nonneg_spf 3)
    grind

/-- Exact double-sum product-range splitting helper `∑_{u < a * b} f u = ∑_{r < b} ∑_{q < a} f (r + b * q)`. -/
theorem sumRangeR_mul_split_ssf (a b : Nat) (f : Nat → EReal) :
    sumRangeR (a * b) f = sumRangeR b (fun r => sumRangeR a (fun q => f (r + b * q))) := by
  induction a with
  | zero =>
    rw [Nat.zero_mul, sumRangeR_zero]
    symm
    have h0 : ∀ r, r < b → sumRangeR 0 (fun q => f (r + b * q)) = 0 := fun _ _ => sumRangeR_zero _
    rw [sumRangeR_congr h0, sumRangeR_zero_fn]
  | succ a iha =>
    rw [Nat.succ_mul, sumRangeR_append_spf, iha]
    have hR : sumRangeR b (fun r => sumRangeR (a + 1) (fun q => f (r + b * q))) =
        sumRangeR b (fun r => sumRangeR a (fun q => f (r + b * q))) +
        sumRangeR b (fun r => f (r + b * a)) := by
      rw [← sumRangeR_add]
      apply sumRangeR_congr; intro r _
      rw [sumRangeR_succ]
    rw [hR]; congr 1
    apply sumRangeR_congr; intro r _
    congr 1; grind

/-- Exact single-window `top3At` 8-element average for odd `a`:
    for `4 ≤ E` and ANY `r0`, `∑_{d < 8} w (top3At a E (8 * (r0 + 2^(E - 4) * d) + 1)) = ∑_{d < 8} w d`! -/
theorem sumRangeR_top3At_step8 {a E : Nat} (ha : a % 2 = 1) (hE4 : 4 ≤ E) (r0 : Nat) (w : Nat → EReal) :
    sumRangeR 8 (fun d => w (top3At a E (8 * (r0 + 2 ^ (E - 4) * d) + 1))) = sumRangeR 8 w := by
  have htop_d : ∀ d, top3At a E (8 * (r0 + 2 ^ (E - 4) * d) + 1) =
      (a * d + top3At a E (8 * r0 + 1)) % 8 := fun d => by
    unfold top3At
    let S := 2 ^ (E - 1)
    have hSpos : 0 < S := pow2_pos_spf (E - 1)
    have hsplit8 : 8 * 2 ^ (E - 4) = S := by
      dsimp only [S]; have : (8 : Nat) = 2 ^ 3 := rfl
      rw [this, ← Nat.pow_add]; congr 1; omega
    have h8 : 8 * (r0 + 2 ^ (E - 4) * d) + 1 = (8 * r0 + 1) + S * d := by
      rw [Nat.mul_add, ← Nat.mul_assoc, hsplit8]; omega
    have h8S : 2 ^ (E + 2) = 8 * S := by
      dsimp only [S]; have : (8 : Nat) = 2 ^ 3 := rfl
      rw [this, ← Nat.pow_add]; congr 1; omega
    rw [h8, Nat.mul_add, h8S]
    let q := (a * (8 * r0 + 1)) / S
    let rem := (a * (8 * r0 + 1)) % S
    have hqr : a * (8 * r0 + 1) = S * q + rem := (Nat.div_add_mod _ _).symm
    have hrem_lt : rem < S := Nat.mod_lt _ hSpos
    have hL_eq : (a * (8 * r0 + 1) + a * (S * d)) % (8 * S) = S * ((a * d + q) % 8) + rem := by
      have h1 : a * (8 * r0 + 1) + a * (S * d) = S * (a * d + q) + rem := by rw [hqr]; grind
      rw [h1]
      have hdiv8 := (Nat.div_add_mod (a * d + q) 8).symm
      have h2 : S * (a * d + q) + rem = (8 * S) * ((a * d + q) / 8) + (S * ((a * d + q) % 8) + rem) := by
        conv => lhs; lhs; rhs; rw [hdiv8]
        grind
      rw [h2, Nat.mul_add_mod]
      have hlt8 : (a * d + q) % 8 < 8 := Nat.mod_lt _ (by decide)
      have hlt_tot : S * ((a * d + q) % 8) + rem < 8 * S := by
        have : S * ((a * d + q) % 8) + S ≤ S * 8 := by
          rw [show S * ((a * d + q) % 8) + S = S * (((a * d + q) % 8) + 1) by grind]
          exact Nat.mul_le_mul_left S (by omega)
        omega
      exact Nat.mod_eq_of_lt hlt_tot
    have hR_q : ((a * (8 * r0 + 1)) % (8 * S)) / S = q % 8 := by
      have hdiv8 := (Nat.div_add_mod q 8).symm
      have h2 : a * (8 * r0 + 1) = (8 * S) * (q / 8) + (S * (q % 8) + rem) := by
        rw [hqr]
        conv => lhs; lhs; rhs; rw [hdiv8]
        grind
      rw [h2, Nat.mul_add_mod]
      have hlt8 : q % 8 < 8 := Nat.mod_lt _ (by decide)
      have hlt_tot : S * (q % 8) + rem < 8 * S := by
        have : S * (q % 8) + S ≤ S * 8 := by
          rw [show S * (q % 8) + S = S * (q % 8 + 1) by grind]
          exact Nat.mul_le_mul_left S (by omega)
        omega
      rw [Nat.mod_eq_of_lt hlt_tot, Nat.mul_add_div hSpos, Nat.div_eq_of_lt hrem_lt, Nat.add_zero]
    rw [hL_eq, Nat.mul_add_div hSpos, Nat.div_eq_of_lt hrem_lt, Nat.add_zero, hR_q]
    change (a * d + q) % 8 = (a * d + q % 8) % 8
    rw [Nat.add_mod, Nat.add_mod (a * d) (q % 8), Nat.mod_mod]
  have hcongr : sumRangeR 8 (fun d => w (top3At a E (8 * (r0 + 2 ^ (E - 4) * d) + 1))) =
      sumRangeR 8 (fun d => w ((a * d + top3At a E (8 * r0 + 1)) % 8)) :=
    sumRangeR_congr fun d _ => by rw [htop_d d]
  rw [hcongr]
  exact sumRangeR_affine_odd_pow2_bij ha (top3At a E (8 * r0 + 1)) 3 w

/-- **Induction 3 — Martingale-Filtration Uniform Average of `chainGood2` (`chainGood2_avg_le`)**:
    For EVERY `R, L, base` (`base % 2 = 1`), `m, t0, E, r0` (`4 ≤ E`):
      `∑_{v < 2^(L + 1 - E)} chainGood2 R L base m t0 E (8 * (r0 + 2^(E - 4) * v) + 1)
         ≤ 2^(L + 1 - E) * (399 / 400)^m`! -/
theorem chainGood2_avg_le {R L base : Nat} (hbase : base % 2 = 1) :
    ∀ (m t0 E r0 : Nat), 4 ≤ E →
      sumRangeR (2 ^ (L + 1 - E)) (fun v => chainGood2 R L base m t0 E (8 * (r0 + 2 ^ (E - 4) * v) + 1)) ≤
        ofNat (2 ^ (L + 1 - E)) * (ofNat 399 / ofNat 400) ^ m := by
  have hodd_a : ∀ t, (9 ^ t * base) % 2 = 1 := fun t => by
    have h9 : 9 ^ t % 2 = 1 := by
      induction t with | zero => decide | succ t iht => rw [Nat.pow_succ, Nat.mul_mod, iht]
    rw [Nat.mul_mod, h9, hbase]
  intro m
  induction m with
  | zero =>
    intro t0 E r0 _
    unfold chainGood2
    change sumRangeR (2 ^ (L + 1 - E)) (fun _ => if E ≤ L then (1 : EReal) else 0) ≤ ofNat (2 ^ (L + 1 - E)) * 1
    rw [sumRangeR_const, EReal.mul_one]
    split
    · rw [EReal.mul_one]; exact le_refl _
    · rw [EReal.mul_zero]; exact ofNat_nonneg _
  | succ m ih =>
    intro t0 E r0 hE4
    unfold chainGood2
    rw [sumRangeR_swap_spf]
    have h1 : sumRangeR R (fun s1 => sumRangeR (2 ^ (L + 1 - E)) (fun v =>
          if s1 = 0 then 0
          else ((1 : EReal) / 2) ^ (s1 + 1) * winCap (top3At (9 ^ t0 * base) E (8 * (r0 + 2 ^ (E - 4) * v) + 1)) s1 *
            sumRangeR R (fun s2 =>
              if s2 = 0 then 0
              else ((1 : EReal) / 2) ^ (s2 + 1) * ofNat s2 *
                chainGood2 R L base m (t0 + 2) (E + (s1 + 1) + (s2 + 1)) (8 * (r0 + 2 ^ (E - 4) * v) + 1)))) ≤
        sumRangeR R (fun s1 =>
          (if s1 = 0 then 0 else ((1 : EReal) / 2) ^ (s1 + 1) * ((1 / ofNat 8) * sumRangeR 8 (fun d => winCap d s1))) *
            (ofNat (2 ^ (L + 1 - E)) * (ofNat 399 / ofNat 400) ^ m)) := by
      apply sumRangeR_le; intro s1 _
      by_cases hs1 : s1 = 0
      · subst hs1
        simp only [↓reduceIte, sumRangeR_zero_fn, EReal.zero_mul]; exact le_refl 0
      · simp only [hs1, ↓reduceIte]
        -- Pull `((1/2)^(s1+1))` outside and swap `v` inside `s2`!
        have hpull : sumRangeR (2 ^ (L + 1 - E)) (fun v =>
              ((1 : EReal) / 2) ^ (s1 + 1) * winCap (top3At (9 ^ t0 * base) E (8 * (r0 + 2 ^ (E - 4) * v) + 1)) s1 *
                sumRangeR R (fun s2 =>
                  if s2 = 0 then 0
                  else ((1 : EReal) / 2) ^ (s2 + 1) * ofNat s2 *
                    chainGood2 R L base m (t0 + 2) (E + (s1 + 1) + (s2 + 1)) (8 * (r0 + 2 ^ (E - 4) * v) + 1))) =
            ((1 : EReal) / 2) ^ (s1 + 1) * sumRangeR R (fun s2 =>
              if s2 = 0 then 0
              else ((1 : EReal) / 2) ^ (s2 + 1) * ofNat s2 *
                sumRangeR (2 ^ (L + 1 - E)) (fun v =>
                  winCap (top3At (9 ^ t0 * base) E (8 * (r0 + 2 ^ (E - 4) * v) + 1)) s1 *
                    chainGood2 R L base m (t0 + 2) (E + (s1 + 1) + (s2 + 1)) (8 * (r0 + 2 ^ (E - 4) * v) + 1))) := by
          have hL : sumRangeR (2 ^ (L + 1 - E)) (fun v =>
                ((1 : EReal) / 2) ^ (s1 + 1) * winCap (top3At (9 ^ t0 * base) E (8 * (r0 + 2 ^ (E - 4) * v) + 1)) s1 *
                  sumRangeR R (fun s2 =>
                    if s2 = 0 then 0
                    else ((1 : EReal) / 2) ^ (s2 + 1) * ofNat s2 *
                      chainGood2 R L base m (t0 + 2) (E + (s1 + 1) + (s2 + 1)) (8 * (r0 + 2 ^ (E - 4) * v) + 1))) =
              sumRangeR (2 ^ (L + 1 - E)) (fun v => sumRangeR R (fun s2 =>
                if s2 = 0 then 0
                else ((1 : EReal) / 2) ^ (s1 + 1) * (((1 : EReal) / 2) ^ (s2 + 1) * ofNat s2 *
                  (winCap (top3At (9 ^ t0 * base) E (8 * (r0 + 2 ^ (E - 4) * v) + 1)) s1 *
                    chainGood2 R L base m (t0 + 2) (E + (s1 + 1) + (s2 + 1)) (8 * (r0 + 2 ^ (E - 4) * v) + 1))))) := by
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
        -- For EACH `s2 ≥ 1`, bound the `v`-sum by `((1/8) * ∑_{d < 8} winCap d s1) * 2^(L + 1 - E) * (399/400)^m`!
        have hs2_bd : ∀ s2, s2 < R →
            (if s2 = 0 then (0 : EReal)
             else ((1 : EReal) / 2) ^ (s2 + 1) * ofNat s2 *
               sumRangeR (2 ^ (L + 1 - E)) (fun v =>
                 winCap (top3At (9 ^ t0 * base) E (8 * (r0 + 2 ^ (E - 4) * v) + 1)) s1 *
                   chainGood2 R L base m (t0 + 2) (E + (s1 + 1) + (s2 + 1)) (8 * (r0 + 2 ^ (E - 4) * v) + 1))) ≤
            ((1 : EReal) / 2) ^ (s2 + 1) * ofNat s2 *
              (((1 / ofNat 8) * sumRangeR 8 (fun d => winCap d s1)) *
                (ofNat (2 ^ (L + 1 - E)) * (ofNat 399 / ofNat 400) ^ m)) := fun s2 _ => by
          by_cases hs2 : s2 = 0
          · subst hs2; simp only [↓reduceIte, ofNat_zero, EReal.mul_zero, EReal.zero_mul]; exact le_refl 0
          · simp only [hs2, ↓reduceIte]
            apply mul_le_mul_of_nonneg_left _ (mul_nonneg (pow_nonneg_spf half_nonneg_spf _) (ofNat_nonneg _))
            let E' := E + (s1 + 1) + (s2 + 1)
            have hE'_ge : E + 4 ≤ E' := by dsimp only [E']; omega
            by_cases hE'L : E' ≤ L
            · -- Split `2^(L + 1 - E) = 2^(L + 1 - E') * 2^(E' - E)` (`v = v_lo + 2^(E' - E) * v'`)!
              have hsp_v : 2 ^ (L + 1 - E) = 2 ^ (L + 1 - E') * 2 ^ (E' - E) := by
                rw [← Nat.pow_add]; congr 1; omega
              rw [hsp_v, sumRangeR_mul_split_ssf]
              have hinner_v : ∀ v_lo, v_lo < 2 ^ (E' - E) →
                  sumRangeR (2 ^ (L + 1 - E')) (fun v' =>
                    winCap (top3At (9 ^ t0 * base) E (8 * (r0 + 2 ^ (E - 4) * (v_lo + 2 ^ (E' - E) * v')) + 1)) s1 *
                      chainGood2 R L base m (t0 + 2) E' (8 * (r0 + 2 ^ (E - 4) * (v_lo + 2 ^ (E' - E) * v')) + 1)) ≤
                  winCap (top3At (9 ^ t0 * base) E (8 * (r0 + 2 ^ (E - 4) * v_lo) + 1)) s1 *
                    (ofNat (2 ^ (L + 1 - E')) * (ofNat 399 / ofNat 400) ^ m) := fun v_lo _ => by
                let r0' := r0 + 2 ^ (E - 4) * v_lo
                have harg_eq : ∀ v', r0 + 2 ^ (E - 4) * (v_lo + 2 ^ (E' - E) * v') = r0' + 2 ^ (E' - 4) * v' := fun v' => by
                  dsimp only [r0']
                  have hpow : 2 ^ (E - 4) * 2 ^ (E' - E) = 2 ^ (E' - 4) := by
                    rw [← Nat.pow_add]; congr 1; omega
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
                  rcases hdiv with ⟨t, ht⟩
                  rw [h8, Nat.mul_add, ht, show (9 ^ t0 * base) * (2 ^ (E + 2) * t * v') =
                      2 ^ (E + 2) * ((9 ^ t0 * base) * t * v') by ac_rfl, Nat.add_mul_mod_self_left]
                have hrew : sumRangeR (2 ^ (L + 1 - E')) (fun v' =>
                      winCap (top3At (9 ^ t0 * base) E (8 * (r0 + 2 ^ (E - 4) * (v_lo + 2 ^ (E' - E) * v')) + 1)) s1 *
                        chainGood2 R L base m (t0 + 2) E' (8 * (r0 + 2 ^ (E - 4) * (v_lo + 2 ^ (E' - E) * v')) + 1)) =
                    winCap (top3At (9 ^ t0 * base) E (8 * r0' + 1)) s1 *
                      sumRangeR (2 ^ (L + 1 - E')) (fun v' =>
                        chainGood2 R L base m (t0 + 2) E' (8 * (r0' + 2 ^ (E' - 4) * v') + 1)) := by
                  rw [← sumRangeR_mul_left]
                  apply sumRangeR_congr; intro v' _
                  rw [harg_eq v', htop_indep v']
                rw [hrew]
                exact mul_le_mul_of_nonneg_left (ih (t0 + 2) E' r0' (by omega)) (winCap_nonneg _ _)
              refine le_trans (sumRangeR_le hinner_v) ?_
              rw [sumRangeR_mul_right_spf]
              -- Now evaluate `∑_{v_lo < 2^(E' - E)} winCap (top3At ... E (8*(r0 + 2^(E-4)*v_lo) + 1)) s1`!
              have hsp_lo : 2 ^ (E' - E) = 2 ^ (E' - E - 3) * 8 := by
                have : (8 : Nat) = 2 ^ 3 := rfl
                rw [this, ← Nat.pow_add]; congr 1; omega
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
                        have : (64 : Nat) = 2 ^ 6 := rfl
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
              -- Match `ofNat (2^(E' - E - 3)) * sumRangeR 8 * (ofNat (2^(L + 1 - E')) * ...) = (1/8) * sumRangeR 8 * (ofNat (2^(L + 1 - E)) * ...)`!
              have hpow_comb : ofNat (2 ^ (E' - E - 3)) * ofNat (2 ^ (L + 1 - E')) =
                  (1 / ofNat 8) * ofNat (2 ^ (L + 1 - E)) := by
                have hc8 := mul_inv_cancel (ne_of_lt (ofNat_pos (by decide : 0 < 8))).symm
                have h8eq : ofNat 8 * (ofNat (2 ^ (E' - E - 3)) * ofNat (2 ^ (L + 1 - E'))) =
                    ofNat (2 ^ (L + 1 - E)) := by
                  rw [← ofNat_mul, ← ofNat_mul, ← Nat.pow_add]
                  congr 1
                  have : (8 : Nat) = 2 ^ 3 := rfl
                  rw [this, ← Nat.pow_add]; congr 1; omega
                rw [div_eq_mul_inv, ← h8eq]; grind
              have hfin : ofNat (2 ^ (E' - E - 3)) * sumRangeR 8 (fun d => winCap d s1) *
                    (ofNat (2 ^ (L + 1 - E')) * (ofNat 399 / ofNat 400) ^ m) =
                  (ofNat (2 ^ (E' - E - 3)) * ofNat (2 ^ (L + 1 - E'))) *
                    (sumRangeR 8 (fun d => winCap d s1) * (ofNat 399 / ofNat 400) ^ m) := by grind
              rw [hfin, hpow_comb]; grind
            · -- `L < E'`: every `chainGood2 m ... E'` is `0`!
              have hz : ∀ v, v < 2 ^ (L + 1 - E) →
                  winCap (top3At (9 ^ t0 * base) E (8 * (r0 + 2 ^ (E - 4) * v) + 1)) s1 *
                    chainGood2 R L base m (t0 + 2) E' (8 * (r0 + 2 ^ (E - 4) * v) + 1) = 0 := fun v _ => by
                rw [chainGood2_eq_zero_of_gt (by omega), EReal.mul_zero]
              rw [sumRangeR_congr hz, sumRangeR_zero_fn]
              exact mul_nonneg (mul_nonneg (div_nonneg (le_of_lt zero_lt_one) (ofNat_nonneg 8))
                  (sumRangeR_nonneg fun d _ => winCap_nonneg d s1))
                (mul_nonneg (ofNat_nonneg _) (pow_nonneg_spf (div_nonneg (ofNat_nonneg 399) (ofNat_nonneg 400)) m))
        have hs2_sum := sumRangeR_le hs2_bd
        rw [sumRangeR_mul_right_spf] at hs2_sum
        have hprob1 := sumRangeR_pair_prob_le_one R
        have hR_nn : 0 ≤ ((1 / ofNat 8) * sumRangeR 8 (fun d => winCap d s1)) *
            (ofNat (2 ^ (L + 1 - E)) * (ofNat 399 / ofNat 400) ^ m) :=
          mul_nonneg (mul_nonneg (div_nonneg (le_of_lt zero_lt_one) (ofNat_nonneg 8))
              (sumRangeR_nonneg fun d _ => winCap_nonneg d s1))
            (mul_nonneg (ofNat_nonneg _) (pow_nonneg_spf (div_nonneg (ofNat_nonneg 399) (ofNat_nonneg 400)) m))
        have h2 := le_trans hs2_sum (by have := mul_le_mul_of_nonneg_right hprob1 hR_nn; rwa [EReal.one_mul] at this)
        have h3 := mul_le_mul_of_nonneg_left h2 (pow_nonneg_spf half_nonneg_spf (s1 + 1))
        grind
    refine le_trans h1 ?_
    rw [sumRangeR_mul_right_spf]
    have hm := mul_le_mul_of_nonneg_right (sumRangeR_winCap_avg_le R)
      (mul_nonneg (ofNat_nonneg (2 ^ (L + 1 - E))) (pow_nonneg_spf (div_nonneg (ofNat_nonneg 399) (ofNat_nonneg 400)) m))
    have hpow : (ofNat 399 / ofNat 400) ^ (m + 1) = (ofNat 399 / ofNat 400) ^ m * (ofNat 399 / ofNat 400) := rfl
    rw [hpow]; grind

/-- Warm-up 2-pair wrappers (`warmGood`, `warmOver`, `phiGoodEven`, `phiGoodOdd`) for Regime 3! -/
noncomputable def warmGood (R L base M S0 x : Nat) : EReal :=
  sumRangeR R (fun s0 =>
    if s0 = 0 then 0
    else ((1 : EReal) / 2) ^ (s0 + 1) * ofNat s0 *
      sumRangeR R (fun s1 =>
        if s1 = 0 then 0
        else ((1 : EReal) / 2) ^ (s1 + 1) * ofNat s1 *
          chainGood2 R L base M 2 (S0 + (s0 + 1) + (s1 + 1)) x))

noncomputable def warmOver (R L M S0 : Nat) : EReal :=
  sumRangeR R (fun s0 =>
    ((1 : EReal) / 2) ^ (s0 + 1) * ofNat s0 *
      sumRangeR R (fun s1 =>
        ((1 : EReal) / 2) ^ (s1 + 1) * ofNat s1 *
          chainOver2 R L M (S0 + (s0 + 1) + (s1 + 1))))

noncomputable def phiGoodEven (R L base M x : Nat) : EReal :=
  sumRangeR R (fun a1 => ((1 : EReal) / 2) ^ (a1 + 1) *
    sumRangeR R (fun a2 => ((1 : EReal) / 2) ^ (a2 + 1) * warmGood R L base M (a1 + 1 + (a2 + 1)) x))

noncomputable def phiGoodOdd (R L base M x : Nat) : EReal :=
  sumRangeR R (fun a => ((1 : EReal) / 2) ^ (a + 1) * warmGood R L base M (a + 1) x)

theorem chainGood2_le_one (R L base m t0 E x : Nat) : chainGood2 R L base m t0 E x ≤ 1 := by
  induction m generalizing t0 E with
  | zero =>
    unfold chainGood2; split
    · exact le_refl 1
    · exact le_of_lt zero_lt_one
  | succ m ih =>
    unfold chainGood2
    have h1 : sumRangeR R (fun s1 =>
          if s1 = 0 then 0
          else ((1 : EReal) / 2) ^ (s1 + 1) * winCap (top3At (9 ^ t0 * base) E x) s1 *
            sumRangeR R (fun s2 =>
              if s2 = 0 then 0
              else ((1 : EReal) / 2) ^ (s2 + 1) * ofNat s2 *
                chainGood2 R L base m (t0 + 2) (E + (s1 + 1) + (s2 + 1)) x)) ≤
        sumRangeR R (fun s1 => ((1 : EReal) / 2) ^ (s1 + 1) * ofNat s1) := by
      apply sumRangeR_le; intro s1 _
      split
      · exact mul_nonneg (pow_nonneg_spf half_nonneg_spf _) (ofNat_nonneg _)
      · have hwin_le : winCap (top3At (9 ^ t0 * base) E x) s1 ≤ ofNat s1 := by
          unfold winCap; split
          · rename_i hs2; subst hs2; split
            · rw [div_le_iff (ofNat_pos (by decide : 0 < 25)), ← ofNat_mul]; exact ofNat_le_iff.mpr (by decide)
            · exact le_refl _
          · exact le_refl _
        have hs2_le : sumRangeR R (fun s2 =>
              if s2 = 0 then 0
              else ((1 : EReal) / 2) ^ (s2 + 1) * ofNat s2 *
                chainGood2 R L base m (t0 + 2) (E + (s1 + 1) + (s2 + 1)) x) ≤ 1 := by
          refine le_trans (sumRangeR_le fun s2 _ => ?_) (sumRangeR_pair_prob_le_one R)
          split
          · exact mul_nonneg (pow_nonneg_spf half_nonneg_spf (s2 + 1)) (ofNat_nonneg s2)
          · have h := mul_le_mul_of_nonneg_left (ih (t0 + 2) (E + (s1 + 1) + (s2 + 1)))
              (mul_nonneg (pow_nonneg_spf half_nonneg_spf (s2 + 1)) (ofNat_nonneg s2))
            rwa [EReal.mul_one] at h
        have h := mul_le_mul_of_nonneg_left hs2_le
          (mul_nonneg (pow_nonneg_spf half_nonneg_spf (s1 + 1)) (winCap_nonneg (top3At (9 ^ t0 * base) E x) s1))
        rw [EReal.mul_one] at h
        exact le_trans h (mul_le_mul_of_nonneg_left hwin_le (pow_nonneg_spf half_nonneg_spf (s1 + 1)))
    exact le_trans h1 (sumRangeR_pair_prob_le_one R)

theorem warmGood_nonneg (R L base M S0 x : Nat) : 0 ≤ warmGood R L base M S0 x := by
  unfold warmGood
  apply sumRangeR_nonneg; intro s0 _; split
  · exact le_refl 0
  · apply mul_nonneg (mul_nonneg (pow_nonneg_spf half_nonneg_spf _) (ofNat_nonneg _))
    apply sumRangeR_nonneg; intro s1 _; split
    · exact le_refl 0
    · exact mul_nonneg (mul_nonneg (pow_nonneg_spf half_nonneg_spf _) (ofNat_nonneg _)) (chainGood2_nonneg _ _ _ _ _ _ _)

theorem warmGood_le_one (R L base M S0 x : Nat) : warmGood R L base M S0 x ≤ 1 := by
  unfold warmGood
  refine le_trans (sumRangeR_le fun s0 _ => ?_) (sumRangeR_pair_prob_le_one R)
  split
  · exact mul_nonneg (pow_nonneg_spf half_nonneg_spf _) (ofNat_nonneg _)
  · have hs1 : sumRangeR R (fun s1 =>
          if s1 = 0 then 0 else ((1 : EReal) / 2) ^ (s1 + 1) * ofNat s1 *
            chainGood2 R L base M 2 (S0 + (s0 + 1) + (s1 + 1)) x) ≤ 1 := by
      refine le_trans (sumRangeR_le fun s1 _ => ?_) (sumRangeR_pair_prob_le_one R)
      split
      · exact mul_nonneg (pow_nonneg_spf half_nonneg_spf _) (ofNat_nonneg _)
      · have h := mul_le_mul_of_nonneg_left (chainGood2_le_one R L base M 2 (S0 + (s0 + 1) + (s1 + 1)) x)
          (mul_nonneg (pow_nonneg_spf half_nonneg_spf (s1 + 1)) (ofNat_nonneg s1))
        rwa [EReal.mul_one] at h
    have h := mul_le_mul_of_nonneg_left hs1 (mul_nonneg (pow_nonneg_spf half_nonneg_spf (s0 + 1)) (ofNat_nonneg s0))
    rwa [EReal.mul_one] at h

theorem phiGoodEven_nonneg (R L base M x : Nat) : 0 ≤ phiGoodEven R L base M x :=
  sumRangeR_nonneg fun _ _ => mul_nonneg (pow_nonneg_spf half_nonneg_spf _)
    (sumRangeR_nonneg fun _ _ => mul_nonneg (pow_nonneg_spf half_nonneg_spf _) (warmGood_nonneg _ _ _ _ _ _))

theorem phiGoodOdd_nonneg (R L base M x : Nat) : 0 ≤ phiGoodOdd R L base M x :=
  sumRangeR_nonneg fun _ _ => mul_nonneg (pow_nonneg_spf half_nonneg_spf _) (warmGood_nonneg _ _ _ _ _ _)

theorem phiGoodEven_le_one (R L base M x : Nat) : phiGoodEven R L base M x ≤ 1 := by
  unfold phiGoodEven
  refine le_trans (sumRangeR_le fun a1 _ => ?_) (sumRangeR_geom_half_le_one R)
  have h2 : sumRangeR R (fun a2 => ((1 : EReal) / 2) ^ (a2 + 1) * warmGood R L base M (a1 + 1 + (a2 + 1)) x) ≤ 1 := by
    refine le_trans (sumRangeR_le fun a2 _ => ?_) (sumRangeR_geom_half_le_one R)
    have h := mul_le_mul_of_nonneg_left (warmGood_le_one R L base M (a1 + 1 + (a2 + 1)) x) (pow_nonneg_spf half_nonneg_spf (a2 + 1))
    rwa [EReal.mul_one] at h
  have h := mul_le_mul_of_nonneg_left h2 (pow_nonneg_spf half_nonneg_spf (a1 + 1))
  rwa [EReal.mul_one] at h

theorem phiGoodOdd_le_one (R L base M x : Nat) : phiGoodOdd R L base M x ≤ 1 := by
  unfold phiGoodOdd
  refine le_trans (sumRangeR_le fun a _ => ?_) (sumRangeR_geom_half_le_one R)
  have h := mul_le_mul_of_nonneg_left (warmGood_le_one R L base M (a + 1) x) (pow_nonneg_spf half_nonneg_spf (a + 1))
  rwa [EReal.mul_one] at h

theorem warmOver_le (R L M S0 : Nat) :
    warmOver R L M S0 ≤
      (ofNat 4 / ofNat 3) ^ S0 * (ofNat 16) ^ (M + 1) * (ofNat 3 / ofNat 4) ^ (L + 1) := by
  have h := chainOver2_le R L (M + 1) S0
  exact h

theorem warmGood_avg_le {R L base M S0 : Nat} (hbase : base % 2 = 1) (hL4 : 4 ≤ L) (hS0 : 1 ≤ S0) :
    sumRangeR (2 ^ (L - 3)) (fun u => warmGood R L base M S0 (8 * u + 1)) ≤
      ofNat (2 ^ (L - 3)) * (ofNat 399 / ofNat 400) ^ M := by
  unfold warmGood
  rw [sumRangeR_swap_spf]
  have h1 : sumRangeR R (fun s0 => sumRangeR (2 ^ (L - 3)) (fun u =>
        if s0 = 0 then 0
        else ((1 : EReal) / 2) ^ (s0 + 1) * ofNat s0 *
          sumRangeR R (fun s1 =>
            if s1 = 0 then 0
            else ((1 : EReal) / 2) ^ (s1 + 1) * ofNat s1 *
              chainGood2 R L base M 2 (S0 + (s0 + 1) + (s1 + 1)) (8 * u + 1)))) ≤
      sumRangeR R (fun s0 => ((1 : EReal) / 2) ^ (s0 + 1) * ofNat s0 *
        (ofNat (2 ^ (L - 3)) * (ofNat 399 / ofNat 400) ^ M)) := by
    apply sumRangeR_le; intro s0 _
    by_cases hs0 : s0 = 0
    · subst hs0; simp only [↓reduceIte, sumRangeR_zero_fn, ofNat_zero, EReal.mul_zero, EReal.zero_mul]; exact le_refl 0
    · simp only [hs0, ↓reduceIte]
      rw [sumRangeR_mul_left]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (pow_nonneg_spf half_nonneg_spf _) (ofNat_nonneg _))
      rw [sumRangeR_swap_spf]
      have h2 : sumRangeR R (fun s1 => sumRangeR (2 ^ (L - 3)) (fun u =>
            if s1 = 0 then 0
            else ((1 : EReal) / 2) ^ (s1 + 1) * ofNat s1 *
              chainGood2 R L base M 2 (S0 + (s0 + 1) + (s1 + 1)) (8 * u + 1))) ≤
          sumRangeR R (fun s1 => ((1 : EReal) / 2) ^ (s1 + 1) * ofNat s1 *
            (ofNat (2 ^ (L - 3)) * (ofNat 399 / ofNat 400) ^ M)) := by
        apply sumRangeR_le; intro s1 _
        by_cases hs1 : s1 = 0
        · subst hs1; simp only [↓reduceIte, sumRangeR_zero_fn, ofNat_zero, EReal.mul_zero, EReal.zero_mul]; exact le_refl 0
        · simp only [hs1, ↓reduceIte]
          rw [sumRangeR_mul_left]
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg (pow_nonneg_spf half_nonneg_spf _) (ofNat_nonneg _))
          let E2 := S0 + (s0 + 1) + (s1 + 1)
          have hE2_ge : 5 ≤ E2 := by dsimp only [E2]; omega
          by_cases hE2L : E2 ≤ L
          · have hsp : 2 ^ (L - 3) = 2 ^ (L + 1 - E2) * 2 ^ (E2 - 4) := by
              rw [← Nat.pow_add]; congr 1; omega
            rw [hsp, sumRangeR_mul_split_ssf]
            have hinner := sumRangeR_le (n := 2 ^ (E2 - 4)) fun r0 _ =>
              chainGood2_avg_le (R := R) (L := L) hbase M 2 E2 r0 (by omega)
            refine le_trans hinner ?_
            rw [sumRangeR_const]
            have hcomb : ofNat (2 ^ (E2 - 4)) * (ofNat (2 ^ (L + 1 - E2)) * (ofNat 399 / ofNat 400) ^ M) =
                ofNat (2 ^ (L + 1 - E2) * 2 ^ (E2 - 4)) * (ofNat 399 / ofNat 400) ^ M := by
              rw [ofNat_mul]; grind
            rw [hcomb]
            exact le_refl _
          · have hz : ∀ u, u < 2 ^ (L - 3) → chainGood2 R L base M 2 E2 (8 * u + 1) = 0 := fun u _ =>
              chainGood2_eq_zero_of_gt (by omega)
            rw [sumRangeR_congr hz, sumRangeR_zero_fn]
            exact mul_nonneg (ofNat_nonneg _) (pow_nonneg_spf (div_nonneg (ofNat_nonneg 399) (ofNat_nonneg 400)) M)
      refine le_trans h2 ?_
      rw [sumRangeR_mul_right_spf]
      have h := mul_le_mul_of_nonneg_right (sumRangeR_pair_prob_le_one R)
        (mul_nonneg (ofNat_nonneg (2 ^ (L - 3))) (pow_nonneg_spf (div_nonneg (ofNat_nonneg 399) (ofNat_nonneg 400)) M))
      rwa [EReal.one_mul] at h
  refine le_trans h1 ?_
  rw [sumRangeR_mul_right_spf]
  have h := mul_le_mul_of_nonneg_right (sumRangeR_pair_prob_le_one R)
    (mul_nonneg (ofNat_nonneg (2 ^ (L - 3))) (pow_nonneg_spf (div_nonneg (ofNat_nonneg 399) (ofNat_nonneg 400)) M))
  rwa [EReal.one_mul] at h

theorem phiGoodEven_avg_le {R L base M : Nat} (hbase : base % 2 = 1) (hL4 : 4 ≤ L) :
    sumRangeR (2 ^ (L - 3)) (fun u => phiGoodEven R L base M (8 * u + 1)) ≤
      ofNat (2 ^ (L - 3)) * (ofNat 399 / ofNat 400) ^ M := by
  unfold phiGoodEven
  rw [sumRangeR_swap_spf]
  have h1 : sumRangeR R (fun a1 => sumRangeR (2 ^ (L - 3)) (fun u =>
        ((1 : EReal) / 2) ^ (a1 + 1) * sumRangeR R (fun a2 =>
          ((1 : EReal) / 2) ^ (a2 + 1) * warmGood R L base M (a1 + 1 + (a2 + 1)) (8 * u + 1)))) ≤
      sumRangeR R (fun a1 => ((1 : EReal) / 2) ^ (a1 + 1) *
        (ofNat (2 ^ (L - 3)) * (ofNat 399 / ofNat 400) ^ M)) := by
    apply sumRangeR_le; intro a1 _
    rw [sumRangeR_mul_left]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg_spf half_nonneg_spf _)
    rw [sumRangeR_swap_spf]
    have h2 : sumRangeR R (fun a2 => sumRangeR (2 ^ (L - 3)) (fun u =>
          ((1 : EReal) / 2) ^ (a2 + 1) * warmGood R L base M (a1 + 1 + (a2 + 1)) (8 * u + 1))) ≤
        sumRangeR R (fun a2 => ((1 : EReal) / 2) ^ (a2 + 1) *
          (ofNat (2 ^ (L - 3)) * (ofNat 399 / ofNat 400) ^ M)) := by
      apply sumRangeR_le; intro a2 _
      rw [sumRangeR_mul_left]
      exact mul_le_mul_of_nonneg_left (warmGood_avg_le hbase hL4 (by omega)) (pow_nonneg_spf half_nonneg_spf _)
    refine le_trans h2 ?_
    rw [sumRangeR_mul_right_spf]
    have h := mul_le_mul_of_nonneg_right (sumRangeR_geom_half_le_one R)
      (mul_nonneg (ofNat_nonneg (2 ^ (L - 3))) (pow_nonneg_spf (div_nonneg (ofNat_nonneg 399) (ofNat_nonneg 400)) M))
    rwa [EReal.one_mul] at h
  refine le_trans h1 ?_
  rw [sumRangeR_mul_right_spf]
  have h := mul_le_mul_of_nonneg_right (sumRangeR_geom_half_le_one R)
    (mul_nonneg (ofNat_nonneg (2 ^ (L - 3))) (pow_nonneg_spf (div_nonneg (ofNat_nonneg 399) (ofNat_nonneg 400)) M))
  rwa [EReal.one_mul] at h

theorem phiGoodOdd_avg_le {R L base M : Nat} (hbase : base % 2 = 1) (hL4 : 4 ≤ L) :
    sumRangeR (2 ^ (L - 3)) (fun u => phiGoodOdd R L base M (8 * u + 1)) ≤
      ofNat (2 ^ (L - 3)) * (ofNat 399 / ofNat 400) ^ M := by
  unfold phiGoodOdd
  rw [sumRangeR_swap_spf]
  have h1 : sumRangeR R (fun a => sumRangeR (2 ^ (L - 3)) (fun u =>
        ((1 : EReal) / 2) ^ (a + 1) * warmGood R L base M (a + 1) (8 * u + 1))) ≤
      sumRangeR R (fun a => ((1 : EReal) / 2) ^ (a + 1) *
        (ofNat (2 ^ (L - 3)) * (ofNat 399 / ofNat 400) ^ M)) := by
    apply sumRangeR_le; intro a _
    rw [sumRangeR_mul_left]
    exact mul_le_mul_of_nonneg_left (warmGood_avg_le hbase hL4 (by omega)) (pow_nonneg_spf half_nonneg_spf _)
  refine le_trans h1 ?_
  rw [sumRangeR_mul_right_spf]
  have h := mul_le_mul_of_nonneg_right (sumRangeR_geom_half_le_one R)
    (mul_nonneg (ofNat_nonneg (2 ^ (L - 3))) (pow_nonneg_spf (div_nonneg (ofNat_nonneg 399) (ofNat_nonneg 400)) M))
  rwa [EReal.one_mul] at h

/-- Exact geometric MGF at `z = 4/3`: `∑_{a < R} (1/2)^(a+1) * (4/3)^(a+1) ≤ 2`! -/
theorem sumRangeR_geom_mgf_4_3 (R : Nat) :
    sumRangeR R (fun a => ((1 : EReal) / 2) ^ (a + 1) * (ofNat 4 / ofNat 3) ^ (a + 1)) ≤ 2 := by
  have h2e : (2 : EReal) = ofNat 2 := rfl
  have h23_eq : ((1 : EReal) / 2) * (ofNat 4 / ofNat 3) = ofNat 2 / ofNat 3 := by
    have hc2 : (2 : EReal) * inv 2 = 1 := mul_inv_cancel (ne_of_lt (ofNat_pos (by decide : 0 < 2))).symm
    have h42 : (ofNat 4 : EReal) = 2 * 2 := by rw [h2e, ← ofNat_mul]
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, h42, ← h2e]; grind
  have hrew : sumRangeR R (fun a => ((1 : EReal) / 2) ^ (a + 1) * (ofNat 4 / ofNat 3) ^ (a + 1)) =
      sumRangeR R (fun a => (ofNat 2 / ofNat 3) ^ (a + 1)) :=
    sumRangeR_congr fun a _ => by rw [← mul_pow_spf, h23_eq]
  rw [hrew]
  have h23_nn : (0 : EReal) ≤ ofNat 2 / ofNat 3 := div_nonneg (ofNat_nonneg 2) (ofNat_nonneg 3)
  have htel : ∀ N, (ofNat 1 / ofNat 3) * sumRangeR N (fun a => (ofNat 2 / ofNat 3) ^ (a + 1)) =
      (ofNat 2 / ofNat 3) * (1 - (ofNat 2 / ofNat 3) ^ N) := by
    intro N; induction N with
    | zero => rw [sumRangeR_zero, EReal.mul_zero]; change _ = (ofNat 2 / ofNat 3) * (1 - 1); grind
    | succ m ih =>
      rw [sumRangeR_succ, EReal.mul_add, ih]
      have h13 : (ofNat 1 / ofNat 3 : EReal) = 1 - ofNat 2 / ofNat 3 := by
        have hc3 := mul_inv_cancel (ne_of_lt (ofNat_pos (by decide : 0 < 3))).symm
        have h3e : (ofNat 3 : EReal) = 1 + ofNat 2 := by rw [← ofNat_one, ← ofNat_add]
        rw [div_eq_mul_inv, div_eq_mul_inv, ofNat_one]; grind
      have hpow : (ofNat 2 / ofNat 3) ^ (m + 1) = (ofNat 2 / ofNat 3) ^ m * (ofNat 2 / ofNat 3) := rfl
      rw [h13, hpow]; grind
  have hle : (ofNat 1 / ofNat 3) * sumRangeR R (fun a => (ofNat 2 / ofNat 3) ^ (a + 1)) ≤ ofNat 2 / ofNat 3 := by
    rw [htel R]
    have h1 : (1 : EReal) - (ofNat 2 / ofNat 3) ^ R ≤ 1 := by have := pow_nonneg_spf h23_nn R; grind
    have hm := mul_le_mul_of_nonneg_left h1 h23_nn
    rwa [EReal.mul_one] at hm
  have hm := mul_le_mul_of_nonneg_left hle (ofNat_nonneg 3)
  have hc3 := mul_inv_cancel (ne_of_lt (ofNat_pos (by decide : 0 < 3))).symm
  have hL : ofNat 3 * ((ofNat 1 / ofNat 3) * sumRangeR R (fun a => (ofNat 2 / ofNat 3) ^ (a + 1))) =
      sumRangeR R (fun a => (ofNat 2 / ofNat 3) ^ (a + 1)) := by
    rw [div_eq_mul_inv, ofNat_one]; grind
  have hR : ofNat 3 * (ofNat 2 / ofNat 3) = 2 := by rw [div_eq_mul_inv, ← h2e]; grind
  rwa [hL, hR] at hm

/-- Named threshold exponents so Lean never evaluates `2^300` or `2^600` as raw literals. -/
def D0_exp : Nat := 300
def D0_exp2 : Nat := 600

/-- **Master Regime 3 Bound (`M_bound_regime3`)**:
    For `q > 2 ^ Q0_exp`, `1 ≤ r`, `4 * r < 3^(2*q)`, `r % 3 ≠ 0`, `D := v2Nat r`, `q ≤ D * D`:
    let `L := bitLenNat D / 3` (`L ≥ 100`), `M := (L - 12) / 16` (`M ≥ 5`), `shift := 4 * M + 6`.
    If `∀ q' < q, ∀ ξ', ξ' % 3 ≠ 0 → M_bound q' R ξ' ≤ F_decay q'`, then
      `M_bound q R r ≤ ((ofNat 399 / ofNat 400) ^ M + ofNat 4 * (ofNat 16) ^ (M + 1) * (ofNat 3 / ofNat 4) ^ (L + 1) +
        ((1 : EReal) / 2) ^ (L + 2)) * F_decay (q / 32) +
        (ofNat 3 / ofNat 2) ^ (shift + 3) * (ofNat 3125 / ofNat 3456) ^ (D / 5)`! -/
theorem M_bound_regime3 {q R r : Nat} (hq : 2 ^ Q0_exp < q) (hr1 : 1 ≤ r)
    (hr4 : 4 * r < 3 ^ (2 * q)) (hr3 : r % 3 ≠ 0)
    (hDsq : q ≤ v2Nat r * v2Nat r)
    (hIH : ∀ q', q' < q → ∀ ξ', ξ' % 3 ≠ 0 → M_bound q' R ξ' ≤ F_decay q') :
    let D := v2Nat r
    let L := bitLenNat D / 3
    let M := (L - 12) / 16
    let shift := 4 * M + 6
    M_bound q R r ≤
      ((ofNat 399 / ofNat 400) ^ M +
       ofNat 4 * (ofNat 16) ^ (M + 1) * (ofNat 3 / ofNat 4) ^ (L + 1) +
       ((1 : EReal) / 2) ^ (L + 2)) * F_decay (q / 32) +
      (ofNat 3 / ofNat 2) ^ (shift + 3) * (ofNat 3125 / ofNat 3456) ^ (D / 5) := by
  dsimp only
  let D := v2Nat r
  let L := bitLenNat D / 3
  let M := (L - 12) / 16
  let shift := 4 * M + 6
  let c := inv2Pow3 (2 * q - 1)
  obtain ⟨r0, hr0_odd, hr_eq⟩ := v2Nat_factor hr1
  have hr0_not3 : r0 % 3 ≠ 0 := by
    intro h0; apply hr3; rw [hr_eq, Nat.mul_mod, h0]; simp
  -- Basic size bounds: `D > 2 ^ D0_exp`, `bitLenNat D ≥ 301`, `L ≥ 100`, `M ≥ 5`, `q / 32 ≥ 1`, `5 * D < 16 * q`!
  have hD_ge : 2 ^ D0_exp < D := by
    by_cases hle : D ≤ 2 ^ D0_exp
    · exfalso
      have hsq : D * D ≤ 2 ^ D0_exp * 2 ^ D0_exp := Nat.mul_le_mul hle hle
      have hpow : 2 ^ D0_exp * 2 ^ D0_exp = 2 ^ D0_exp2 := by rw [← Nat.pow_add]; congr 1
      have h601 : 2 ^ D0_exp2 < 2 ^ Q0_exp := Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : D0_exp2 < Q0_exp)
      have hDsq' : q ≤ D * D := hDsq
      have hchain : q < 2 ^ Q0_exp := Nat.lt_of_le_of_lt (Nat.le_trans hDsq' (by rwa [hpow] at hsq)) h601
      exact absurd hq (Nat.not_lt.mpr (Nat.le_of_lt hchain))
    · omega
  have hblD_ge : 301 ≤ bitLenNat D := by
    have h1 := bitLenNat_mono (Nat.le_of_lt hD_ge)
    rw [bitLenNat_pow2 D0_exp] at h1; exact h1
  have hL_ge : 100 ≤ L := by dsimp only [L]; omega
  have hM_ge : 5 ≤ M := by dsimp only [M]; omega
  have h5D_lt : 5 * D < 16 * q := by
    have h2D_lt : 2 ^ D < 3 ^ (2 * q) := by
      have hr0_pos : 1 ≤ r0 := by omega
      have h1 : 2 ^ D ≤ r := by rw [hr_eq]; exact Nat.le_mul_of_pos_right _ hr0_pos
      omega
    exact five_mul_lt_sixteen_of_pow2_lt_pow3 (by have := pow2_pos_spf Q0_exp; omega) h2D_lt
  -- Construct odd `base < 2 ^ L` with `(base * 3 ^ (2 * q - 2) + r0) % 2 ^ L = 0`!
  have h3pow_odd : 3 ^ (2 * q - 2) % 2 = 1 := by
    clear hq hr1 hr4 hr3 hDsq hIH hr0_odd hr_eq hr0_not3 hD_ge hblD_ge hL_ge hM_ge h5D_lt
    induction (2 * q - 2) with | zero => decide | succ k ih => rw [Nat.pow_succ, Nat.mul_mod, ih]
  obtain ⟨inv3, hinv3_odd, hinv3_eq⟩ := exists_odd_inv_pow2 h3pow_odd L
  have h1ltL : 1 < 2 ^ L := by have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 1 ≤ L); omega
  rw [Nat.mod_eq_of_lt h1ltL] at hinv3_eq
  let rem0 := (r0 * inv3) % 2 ^ L
  have hrem0_lt : rem0 < 2 ^ L := Nat.mod_lt _ (pow2_pos_spf L)
  have hrem0_odd : rem0 % 2 = 1 := by
    dsimp only [rem0]
    have hdiv : 2 ∣ 2 ^ L := ⟨2 ^ (L - 1), by conv => lhs; rw [show L = (L - 1) + 1 by omega]; rw [Nat.pow_succ, Nat.mul_comm]⟩
    rw [Nat.mod_mod_of_dvd _ hdiv, Nat.mul_mod, hr0_odd, hinv3_odd]
  let base := 2 ^ L - rem0
  have hbase_odd : base % 2 = 1 := by
    have h2L_ev : 2 ^ L % 2 = 0 := by
      have hdiv : 2 ∣ 2 ^ L := ⟨2 ^ (L - 1), by conv => lhs; rw [show L = (L - 1) + 1 by omega]; rw [Nat.pow_succ, Nat.mul_comm]⟩
      rcases hdiv with ⟨t, ht⟩; rw [ht]; omega
    dsimp only [base]; omega
  have hbase_cong : (base * 3 ^ (2 * q - 2) + r0) % 2 ^ L = 0 := by
    have hsum : base * 3 ^ (2 * q - 2) + r0 + rem0 * 3 ^ (2 * q - 2) = 2 ^ L * 3 ^ (2 * q - 2) + r0 := by
      have hadd : base + rem0 = 2 ^ L := by dsimp only [base]; omega
      calc base * 3 ^ (2 * q - 2) + r0 + rem0 * 3 ^ (2 * q - 2)
          = (base + rem0) * 3 ^ (2 * q - 2) + r0 := by grind
        _ = 2 ^ L * 3 ^ (2 * q - 2) + r0 := by rw [hadd]
    have hrem_mul : (rem0 * 3 ^ (2 * q - 2)) % 2 ^ L = r0 % 2 ^ L := by
      dsimp only [rem0]
      rw [Nat.mul_mod ((r0 * inv3) % 2 ^ L), Nat.mod_mod, ← Nat.mul_mod,
          show r0 * inv3 * 3 ^ (2 * q - 2) = r0 * (3 ^ (2 * q - 2) * inv3) by ac_rfl,
          Nat.mul_mod r0, hinv3_eq, Nat.mul_one, Nat.mod_mod]
    have h1 : ((base * 3 ^ (2 * q - 2) + r0) % 2 ^ L + r0 % 2 ^ L) % 2 ^ L = r0 % 2 ^ L := by
      conv => lhs; arg 1; rhs; rw [← hrem_mul]
      rw [← Nat.add_mod, hsum, Nat.mul_add_mod]
    have hltA := Nat.mod_lt (base * 3 ^ (2 * q - 2) + r0) (pow2_pos_spf L)
    have hltB := Nat.mod_lt r0 (pow2_pos_spf L)
    by_cases hA0 : (base * 3 ^ (2 * q - 2) + r0) % 2 ^ L = 0
    · exact hA0
    · exfalso
      by_cases hlt : (base * 3 ^ (2 * q - 2) + r0) % 2 ^ L + r0 % 2 ^ L < 2 ^ L
      · rw [Nat.mod_eq_of_lt hlt] at h1; omega
      · have heq : (base * 3 ^ (2 * q - 2) + r0) % 2 ^ L + r0 % 2 ^ L =
            ((base * 3 ^ (2 * q - 2) + r0) % 2 ^ L + r0 % 2 ^ L - 2 ^ L) + 2 ^ L := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h1; omega
  -- Size bound `L + 20 ≤ q / 1000` (via `bitLenNat n ≤ n` and `D < 4 * q`):
  have hL_tiny : 1000 * (L + 20) ≤ q := by
    -- Show `1000 * (bitLenNat (4 * q) / 3 + 20) ≤ q` for `q > 2 ^ 601`:
    -- Even simpler: `bitLenNat n ≤ 600 + n / 2^590`? No, prove `∀ m, 2^100 ≤ m → 10000 * bitLenNat m ≤ m`!
    have hbl_small : ∀ m, 2 ^ 30 ≤ m → 10000 * bitLenNat m ≤ m := by
      have hpow_ge : ∀ b, 30 ≤ b → 10000 * (b + 1) ≤ 2 ^ b := by
        intro b hb
        induction b with
        | zero => omega
        | succ b ihb =>
          by_cases hb30 : b < 30
          · have hb29 : b = 29 := by omega
            subst hb29; decide
          · have h1 := ihb (by omega)
            rw [Nat.pow_succ]; omega
      intro m hm
      have hbl_ge : 31 ≤ bitLenNat m := by
        have := bitLenNat_mono hm; rw [bitLenNat_pow2 30] at this; exact this
      have h1 := hpow_ge (bitLenNat m - 1) (by omega)
      have h2 := pow2_bitLenNat_sub_one_le (by have := pow2_pos_spf 30; omega : 1 ≤ m)
      have h3 : bitLenNat m - 1 + 1 = bitLenNat m := by omega
      rw [h3] at h1; omega
    have h4q_ge : 2 ^ 30 ≤ 4 * q := by
      have h1 : 2 ^ 30 ≤ 2 ^ Q0_exp := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by decide)
      omega
    have hD_le_4q : D ≤ 4 * q := by omega
    have hbl_le : bitLenNat D ≤ bitLenNat (4 * q) := bitLenNat_mono hD_le_4q
    have h1 := hbl_small (4 * q) h4q_ge
    dsimp only [L]
    have hq_big : 2 ^ 30 ≤ q := Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by decide : 30 ≤ Q0_exp)) hq)
    have h230 : (2 ^ 30 : Nat) = 1073741824 := by decide
    omega
  let B := F_decay (q / 32)
  have hB_nn : 0 ≤ B := F_decay_nonneg _
  have hq32_pos : 1 ≤ q / 32 := by omega
  -- Step 1: For EVERY good `k ≤ D` (`5 * (k + shift) < 3 * D`), bound `Phi_unroll q R c r k D`!
  have hPhi_good : ∀ k, k < D + 1 → ¬ (5 * (k + shift) ≥ 3 * D) →
      Phi_unroll q R c r k D ≤
        ((if k % 2 = 0 then phiGoodEven R L base M (9 ^ (k / 2) % 2 ^ L)
          else phiGoodOdd R L base M (9 ^ (k / 2) % 2 ^ L)) +
         ofNat 4 * (ofNat 16) ^ (M + 1) * (ofNat 3 / ofNat 4) ^ (L + 1)) * B := fun k hk hgood => by
    let τ := k / 2
    let q1 := q - τ - 1
    have h5k_lt : 5 * (k + shift) ≤ 3 * D := by omega
    have h25τ : 25 * τ < 24 * q := by dsimp only [τ]; omega
    have hq_rem_ge : q / 32 ≤ q1 - 2 - 2 * M := by dsimp only [q1, M, shift]; omega
    have hq1_big : 2 * M + 4 < q1 := by dsimp only [q1, M, shift]; omega
    have hq_ne : q - τ ≠ 0 := by omega
    -- Zero-wrap `r0 < 3 ^ (2 * (q1 - 2 - 2 * M))`!
    have h3lt2 : 3 ^ (k + shift) < 2 ^ D := pow3_lt_pow2_of_five_mul_le (by omega) h5k_lt
    have hr0_lt_end : r0 < 3 ^ (2 * (q1 - 2 - 2 * M)) := by
      have hexp : 2 * q = 2 * (q1 - 2 - 2 * M) + (2 * τ + 4 * M + 6) := by dsimp only [q1]; omega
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
    -- For EVERY `S0 ≥ 1`, bound `M_bound q1 R (c ^ (D + S0) * r) ≤ (warmGood R L base M S0 (9^τ % 2^L) + warmOver R L M S0) * B`!
    have hM_S0 : ∀ S0, 1 ≤ S0 →
        M_bound q1 R (c ^ (D + S0) * r) ≤
          (warmGood R L base M S0 (9 ^ τ % 2 ^ L) + warmOver R L M S0) * B := fun S0 hS0 => by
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
      -- Reduce `c ^ (D + S0) * r ≡ c1 ^ S0 * r0 (mod 3 ^ (2 * q1))`!
      have hred : M_bound q1 R (c ^ (D + S0) * r) = M_bound q1 R (c1 ^ S0 * r0) := by
        rw [← M_bound_mod, ← M_bound_mod (ξ := c1 ^ S0 * r0)]
        congr 1
        rw [Nat.mul_mod, hpow_mod c c1 (3 ^ (2 * q1)) (D + S0) (by rw [← hc_c1, Nat.mod_mod]),
            ← Nat.mul_mod, Nat.pow_add, Nat.mul_comm (c1 ^ D), Nat.mul_assoc, hr_eq,
            Nat.mul_mod (c1 ^ S0), inv2Pow3_pow_mul_pow2_mod (by omega : 1 ≤ 2 * q1) D r0, ← Nat.mul_mod]
      rw [hred]
      -- Unroll 2 warm-up pairs (`q1 → q1 - 1 → q1 - 2`), then call `M_bound_le_chain2`!
      have hstep0 := M_bound_step_le (q1 - 1) R (c1 ^ S0 * r0)
      rw [show q1 - 1 + 1 = q1 by omega, show 2 * (q1 - 1) + 2 = 2 * q1 by omega,
          show 2 * (q1 - 1) + 1 = 2 * q1 - 1 by omega] at hstep0
      refine le_trans hstep0 ?_
      unfold warmGood warmOver
      rw [EReal.add_mul, ← sumRangeR_mul_right_spf, ← sumRangeR_mul_right_spf, ← sumRangeR_add]
      apply sumRangeR_le; intro s0 _
      have hM1_eq : M_bound (q1 - 1) R (c1 ^ (s0 + 1) * (c1 ^ S0 * r0)) =
          M_bound (q1 - 1) R (c2 ^ (S0 + (s0 + 1)) * r0) := by
        rw [← M_bound_mod, ← M_bound_mod (ξ := c2 ^ (S0 + (s0 + 1)) * r0)]
        congr 1
        rw [← Nat.mul_assoc, ← Nat.pow_add, show s0 + 1 + S0 = S0 + (s0 + 1) by omega,
            Nat.mul_mod, hpow_mod c1 c2 (3 ^ (2 * (q1 - 1))) _ (by rw [← hc1_c2, Nat.mod_mod]),
            ← Nat.mul_mod]
      rw [hM1_eq]
      have hstep1 := M_bound_step_le (q1 - 2) R (c2 ^ (S0 + (s0 + 1)) * r0)
      rw [show q1 - 2 + 1 = q1 - 1 by omega, show 2 * (q1 - 2) + 2 = 2 * (q1 - 1) by omega,
          show 2 * (q1 - 2) + 1 = 2 * (q1 - 1) - 1 by omega] at hstep1
      have hM1_le : M_bound (q1 - 1) R (c2 ^ (S0 + (s0 + 1)) * r0) ≤
          sumRangeR R (fun s1 =>
            ((1 : EReal) / 2) ^ (s1 + 1) * pairCap (2 * (q1 - 1)) s1 (c2 ^ (S0 + (s0 + 1)) * r0) *
              ((chainGood2 R L base M 2 (S0 + (s0 + 1) + (s1 + 1)) (9 ^ τ % 2 ^ L) +
                chainOver2 R L M (S0 + (s0 + 1) + (s1 + 1))) * B)) := by
        refine le_trans hstep1 (sumRangeR_le fun s1 _ => ?_)
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg (pow_nonneg_spf half_nonneg_spf _) (pairCap_nonneg _ _ _))
        have hM2_eq : M_bound (q1 - 2) R (c2 ^ (s1 + 1) * (c2 ^ (S0 + (s0 + 1)) * r0)) =
            M_bound (q1 - 2) R (c3 ^ (S0 + (s0 + 1) + (s1 + 1)) * r0) := by
          rw [← M_bound_mod, ← M_bound_mod (ξ := c3 ^ (S0 + (s0 + 1) + (s1 + 1)) * r0)]
          congr 1
          rw [← Nat.mul_assoc, ← Nat.pow_add, show s1 + 1 + (S0 + (s0 + 1)) = S0 + (s0 + 1) + (s1 + 1) by omega,
              Nat.mul_mod, hpow_mod c2 c3 (3 ^ (2 * (q1 - 2))) _ (by rw [← hc2_c3, Nat.mod_mod]),
              ← Nat.mul_mod]
        rw [hM2_eq]
        have hcong_ch : (base * 3 ^ (2 * (q1 - 2 + 2 + τ)) + r0) % 2 ^ L = 0 := by
          simpa [show q1 - 2 + 2 + τ = q - 1 by dsimp only [q1]; omega,
                 show 2 * (q - 1) = 2 * q - 2 by omega] using hbase_cong
        exact M_bound_le_chain2 hr0_not3 hB_nn M (q1 - 2) 2 (S0 + (s0 + 1) + (s1 + 1)) τ
          (by omega) (by omega) hcong_ch hr0_lt_end
          (fun ξ' hξ' => le_trans (hIH _ (by omega) ξ' hξ') (F_decay_anti hq32_pos hq_rem_ge))
      refine le_trans (mul_le_mul_of_nonneg_left hM1_le (mul_nonneg (pow_nonneg_spf half_nonneg_spf _) (pairCap_nonneg _ _ _))) ?_
      have hdist : ((1 : EReal) / 2) ^ (s0 + 1) * pairCap (2 * q1) s0 (c1 ^ S0 * r0) *
            sumRangeR R (fun s1 =>
              ((1 : EReal) / 2) ^ (s1 + 1) * pairCap (2 * (q1 - 1)) s1 (c2 ^ (S0 + (s0 + 1)) * r0) *
                ((chainGood2 R L base M 2 (S0 + (s0 + 1) + (s1 + 1)) (9 ^ τ % 2 ^ L) +
                  chainOver2 R L M (S0 + (s0 + 1) + (s1 + 1))) * B)) =
          ((1 : EReal) / 2) ^ (s0 + 1) * pairCap (2 * q1) s0 (c1 ^ S0 * r0) *
            sumRangeR R (fun s1 =>
              ((1 : EReal) / 2) ^ (s1 + 1) * pairCap (2 * (q1 - 1)) s1 (c2 ^ (S0 + (s0 + 1)) * r0) *
                chainGood2 R L base M 2 (S0 + (s0 + 1) + (s1 + 1)) (9 ^ τ % 2 ^ L)) * B +
          ((1 : EReal) / 2) ^ (s0 + 1) * pairCap (2 * q1) s0 (c1 ^ S0 * r0) *
            sumRangeR R (fun s1 =>
              ((1 : EReal) / 2) ^ (s1 + 1) * pairCap (2 * (q1 - 1)) s1 (c2 ^ (S0 + (s0 + 1)) * r0) *
                chainOver2 R L M (S0 + (s0 + 1) + (s1 + 1))) * B := by
        have hinner : sumRangeR R (fun s1 =>
              ((1 : EReal) / 2) ^ (s1 + 1) * pairCap (2 * (q1 - 1)) s1 (c2 ^ (S0 + (s0 + 1)) * r0) *
                ((chainGood2 R L base M 2 (S0 + (s0 + 1) + (s1 + 1)) (9 ^ τ % 2 ^ L) +
                  chainOver2 R L M (S0 + (s0 + 1) + (s1 + 1))) * B)) =
            (sumRangeR R (fun s1 =>
              ((1 : EReal) / 2) ^ (s1 + 1) * pairCap (2 * (q1 - 1)) s1 (c2 ^ (S0 + (s0 + 1)) * r0) *
                chainGood2 R L base M 2 (S0 + (s0 + 1) + (s1 + 1)) (9 ^ τ % 2 ^ L)) +
             sumRangeR R (fun s1 =>
              ((1 : EReal) / 2) ^ (s1 + 1) * pairCap (2 * (q1 - 1)) s1 (c2 ^ (S0 + (s0 + 1)) * r0) *
                chainOver2 R L M (S0 + (s0 + 1) + (s1 + 1)))) * B := by
          rw [← sumRangeR_add, ← sumRangeR_mul_right_spf]
          exact sumRangeR_congr fun s1 _ => by grind
        rw [hinner]; grind
      rw [hdist]
      apply EReal.add_le_add
      · by_cases hs0 : s0 = 0
        · subst hs0; have hp0 : pairCap (2 * q1) 0 (c1 ^ S0 * r0) = 0 := by unfold pairCap; rfl
          simp only [↓reduceIte, hp0, EReal.mul_zero, EReal.zero_mul]; exact le_refl 0
        · simp only [hs0, ↓reduceIte]
          apply mul_le_mul_of_nonneg_right _ hB_nn
          exact mul_le_mul
            (mul_le_mul_of_nonneg_left (pairCap_le_ofNat _ _ _) (pow_nonneg_spf half_nonneg_spf _))
            (sumRangeR_le fun s1 _ => by
              by_cases hs1 : s1 = 0
              · subst hs1; have hp0 : pairCap (2 * (q1 - 1)) 0 (c2 ^ (S0 + (s0 + 1)) * r0) = 0 := by unfold pairCap; rfl
                simp only [↓reduceIte, hp0, EReal.mul_zero, EReal.zero_mul]; exact le_refl 0
              · simp only [hs1, ↓reduceIte]
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (pairCap_le_ofNat _ _ _) (pow_nonneg_spf half_nonneg_spf _))
                  (chainGood2_nonneg _ _ _ _ _ _ _))
            (sumRangeR_nonneg fun s1 _ => mul_nonneg (mul_nonneg (pow_nonneg_spf half_nonneg_spf _) (pairCap_nonneg _ _ _)) (chainGood2_nonneg _ _ _ _ _ _ _))
            (mul_nonneg (pow_nonneg_spf half_nonneg_spf _) (ofNat_nonneg _))
      · apply mul_le_mul_of_nonneg_right _ hB_nn
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left (pairCap_le_ofNat _ _ _) (pow_nonneg_spf half_nonneg_spf _))
          (sumRangeR_le fun s1 _ => mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pairCap_le_ofNat _ _ _) (pow_nonneg_spf half_nonneg_spf _))
            (chainOver2_nonneg _ _ _ _))
          (sumRangeR_nonneg fun s1 _ => mul_nonneg (mul_nonneg (pow_nonneg_spf half_nonneg_spf _) (pairCap_nonneg _ _ _)) (chainOver2_nonneg _ _ _ _))
          (mul_nonneg (pow_nonneg_spf half_nonneg_spf _) (ofNat_nonneg _))
    -- Now unfold `Phi_unroll q R c r k D` for even vs odd `k`!
    have hq_ne' : q - k / 2 ≠ 0 := hq_ne
    unfold Phi_unroll
    by_cases hev : k % 2 = 0
    · simp only [hev, ↓reduceIte]
      unfold G_unroll H_unroll; simp only [hq_ne', ↓reduceIte]
      have h1 : sumRangeR R (fun a1 => ((1 : EReal) / 2) ^ (a1 + 1) *
            sumRangeR R (fun a2 => ((1 : EReal) / 2) ^ (a2 + 1) * M_bound q1 R (c ^ (D + a1 + 1 + a2 + 1) * r))) ≤
          (phiGoodEven R L base M (9 ^ τ % 2 ^ L) +
           sumRangeR R (fun a1 => ((1 : EReal) / 2) ^ (a1 + 1) *
             sumRangeR R (fun a2 => ((1 : EReal) / 2) ^ (a2 + 1) * warmOver R L M (a1 + 1 + (a2 + 1))))) * B := by
        unfold phiGoodEven
        rw [EReal.add_mul, ← sumRangeR_mul_right_spf, ← sumRangeR_mul_right_spf, ← sumRangeR_add]
        apply sumRangeR_le; intro a1 _
        have hR1 : ((1 : EReal) / 2) ^ (a1 + 1) *
              sumRangeR R (fun a2 => ((1 : EReal) / 2) ^ (a2 + 1) * warmGood R L base M (a1 + 1 + (a2 + 1)) (9 ^ τ % 2 ^ L)) * B +
            ((1 : EReal) / 2) ^ (a1 + 1) *
              sumRangeR R (fun a2 => ((1 : EReal) / 2) ^ (a2 + 1) * warmOver R L M (a1 + 1 + (a2 + 1))) * B =
            ((1 : EReal) / 2) ^ (a1 + 1) *
              sumRangeR R (fun a2 => ((1 : EReal) / 2) ^ (a2 + 1) *
                ((warmGood R L base M (a1 + 1 + (a2 + 1)) (9 ^ τ % 2 ^ L) + warmOver R L M (a1 + 1 + (a2 + 1))) * B)) := by
          have h2 : sumRangeR R (fun a2 => ((1 : EReal) / 2) ^ (a2 + 1) *
                ((warmGood R L base M (a1 + 1 + (a2 + 1)) (9 ^ τ % 2 ^ L) + warmOver R L M (a1 + 1 + (a2 + 1))) * B)) =
              (sumRangeR R (fun a2 => ((1 : EReal) / 2) ^ (a2 + 1) * warmGood R L base M (a1 + 1 + (a2 + 1)) (9 ^ τ % 2 ^ L)) +
               sumRangeR R (fun a2 => ((1 : EReal) / 2) ^ (a2 + 1) * warmOver R L M (a1 + 1 + (a2 + 1)))) * B := by
            rw [← sumRangeR_add, ← sumRangeR_mul_right_spf]
            exact sumRangeR_congr fun a2 _ => by grind
          rw [h2]; grind
        rw [hR1]
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg_spf half_nonneg_spf _)
        apply sumRangeR_le; intro a2 _
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg_spf half_nonneg_spf _)
        have hS := hM_S0 (a1 + 1 + (a2 + 1)) (by omega)
        rwa [show D + (a1 + 1 + (a2 + 1)) = D + a1 + 1 + a2 + 1 by omega] at hS
      refine le_trans h1 (mul_le_mul_of_nonneg_right (EReal.add_le_add (le_refl _) ?_) hB_nn)
      -- Bound double-geometric overflow sum by `4 * 16^(M+1) * (3/4)^(L+1)`!
      have hov : sumRangeR R (fun a1 => ((1 : EReal) / 2) ^ (a1 + 1) *
            sumRangeR R (fun a2 => ((1 : EReal) / 2) ^ (a2 + 1) * warmOver R L M (a1 + 1 + (a2 + 1)))) ≤
          sumRangeR R (fun a1 => ((1 : EReal) / 2) ^ (a1 + 1) * (ofNat 4 / ofNat 3) ^ (a1 + 1)) *
          sumRangeR R (fun a2 => ((1 : EReal) / 2) ^ (a2 + 1) * (ofNat 4 / ofNat 3) ^ (a2 + 1)) *
          ((ofNat 16) ^ (M + 1) * (ofNat 3 / ofNat 4) ^ (L + 1)) := by
        have h2 : sumRangeR R (fun a1 => ((1 : EReal) / 2) ^ (a1 + 1) *
              sumRangeR R (fun a2 => ((1 : EReal) / 2) ^ (a2 + 1) * warmOver R L M (a1 + 1 + (a2 + 1)))) ≤
            sumRangeR R (fun a1 => ((1 : EReal) / 2) ^ (a1 + 1) * (ofNat 4 / ofNat 3) ^ (a1 + 1) *
              (sumRangeR R (fun a2 => ((1 : EReal) / 2) ^ (a2 + 1) * (ofNat 4 / ofNat 3) ^ (a2 + 1)) *
                ((ofNat 16) ^ (M + 1) * (ofNat 3 / ofNat 4) ^ (L + 1)))) := by
          apply sumRangeR_le; intro a1 _
          have hinner : sumRangeR R (fun a2 => ((1 : EReal) / 2) ^ (a2 + 1) * warmOver R L M (a1 + 1 + (a2 + 1))) ≤
              (ofNat 4 / ofNat 3) ^ (a1 + 1) *
                (sumRangeR R (fun a2 => ((1 : EReal) / 2) ^ (a2 + 1) * (ofNat 4 / ofNat 3) ^ (a2 + 1)) *
                  ((ofNat 16) ^ (M + 1) * (ofNat 3 / ofNat 4) ^ (L + 1))) := by
            rw [← sumRangeR_mul_right_spf, ← sumRangeR_mul_left]
            apply sumRangeR_le; intro a2 _
            have h := mul_le_mul_of_nonneg_left (warmOver_le R L M (a1 + 1 + (a2 + 1))) (pow_nonneg_spf half_nonneg_spf (a2 + 1))
            rw [pow_add_spf] at h; grind
          have hm := mul_le_mul_of_nonneg_left hinner (pow_nonneg_spf half_nonneg_spf (a1 + 1))
          grind
        refine le_trans h2 ?_
        rw [sumRangeR_mul_right_spf]; grind
      refine le_trans hov ?_
      have hg := sumRangeR_geom_mgf_4_3 R
      have hgnn : 0 ≤ sumRangeR R (fun a => ((1 : EReal) / 2) ^ (a + 1) * (ofNat 4 / ofNat 3) ^ (a + 1)) :=
        sumRangeR_nonneg fun a _ => mul_nonneg (pow_nonneg_spf half_nonneg_spf _) (pow_nonneg_spf (div_nonneg (ofNat_nonneg 4) (ofNat_nonneg 3)) _)
      have h4 : (2 : EReal) * 2 = ofNat 4 := by have h2e : (2 : EReal) = ofNat 2 := rfl; rw [h2e, ← ofNat_mul]
      have hprod := mul_le_mul hg hg hgnn (ofNat_nonneg 2)
      rw [h4] at hprod
      have hm := mul_le_mul_of_nonneg_right hprod
        (mul_nonneg (pow_nonneg_spf (ofNat_nonneg 16) (M + 1)) (pow_nonneg_spf (div_nonneg (ofNat_nonneg 3) (ofNat_nonneg 4)) (L + 1)))
      grind
    · simp only [hev, ↓reduceIte]
      unfold H_unroll; simp only [hq_ne', ↓reduceIte]
      have h1 : sumRangeR R (fun a => ((1 : EReal) / 2) ^ (a + 1) * M_bound q1 R (c ^ (D + a + 1) * r)) ≤
          (phiGoodOdd R L base M (9 ^ τ % 2 ^ L) +
           sumRangeR R (fun a => ((1 : EReal) / 2) ^ (a + 1) * warmOver R L M (a + 1))) * B := by
        unfold phiGoodOdd
        rw [EReal.add_mul, ← sumRangeR_mul_right_spf, ← sumRangeR_mul_right_spf, ← sumRangeR_add]
        apply sumRangeR_le; intro a _
        have hR1 : ((1 : EReal) / 2) ^ (a + 1) * warmGood R L base M (a + 1) (9 ^ τ % 2 ^ L) * B +
            ((1 : EReal) / 2) ^ (a + 1) * warmOver R L M (a + 1) * B =
            ((1 : EReal) / 2) ^ (a + 1) * ((warmGood R L base M (a + 1) (9 ^ τ % 2 ^ L) + warmOver R L M (a + 1)) * B) := by grind
        rw [hR1]
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg_spf half_nonneg_spf (a + 1))
        have hS := hM_S0 (a + 1) (by omega)
        rwa [show D + (a + 1) = D + a + 1 by omega] at hS
      refine le_trans h1 (mul_le_mul_of_nonneg_right (EReal.add_le_add (le_refl _) ?_) hB_nn)
      have hov : sumRangeR R (fun a => ((1 : EReal) / 2) ^ (a + 1) * warmOver R L M (a + 1)) ≤
          sumRangeR R (fun a => ((1 : EReal) / 2) ^ (a + 1) * (ofNat 4 / ofNat 3) ^ (a + 1)) *
            ((ofNat 16) ^ (M + 1) * (ofNat 3 / ofNat 4) ^ (L + 1)) := by
        rw [← sumRangeR_mul_right_spf]
        apply sumRangeR_le; intro a _
        have h := mul_le_mul_of_nonneg_left (warmOver_le R L M (a + 1)) (pow_nonneg_spf half_nonneg_spf (a + 1))
        grind
      refine le_trans hov ?_
      have hg : sumRangeR R (fun a => ((1 : EReal) / 2) ^ (a + 1) * (ofNat 4 / ofNat 3) ^ (a + 1)) ≤ ofNat 4 :=
        le_trans (sumRangeR_geom_mgf_4_3 R) (ofNat_le_iff.mpr (by decide : 2 ≤ 4))
      have hm := mul_le_mul_of_nonneg_right hg
        (mul_nonneg (pow_nonneg_spf (ofNat_nonneg 16) (M + 1)) (pow_nonneg_spf (div_nonneg (ofNat_nonneg 3) (ofNat_nonneg 4)) (L + 1)))
      grind
  -- Step 2: Unroll `M_bound q R r` to `D` via `M_bound_pascal_unroll`, split bulk vs Chernoff tail!
  refine le_trans (M_bound_pascal_unroll q R r D) ?_
  let ovConst : EReal := ofNat 4 * (ofNat 16) ^ (M + 1) * (ofNat 3 / ofNat 4) ^ (L + 1)
  have hov_nn : 0 ≤ ovConst :=
    mul_nonneg (mul_nonneg (ofNat_nonneg 4) (pow_nonneg_spf (ofNat_nonneg 16) (M + 1)))
      (pow_nonneg_spf (div_nonneg (ofNat_nonneg 3) (ofNat_nonneg 4)) (L + 1))
  have hsplit_tail : sumRangeR (D + 1) (fun k => ofNat (binomNat D k) * ((1 : EReal) / 2) ^ D * Phi_unroll q R c r k D) ≤
      (sumRangeR (D + 1) (fun k => ofNat (binomNat D k) * ((1 : EReal) / 2) ^ D *
          (if k % 2 = 0 then phiGoodEven R L base M (9 ^ (k / 2) % 2 ^ L)
           else phiGoodOdd R L base M (9 ^ (k / 2) % 2 ^ L))) +
       ovConst) * B +
      sumRangeR (D + 1) (fun k => if 5 * (k + shift) ≥ 3 * D then ofNat (binomNat D k) * ((1 : EReal) / 2) ^ D else 0) := by
    have htot1 : sumRangeR (D + 1) (fun k => ofNat (binomNat D k) * ((1 : EReal) / 2) ^ D) = 1 := by
      have h := binom_mgf_eq D 1
      have h1 : sumRangeR (D + 1) (fun k => ofNat (binomNat D k) * ((1 : EReal) / 2) ^ D * (1 : EReal) ^ k) =
          sumRangeR (D + 1) (fun k => ofNat (binomNat D k) * ((1 : EReal) / 2) ^ D) :=
        sumRangeR_congr fun k _ => by rw [one_pow_spf, EReal.mul_one]
      have h2 : ((1 : EReal) + 1) / 2 = 1 := by
        have hc2 : (2 : EReal) * inv 2 = 1 := mul_inv_cancel (ne_of_lt (ofNat_pos (by decide : 0 < 2))).symm
        rw [div_eq_mul_inv]; grind
      rw [h1, h2, one_pow_spf] at h; exact h
    have hov_sum : ovConst = sumRangeR (D + 1) (fun k => ofNat (binomNat D k) * ((1 : EReal) / 2) ^ D * ovConst) := by
      rw [sumRangeR_mul_right_spf, htot1, EReal.one_mul]
    conv => rhs; lhs; lhs; rhs; rw [hov_sum]
    rw [← sumRangeR_add, ← sumRangeR_mul_right_spf, ← sumRangeR_add]
    apply sumRangeR_le; intro k hk
    have hcoeff_nn : 0 ≤ ofNat (binomNat D k) * ((1 : EReal) / 2) ^ D :=
      mul_nonneg (ofNat_nonneg _) (pow_nonneg_spf half_nonneg_spf D)
    have hpg_nn : 0 ≤ (if k % 2 = 0 then phiGoodEven R L base M (9 ^ (k / 2) % 2 ^ L)
        else phiGoodOdd R L base M (9 ^ (k / 2) % 2 ^ L)) := by
      split
      · exact phiGoodEven_nonneg _ _ _ _ _
      · exact phiGoodOdd_nonneg _ _ _ _ _
    by_cases hbad : 5 * (k + shift) ≥ 3 * D
    · simp only [hbad, ↓reduceIte]
      have hle1 := mul_le_mul_of_nonneg_left (Phi_unroll_le_one q R c r k D) hcoeff_nn
      rw [EReal.mul_one] at hle1
      have hbulk_nn : 0 ≤ (ofNat (binomNat D k) * ((1 : EReal) / 2) ^ D *
          (if k % 2 = 0 then phiGoodEven R L base M (9 ^ (k / 2) % 2 ^ L)
           else phiGoodOdd R L base M (9 ^ (k / 2) % 2 ^ L)) +
          ofNat (binomNat D k) * ((1 : EReal) / 2) ^ D * ovConst) * B := by
        have h1 := mul_nonneg hcoeff_nn hpg_nn
        have h2 := mul_nonneg hcoeff_nn hov_nn
        exact mul_nonneg (by grind) hB_nn
      grind
    · simp only [hbad, ↓reduceIte, EReal.add_zero]
      have hg := hPhi_good k hk hbad
      have hm := mul_le_mul_of_nonneg_left hg hcoeff_nn
      grind
  refine le_trans hsplit_tail ?_
  -- Step 3: Bound the bulk sum by grouping `k % 2^(L - 2)` + `binom_mod_pow2_uniform` + `sumRangeR_pow9_bij`!
  have hbulk_bd : sumRangeR (D + 1) (fun k => ofNat (binomNat D k) * ((1 : EReal) / 2) ^ D *
        (if k % 2 = 0 then phiGoodEven R L base M (9 ^ (k / 2) % 2 ^ L)
         else phiGoodOdd R L base M (9 ^ (k / 2) % 2 ^ L))) ≤
      (ofNat 399 / ofNat 400) ^ M + ((1 : EReal) / 2) ^ (L + 2) := by
    let P := 2 ^ (L - 2)
    let H := 2 ^ (L - 3)
    have hP_eq : P = 2 * H := by
      dsimp only [P, H]; conv => lhs; rw [show L - 2 = (L - 3) + 1 by omega]; rw [Nat.pow_succ, Nat.mul_comm]
    have hP_pos : 0 < P := pow2_pos_spf (L - 2)
    have hH_pos : 0 < H := pow2_pos_spf (L - 3)
    -- Key periodicity: `9 ^ (k / 2) % 2 ^ L = 9 ^ ((k % P) / 2) % 2 ^ L` (by `pow9_two_pow_lte (L - 3)`)!
    have h9per : ∀ k, 9 ^ (k / 2) % 2 ^ L = 9 ^ ((k % P) / 2) % 2 ^ L := fun k => by
      obtain ⟨m0, _, hm0⟩ := pow9_two_pow_lte (L - 3)
      have h9H : 9 ^ H % 2 ^ L = 1 := by
        dsimp only [H]
        have hL3 : L - 3 + 3 = L := by omega
        rw [hm0, hL3, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1ltL]
      have h9Hpow : ∀ t, 9 ^ (H * t) % 2 ^ L = 1 := fun t => by
        rw [Nat.pow_mul, Nat.pow_mod, h9H, Nat.one_pow]
        exact Nat.mod_eq_of_lt h1ltL
      have hdiv_k : k / 2 = H * (k / P) + (k % P) / 2 := by
        have h1 : P * (k / P) + k % P = k := Nat.div_add_mod k P
        have h2 : P * (k / P) = 2 * (H * (k / P)) := by rw [hP_eq, Nat.mul_assoc]
        omega
      rw [hdiv_k, Nat.pow_add, Nat.mul_mod, h9Hpow (k / P), Nat.one_mul, Nat.mod_mod]
    have hpar : ∀ k, k % 2 = (k % P) % 2 := fun k => by
      have hdiv2 : 2 ∣ P := ⟨H, hP_eq⟩
      exact (Nat.mod_mod_of_dvd k hdiv2).symm
    -- Partition `k < D + 1` by `u = k % P < P`!
    let val : Nat → EReal := fun u =>
      if u % 2 = 0 then phiGoodEven R L base M (9 ^ (u / 2) % 2 ^ L)
      else phiGoodOdd R L base M (9 ^ (u / 2) % 2 ^ L)
    have hval_nn : ∀ u, 0 ≤ val u := fun u => by
      dsimp only [val]
      split
      · exact phiGoodEven_nonneg _ _ _ _ _
      · exact phiGoodOdd_nonneg _ _ _ _ _
    have hval_le1 : ∀ u, val u ≤ 1 := fun u => by
      dsimp only [val]
      split
      · exact phiGoodEven_le_one _ _ _ _ _
      · exact phiGoodOdd_le_one _ _ _ _ _
    have hgroup : sumRangeR (D + 1) (fun k => ofNat (binomNat D k) * ((1 : EReal) / 2) ^ D *
          (if k % 2 = 0 then phiGoodEven R L base M (9 ^ (k / 2) % 2 ^ L)
           else phiGoodOdd R L base M (9 ^ (k / 2) % 2 ^ L))) =
        sumRangeR P (fun u =>
          sumRangeR (D + 1) (fun k => if k % P = u % P then ofNat (binomNat D k) * ((1 : EReal) / 2) ^ D else 0) * val u) := by
      have h1 : sumRangeR (D + 1) (fun k => ofNat (binomNat D k) * ((1 : EReal) / 2) ^ D *
            (if k % 2 = 0 then phiGoodEven R L base M (9 ^ (k / 2) % 2 ^ L)
             else phiGoodOdd R L base M (9 ^ (k / 2) % 2 ^ L))) =
          sumRangeR (D + 1) (fun k => sumRangeR P (fun u =>
            if k % P = u % P then ofNat (binomNat D k) * ((1 : EReal) / 2) ^ D * val u else 0)) := by
        apply sumRangeR_congr; intro k _
        let u0 := k % P
        have hu0_lt : u0 < P := Nat.mod_lt k hP_pos
        have hsp : P = u0 + (1 + (P - u0 - 1)) := by omega
        conv => rhs; arg 1; rw [hsp]
        rw [sumRangeR_append_spf, sumRangeR_append_spf, sumRangeR_succ, sumRangeR_zero, EReal.zero_add]
        have hz1 : sumRangeR u0 (fun u => if k % P = u % P then ofNat (binomNat D k) * ((1 : EReal) / 2) ^ D * val u else 0) = 0 := by
          have hz : ∀ u, u < u0 → (if k % P = u % P then ofNat (binomNat D k) * ((1 : EReal) / 2) ^ D * val u else 0) = 0 := fun u hu => by
            have hu_lt : u < P := by dsimp only [u0] at hu hu0_lt; omega
            have hne : k % P ≠ u % P := by rw [Nat.mod_eq_of_lt hu_lt]; dsimp only [u0] at hu; omega
            simp only [hne, ↓reduceIte]
          rw [sumRangeR_congr hz, sumRangeR_zero_fn]
        have hz2 : sumRangeR (P - u0 - 1) (fun i => if k % P = (u0 + (1 + i)) % P then ofNat (binomNat D k) * ((1 : EReal) / 2) ^ D * val (u0 + (1 + i)) else 0) = 0 := by
          have hz : ∀ i, i < P - u0 - 1 → (if k % P = (u0 + (1 + i)) % P then ofNat (binomNat D k) * ((1 : EReal) / 2) ^ D * val (u0 + (1 + i)) else 0) = 0 := fun i hi => by
            have hi_lt : u0 + (1 + i) < P := by dsimp only [u0] at hu0_lt hi ⊢; omega
            have hne : k % P ≠ (u0 + (1 + i)) % P := by rw [Nat.mod_eq_of_lt hi_lt]; dsimp only [u0] at hi ⊢; omega
            simp only [hne, ↓reduceIte]
          rw [sumRangeR_congr hz, sumRangeR_zero_fn]
        rw [hz1, hz2, EReal.zero_add, EReal.add_zero, Nat.add_zero]
        have heq_u0 : k % P = u0 % P := by dsimp only [u0]; rw [Nat.mod_mod]
        simp only [heq_u0, ↓reduceIte]
        dsimp only [val, u0]
        rw [h9per k, ← hpar k]
      rw [h1, sumRangeR_swap_spf]
      apply sumRangeR_congr; intro u _
      rw [← sumRangeR_mul_right_spf]
      apply sumRangeR_congr; intro k _
      split
      · rfl
      · rw [EReal.zero_mul]
    rw [hgroup]
    -- Apply `binom_mod_pow2_uniform` to each `u < P`!
    have huni : sumRangeR P (fun u =>
          sumRangeR (D + 1) (fun k => if k % P = u % P then ofNat (binomNat D k) * ((1 : EReal) / 2) ^ D else 0) * val u) ≤
        (1 / ofNat P) * sumRangeR P val + ofNat P * (1 - 1 / ofNat (4 ^ (L - 2))) ^ (D / 2) := by
      have h1 : sumRangeR P (fun u =>
            sumRangeR (D + 1) (fun k => if k % P = u % P then ofNat (binomNat D k) * ((1 : EReal) / 2) ^ D else 0) * val u) ≤
          sumRangeR P (fun u => (1 / ofNat P) * val u + (1 - 1 / ofNat (4 ^ (L - 2))) ^ (D / 2)) := by
        apply sumRangeR_le; intro u _
        have hbu := binom_mod_pow2_uniform (L := L - 2) (by omega) D u
        have hm := mul_le_mul_of_nonneg_right hbu (hval_nn u)
        rw [EReal.add_mul] at hm
        refine le_trans hm (EReal.add_le_add (le_refl _) ?_)
        have herr_nn : 0 ≤ (1 - 1 / ofNat (4 ^ (L - 2))) ^ (D / 2) := by
          apply pow_nonneg_spf
          have h14 : 1 / ofNat (4 ^ (L - 2)) ≤ 1 := by
            rw [div_le_iff (ofNat_pos (Nat.pow_pos (by decide))), EReal.one_mul]
            exact ofNat_le_iff.mpr (Nat.pow_pos (by decide))
          grind
        have h := mul_le_mul_of_nonneg_left (hval_le1 u) herr_nn
        rwa [EReal.mul_one] at h
      refine le_trans h1 ?_
      rw [sumRangeR_add, sumRangeR_mul_left, sumRangeR_const]
      exact le_refl _
    refine le_trans huni (EReal.add_le_add ?_ ?_)
    · -- Main uniform term: `(1 / P) * ∑_{u < 2*H} val u ≤ (399 / 400)^M`!
      have hsplit_par : sumRangeR P val =
          sumRangeR H (fun t => phiGoodEven R L base M (9 ^ t % 2 ^ L)) +
          sumRangeR H (fun t => phiGoodOdd R L base M (9 ^ t % 2 ^ L)) := by
        rw [hP_eq, show 2 * H = H * 2 by omega, sumRangeR_mul_split_ssf]
        rw [sumRangeR_succ, sumRangeR_succ, sumRangeR_zero, EReal.zero_add]
        congr 1
        · apply sumRangeR_congr; intro t _
          dsimp only [val]
          have h0 : (0 + 2 * t) % 2 = 0 := by omega
          have hd : (0 + 2 * t) / 2 = t := by omega
          simp only [h0, hd, ↓reduceIte]
        · apply sumRangeR_congr; intro t _
          dsimp only [val]
          have h1 : (1 + 2 * t) % 2 ≠ 0 := by omega
          have hd : (1 + 2 * t) / 2 = t := by omega
          simp only [h1, hd, ↓reduceIte]
      rw [hsplit_par]
      have hL3 : L - 3 + 3 = L := by omega
      have hbijE : sumRangeR H (fun t => phiGoodEven R L base M (9 ^ t % 2 ^ L)) =
          sumRangeR H (fun u => phiGoodEven R L base M (8 * u + 1)) := by
        have h1 := sumRangeR_pow9_bij (L - 3) (fun x => phiGoodEven R L base M x)
        rwa [hL3] at h1
      have hbijO : sumRangeR H (fun t => phiGoodOdd R L base M (9 ^ t % 2 ^ L)) =
          sumRangeR H (fun u => phiGoodOdd R L base M (8 * u + 1)) := by
        have h1 := sumRangeR_pow9_bij (L - 3) (fun x => phiGoodOdd R L base M x)
        rwa [hL3] at h1
      rw [hbijE, hbijO]
      have hsum_le : sumRangeR H (fun u => phiGoodEven R L base M (8 * u + 1)) +
            sumRangeR H (fun u => phiGoodOdd R L base M (8 * u + 1)) ≤
          ofNat P * (ofNat 399 / ofNat 400) ^ M := by
        have h := EReal.add_le_add (phiGoodEven_avg_le (R := R) (L := L) (M := M) hbase_odd (by omega))
          (phiGoodOdd_avg_le (R := R) (L := L) (M := M) hbase_odd (by omega))
        have hP2H : ofNat P = ofNat H + ofNat H := by rw [← ofNat_add, hP_eq, Nat.two_mul]
        rw [hP2H]; grind
      have hm := mul_le_mul_of_nonneg_left hsum_le (div_nonneg (le_of_lt zero_lt_one) (ofNat_nonneg P))
      have hcP := mul_inv_cancel (ne_of_lt (ofNat_pos hP_pos)).symm
      have hR : 1 / ofNat P * (ofNat P * (ofNat 399 / ofNat 400) ^ M) = (ofNat 399 / ofNat 400) ^ M := by
        rw [div_eq_mul_inv]; grind
      rwa [hR] at hm
    · -- DFT uniformization error: `2^(L - 2) * (1 - 1 / 4^(L - 2))^(D / 2) ≤ (1 / 2)^(L + 2)`!
      let A := 4 ^ (L - 2)
      have hA_pos : 1 ≤ A := Nat.pow_pos (by decide)
      have hbase_nn : (0 : EReal) ≤ 1 - 1 / ofNat A := by
        have h1A : 1 / ofNat A ≤ 1 := by
          rw [div_le_iff (ofNat_pos hA_pos), EReal.one_mul]; exact ofNat_le_iff.mpr hA_pos
        grind
      have hbase_le1 : (1 : EReal) - 1 / ofNat A ≤ 1 := by
        have := div_nonneg (le_of_lt zero_lt_one) (ofNat_nonneg A); grind
      -- Show `(2 * L) * A ≤ D / 2`!
      have h2LA : (2 * L) * A ≤ D / 2 := by
        have hD_lb : 2 ^ (3 * L - 1) ≤ D := by
          have hD1 : 1 ≤ D := by have := pow2_pos_spf D0_exp; omega
          have h1 := pow2_bitLenNat_sub_one_le hD1
          have h2 : 3 * L - 1 ≤ bitLenNat D - 1 := by dsimp only [L]; omega
          exact Nat.le_trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2) h2) h1
        have hA_eq : A = 2 ^ (2 * L - 4) := by
          dsimp only [A]; rw [show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_mul]; congr 1; omega
        have h2L_le : 2 * L ≤ 2 ^ (L + 1) := by
          have haux : ∀ k, 2 * k ≤ 2 ^ (k + 1) := fun k => by
            induction k with | zero => decide | succ k ihk => have := pow2_pos_spf (k + 1); rw [Nat.pow_succ]; omega
          exact haux L
        have h1 : (2 * L) * A ≤ 2 ^ (L + 1) * 2 ^ (2 * L - 4) := by rw [← hA_eq]; exact Nat.mul_le_mul_right A h2L_le
        have h2 : 2 ^ (L + 1) * 2 ^ (2 * L - 4) = 2 ^ (3 * L - 3) := by rw [← Nat.pow_add]; congr 1; omega
        have h3 : 2 ^ (3 * L - 1) = 4 * 2 ^ (3 * L - 3) := by
          have : (4 : Nat) = 2 ^ 2 := rfl; rw [this, ← Nat.pow_add]; congr 1; omega
        omega
      have hpow_le : (1 - 1 / ofNat A) ^ (D / 2) ≤ ((1 : EReal) / 2) ^ (2 * L) := by
        have hsp : (1 - 1 / ofNat A) ^ (D / 2) =
            (1 - 1 / ofNat A) ^ (A * (2 * L)) * (1 - 1 / ofNat A) ^ (D / 2 - A * (2 * L)) := by
          rw [← pow_add_spf]; congr 1; rw [Nat.mul_comm A (2 * L)]; omega
        rw [hsp]
        have hrem1 : (1 - 1 / ofNat A) ^ (D / 2 - A * (2 * L)) ≤ 1 := by
          conv => rhs; rw [← one_pow_spf (D / 2 - A * (2 * L))]
          exact pow_mono_spf hbase_nn hbase_le1 _
        have h1 := mul_le_mul_of_nonneg_left hrem1 (pow_nonneg_spf hbase_nn (A * (2 * L)))
        rw [EReal.mul_one] at h1
        refine le_trans h1 ?_
        rw [pow_mul_spf]
        exact pow_mono_spf (pow_nonneg_spf hbase_nn A) (one_sub_inv_pow_self_le_half hA_pos) (2 * L)
      refine le_trans (mul_le_mul_of_nonneg_left hpow_le (ofNat_nonneg P)) ?_
      have hP_half : ofNat P * ((1 : EReal) / 2) ^ (2 * L) = ((1 : EReal) / 2) ^ (L + 2) := by
        have h2e : (2 : EReal) = ofNat 2 := rfl
        have hsp : ((1 : EReal) / 2) ^ (2 * L) = ((1 : EReal) / 2) ^ (L - 2) * ((1 : EReal) / 2) ^ (L + 2) := by
          rw [← pow_add_spf]; congr 1; omega
        have hc : ofNat P * ((1 : EReal) / 2) ^ (L - 2) = 1 := by
          dsimp only [P]
          have h2p : (0 : EReal) < 2 := ofNat_pos (by decide : 0 < 2)
          rw [ofNat_pow_spf 2 (L - 2), ← mul_pow_spf, div_eq_mul_inv, ← h2e, EReal.one_mul,
              mul_inv_cancel (ne_of_lt h2p).symm, one_pow_spf]
        rw [hsp, ← EReal.mul_assoc, hc, EReal.one_mul]
      rw [hP_half]; exact le_refl _
  exact EReal.add_le_add
    (mul_le_mul_of_nonneg_right (by have := EReal.add_le_add hbulk_bd (le_refl ovConst); grind) hB_nn)
    (binom_chernoff_3_5_tail D shift)

/-! ### Part 3: Strong Induction & Headline Unconditional Quasi-Polynomial & Super-Polynomial Decay -/

private theorem pow_div_ofNat_ssf (a b k : Nat) (hb : 0 < b) :
    (ofNat a / ofNat b) ^ k = ofNat (a ^ k) / ofNat (b ^ k) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_pow_spf, ← ofNat_pow_spf a k]
  congr 1
  have h1' : ofNat (b ^ k) * inv (ofNat b) ^ k = 1 := by
    rw [ofNat_pow_spf, ← mul_pow_spf, mul_inv_cancel (ne_of_lt (ofNat_pos hb)).symm, one_pow_spf]
  have hc := mul_inv_cancel (ne_of_lt (ofNat_pos (Nat.pow_pos hb (n := k)))).symm
  grind

/-- Elementary size bound: for ALL `n ≥ 2 ^ D0_exp`, `2 ^ 210 * bitLenNat n ≤ n`! -/
private theorem pow2_210_mul_bitLen_le {n : Nat} (hn : 2 ^ D0_exp ≤ n) :
    2 ^ 210 * bitLenNat n ≤ n := by
  have hbl_ge : 301 ≤ bitLenNat n := by
    have h1 := bitLenNat_mono hn
    rw [bitLenNat_pow2 D0_exp] at h1
    exact h1
  have hn1 : 1 ≤ n := by have := pow2_pos_spf D0_exp; omega
  have hpow_le := pow2_bitLenNat_sub_one_le hn1
  have haux : ∀ k : Nat, 90 ≤ k → k + 211 ≤ 2 ^ k := fun k hk => by
    induction k with
    | zero => omega
    | succ k ihk =>
      by_cases hk90 : k < 90
      · have hk89 : k = 89 := by omega
        subst hk89
        have h9 : 90 + 211 ≤ 2 ^ 9 := by decide
        exact Nat.le_trans h9 (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by decide : 9 ≤ 90))
      · have ih' := ihk (by omega)
        rw [Nat.pow_succ]; omega
  let b := bitLenNat n - 1
  have hb_ge : 300 ≤ b := by dsimp only [b]; omega
  have hk_step := haux (b - 210) (by omega)
  have h1 : bitLenNat n ≤ 2 ^ (b - 210) := by dsimp only [b] at *; omega
  have h2 := Nat.mul_le_mul_left (2 ^ 210) h1
  have h3 : 2 ^ 210 * 2 ^ (b - 210) = 2 ^ b := by
    rw [← Nat.pow_add]
    exact congrArg (2 ^ ·) (by clear hn hpow_le h1 h2; omega)
  rw [h3] at h2
  exact Nat.le_trans h2 hpow_le

/-- Elementary size bound: for ALL `q ≥ 2 ^ 20`, `bitLenNat q * bitLenNat q ≤ q`! -/
private theorem bitLenNat_sq_le_self {q : Nat} (hq : 2 ^ 20 ≤ q) :
    bitLenNat q * bitLenNat q ≤ q := by
  have hbl_ge : 21 ≤ bitLenNat q := by
    have h1 := bitLenNat_mono hq
    rw [bitLenNat_pow2 20] at h1
    exact h1
  have hq1 : 1 ≤ q := by have := pow2_pos_spf 20; omega
  have hpow_le := pow2_bitLenNat_sub_one_le hq1
  have haux : ∀ b : Nat, 20 ≤ b → (b + 1) * (b + 1) ≤ 2 ^ b := fun b hb => by
    induction b with
    | zero => omega
    | succ b ihb =>
      by_cases hb20 : b < 20
      · have hb19 : b = 19 := by omega
        subst hb19
        have h220 : (2 ^ 20 : Nat) = 1048576 := by rfl
        change 21 * 21 ≤ 2 ^ 20; omega
      · have ih' := ihb (by omega)
        have hstep : (b + 2) * (b + 2) ≤ (b + 1) * (b + 1) + (b + 1) * (b + 1) := by
          have h4 : 4 ≤ b * b := Nat.mul_le_mul (by omega : 2 ≤ b) (by omega : 2 ≤ b)
          have hL : (b + 2) * (b + 2) = b * b + 4 * b + 4 := by grind
          have hR : (b + 1) * (b + 1) + (b + 1) * (b + 1) = 2 * (b * b) + 4 * b + 2 := by grind
          omega
        change (b + 2) * (b + 2) ≤ 2 ^ (b + 1)
        rw [Nat.pow_succ]; omega
  have h1 := haux (bitLenNat q - 1) (by omega)
  have hsub : bitLenNat q - 1 + 1 = bitLenNat q := by omega
  rw [hsub] at h1
  exact Nat.le_trans h1 hpow_le

/-- Regime 2a profile closure: for `q > 2 ^ Q0_exp`, `(1 - 1 / 2^205) * F_decay (q - 1) ≤ F_decay q`! -/
private theorem regime2a_F_decay_close {q : Nat} (hq : 2 ^ Q0_exp < q) :
    (1 - 1 / ofNat (2 ^ 205)) * F_decay (q - 1) ≤ F_decay q := by
  have hq_ge_D0 : 2 ^ D0_exp ≤ q - 1 := by
    have hlt : 2 ^ D0_exp < 2 ^ Q0_exp :=
      Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : D0_exp < Q0_exp)
    omega
  have hq1_pos : 1 ≤ q - 1 := by have := pow2_pos_spf D0_exp; omega
  have hq_pos : 1 ≤ q := by omega
  have hratio := F_decay_ratio_eq hq1_pos hq_pos
  rw [hratio]
  have hFq_nn : 0 ≤ F_decay q := F_decay_nonneg q
  -- Bound `E = c_decay * (eln q - eln (q - 1)) * (eln q + eln (q - 1)) ≤ 1 / 2^205`!
  let E : EReal := c_decay * (eln (ofNat q) - eln (ofNat (q - 1))) * (eln (ofNat q) + eln (ofNat (q - 1)))
  have hE_le : E ≤ 1 / ofNat (2 ^ 205) := by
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
      have h := eln_mono hq1p (ofNat_le_iff.mpr (by omega : q - 1 ≤ q)); grind
    have hsum : eln (ofNat q) + eln (ofNat (q - 1)) ≤ ofNat (2 * bitLenNat q) := by
      have h1 : eln (ofNat (q - 1)) ≤ eln (ofNat q) := eln_mono hq1p (ofNat_le_iff.mpr (by omega : q - 1 ≤ q))
      have h2 := eln_ofNat_le_bitLen hq_pos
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
    have hc_le1 : c_decay ≤ 1 := by
      unfold c_decay; rw [div_le_iff (ofNat_pos (by decide : 0 < 1000000)), EReal.one_mul]
      exact ofNat_le_iff.mpr (by decide)
    have hE1 : E ≤ (1 / ofNat (q - 1)) * ofNat (2 * bitLenNat q) := by
      dsimp only [E]
      have hprod := mul_le_mul hdiff hsum hsum_nn (div_nonneg (le_of_lt zero_lt_one) (le_of_lt hq1p))
      have hm1 := mul_le_mul_of_nonneg_right hc_le1 hdiff_nn
      rw [EReal.one_mul] at hm1
      have h1 := mul_le_mul hm1 (le_refl _) hsum_nn hdiff_nn
      exact le_trans h1 hprod
    refine le_trans hE1 ?_
    have hbl_nat : 2 * bitLenNat q * 2 ^ 205 ≤ q - 1 := by
      have hq_ge : 2 ^ D0_exp ≤ q := Nat.le_trans hq_ge_D0 (by omega)
      have h210 := pow2_210_mul_bitLen_le hq_ge
      have hstep : 2 * bitLenNat q * 2 ^ 205 = 2 ^ 206 * bitLenNat q := by
        rw [show (206 : Nat) = 205 + 1 by decide, Nat.pow_succ]; ac_rfl
      have hsplit : 2 ^ 210 * bitLenNat q = 16 * (2 ^ 206 * bitLenNat q) := by
        have : 2 ^ 210 = 16 * 2 ^ 206 := by rw [show (16 : Nat) = 2 ^ 4 by decide, ← Nat.pow_add]
        rw [this, Nat.mul_assoc]
      have hbl1 : 1 ≤ bitLenNat q := bitLenNat_pos hq_pos
      have h206_ge : 1 ≤ 2 ^ 206 * bitLenNat q := Nat.mul_pos (pow2_pos_spf 206) hbl1
      omega
    have h205p : (0 : EReal) < ofNat (2 ^ 205) := ofNat_pos (pow2_pos_spf 205)
    have hnatR : ofNat (2 * bitLenNat q) * ofNat (2 ^ 205) ≤ ofNat (q - 1) := by
      rw [← ofNat_mul]; exact ofNat_le_iff.mpr hbl_nat
    have hm := mul_le_mul_of_nonneg_right hnatR (mul_nonneg (le_of_lt (inv_pos hq1p)) (le_of_lt (inv_pos h205p)))
    have hcq1 := mul_inv_cancel (ne_of_lt hq1p).symm
    have hc205 := mul_inv_cancel (ne_of_lt h205p).symm
    simp only [div_eq_mul_inv]; grind
  -- Hence `eexp E ≤ inv (1 - 1 / 2^205)` so `(1 - 1 / 2^205) * eexp E ≤ 1`!
  have hlt1 : 1 / ofNat (2 ^ 205) < (1 : EReal) := by
    have h205p : (0 : EReal) < ofNat (2 ^ 205) := ofNat_pos (pow2_pos_spf 205)
    have hgt1 : (1 : EReal) < ofNat (2 ^ 205) := by
      rw [← ofNat_one]; exact ofNat_lt_iff.mpr (by have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by decide : 1 ≤ 205); omega)
    have hm := mul_lt_mul_of_pos_right hgt1 (inv_pos h205p)
    rw [EReal.one_mul, mul_inv_cancel (ne_of_lt h205p).symm] at hm
    rwa [div_eq_mul_inv, EReal.one_mul]
  have h1sub_pos : (0 : EReal) < 1 - 1 / ofNat (2 ^ 205) := by grind
  have hexp_le : eexp E ≤ inv (1 - 1 / ofNat (2 ^ 205)) :=
    le_trans (eexp_mono hE_le) (eexp_le_inv_one_sub hlt1)
  have hprod1 : (1 - 1 / ofNat (2 ^ 205)) * eexp E ≤ 1 := by
    have hm := mul_le_mul_of_nonneg_left hexp_le (le_of_lt h1sub_pos)
    rwa [mul_inv_cancel (ne_of_lt h1sub_pos).symm] at hm
  have hfin := mul_le_mul_of_nonneg_right hprod1 hFq_nn
  rw [EReal.one_mul] at hfin
  have hL : (1 - 1 / ofNat (2 ^ 205)) * (F_decay q * eexp E) =
      ((1 - 1 / ofNat (2 ^ 205)) * eexp E) * F_decay q := by grind
  rw [hL]; exact hfin

/-- Regime 1 profile closure: for `q > 2 ^ Q0_exp`, `(2047 / 2048) * F_decay (q - 1) ≤ F_decay q`! -/
private theorem regime1_F_decay_close {q : Nat} (hq : 2 ^ Q0_exp < q) :
    (ofNat 2047 / ofNat 2048) * F_decay (q - 1) ≤ F_decay q := by
  have hle : ofNat 2047 / ofNat 2048 ≤ 1 - 1 / ofNat (2 ^ 205) := by
    have h2048 : ofNat 2047 / ofNat 2048 = 1 - 1 / ofNat 2048 := by
      have hc := mul_inv_cancel (ne_of_lt (ofNat_pos (by decide : 0 < 2048))).symm
      have h1 : (ofNat 2048 : EReal) = ofNat 2047 + 1 := by rw [← ofNat_one, ← ofNat_add]
      rw [div_eq_mul_inv, div_eq_mul_inv]; grind
    rw [h2048]
    have hpow : 2048 ≤ 2 ^ 205 := by
      have : (2048 : Nat) = 2 ^ 11 := by decide
      rw [this]; exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by decide : 11 ≤ 205)
    have hinv : 1 / ofNat (2 ^ 205) ≤ 1 / ofNat 2048 := by
      rw [div_eq_mul_inv, div_eq_mul_inv, EReal.one_mul, EReal.one_mul]
      exact inv_le_inv (ofNat_pos (by decide : 0 < 2048)) (ofNat_le_iff.mpr hpow)
    grind
  exact le_trans (mul_le_mul_of_nonneg_right hle (F_decay_nonneg (q - 1))) (regime2a_F_decay_close hq)

/-- Regime 2b profile closure: for `q > 2 ^ Q0_exp`, `200 ≤ D`, `D * D < q`,
    `(16383 / 16384) * F_decay (q - D / 2 - 2) ≤ F_decay q`! -/
private theorem regime2b_F_decay_close {q D : Nat} (hq : 2 ^ Q0_exp < q)
    (hD200 : 200 ≤ D) (hDsq : D * D < q) :
    (ofNat 16383 / ofNat 16384) * F_decay (q - D / 2 - 2) ≤ F_decay q := by
  let q1 := q - D / 2 - 2
  have h200D : 200 * D ≤ D * D := Nat.mul_le_mul_right D hD200
  have h2q1_ge : q ≤ 2 * q1 := by dsimp only [q1]; omega
  have hq1_pos : 1 ≤ q1 := by dsimp only [q1]; omega
  have hq_pos : 1 ≤ q := by omega
  have hqsub_le : q - q1 ≤ D := by dsimp only [q1]; omega
  have hratio := F_decay_ratio_eq hq1_pos hq_pos
  rw [hratio]
  let E : EReal := c_decay * (eln (ofNat q) - eln (ofNat q1)) * (eln (ofNat q) + eln (ofNat q1))
  -- Show `E ≤ 1 / 16384`!
  have hE_le : E ≤ 1 / ofNat 16384 := by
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
      -- `(q - q1) / q1 ≤ (2 * D) / q ↔ (q - q1) * q ≤ (2 * D) * q1`!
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
    have hdiff_nn : 0 ≤ eln (ofNat q) - eln (ofNat q1) := by
      have := eln_mono hq1p (ofNat_le_iff.mpr (by omega : q1 ≤ q)); grind
    have hsum : eln (ofNat q) + eln (ofNat q1) ≤ ofNat (2 * bitLenNat q) := by
      have h1 : eln (ofNat q1) ≤ eln (ofNat q) := eln_mono hq1p (ofNat_le_iff.mpr (by omega : q1 ≤ q))
      have h2 := eln_ofNat_le_bitLen hq_pos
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
    -- Show `D * bitLenNat q ≤ q`!
    have hDbl : D * bitLenNat q ≤ q := by
      have hq20 : 2 ^ 20 ≤ q :=
        Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by decide : 20 ≤ Q0_exp)) hq)
      have hbl2 := bitLenNat_sq_le_self hq20
      by_cases hle : D * bitLenNat q ≤ q
      · exact hle
      · exfalso
        have hgt : q ≤ D * bitLenNat q := by omega
        have hsq1 : q * q ≤ (D * bitLenNat q) * (D * bitLenNat q) := Nat.mul_le_mul hgt hgt
        have hsq2 : (D * bitLenNat q) * (D * bitLenNat q) = (D * D) * (bitLenNat q * bitLenNat q) := by ac_rfl
        have hlt1 : (D * D) * (bitLenNat q * bitLenNat q) < q * q :=
          Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (D * D) hbl2) (Nat.mul_lt_mul_of_pos_right hDsq hq_pos)
        omega
    -- Hence `E ≤ 4 * c_decay = 4 / 1000000 ≤ 1 / 16384`!
    have hE1 : E ≤ c_decay * ((ofNat (2 * D) / ofNat q) * ofNat (2 * bitLenNat q)) := by
      dsimp only [E]
      have hprod := mul_le_mul hdiff hsum hsum_nn (div_nonneg (ofNat_nonneg _) (le_of_lt hqp))
      have hm := mul_le_mul_of_nonneg_left hprod (le_of_lt c_decay_pos)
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
    have hE2 : E ≤ c_decay * ofNat 4 :=
      le_trans hE1 (mul_le_mul_of_nonneg_left hquot (le_of_lt c_decay_pos))
    refine le_trans hE2 ?_
    unfold c_decay
    have h1M := ofNat_pos (by decide : 0 < 1000000)
    have h16k := ofNat_pos (by decide : 0 < 16384)
    have hnat : ofNat 4 * ofNat 16384 ≤ ofNat 1000000 := by
      rw [← ofNat_mul]; exact ofNat_le_iff.mpr (by decide)
    have hm := mul_le_mul_of_nonneg_right hnat (mul_nonneg (le_of_lt (inv_pos h1M)) (le_of_lt (inv_pos h16k)))
    have hc1M := mul_inv_cancel (ne_of_lt h1M).symm
    have hc16k := mul_inv_cancel (ne_of_lt h16k).symm
    simp only [div_eq_mul_inv]; grind
  -- Hence `eexp E ≤ inv (1 - 1 / 16384) = inv (16383 / 16384)`!
  have h16383 : ofNat 16383 / ofNat 16384 = 1 - 1 / ofNat 16384 := by
    have hc := mul_inv_cancel (ne_of_lt (ofNat_pos (by decide : 0 < 16384))).symm
    have h1 : (ofNat 16384 : EReal) = ofNat 16383 + 1 := by rw [← ofNat_one, ← ofNat_add]
    rw [div_eq_mul_inv, div_eq_mul_inv]; grind
  have hlt1 : 1 / ofNat 16384 < (1 : EReal) := by
    have h16p := ofNat_pos (by decide : 0 < 16384)
    have h1 : (1 : EReal) < ofNat 16384 := by rw [← ofNat_one]; exact ofNat_lt_iff.mpr (by decide)
    have hm := mul_lt_mul_of_pos_right h1 (inv_pos h16p)
    rw [EReal.one_mul, mul_inv_cancel (ne_of_lt h16p).symm] at hm
    rwa [div_eq_mul_inv, EReal.one_mul]
  have h1sub_pos : (0 : EReal) < 1 - 1 / ofNat 16384 := by grind
  have hexp_le : eexp E ≤ inv (1 - 1 / ofNat 16384) :=
    le_trans (eexp_mono hE_le) (eexp_le_inv_one_sub hlt1)
  have hprod1 : (1 - 1 / ofNat 16384) * eexp E ≤ 1 := by
    have hm := mul_le_mul_of_nonneg_left hexp_le (le_of_lt h1sub_pos)
    rwa [mul_inv_cancel (ne_of_lt h1sub_pos).symm] at hm
  rw [h16383]
  have hfin := mul_le_mul_of_nonneg_right hprod1 (F_decay_nonneg q)
  rw [EReal.one_mul] at hfin
  have hL : (1 - 1 / ofNat 16384) * (F_decay q * eexp E) =
      ((1 - 1 / ofNat 16384) * eexp E) * F_decay q := by grind
  rw [hL]; exact hfin

/-- Regime 3 profile closure: for `q > 2 ^ Q0_exp` and `q ≤ D * D`,
    the 4-term Regime 3 bound closes strictly below `F_decay q` (`200/201 + 3/1000 < 1`)! -/
private theorem regime3_F_decay_close {q D : Nat} (hq : 2 ^ Q0_exp < q) (hDsq : q ≤ D * D) :
    let L := bitLenNat D / 3
    let M := (L - 12) / 16
    let shift := 4 * M + 6
    ((ofNat 399 / ofNat 400) ^ M +
     ofNat 4 * (ofNat 16) ^ (M + 1) * (ofNat 3 / ofNat 4) ^ (L + 1) +
     ((1 : EReal) / 2) ^ (L + 2)) * F_decay (q / 32) +
      (ofNat 3 / ofNat 2) ^ (shift + 3) * (ofNat 3125 / ofNat 3456) ^ (D / 5) ≤
      F_decay q := by
  intro L M shift
  -- Basic size bounds (`D > 2 ^ D0_exp`, `L ≥ 100`, `M ≥ 5`, `L ≤ 22 * M`, `16 * M + 12 ≤ L`, `q / 32 ≥ 1`)!
  have hD_ge : 2 ^ D0_exp < D := by
    by_cases hle : D ≤ 2 ^ D0_exp
    · exfalso
      have hsq : D * D ≤ 2 ^ D0_exp * 2 ^ D0_exp := Nat.mul_le_mul hle hle
      have hpow : 2 ^ D0_exp * 2 ^ D0_exp = 2 ^ D0_exp2 := by rw [← Nat.pow_add]; congr 1
      have h601 : 2 ^ D0_exp2 < 2 ^ Q0_exp :=
        Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : D0_exp2 < Q0_exp)
      have hchain : q < 2 ^ Q0_exp := Nat.lt_of_le_of_lt (Nat.le_trans hDsq (by rwa [hpow] at hsq)) h601
      exact absurd hq (Nat.not_lt.mpr (Nat.le_of_lt hchain))
    · omega
  have hD_pos : 1 ≤ D := by have := pow2_pos_spf D0_exp; omega
  have hq_pos : 1 ≤ q := by have := pow2_pos_spf Q0_exp; omega
  have hq_ge64 : 64 ≤ q :=
    Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by decide : 6 ≤ Q0_exp)) hq)
  have hq32_pos : 1 ≤ q / 32 := by omega
  have hblD_ge : 301 ≤ bitLenNat D := by
    have h1 := bitLenNat_mono (Nat.le_of_lt hD_ge); rw [bitLenNat_pow2 D0_exp] at h1; exact h1
  have hL_ge : 100 ≤ L := by dsimp only [L]; omega
  have hM_ge : 5 ≤ M := by dsimp only [M]; omega
  have hL_le_22M : L ≤ 22 * M := by dsimp only [M]; omega
  have h16M_le_L : 16 * M + 12 ≤ L := by dsimp only [M]; omega
  have hshift_le_L : shift + 3 ≤ L := by dsimp only [shift, M]; omega
  have hblq_le : bitLenNat q ≤ 6 * L + 4 := by
    have h1 := bitLenNat_sq_bound hD_pos hDsq
    have h2 : bitLenNat D ≤ 3 * L + 2 := by dsimp only [L]; omega
    omega
  -- Express `F_decay (q / 32) = F_decay q * eexp E3` and prove `E3 ≤ (9 / 200000) * ofNat L`!
  let E3 : EReal := c_decay * (eln (ofNat q) - eln (ofNat (q / 32))) * (eln (ofNat q) + eln (ofNat (q / 32)))
  have hratio : F_decay (q / 32) = F_decay q * eexp E3 := F_decay_ratio_eq hq32_pos hq_pos
  have hlnq_le_5L : eln (ofNat q) ≤ ofNat (5 * L) := by
    have h1 := eln_ofNat_le_bitLen hq_pos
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
  have hE3_le : E3 ≤ (ofNat 9 / ofNat 200000) * ofNat L := by
    have hqp : (0 : EReal) < ofNat q := ofNat_pos hq_pos
    have hq32p : (0 : EReal) < ofNat (q / 32) := ofNat_pos hq32_pos
    have hdiff : eln (ofNat q) - eln (ofNat (q / 32)) ≤ ofNat 9 / ofNat 2 := by
      rw [← eln_div hqp hq32p]
      have hq_le64 : ofNat q / ofNat (q / 32) ≤ ofNat (2 ^ 6) := by
        rw [div_le_iff hq32p, ← ofNat_mul]
        exact ofNat_le_iff.mpr (by change q ≤ 64 * (q / 32); omega)
      have h1 := eln_mono (div_pos hqp hq32p) hq_le64
      have h2e : (2 : EReal) = ofNat 2 := rfl
      have h2p : (0 : EReal) < 2 := ofNat_pos (by decide : 0 < 2)
      rw [ofNat_pow_spf 2 6, ← h2e, eln_pow h2p 6] at h1
      refine le_trans h1 ?_
      have hm := mul_le_mul_of_nonneg_left eln_two_le_three_quarters (ofNat_nonneg 6)
      refine le_trans hm ?_
      have hc4 := mul_inv_cancel (ne_of_lt (ofNat_pos (by decide : 0 < 4))).symm
      have hc2 := mul_inv_cancel (ne_of_lt (ofNat_pos (by decide : 0 < 2))).symm
      have h4 : (ofNat 4 : EReal) = ofNat 2 * ofNat 2 := by rw [← ofNat_mul]
      have h6 : (ofNat 6 : EReal) = ofNat 2 * ofNat 3 := by rw [← ofNat_mul]
      have h9 : (ofNat 9 : EReal) = ofNat 3 * ofNat 3 := by rw [← ofNat_mul]
      have heq63 : ofNat 6 * (ofNat 3 / ofNat 4) = ofNat 9 / ofNat 2 := by
        clear hq hDsq hD_ge hratio hlnq_le_5L hq_le64 h1 hm
        rw [div_eq_mul_inv, div_eq_mul_inv, h4, h6, h9, inv_mul_rev]; grind
      rw [heq63]; exact le_refl _
    have hsum : eln (ofNat q) + eln (ofNat (q / 32)) ≤ ofNat (10 * L) := by
      have h1 : eln (ofNat (q / 32)) ≤ eln (ofNat q) := eln_mono hq32p (ofNat_le_iff.mpr (by omega))
      have h10 : ofNat (10 * L) = ofNat (5 * L) + ofNat (5 * L) := by rw [← ofNat_add]; congr 1; omega
      rw [h10]; grind
    have hdiff_nn : 0 ≤ eln (ofNat q) - eln (ofNat (q / 32)) := by
      have := eln_mono hq32p (ofNat_le_iff.mpr (by omega : q / 32 ≤ q)); grind
    have hsum_nn : 0 ≤ eln (ofNat q) + eln (ofNat (q / 32)) := by
      have h1 : 0 ≤ eln (ofNat q) := by have := eln_mono zero_lt_one (ofNat_le_iff.mpr hq_pos); rwa [eln_one] at this
      have h2 : 0 ≤ eln (ofNat (q / 32)) := by have := eln_mono zero_lt_one (ofNat_le_iff.mpr hq32_pos); rwa [eln_one] at this
      grind
    dsimp only [E3]
    have hprod := mul_le_mul hdiff hsum hsum_nn (div_nonneg (ofNat_nonneg 9) (ofNat_nonneg 2))
    have hm := mul_le_mul_of_nonneg_left hprod (le_of_lt c_decay_pos)
    rw [← EReal.mul_assoc] at hm
    refine le_trans hm ?_
    unfold c_decay
    rw [ofNat_mul 10 L]
    have h1M : (ofNat 1000000 : EReal) = ofNat 5 * ofNat 200000 := by rw [← ofNat_mul]
    have h10 : (ofNat 10 : EReal) = ofNat 2 * ofNat 5 := by rw [← ofNat_mul]
    have hc2 := mul_inv_cancel (ne_of_lt (ofNat_pos (by decide : 0 < 2))).symm
    have hc5 := mul_inv_cancel (ne_of_lt (ofNat_pos (by decide : 0 < 5))).symm
    have hc200k := mul_inv_cancel (ne_of_lt (ofNat_pos (by decide : 0 < 200000))).symm
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, h1M, h10, inv_mul_rev]
    have heq : (1 * (inv (ofNat 200000) * inv (ofNat 5))) * ((ofNat 9 * inv (ofNat 2)) * (ofNat 2 * ofNat 5 * ofNat L)) =
        (ofNat 9 * inv (ofNat 200000)) * ofNat L := by grind
    rw [heq]; exact le_refl _
  -- Term 1: `(399 / 400) ^ M * eexp E3 ≤ 200 / 201`!
  have hT1 : (ofNat 399 / ofNat 400) ^ M * eexp E3 ≤ ofNat 200 / ofNat 201 := by
    have hbase : ofNat 399 / ofNat 400 ≤ eexp (-(1 / ofNat 400)) := by
      have h1 : ofNat 399 / ofNat 400 = 1 + -(1 / ofNat 400) := by
        have hc := mul_inv_cancel (ne_of_lt (ofNat_pos (by decide : 0 < 400))).symm
        have h400 : (ofNat 400 : EReal) = ofNat 399 + 1 := by rw [← ofNat_one, ← ofNat_add]
        rw [div_eq_mul_inv, div_eq_mul_inv]; grind
      rw [h1]; exact one_add_le_eexp _
    have hpow := pow_mono_spf (div_nonneg (ofNat_nonneg 399) (ofNat_nonneg 400)) hbase M
    rw [← eexp_nat_mul] at hpow
    have hmul := mul_le_mul hpow (eexp_mono hE3_le) (le_of_lt (eexp_pos _)) (le_of_lt (eexp_pos _))
    rw [← eexp_add] at hmul
    -- Show `M * (-1/400) + (9/200000) * L ≤ -1/200`!
    have hexp_le : ofNat M * -(1 / ofNat 400) + ofNat 9 / ofNat 200000 * ofNat L ≤ -(1 / ofNat 200) := by
      have h400 : (ofNat 200000 : EReal) = ofNat 500 * ofNat 400 := by rw [← ofNat_mul]
      have h200 : (ofNat 200000 : EReal) = ofNat 1000 * ofNat 200 := by rw [← ofNat_mul]
      have hc200k := mul_inv_cancel (ne_of_lt (ofNat_pos (by decide : 0 < 200000))).symm
      have hc400 := mul_inv_cancel (ne_of_lt (ofNat_pos (by decide : 0 < 400))).symm
      have hc200 := mul_inv_cancel (ne_of_lt (ofNat_pos (by decide : 0 < 200))).symm
      have hnat : 9 * L + 1000 ≤ 500 * M := by omega
      have hR : ofNat 9 * ofNat L + ofNat 1000 ≤ ofNat 500 * ofNat M := by
        rw [← ofNat_mul, ← ofNat_add, ← ofNat_mul]; exact ofNat_le_iff.mpr hnat
      have hm := mul_le_mul_of_nonneg_right hR (le_of_lt (inv_pos (ofNat_pos (by decide : 0 < 200000))))
      have h500_inv : ofNat 500 * inv (ofNat 200000) = inv (ofNat 400) := by
        have h1 : ofNat 400 * (ofNat 500 * inv (ofNat 200000)) = 1 := by grind
        grind
      have h1000_inv : ofNat 1000 * inv (ofNat 200000) = inv (ofNat 200) := by
        have h1 : ofNat 200 * (ofNat 1000 * inv (ofNat 200000)) = 1 := by grind
        grind
      clear hq hDsq hD_ge hratio hlnq_le_5L hE3_le hbase hpow hmul
      simp only [div_eq_mul_inv]; grind
    refine le_trans hmul (le_trans (eexp_mono hexp_le) (le_trans (eexp_neg_le_inv_one_add (div_nonneg (le_of_lt zero_lt_one) (ofNat_nonneg 200))) ?_))
    have heq : inv (1 + 1 / ofNat 200) = ofNat 200 / ofNat 201 := by
      have hc200 := mul_inv_cancel (ne_of_lt (ofNat_pos (by decide : 0 < 200))).symm
      have hc201 := mul_inv_cancel (ne_of_lt (ofNat_pos (by decide : 0 < 201))).symm
      have h201 : (ofNat 201 : EReal) = ofNat 200 + 1 := by rw [← ofNat_one, ← ofNat_add]
      have h1 : (1 + 1 / ofNat 200) * (ofNat 200 / ofNat 201) = 1 := by
        rw [div_eq_mul_inv, div_eq_mul_inv]; grind
      have hpos : (0 : EReal) < 1 + 1 / ofNat 200 := by
        have := div_nonneg (le_of_lt zero_lt_one) (ofNat_nonneg 200); grind
      have hc := mul_inv_cancel (ne_of_lt hpos).symm
      grind
    rw [heq]; exact le_refl _
  -- Term 2: `4 * 16^(M+1) * (3/4)^(L+1) * eexp E3 ≤ 1 / 1000`!
  have hT2 : ofNat 4 * (ofNat 16) ^ (M + 1) * (ofNat 3 / ofNat 4) ^ (L + 1) * eexp E3 ≤ 1 / ofNat 1000 := by
    have h34_nn : (0 : EReal) ≤ ofNat 3 / ofNat 4 := div_nonneg (ofNat_nonneg 3) (ofNat_nonneg 4)
    have h34_le1 : ofNat 3 / ofNat 4 ≤ 1 := by
      rw [div_le_iff (ofNat_pos (by decide : 0 < 4)), EReal.one_mul]; exact ofNat_le_iff.mpr (by decide)
    -- `(3/4)^(L+1) ≤ (3/4)^(16*M + 13) = (3/4)^13 * ((3/4)^16)^M`!
    have hpowL : (ofNat 3 / ofNat 4) ^ (L + 1) ≤ (ofNat 3 / ofNat 4) ^ 13 * ((ofNat 3 / ofNat 4) ^ 16) ^ M := by
      have h1 : (ofNat 3 / ofNat 4) ^ (L + 1) =
          (ofNat 3 / ofNat 4) ^ (16 * M + 13) * (ofNat 3 / ofNat 4) ^ (L + 1 - (16 * M + 13)) := by
        rw [← pow_add_spf]; congr 1; omega
      rw [h1]
      have hrem : (ofNat 3 / ofNat 4) ^ (L + 1 - (16 * M + 13)) ≤ 1 := by
        conv => rhs; rw [← one_pow_spf (L + 1 - (16 * M + 13))]
        exact pow_mono_spf h34_nn h34_le1 _
      have hm := mul_le_mul_of_nonneg_left hrem (pow_nonneg_spf h34_nn (16 * M + 13))
      rw [EReal.mul_one] at hm
      refine le_trans hm ?_
      rw [pow_add_spf, pow_mul_spf]; grind
    -- `eexp E3 ≤ (11 / 10) ^ M`!
    have he3_M : eexp E3 ≤ (ofNat 11 / ofNat 10) ^ M := by
      have h1 : E3 ≤ ofNat M * (1 / ofNat 1000) := by
        refine le_trans hE3_le ?_
        have hnat : 9 * L ≤ 200 * M := by omega
        have hR : ofNat 9 * ofNat L ≤ ofNat 200 * ofNat M := by
          rw [← ofNat_mul, ← ofNat_mul]; exact ofNat_le_iff.mpr hnat
        have h200k : (ofNat 200000 : EReal) = ofNat 200 * ofNat 1000 := by rw [← ofNat_mul]
        have hc200k := mul_inv_cancel (ne_of_lt (ofNat_pos (by decide : 0 < 200000))).symm
        have hc1000 := mul_inv_cancel (ne_of_lt (ofNat_pos (by decide : 0 < 1000))).symm
        have h200_inv : ofNat 200 * inv (ofNat 200000) = inv (ofNat 1000) := by
          have h' : ofNat 1000 * (ofNat 200 * inv (ofNat 200000)) = 1 := by grind
          grind
        have hm := mul_le_mul_of_nonneg_right hR (le_of_lt (inv_pos (ofNat_pos (by decide : 0 < 200000))))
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
    -- Combine: `4 * 16 * (3/4)^13 ≤ 2` and `16 * (3/4)^16 * (11/10) ≤ 1 / 5`!
    have hfront : ofNat 4 * ofNat 16 * (ofNat 3 / ofNat 4) ^ 13 ≤ ofNat 2 := by
      rw [pow_div_ofNat_ssf 3 4 13 (by decide)]
      have h413p := ofNat_pos (by decide : 0 < 4 ^ 13)
      have hnat : ofNat 4 * ofNat 16 * ofNat (3 ^ 13) ≤ ofNat 2 * ofNat (4 ^ 13) := by
        rw [← ofNat_mul, ← ofNat_mul, ← ofNat_mul]; exact ofNat_le_iff.mpr (by decide)
      have hm := mul_le_mul_of_nonneg_right hnat (le_of_lt (inv_pos h413p))
      have hc := mul_inv_cancel (ne_of_lt h413p).symm
      rw [div_eq_mul_inv]; grind
    have hbaseM : ofNat 16 * (ofNat 3 / ofNat 4) ^ 16 * (ofNat 11 / ofNat 10) ≤ 1 / ofNat 5 := by
      rw [pow_div_ofNat_ssf 3 4 16 (by decide)]
      have h416p := ofNat_pos (by decide : 0 < 4 ^ 16)
      have h10p := ofNat_pos (by decide : 0 < 10)
      have h5p := ofNat_pos (by decide : 0 < 5)
      have hnat : ofNat 16 * ofNat (3 ^ 16) * ofNat 11 * ofNat 5 ≤ ofNat (4 ^ 16) * ofNat 10 := by
        rw [← ofNat_mul, ← ofNat_mul, ← ofNat_mul, ← ofNat_mul]; exact ofNat_le_iff.mpr (by decide)
      have hm := mul_le_mul_of_nonneg_right hnat
        (mul_nonneg (mul_nonneg (le_of_lt (inv_pos h416p)) (le_of_lt (inv_pos h10p))) (le_of_lt (inv_pos h5p)))
      have hc1 := mul_inv_cancel (ne_of_lt h416p).symm
      have hc2 := mul_inv_cancel (ne_of_lt h10p).symm
      have hc3 := mul_inv_cancel (ne_of_lt h5p).symm
      simp only [div_eq_mul_inv]; grind
    have hcomb1 : ofNat 4 * (ofNat 16) ^ (M + 1) * (ofNat 3 / ofNat 4) ^ (L + 1) * eexp E3 ≤
        (ofNat 4 * ofNat 16 * (ofNat 3 / ofNat 4) ^ 13) *
        (ofNat 16 * (ofNat 3 / ofNat 4) ^ 16 * (ofNat 11 / ofNat 10)) ^ M := by
      have h1 := mul_le_mul hpowL he3_M (le_of_lt (eexp_pos _))
        (mul_nonneg (pow_nonneg_spf h34_nn 13) (pow_nonneg_spf (pow_nonneg_spf h34_nn 16) M))
      have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (ofNat_nonneg 4) (pow_nonneg_spf (ofNat_nonneg 16) (M + 1)))
      have h16p : (ofNat 16 : EReal) ^ (M + 1) = (ofNat 16) ^ M * ofNat 16 := rfl
      rw [h16p, mul_pow_spf, mul_pow_spf]; grind
    have hM5 : (1 / ofNat 5) ^ M ≤ (1 / ofNat 5) ^ 5 := by
      have h15_nn : (0 : EReal) ≤ 1 / ofNat 5 := div_nonneg (le_of_lt zero_lt_one) (ofNat_nonneg 5)
      have h15_le1 : (1 : EReal) / ofNat 5 ≤ 1 := by
        rw [div_le_iff (ofNat_pos (by decide : 0 < 5)), EReal.one_mul]; exact ofNat_le_iff.mpr (by decide)
      have hsp : (1 / ofNat 5) ^ M = (1 / ofNat 5) ^ 5 * (1 / ofNat 5) ^ (M - 5) := by
        rw [← pow_add_spf]; congr 1; omega
      rw [hsp]
      have hrem : (1 / ofNat 5) ^ (M - 5) ≤ 1 := by
        conv => rhs; rw [← one_pow_spf (M - 5)]
        exact pow_mono_spf h15_nn h15_le1 _
      have hm := mul_le_mul_of_nonneg_left hrem (pow_nonneg_spf h15_nn 5)
      rwa [EReal.mul_one] at hm
    have hbaseM_nn : (0 : EReal) ≤ ofNat 16 * (ofNat 3 / ofNat 4) ^ 16 * (ofNat 11 / ofNat 10) :=
      mul_nonneg (mul_nonneg (ofNat_nonneg 16) (pow_nonneg_spf h34_nn 16)) (div_nonneg (ofNat_nonneg 11) (ofNat_nonneg 10))
    have hpowM : (ofNat 16 * (ofNat 3 / ofNat 4) ^ 16 * (ofNat 11 / ofNat 10)) ^ M ≤ (1 / ofNat 5) ^ 5 :=
      le_trans (pow_mono_spf hbaseM_nn hbaseM M) hM5
    have hprod2 := mul_le_mul hfront hpowM (pow_nonneg_spf hbaseM_nn M) (ofNat_nonneg 2)
    refine le_trans hcomb1 (le_trans hprod2 ?_)
    have h15_5 : (1 / ofNat 5) ^ 5 = ofNat 1 / ofNat (5 ^ 5) := by
      have h1e : (1 : EReal) = ofNat 1 := rfl; rw [h1e, pow_div_ofNat_ssf 1 5 5 (by decide)]
    rw [h15_5]
    have h55p := ofNat_pos (by decide : 0 < 5 ^ 5)
    have h1000p := ofNat_pos (by decide : 0 < 1000)
    have hnat : ofNat 2 * ofNat 1000 ≤ ofNat (5 ^ 5) := by
      rw [← ofNat_mul]; exact ofNat_le_iff.mpr (by decide)
    have hm := mul_le_mul_of_nonneg_right hnat (mul_nonneg (le_of_lt (inv_pos h55p)) (le_of_lt (inv_pos h1000p)))
    have hc1 := mul_inv_cancel (ne_of_lt h55p).symm
    have hc2 := mul_inv_cancel (ne_of_lt h1000p).symm
    simp only [div_eq_mul_inv, ofNat_one]; grind
  -- Term 3: `(1/2)^(L+2) * eexp E3 ≤ 1 / 1000`!
  have hT3 : ((1 : EReal) / 2) ^ (L + 2) * eexp E3 ≤ 1 / ofNat 1000 := by
    have he3_L : eexp E3 ≤ (ofNat 3 / ofNat 2) ^ L := by
      have h1 : E3 ≤ ofNat L * (1 / ofNat 10) := by
        refine le_trans hE3_le ?_
        have hnat : ofNat 9 * ofNat 10 ≤ ofNat 200000 := by
          rw [← ofNat_mul]; exact ofNat_le_iff.mpr (by decide)
        have h200kp := ofNat_pos (by decide : 0 < 200000)
        have h10p := ofNat_pos (by decide : 0 < 10)
        have hm := mul_le_mul_of_nonneg_right hnat (mul_nonneg (le_of_lt (inv_pos h200kp)) (le_of_lt (inv_pos h10p)))
        have hc1 := mul_inv_cancel (ne_of_lt h200kp).symm
        have hc2 := mul_inv_cancel (ne_of_lt h10p).symm
        have h9_le : ofNat 9 / ofNat 200000 ≤ 1 / ofNat 10 := by simp only [div_eq_mul_inv]; grind
        have hL := mul_le_mul_of_nonneg_right h9_le (ofNat_nonneg L)
        grind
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
      rw [pow_div_ofNat_ssf 3 4 4 (by decide)]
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
      have h1e : (1 : EReal) = ofNat 1 := rfl; rw [h1e, pow_div_ofNat_ssf 1 3 7 (by decide)]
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
  -- Term 4: `(3/2)^(shift + 3) * (3125/3456)^(D / 5) ≤ (1 / 1000) * F_decay q`!
  have hT4 : (ofNat 3 / ofNat 2) ^ (shift + 3) * (ofNat 3125 / ofNat 3456) ^ (D / 5) ≤
      (1 / ofNat 1000) * F_decay q := by
    -- Lower bound `F_decay q ≥ eexp (-(ofNat (L * L)))`!
    have hFq_lb : eexp (-(ofNat (L * L))) ≤ F_decay q := by
      unfold F_decay
      have hqne : q ≠ 0 := by omega
      simp only [hqne, ↓reduceIte]
      have hlnq_nn : 0 ≤ eln (ofNat q) := by
        have := eln_mono zero_lt_one (ofNat_le_iff.mpr hq_pos); rwa [eln_one] at this
      have hsq : c_decay * eln (ofNat q) * eln (ofNat q) ≤ ofNat (L * L) := by
        have h1 : eln (ofNat q) * eln (ofNat q) ≤ ofNat (5 * L) * ofNat (5 * L) :=
          mul_le_mul hlnq_le_5L hlnq_le_5L hlnq_nn (ofNat_nonneg _)
        have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt c_decay_pos)
        rw [← EReal.mul_assoc] at h2
        refine le_trans h2 ?_
        unfold c_decay
        have h1Mp := ofNat_pos (by decide : 0 < 1000000)
        have hnat : (5 * L) * (5 * L) ≤ (L * L) * 1000000 := by
          have h25 : (5 * L) * (5 * L) = (L * L) * 25 := by ac_rfl
          rw [h25]; exact Nat.mul_le_mul_left (L * L) (by decide)
        have hR : ofNat (5 * L) * ofNat (5 * L) ≤ ofNat (L * L) * ofNat 1000000 := by
          rw [← ofNat_mul, ← ofNat_mul]; exact ofNat_le_iff.mpr hnat
        have hm := mul_le_mul_of_nonneg_right hR (le_of_lt (inv_pos h1Mp))
        have hc := mul_inv_cancel (ne_of_lt h1Mp).symm
        rw [div_eq_mul_inv]; grind
      have hexp := eexp_mono (show -(ofNat (L * L)) ≤ -(c_decay * eln (ofNat q) * eln (ofNat q)) by grind)
      have h1 := mul_le_mul_of_nonneg_right C_decay_ge_one (le_of_lt (eexp_pos (-(c_decay * eln (ofNat q) * eln (ofNat q)))))
      rw [EReal.one_mul] at h1
      exact le_trans hexp h1
    -- Upper bound `(3/2)^(shift+3) ≤ eexp (ofNat L)` and `(3125/3456)^(D/5) ≤ eexp (-(ofNat (D / 5) / 12))`!
    have h32_L : (ofNat 3 / ofNat 2) ^ (shift + 3) ≤ eexp (ofNat L) := by
      have h32_ge1 : (1 : EReal) ≤ ofNat 3 / ofNat 2 := by
        rw [le_div_iff (ofNat_pos (by decide : 0 < 2)), EReal.one_mul]; exact ofNat_le_iff.mpr (by decide)
      have h32_le_e : ofNat 3 / ofNat 2 ≤ eexp 1 := by
        have hle2 : ofNat 3 / ofNat 2 ≤ (2 : EReal) := by
          rw [div_le_iff (ofNat_pos (by decide : 0 < 2))]; have h2e : (2 : EReal) = ofNat 2 := rfl
          rw [h2e, ← ofNat_mul]; exact ofNat_le_iff.mpr (by decide)
        have h2e : (2 : EReal) ≤ eexp 1 := by have := one_add_le_eexp (1 : EReal); grind
        exact le_trans hle2 h2e
      have hmono : (ofNat 3 / ofNat 2) ^ (shift + 3) ≤ (ofNat 3 / ofNat 2) ^ L := by
        have hsp : (ofNat 3 / ofNat 2) ^ L = (ofNat 3 / ofNat 2) ^ (shift + 3) * (ofNat 3 / ofNat 2) ^ (L - (shift + 3)) := by
          rw [← pow_add_spf]; congr 1; omega
        rw [hsp]
        have hge : 1 ≤ (ofNat 3 / ofNat 2) ^ (L - (shift + 3)) := by
          conv => lhs; rw [← one_pow_spf (L - (shift + 3))]
          exact pow_mono_spf (le_of_lt zero_lt_one) h32_ge1 _
        have hm := mul_le_mul_of_nonneg_left hge (pow_nonneg_spf (div_nonneg (ofNat_nonneg 3) (ofNat_nonneg 2)) (shift + 3))
        rwa [EReal.mul_one] at hm
      refine le_trans hmono ?_
      have hp := pow_mono_spf (div_nonneg (ofNat_nonneg 3) (ofNat_nonneg 2)) h32_le_e L
      rwa [← eexp_nat_mul, EReal.mul_one] at hp
    have hch_exp : (ofNat 3125 / ofNat 3456) ^ (D / 5) ≤ eexp (ofNat (D / 5) * -(1 / ofNat 12)) := by
      have hbase : ofNat 3125 / ofNat 3456 ≤ eexp (-(1 / ofNat 12)) := by
        have hle : ofNat 3125 / ofNat 3456 ≤ 1 + -(1 / ofNat 12) := by
          have h11 : (1 : EReal) + -(1 / ofNat 12) = ofNat 11 / ofNat 12 := by
            have hc := mul_inv_cancel (ne_of_lt (ofNat_pos (by decide : 0 < 12))).symm
            have h12 : (ofNat 12 : EReal) = ofNat 11 + 1 := by rw [← ofNat_one, ← ofNat_add]
            rw [div_eq_mul_inv, div_eq_mul_inv]; grind
          rw [h11]
          have h3456p := ofNat_pos (by decide : 0 < 3456)
          have h12p := ofNat_pos (by decide : 0 < 12)
          have hnat : ofNat 3125 * ofNat 12 ≤ ofNat 11 * ofNat 3456 := by
            rw [← ofNat_mul, ← ofNat_mul]; exact ofNat_le_iff.mpr (by decide)
          have hm := mul_le_mul_of_nonneg_right hnat (mul_nonneg (le_of_lt (inv_pos h3456p)) (le_of_lt (inv_pos h12p)))
          have hc1 := mul_inv_cancel (ne_of_lt h3456p).symm
          have hc2 := mul_inv_cancel (ne_of_lt h12p).symm
          simp only [div_eq_mul_inv]; grind
        exact le_trans hle (one_add_le_eexp _)
      have hp := pow_mono_spf (div_nonneg (ofNat_nonneg 3125) (ofNat_nonneg 3456)) hbase (D / 5)
      rwa [← eexp_nat_mul] at hp
    -- Nat inequality: `12 * (L * L + L + 1000) ≤ D / 5`!
    have hD5_ge : 12 * (L * L + L + 1000) ≤ D / 5 := by
      have hD_lb : 2 ^ (3 * L - 1) ≤ D := by
        have h1 := pow2_bitLenNat_sub_one_le hD_pos
        have h2 : 3 * L - 1 ≤ bitLenNat D - 1 := by dsimp only [L]; omega
        exact Nat.le_trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2) h2) h1
      have hlin : 100 * L * L ≤ 2 ^ (3 * L - 1) := by
        have hk_le : ∀ k : Nat, 1 ≤ k → k ≤ 2 ^ (k - 1) := fun k hk => by
          induction k with
          | zero => omega
          | succ k ihk =>
            by_cases hk0 : k = 0
            · subst hk0; decide
            · have ih' := ihk (by omega)
              have h1 : 2 ^ k = 2 ^ (k - 1) * 2 := by
                conv => lhs; rw [show k = (k - 1) + 1 by omega]; rw [Nat.pow_succ]
              have hsub : k + 1 - 1 = k := by omega
              rw [hsub, h1]; omega
        have hL1 := hk_le L (by omega)
        have hLL : L * L ≤ 2 ^ (2 * L - 2) := by
          have hm := Nat.mul_le_mul hL1 hL1
          have hp : 2 ^ (L - 1) * 2 ^ (L - 1) = 2 ^ (2 * L - 2) := by rw [← Nat.pow_add]; congr 1; omega
          rwa [hp] at hm
        have h100 : 100 ≤ 2 ^ (L + 1) :=
          Nat.le_trans (by decide : 100 ≤ 2 ^ 7) (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 7 ≤ L + 1))
        have hm := Nat.mul_le_mul h100 hLL
        have hp : 2 ^ (L + 1) * 2 ^ (2 * L - 2) = 2 ^ (3 * L - 1) := by rw [← Nat.pow_add]; congr 1; omega
        rw [Nat.mul_assoc]; exact Nat.le_trans hm (by rw [hp]; exact Nat.le_refl _)
      have hquad : 60 * (L * L + L + 1000) + 5 ≤ 100 * L * L := by
        have hL100 : 100 * L ≤ L * L := Nat.mul_le_mul_right L hL_ge
        have h10k : 10000 ≤ L * L := Nat.mul_le_mul hL_ge hL_ge
        have hL_eq : 100 * L * L = 100 * (L * L) := by ac_rfl
        clear hq hDsq hD_ge hratio hlnq_le_5L hE3_le hT1 hT2 hT3 hFq_lb h32_L hch_exp hD_lb hlin
        omega
      have hleD : 60 * (L * L + L + 1000) + 5 ≤ D := Nat.le_trans hquad (Nat.le_trans hlin hD_lb)
      exact (Nat.le_div_iff_mul_le (by decide : 0 < 5)).mpr
        (by rw [show 12 * (L * L + L + 1000) * 5 = 60 * (L * L + L + 1000) by rw [Nat.mul_right_comm]]
            exact Nat.le_trans (Nat.le_add_right _ 5) hleD)
    have hprod := mul_le_mul h32_L hch_exp (pow_nonneg_spf (div_nonneg (ofNat_nonneg 3125) (ofNat_nonneg 3456)) (D / 5)) (le_of_lt (eexp_pos _))
    rw [← eexp_add] at hprod
    have hexp_le : ofNat L + ofNat (D / 5) * -(1 / ofNat 12) ≤ -(ofNat 1000) + -(ofNat (L * L)) := by
      have h12p := ofNat_pos (by decide : 0 < 12)
      have hR : ofNat 12 * (ofNat (L * L) + ofNat L + ofNat 1000) ≤ ofNat (D / 5) := by
        rw [← ofNat_add, ← ofNat_add, ← ofNat_mul]; exact ofNat_le_iff.mpr hD5_ge
      have hm := mul_le_mul_of_nonneg_right hR (le_of_lt (inv_pos h12p))
      have hc := mul_inv_cancel (ne_of_lt h12p).symm
      have hL' : ofNat 12 * (ofNat (L * L) + ofNat L + ofNat 1000) * inv (ofNat 12) =
          ofNat (L * L) + ofNat L + ofNat 1000 := by
        rw [EReal.mul_comm (ofNat 12), EReal.mul_assoc, hc, EReal.mul_one]
      rw [hL'] at hm
      clear hq hDsq hD_ge hratio hlnq_le_5L hE3_le hT1 hT2 hT3 hFq_lb h32_L hch_exp hprod hR hL'
      rw [div_eq_mul_inv]; grind
    have h1 := le_trans hprod (eexp_mono hexp_le)
    rw [eexp_add] at h1
    have he1000 : eexp (-(ofNat 1000)) ≤ 1 / ofNat 1000 := by
      refine le_trans (eexp_neg_le_inv_one_add (ofNat_nonneg 1000)) ?_
      rw [div_eq_mul_inv, EReal.one_mul]
      exact inv_le_inv (ofNat_pos (by decide : 0 < 1000)) (by grind : ofNat 1000 ≤ 1 + ofNat 1000)
    exact le_trans h1 (mul_le_mul he1000 hFq_lb (le_of_lt (eexp_pos _)) (div_nonneg (le_of_lt zero_lt_one) (ofNat_nonneg 1000)))
  -- Combine all 4 terms: `(200/201 + 1/1000 + 1/1000 + 1/1000) * F_decay q ≤ F_decay q`!
  rw [hratio]
  have hbulk : ((ofNat 399 / ofNat 400) ^ M +
      ofNat 4 * (ofNat 16) ^ (M + 1) * (ofNat 3 / ofNat 4) ^ (L + 1) +
      ((1 : EReal) / 2) ^ (L + 2)) * (F_decay q * eexp E3) ≤
      (ofNat 200 / ofNat 201 + 1 / ofNat 1000 + 1 / ofNat 1000) * F_decay q := by
    have hdist : ((ofNat 399 / ofNat 400) ^ M +
        ofNat 4 * (ofNat 16) ^ (M + 1) * (ofNat 3 / ofNat 4) ^ (L + 1) +
        ((1 : EReal) / 2) ^ (L + 2)) * (F_decay q * eexp E3) =
        ((ofNat 399 / ofNat 400) ^ M * eexp E3 +
         ofNat 4 * (ofNat 16) ^ (M + 1) * (ofNat 3 / ofNat 4) ^ (L + 1) * eexp E3 +
         ((1 : EReal) / 2) ^ (L + 2) * eexp E3) * F_decay q := by grind
    rw [hdist]
    exact mul_le_mul_of_nonneg_right (EReal.add_le_add (EReal.add_le_add hT1 hT2) hT3) (F_decay_nonneg q)
  have hsum4 := EReal.add_le_add hbulk hT4
  refine le_trans hsum4 ?_
  have hcomb : (ofNat 200 / ofNat 201 + 1 / ofNat 1000 + 1 / ofNat 1000) * F_decay q +
      1 / ofNat 1000 * F_decay q =
      (ofNat 200 / ofNat 201 + ofNat 3 / ofNat 1000) * F_decay q := by
    have h3 : (1 : EReal) / ofNat 1000 + 1 / ofNat 1000 + 1 / ofNat 1000 = ofNat 3 / ofNat 1000 := by
      have h3e : (ofNat 3 : EReal) = 1 + 1 + 1 := by rw [← ofNat_one, ← ofNat_add, ← ofNat_add]
      simp only [div_eq_mul_inv]; rw [h3e]; grind
    grind
  rw [hcomb]
  have hlt1 : ofNat 200 / ofNat 201 + ofNat 3 / ofNat 1000 ≤ 1 := by
    clear hq hDsq hD_ge hratio hlnq_le_5L hE3_le hT1 hT2 hT3 hT4 hbulk hsum4 hcomb
    have h201p := ofNat_pos (by decide : 0 < 201)
    have h1000p := ofNat_pos (by decide : 0 < 1000)
    have hnat : ofNat 200 * ofNat 1000 + ofNat 3 * ofNat 201 ≤ ofNat 201 * ofNat 1000 := by
      rw [← ofNat_mul, ← ofNat_mul, ← ofNat_add, ← ofNat_mul]; exact ofNat_le_iff.mpr (by omega)
    have hm := mul_le_mul_of_nonneg_right hnat (mul_nonneg (le_of_lt (inv_pos h201p)) (le_of_lt (inv_pos h1000p)))
    have hc1 := mul_inv_cancel (ne_of_lt h201p).symm
    have hc2 := mul_inv_cancel (ne_of_lt h1000p).symm
    simp only [div_eq_mul_inv]; grind
  have hm := mul_le_mul_of_nonneg_right hlt1 (F_decay_nonneg q)
  rwa [EReal.one_mul] at hm

/-- **MASTER STRONG-INDUCTION THEOREM (`M_bound_le_F_decay`)**:
    For EVERY `q ≥ 1`, EVERY truncation `R`, and EVERY `ξ` with `3 ∤ ξ`:
      `M_bound q R ξ ≤ F_decay q`! -/
theorem M_bound_le_F_decay (q R ξ : Nat) (hq : 1 ≤ q) (hξ : ξ % 3 ≠ 0) :
    M_bound q R ξ ≤ F_decay q := by
  induction q using Nat.strongRecOn generalizing R ξ with
  | ind q ih =>
    by_cases hbase : q ≤ 2 ^ Q0_exp
    · exact le_trans (M_bound_le_one q R ξ) (one_le_F_decay_of_le_pow2 hq hbase)
    · have hq_gt : 2 ^ Q0_exp < q := by omega
      -- Step 0: Reduce `ξ` to positive `r = modDist (3^(2*q)) ξ` with `1 ≤ r`, `2*r < 3^(2*q)`, `r % 3 ≠ 0`!
      let M := 3 ^ (2 * q)
      have hM_pos : 0 < M := pow3_pos_spf (2 * q)
      have hM_dvd3 : 3 ∣ M := ⟨3 ^ (2 * q - 1), by dsimp only [M]; conv => lhs; rw [show 2 * q = (2 * q - 1) + 1 by omega]; rw [Nat.pow_succ, Nat.mul_comm]⟩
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
      let r := modDist M ξ
      have hr_eq_cases : r = u ∨ r = M - u := by
        dsimp only [r, u]; unfold modDist
        by_cases h : ξ % M ≤ M - ξ % M
        · left; omega
        · right; omega
      have hMb_eq : M_bound q R ξ = M_bound q R r := by
        rcases hr_eq_cases with h | h
        · rw [h]; dsimp only [u]; exact (M_bound_mod q R ξ).symm
        · rw [h]; dsimp only [u]; exact (M_bound_neg_mod q R ξ).symm
      rw [hMb_eq]
      have hr1 : 1 ≤ r := by rcases hr_eq_cases with h | h <;> rw [h] <;> omega
      have hr2 : 2 * r < M := by
        dsimp only [r]; unfold modDist; omega
      have hr3 : r % 3 ≠ 0 := by
        rcases hr_eq_cases with h | h
        · rw [h]; exact hu_not3
        · rw [h]
          rcases hM_dvd3 with ⟨k3, hk3⟩
          omega
      have hIH_all : ∀ q', q' < q → ∀ ξ', ξ' % 3 ≠ 0 → M_bound q' R ξ' ≤ F_decay q' := fun q' hq' ξ' hξ' => by
        by_cases hq'0 : q' = 0
        · subst hq'0
          exact le_trans (M_bound_zero_le_one R ξ') (by unfold F_decay; simp only [↓reduceIte]; exact C_decay_ge_one)
        · exact ih q' hq' R ξ' (by omega) hξ'
      -- Now dispatch the 4 exhaustive regimes!
      by_cases hreg1 : r % 4 ≠ 0 ∨ 4 * r ≥ M
      · have h1 := M_bound_regime1 (R := R) hq hr1 hr2 hr3 hreg1 (F_decay_nonneg (q - 1))
          (hIH_all (q - 1) (by omega))
        exact le_trans h1 (regime1_F_decay_close hq_gt)
      · have hr4 : 4 * r < M := by omega
        have hr_div4 : r % 4 = 0 := by
          by_cases h : r % 4 = 0
          · exact h
          · exact absurd (Or.inl h) hreg1
        have hD2 : 2 ≤ v2Nat r := by
          obtain ⟨r0, hr0_odd, hr_eq⟩ := v2Nat_factor hr1
          by_cases hlt : v2Nat r < 2
          · exfalso
            have hv01 : v2Nat r = 0 ∨ v2Nat r = 1 := by omega
            rcases hv01 with hv | hv
            · rw [hv, Nat.pow_zero, Nat.one_mul] at hr_eq; omega
            · rw [hv, Nat.pow_one] at hr_eq; omega
          · omega
        by_cases hreg2a : v2Nat r < 200
        · have h1 := M_bound_regime2a (R := R) hq hr1 hr4 hr3 hD2 hreg2a (F_decay_nonneg (q - 1))
            (hIH_all (q - 1) (by omega))
          exact le_trans h1 (regime2a_F_decay_close hq_gt)
        · have hD200 : 200 ≤ v2Nat r := by omega
          by_cases hreg2b : v2Nat r * v2Nat r < q
          · have h1 := M_bound_regime2b (R := R) hq_gt hr1 hr4 hr3 hD200 hreg2b hIH_all
            exact le_trans h1 (regime2b_F_decay_close hq_gt hD200 hreg2b)
          · have hDsq : q ≤ v2Nat r * v2Nat r := by omega
            have h1 := M_bound_regime3 (R := R) hq_gt hr1 hr4 hr3 hDsq hIH_all
            exact le_trans h1 (regime3_F_decay_close hq_gt hDsq)

/-- **HEADLINE THEOREM 1 — UNCONDITIONAL QUASI-POLYNOMIAL `exp(-c (ln n)^2)` 3-ADIC SYRACUSE FOURIER DECAY
    (`syrFourier_quasipoly_decay_unconditional`)**:
    100% unconditionally, there exists `C > 0` such that for EVERY `n ≥ 1` and EVERY `ξ` with `3 ∤ ξ`:
      `normSq (syrFourier n ξ) ≤ C * eexp (-(1 / ofNat 1000000) * eln (ofNat n) * eln (ofNat n))`! -/
theorem syrFourier_quasipoly_decay_unconditional :
    ∃ C : EReal, 0 < C ∧ ∀ n : Nat, 1 ≤ n → ∀ ξ : Nat, ξ % 3 ≠ 0 →
      normSq (syrFourier n ξ) ≤ C * eexp (-(1 / ofNat 1000000) * eln (ofNat n) * eln (ofNat n)) := by
  let Cqp : EReal := C_decay * C_decay * eexp (ofNat 8 * c_decay)
  have hCqp_pos : 0 < Cqp := mul_pos (mul_pos (eexp_pos _) (eexp_pos _)) (eexp_pos _)
  refine ⟨Cqp, hCqp_pos, fun n hn ξ hξ => ?_⟩
  -- Step 1: For EVERY `q ≥ 1` and `ξ` (`3 ∤ ξ`), `normSq (syrFourier (2 * q) ξ) ≤ (F_decay q)^2`!
  have heven : ∀ q : Nat, 1 ≤ q → ∀ η : Nat, η % 3 ≠ 0 →
      normSq (syrFourier (2 * q) η) ≤ F_decay q * F_decay q := fun q hq η hη =>
    normSq_syrFourier_even_le_of_Mbound (q := q) (ξ := η) hq (B := F_decay q) (F_decay_nonneg q)
      (fun R => M_bound_le_F_decay q R η hq hη)
  -- Step 2: Lift to ALL `n ≥ 1` with `q = max 1 (n / 2)`!
  let q := max 1 (n / 2)
  have hq1 : 1 ≤ q := by dsimp only [q]; omega
  have hns_Fq : normSq (syrFourier n ξ) ≤ F_decay q * F_decay q := by
    by_cases hn1 : n = 1
    · subst hn1
      have hqeq : q = 1 := by dsimp only [q]; decide
      rw [hqeq]
      have h1F : (1 : EReal) ≤ F_decay 1 :=
        one_le_F_decay_of_le_pow2 (by decide) (pow2_pos_spf Q0_exp)
      exact le_trans (syrFourier_normSq_le_one 1 ξ) (by have := mul_le_mul h1F h1F (le_of_lt zero_lt_one) (F_decay_nonneg 1); rwa [EReal.one_mul] at this)
    · have hqeq : q = n / 2 := by dsimp only [q]; omega
      by_cases hev : n % 2 = 0
      · have hn2q : n = 2 * q := by omega
        rw [hn2q]; exact heven q hq1 ξ hξ
      · have hn2q1 : n = 2 * q + 1 := by omega
        rw [hn2q1, syrFourier_one_step (2 * q) ξ]
        have hL_pos : 1 ≤ 2 * 3 ^ (2 * q) := by have := pow3_pos_spf (2 * q); omega
        have hbd := normSq_sumRangeC_le_sq
          (N := 2 * 3 ^ (2 * q))
          (z := fun r => scale (geomStepProb (2 * 3 ^ (2 * q)) r)
            (eChar (3 ^ (2 * q + 1)) ((inv2Pow3 (2 * q)) ^ r * ξ) * syrFourier (2 * q) ((inv2Pow3 (2 * q)) ^ r * ξ)))
          (b := fun r => geomStepProb (2 * 3 ^ (2 * q)) r * F_decay q)
          (fun r _ => mul_nonneg (geomStepProb_nonneg _ _) (F_decay_nonneg q))
          (fun r _ => by
            rw [normSq_scale, normSq_mul, eChar_normSq, EReal.one_mul]
            have hnot3 : ((inv2Pow3 (2 * q)) ^ r * ξ) % 3 ≠ 0 := pow_inv2Pow3_mul_not_dvd3 hξ
            have h1 := heven q hq1 _ hnot3
            have hm := mul_le_mul_of_nonneg_left h1 (sq_nonneg (geomStepProb (2 * 3 ^ (2 * q)) r))
            grind)
        rw [sumRangeR_mul_right_spf, geomStepProb_sum_one hL_pos, EReal.one_mul] at hbd
        exact hbd
  -- Step 3: Compare `F_decay q * F_decay q` against `Cqp * eexp (-(1/1000000) * (eln n)^2)`!
  refine le_trans hns_Fq ?_
  unfold F_decay
  have hqne : q ≠ 0 := by omega
  simp only [hqne, ↓reduceIte]
  have hL_eq : C_decay * eexp (-(c_decay * eln (ofNat q) * eln (ofNat q))) *
      (C_decay * eexp (-(c_decay * eln (ofNat q) * eln (ofNat q)))) =
      (C_decay * C_decay) * eexp (-(ofNat 2 * c_decay * eln (ofNat q) * eln (ofNat q))) := by
    have h2e : (ofNat 2 : EReal) = 2 := rfl
    have he2 : eexp (-(c_decay * eln (ofNat q) * eln (ofNat q))) *
        eexp (-(c_decay * eln (ofNat q) * eln (ofNat q))) =
        eexp (-(ofNat 2 * c_decay * eln (ofNat q) * eln (ofNat q))) := by
      rw [← eexp_add]; congr 1; rw [h2e]; grind
    grind
  rw [hL_eq]
  have hR_eq : Cqp * eexp (-(1 / ofNat 1000000) * eln (ofNat n) * eln (ofNat n)) =
      (C_decay * C_decay) * eexp (ofNat 8 * c_decay + -(c_decay * eln (ofNat n) * eln (ofNat n))) := by
    dsimp only [Cqp, c_decay]
    rw [EReal.mul_assoc, ← eexp_add]; congr 2; grind
  rw [hR_eq]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg C_decay)
  apply eexp_mono
  -- Since `n ≤ 4 * q`, `x := eln n ≤ eln q + 2 =: y + 2`, so `x^2 ≤ (y + 2)^2 ≤ 2*y^2 + 8`!
  let x := eln (ofNat n)
  let y := eln (ofNat q)
  have hx_nn : 0 ≤ x := by
    dsimp only [x]; have := eln_mono zero_lt_one (ofNat_le_iff.mpr hn); rwa [eln_one] at this
  have hxy : x ≤ y + 2 := by
    have hn4q : n ≤ 4 * q := by dsimp only [q]; omega
    have h1 : eln (ofNat n) ≤ eln (ofNat (4 * q)) :=
      eln_mono (ofNat_pos hn) (ofNat_le_iff.mpr hn4q)
    have h4q : eln (ofNat (4 * q)) = eln (ofNat q) + ofNat 2 * eln 2 := by
      have h4 : (ofNat (4 * q) : EReal) = (2 : EReal) ^ 2 * ofNat q := by
        rw [ofNat_mul]; congr 1; change ofNat 4 = (1 * (2 : EReal)) * 2; rw [EReal.one_mul]; have h2e : (2 : EReal) = ofNat 2 := rfl; rw [h2e, ← ofNat_mul]
      have h2p : (0 : EReal) < 2 := ofNat_pos (by decide : 0 < 2)
      rw [h4, eln_mul (pow_pos_spf h2p 2) (ofNat_pos hq1), eln_pow h2p 2]; grind
    rw [h4q] at h1
    have h2ln2 : ofNat 2 * eln 2 ≤ 2 := by
      have h34 : eln 2 ≤ 1 := le_trans eln_two_le_three_quarters (by rw [div_le_iff (ofNat_pos (by decide : 0 < 4)), EReal.one_mul]; exact ofNat_le_iff.mpr (by decide))
      have hm := mul_le_mul_of_nonneg_left h34 (ofNat_nonneg 2)
      have h2e : (ofNat 2 : EReal) = 2 := rfl; rw [EReal.mul_one, h2e] at hm; exact hm
    dsimp only [x, y]; grind
  have hx2_le : x * x ≤ 2 * (y * y) + 8 := by
    have hsq1 : x * x ≤ (y + 2) * (y + 2) := mul_le_mul hxy hxy hx_nn (le_trans hx_nn hxy)
    have hsq2 : 0 ≤ (y - 2) * (y - 2) := sq_nonneg _
    grind
  have hm := mul_le_mul_of_nonneg_left hx2_le (le_of_lt c_decay_pos)
  have h2e : (ofNat 2 : EReal) = 2 := rfl
  have h8e : (ofNat 8 : EReal) = 8 := rfl
  rw [h2e, h8e]; grind

/-- **HEADLINE THEOREM 2 — UNCONDITIONAL SUPER-POLYNOMIAL `O(n^{-A})` 3-ADIC SYRACUSE FOURIER DECAY
    FOR EVERY `A : Nat` (`syrFourier_superpoly_decay_unconditional`)**:
    For EVERY `A : Nat`, there exists `C > 0` such that for EVERY `n ≥ 1` and EVERY `ξ` with `3 ∤ ξ`:
      `(ofNat n) ^ A * normSq (syrFourier n ξ) ≤ C`! -/
theorem syrFourier_superpoly_decay_unconditional (A : Nat) :
    ∃ C : EReal, 0 < C ∧ ∀ n : Nat, 1 ≤ n → ∀ ξ : Nat, ξ % 3 ≠ 0 →
      (ofNat n) ^ A * normSq (syrFourier n ξ) ≤ C := by
  obtain ⟨Cqp, hCqp_pos, hqp⟩ := syrFourier_quasipoly_decay_unconditional
  refine ⟨Cqp * eexp (ofNat (A * A * 250000)), mul_pos hCqp_pos (eexp_pos _), fun n hn ξ hξ => ?_⟩
  have h1 := mul_le_mul_of_nonneg_left (hqp n hn ξ hξ) (pow_nonneg_spf (ofNat_nonneg n) A)
  have hnp : (0 : EReal) < ofNat n := ofNat_pos hn
  have hnA : (ofNat n) ^ A = eexp (ofNat A * eln (ofNat n)) := by
    rw [eexp_nat_mul, eexp_eln hnp]
  rw [hnA] at h1 ⊢
  refine le_trans h1 ?_
  have hL : eexp (ofNat A * eln (ofNat n)) *
      (Cqp * eexp (-(1 / ofNat 1000000) * eln (ofNat n) * eln (ofNat n))) =
      Cqp * eexp (ofNat A * eln (ofNat n) + -(1 / ofNat 1000000) * eln (ofNat n) * eln (ofNat n)) := by
    rw [← EReal.mul_assoc, EReal.mul_comm _ Cqp, EReal.mul_assoc, ← eexp_add]
  rw [hL]
  apply mul_le_mul_of_nonneg_left _ (le_of_lt hCqp_pos)
  apply eexp_mono
  -- Complete the square: `A * x - x^2 / 1000000 ≤ 250000 * A^2` because `(x / 1000 - 500 * A)^2 ≥ 0`!
  let x := eln (ofNat n)
  have hsq : 0 ≤ (x / ofNat 1000 - ofNat 500 * ofNat A) * (x / ofNat 1000 - ofNat 500 * ofNat A) := sq_nonneg _
  have h1Mp := ofNat_pos (by decide : 0 < 1000000)
  have h1kp := ofNat_pos (by decide : 0 < 1000)
  have h1M : (ofNat 1000000 : EReal) = ofNat 1000 * ofNat 1000 := by rw [← ofNat_mul]
  have h1k : (ofNat 1000 : EReal) = ofNat 2 * ofNat 500 := by rw [← ofNat_mul]
  have h250k : (ofNat 250000 : EReal) = ofNat 500 * ofNat 500 := by rw [← ofNat_mul]
  have hc1k := mul_inv_cancel (ne_of_lt h1kp).symm
  have h2e : (ofNat 2 : EReal) = 2 := rfl
  rw [ofNat_mul, ofNat_mul, h250k]
  simp only [div_eq_mul_inv] at hsq ⊢
  rw [h1M, inv_mul_rev]
  have h500_inv : ofNat 500 * inv (ofNat 1000) * 2 = 1 := by
    have h' : ofNat 500 * 2 = ofNat 1000 := by rw [← h2e, ← ofNat_mul]
    grind
  have hexp : (x * inv (ofNat 1000) - ofNat 500 * ofNat A) * (x * inv (ofNat 1000) - ofNat 500 * ofNat A) =
      (inv (ofNat 1000) * inv (ofNat 1000)) * x * x - ofNat A * x + ofNat A * ofNat A * (ofNat 500 * ofNat 500) := by
    clear hqp h1 hnA hL hsq
    grind
  rw [hexp] at hsq
  clear hqp h1 hnA hL hexp
  grind

/-- **HEADLINE THEOREM 3 — UNCONDITIONAL ARCHIMEDEAN SUPER-POLYNOMIAL `O((n - v3 ξ)^{-A})` WEYL DECAY
    FOR EVERY `A : Nat` (`syrFourier_archimedean_superpoly_decay`)**:
    For EVERY `A : Nat`, there exists `C > 0` such that for EVERY `ξ ≥ 1` and EVERY `n > v3 ξ`:
      `(ofNat (n - v3 ξ)) ^ A * normSq (syrFourier n ξ) ≤ C`! -/
theorem syrFourier_archimedean_superpoly_decay (A : Nat) :
    ∃ C : EReal, 0 < C ∧ ∀ ξ : Nat, 1 ≤ ξ → ∀ n : Nat, v3 ξ < n →
      (ofNat (n - v3 ξ)) ^ A * normSq (syrFourier n ξ) ≤ C := by
  obtain ⟨C, hC, hdec⟩ := syrFourier_superpoly_decay_unconditional A
  refine ⟨C, hC, fun ξ hξ n hn => ?_⟩
  obtain ⟨hfact, hmod3⟩ := mul_pow3_v3_free3 hξ
  have hneq : n = (n - v3 ξ) + v3 ξ := by omega
  have hsf : syrFourier n ξ = syrFourier (n - v3 ξ) (free3 ξ) := by
    have h1 : syrFourier n ξ = syrFourier ((n - v3 ξ) + v3 ξ) (3 ^ v3 ξ * free3 ξ) := by
      rw [← hneq, hfact]
    rw [h1]
    exact syrFourier_mul_pow3 (n - v3 ξ) (v3 ξ) (free3 ξ)
  rw [hsf]
  exact hdec (n - v3 ξ) (by omega) (free3 ξ) hmod3

/-! ### Part 4: Super-Polynomial `O(n^{-A})` Upgrades of Archimedean & Deterministic Equidistribution -/

/-- Exact telescoping upper bound for `∑_{i < k} 1 / (a + i)^2 ≤ 1 / (a - 1)` for `a ≥ 2`. -/
private theorem sumRangeR_inv_sq_tail_ssf {a : Nat} (ha : 2 ≤ a) (k : Nat) :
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

/-- Exact telescoping upper bound `∑_{h < N} (if h = 0 then 0 else 1 / h^2) ≤ 2`! -/
private theorem sumRangeR_inv_sq_le_two_ssf (N : Nat) :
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
      have h := sumRangeR_inv_sq_tail_ssf (a := 2) (by decide) (N - 2)
      have h1 : (1 : EReal) / ofNat (2 - 1) = 1 := by
        change (1 : EReal) / ofNat 1 = 1
        rw [ofNat_one, div_eq_mul_inv, EReal.one_mul]
        have := mul_inv_cancel (ne_of_lt zero_lt_one).symm; rwa [EReal.one_mul] at this
      rwa [h1] at h
    rw [hfront]; grind

/-- Elementary polynomial-vs-exponential domination: for EVERY `A : Nat` and EVERY `n ≥ 2`,
    `(ofNat n) ^ A ≤ (ofNat (6 * A + 1)) ^ A * ofNat (3 ^ (n / 2))`! -/
private theorem poly_le_const_mul_pow3_half (A : Nat) {n : Nat} (hn : 2 ≤ n) :
    (ofNat n) ^ A ≤ (ofNat (6 * A + 1)) ^ A * ofNat (3 ^ (n / 2)) := by
  by_cases hA0 : A = 0
  · subst hA0; change (1 : EReal) ≤ 1 * ofNat (3 ^ (n / 2))
    rw [EReal.one_mul, ← ofNat_one]; exact ofNat_le_iff.mpr (pow3_pos_spf (n / 2))
  · have hA1 : 1 ≤ A := by omega
    -- First show `1 / 2 ≤ eln 2` via `eexp (1 / 2) ≤ inv (1 - 1 / 2) = 2`!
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
    -- Now `(n / (6*A)) ^ A ≤ (eexp (n / (6*A))) ^ A = eexp (n / 6) ≤ eexp ((n / 2) * eln 2) = 2^(n/2) ≤ 3^(n/2)`!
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
        have h2p : (0 : EReal) < 2 := ofNat_pos (by decide : 0 < 2)
        have h62 : (ofNat 6 : EReal) = ofNat 3 * 2 := by have h2e : (2 : EReal) = ofNat 2 := rfl; rw [h2e, ← ofNat_mul]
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
    rw [pow_div_ofNat_ssf n K A hK_pos] at hchain
    have hKAp : (0 : EReal) < ofNat (K ^ A) := ofNat_pos (Nat.pow_pos hK_pos (n := A))
    have hm := mul_le_mul_of_nonneg_left hchain (le_of_lt hKAp)
    have hL : ofNat (K ^ A) * (ofNat (n ^ A) / ofNat (K ^ A)) = (ofNat n) ^ A := by
      have hc := mul_inv_cancel (ne_of_lt hKAp).symm
      rw [div_eq_mul_inv, ofNat_pow_spf n A]; grind
    rw [hL, ofNat_pow_spf] at hm
    have hK_le : (ofNat K) ^ A ≤ (ofNat (6 * A + 1)) ^ A :=
      pow_mono_spf (ofNat_nonneg K) (ofNat_le_iff.mpr (by dsimp only [K]; omega)) A
    exact le_trans hm (mul_le_mul_of_nonneg_right hK_le (ofNat_nonneg _))

/-- **HEADLINE THEOREM 4 — SUPER-POLYNOMIAL `O(n^{-A})` $L^2$ ARCHIMEDEAN DISCREPANCY OF `syrProb n`
    FOR EVERY `A : Nat` (`syrProb_l2_discrepancy_superpoly`)**:
    For EVERY `A : Nat`, there exists `C > 0` such that for EVERY `n ≥ 1`:
      `(ofNat n) ^ A * l2Discrepancy (3 ^ n) (syrProb n) ≤ C`! -/
theorem syrProb_l2_discrepancy_superpoly (A : Nat) :
    ∃ C : EReal, 0 < C ∧ ∀ n : Nat, 1 ≤ n →
      (ofNat n) ^ A * l2Discrepancy (3 ^ n) (syrProb n) ≤ C := by
  obtain ⟨C0, hC0_pos, harch⟩ := syrFourier_archimedean_superpoly_decay A
  let C : EReal := (ofNat 2) ^ A * C0 + (ofNat (6 * A + 1)) ^ A + 1
  have hC_pos : 0 < C := by
    have h1 : 0 < (ofNat 2) ^ A * C0 := mul_pos (pow_pos_spf (ofNat_pos (by decide : 0 < 2)) A) hC0_pos
    have h2 : 0 ≤ (ofNat (6 * A + 1)) ^ A := pow_nonneg_spf (ofNat_nonneg _) A
    dsimp only [C]; grind
  refine ⟨C, hC_pos, fun n hn => ?_⟩
  have hM2 : 2 ≤ 3 ^ n := by have := Nat.pow_le_pow_right (by decide : 1 ≤ 3) hn; omega
  have hsob := discrete_sobolev_l2_discrepancy hM2 (syrProb_sum_one n)
  have hdft_eq : ∀ h, dft (3 ^ n) (syrProb n) h = syrFourier n h := fun _ => rfl
  let f : Nat → EReal := fun h => if h = 0 then 0 else normSq (syrFourier n h) / (ofNat h * ofNat h)
  have hsob' : l2Discrepancy (3 ^ n) (syrProb n) ≤ ((1 : EReal) / 2) * sumRangeR (3 ^ n / 2 + 1) f := by
    refine le_trans hsob ?_
    apply mul_le_mul_of_nonneg_left _ half_nonneg_spf
    have hcongr : sumRangeR (3 ^ n / 2 + 1) (fun h => if h = 0 then (0 : EReal) else normSq (dft (3 ^ n) (syrProb n) h) / (ofNat h * ofNat h)) =
        sumRangeR (3 ^ n / 2 + 1) f :=
      sumRangeR_congr fun h _ => by
        dsimp only [f]
        split
        · rfl
        · rw [hdft_eq]
    rw [hcongr]; exact le_refl _
  by_cases hn1 : n = 1
  · subst hn1
    have hsum1 : ((1 : EReal) / 2) * sumRangeR (3 ^ 1 / 2 + 1) f ≤ 1 := by
      have h1 : sumRangeR 2 f ≤ sumRangeR 2 (fun h => if h = 0 then (0 : EReal) else 1 / (ofNat h * ofNat h)) := by
        apply sumRangeR_le; intro h _
        dsimp only [f]; split
        · exact le_refl 0
        · exact div_le_div_of_nonneg_right (syrFourier_normSq_le_one 1 h) (mul_nonneg (ofNat_nonneg h) (ofNat_nonneg h))
      have h2 := le_trans h1 (sumRangeR_inv_sq_le_two_ssf 2)
      have hm := mul_le_mul_of_nonneg_left h2 half_nonneg_spf
      have h2p : (0 : EReal) < 2 := ofNat_pos (by decide : 0 < 2)
      have hc : ((1 : EReal) / 2) * 2 = 1 := by rw [div_eq_mul_inv, EReal.one_mul, EReal.mul_comm, mul_inv_cancel (ne_of_lt h2p).symm]
      rwa [hc] at hm
    have h1A : (ofNat 1 : EReal) ^ A = 1 := by rw [ofNat_one, one_pow_spf]
    rw [h1A, EReal.one_mul]
    have h1leC : 1 ≤ C := by
      have h1 : 0 ≤ (ofNat 2) ^ A * C0 := mul_nonneg (pow_nonneg_spf (ofNat_nonneg 2) A) (le_of_lt hC0_pos)
      have h2 : 0 ≤ (ofNat (6 * A + 1)) ^ A := pow_nonneg_spf (ofNat_nonneg _) A
      dsimp only [C]; grind
    exact le_trans (le_trans hsob' hsum1) h1leC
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
    -- Low part: `(ofNat n) ^ A * ((1/2) * sumRangeR (3^m) f) ≤ 2^A * C0`!
    have hlo : (ofNat n) ^ A * (((1 : EReal) / 2) * sumRangeR (3 ^ m) f) ≤ (ofNat 2) ^ A * C0 := by
      have h1 : (ofNat n) ^ A * sumRangeR (3 ^ m) f ≤
          sumRangeR (3 ^ m) (fun h => ((ofNat 2) ^ A * C0) * (if h = 0 then (0 : EReal) else 1 / (ofNat h * ofNat h))) := by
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
          have hn_le : n ≤ 2 * (n - v3 h) := by dsimp only [m] at hv_lt; omega
          have hpow_le : (ofNat n) ^ A ≤ (ofNat 2) ^ A * (ofNat (n - v3 h)) ^ A := by
            rw [← mul_pow_spf, ← ofNat_mul]; exact pow_mono_spf (ofNat_nonneg n) (ofNat_le_iff.mpr hn_le) A
          have hns_bd : (ofNat n) ^ A * normSq (syrFourier n h) ≤ (ofNat 2) ^ A * C0 := by
            have hA := mul_le_mul_of_nonneg_right hpow_le (normSq_nonneg (syrFourier n h))
            have hB := mul_le_mul_of_nonneg_left (harch h (by omega) n (by dsimp only [m] at hv_lt; omega)) (pow_nonneg_spf (ofNat_nonneg 2) A)
            grind
          have hm := mul_le_mul_of_nonneg_right hns_bd (inv_nonneg (mul_nonneg (ofNat_nonneg h) (ofNat_nonneg h)))
          simp only [div_eq_mul_inv]; grind
      rw [sumRangeR_mul_left] at h1
      have h2 := le_trans h1 (mul_le_mul_of_nonneg_left (sumRangeR_inv_sq_le_two_ssf (3 ^ m))
        (mul_nonneg (pow_nonneg_spf (ofNat_nonneg 2) A) (le_of_lt hC0_pos)))
      have hm := mul_le_mul_of_nonneg_left h2 half_nonneg_spf
      have h2p : (0 : EReal) < 2 := ofNat_pos (by decide : 0 < 2)
      have hc : ((1 : EReal) / 2) * 2 = 1 := by rw [div_eq_mul_inv, EReal.one_mul, EReal.mul_comm, mul_inv_cancel (ne_of_lt h2p).symm]
      grind
    -- High part: `(ofNat n) ^ A * ((1/2) * sumRangeR _ (fun i => f (3^m + i))) ≤ (6*A + 1)^A`!
    have hhi : (ofNat n) ^ A * (((1 : EReal) / 2) * sumRangeR (3 ^ n / 2 + 1 - 3 ^ m) (fun i => f (3 ^ m + i))) ≤
        (ofNat (6 * A + 1)) ^ A := by
      have htail1 : sumRangeR (3 ^ n / 2 + 1 - 3 ^ m) (fun i => f (3 ^ m + i)) ≤ 1 / ofNat (3 ^ m - 1) := by
        refine le_trans (sumRangeR_le fun i _ => ?_) (sumRangeR_inv_sq_tail_ssf h3m_ge2 _)
        dsimp only [f]
        simp only [show 3 ^ m + i ≠ 0 by omega, ↓reduceIte]
        exact div_le_div_of_nonneg_right (syrFourier_normSq_le_one n (3 ^ m + i)) (mul_nonneg (ofNat_nonneg _) (ofNat_nonneg _))
      have hhalf_tail : ((1 : EReal) / 2) * sumRangeR (3 ^ n / 2 + 1 - 3 ^ m) (fun i => f (3 ^ m + i)) ≤ 1 / ofNat (3 ^ m) := by
        refine le_trans (mul_le_mul_of_nonneg_left htail1 half_nonneg_spf) ?_
        have h2p : (0 : EReal) < 2 := ofNat_pos (by decide : 0 < 2)
        have hp1 : (0 : EReal) < ofNat (3 ^ m - 1) := ofNat_pos (by omega)
        have hp2 : (0 : EReal) < ofNat (3 ^ m) := ofNat_pos (by omega)
        have hden : ofNat (3 ^ m) ≤ 2 * ofNat (3 ^ m - 1) := by
          have h2e : (2 : EReal) = ofNat 2 := rfl; rw [h2e, ← ofNat_mul]; exact ofNat_le_iff.mpr (by omega)
        have hm := mul_le_mul_of_nonneg_right hden (mul_nonneg (mul_nonneg (le_of_lt (inv_pos h2p)) (le_of_lt (inv_pos hp1))) (le_of_lt (inv_pos hp2)))
        have hc1 := mul_inv_cancel (ne_of_lt h2p).symm
        have hc2 := mul_inv_cancel (ne_of_lt hp1).symm
        have hc3 := mul_inv_cancel (ne_of_lt hp2).symm
        simp only [div_eq_mul_inv]; grind
      refine le_trans (mul_le_mul_of_nonneg_left hhalf_tail (pow_nonneg_spf (ofNat_nonneg n) A)) ?_
      have hpoly := poly_le_const_mul_pow3_half A hn2
      have hp3m : (0 : EReal) < ofNat (3 ^ m) := ofNat_pos (by omega)
      have hm := mul_le_mul_of_nonneg_right hpoly (le_of_lt (inv_pos hp3m))
      have hc := mul_inv_cancel (ne_of_lt hp3m).symm
      rw [div_eq_mul_inv]; grind
    have hmain := mul_le_mul_of_nonneg_left (by rw [hsplit] at hsob'; exact hsob') (pow_nonneg_spf (ofNat_nonneg n) A)
    have hsum := EReal.add_le_add hlo hhi
    dsimp only [C]; grind

/-- **HEADLINE THEOREM 5 — SUPER-POLYNOMIAL `O(n^{-A})` INTERVAL & STAR DISCREPANCY OF `syrProb n`
    FOR EVERY `A : Nat` (`syrProb_interval_discrepancy_superpoly`)**:
    For EVERY `A : Nat`, there exists `C > 0` such that for EVERY `n ≥ 1` and EVERY interval `[a, b) ⊆ [0, 3^n)`:
      `(ofNat n) ^ A * ((sumRangeR b (syrProb n) - sumRangeR a (syrProb n)) - ofNat (b - a) / ofNat (3 ^ n)).abs ≤ C`! -/
theorem syrProb_interval_discrepancy_superpoly (A : Nat) :
    ∃ C : EReal, 0 < C ∧ ∀ n : Nat, 1 ≤ n → ∀ a b : Nat, a ≤ b → b ≤ 3 ^ n →
      (ofNat n) ^ A * ((sumRangeR b (syrProb n) - sumRangeR a (syrProb n)) - ofNat (b - a) / ofNat (3 ^ n)).abs ≤ C := by
  obtain ⟨C3, hC3_pos, hL2⟩ := syrProb_l2_discrepancy_superpoly (3 * A)
  let C : EReal := ofNat 64 * C3 + 1
  have hC_ge1 : (1 : EReal) ≤ C := by
    have hnn : 0 ≤ ofNat 64 * C3 := mul_nonneg (ofNat_nonneg 64) (le_of_lt hC3_pos)
    dsimp only [C]; grind
  refine ⟨C, lt_of_lt_of_le zero_lt_one hC_ge1, fun n hn a b hab hb => ?_⟩
  have hM2 : 2 ≤ 3 ^ n := by have := Nat.pow_le_pow_right (by decide : 1 ≤ 3) hn; omega
  let Δ := ((sumRangeR b (syrProb n) - sumRangeR a (syrProb n)) - ofNat (b - a) / ofNat (3 ^ n)).abs
  have h3 := interval_discrepancy_pow3_le_l2 hM2 (fun i _ => syrProb_nonneg n i) (syrProb_sum_one n) hab hb
  have hcubed : ((ofNat n) ^ A * Δ) ^ 3 ≤ C ^ 3 := by
    rw [mul_pow_spf, ← pow_mul_spf, Nat.mul_comm A 3]
    have hm1 := mul_le_mul_of_nonneg_left h3 (pow_nonneg_spf (ofNat_nonneg n) (3 * A))
    have hm2 := mul_le_mul_of_nonneg_left (hL2 n hn) (ofNat_nonneg 64)
    have h64e : (64 : EReal) = ofNat 64 := rfl
    have hleC : (ofNat n) ^ (3 * A) * Δ ^ 3 ≤ C := by rw [h64e] at hm1; dsimp only [C]; grind
    have hC_le_C3 : C ≤ C ^ 3 := by
      change C ≤ ((1 * C) * C) * C
      rw [EReal.one_mul]
      have hC2 : C ≤ C * C := by
        have hm := mul_le_mul_of_nonneg_left hC_ge1 (le_trans (le_of_lt zero_lt_one) hC_ge1)
        rwa [EReal.mul_one] at hm
      have hC3' : C * C ≤ (C * C) * C := by
        have hm := mul_le_mul_of_nonneg_left hC_ge1 (sq_nonneg C)
        rwa [EReal.mul_one] at hm
      exact le_trans hC2 hC3'
    exact le_trans hleC hC_le_C3
  -- Extract `(ofNat n)^A * Δ ≤ C` by strict monotonicity of `x ↦ x^3` on `x ≥ 0`!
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

private theorem sumRangeC_re_ssf (N : Nat) (f : Nat → EComplex) :
    (sumRangeC N f).re = sumRangeR N (fun k => (f k).re) := by
  induction N with
  | zero => rfl
  | succ k ih => simp only [sumRangeC_succ, sumRangeR_succ]; change (sumRangeC k f).re + (f k).re = _; rw [ih]

private theorem sumRangeC_im_ssf (N : Nat) (f : Nat → EComplex) :
    (sumRangeC N f).im = sumRangeR N (fun k => (f k).im) := by
  induction N with
  | zero => rfl
  | succ k ih => simp only [sumRangeC_succ, sumRangeR_succ]; change (sumRangeC k f).im + (f k).im = _; rw [ih]

/-- **HEADLINE THEOREM 6 — SUPER-POLYNOMIAL `O((n - v3 ξ)^{-A})` DETERMINISTIC WEYL EXPONENTIAL-SUM DECAY
    ALONG ACTUAL SYRACUSE ORBITS (`det_syrIter_weyl_superpoly_unconditional`)**:
    For EVERY `A : Nat`, there exists `C > 0` such that for EVERY `ξ ≥ 1` and EVERY `n > v3 ξ`,
    there exists `N0 ≥ 1` such that for ALL `N ≥ N0`:
      `(ofNat (n - v3 ξ)) ^ A * normSq (scale (1 / ofNat N) (sumRangeC N (fun k => eChar (3 ^ n) (ξ * iter S n (2 * k + 1))))) ≤ C`! -/
theorem det_syrIter_weyl_superpoly_unconditional (A : Nat) :
    ∃ C : EReal, 0 < C ∧ ∀ ξ : Nat, 1 ≤ ξ → ∀ n : Nat, v3 ξ < n →
      ∃ N0 : Nat, 1 ≤ N0 ∧ ∀ N : Nat, N0 ≤ N →
        (ofNat (n - v3 ξ)) ^ A *
          normSq (scale (1 / ofNat N) (sumRangeC N (fun k => eChar (3 ^ n) (ξ * iter S n (2 * k + 1))))) ≤ C := by
  obtain ⟨C0, hC0_pos, harch⟩ := syrFourier_archimedean_superpoly_decay A
  refine ⟨ofNat 2 * C0 + ofNat 4, by
      have h1 := mul_pos (ofNat_pos (by decide : 0 < 2)) hC0_pos
      have h2 := ofNat_pos (by decide : 0 < 4)
      grind, fun ξ hξ n hn => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hm_pos : (0 : EReal) < (ofNat (n - v3 ξ)) ^ A := pow_pos_spf (ofNat_pos (by omega)) A
  let δ : EReal := inv (1 + (ofNat (n - v3 ξ)) ^ A)
  have hδ_pos : 0 < δ := inv_pos (by grind : (0 : EReal) < 1 + (ofNat (n - v3 ξ)) ^ A)
  have hδ_le1 : δ ≤ 1 := by
    dsimp only [δ]
    have h1 := inv_le_inv zero_lt_one (by grind : (1 : EReal) ≤ 1 + (ofNat (n - v3 ξ)) ^ A)
    have hi1 : inv (1 : EReal) = 1 := by have := mul_inv_cancel (ne_of_lt zero_lt_one).symm; rwa [EReal.one_mul] at this
    rwa [hi1] at h1
  have hδ2_bd : (ofNat (n - v3 ξ)) ^ A * (δ * δ) ≤ 1 := by
    have hδ_m : (ofNat (n - v3 ξ)) ^ A * δ ≤ 1 := by
      have h1 : (ofNat (n - v3 ξ)) ^ A ≤ 1 + (ofNat (n - v3 ξ)) ^ A := by grind
      have hm := mul_le_mul_of_nonneg_right h1 (le_of_lt hδ_pos)
      rwa [mul_inv_cancel (ne_of_lt (by grind : (0 : EReal) < 1 + (ofNat (n - v3 ξ)) ^ A)).symm] at hm
    have h2 := mul_le_mul hδ_m hδ_le1 (le_of_lt hδ_pos) (le_of_lt zero_lt_one)
    rw [EReal.mul_one] at h2; grind
  let fre : Nat → EReal := fun r => (eChar (3 ^ n) (ξ * r)).re
  let fim : Nat → EReal := fun r => (eChar (3 ^ n) (ξ * r)).im
  obtain ⟨N1, hN1, hre_ces⟩ := det_syrIter_cesaro_eq_syrProb hn1 fre hδ_pos
  obtain ⟨N2, hN2, him_ces⟩ := det_syrIter_cesaro_eq_syrProb hn1 fim hδ_pos
  refine ⟨max N1 N2, by omega, fun N hN => ?_⟩
  have hreN := hre_ces N (by omega)
  have himN := him_ces N (by omega)
  let W := scale (1 / ofNat N) (sumRangeC N (fun k => eChar (3 ^ n) (ξ * iter S n (2 * k + 1))))
  let F := syrFourier n ξ
  have hW_re : W.re = (1 / ofNat N) * sumRangeR N (fun k => fre (iter S n (2 * k + 1) % 3 ^ n)) := by
    dsimp only [W, fre]
    change (1 / ofNat N) * (sumRangeC N (fun k => eChar (3 ^ n) (ξ * iter S n (2 * k + 1)))).re = _
    rw [sumRangeC_re_ssf]; congr 1
    apply sumRangeR_congr; intro k _
    have hmod : eChar (3 ^ n) (ξ * iter S n (2 * k + 1)) = eChar (3 ^ n) (ξ * (iter S n (2 * k + 1) % 3 ^ n)) := by
      rw [← eChar_mod (pow3_pos_spf n) (ξ * iter S n (2 * k + 1)),
          ← eChar_mod (pow3_pos_spf n) (ξ * (iter S n (2 * k + 1) % 3 ^ n)), Nat.mul_mod_mod]
    rw [hmod]
  have hW_im : W.im = (1 / ofNat N) * sumRangeR N (fun k => fim (iter S n (2 * k + 1) % 3 ^ n)) := by
    dsimp only [W, fim]
    change (1 / ofNat N) * (sumRangeC N (fun k => eChar (3 ^ n) (ξ * iter S n (2 * k + 1)))).im = _
    rw [sumRangeC_im_ssf]; congr 1
    apply sumRangeR_congr; intro k _
    have hmod : eChar (3 ^ n) (ξ * iter S n (2 * k + 1)) = eChar (3 ^ n) (ξ * (iter S n (2 * k + 1) % 3 ^ n)) := by
      rw [← eChar_mod (pow3_pos_spf n) (ξ * iter S n (2 * k + 1)),
          ← eChar_mod (pow3_pos_spf n) (ξ * (iter S n (2 * k + 1) % 3 ^ n)), Nat.mul_mod_mod]
    rw [hmod]
  have hF_re : F.re = sumRangeR (3 ^ n) (fun r => syrProb n r * fre r) := by
    dsimp only [F, syrFourier, dft, fre]; rw [sumRangeC_re_ssf]; apply sumRangeR_congr; intro r _; rfl
  have hF_im : F.im = sumRangeR (3 ^ n) (fun r => syrProb n r * fim r) := by
    dsimp only [F, syrFourier, dft, fim]; rw [sumRangeC_im_ssf]; apply sumRangeR_congr; intro r _; rfl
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
  have hm := mul_le_mul_of_nonneg_left hns_le (le_of_lt hm_pos)
  have hF_bd := harch ξ hξ n hn
  have h2F := mul_le_mul_of_nonneg_left hF_bd (ofNat_nonneg 2)
  have h4δ := mul_le_mul_of_nonneg_left hδ2_bd (ofNat_nonneg 4)
  rw [EReal.mul_one] at h4δ
  grind

/-- **HEADLINE THEOREM 7 — SUPER-POLYNOMIAL `O(n^{-A})` DETERMINISTIC INTERVAL EQUIDISTRIBUTION
    ALONG ACTUAL SYRACUSE ORBITS (`det_syrIter_interval_superpoly_unconditional`)**:
    For EVERY `A : Nat`, there exists `C > 0` such that for EVERY `n ≥ 1` and EVERY interval
    `[a, b) ⊆ [0, 3^n)`, there exists `N0 ≥ 1` such that for ALL `N ≥ N0`:
      `(ofNat n) ^ A * ((ofNat (detSyrIntervalCount n N a b) / ofNat N) - ofNat (b - a) / ofNat (3 ^ n)).abs ≤ C`! -/
theorem det_syrIter_interval_superpoly_unconditional (A : Nat) :
    ∃ C : EReal, 0 < C ∧ ∀ n : Nat, 1 ≤ n → ∀ a b : Nat, a ≤ b → b ≤ 3 ^ n →
      ∃ N0 : Nat, 1 ≤ N0 ∧ ∀ N : Nat, N0 ≤ N →
        (ofNat n) ^ A *
          ((ofNat (detSyrIntervalCount n N a b) / ofNat N) - ofNat (b - a) / ofNat (3 ^ n)).abs ≤ C := by
  obtain ⟨C0, hC0_pos, hI⟩ := syrProb_interval_discrepancy_superpoly A
  refine ⟨C0 + 1, by have := hC0_pos; grind, fun n hn a b hab hb => ?_⟩
  have hnA_pos : (0 : EReal) < (ofNat n) ^ A := pow_pos_spf (ofNat_pos hn) A
  let ε : EReal := inv ((ofNat n) ^ A)
  have hε_pos : 0 < ε := inv_pos hnA_pos
  let f : Nat → EReal := fun r => if a ≤ r ∧ r < b then 1 else 0
  obtain ⟨N0, hN0, hces⟩ := det_syrIter_cesaro_eq_syrProb hn f hε_pos
  refine ⟨N0, hN0, fun N hN => ?_⟩
  have hcesN := hces N hN
  have hcnt_eq : (1 / ofNat N) * sumRangeR N (fun k => f (iter S n (2 * k + 1) % 3 ^ n)) =
      ofNat (detSyrIntervalCount n N a b) / ofNat N := by
    unfold detSyrIntervalCount
    have hof : ∀ M (g : Nat → Nat), ofNat (sumRange M g) = sumRangeR M (fun k => ofNat (g k)) := fun M g => by
      induction M with
      | zero => rfl
      | succ k ih => simp only [sumRange, sumRangeR_succ, ofNat_add, ih]
    rw [hof]
    have hcongr : sumRangeR N (fun k => f (iter S n (2 * k + 1) % 3 ^ n)) =
        sumRangeR N (fun k => ofNat (if a ≤ iter S n (2 * k + 1) % 3 ^ n ∧ iter S n (2 * k + 1) % 3 ^ n < b then 1 else 0)) :=
      sumRangeR_congr fun k _ => by
        dsimp only [f]
        by_cases h : a ≤ iter S n (2 * k + 1) % 3 ^ n ∧ iter S n (2 * k + 1) % 3 ^ n < b
        · simp only [h, and_self, ↓reduceIte, ofNat_one]
        · simp only [h, ↓reduceIte, ofNat_zero]
    rw [hcongr]; simp only [div_eq_mul_inv]; grind
  have hint_eq : sumRangeR (3 ^ n) (fun r => syrProb n r * f r) =
      sumRangeR b (syrProb n) - sumRangeR a (syrProb n) := by
    have hsp1 : 3 ^ n = b + (3 ^ n - b) := by omega
    have hsp2 : b = a + (b - a) := by omega
    conv => lhs; arg 1; rw [hsp1]
    rw [sumRangeR_append_spf]
    have hhi0 : sumRangeR (3 ^ n - b) (fun i => syrProb n (b + i) * f (b + i)) = 0 := by
      have hz : ∀ i, i < 3 ^ n - b → syrProb n (b + i) * f (b + i) = 0 := fun i _ => by
        dsimp only [f]; have hno : ¬ (a ≤ b + i ∧ b + i < b) := by omega
        simp only [hno, ↓reduceIte, EReal.mul_zero]
      rw [sumRangeR_congr hz, sumRangeR_zero_fn]
    rw [hhi0, EReal.add_zero]
    conv => lhs; arg 1; rw [hsp2]
    rw [sumRangeR_append_spf]
    have hlo0 : sumRangeR a (fun r => syrProb n r * f r) = 0 := by
      have hz : ∀ r, r < a → syrProb n r * f r = 0 := fun r hr => by
        dsimp only [f]; have hno : ¬ (a ≤ r ∧ r < b) := by omega
        simp only [hno, ↓reduceIte, EReal.mul_zero]
      rw [sumRangeR_congr hz, sumRangeR_zero_fn]
    rw [hlo0, EReal.zero_add]
    have hmid : sumRangeR (b - a) (fun i => syrProb n (a + i) * f (a + i)) =
        sumRangeR (b - a) (fun i => syrProb n (a + i)) :=
      sumRangeR_congr fun i hi => by
        dsimp only [f]; have hy : a ≤ a + i ∧ a + i < b := by omega
        simp only [hy, and_self, ↓reduceIte, EReal.mul_one]
    rw [hmid]
    have hsum_b : sumRangeR b (syrProb n) = sumRangeR a (syrProb n) + sumRangeR (b - a) (fun i => syrProb n (a + i)) := by
      conv => lhs; arg 1; rw [hsp2]
      exact sumRangeR_append_spf _ _ _
    grind
  rw [hcnt_eq, hint_eq] at hcesN
  have htri : (ofNat (detSyrIntervalCount n N a b) / ofNat N - ofNat (b - a) / ofNat (3 ^ n)).abs ≤
      (ofNat (detSyrIntervalCount n N a b) / ofNat N - (sumRangeR b (syrProb n) - sumRangeR a (syrProb n))).abs +
      ((sumRangeR b (syrProb n) - sumRangeR a (syrProb n)) - ofNat (b - a) / ofNat (3 ^ n)).abs := by
    have hre : ofNat (detSyrIntervalCount n N a b) / ofNat N - ofNat (b - a) / ofNat (3 ^ n) =
        (ofNat (detSyrIntervalCount n N a b) / ofNat N - (sumRangeR b (syrProb n) - sumRangeR a (syrProb n))) +
        ((sumRangeR b (syrProb n) - sumRangeR a (syrProb n)) - ofNat (b - a) / ofNat (3 ^ n)) := by grind
    rw [hre]; exact abs_add_le _ _
  have hm := mul_le_mul_of_nonneg_left htri (le_of_lt hnA_pos)
  have h1 : (ofNat n) ^ A * (ofNat (detSyrIntervalCount n N a b) / ofNat N - (sumRangeR b (syrProb n) - sumRangeR a (syrProb n))).abs ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left (le_of_lt hcesN) (le_of_lt hnA_pos)
    dsimp only [ε] at h
    rwa [mul_inv_cancel (ne_of_lt hnA_pos).symm] at h
  have h2 := hI n hn a b hab hb
  grind

end SuperpolySyracuseFourier
end CollatzMoonshot
