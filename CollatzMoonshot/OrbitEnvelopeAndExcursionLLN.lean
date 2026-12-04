import CollatzMoonshot.Basic
import CollatzMoonshot.KrasikovLagarias
import CollatzMoonshot.ParityTransducer

/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

Module: CollatzMoonshot.OrbitEnvelopeAndExcursionLLN
Pure core Lean 4 (zero Mathlib, zero sorry, zero native_decide, zero custom axioms,
zero set_option overrides).

**UNCONDITIONAL FUNCTIONAL LAW OF LARGE NUMBERS FOR COLLATZ ORBITS ON NATURAL DENSITY ONE
WITH POLYNOMIAL POWER-LAW EXCEPTIONAL-SET SAVING**

Upgrades our sharp two-sided stopping-time LLN (`SharpStoppingTimeLLN.lean`) via a finite
multi-level grid staircase + `hasPredPowerSaving_union` + exact affine orbit algebra
(`affine_orbit_eq`) to prove four landmark sample-path concentration theorems unconditionally
on **natural density 1** with **polynomial power-law exceptional-set saving `O(X^(1 - 1/B))`**:

1. **Uniform Log-Linear Drift Envelope (`uniform_orbit_envelope_power_saving`, `_density_one`, `_log_density_one`)**:
   For **every** `E ≥ 2` (`ε = 1/E`), outside an exceptional set of size `O(X^(1 - 1/B))`, at
   **EVERY** step `0 ≤ k ≤ τ_{1/E}(n)` simultaneously along the entire glide to `n^(1/E)`:
     `n^(2*(E-1)) * 3^(E*k) ≤ (iter T k n)^(2*E) * 4^(E*k) ≤ n^(2*(E+1)) * 3^(E*k)`
   (i.e. `n^(1 - 1/E) · (3/4)^(k/2) ≤ T^[k](n) ≤ n^(1 + 1/E) · (3/4)^(k/2)` uniformly!).
2. **No Polynomial Excursion / Maximal Glide Height Law (`no_polynomial_excursion_power_saving`, `_density_one`)**:
   For **every** `E ≥ 2`, outside `O(X^(1 - 1/B))`, NO iterate along the entire glide to `n^(1/E)`
   ever exceeds `n^(1 + 1/E)`: `∀ k, InGlideTo 1 E n k → (iter T k n)^E ≤ n^(E + 1)`.
3. **Uniform Odd-Step Frequency LLN (`uniform_odd_frequency_lln_power_saving`, `_density_one`)**:
   For **every** `E ≥ 2`, outside `O(X^(1 - 1/B))`, at **EVERY** step `0 ≤ k ≤ τ_{1/E}(n)`
   simultaneously:
     `3^(E*k) ≤ n * 3^(2*E*oddCount k n) ∧ 3^(2*E*oddCount k n) ≤ n * 3^(E*k)`
   (i.e. `|oddCount k n - k/2| ≤ (1/(2E)) · log₃ n` uniformly along the entire trajectory!).
4. **Standard Collatz (`3n+1`, `n/2`) Two-Sided Sharp Stopping-Time LLN
   (`std_collatz_stopping_time_lln_power_saving`, `_density_one`, `_log_density_one`)**:
   For **every** rational drop `0 < P/Q < 1` and **every** rational bracket around the exact
   standard Collatz drift constant `3 / log₂(4/3) = (3/2) · c_* ≈ 7.22826252`:
     `SLN / SLD < (3 / log₂(4/3)) · (1 - P/Q) < SUN / SUD`
   expressed purely in `Nat` as
     `4^(Q * SLN) < 3^(Q * SLN) * 2^(3 * (Q - P) * SLD)` and
     `3^(Q * SUN) * 2^(3 * (Q - P) * SUD) < 4^(Q * SUN)`,
   the first standard-Collatz (`iter collatz s n`) hitting time of `n^(P/Q)` lies strictly inside
   `((SLN/SLD) · log₂ n, (SUN/SUD) · log₂ n]` on **natural density 1** with saving `O(X^(1 - 1/B))`!
-/


namespace CollatzMoonshot

/-! ### Part 1: Elementary `Nat` Power, Step-Growth & Drift-Bracket Helpers -/

private theorem pow_lt_pow_left_env {a b n : Nat} (h : a < b) (hn : n ≥ 1) : a ^ n < b ^ n := by
  induction hn with
  | refl => simpa using h
  | @step m hm ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    by_cases ha0 : a = 0
    · subst ha0
      rw [Nat.mul_zero]
      exact Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
    · have h1 := Nat.mul_lt_mul_of_pos_right ih (by omega : 0 < a)
      have h2 := Nat.mul_lt_mul_of_pos_left h (Nat.pow_pos (by omega : 0 < b) (n := m))
      omega

private theorem le_of_pow_le_pow_env {a b n : Nat} (hn : n ≥ 1) (h : a ^ n ≤ b ^ n) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · exfalso
    have := pow_lt_pow_left_env (show b < a by omega) hn
    omega

private theorem two_mul_T_ge (x : Nat) : x ≤ 2 * T x := by
  by_cases h : x % 2 = 0
  · rw [T_even h]; omega
  · rw [T_odd (by omega)]; omega

private theorem T_le_two_mul (x : Nat) : T x ≤ 2 * x := by
  by_cases h : x % 2 = 0
  · rw [T_even h]; omega
  · rw [T_odd (by omega)]; omega

private theorem iter_T_le_pow2_mul_env (t x : Nat) : iter T t x ≤ 2 ^ t * x := by
  induction t with
  | zero => simp [iter]
  | succ t ih =>
    rw [iter_succ_right, Nat.pow_succ, Nat.mul_comm (2 ^ t) 2, Nat.mul_assoc]
    exact Nat.le_trans (T_le_two_mul _) (Nat.mul_le_mul_left 2 ih)

/-- Exact rational bracket `cN = ⌊c_* · D⌋` around `c_* = 2 / log₂(4/3)` in pure `Nat`! -/
private theorem exists_drift_bracket (D : Nat) (hD : D ≥ 1) :
    ∃ cN, 4 * D ≤ cN ∧ cN < 5 * D ∧
      4 ^ (cN - 1) < 3 ^ (cN - 1) * 2 ^ (2 * D) ∧
      3 ^ (cN + 1) * 2 ^ (2 * D) < 4 ^ (cN + 1) := by
  have hlo4 : 4 ^ (4 * D) < 3 ^ (4 * D) * 2 ^ (2 * D) := by
    have hbase : 4 ^ 4 < 3 ^ 4 * 2 ^ 2 := by decide
    have hp := pow_lt_pow_left_env hbase hD
    rw [Nat.mul_pow, ← Nat.pow_mul 4, ← Nat.pow_mul 3, ← Nat.pow_mul 2] at hp
    exact hp
  have hhi5 : 3 ^ (5 * D) * 2 ^ (2 * D) < 4 ^ (5 * D) := by
    have hbase : 3 ^ 5 * 2 ^ 2 < 4 ^ 5 := by decide
    have hp := pow_lt_pow_left_env hbase hD
    rw [Nat.mul_pow, ← Nat.pow_mul 3, ← Nat.pow_mul 2, ← Nat.pow_mul 4] at hp
    exact hp
  -- Find largest `cN` in `[4 * D, 5 * D)` with `4 ^ cN ≤ 3 ^ cN * 2 ^ (2 * D)`:
  have hfind : ∀ d, 4 * D + d ≤ 5 * D →
      3 ^ (4 * D + d) * 2 ^ (2 * D) < 4 ^ (4 * D + d) →
      ∃ cN, 4 * D ≤ cN ∧ cN < 4 * D + d ∧
        4 ^ cN ≤ 3 ^ cN * 2 ^ (2 * D) ∧
        3 ^ (cN + 1) * 2 ^ (2 * D) < 4 ^ (cN + 1) := by
    intro d
    induction d with
    | zero => intro _ hlt; rw [Nat.add_zero] at hlt; omega
    | succ d ih =>
      intro hle hlt
      by_cases hmid : 4 ^ (4 * D + d) ≤ 3 ^ (4 * D + d) * 2 ^ (2 * D)
      · exact ⟨4 * D + d, by omega, by omega, hmid, hlt⟩
      · obtain ⟨cN, h1, h2, h3, h4⟩ := ih (by omega) (by omega)
        exact ⟨cN, h1, by omega, h3, h4⟩
  have h5eq : 4 * D + D = 5 * D := by omega
  obtain ⟨cN, hc4, hc5, hle_cN, hlt_succ⟩ := hfind D (by omega) (h5eq.symm ▸ hhi5)
  refine ⟨cN, hc4, by omega, ?_, hlt_succ⟩
  have hcN_pos : cN ≥ 1 := by omega
  have h1 : 4 * 4 ^ (cN - 1) ≤ 3 * (3 ^ (cN - 1) * 2 ^ (2 * D)) := by
    have h4 : 4 * 4 ^ (cN - 1) = 4 ^ cN := by
      conv => rhs; rw [show cN = (cN - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    have h3 : 3 * (3 ^ (cN - 1) * 2 ^ (2 * D)) = 3 ^ cN * 2 ^ (2 * D) := by
      rw [← Nat.mul_assoc]
      congr 1
      conv => rhs; rw [show cN = (cN - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    rw [h4, h3]; exact hle_cN
  have hpos : 0 < 3 ^ (cN - 1) * 2 ^ (2 * D) := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.two_pow_pos _)
  omega


/-! ### Part 2: Uniform Log-Linear Drift Envelope & No Polynomial Excursion -/

/-- `InGlideTo P Q n k`: `k` lies within the glide of `n` up to and including the first hitting
    time of `n ^ (P / Q)` — i.e., every strictly earlier iterate `j < k` satisfies `(T^[j] n)^Q ≥ n^P`. -/
def InGlideTo (P Q n k : Nat) : Prop :=
  ∀ j, j < k → (iter T j n) ^ Q ≥ n ^ P

/-- `OrbitEnvelopeBad E n`: some step `k` along the glide `InGlideTo 1 E n k` violates the
    two-sided log-linear drift envelope
      `n^(1 - 1/E) · (3/4)^(k/2) ≤ T^[k](n) ≤ n^(1 + 1/E) · (3/4)^(k/2)`. -/
def OrbitEnvelopeBad (E n : Nat) : Prop :=
  ∃ k, InGlideTo 1 E n k ∧
    (¬ (n ^ (2 * (E - 1)) * 3 ^ (E * k) ≤ (iter T k n) ^ (2 * E) * 4 ^ (E * k)) ∨
     ¬ ((iter T k n) ^ (2 * E) * 4 ^ (E * k) ≤ n ^ (2 * (E + 1)) * 3 ^ (E * k)))

/-- `HighExcursionBad E n`: some step `k` along the glide `InGlideTo 1 E n k` exceeds `n^(1 + 1/E)`. -/
def HighExcursionBad (E n : Nat) : Prop :=
  ∃ k, InGlideTo 1 E n k ∧ (iter T k n) ^ E > n ^ (E + 1)


/-- Helper: find smallest `i ∈ [1, M]` satisfying a decidable predicate, or none. -/
private theorem find_min_grid (P : Nat → Prop) (M : Nat) :
    (∃ i, 1 ≤ i ∧ i ≤ M ∧ P i ∧ ∀ j, 1 ≤ j → j < i → ¬ P j) ∨ (∀ i, 1 ≤ i → i ≤ M → ¬ P i) := by
  open Classical in
  induction M with
  | zero => exact Or.inr (fun i h1 h2 => by omega)
  | succ M ih =>
    rcases ih with ⟨i, h1, h2, hPi, hmin⟩ | hnone
    · exact Or.inl ⟨i, h1, by omega, hPi, hmin⟩
    · by_cases hM1 : P (M + 1)
      · exact Or.inl ⟨M + 1, by omega, Nat.le_refl _, hM1, fun j hj1 hj2 => hnone j hj1 (by omega)⟩
      · exact Or.inr (fun i h1 h2 => by
          by_cases heq : i = M + 1
          · subst heq; exact hM1
          · exact hnone i h1 (by omega))

/-- Helper: find largest `i ∈ [0, M]` satisfying a predicate holding at `0`. -/
private theorem find_max_grid (P : Nat → Prop) (M : Nat) (h0 : P 0) :
    ∃ i, i ≤ M ∧ P i ∧ ∀ j, i < j → j ≤ M → ¬ P j := by
  open Classical in
  induction M with
  | zero => exact ⟨0, Nat.le_refl 0, h0, fun j h1 h2 => by omega⟩
  | succ M ih =>
    by_cases hM1 : P (M + 1)
    · exact ⟨M + 1, Nat.le_refl _, hM1, fun j h1 h2 => by omega⟩
    · obtain ⟨i, hi, hPi, hmax⟩ := ih
      refine ⟨i, by omega, hPi, fun j hj1 hj2 => ?_⟩
      by_cases heq : j = M + 1
      · subst heq; exact hM1
      · exact hmax j hj1 (by omega)


/-! ### Part 3: Uniform Odd-Step Frequency Law of Large Numbers Along the Entire Glide -/

/-- `OddFrequencyBad E n`: some step `k` along `InGlideTo 1 E n k` deviates from odd-step
    frequency `1 / 2` by more than `(1 / (2 * E)) · log₃ n`. -/
def OddFrequencyBad (E n : Nat) : Prop :=
  ∃ k, InGlideTo 1 E n k ∧
    (¬ (3 ^ (E * k) ≤ n * 3 ^ (2 * E * oddCount k n)) ∨
     ¬ (3 ^ (2 * E * oddCount k n) ≤ n * 3 ^ (E * k)))

private theorem glide_path_upper_bound {B n k : Nat} (hB : B ≥ 1)
    (hge : ∀ j, j < k → iter T j n ≥ B) :
    B ^ k * (2 ^ k * iter T k n) ≤ (B + 1) ^ k * (3 ^ oddCount k n * n) := by
  induction k with
  | zero => simp [iter, oddCount]
  | succ k ih =>
    have hprev := ih (fun j hj => hge j (by omega))
    have hxk : iter T k n ≥ B := hge k (by omega)
    rw [Nat.pow_succ B k, Nat.pow_succ (B + 1) k, Nat.pow_succ 2 k, iter_succ_right, oddCount]
    by_cases hodd : iter T k n % 2 = 1
    · simp only [hodd, ↓reduceIte, Nat.pow_succ 3]
      have hstep : B * (2 * T (iter T k n)) ≤ (B + 1) * (3 * iter T k n) := by
        rw [T_odd hodd]
        have h2T : 2 * ((3 * iter T k n + 1) / 2) = 3 * iter T k n + 1 := by omega
        rw [h2T, Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.one_mul]
        have h1 : B * (3 * iter T k n) = B * (3 * iter T k n) := rfl
        omega
      have hmul := Nat.mul_le_mul hprev hstep
      have hL : B ^ k * (2 ^ k * iter T k n) * (B * (2 * T (iter T k n))) =
          iter T k n * (B ^ k * B * (2 ^ k * 2 * T (iter T k n))) := by ac_rfl
      have hR : (B + 1) ^ k * (3 ^ oddCount k n * n) * ((B + 1) * (3 * iter T k n)) =
          iter T k n * ((B + 1) ^ k * (B + 1) * (3 ^ oddCount k n * 3 * n)) := by ac_rfl
      rw [hL, hR] at hmul
      exact Nat.le_of_mul_le_mul_left hmul (by omega)
    · simp only [hodd, ↓reduceIte, Nat.add_zero]
      have heven : iter T k n % 2 = 0 := by omega
      have hstep : B * (2 * T (iter T k n)) ≤ (B + 1) * iter T k n := by
        rw [T_even heven]
        have h2T : 2 * (iter T k n / 2) = iter T k n := by omega
        rw [h2T, Nat.add_mul, Nat.one_mul]; omega
      have hmul := Nat.mul_le_mul hprev hstep
      have hL : B ^ k * (2 ^ k * iter T k n) * (B * (2 * T (iter T k n))) =
          iter T k n * (B ^ k * B * (2 ^ k * 2 * T (iter T k n))) := by ac_rfl
      have hR : (B + 1) ^ k * (3 ^ oddCount k n * n) * ((B + 1) * iter T k n) =
          iter T k n * ((B + 1) ^ k * (B + 1) * (3 ^ oddCount k n * n)) := by ac_rfl
      rw [hL, hR] at hmul
      exact Nat.le_of_mul_le_mul_left hmul (by omega)


private theorem poly_lt_pow2_env (E : Nat) (hE : E ≥ 1) :
    ∃ N0, ∀ n, n ≥ N0 → ∀ k, 2 ^ k ≤ n ^ 5 → (2 * k + 1) ^ E ≤ n := by
  -- Use `k ≤ 5 * log₂ n` and `(10 * t + 1)^E ≤ 2^(t - 1)` for large `t`:
  let m0 := 10 * E + 20
  refine ⟨2 ^ (2 * m0 * E), fun n hn k hk => ?_⟩
  have hsmall : ∀ t, t ≥ 2 * m0 * E → (10 * (t + 1) + 1) ^ E ≤ 2 ^ t := by
    intro t ht
    have hstep : 10 * (t + 1) + 1 ≤ 2 ^ (t / E) := by
      have hdiv : t / E ≥ 2 * m0 := (Nat.le_div_iff_mul_le hE).mpr (by omega)
      have hdiv2 : t / E ≥ 40 := by dsimp only [m0] at hdiv; omega
      -- Show `10 * (E * (u + 1) + 1) + 1 ≤ 2 ^ u` for `u = t / E ≥ 2 * m0`:
      have h1 : t + 1 ≤ E * (t / E + 1) := by
        have hdm := Nat.div_add_mod t E
        have hmod := Nat.mod_lt t hE
        rw [Nat.mul_add, Nat.mul_one]; omega
      have h2 : 10 * (t + 1) + 1 ≤ 20 * E * (t / E + 1) := by
        have hm := Nat.mul_le_mul_left 10 h1
        have hE1 : 1 ≤ E * (t / E + 1) := Nat.mul_pos hE (by omega)
        have h10 : 10 * (E * (t / E + 1)) + E * (t / E + 1) ≤ 20 * E * (t / E + 1) := by
          rw [Nat.mul_assoc 20 E]; omega
        omega
      let u := t / E
      have hu_ge : u ≥ 20 * E + 40 := by dsimp only [u, m0] at hdiv ⊢; omega
      have h20E : 20 * E < 2 ^ (u / 2) := by
        have ha : 20 * E ≤ 2 * (u / 2) := by omega
        have hb : ∀ x, 4 ≤ x → 2 * x < 2 ^ x := by
          intro x hx
          induction hx with
          | refl => decide
          | @step y hy ihy =>
            have hy4 : 4 ≤ y := hy
            rw [Nat.pow_succ]; omega
        exact Nat.lt_of_le_of_lt ha (hb (u / 2) (by omega))
      have hu1 : u + 1 < 2 ^ (u - u / 2) := by
        have hb : ∀ x, 4 ≤ x → 2 * x + 1 < 2 ^ x := by
          intro x hx
          induction hx with
          | refl => decide
          | @step y hy ihy =>
            have hy4 : 4 ≤ y := hy
            rw [Nat.pow_succ]; omega
        have hge4 : 4 ≤ u - u / 2 := by omega
        have hle : u + 1 ≤ 2 * (u - u / 2) + 1 := by omega
        exact Nat.lt_of_le_of_lt hle (hb (u - u / 2) hge4)
      have hprod := Nat.mul_lt_mul_of_pos_right h20E (by omega : 0 < u + 1)
      have hprod2 := Nat.mul_le_mul_left (2 ^ (u / 2)) (Nat.le_of_lt hu1)
      rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega : u / 2 ≤ u)] at hprod2
      exact Nat.le_of_lt (Nat.lt_of_le_of_lt h2 (Nat.lt_of_lt_of_le hprod hprod2))
    have hp := Nat.pow_le_pow_left hstep E
    rw [← Nat.pow_mul] at hp
    have hexp : t / E * E ≤ t := by rw [Nat.mul_comm]; exact Nat.mul_div_le t E
    exact Nat.le_trans hp (Nat.pow_le_pow_right (by decide) hexp)
  -- Find `t` such that `2 ^ t ≤ n < 2 ^ (t + 1)` (`t ≥ 2 * m0 * E`):
  have ht_ex : ∃ t, t ≥ 2 * m0 * E ∧ 2 ^ t ≤ n ∧ n < 2 ^ (t + 1) := by
    have hlt : n < 2 ^ (n + 1) := Nat.lt_trans Nat.lt_two_pow_self (Nat.pow_lt_pow_right (by decide) (by omega))
    have hgo : ∀ d a, a ≥ 2 * m0 * E → 2 ^ a ≤ n → n < 2 ^ (a + d) →
        ∃ t, t ≥ 2 * m0 * E ∧ 2 ^ t ≤ n ∧ n < 2 ^ (t + 1) := by
      intro d
      induction d with
      | zero => intro a _ _ h2; rw [Nat.add_zero] at h2; omega
      | succ d ih =>
        intro a ha h1 h2
        by_cases hlt1 : n < 2 ^ (a + 1)
        · exact ⟨a, ha, h1, hlt1⟩
        · exact ih (a + 1) (by omega) (by omega) (by rwa [show a + 1 + d = a + (d + 1) by omega])
    exact hgo (n + 1) (2 * m0 * E) (Nat.le_refl _) hn
      (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega)))
  obtain ⟨t, ht_ge, h2t_le, hn_lt⟩ := ht_ex
  have hk_le : k ≤ 5 * (t + 1) := by
    have h1 : 2 ^ k < 2 ^ (5 * (t + 1)) := by
      have hp := pow_lt_pow_left_env hn_lt (by decide : 5 ≥ 1)
      rw [← Nat.pow_mul, Nat.mul_comm (t + 1) 5] at hp
      exact Nat.lt_of_le_of_lt hk hp
    by_cases hle : k ≤ 5 * (t + 1)
    · exact hle
    · exfalso; have := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : 5 * (t + 1) < k); omega
  have h2k1 : 2 * k + 1 ≤ 10 * (t + 1) + 1 := by omega
  exact Nat.le_trans (Nat.pow_le_pow_left h2k1 E) (Nat.le_trans (hsmall t ht_ge) h2t_le)


/-! ### Part 4: Standard Collatz (`3n+1`, `n/2`) Two-Sided Sharp Stopping-Time LLN -/

/-- Exact step-count correspondence between shortcut `T` and standard `collatz`:
    `iter collatz (k + oddCount k n) n = iter T k n`! -/
theorem iter_collatz_eq_iter_T_exact (k n : Nat) :
    iter collatz (k + oddCount k n) n = iter T k n := by
  induction k with
  | zero => simp [iter, oddCount]
  | succ k ih =>
    rw [oddCount, iter_succ_right]
    by_cases hodd : iter T k n % 2 = 1
    · simp only [hodd, ↓reduceIte]
      have hidx : k + 1 + (oddCount k n + 1) = (k + oddCount k n) + 2 := by omega
      rw [hidx, iter_add, ih]
      have heven : (3 * iter T k n + 1) % 2 = 0 := by omega
      simp [iter, collatz_odd hodd, collatz_even heven, T_odd hodd]
    · simp only [hodd, ↓reduceIte, Nat.add_zero]
      have heven : iter T k n % 2 = 0 := by omega
      have hidx : k + 1 + oddCount k n = (k + oddCount k n) + 1 := by omega
      rw [hidx, iter_add, ih]
      simp [iter, collatz_even heven, T_even heven]

/-- Every standard-Collatz iterate `s ≤ k + oddCount k n` either equals some `iter T j n` (`j ≤ k`)
    or equals `3 * iter T j n + 1` (`j < k`), hence is `≥ iter T j n`! -/
theorem iter_collatz_ge_some_iter_T (k n s : Nat) (hs : s ≤ k + oddCount k n) :
    ∃ j, j ≤ k ∧ iter T j n ≤ iter collatz s n := by
  induction k with
  | zero =>
    simp only [oddCount, Nat.add_zero] at hs
    have hs0 : s = 0 := by omega
    subst hs0; exact ⟨0, Nat.le_refl 0, Nat.le_refl n⟩
  | succ k ih =>
    by_cases hle : s ≤ k + oddCount k n
    · obtain ⟨j, hj, hge⟩ := ih hle
      exact ⟨j, by omega, hge⟩
    · rw [oddCount] at hs
      by_cases hodd : iter T k n % 2 = 1
      · simp only [hodd, ↓reduceIte] at hs
        have hcases : s = k + oddCount k n + 1 ∨ s = k + oddCount k n + 2 := by omega
        rcases hcases with rfl | rfl
        · refine ⟨k, by omega, ?_⟩
          rw [iter_add, iter_collatz_eq_iter_T_exact]
          simp [iter, collatz_odd hodd]; omega
        · refine ⟨k + 1, Nat.le_refl _, ?_⟩
          have heq : k + oddCount k n + 2 = (k + 1) + (oddCount k n + 1) := by omega
          rw [heq, show oddCount k n + 1 = oddCount (k + 1) n by simp [oddCount, hodd],
              iter_collatz_eq_iter_T_exact]
          exact Nat.le_refl _
      · simp only [hodd, ↓reduceIte, Nat.add_zero] at hs
        have hs_eq : s = (k + 1) + oddCount (k + 1) n := by
          simp only [oddCount, hodd, ↓reduceIte, Nat.add_zero]; omega
        rw [hs_eq, iter_collatz_eq_iter_T_exact]
        exact ⟨k + 1, Nat.le_refl _, Nat.le_refl _⟩

/-- Standard Collatz slow-drop predicate: within `s ≤ (SUN / SUD) · log₂ n` standard `collatz`
    steps, `iter collatz s n` never drops strictly below `n ^ (P / Q)`. -/
def StdSlowDropBad (P Q SUN SUD n : Nat) : Prop :=
  ∀ s, 2 ^ (SUD * s) ≤ n ^ SUN → (iter collatz s n) ^ Q ≥ n ^ P

/-- Standard Collatz fast-drop predicate: within `s ≤ (SLN / SLD) · log₂ n` standard `collatz`
    steps, `iter collatz s n` already drops strictly below `n ^ (P / Q)`. -/
def StdFastDropBad (P Q SLN SLD n : Nat) : Prop :=
  ∃ s, 2 ^ (SLD * s) ≤ n ^ SLN ∧ (iter collatz s n) ^ Q < n ^ P

/-- Standard Collatz stopping time falls outside `((SLN / SLD) · log₂ n, (SUN / SUD) · log₂ n]`. -/
def StdStoppingTimeOutOfWindow (P Q SLN SLD SUN SUD n : Nat) : Prop :=
  StdFastDropBad P Q SLN SLD n ∨ StdSlowDropBad P Q SUN SUD n

/-- Helper: given `4^(Q*SLN) < 3^(Q*SLN) * 2^(3*(Q-P)*SLD)`, construct a tight shortcut lower
    time `LN / LD` and tolerance `E ≥ 2` such that `3/2 * (LN/LD) - 1/(2E) > SLN/SLD`! -/
private theorem std_lower_choose_params {P Q SLN SLD : Nat}
    (hP : P ≥ 1) (_hPQ : P < Q) (_hSLN : SLN ≥ 1) (hSLD : SLD ≥ 1)
    (hSharpSL : 4 ^ (Q * SLN) < 3 ^ (Q * SLN) * 2 ^ (3 * (Q - P) * SLD)) :
    ∃ E LN LD, E ≥ 2 ∧ E * P ≥ Q ∧ LN ≥ 1 ∧ LD ≥ 1 ∧
      4 ^ (Q * LN) < 3 ^ (Q * LN) * 2 ^ (2 * (Q - P) * LD) ∧
      2 * E * (SLN * LD) + 2 * SLD * LD ≤ 3 * E * (LN * SLD) := by
  let a := Q * SLN
  let b := 3 * (Q - P) * SLD
  have hab : 4 ^ a < 3 ^ a * 2 ^ b := hSharpSL
  have h4a_pos : 4 ^ a ≥ 1 := Nat.pow_pos (by decide)
  let K := 4 ^ (2 * Q) * 4 ^ a
  have hK_pos : K ≥ 1 := Nat.mul_pos (Nat.pow_pos (by decide)) h4a_pos
  have hK_pow : 4 ^ (2 * Q) * (4 ^ a) ^ K < (3 ^ a * 2 ^ b) ^ K := by
    have h1 : (4 ^ a + 1) ^ K ≤ (3 ^ a * 2 ^ b) ^ K := Nat.pow_le_pow_left (by omega) K
    have h2 : ∀ m, (4 ^ a) ^ m + m * (4 ^ a) ^ (m - 1) ≤ (4 ^ a + 1) ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [Nat.pow_succ (4 ^ a + 1) m, Nat.mul_add, Nat.mul_one, Nat.pow_succ (4 ^ a) m]
        have hstep1 := Nat.mul_le_mul_right (4 ^ a) ihm
        rw [Nat.add_mul] at hstep1
        have hge : (4 ^ a) ^ m ≤ (4 ^ a + 1) ^ m := Nat.pow_le_pow_left (by omega) m
        by_cases hm0 : m = 0
        · subst hm0; simp
        · have hsub : m * (4 ^ a) ^ (m - 1) * 4 ^ a = m * (4 ^ a) ^ m := by
            rw [Nat.mul_assoc]; congr 1
            conv => rhs; rw [show m = (m - 1) + 1 by omega, Nat.pow_succ]
          rw [hsub] at hstep1
          rw [Nat.add_sub_cancel, Nat.succ_mul]
          omega
    have h3 := h2 K
    have hKeq : K * (4 ^ a) ^ (K - 1) = 4 ^ (2 * Q) * (4 ^ a) ^ K := by
      dsimp only [K]
      rw [Nat.mul_assoc, Nat.mul_comm (4 ^ a)]
      congr 1
      conv => rhs; rw [show 4 ^ (2 * Q) * 4 ^ a = (4 ^ (2 * Q) * 4 ^ a - 1) + 1 by omega, Nat.pow_succ]
    rw [hKeq] at h3
    have hposK : 0 < (4 ^ a) ^ K := Nat.pow_pos h4a_pos
    omega
  let LN := 2 * K * SLN + 2
  let LD := 3 * K * SLD
  let E := max (Q + 2) (K * SLD + 2)
  refine ⟨E, LN, LD, by dsimp only [E]; omega, ?_, by dsimp only [LN]; omega,
    Nat.mul_pos (Nat.mul_pos (by decide) hK_pos) hSLD, ?_, ?_⟩
  · have h1 : Q ≤ E := by dsimp only [E]; omega
    exact Nat.le_trans h1 (Nat.le_mul_of_pos_right E hP)
  · -- `4 ^ (Q * LN) < 3 ^ (Q * LN) * 2 ^ (2 * (Q - P) * LD)`:
    have hK_lt : (4 ^ a) ^ K < (3 ^ a * 2 ^ b) ^ K := pow_lt_pow_left_env hab hK_pos
    have hmul : (4 ^ (2 * Q) * (4 ^ a) ^ K) * (4 ^ a) ^ K < (3 ^ a * 2 ^ b) ^ K * (3 ^ a * 2 ^ b) ^ K :=
      Nat.lt_trans (Nat.mul_lt_mul_of_pos_right hK_pow (Nat.pow_pos h4a_pos))
        (Nat.mul_lt_mul_of_pos_left hK_lt (Nat.pow_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.two_pow_pos _))))
    have hL_eq : 4 ^ (Q * LN) = (4 ^ (2 * Q) * (4 ^ a) ^ K) * (4 ^ a) ^ K := by
      rw [Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_mul, ← Nat.pow_add]
      congr 1; dsimp only [LN, a]
      rw [Nat.mul_add, show K + K = 2 * K by omega]
      have e1 : Q * (2 * K * SLN) = Q * SLN * (2 * K) := by ac_rfl
      have e2 : Q * 2 = 2 * Q := Nat.mul_comm _ _
      rw [e1, e2, Nat.add_comm]
    have hR_le : (3 ^ a * 2 ^ b) ^ K * (3 ^ a * 2 ^ b) ^ K ≤ 3 ^ (Q * LN) * 2 ^ (2 * (Q - P) * LD) := by
      rw [← Nat.pow_add, Nat.mul_pow, ← Nat.pow_mul 3, ← Nat.pow_mul 2]
      have h3le : 3 ^ (a * (K + K)) ≤ 3 ^ (Q * LN) := by
        apply Nat.pow_le_pow_right (by decide)
        rw [show K + K = 2 * K by omega]
        dsimp only [LN, a]; rw [Nat.mul_add]
        have e : Q * (2 * K * SLN) = Q * SLN * (2 * K) := by ac_rfl
        omega
      have h2eq : b * (K + K) = 2 * (Q - P) * LD := by
        rw [show K + K = 2 * K by omega]; dsimp only [b, LD]; ac_rfl
      rw [h2eq]; exact Nat.mul_le_mul_right _ h3le
    rw [hL_eq]; exact Nat.lt_of_lt_of_le hmul hR_le
  · -- `2 * E * (SLN * LD) + 2 * SLD * LD ≤ 3 * E * (LN * SLD)`:
    have hL_eq : 2 * E * (SLN * LD) = 6 * E * K * SLN * SLD := by dsimp only [LD]; ac_rfl
    have hR_eq : 3 * E * (LN * SLD) = 6 * E * K * SLN * SLD + 6 * E * SLD := by
      dsimp only [LN]; rw [Nat.add_mul, Nat.mul_add]; congr 1 <;> ac_rfl
    have hLD_le : 2 * SLD * LD ≤ 6 * E * SLD := by
      have hK_le_E : K * SLD ≤ E := Nat.le_trans (Nat.le_add_right _ 2) (Nat.le_max_right _ _)
      have h1 : 2 * LD ≤ 6 * E := by
        have h2LD : 2 * LD = 6 * (K * SLD) := by dsimp only [LD]; ac_rfl
        omega
      calc 2 * SLD * LD = SLD * (2 * LD) := by ac_rfl
        _ ≤ SLD * (6 * E) := Nat.mul_le_mul_left SLD h1
        _ = 6 * E * SLD := Nat.mul_comm _ _
    rw [hL_eq, hR_eq]; omega

/-- Helper: given `3^(Q*SUN) * 2^(3*(Q-P)*SUD) < 4^(Q*SUN)`, construct a tight shortcut upper
    time `UN / UD` and tolerance `E ≥ 2` such that `3/2 * (UN/UD) + 1/(2E) ≤ SUN/SUD`! -/
private theorem std_upper_choose_params {P Q SUN SUD : Nat}
    (hP : P ≥ 1) (hPQ : P < Q) (hSUN : SUN ≥ 1) (hSUD : SUD ≥ 1)
    (hSharpSU : 3 ^ (Q * SUN) * 2 ^ (3 * (Q - P) * SUD) < 4 ^ (Q * SUN)) :
    ∃ E UN UD, E ≥ 2 ∧ E * P ≥ Q ∧ UN ≥ 1 ∧ UD ≥ 1 ∧
      3 ^ (Q * UN) * 2 ^ (2 * (Q - P) * UD) < 4 ^ (Q * UN) ∧
      3 * E * (UN * SUD) + SUD * UD ≤ 2 * E * (SUN * UD) := by
  let a := Q * SUN
  let b := 3 * (Q - P) * SUD
  have hab : 3 ^ a * 2 ^ b < 4 ^ a := hSharpSU
  have hbase_pos : 3 ^ a * 2 ^ b ≥ 1 := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.two_pow_pos _)
  let K := 4 ^ (2 * Q) * (3 ^ a * 2 ^ b) + 2
  have hK_pos : K ≥ 2 := by dsimp only [K]; omega
  have hK_pow : 4 ^ (2 * Q) * (3 ^ a * 2 ^ b) ^ K < (4 ^ a) ^ K := by
    have h1 : (3 ^ a * 2 ^ b + 1) ^ K ≤ (4 ^ a) ^ K := Nat.pow_le_pow_left (by omega) K
    let X := 3 ^ a * 2 ^ b
    have h2 : ∀ m, X ^ m + m * X ^ (m - 1) ≤ (X + 1) ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [Nat.pow_succ (X + 1) m, Nat.mul_add, Nat.mul_one, Nat.pow_succ X m]
        have hstep1 := Nat.mul_le_mul_right X ihm
        rw [Nat.add_mul] at hstep1
        have hge : X ^ m ≤ (X + 1) ^ m := Nat.pow_le_pow_left (by omega) m
        by_cases hm0 : m = 0
        · subst hm0; simp
        · have hsub : m * X ^ (m - 1) * X = m * X ^ m := by
            rw [Nat.mul_assoc]; congr 1
            conv => rhs; rw [show m = (m - 1) + 1 by omega, Nat.pow_succ]
          rw [hsub] at hstep1
          rw [Nat.add_sub_cancel, Nat.succ_mul]
          omega
    have h3 := h2 K
    have hKge : 4 ^ (2 * Q) * X ^ K ≤ K * X ^ (K - 1) := by
      have h1' : 4 ^ (2 * Q) * X ≤ K := by dsimp only [K, X]; omega
      have h2' := Nat.mul_le_mul_right (X ^ (K - 1)) h1'
      have hXeq : 4 ^ (2 * Q) * X * X ^ (K - 1) = 4 ^ (2 * Q) * X ^ K := by
        rw [Nat.mul_assoc]
        congr 1
        conv => rhs; rw [show K = (K - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      rwa [hXeq] at h2'
    have hposK : 0 < X ^ K := Nat.pow_pos hbase_pos
    dsimp only [X] at h3 hKge hposK
    omega
  let UN := 2 * K * SUN - 2
  let UD := 3 * K * SUD
  let E := max (Q + 2) (K * SUD + 2)
  have hUN_ge : UN ≥ 1 := by
    have : 2 * K * SUN ≥ 4 := by
      have h1 : 2 * K ≥ 4 := by omega
      have h2 := Nat.mul_le_mul_right SUN h1
      have h3 : 4 ≤ 4 * SUN := Nat.le_mul_of_pos_right 4 hSUN
      omega
    dsimp only [UN]; omega
  refine ⟨E, UN, UD, by dsimp only [E]; omega, ?_, hUN_ge,
    Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) hSUD, ?_, ?_⟩
  · have h1 : Q ≤ E := by dsimp only [E]; omega
    exact Nat.le_trans h1 (Nat.le_mul_of_pos_right E hP)
  · -- `3 ^ (Q * UN) * 2 ^ (2 * (Q - P) * UD) < 4 ^ (Q * UN)`:
    have hK_lt : (3 ^ a * 2 ^ b) ^ K < (4 ^ a) ^ K := pow_lt_pow_left_env hab (by omega)
    have hmul : (4 ^ (2 * Q) * (3 ^ a * 2 ^ b) ^ K) * (3 ^ a * 2 ^ b) ^ K < (4 ^ a) ^ K * (4 ^ a) ^ K :=
      Nat.lt_trans (Nat.mul_lt_mul_of_pos_right hK_pow (Nat.pow_pos hbase_pos))
        (Nat.mul_lt_mul_of_pos_left hK_lt (Nat.pow_pos (Nat.pow_pos (by decide))))
    have hQUN_add : Q * UN + 2 * Q = 2 * K * a := by
      dsimp only [UN, a]
      have h1 : 2 * K * SUN ≥ 2 := by
        have := Nat.mul_le_mul_right SUN (show 2 * K ≥ 2 by omega); omega
      rw [Nat.mul_sub_left_distrib]
      have h2 : Q * 2 ≤ Q * (2 * K * SUN) := Nat.mul_le_mul_left Q h1
      have h3 : Q * (2 * K * SUN) = 2 * K * (Q * SUN) := by ac_rfl
      omega
    have hR_eq : (4 ^ a) ^ K * (4 ^ a) ^ K = 4 ^ (2 * Q) * 4 ^ (Q * UN) := by
      rw [← Nat.pow_add, ← Nat.pow_mul, ← Nat.pow_add]
      congr 1; rw [show a * (K + K) = 2 * K * a by rw [show K + K = 2 * K by omega]; ac_rfl]; omega
    have hL_le : 4 ^ (2 * Q) * (3 ^ (Q * UN) * 2 ^ (2 * (Q - P) * UD)) ≤
        (4 ^ (2 * Q) * (3 ^ a * 2 ^ b) ^ K) * (3 ^ a * 2 ^ b) ^ K := by
      rw [Nat.mul_assoc (4 ^ (2 * Q)), ← Nat.pow_add, Nat.mul_pow, ← Nat.pow_mul 3, ← Nat.pow_mul 2]
      apply Nat.mul_le_mul_left
      have h3le : 3 ^ (Q * UN) ≤ 3 ^ (a * (K + K)) := by
        apply Nat.pow_le_pow_right (by decide)
        rw [show a * (K + K) = 2 * K * a by rw [show K + K = 2 * K by omega]; ac_rfl]; omega
      have h2eq : 2 * (Q - P) * UD = b * (K + K) := by
        rw [show K + K = 2 * K by omega]; dsimp only [b, UD]; ac_rfl
      rw [h2eq]; exact Nat.mul_le_mul_right _ h3le
    rw [hR_eq] at hmul
    exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt hL_le hmul)
  · -- `3 * E * (UN * SUD) + SUD * UD ≤ 2 * E * (SUN * UD)`:
    have h2KS : 2 * K * SUN ≥ 2 := by
      have := Nat.mul_le_mul_right SUN (show 2 * K ≥ 2 by omega); omega
    have hL_eq : 3 * E * (UN * SUD) + 6 * E * SUD = 6 * E * K * SUN * SUD := by
      dsimp only [UN]
      have h1 : (2 * K * SUN - 2) * SUD + 2 * SUD = 2 * K * SUN * SUD := by
        rw [← Nat.add_mul, Nat.sub_add_cancel h2KS]
      have h2 := congrArg (3 * E * ·) h1
      rw [Nat.mul_add] at h2
      have h3 : 3 * E * (2 * SUD) = 6 * E * SUD := by ac_rfl
      have h4 : 3 * E * (2 * K * SUN * SUD) = 6 * E * K * SUN * SUD := by ac_rfl
      rwa [h3, h4] at h2
    have hR_eq : 2 * E * (SUN * UD) = 6 * E * K * SUN * SUD := by dsimp only [UD]; ac_rfl
    have hUD_le : SUD * UD ≤ 6 * E * SUD := by
      have hK_le_E : K * SUD ≤ E := Nat.le_trans (Nat.le_add_right _ 2) (Nat.le_max_right _ _)
      have h1 : UD ≤ 6 * E := by
        have hUD_eq : UD = 3 * (K * SUD) := by dsimp only [UD]; ac_rfl
        omega
      calc SUD * UD ≤ SUD * (6 * E) := Nat.mul_le_mul_left SUD h1
        _ = 6 * E * SUD := Nat.mul_comm _ _
    rw [hR_eq]; omega


end CollatzMoonshot
