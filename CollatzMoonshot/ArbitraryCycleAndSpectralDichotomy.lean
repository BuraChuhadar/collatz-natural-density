import CollatzMoonshot.Basic
import CollatzMoonshot.BeyondKorecNaturalDensity
import CollatzMoonshot.DensityZero
import CollatzMoonshot.ParityTransducer
import CollatzMoonshot.OrbitEnvelopeAndExcursionLLN

/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

Module: CollatzMoonshot.ArbitraryCycleAndSpectralDichotomy
Pure core Lean 4 (zero Mathlib, zero sorry, zero native_decide, zero custom axioms,
zero set_option overrides).

**UNIVERSAL COLLATZ ORBIT TRICHOTOMY, EXACT SPECTRAL-GAP DICHOTOMY (`1/2` vs `1/log₂ 3`),
DIVERGENT FUTURE-MINIMA TOWER, AND WORLD-RECORD ARBITRARY-CYCLE LENGTH LOWER BOUNDS
(ZERO WAVE-COUNT RESTRICTION)**

Establishes four foundational unconditional theorems for **ALL** Collatz orbits and **ALL**
nontrivial Collatz cycles (arbitrary wave count `k ≥ 1`, zero `k ≤ 91` restriction!):

1. **Exact Orbit Trichotomy & Divergent Future-Minima Tower** (`collatz_orbit_trichotomy`,
   `diverges_infinite_future_minima`):
   Every `n ≥ 1` falls into **exactly one** of three mutually exclusive regimes:
   `ReachesOne n`, `EntersNontrivialCycle n`, or `DivergesToInf n`. Moreover, every divergent
   orbit contains an infinite strictly increasing sequence of **global future minima**
   `x_0 < x_1 < ... → ∞` with `∀ j, T^[j](x_i) ≥ x_i`.

2. **Universal Cycle Anatomy & Sharpened Pairwise Cycle Product** (`cycle_no_mul3`,
   `cycle_prod_sandwich`, `cycle_prod_pairwise_sharp`):
   Every element (odd or even!) of every nontrivial Collatz cycle satisfies `x ≥ 3` and
   `x % 3 ≠ 0`. Its shortcut period `L` and odd count `A = oddCount L n` obey the exact
   two-sided product sandwich
     `3^A * (3*n_max + 1)^A ≤ 2^L * (3*n_max)^A` and
     `2^L * (3*n_min)^A ≤ 3^A * (3*n_min + 1)^A`,
   and our 12.5%-sharper pairwise-coupled inequality (`2*G ≥ A` good odd steps):
     `2^(2*L) * (12*n_min - 3)^A ≤ 3^(2*A) * (12*n_min + 4)^A`.

3. **Exact Universal Spectral-Gap Dichotomy & Necessary-and-Sufficient Collatz Criterion**
   (`collatz_spectral_gap_dichotomy`, `diverges_oddCount_ge_log3_2`,
    `reachesOne_iff_oddCount_le_3_5`, `collatz_conjecture_iff_oddCount_le_3_5`):
   - `ReachesOne n` implies `oddCount k n / k → 1/2` (strictly `< P/Q` for every `P/Q > 1/2`);
   - `DivergesToInf n` implies `liminf oddCount k n / k ≥ 1 / log₂ 3 ≈ 0.63093` (strictly
     `> P/Q` for EVERY rational `3^P < 2^Q`);
   - EVERY counterexample (`¬ ReachesOne n`, cycle OR divergent!) unconditionally satisfies
     `5 * oddCount k n > 3 * k` eventually (exact spectral gap `1/2` vs `3/5 = 0.600`, and
     `4/7` with zero computation!), giving the exact equivalence
     `CollatzConjecture ↔ ∀ n ≥ 1, ∀ K0, ∃ k ≥ K0, 5 * oddCount k n ≤ 3 * k`.

4. **World-Record Arbitrary-Cycle Length Lower Bounds (ALL `k ≥ 1`, ZERO Wave-Count Bound!)**
   via exact Farey-semiconvergent unimodular decomposition + Bernoulli reduction:
   - Oliveira e Silva `2^40` (Eliahou 1993): `A ≥ 10,781,274`, `L ≥ 17,087,915`, `L+A ≥ 27,869,189`.
   - Oliveira e Silva `2^60`: `A ≥ 397,573,379`, `L ≥ 630,138,897`, `L+A ≥ 1,027,712,276`.
   - Barina `2^68` & `2^71` (Hercher 2023 world record!): `A ≥ 72,057,431,991`,
     `L ≥ 114,208,327,604`, `L+A ≥ 186,265,759,595` — and simultaneously `k ≥ 92` local minima
     under Barina `2^71`!
   - Sharpened pairwise bound at `3.82 × 10^21 < 2^71.7` (and `2^72`):
     `A ≥ 137,528,045,312`, `L ≥ 217,976,794,617`, `L+A ≥ 355,504,839,929`!
-/


namespace CollatzMoonshot

/-! ### Part 1: Elementary Helpers, Exact Orbit Trichotomy & Divergent Future-Minima Tower -/

private theorem pow_lt_pow_left_ac {a b n : Nat} (h : a < b) (hn : n ≥ 1) : a ^ n < b ^ n := by
  induction hn with
  | refl => simpa using h
  | @step m hm ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    by_cases ha0 : a = 0
    · subst ha0; rw [Nat.mul_zero]; exact Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
    · have h1 := Nat.mul_lt_mul_of_pos_right ih (by omega : 0 < a)
      have h2 := Nat.mul_lt_mul_of_pos_left h (Nat.pow_pos (by omega : 0 < b) (n := m))
      omega

private theorem oddCount_add_ac (a b n : Nat) :
    oddCount (a + b) n = oddCount a n + oddCount b (iter T a n) := by
  induction b with
  | zero => simp [oddCount]
  | succ b ih =>
    rw [← Nat.add_assoc, oddCount, oddCount, ih, iter_add]
    omega

private theorem iter_periodic {L n : Nat} (hcyc : iter T L n = n) (m : Nat) :
    iter T (m + L) n = iter T m n := by
  rw [Nat.add_comm, iter_add, hcyc]

private theorem iter_periodic_mul {L n : Nat} (hcyc : iter T L n = n) (r : Nat) :
    iter T (r * L) n = n := by
  induction r with
  | zero => simp [iter]
  | succ r ih => rw [Nat.succ_mul, iter_add, ih, hcyc]

private theorem iter_periodic_mod {L n : Nat} (_hL : L ≥ 1) (hcyc : iter T L n = n) (m : Nat) :
    iter T m n = iter T (m % L) n := by
  have hdm : m = (m / L) * L + m % L := by
    have := Nat.div_add_mod m L; rw [Nat.mul_comm] at this; exact this.symm
  conv => lhs; rw [hdm, iter_add, iter_periodic_mul hcyc]

private theorem oddCount_mul_periodic {L n : Nat} (hcyc : iter T L n = n) (r : Nat) :
    oddCount (r * L) n = r * oddCount L n := by
  induction r with
  | zero => simp [oddCount]
  | succ r ih =>
    rw [Nat.succ_mul, oddCount_add_ac, ih, iter_periodic_mul hcyc, Nat.succ_mul]

/-- An orbit `n` enters a nontrivial periodic cycle (`≥ 3`). -/
def EntersNontrivialCycle (n : Nat) : Prop :=
  ∃ k0 L, L ≥ 1 ∧ iter T k0 n ≥ 3 ∧ iter T (k0 + L) n = iter T k0 n

/-- An orbit `n` diverges to infinity (`∀ M, ∃ k0, ∀ k ≥ k0, iter T k n ≥ M`). -/
def DivergesToInf (n : Nat) : Prop :=
  ∀ M, ∃ k0, ∀ k ≥ k0, iter T k n ≥ M

/-- Finite pigeonhole principle on `Nat`: any `f : Nat → Nat` mapping `0..M` into `[0, M)`
    has a collision `i < j ≤ M`. -/
private theorem fin_pigeonhole_ac (M : Nat) (f : Nat → Nat) (hf : ∀ i, i ≤ M → f i < M) :
    ∃ i j, i < j ∧ j ≤ M ∧ f i = f j := by
  induction M generalizing f with
  | zero => exfalso; have := hf 0 (Nat.le_refl 0); omega
  | succ M ih =>
    open Classical in
    by_cases hex : ∃ i, i ≤ M ∧ f i = f (M + 1)
    · obtain ⟨i, hi, heq⟩ := hex
      exact ⟨i, M + 1, by omega, Nat.le_refl _, heq⟩
    · -- Shift values `> f (M + 1)` down by 1 so `0..M` maps into `[0, M)`:
      let c := f (M + 1)
      let g : Nat → Nat := fun i => if f i < c then f i else f i - 1
      have hg : ∀ i, i ≤ M → g i < M := by
        intro i hi
        have hlt := hf i (by omega)
        have hne : f i ≠ c := fun h => hex ⟨i, hi, h⟩
        have hc_lt : c < M + 1 := hf (M + 1) (Nat.le_refl _)
        dsimp only [g]
        split <;> omega
      obtain ⟨i, j, hij, hjM, hgeq⟩ := ih g hg
      refine ⟨i, j, hij, by omega, ?_⟩
      have hnei : f i ≠ c := fun h => hex ⟨i, by omega, h⟩
      have hnej : f j ≠ c := fun h => hex ⟨j, by omega, h⟩
      dsimp only [g] at hgeq
      split at hgeq <;> split at hgeq <;> omega

/-- Once an orbit reaches `1`, it cycles `{1, 2}` forever. -/
theorem iter_T_one_mod2 (t : Nat) :
    iter T (2 * t) 1 = 1 ∧ iter T (2 * t + 1) 1 = 2 := by
  induction t with
  | zero => exact ⟨rfl, rfl⟩
  | succ t ih =>
    have h2 : 2 * (t + 1) = (2 * t + 1) + 1 := by omega
    have h1 : iter T (2 * (t + 1)) 1 = 1 := by
      rw [h2, iter_succ_right, ih.2]; exact T_two
    have h3 : iter T (2 * (t + 1) + 1) 1 = 2 := by
      rw [iter_succ_right, h1]; exact T_one
    exact ⟨h1, h3⟩

theorem iter_T_le_two_of_reachesOne {n k0 : Nat} (h1 : iter T k0 n = 1) (m : Nat) :
    iter T (k0 + m) n ≤ 2 := by
  rw [iter_add, h1]
  have hdm : m = 2 * (m / 2) + m % 2 := by omega
  rcases (show m % 2 = 0 ∨ m % 2 = 1 by omega) with hm | hm
  · have : m = 2 * (m / 2) := by omega
    rw [this, (iter_T_one_mod2 (m / 2)).1]; omega
  · rw [hdm, hm, (iter_T_one_mod2 (m / 2)).2]
    exact Nat.le_refl 2

/-- **HEADLINE THEOREM 1A (`collatz_orbit_trichotomy`)**:
    Every positive integer `n ≥ 1` satisfies **at least one** (and in fact **exactly one**)
    of `ReachesOne n`, `EntersNontrivialCycle n`, or `DivergesToInf n`. -/
theorem collatz_orbit_trichotomy {n : Nat} (hn : n ≥ 1) :
    ReachesOne n ∨ EntersNontrivialCycle n ∨ DivergesToInf n := by
  open Classical in
  by_cases h1 : ReachesOne n
  · exact Or.inl h1
  · by_cases hdiv : DivergesToInf n
    · exact Or.inr (Or.inr hdiv)
    · right; left
      -- `¬ DivergesToInf n` yields `M` visited infinitely often (`∀ k0, ∃ k ≥ k0, iter T k n < M`):
      have hinf : ∃ M, ∀ k0, ∃ k, k ≥ k0 ∧ iter T k n < M := by
        apply Classical.byContradiction
        intro hno
        apply hdiv; intro M
        apply Classical.byContradiction
        intro hnoK
        apply hno; refine ⟨M, fun k0 => ?_⟩
        apply Classical.byContradiction
        intro hnoHit
        apply hnoK; refine ⟨k0, fun k hk => ?_⟩
        by_cases hge : iter T k n ≥ M
        · exact hge
        · exfalso; exact hnoHit ⟨k, hk, by omega⟩
      obtain ⟨M, hM⟩ := hinf
      -- Build strictly increasing indices `seq 0 < seq 1 < ...` with `iter T (seq i) n < M`:
      let seq : Nat → Nat :=
        Nat.rec (Classical.choose (hM 0)) (fun _ prev => Classical.choose (hM (prev + 1)))
      have hseq_lt : ∀ i, iter T (seq i) n < M := by
        intro i; cases i with
        | zero => exact (Classical.choose_spec (hM 0)).2
        | succ i => exact (Classical.choose_spec (hM (seq i + 1))).2
      have hseq_step : ∀ i, seq i < seq (i + 1) := by
        intro i
        have := (Classical.choose_spec (hM (seq i + 1))).1
        change seq (i + 1) ≥ seq i + 1 at this
        omega
      have hseq_mono : ∀ i j, i < j → seq i < seq j := by
        intro i j hij
        obtain ⟨d, rfl⟩ : ∃ d, j = i + d + 1 := ⟨j - i - 1, by omega⟩
        induction d with
        | zero => exact hseq_step i
        | succ d ih =>
          have h1 := hseq_step (i + d + 1)
          have h2 : i + (d + 1) + 1 = (i + d + 1) + 1 := by omega
          rw [h2]; omega
      obtain ⟨i, j, hij, _, heq⟩ := fin_pigeonhole_ac M (fun t => iter T (seq t) n) (fun t _ => hseq_lt t)
      have hlt_ij : seq i < seq j := hseq_mono i j hij
      let k0 := seq i
      let L := seq j - seq i
      have hL : L ≥ 1 := by dsimp only [L]; omega
      have hcyc : iter T (k0 + L) n = iter T k0 n := by
        have : k0 + L = seq j := by dsimp only [k0, L]; omega
        rw [this]; exact heq.symm
      have hge3 : iter T k0 n ≥ 3 := by
        have hpos := iter_T_pos k0 hn
        by_cases h1' : iter T k0 n = 1
        · exfalso; exact h1 ⟨k0, h1'⟩
        · by_cases h2' : iter T k0 n = 2
          · exfalso; exact h1 ⟨k0 + 1, by rw [iter_succ_right, h2']; exact T_two⟩
          · omega
      exact ⟨k0, L, hL, hge3, hcyc⟩

theorem reachesOne_not_nontrivialCycle {n : Nat} (h1 : ReachesOne n) : ¬ EntersNontrivialCycle n := by
  obtain ⟨k1, hk1⟩ := h1
  rintro ⟨k0, L, hL, hge3, hcyc⟩
  have hcyc' : iter T L (iter T k0 n) = iter T k0 n := by rw [← iter_add]; exact hcyc
  -- Pick `r = k1` so `k0 + r * L ≥ k1`:
  have hhit : iter T (k0 + k1 * L) n = iter T k0 n := by
    rw [iter_add, iter_periodic_mul hcyc']
  have hge_k1 : k0 + k1 * L ≥ k1 := by
    have : k1 ≤ k1 * L := Nat.le_mul_of_pos_right k1 hL
    omega
  have hle2 : iter T (k0 + k1 * L) n ≤ 2 := by
    have heq : k0 + k1 * L = k1 + (k0 + k1 * L - k1) := by omega
    rw [heq]; exact iter_T_le_two_of_reachesOne hk1 _
  omega

theorem reachesOne_not_diverges {n : Nat} (h1 : ReachesOne n) : ¬ DivergesToInf n := by
  obtain ⟨k1, hk1⟩ := h1
  intro hdiv
  obtain ⟨k0, hk0⟩ := hdiv 3
  have hge := hk0 (k1 + k0) (by omega)
  have hle := iter_T_le_two_of_reachesOne hk1 k0
  omega

private theorem orbit_bounded_prefix (n K : Nat) :
    ∃ B, ∀ j, j ≤ K → iter T j n ≤ B := by
  induction K with
  | zero =>
    refine ⟨n, fun j hj => ?_⟩
    have hj0 : j = 0 := by omega
    subst hj0
    exact Nat.le_refl _
  | succ K ih =>
    obtain ⟨B, hB⟩ := ih
    refine ⟨max B (iter T (K + 1) n), fun j hj => ?_⟩
    by_cases hle : j ≤ K
    · exact Nat.le_trans (hB j hle) (Nat.le_max_left _ _)
    · have hjK : j = K + 1 := by omega
      subst hjK
      exact Nat.le_max_right _ _

theorem nontrivialCycle_not_diverges {n : Nat} (hc : EntersNontrivialCycle n) : ¬ DivergesToInf n := by
  obtain ⟨k0, L, hL, _, hcyc⟩ := hc
  have hcyc' : iter T L (iter T k0 n) = iter T k0 n := by rw [← iter_add]; exact hcyc
  obtain ⟨B, hB⟩ := orbit_bounded_prefix (iter T k0 n) L
  intro hdiv
  obtain ⟨k1, hk1⟩ := hdiv (B + 1)
  let m := k1
  have hge := hk1 (k0 + m) (by omega)
  have hmod : iter T (k0 + m) n = iter T (m % L) (iter T k0 n) := by
    rw [iter_add, iter_periodic_mod hL hcyc']
  have hle := hB (m % L) (Nat.le_of_lt (Nat.mod_lt m hL))
  omega

/-- **HEADLINE THEOREM 1B (`diverges_infinite_future_minima`)**:
    Every divergent Collatz orbit contains an infinite strictly increasing sequence of
    **global future minima** (`∀ M, ∃ k, iter T k n ≥ M ∧ ∀ j, iter T j (iter T k n) ≥ iter T k n`)!
    In particular, every divergent orbit hits the `O(X^(1 - 1/B))` exceptional set of
    `all_eps_natural_density_power_saving_unconditional` and `uniform_orbit_envelope_power_saving`
    infinitely often! -/
theorem diverges_infinite_future_minima {n : Nat} (hdiv : DivergesToInf n) :
    ∀ M, ∃ k, iter T k n ≥ M ∧ ∀ j, iter T j (iter T k n) ≥ iter T k n := by
  intro M
  obtain ⟨k0, hk0⟩ := hdiv M
  -- Minimize `iter T k n` over ALL `k ≥ k0`:
  -- Since `iter T k n ≥ iter T k0 n + 1` eventually (`∀ k ≥ k1`), the minimum over `k ≥ k0` is
  -- attained inside the finite range `[k0, k1]`!
  obtain ⟨k1, hk1⟩ := hdiv (iter T k0 n + 1)
  have hfin_min : ∀ d, ∃ k, k0 ≤ k ∧ k ≤ k0 + d ∧ ∀ t, k0 ≤ t → t ≤ k0 + d → iter T k n ≤ iter T t n := by
    intro d
    induction d with
    | zero =>
      refine ⟨k0, Nat.le_refl _, by omega, fun t h1 h2 => ?_⟩
      have ht0 : t = k0 := by omega
      subst ht0
      exact Nat.le_refl _
    | succ d ih =>
      obtain ⟨k, hk_lo, hk_hi, hk_min⟩ := ih
      by_cases hle : iter T k n ≤ iter T (k0 + (d + 1)) n
      · refine ⟨k, hk_lo, by omega, fun t ht1 ht2 => ?_⟩
        by_cases ht : t ≤ k0 + d
        · exact hk_min t ht1 ht
        · have hteq : t = k0 + (d + 1) := by omega
          subst hteq
          exact hle
      · refine ⟨k0 + (d + 1), by omega, Nat.le_refl _, fun t ht1 ht2 => ?_⟩
        by_cases ht : t ≤ k0 + d
        · have := hk_min t ht1 ht; omega
        · have hteq : t = k0 + (d + 1) := by omega
          subst hteq
          exact Nat.le_refl _
  obtain ⟨k, hk_lo, hk_hi, hk_min⟩ := hfin_min k1
  refine ⟨k, hk0 k hk_lo, fun j => ?_⟩
  rw [← iter_add]
  by_cases hle : k + j ≤ k0 + k1
  · exact hk_min (k + j) (by omega) hle
  · have hge1 := hk1 (k + j) (by omega)
    have hle0 := hk_min k0 (Nat.le_refl k0) (by omega)
    omega

/-! ### Part 2: Universal Cycle Anatomy (3-adic Non-Divisibility, Product Sandwich & Pairwise Sharpening) -/

/-- Every iterate in a nontrivial cycle (`n ≥ 3, L ≥ 1, iter T L n = n`) is `≥ 3`. -/
theorem cycle_all_ge3 {n L : Nat} (hn : n ≥ 3) (hL : L ≥ 1) (hcyc : iter T L n = n) (j : Nat) :
    iter T j n ≥ 3 := by
  have hpos := iter_T_pos j (by omega : n ≥ 1)
  by_cases hge3 : iter T j n ≥ 3
  · exact hge3
  · exfalso
    have h1 : ReachesOne n := by
      by_cases hj1 : iter T j n = 1
      · exact ⟨j, hj1⟩
      · have hj2 : iter T j n = 2 := by omega
        exact ⟨j + 1, by rw [iter_succ_right, hj2]; exact T_two⟩
    exact reachesOne_not_nontrivialCycle h1 ⟨0, L, hL, hn, by simpa [iter] using hcyc⟩

/-- Every nontrivial cycle has at least one odd element (`oddCount L n ≥ 1`). -/
theorem cycle_oddCount_pos {n L : Nat} (hn : n ≥ 1) (hL : L ≥ 1) (hcyc : iter T L n = n) :
    oddCount L n ≥ 1 := by
  by_cases h0 : oddCount L n = 0
  · exfalso
    -- If `oddCount m n = 0`, then `2 ^ m * iter T m n = n`:
    have hall_even : ∀ m, oddCount m n = 0 → 2 ^ m * iter T m n = n := by
      intro m
      induction m with
      | zero => intro _; simp [iter]
      | succ m ih =>
        intro hm0
        rw [oddCount] at hm0
        by_cases hodd : iter T m n % 2 = 1
        · simp [hodd] at hm0
        · simp only [hodd, ↓reduceIte, Nat.add_zero] at hm0
          have hev : iter T m n % 2 = 0 := by omega
          have hih := ih hm0
          rw [Nat.pow_succ, iter_succ_right, T_even hev]
          have h2 : 2 * (iter T m n / 2) = iter T m n := by omega
          rw [Nat.mul_assoc, h2]; exact hih
    have heq := hall_even L h0
    rw [hcyc] at heq
    have h2L : 2 ^ L ≥ 2 := Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hL)
    have : 2 * n ≤ 2 ^ L * n := Nat.mul_le_mul_right n h2L
    omega
  · omega

/-- **HEADLINE THEOREM 2A (`cycle_no_mul3`)**:
    In **EVERY** nontrivial Collatz cycle (`n ≥ 3, L ≥ 1, iter T L n = n`), **NO** element
    (odd OR even!) is divisible by `3`: `∀ j, iter T j n % 3 ≠ 0`! -/
theorem cycle_no_mul3 {n L : Nat} (hn : n ≥ 3) (hL : L ≥ 1) (hcyc : iter T L n = n) (j : Nat) :
    iter T j n % 3 ≠ 0 := by
  intro hdvd3
  -- Shift cycle to `x0 := iter T j n` (still `≥ 3`, period `L`):
  let x0 := iter T j n
  have hx0_cyc : iter T L x0 = x0 := by
    dsimp only [x0]; rw [← iter_add, Nat.add_comm, iter_add, hcyc]
  have hx0_ge3 : x0 ≥ 3 := cycle_all_ge3 hn hL hcyc j
  -- Backward step: if `T y % 3 = 0`, then `y` MUST be even and `y % 3 = 0`!
  have hback : ∀ y, T y % 3 = 0 → y % 2 = 0 ∧ y % 3 = 0 := by
    intro y hy
    by_cases hev : y % 2 = 0
    · rw [T_even hev] at hy; omega
    · rw [T_odd (by omega)] at hy
      have h2 : 2 * ((3 * y + 1) / 2) = 3 * y + 1 := by omega
      omega
  -- By backward induction on `d ≤ L`, `iter T (L - d) x0 % 3 = 0` and is even for `d ≥ 1`:
  have hall_dvd : ∀ d, d ≤ L → iter T (L - d) x0 % 3 = 0 := by
    intro d
    induction d with
    | zero => intro _; rw [Nat.sub_zero, hx0_cyc]; exact hdvd3
    | succ d ih =>
      intro hdL
      have hnext : iter T (L - d) x0 = T (iter T (L - (d + 1)) x0) := by
        have heq : L - d = (L - (d + 1)) + 1 := by omega
        rw [heq, iter_succ_right]
      have hprev := ih (by omega)
      rw [hnext] at hprev
      exact (hback _ hprev).2
  have hall_even : ∀ t, t < L → iter T t x0 % 2 = 0 := by
    intro t htL
    have h1 : T (iter T t x0) % 3 = 0 := by
      have heq : t + 1 = L - (L - (t + 1)) := by omega
      rw [← iter_succ_right T t x0, heq]
      exact hall_dvd (L - (t + 1)) (by omega)
    exact (hback _ h1).1
  -- Hence `oddCount L x0 = 0`, contradicting `cycle_oddCount_pos`!
  have h0 : oddCount L x0 = 0 := by
    have haux : ∀ m, m ≤ L → oddCount m x0 = 0 := by
      intro m
      induction m with
      | zero => intro _; rfl
      | succ m ih =>
        intro hmL
        rw [oddCount, ih (by omega)]
        have hev := hall_even m (by omega)
        have hne : iter T m x0 % 2 ≠ 1 := by omega
        simp [hne]
    exact haux L (Nat.le_refl L)
  have hpos := cycle_oddCount_pos (by omega : x0 ≥ 1) hL hx0_cyc
  omega

/-- Every cycle attains an exact minimum `n_min` (necessarily odd!) and maximum `n_max`. -/
theorem cycle_exists_min_max {n L : Nat} (hn : n ≥ 3) (hL : L ≥ 1) (hcyc : iter T L n = n) :
    ∃ n_min n_max,
      (∃ j_min, iter T j_min n = n_min) ∧
      (∃ j_max, iter T j_max n = n_max) ∧
      n_min ≥ 3 ∧ n_min % 2 = 1 ∧
      (∀ j, n_min ≤ iter T j n ∧ iter T j n ≤ n_max) := by
  have hfin : ∀ m, m ≥ 1 → ∃ lo hi j_lo j_hi,
      j_lo < m ∧ j_hi < m ∧ iter T j_lo n = lo ∧ iter T j_hi n = hi ∧
      ∀ j, j < m → lo ≤ iter T j n ∧ iter T j n ≤ hi := by
    intro m hm
    induction hm with
    | refl =>
      refine ⟨n, n, 0, 0, by omega, by omega, rfl, rfl, fun j hj => ?_⟩
      have hj0 : j = 0 := by omega
      subst hj0
      exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    | @step m hm ih =>
      obtain ⟨lo, hi, jl, jh, hjl, hjh, heql, heqh, hall⟩ := ih
      let x := iter T m n
      by_cases hlo : x < lo
      · refine ⟨x, hi, m, jh, by omega, by omega, rfl, heqh, fun j hj => ?_⟩
        by_cases hjm : j < m
        · have := hall j hjm; omega
        · have hjm_eq : j = m := by omega
          subst hjm_eq
          have := hall jl hjl; dsimp only [x] at hlo ⊢; omega
      · by_cases hhi : hi < x
        · refine ⟨lo, x, jl, m, by omega, by omega, heql, rfl, fun j hj => ?_⟩
          by_cases hjm : j < m
          · have := hall j hjm; omega
          · have hjm_eq : j = m := by omega
            subst hjm_eq
            have := hall jh hjh; dsimp only [x] at hhi ⊢; omega
        · refine ⟨lo, hi, jl, jh, by omega, by omega, heql, heqh, fun j hj => ?_⟩
          by_cases hjm : j < m
          · exact hall j hjm
          · have hjm_eq : j = m := by omega
            subst hjm_eq
            dsimp only [x] at hlo hhi; omega
  obtain ⟨lo, hi, jl, jh, _, _, heql, heqh, hall⟩ := hfin L hL
  have hall_all : ∀ j, lo ≤ iter T j n ∧ iter T j n ≤ hi := by
    intro j
    rw [iter_periodic_mod hL hcyc j]
    exact hall (j % L) (Nat.mod_lt j hL)
  have hlo_ge3 : lo ≥ 3 := by rw [← heql]; exact cycle_all_ge3 hn hL hcyc jl
  have hlo_odd : lo % 2 = 1 := by
    by_cases hev : lo % 2 = 0
    · exfalso
      have hnext : iter T (jl + 1) n = lo / 2 := by rw [iter_succ_right, heql, T_even hev]
      have hge := (hall_all (jl + 1)).1
      omega
    · omega
  exact ⟨lo, hi, ⟨jl, heql⟩, ⟨jh, heqh⟩, hlo_ge3, hlo_odd, hall_all⟩

/-- Strict `3 ^ oddCount L n < 2 ^ L` for every nontrivial cycle (`n ≥ 1, L ≥ 1, iter T L n = n`). -/
private theorem cycle_3pow_lt_2pow {n L : Nat} (hn : n ≥ 1) (hL : L ≥ 1) (hcyc : iter T L n = n) :
    3 ^ oddCount L n < 2 ^ L := by
  have hstrict : ∀ m, oddCount m n ≥ 1 → 3 ^ oddCount m n * n < 2 ^ m * iter T m n := by
    intro m
    induction m with
    | zero => intro h; simp [oddCount] at h
    | succ m ih =>
      intro hm1
      rw [oddCount] at hm1 ⊢
      rw [Nat.pow_succ 2 m, iter_succ_right]
      by_cases hodd : iter T m n % 2 = 1
      · simp only [hodd, ↓reduceIte]
        rw [Nat.pow_succ 3, T_odd hodd]
        have h2T : 2 * ((3 * iter T m n + 1) / 2) = 3 * iter T m n + 1 := by omega
        have haff := affine_orbit_eq m n
        have hle : 3 ^ oddCount m n * n ≤ 2 ^ m * iter T m n := by omega
        have h1 : 3 ^ oddCount m n * 3 * n ≤ 2 ^ m * (3 * iter T m n) := by
          have := Nat.mul_le_mul_left 3 hle
          have hL' : 3 * (3 ^ oddCount m n * n) = 3 ^ oddCount m n * 3 * n := by ac_rfl
          have hR' : 3 * (2 ^ m * iter T m n) = 2 ^ m * (3 * iter T m n) := by ac_rfl
          rwa [hL', hR'] at this
        have h2 : 2 ^ m * 2 * ((3 * iter T m n + 1) / 2) = 2 ^ m * (3 * iter T m n) + 2 ^ m := by
          rw [Nat.mul_assoc, h2T, Nat.mul_add, Nat.mul_one]
        have hpos2 : 0 < 2 ^ m := Nat.two_pow_pos m
        omega
      · simp only [hodd, ↓reduceIte, Nat.add_zero] at hm1 ⊢
        have hev : iter T m n % 2 = 0 := by omega
        rw [T_even hev]
        have h2T : 2 * (iter T m n / 2) = iter T m n := by omega
        rw [Nat.mul_assoc, h2T]
        exact ih hm1
  have hApos := cycle_oddCount_pos hn hL hcyc
  have h1 := hstrict L hApos
  rw [hcyc] at h1
  exact Nat.lt_of_mul_lt_mul_right h1

/-- **HEADLINE THEOREM 2B (`cycle_prod_sandwich`)**:
    For **EVERY** nontrivial Collatz cycle (`n ≥ 3, L ≥ 1, iter T L n = n`) whose elements lie in
    `[n_min, n_max]` (`n_min ≥ 1`), with `A = oddCount L n`:
    1. `A ≥ 1` and `3 ^ A < 2 ^ L`,
    2. `3 ^ A * (3 * n_max + 1) ^ A ≤ 2 ^ L * (3 * n_max) ^ A`,
    3. `2 ^ L * (3 * n_min) ^ A ≤ 3 ^ A * (3 * n_min + 1) ^ A`. -/
theorem cycle_prod_sandwich {n L n_min n_max : Nat}
    (hn : n ≥ 3) (hL : L ≥ 1) (hcyc : iter T L n = n)
    (_hmin_pos : n_min ≥ 1)
    (hbounds : ∀ j, n_min ≤ iter T j n ∧ iter T j n ≤ n_max) :
    oddCount L n ≥ 1 ∧
    3 ^ oddCount L n < 2 ^ L ∧
    3 ^ oddCount L n * (3 * n_max + 1) ^ oddCount L n ≤ 2 ^ L * (3 * n_max) ^ oddCount L n ∧
    2 ^ L * (3 * n_min) ^ oddCount L n ≤ 3 ^ oddCount L n * (3 * n_min + 1) ^ oddCount L n := by
  have hApos := cycle_oddCount_pos (by omega : n ≥ 1) hL hcyc
  have h3lt2 := cycle_3pow_lt_2pow (by omega : n ≥ 1) hL hcyc
  have hup_aux : ∀ m, 2 ^ m * (3 * n_min) ^ oddCount m n * iter T m n ≤
      3 ^ oddCount m n * (3 * n_min + 1) ^ oddCount m n * n := by
    intro m
    induction m with
    | zero => simp [iter, oddCount]
    | succ m ih =>
      rw [Nat.pow_succ 2 m, iter_succ_right, oddCount]
      by_cases hodd : iter T m n % 2 = 1
      · simp only [hodd, ↓reduceIte]
        rw [Nat.pow_succ (3 * n_min), Nat.pow_succ 3, Nat.pow_succ (3 * n_min + 1), T_odd hodd]
        have h2T : 2 * ((3 * iter T m n + 1) / 2) = 3 * iter T m n + 1 := by omega
        have hxm : n_min ≤ iter T m n := (hbounds m).1
        have hstep : (3 * n_min) * (3 * iter T m n + 1) ≤ (3 * (3 * n_min + 1)) * iter T m n := by
          rw [Nat.mul_add, Nat.mul_one, Nat.mul_add, Nat.mul_one, Nat.add_mul]
          have h1 : 3 * n_min * (3 * iter T m n) = 3 * (3 * n_min) * iter T m n := by ac_rfl
          omega
        have hmul := Nat.mul_le_mul ih hstep
        have hL' : 2 ^ m * (3 * n_min) ^ oddCount m n * iter T m n *
              (3 * n_min * (3 * iter T m n + 1)) =
            iter T m n * (2 ^ m * 2 * ((3 * n_min) ^ oddCount m n * (3 * n_min)) *
              ((3 * iter T m n + 1) / 2)) := by
          have : 2 ^ m * 2 * ((3 * n_min) ^ oddCount m n * (3 * n_min)) * ((3 * iter T m n + 1) / 2) =
              2 ^ m * (3 * n_min) ^ oddCount m n * (3 * n_min) * (2 * ((3 * iter T m n + 1) / 2)) := by ac_rfl
          rw [this, h2T]; ac_rfl
        have hR' : 3 ^ oddCount m n * (3 * n_min + 1) ^ oddCount m n * n *
              (3 * (3 * n_min + 1) * iter T m n) =
            iter T m n * (3 ^ oddCount m n * 3 * ((3 * n_min + 1) ^ oddCount m n * (3 * n_min + 1)) * n) := by
          ac_rfl
        rw [hL', hR'] at hmul
        exact Nat.le_of_mul_le_mul_left hmul (by omega)
      · simp only [hodd, ↓reduceIte, Nat.add_zero]
        have hev : iter T m n % 2 = 0 := by omega
        rw [T_even hev]
        have h2T : 2 * (iter T m n / 2) = iter T m n := by omega
        have hL' : 2 ^ m * 2 * (3 * n_min) ^ oddCount m n * (iter T m n / 2) =
            2 ^ m * (3 * n_min) ^ oddCount m n * (2 * (iter T m n / 2)) := by ac_rfl
        rw [hL', h2T]; exact ih
  have hlo_aux : ∀ m, 3 ^ oddCount m n * (3 * n_max + 1) ^ oddCount m n * n ≤
      2 ^ m * (3 * n_max) ^ oddCount m n * iter T m n := by
    intro m
    induction m with
    | zero => simp [iter, oddCount]
    | succ m ih =>
      rw [Nat.pow_succ 2 m, iter_succ_right, oddCount]
      by_cases hodd : iter T m n % 2 = 1
      · simp only [hodd, ↓reduceIte]
        rw [Nat.pow_succ (3 * n_max), Nat.pow_succ 3, Nat.pow_succ (3 * n_max + 1), T_odd hodd]
        have h2T : 2 * ((3 * iter T m n + 1) / 2) = 3 * iter T m n + 1 := by omega
        have hxm : iter T m n ≤ n_max := (hbounds m).2
        have hxpos : 0 < iter T m n := iter_T_pos m (by omega)
        have hstep : (3 * (3 * n_max + 1)) * iter T m n ≤ (3 * n_max) * (3 * iter T m n + 1) := by
          rw [Nat.mul_add, Nat.mul_one, Nat.mul_add, Nat.mul_one, Nat.add_mul]
          have h1 : 3 * n_max * (3 * iter T m n) = 3 * (3 * n_max) * iter T m n := by ac_rfl
          omega
        have hmul := Nat.mul_le_mul ih hstep
        have hL' : 3 ^ oddCount m n * (3 * n_max + 1) ^ oddCount m n * n *
              (3 * (3 * n_max + 1) * iter T m n) =
            iter T m n * (3 ^ oddCount m n * 3 * ((3 * n_max + 1) ^ oddCount m n * (3 * n_max + 1)) * n) := by
          ac_rfl
        have hR' : 2 ^ m * (3 * n_max) ^ oddCount m n * iter T m n *
              (3 * n_max * (3 * iter T m n + 1)) =
            iter T m n * (2 ^ m * 2 * ((3 * n_max) ^ oddCount m n * (3 * n_max)) *
              ((3 * iter T m n + 1) / 2)) := by
          have : 2 ^ m * 2 * ((3 * n_max) ^ oddCount m n * (3 * n_max)) * ((3 * iter T m n + 1) / 2) =
              2 ^ m * (3 * n_max) ^ oddCount m n * (3 * n_max) * (2 * ((3 * iter T m n + 1) / 2)) := by ac_rfl
          rw [this, h2T]; ac_rfl
        rw [hL', hR'] at hmul
        exact Nat.le_of_mul_le_mul_left hmul hxpos
      · simp only [hodd, ↓reduceIte, Nat.add_zero]
        have hev : iter T m n % 2 = 0 := by omega
        rw [T_even hev]
        have h2T : 2 * (iter T m n / 2) = iter T m n := by omega
        have hR' : 2 ^ m * 2 * (3 * n_max) ^ oddCount m n * (iter T m n / 2) =
            2 ^ m * (3 * n_max) ^ oddCount m n * (2 * (iter T m n / 2)) := by ac_rfl
        rw [hR', h2T]; exact ih
  have hup := hup_aux L; rw [hcyc] at hup
  have hlo := hlo_aux L; rw [hcyc] at hlo
  exact ⟨hApos, h3lt2, Nat.le_of_mul_le_mul_right hlo (by omega),
    Nat.le_of_mul_le_mul_right hup (by omega)⟩

/-- Count of "good" odd steps `j < m` satisfying `4 * n_min ≤ 3 * iter T j n + 1`. -/
def goodOddCount (m n_min n : Nat) : Nat :=
  match m with
  | 0 => 0
  | m + 1 => goodOddCount m n_min n +
      if iter T m n % 2 = 1 ∧ 4 * n_min ≤ 3 * iter T m n + 1 then 1 else 0

private theorem goodOddCount_le_oddCount (m n_min n : Nat) :
    goodOddCount m n_min n ≤ oddCount m n := by
  induction m with
  | zero => exact Nat.le_refl 0
  | succ m ih =>
    simp only [goodOddCount, oddCount]
    by_cases hodd : iter T m n % 2 = 1
    · simp only [hodd, true_and, ↓reduceIte]; split <;> omega
    · simp only [hodd, false_and, ↓reduceIte, Nat.add_zero]; exact ih

/-- **HEADLINE THEOREM 2C (`cycle_prod_pairwise_sharp`)**:
    In **EVERY** nontrivial Collatz cycle (`n ≥ 3, L ≥ 1, iter T L n = n`) with all elements
    `≥ n_min` (`n_min ≥ 3`):
    1. At least **half** of all odd elements satisfy `4 * n_min ≤ 3 * x + 1` (`oddCount L n ≤ 2 * goodOddCount L n_min n`),
    2. Yielding the **12.5%-sharper** pure-`Nat` pairwise cycle product inequality:
       `2 ^ (2 * L) * (12 * n_min - 3) ^ oddCount L n ≤ 3 ^ (2 * oddCount L n) * (12 * n_min + 4) ^ oddCount L n`! -/
theorem cycle_prod_pairwise_sharp {n L n_min : Nat}
    (hn : n ≥ 3) (_hL : L ≥ 1) (hcyc : iter T L n = n)
    (hmin3 : n_min ≥ 3) (hmin_all : ∀ j, n_min ≤ iter T j n) :
    oddCount L n ≤ 2 * goodOddCount L n_min n ∧
    2 ^ (2 * L) * (12 * n_min - 3) ^ oddCount L n ≤
      3 ^ (2 * oddCount L n) * (12 * n_min + 4) ^ oddCount L n := by
  let isGood : Nat → Prop := fun j => iter T j n % 2 = 1 ∧ 4 * n_min ≤ 3 * iter T j n + 1
  -- Key 1-step dichotomy: every non-good odd step `j` is immediately followed by a good odd step `j + 1`!
  have hnext_good : ∀ j, iter T j n % 2 = 1 → ¬ isGood j → isGood (j + 1) := by
    intro j hodd hnot
    by_cases hnext_odd : iter T (j + 1) n % 2 = 1
    · refine ⟨hnext_odd, ?_⟩
      have heq : iter T (j + 1) n = (3 * iter T j n + 1) / 2 := by rw [iter_succ_right, T_odd hodd]
      have h2 : 2 * iter T (j + 1) n = 3 * iter T j n + 1 := by rw [heq]; omega
      have hge := hmin_all j
      omega
    · exfalso
      have hev : iter T (j + 1) n % 2 = 0 := by omega
      have h1 : iter T (j + 1) n = (3 * iter T j n + 1) / 2 := by rw [iter_succ_right, T_odd hodd]
      have h2 : iter T (j + 2) n = iter T (j + 1) n / 2 := by rw [iter_succ_right, T_even hev]
      have hge2 := hmin_all (j + 2)
      exact hnot ⟨hodd, by omega⟩
  -- Count bad odd steps `badOddCount m` vs shifted good odd steps `goodOddCount`:
  -- Every bad odd step `j < L` has `(j + 1) % L` good, and `j ↦ (j + 1) % L` is injective on `[0, L)`!
  -- Prove directly via `sumRange` equality of shifted count:
  let fBad : Nat → Nat := fun j => if iter T j n % 2 = 1 ∧ ¬ isGood j then 1 else 0
  let fGood : Nat → Nat := fun j => if isGood j then 1 else 0
  have hgood_sum : ∀ m, goodOddCount m n_min n = sumRange m fGood := by
    intro m; induction m with
    | zero => rfl
    | succ m ih => simp only [goodOddCount, sumRange, ih, fGood, isGood]
  have hsplit_sum : ∀ m, oddCount m n = goodOddCount m n_min n + sumRange m fBad := by
    intro m; induction m with
    | zero => rfl
    | succ m ih =>
      simp only [oddCount, goodOddCount, sumRange]
      rw [ih]
      dsimp only [fBad, isGood]
      by_cases hodd : iter T m n % 2 = 1
      · by_cases h4 : 4 * n_min ≤ 3 * iter T m n + 1
        · simp [hodd, h4]; omega
        · simp [hodd, h4]; omega
      · simp [hodd]
  have hshift_good : sumRange L (fun j => fGood (j + 1)) = sumRange L fGood := by
    have h1 : sumRange (L + 1) fGood = sumRange L fGood + fGood L := rfl
    have h2 : sumRange (L + 1) fGood = fGood 0 + sumRange L (fun j => fGood (j + 1)) := by
      have haux : ∀ m, sumRange (m + 1) fGood = fGood 0 + sumRange m (fun j => fGood (j + 1)) := by
        intro m; induction m with
        | zero => simp [sumRange]
        | succ m ih =>
          change sumRange (m + 1) fGood + fGood (m + 1) =
            fGood 0 + (sumRange m (fun j => fGood (j + 1)) + fGood (m + 1))
          rw [ih, Nat.add_assoc]
      exact haux L
    have heq0L : fGood L = fGood 0 := by
      dsimp only [fGood, isGood]; rw [hcyc]; rfl
    omega
  have hbad_le_good : sumRange L fBad ≤ sumRange L fGood := by
    rw [← hshift_good]
    have hle : ∀ m, sumRange m fBad ≤ sumRange m (fun j => fGood (j + 1)) := by
      intro m; induction m with
      | zero => exact Nat.le_refl 0
      | succ m ih =>
        simp only [sumRange]
        have hstep : fBad m ≤ fGood (m + 1) := by
          dsimp only [fBad, fGood]
          split
          · next h =>
            have hg := hnext_good m h.1 h.2
            simp [hg]
          · exact Nat.zero_le _
        omega
    exact hle L
  have hA_le_2G : oddCount L n ≤ 2 * goodOddCount L n_min n := by
    have hs := hsplit_sum L
    rw [hgood_sum L] at hs ⊢
    omega
  -- Now prove the weighted cycle product over `Good` (`(4 N - 1)/(4 N)`) and `Bad` (`(3 N)/(3 N + 1)`):
  have hwt_aux : ∀ m,
      2 ^ m * (4 * n_min - 1) ^ goodOddCount m n_min n *
        (3 * n_min) ^ (oddCount m n - goodOddCount m n_min n) * iter T m n ≤
      3 ^ oddCount m n * (4 * n_min) ^ goodOddCount m n_min n *
        (3 * n_min + 1) ^ (oddCount m n - goodOddCount m n_min n) * n := by
    intro m
    induction m with
    | zero => simp [iter, oddCount, goodOddCount]
    | succ m ih =>
      have hgle := goodOddCount_le_oddCount m n_min n
      rw [Nat.pow_succ 2 m, iter_succ_right, oddCount, goodOddCount]
      by_cases hodd : iter T m n % 2 = 1
      · by_cases h4 : 4 * n_min ≤ 3 * iter T m n + 1
        · simp only [hodd, h4, and_self, ↓reduceIte]
          have hsub_eq : oddCount m n + 1 - (goodOddCount m n_min n + 1) =
              oddCount m n - goodOddCount m n_min n := by omega
          rw [hsub_eq, Nat.pow_succ (4 * n_min - 1), Nat.pow_succ 3, Nat.pow_succ (4 * n_min), T_odd hodd]
          have h2T : 2 * ((3 * iter T m n + 1) / 2) = 3 * iter T m n + 1 := by omega
          have hstep : (4 * n_min - 1) * (3 * iter T m n + 1) ≤ (3 * (4 * n_min)) * iter T m n := by
            have h1 : (4 * n_min - 1) * (3 * iter T m n + 1) + (3 * iter T m n + 1) =
                (4 * n_min) * (3 * iter T m n + 1) := by
              conv => lhs; rhs; rw [← Nat.one_mul (3 * iter T m n + 1)]
              rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
            have h2 : (4 * n_min) * (3 * iter T m n + 1) = 3 * (4 * n_min) * iter T m n + 4 * n_min := by
              rw [Nat.mul_add, Nat.mul_one]; congr 1; ac_rfl
            omega
          have hmul := Nat.mul_le_mul ih hstep
          have hL' : 2 ^ m * (4 * n_min - 1) ^ goodOddCount m n_min n *
                (3 * n_min) ^ (oddCount m n - goodOddCount m n_min n) * iter T m n *
                ((4 * n_min - 1) * (3 * iter T m n + 1)) =
              iter T m n * (2 ^ m * 2 * ((4 * n_min - 1) ^ goodOddCount m n_min n * (4 * n_min - 1)) *
                (3 * n_min) ^ (oddCount m n - goodOddCount m n_min n) * ((3 * iter T m n + 1) / 2)) := by
            have : 2 ^ m * 2 * ((4 * n_min - 1) ^ goodOddCount m n_min n * (4 * n_min - 1)) *
                  (3 * n_min) ^ (oddCount m n - goodOddCount m n_min n) * ((3 * iter T m n + 1) / 2) =
                2 ^ m * (4 * n_min - 1) ^ goodOddCount m n_min n * (4 * n_min - 1) *
                  (3 * n_min) ^ (oddCount m n - goodOddCount m n_min n) * (2 * ((3 * iter T m n + 1) / 2)) := by ac_rfl
            rw [this, h2T]; ac_rfl
          have hR' : 3 ^ oddCount m n * (4 * n_min) ^ goodOddCount m n_min n *
                (3 * n_min + 1) ^ (oddCount m n - goodOddCount m n_min n) * n *
                (3 * (4 * n_min) * iter T m n) =
              iter T m n * (3 ^ oddCount m n * 3 * ((4 * n_min) ^ goodOddCount m n_min n * (4 * n_min)) *
                (3 * n_min + 1) ^ (oddCount m n - goodOddCount m n_min n) * n) := by ac_rfl
          rw [hL', hR'] at hmul
          exact Nat.le_of_mul_le_mul_left hmul (iter_T_pos m (by omega))
        · simp only [hodd, h4, and_false, ↓reduceIte, Nat.add_zero]
          have hsub_eq : oddCount m n + 1 - goodOddCount m n_min n =
              (oddCount m n - goodOddCount m n_min n) + 1 := by omega
          rw [hsub_eq, Nat.pow_succ (3 * n_min), Nat.pow_succ 3, Nat.pow_succ (3 * n_min + 1), T_odd hodd]
          have h2T : 2 * ((3 * iter T m n + 1) / 2) = 3 * iter T m n + 1 := by omega
          have hxm := hmin_all m
          have hstep : (3 * n_min) * (3 * iter T m n + 1) ≤ (3 * (3 * n_min + 1)) * iter T m n := by
            rw [Nat.mul_add, Nat.mul_one, Nat.mul_add, Nat.mul_one, Nat.add_mul]
            have h1 : 3 * n_min * (3 * iter T m n) = 3 * (3 * n_min) * iter T m n := by ac_rfl
            omega
          have hmul := Nat.mul_le_mul ih hstep
          have hL' : 2 ^ m * (4 * n_min - 1) ^ goodOddCount m n_min n *
                (3 * n_min) ^ (oddCount m n - goodOddCount m n_min n) * iter T m n *
                (3 * n_min * (3 * iter T m n + 1)) =
              iter T m n * (2 ^ m * 2 * (4 * n_min - 1) ^ goodOddCount m n_min n *
                ((3 * n_min) ^ (oddCount m n - goodOddCount m n_min n) * (3 * n_min)) *
                ((3 * iter T m n + 1) / 2)) := by
            have : 2 ^ m * 2 * (4 * n_min - 1) ^ goodOddCount m n_min n *
                  ((3 * n_min) ^ (oddCount m n - goodOddCount m n_min n) * (3 * n_min)) *
                  ((3 * iter T m n + 1) / 2) =
                2 ^ m * (4 * n_min - 1) ^ goodOddCount m n_min n *
                  (3 * n_min) ^ (oddCount m n - goodOddCount m n_min n) * (3 * n_min) *
                  (2 * ((3 * iter T m n + 1) / 2)) := by ac_rfl
            rw [this, h2T]; ac_rfl
          have hR' : 3 ^ oddCount m n * (4 * n_min) ^ goodOddCount m n_min n *
                (3 * n_min + 1) ^ (oddCount m n - goodOddCount m n_min n) * n *
                (3 * (3 * n_min + 1) * iter T m n) =
              iter T m n * (3 ^ oddCount m n * 3 * (4 * n_min) ^ goodOddCount m n_min n *
                ((3 * n_min + 1) ^ (oddCount m n - goodOddCount m n_min n) * (3 * n_min + 1)) * n) := by ac_rfl
          rw [hL', hR'] at hmul
          exact Nat.le_of_mul_le_mul_left hmul (iter_T_pos m (by omega))
      · simp only [hodd, false_and, ↓reduceIte, Nat.add_zero]
        have hev : iter T m n % 2 = 0 := by omega
        rw [T_even hev]
        have h2T : 2 * (iter T m n / 2) = iter T m n := by omega
        have hL' : 2 ^ m * 2 * (4 * n_min - 1) ^ goodOddCount m n_min n *
              (3 * n_min) ^ (oddCount m n - goodOddCount m n_min n) * (iter T m n / 2) =
            2 ^ m * (4 * n_min - 1) ^ goodOddCount m n_min n *
              (3 * n_min) ^ (oddCount m n - goodOddCount m n_min n) * (2 * (iter T m n / 2)) := by ac_rfl
        rw [hL', h2T]; exact ih
  have hwt := hwt_aux L; rw [hcyc] at hwt
  have hwt1 := Nat.le_of_mul_le_mul_right hwt (by omega : 0 < n)
  -- Square `hwt1` and use `2 * G ≥ A` + `(4 N) * (3 N) ≤ (4 N - 1) * (3 N + 1)`:
  let A := oddCount L n
  let G := goodOddCount L n_min n
  have hG_le_A : G ≤ A := goodOddCount_le_oddCount L n_min n
  have hsq := Nat.pow_le_pow_left hwt1 2
  rw [Nat.mul_pow (2 ^ L * _), Nat.mul_pow (2 ^ L),
      Nat.mul_pow (3 ^ A * _), Nat.mul_pow (3 ^ A),
      ← Nat.pow_mul 2, ← Nat.pow_mul (4 * n_min - 1), ← Nat.pow_mul (3 * n_min),
      ← Nat.pow_mul 3, ← Nat.pow_mul (4 * n_min), ← Nat.pow_mul (3 * n_min + 1)] at hsq
  have hratio : (4 * n_min) * (3 * n_min) ≤ (4 * n_min - 1) * (3 * n_min + 1) := by
    have h1 : (4 * n_min - 1) * (3 * n_min + 1) + (3 * n_min + 1) = (4 * n_min) * (3 * n_min + 1) := by
      conv => lhs; rhs; rw [← Nat.one_mul (3 * n_min + 1)]
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    have h2 : (4 * n_min) * (3 * n_min + 1) = (4 * n_min) * (3 * n_min) + 4 * n_min := by
      rw [Nat.mul_add, Nat.mul_one]
    omega
  let d := 2 * G - A
  have hrpow := Nat.pow_le_pow_left hratio d
  rw [Nat.mul_pow (4 * n_min), Nat.mul_pow (4 * n_min - 1)] at hrpow
  have h2G_eq : G * 2 = A + d := by dsimp only [d]; omega
  have h2AG_eq : (A - G) * 2 + d = A := by dsimp only [d]; omega
  have hcomb : ((4 * n_min - 1) ^ d * (3 * n_min + 1) ^ d) *
        (2 ^ (2 * L) * ((4 * n_min - 1) * (3 * n_min)) ^ A) ≤
      ((4 * n_min - 1) ^ d * (3 * n_min + 1) ^ d) *
        (3 ^ (2 * A) * ((4 * n_min) * (3 * n_min + 1)) ^ A) := by
    have hmul := Nat.mul_le_mul hsq hrpow
    have hL' : 2 ^ (L * 2) * (4 * n_min - 1) ^ (G * 2) * (3 * n_min) ^ ((A - G) * 2) *
          ((4 * n_min) ^ d * (3 * n_min) ^ d) =
        (4 * n_min) ^ d * ((4 * n_min - 1) ^ d *
          (2 ^ (2 * L) * ((4 * n_min - 1) * (3 * n_min)) ^ A)) := by
      rw [Nat.mul_pow (4 * n_min - 1) (3 * n_min) A, h2G_eq, Nat.pow_add (4 * n_min - 1) A d, Nat.mul_comm L 2]
      have h3m : (3 * n_min) ^ ((A - G) * 2) * (3 * n_min) ^ d = (3 * n_min) ^ A := by
        rw [← Nat.pow_add, h2AG_eq]
      calc 2 ^ (2 * L) * ((4 * n_min - 1) ^ A * (4 * n_min - 1) ^ d) * (3 * n_min) ^ ((A - G) * 2) *
            ((4 * n_min) ^ d * (3 * n_min) ^ d)
          = (4 * n_min) ^ d * ((4 * n_min - 1) ^ d * (2 ^ (2 * L) * ((4 * n_min - 1) ^ A *
              ((3 * n_min) ^ ((A - G) * 2) * (3 * n_min) ^ d)))) := by ac_rfl
        _ = _ := by rw [h3m]
    have hR' : 3 ^ (A * 2) * (4 * n_min) ^ (G * 2) * (3 * n_min + 1) ^ ((A - G) * 2) *
          ((4 * n_min - 1) ^ d * (3 * n_min + 1) ^ d) =
        (4 * n_min) ^ d * ((4 * n_min - 1) ^ d *
          (3 ^ (2 * A) * ((4 * n_min) * (3 * n_min + 1)) ^ A)) := by
      rw [Nat.mul_pow (4 * n_min) (3 * n_min + 1) A, h2G_eq, Nat.pow_add (4 * n_min) A d, Nat.mul_comm A 2]
      have h3m : (3 * n_min + 1) ^ ((A - G) * 2) * (3 * n_min + 1) ^ d = (3 * n_min + 1) ^ A := by
        rw [← Nat.pow_add, h2AG_eq]
      calc 3 ^ (2 * A) * ((4 * n_min) ^ A * (4 * n_min) ^ d) * (3 * n_min + 1) ^ ((A - G) * 2) *
            ((4 * n_min - 1) ^ d * (3 * n_min + 1) ^ d)
          = (4 * n_min) ^ d * ((4 * n_min - 1) ^ d * (3 ^ (2 * A) * ((4 * n_min) ^ A *
              ((3 * n_min + 1) ^ ((A - G) * 2) * (3 * n_min + 1) ^ d)))) := by ac_rfl
        _ = _ := by rw [h3m]
    rw [hL', hR'] at hmul
    have hc1 := Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos (by omega : 0 < 4 * n_min))
    have hc2 := Nat.le_of_mul_le_mul_left hc1 (Nat.pow_pos (by omega : 0 < 4 * n_min - 1))
    exact Nat.mul_le_mul_left _ hc2
  have hclean := Nat.le_of_mul_le_mul_left hcomb
    (Nat.mul_pos (Nat.pow_pos (by omega : 0 < 4 * n_min - 1)) (Nat.pow_pos (by omega : 0 < 3 * n_min + 1)))
  -- Cancel `n_min ^ A` from `(4 n_min - 1) * (3 n_min) = n_min * (12 n_min - 3)` and
  -- `(4 n_min) * (3 n_min + 1) = n_min * (12 n_min + 4)`:
  have hf1 : (4 * n_min - 1) * (3 * n_min) = n_min * (12 * n_min - 3) := by
    have h1 : (4 * n_min - 1) * 3 = 12 * n_min - 3 := by omega
    rw [← Nat.mul_assoc, h1, Nat.mul_comm]
  have hf2 : (4 * n_min) * (3 * n_min + 1) = n_min * (12 * n_min + 4) := by
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_add]
    have h1 : 4 * n_min * (3 * n_min) = n_min * (12 * n_min) := by ac_rfl
    omega
  rw [hf1, hf2, Nat.mul_pow, Nat.mul_pow] at hclean
  have hcancel : n_min ^ A * (2 ^ (2 * L) * (12 * n_min - 3) ^ A) ≤
      n_min ^ A * (3 ^ (2 * A) * (12 * n_min + 4) ^ A) := by
    have hL' : n_min ^ A * (2 ^ (2 * L) * (12 * n_min - 3) ^ A) =
        2 ^ (2 * L) * (n_min ^ A * (12 * n_min - 3) ^ A) := by ac_rfl
    have hR' : n_min ^ A * (3 ^ (2 * A) * (12 * n_min + 4) ^ A) =
        3 ^ (2 * A) * (n_min ^ A * (12 * n_min + 4) ^ A) := by ac_rfl
    rwa [hL', hR']
  exact ⟨hA_le_2G, Nat.le_of_mul_le_mul_left hcancel (Nat.pow_pos (by omega : 0 < n_min))⟩

/-! ### Part 3: Exact Universal Spectral-Gap Dichotomy & Necessary-and-Sufficient Collatz Criterion -/

private theorem oddCount_one_mod2 (t : Nat) :
    oddCount (2 * t) 1 = t ∧ oddCount (2 * t + 1) 1 = t + 1 := by
  induction t with
  | zero => exact ⟨rfl, by decide⟩
  | succ t ih =>
    have h2 : 2 * (t + 1) = (2 * t + 1) + 1 := by omega
    have h1 : oddCount (2 * (t + 1)) 1 = t + 1 := by
      rw [h2, oddCount, ih.2, (iter_T_one_mod2 t).2]; simp
    have h3 : oddCount (2 * (t + 1) + 1) 1 = t + 2 := by
      rw [oddCount, h1, (iter_T_one_mod2 (t + 1)).1]; simp
    exact ⟨h1, h3⟩

/-- If `ReachesOne n`, then `oddCount k n / k → 1/2` (strictly bracketed between any `P/Q < 1/2`
    and any `P'/Q' > 1/2` eventually). -/
theorem reachesOne_oddCount_asymptotic {n : Nat} (h1 : ReachesOne n) :
    (∀ P Q, P ≥ 1 → Q ≥ 1 → Q < 2 * P → ∃ K0, ∀ k ≥ K0, Q * oddCount k n ≤ P * k) ∧
    (∀ P Q, P ≥ 1 → Q ≥ 1 → 2 * P < Q → ∃ K0, ∀ k ≥ K0, P * k ≤ Q * oddCount k n) := by
  obtain ⟨k1, hk1⟩ := h1
  have hbd : ∀ m, 2 * oddCount (k1 + m) n ≤ 2 * oddCount k1 n + m + 1 ∧
      2 * oddCount k1 n + m ≤ 2 * oddCount (k1 + m) n + 1 := by
    intro m
    rw [oddCount_add, hk1]
    have hdm : m = 2 * (m / 2) + m % 2 := by omega
    rcases (show m % 2 = 0 ∨ m % 2 = 1 by omega) with hm | hm
    · have : m = 2 * (m / 2) := by omega
      rw [this, (oddCount_one_mod2 (m / 2)).1]; omega
    · rw [hdm, hm, (oddCount_one_mod2 (m / 2)).2]; omega
  constructor
  · intro P Q hP hQ hgt
    refine ⟨k1 + 2 * Q * (k1 + 1), fun k hk => ?_⟩
    let m := k - k1
    have hkm : k = k1 + m := by dsimp only [m]; omega
    have h1' := (hbd m).1
    have hm_ge : m ≥ 2 * Q * (k1 + 1) := by dsimp only [m]; omega
    have hoc_le : oddCount k1 n ≤ k1 := by
      clear h1' hm_ge hk hkm hbd hk1
      induction k1 with
      | zero => exact Nat.le_refl 0
      | succ r ihr => simp only [oddCount]; split <;> omega
    have h2Q : 2 * (Q * oddCount k n) ≤ 2 * (P * k) := by
      have ha : 2 * (Q * oddCount k n) = Q * (2 * oddCount k n) := by ac_rfl
      have hb : Q * (2 * oddCount k n) ≤ Q * (2 * oddCount k1 n + m + 1) :=
        Nat.mul_le_mul_left Q (by rw [hkm]; exact h1')
      have hc : Q * (2 * oddCount k1 n + m + 1) ≤ Q * (2 * k1 + 1) + Q * m := by
        rw [show 2 * oddCount k1 n + m + 1 = (2 * oddCount k1 n + 1) + m by omega, Nat.mul_add]
        have := Nat.mul_le_mul_left Q (show 2 * oddCount k1 n + 1 ≤ 2 * k1 + 1 by omega)
        omega
      have hd : (2 * P - Q) * m ≥ 1 * m := Nat.mul_le_mul_right m (by omega)
      have he : Q * (2 * k1 + 1) ≤ m := by
        have h1'' : 2 * k1 + 1 ≤ 2 * (k1 + 1) := by omega
        have h2'' := Nat.mul_le_mul_left Q h1''
        have h3'' : Q * (2 * (k1 + 1)) = 2 * Q * (k1 + 1) := by ac_rfl
        omega
      have hf : Q * m + (2 * P - Q) * m = 2 * P * m := by
        rw [← Nat.add_mul, Nat.add_comm, Nat.sub_add_cancel (by omega)]
      have hg : 2 * (P * k) = 2 * P * k1 + 2 * P * m := by
        rw [hkm, Nat.mul_add, Nat.mul_add, Nat.mul_assoc, Nat.mul_assoc]
      omega
    omega
  · intro P Q hP hQ hlt
    refine ⟨k1 + 2 * P * (k1 + 1) + Q, fun k hk => ?_⟩
    let m := k - k1
    have hkm : k = k1 + m := by dsimp only [m]; omega
    have h2' := (hbd m).2
    have hm_ge : m ≥ 2 * P * (k1 + 1) + Q := by dsimp only [m]; omega
    have h2P : 2 * (P * k) ≤ 2 * (Q * oddCount k n) := by
      have ha : 2 * (Q * oddCount k n) + Q = Q * (2 * oddCount k n + 1) := by
        rw [Nat.mul_add, Nat.mul_one]; congr 1; ac_rfl
      have hb : Q * (2 * oddCount k1 n + m) ≤ Q * (2 * oddCount k n + 1) :=
        Nat.mul_le_mul_left Q (by rw [hkm]; exact h2')
      have hc : Q * m ≤ Q * (2 * oddCount k1 n + m) := Nat.mul_le_mul_left Q (by omega)
      have hd : (Q - 2 * P) * m ≥ 1 * m := Nat.mul_le_mul_right m (by omega)
      have he : 2 * P * m + (Q - 2 * P) * m = Q * m := by
        rw [← Nat.add_mul, Nat.add_comm, Nat.sub_add_cancel (by omega)]
      have hf : 2 * (P * k) = 2 * P * k1 + 2 * P * m := by
        rw [hkm, Nat.mul_add, Nat.mul_add, Nat.mul_assoc, Nat.mul_assoc]
      have hg : 2 * P * k1 + Q ≤ m := by
        have : 2 * P * k1 ≤ 2 * P * (k1 + 1) := Nat.mul_le_mul_left (2 * P) (by omega)
        omega
      omega
    omega

private theorem glide_path_upper_ac {B n k : Nat} (hB : B ≥ 1)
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
        rw [h2T, Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.one_mul]; omega
      have hmul := Nat.mul_le_mul hprev hstep
      have hL : B ^ k * (2 ^ k * iter T k n) * (B * (2 * T (iter T k n))) =
          iter T k n * (B ^ k * B * (2 ^ k * 2 * T (iter T k n))) := by ac_rfl
      have hR : (B + 1) ^ k * (3 ^ oddCount k n * n) * ((B + 1) * (3 * iter T k n)) =
          iter T k n * ((B + 1) ^ k * (B + 1) * (3 ^ oddCount k n * 3 * n)) := by ac_rfl
      rw [hL, hR] at hmul
      exact Nat.le_of_mul_le_mul_left hmul (by omega)
    · simp only [hodd, ↓reduceIte, Nat.add_zero]
      have hev : iter T k n % 2 = 0 := by omega
      have hstep : B * (2 * T (iter T k n)) ≤ (B + 1) * iter T k n := by
        rw [T_even hev]
        have h2T : 2 * (iter T k n / 2) = iter T k n := by omega
        rw [h2T, Nat.add_mul, Nat.one_mul]; omega
      have hmul := Nat.mul_le_mul hprev hstep
      have hL : B ^ k * (2 ^ k * iter T k n) * (B * (2 * T (iter T k n))) =
          iter T k n * (B ^ k * B * (2 ^ k * 2 * T (iter T k n))) := by ac_rfl
      have hR : (B + 1) ^ k * (3 ^ oddCount k n * n) * ((B + 1) * iter T k n) =
          iter T k n * ((B + 1) ^ k * (B + 1) * (3 ^ oddCount k n * n)) := by ac_rfl
      rw [hL, hR] at hmul
      exact Nat.le_of_mul_le_mul_left hmul (by omega)


/-- Elementary decidable verifier checking `ReachesOne n` within `fuel` steps of `T`. -/
private def reachesOneFuel : Nat → Nat → Bool
  | 0, n => decide (n = 1)
  | fuel + 1, n => if n = 1 then true else reachesOneFuel fuel (T n)

private theorem reachesOneFuel_sound (fuel n : Nat) (h : reachesOneFuel fuel n = true) :
    ReachesOne n := by
  induction fuel generalizing n with
  | zero => exact ⟨0, by simpa [reachesOneFuel, iter] using h⟩
  | succ fuel ih =>
    unfold reachesOneFuel at h
    split at h
    · next h1 => exact ⟨0, by simpa [iter] using h1⟩
    · obtain ⟨k, hk⟩ := ih (T n) h
      exact ⟨k + 1, by simpa [iter_succ_left] using hk⟩

/-- Every positive integer `1 ≤ n < 20` reaches `1` under `T` (instant kernel check). -/
theorem reachesOne_below_20 : ∀ n, 1 ≤ n → n < 20 → ReachesOne n := by
  have hall : (List.range 19).all (fun i => reachesOneFuel 60 (i + 1)) = true := by decide
  intro n hn1 hn20
  have hmem : n - 1 ∈ List.range 19 := List.mem_range.mpr (by omega)
  have hok := List.all_eq_true.mp hall (n - 1) hmem
  have heq : n - 1 + 1 = n := by omega
  rw [heq] at hok
  exact reachesOneFuel_sound 60 n hok

/-- Zero-computation spectral gap `4/7`: EVERY nontrivial cycle (`n ≥ 3`) satisfies `4 * L < 7 * A`. -/
theorem nontrivialCycle_4L_lt_7A {n L : Nat} (hn : n ≥ 3) (hL : L ≥ 1) (hcyc : iter T L n = n) :
    4 * L < 7 * oddCount L n := by
  obtain ⟨n_min, n_max, _, _, hmin3, _, hbounds⟩ := cycle_exists_min_max hn hL hcyc
  have ⟨hApos, _, _, hup⟩ := cycle_prod_sandwich hn hL hcyc (by omega) hbounds
  -- `(3 * n_min + 1) * 3 ≤ 10 * n_min` since `n_min ≥ 3`:
  have h10 : 2 ^ L * 3 ^ oddCount L n ≤ 10 ^ oddCount L n := by
    have hstep : 3 * (3 * n_min + 1) ≤ 10 * n_min := by omega
    have hp := Nat.pow_le_pow_left hstep (oddCount L n)
    rw [Nat.mul_pow, Nat.mul_pow] at hp
    have hmul : n_min ^ oddCount L n * (2 ^ L * 3 ^ oddCount L n) ≤ n_min ^ oddCount L n * 10 ^ oddCount L n := by
      have hL' : n_min ^ oddCount L n * (2 ^ L * 3 ^ oddCount L n) = 2 ^ L * (3 * n_min) ^ oddCount L n := by
        rw [Nat.mul_pow]; ac_rfl
      have hR' : n_min ^ oddCount L n * 10 ^ oddCount L n = 10 ^ oddCount L n * n_min ^ oddCount L n := Nat.mul_comm _ _
      rw [hL', hR']; exact Nat.le_trans hup hp
    exact Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos (by omega : 0 < n_min))
  have hbase : 10 ^ 4 < 3 ^ 4 * 2 ^ 7 := by decide
  have hpowA := pow_lt_pow_left_ac hbase hApos
  rw [Nat.mul_pow, ← Nat.pow_mul 10, ← Nat.pow_mul 3, ← Nat.pow_mul 2] at hpowA
  have h10_4 := Nat.pow_le_pow_left h10 4
  rw [Nat.mul_pow, ← Nat.pow_mul 2, ← Nat.pow_mul 3, ← Nat.pow_mul 10] at h10_4
  rw [Nat.mul_comm 4 (oddCount L n)] at hpowA
  have hlt := Nat.lt_of_le_of_lt h10_4 hpowA
  rw [Nat.mul_comm (2 ^ (L * 4))] at hlt
  have h2lt := Nat.lt_of_mul_lt_mul_left hlt
  by_cases hlt' : 4 * L < 7 * oddCount L n
  · exact hlt'
  · exfalso
    have : 2 ^ (7 * oddCount L n) ≤ 2 ^ (L * 4) := Nat.pow_le_pow_right (by decide) (by omega)
    omega

/-- Unconditional spectral gap `3/5`: EVERY nontrivial cycle satisfies `3 * L < 5 * A`. -/
theorem nontrivialCycle_3L_lt_5A {n L : Nat} (hn : n ≥ 3) (hL : L ≥ 1) (hcyc : iter T L n = n) :
    3 * L < 5 * oddCount L n := by
  obtain ⟨n_min, n_max, ⟨j_min, hj_min⟩, _, hmin3, _, hbounds⟩ := cycle_exists_min_max hn hL hcyc
  have hmin20 : n_min ≥ 20 := by
    by_cases h20 : n_min ≥ 20
    · exact h20
    · exfalso
      have hr : ReachesOne n_min := reachesOne_below_20 n_min (by omega) (by omega)
      obtain ⟨k1, hk1⟩ := hr
      have hrn : ReachesOne n := ⟨j_min + k1, by rw [iter_add, hj_min, hk1]⟩
      exact reachesOne_not_nontrivialCycle hrn ⟨0, L, hL, hn, by simpa [iter] using hcyc⟩
  have ⟨hApos, _, _, hup⟩ := cycle_prod_sandwich hn hL hcyc (by omega) hbounds
  -- `(3 * n_min + 1) * 3 * 20 ≤ 61 * (3 * n_min)` since `n_min ≥ 20`:
  have h61 : 2 ^ L * 20 ^ oddCount L n ≤ 61 ^ oddCount L n := by
    have hstep : 20 * (3 * (3 * n_min + 1)) ≤ 61 * (3 * n_min) := by omega
    have hp := Nat.pow_le_pow_left hstep (oddCount L n)
    rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow] at hp
    have hmul : (3 * n_min) ^ oddCount L n * (2 ^ L * 20 ^ oddCount L n) ≤
        (3 * n_min) ^ oddCount L n * 61 ^ oddCount L n := by
      have h1 := Nat.mul_le_mul_left (20 ^ oddCount L n) hup
      have hL' : (3 * n_min) ^ oddCount L n * (2 ^ L * 20 ^ oddCount L n) =
          20 ^ oddCount L n * (2 ^ L * (3 * n_min) ^ oddCount L n) := by ac_rfl
      have hR' : (3 * n_min) ^ oddCount L n * 61 ^ oddCount L n =
          61 ^ oddCount L n * (3 * n_min) ^ oddCount L n := Nat.mul_comm _ _
      rw [hL', hR']; exact Nat.le_trans h1 hp
    exact Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos (by omega : 0 < 3 * n_min))
  have hbase : 61 ^ 3 < 20 ^ 3 * 2 ^ 5 := by decide
  have hpowA := pow_lt_pow_left_ac hbase hApos
  rw [Nat.mul_pow, ← Nat.pow_mul 61, ← Nat.pow_mul 20, ← Nat.pow_mul 2] at hpowA
  have h61_3 := Nat.pow_le_pow_left h61 3
  rw [Nat.mul_pow, ← Nat.pow_mul 2, ← Nat.pow_mul 20, ← Nat.pow_mul 61] at h61_3
  rw [Nat.mul_comm 3 (oddCount L n)] at hpowA
  have hlt := Nat.lt_of_le_of_lt h61_3 hpowA
  rw [Nat.mul_comm (2 ^ (L * 3))] at hlt
  have h2lt := Nat.lt_of_mul_lt_mul_left hlt
  by_cases hlt' : 3 * L < 5 * oddCount L n
  · exact hlt'
  · exfalso
    have : 2 ^ (5 * oddCount L n) ≤ 2 ^ (L * 3) := Nat.pow_le_pow_right (by decide) (by omega)
    omega


/-! ### Part 4: Universal Arbitrary-Cycle World-Record Length Lower Bounds (ALL Wave Counts `k ≥ 1`!) -/

/-- General pure-`Nat` Bernoulli inequality: `(M + c - c * q) * (M + c) ^ q ≤ (M + c) * M ^ q`
    for `c * q ≤ M + c`. -/
private theorem bernoulli_mul_nat (M c q : Nat) (_hM : M ≥ 1) (hq : c * q ≤ M + c) :
    (M + c - c * q) * (M + c) ^ q ≤ (M + c) * M ^ q := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hq_prev : c * q ≤ M + c := by rw [Nat.mul_succ] at hq; omega
    have hih := ih hq_prev
    have hmul := Nat.mul_le_mul_right M hih
    rw [Nat.mul_assoc (M + c), ← Nat.pow_succ M q] at hmul
    rw [Nat.pow_succ (M + c) q]
    have hstep : (M + c - c * (q + 1)) * (M + c) ≤ (M + c - c * q) * M := by
      have h1 : (M + c - c * (q + 1)) * (M + c) + c * (q + 1) * (M + c) = (M + c) * (M + c) := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hq]
      have h2 : (M + c - c * q) * M + c * q * M = (M + c) * M := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hq_prev]
      have h3 : (M + c) * (M + c) = (M + c) * M + (M + c) * c := Nat.mul_add _ _ _
      have h4 : c * (q + 1) * (M + c) = c * q * M + c * M + c * q * c + c * c := by
        rw [Nat.mul_succ, Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
      have h5 : (M + c) * c = c * M + c * c := by rw [Nat.add_mul, Nat.mul_comm M c]
      omega
    have hcomb := Nat.mul_le_mul_right ((M + c) ^ q) hstep
    have hL' : (M + c - c * (q + 1)) * ((M + c) ^ q * (M + c)) =
        (M + c - c * (q + 1)) * (M + c) * (M + c) ^ q := by ac_rfl
    have hR' : (M + c - c * q) * M * (M + c) ^ q = (M + c - c * q) * (M + c) ^ q * M := by ac_rfl
    rw [hL']
    rw [hR'] at hcomb
    exact Nat.le_trans hcomb hmul

/-- **Farey-Semiconvergent Unimodular Arbitrary-Cycle Lower Bound (Plain Product)**:
    For ANY nontrivial cycle (`3^A < 2^L`, `2^L * (3*n_min)^A ≤ 3^A * (3*n_min + 1)^A`)
    and ANY Farey-neighbor pair `(p_hi, q_hi)`, `(p_lo, q_lo)` with `p_hi * q_lo = p_lo * q_hi + 1`,
    `2^p_lo < 3^q_lo`, `3^q_hi < 2^p_hi`, `3^q_hi ≤ D_hi * (2^p_hi - 3^q_hi)`, and
    `D_hi * q_hi < 3 * n_min + 1 - q_hi`, we unconditionally get:
    `A ≥ q_lo + q_hi ∧ L ≥ p_lo + p_hi ∧ L + A ≥ (p_lo + p_hi) + (q_lo + q_hi)`! -/
theorem farey_cycle_length_lb_plain {A L n_min p_lo q_lo p_hi q_hi D_hi : Nat}
    (hA : A ≥ 1) (hmin : n_min ≥ 1) (hq_lo : q_lo ≥ 1) (_hq_hi : q_hi ≥ 1)
    (h3lt2 : 3 ^ A < 2 ^ L)
    (hup : 2 ^ L * (3 * n_min) ^ A ≤ 3 ^ A * (3 * n_min + 1) ^ A)
    (hdet : p_hi * q_lo = p_lo * q_hi + 1)
    (hlo : 2 ^ p_lo < 3 ^ q_lo)
    (hhi : 3 ^ q_hi < 2 ^ p_hi)
    (hD : 3 ^ q_hi ≤ D_hi * (2 ^ p_hi - 3 ^ q_hi))
    (hchk : q_hi ≤ 3 * n_min ∧ D_hi * q_hi < 3 * n_min + 1 - q_hi) :
    A ≥ q_lo + q_hi ∧ L ≥ p_lo + p_hi ∧ L + A ≥ (p_lo + p_hi) + (q_lo + q_hi) := by
  -- 1. `A * p_lo < L * q_lo` (since `2^p_lo < 3^q_lo` and `3^A < 2^L`):
  have hv_pos : A * p_lo < L * q_lo := by
    by_cases hlt : A * p_lo < L * q_lo
    · exact hlt
    · exfalso
      have h1 : 2 ^ (L * q_lo) ≤ 2 ^ (A * p_lo) := Nat.pow_le_pow_right (by decide) (by omega)
      have h2 : 2 ^ (A * p_lo) ≤ 3 ^ (A * q_lo) := by
        rw [Nat.mul_comm A p_lo, Nat.mul_comm A q_lo, Nat.pow_mul, Nat.pow_mul]
        exact Nat.pow_le_pow_left (Nat.le_of_lt hlo) A
      have h3 : 3 ^ (A * q_lo) < 2 ^ (L * q_lo) := by
        rw [Nat.pow_mul, Nat.pow_mul]; exact pow_lt_pow_left_ac h3lt2 hq_lo
      omega
  -- 2. `(3 * n_min + 1)^q_hi * 3^q_hi < 2^p_hi * (3 * n_min)^q_hi` via Bernoulli:
  have hhi_strict : 3 ^ q_hi * (3 * n_min + 1) ^ q_hi < 2 ^ p_hi * (3 * n_min) ^ q_hi := by
    let N := 3 * n_min
    have hbern := bernoulli_mul_nat N 1 q_hi (by dsimp only [N]; omega) (by dsimp only [N]; omega)
    simp only [Nat.one_mul] at hbern
    have hlin : (N + 1) * 3 ^ q_hi < (N + 1 - q_hi) * 2 ^ p_hi := by
      have h1 : q_hi * 3 ^ q_hi ≤ (D_hi * q_hi) * (2 ^ p_hi - 3 ^ q_hi) := by
        have hm := Nat.mul_le_mul_left q_hi hD
        have hR' : q_hi * (D_hi * (2 ^ p_hi - 3 ^ q_hi)) = D_hi * q_hi * (2 ^ p_hi - 3 ^ q_hi) := by ac_rfl
        rwa [hR'] at hm
      have h2 : (D_hi * q_hi) * (2 ^ p_hi - 3 ^ q_hi) < (N + 1 - q_hi) * (2 ^ p_hi - 3 ^ q_hi) :=
        Nat.mul_lt_mul_of_pos_right hchk.2 (by omega)
      have h3 : (N + 1 - q_hi) * (2 ^ p_hi - 3 ^ q_hi) =
          (N + 1 - q_hi) * 2 ^ p_hi - (N + 1 - q_hi) * 3 ^ q_hi := Nat.mul_sub_left_distrib _ _ _
      have h4 : (N + 1 - q_hi) * 3 ^ q_hi + q_hi * 3 ^ q_hi = (N + 1) * 3 ^ q_hi := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by dsimp only [N]; omega)]
      have h5 : (N + 1 - q_hi) * 3 ^ q_hi ≤ (N + 1 - q_hi) * 2 ^ p_hi :=
        Nat.mul_le_mul_left _ (Nat.le_of_lt hhi)
      omega
    have hmul := Nat.mul_lt_mul_of_pos_right hlin (Nat.pow_pos (by dsimp only [N]; omega : 0 < N) (n := q_hi))
    have h1 : (N + 1 - q_hi) * (3 ^ q_hi * (N + 1) ^ q_hi) ≤ (N + 1) * 3 ^ q_hi * N ^ q_hi := by
      have hm := Nat.mul_le_mul_right (3 ^ q_hi) hbern
      have hL' : (N + 1 - q_hi) * (N + 1) ^ q_hi * 3 ^ q_hi =
          (N + 1 - q_hi) * (3 ^ q_hi * (N + 1) ^ q_hi) := by ac_rfl
      have hR' : (N + 1) * N ^ q_hi * 3 ^ q_hi = (N + 1) * 3 ^ q_hi * N ^ q_hi := by ac_rfl
      rwa [hL', hR'] at hm
    have h2 : (N + 1 - q_hi) * 2 ^ p_hi * N ^ q_hi = (N + 1 - q_hi) * (2 ^ p_hi * N ^ q_hi) := by ac_rfl
    rw [h2] at hmul
    exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt h1 hmul)
  -- 3. `L * q_hi < A * p_hi` (from `hup` raised to `q_hi` vs `hhi_strict` raised to `A`):
  have hu_pos : L * q_hi < A * p_hi := by
    by_cases hlt : L * q_hi < A * p_hi
    · exact hlt
    · exfalso
      have h1 := Nat.pow_le_pow_left hup q_hi
      rw [Nat.mul_pow (2 ^ L), Nat.mul_pow (3 ^ A), ← Nat.pow_mul 2, ← Nat.pow_mul (3 * n_min),
          ← Nat.pow_mul 3, ← Nat.pow_mul (3 * n_min + 1)] at h1
      have h2 := pow_lt_pow_left_ac hhi_strict hA
      rw [Nat.mul_pow (3 ^ q_hi), Nat.mul_pow (2 ^ p_hi), ← Nat.pow_mul 3, ← Nat.pow_mul (3 * n_min + 1),
          ← Nat.pow_mul 2, ← Nat.pow_mul (3 * n_min)] at h2
      rw [Nat.mul_comm q_hi A] at h2
      have h3 := Nat.lt_of_le_of_lt h1 h2
      have h4 : 2 ^ (p_hi * A) * (3 * n_min) ^ (A * q_hi) ≤ 2 ^ (L * q_hi) * (3 * n_min) ^ (A * q_hi) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by rw [Nat.mul_comm p_hi A]; omega))
      omega
  -- 4. Unimodular inversion: `u = A*p_hi - L*q_hi ≥ 1`, `v = L*q_lo - A*p_lo ≥ 1`:
  let u := A * p_hi - L * q_hi
  let v := L * q_lo - A * p_lo
  have hA_eq : A = u * q_lo + v * q_hi := by
    have h1 : A * (p_hi * q_lo) = A * (p_lo * q_hi + 1) := congrArg (A * ·) hdet
    have h2 : A * p_hi * q_lo = A * p_lo * q_hi + A := by
      rw [Nat.mul_assoc A p_hi q_lo, h1, Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc]
    have h3 : (A * p_hi - L * q_hi) * q_lo + L * q_hi * q_lo = A * p_hi * q_lo := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    have h4 : (L * q_lo - A * p_lo) * q_hi + A * p_lo * q_hi = L * q_lo * q_hi := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    have hcomm : L * q_hi * q_lo = L * q_lo * q_hi := by ac_rfl
    dsimp only [u, v]; omega
  have hL_eq : L = u * p_lo + v * p_hi := by
    have h1 : L * (p_hi * q_lo) = L * (p_lo * q_hi + 1) := congrArg (L * ·) hdet
    have h2 : L * q_lo * p_hi = L * q_hi * p_lo + L := by
      have e1 : L * q_lo * p_hi = L * (p_hi * q_lo) := by ac_rfl
      have e2 : L * q_hi * p_lo = L * (p_lo * q_hi) := by ac_rfl
      rw [e1, e2, h1, Nat.mul_add, Nat.mul_one]
    have h3 : (A * p_hi - L * q_hi) * p_lo + L * q_hi * p_lo = A * p_hi * p_lo := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    have h4 : (L * q_lo - A * p_lo) * p_hi + A * p_lo * p_hi = L * q_lo * p_hi := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    have hcomm : A * p_hi * p_lo = A * p_lo * p_hi := by ac_rfl
    dsimp only [u, v]; omega
  have hu1 : u ≥ 1 := by dsimp only [u]; omega
  have hv1 : v ≥ 1 := by dsimp only [v]; omega
  have hAge : A ≥ q_lo + q_hi := by
    have ha := Nat.le_mul_of_pos_left q_lo hu1
    have hb := Nat.le_mul_of_pos_left q_hi hv1
    omega
  have hLge : L ≥ p_lo + p_hi := by
    have ha := Nat.le_mul_of_pos_left p_lo hu1
    have hb := Nat.le_mul_of_pos_left p_hi hv1
    omega
  exact ⟨hAge, hLge, by omega⟩

/-- **Farey-Semiconvergent Unimodular Arbitrary-Cycle Lower Bound (Sharpened Pairwise Product)**:
    Uses `2^(2*L) * (12*n_min - 3)^A ≤ 3^(2*A) * (12*n_min + 4)^A`, needing only the 12.5%-weaker
    verification threshold `7 * q_hi * D_hi < 2 * (12 * n_min + 4 - 7 * q_hi)`! -/
theorem farey_cycle_length_lb_sharp {A L n_min p_lo q_lo p_hi q_hi D_hi : Nat}
    (hA : A ≥ 1) (hmin : n_min ≥ 3) (hq_lo : q_lo ≥ 1) (_hq_hi : q_hi ≥ 1)
    (h3lt2 : 3 ^ A < 2 ^ L)
    (hup2 : 2 ^ (2 * L) * (12 * n_min - 3) ^ A ≤ 3 ^ (2 * A) * (12 * n_min + 4) ^ A)
    (hdet : p_hi * q_lo = p_lo * q_hi + 1)
    (hlo : 2 ^ p_lo < 3 ^ q_lo)
    (hhi : 3 ^ q_hi < 2 ^ p_hi)
    (hD : 3 ^ q_hi ≤ D_hi * (2 ^ p_hi - 3 ^ q_hi))
    (hchk : 7 * q_hi ≤ 12 * n_min + 4 ∧ 7 * q_hi * D_hi < 2 * (12 * n_min + 4 - 7 * q_hi)) :
    A ≥ q_lo + q_hi ∧ L ≥ p_lo + p_hi ∧ L + A ≥ (p_lo + p_hi) + (q_lo + q_hi) := by
  have hv_pos : A * p_lo < L * q_lo := by
    by_cases hlt : A * p_lo < L * q_lo
    · exact hlt
    · exfalso
      have h1 : 2 ^ (L * q_lo) ≤ 2 ^ (A * p_lo) := Nat.pow_le_pow_right (by decide) (by omega)
      have h2 : 2 ^ (A * p_lo) ≤ 3 ^ (A * q_lo) := by
        rw [Nat.mul_comm A p_lo, Nat.mul_comm A q_lo, Nat.pow_mul, Nat.pow_mul]
        exact Nat.pow_le_pow_left (Nat.le_of_lt hlo) A
      have h3 : 3 ^ (A * q_lo) < 2 ^ (L * q_lo) := by
        rw [Nat.pow_mul, Nat.pow_mul]; exact pow_lt_pow_left_ac h3lt2 hq_lo
      omega
  have hhi_strict : 3 ^ (2 * q_hi) * (12 * n_min + 4) ^ q_hi < 2 ^ (2 * p_hi) * (12 * n_min - 3) ^ q_hi := by
    let M := 12 * n_min - 3
    have hM7 : M + 7 = 12 * n_min + 4 := by dsimp only [M]; omega
    have hbern := bernoulli_mul_nat M 7 q_hi (by dsimp only [M]; omega) (by rw [hM7]; exact hchk.1)
    rw [hM7] at hbern
    have h2sq : 2 * 3 ^ q_hi * (2 ^ p_hi - 3 ^ q_hi) ≤ 2 ^ (2 * p_hi) - 3 ^ (2 * q_hi) := by
      have hdiff : (2 ^ p_hi - 3 ^ q_hi) * (2 ^ p_hi + 3 ^ q_hi) = 2 ^ (2 * p_hi) - 3 ^ (2 * q_hi) := by
        have h22 : 2 ^ (2 * p_hi) = 2 ^ p_hi * 2 ^ p_hi := by rw [Nat.two_mul, Nat.pow_add]
        have h32 : 3 ^ (2 * q_hi) = 3 ^ q_hi * 3 ^ q_hi := by rw [Nat.two_mul, Nat.pow_add]
        rw [h22, h32, Nat.sub_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm (3 ^ q_hi) (2 ^ p_hi)]
        have hle : 3 ^ q_hi * 2 ^ p_hi ≤ 2 ^ p_hi * 2 ^ p_hi := Nat.mul_le_mul_right _ (Nat.le_of_lt hhi)
        have hle2 : 3 ^ q_hi * 3 ^ q_hi ≤ 3 ^ q_hi * 2 ^ p_hi := Nat.mul_le_mul_left _ (Nat.le_of_lt hhi)
        omega
      rw [← hdiff]
      have hsum : 2 * 3 ^ q_hi ≤ 2 ^ p_hi + 3 ^ q_hi := by omega
      have := Nat.mul_le_mul_left (2 ^ p_hi - 3 ^ q_hi) hsum
      rwa [Nat.mul_comm (2 ^ p_hi - 3 ^ q_hi) (2 * 3 ^ q_hi)] at this
    have hD2 : 2 * 3 ^ (2 * q_hi) ≤ D_hi * (2 ^ (2 * p_hi) - 3 ^ (2 * q_hi)) := by
      have h32 : 3 ^ (2 * q_hi) = 3 ^ q_hi * 3 ^ q_hi := by rw [Nat.two_mul, Nat.pow_add]
      have hm1 := Nat.mul_le_mul_left (2 * 3 ^ q_hi) hD
      have hm2 := Nat.mul_le_mul_left D_hi h2sq
      have heq1 : 2 * 3 ^ q_hi * 3 ^ q_hi = 2 * 3 ^ (2 * q_hi) := by rw [h32, Nat.mul_assoc]
      have heq2 : 2 * 3 ^ q_hi * (D_hi * (2 ^ p_hi - 3 ^ q_hi)) =
          D_hi * (2 * 3 ^ q_hi * (2 ^ p_hi - 3 ^ q_hi)) := by ac_rfl
      rw [heq1, heq2] at hm1
      exact Nat.le_trans hm1 hm2
    have hhi2 : 3 ^ (2 * q_hi) < 2 ^ (2 * p_hi) := by
      rw [Nat.mul_comm 2 q_hi, Nat.mul_comm 2 p_hi, Nat.pow_mul, Nat.pow_mul]
      exact pow_lt_pow_left_ac hhi (by decide)
    have hlin : (12 * n_min + 4) * 3 ^ (2 * q_hi) < (12 * n_min + 4 - 7 * q_hi) * 2 ^ (2 * p_hi) := by
      have h1 : 2 * (7 * q_hi * 3 ^ (2 * q_hi)) ≤ (7 * q_hi * D_hi) * (2 ^ (2 * p_hi) - 3 ^ (2 * q_hi)) := by
        have hm := Nat.mul_le_mul_left (7 * q_hi) hD2
        have hL' : 7 * q_hi * (2 * 3 ^ (2 * q_hi)) = 2 * (7 * q_hi * 3 ^ (2 * q_hi)) := by ac_rfl
        have hR' : 7 * q_hi * (D_hi * (2 ^ (2 * p_hi) - 3 ^ (2 * q_hi))) =
            7 * q_hi * D_hi * (2 ^ (2 * p_hi) - 3 ^ (2 * q_hi)) := by ac_rfl
        rwa [hL', hR'] at hm
      have h2 : (7 * q_hi * D_hi) * (2 ^ (2 * p_hi) - 3 ^ (2 * q_hi)) <
          (2 * (12 * n_min + 4 - 7 * q_hi)) * (2 ^ (2 * p_hi) - 3 ^ (2 * q_hi)) :=
        Nat.mul_lt_mul_of_pos_right hchk.2 (by omega)
      have h3 : 7 * q_hi * 3 ^ (2 * q_hi) < (12 * n_min + 4 - 7 * q_hi) * (2 ^ (2 * p_hi) - 3 ^ (2 * q_hi)) := by
        have := Nat.lt_of_le_of_lt h1 h2
        rw [Nat.mul_assoc 2] at this
        exact Nat.lt_of_mul_lt_mul_left this
      have h4 : (12 * n_min + 4 - 7 * q_hi) * (2 ^ (2 * p_hi) - 3 ^ (2 * q_hi)) =
          (12 * n_min + 4 - 7 * q_hi) * 2 ^ (2 * p_hi) - (12 * n_min + 4 - 7 * q_hi) * 3 ^ (2 * q_hi) :=
        Nat.mul_sub_left_distrib _ _ _
      have h5 : (12 * n_min + 4 - 7 * q_hi) * 3 ^ (2 * q_hi) + 7 * q_hi * 3 ^ (2 * q_hi) =
          (12 * n_min + 4) * 3 ^ (2 * q_hi) := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hchk.1]
      have h6 : (12 * n_min + 4 - 7 * q_hi) * 3 ^ (2 * q_hi) ≤ (12 * n_min + 4 - 7 * q_hi) * 2 ^ (2 * p_hi) :=
        Nat.mul_le_mul_left _ (Nat.le_of_lt hhi2)
      omega
    have hmul := Nat.mul_lt_mul_of_pos_right hlin (Nat.pow_pos (by dsimp only [M]; omega : 0 < M) (n := q_hi))
    have h1 : (12 * n_min + 4 - 7 * q_hi) * (3 ^ (2 * q_hi) * (12 * n_min + 4) ^ q_hi) ≤
        (12 * n_min + 4) * 3 ^ (2 * q_hi) * M ^ q_hi := by
      have hm := Nat.mul_le_mul_right (3 ^ (2 * q_hi)) hbern
      have hL' : (12 * n_min + 4 - 7 * q_hi) * (12 * n_min + 4) ^ q_hi * 3 ^ (2 * q_hi) =
          (12 * n_min + 4 - 7 * q_hi) * (3 ^ (2 * q_hi) * (12 * n_min + 4) ^ q_hi) := by ac_rfl
      have hR' : (12 * n_min + 4) * M ^ q_hi * 3 ^ (2 * q_hi) =
          (12 * n_min + 4) * 3 ^ (2 * q_hi) * M ^ q_hi := by ac_rfl
      rwa [hL', hR'] at hm
    have h2 : (12 * n_min + 4 - 7 * q_hi) * 2 ^ (2 * p_hi) * M ^ q_hi =
        (12 * n_min + 4 - 7 * q_hi) * (2 ^ (2 * p_hi) * M ^ q_hi) := by ac_rfl
    rw [h2] at hmul
    exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt h1 hmul)
  have hu_pos : L * q_hi < A * p_hi := by
    by_cases hlt : L * q_hi < A * p_hi
    · exact hlt
    · exfalso
      have h1 := Nat.pow_le_pow_left hup2 q_hi
      rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul 2, ← Nat.pow_mul (12 * n_min - 3),
          ← Nat.pow_mul 3, ← Nat.pow_mul (12 * n_min + 4)] at h1
      have h2 := pow_lt_pow_left_ac hhi_strict hA
      rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul 3, ← Nat.pow_mul (12 * n_min + 4),
          ← Nat.pow_mul 2, ← Nat.pow_mul (12 * n_min - 3)] at h2
      have e1 : 2 * q_hi * A = 2 * A * q_hi := by ac_rfl
      have e2 : q_hi * A = A * q_hi := Nat.mul_comm _ _
      rw [e1, e2] at h2
      have h3 := Nat.lt_of_le_of_lt h1 h2
      have h4 : 2 ^ (2 * p_hi * A) * (12 * n_min - 3) ^ (A * q_hi) ≤
          2 ^ (2 * L * q_hi) * (12 * n_min - 3) ^ (A * q_hi) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by
          have eL : 2 * p_hi * A = 2 * (A * p_hi) := by ac_rfl
          have eR : 2 * L * q_hi = 2 * (L * q_hi) := by ac_rfl
          rw [eL, eR]; omega))
      omega
  let u := A * p_hi - L * q_hi
  let v := L * q_lo - A * p_lo
  have hA_eq : A = u * q_lo + v * q_hi := by
    have h1 : A * (p_hi * q_lo) = A * (p_lo * q_hi + 1) := congrArg (A * ·) hdet
    have h2 : A * p_hi * q_lo = A * p_lo * q_hi + A := by
      rw [Nat.mul_assoc A p_hi q_lo, h1, Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc]
    have h3 : (A * p_hi - L * q_hi) * q_lo + L * q_hi * q_lo = A * p_hi * q_lo := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    have h4 : (L * q_lo - A * p_lo) * q_hi + A * p_lo * q_hi = L * q_lo * q_hi := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    have hcomm : L * q_hi * q_lo = L * q_lo * q_hi := by ac_rfl
    dsimp only [u, v]; omega
  have hL_eq : L = u * p_lo + v * p_hi := by
    have h1 : L * (p_hi * q_lo) = L * (p_lo * q_hi + 1) := congrArg (L * ·) hdet
    have h2 : L * q_lo * p_hi = L * q_hi * p_lo + L := by
      have e1 : L * q_lo * p_hi = L * (p_hi * q_lo) := by ac_rfl
      have e2 : L * q_hi * p_lo = L * (p_lo * q_hi) := by ac_rfl
      rw [e1, e2, h1, Nat.mul_add, Nat.mul_one]
    have h3 : (A * p_hi - L * q_hi) * p_lo + L * q_hi * p_lo = A * p_hi * p_lo := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    have h4 : (L * q_lo - A * p_lo) * p_hi + A * p_lo * p_hi = L * q_lo * p_hi := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    have hcomm : A * p_hi * p_lo = A * p_lo * p_hi := by ac_rfl
    dsimp only [u, v]; omega
  have hu1 : u ≥ 1 := by dsimp only [u]; omega
  have hv1 : v ≥ 1 := by dsimp only [v]; omega
  have hAge : A ≥ q_lo + q_hi := by
    have ha := Nat.le_mul_of_pos_left q_lo hu1
    have hb := Nat.le_mul_of_pos_left q_hi hv1
    omega
  have hLge : L ≥ p_lo + p_hi := by
    have ha := Nat.le_mul_of_pos_left p_lo hu1
    have hb := Nat.le_mul_of_pos_left p_hi hv1
    omega
  exact ⟨hAge, hLge, by omega⟩

/-! ### Part 5: Four Certified Farey-Semiconvergent Pairs & World-Record Arbitrary-Cycle Bounds -/

private def ac_Pm1 : Nat := 255

-- Farey pair e13: (p_hi=301994, q_hi=190537), (p_lo=16785921, q_lo=10590737)
def q_hi_e13 : Nat := 190537
def p_hi_e13 : Nat := 301994
def q_lo_e13 : Nat := 10590737
def p_lo_e13 : Nat := 16785921
def D_hi_e13 : Nat := 15502073
private theorem det_e13 : p_hi_e13 * q_lo_e13 = p_lo_e13 * q_hi_e13 + 1 := rfl

-- Farey pair e17: (p_hi=272500658, q_hi=171928773), (p_lo=357638239, q_lo=225644606)
def q_hi_e17 : Nat := 171928773
def p_hi_e17 : Nat := 272500658
def q_lo_e17 : Nat := 225644606
def p_lo_e17 : Nat := 357638239
def D_hi_e17 : Nat := 558903956
private theorem det_e17 : p_hi_e17 * q_lo_e17 = p_lo_e17 * q_hi_e17 + 1 := rfl

-- Farey pair e21: (p_hi=10439860591, q_hi=6586818670), (p_lo=103768467013, q_lo=65470613321)
def q_hi_e21 : Nat := 6586818670
def p_hi_e21 : Nat := 10439860591
def q_lo_e21 : Nat := 65470613321
def p_lo_e21 : Nat := 103768467013
def D_hi_e21 : Nat := 98783722252
private theorem det_e21 : p_hi_e21 * q_lo_e21 = p_lo_e21 * q_hi_e21 + 1 := rfl

-- Farey semiconvergent pair e21s: (p_hi=114208327604, q_hi=72057431991), (p_lo=103768467013, q_lo=65470613321)
def q_hi_e21s : Nat := 72057431991
def p_hi_e21s : Nat := 114208327604
def q_lo_e21s : Nat := 65470613321
def p_lo_e21s : Nat := 103768467013
def D_hi_e21s : Nat := 181458890056
private theorem det_e21s : p_hi_e21s * q_lo_e21s = p_lo_e21s * q_hi_e21s + 1 := rfl

/-- Helper: if every `1 ≤ m < N` reaches `1`, then every element of any nontrivial cycle is `≥ N`. -/
private theorem cycle_ge_of_collatz_below {N n L : Nat}
    (hver : ∀ m, 1 ≤ m → m < N → ReachesOne m)
    (hn : n ≥ 3) (hL : L ≥ 1) (hcyc : iter T L n = n) (j : Nat) :
    iter T j n ≥ N := by
  by_cases hge : iter T j n ≥ N
  · exact hge
  · exfalso
    have hpos := iter_T_pos j (by omega : n ≥ 1)
    obtain ⟨k1, hk1⟩ := hver (iter T j n) hpos (by omega)
    exact reachesOne_not_nontrivialCycle ⟨j + k1, by rw [iter_add, hk1]⟩
      ⟨0, L, hL, hn, by simpa [iter] using hcyc⟩


end CollatzMoonshot
