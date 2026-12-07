import CollatzMoonshot.ArbitraryCycleAndSpectralDichotomy
import CollatzMoonshot.Basic
import CollatzMoonshot.DensityZero
import CollatzMoonshot.DivergentOrbitSturmianEscape
import CollatzMoonshot.ElemLog
import CollatzMoonshot.ElemReal
import CollatzMoonshot.KrasikovLagarias
import CollatzMoonshot.ParityTransducer
import CollatzMoonshot.Syracuse
import CollatzMoonshot.UnifiedCycleAndDivergenceRigidity

/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

Module: CollatzMoonshot.DistinctnessCycleLawAndFutureMinimaDensity
Pure core Lean 4 (zero Mathlib, zero sorry, zero native_decide, zero custom axioms,
zero set_option overrides).

**EXACT PURE-`Nat` DISTINCTNESS HARMONIC CYCLE LAW, ZERO-CALCULUS PELL-EQUATION POWER-SAVING
COUNTING OF ALL GLOBAL FUTURE MINIMA (`O(X^{19/20})`), AND UNIVERSAL SHANNON-ENTROPY
POWER-SAVING ORBIT-DROP LAWS FOR EVERY `γ > (log₂ 3) / 2` (INCLUDING `x^{4/5}`)**

Three completely original, 100% unconditional theorems in pure core Lean 4:

1. **Part 1 — Exact Pure-`Nat` Distinctness Harmonic Cycle Law (ZERO `n_min` assumption!)**:
   - Proves that every minimal-period nontrivial Collatz cycle (`n ≥ 3, L ≥ 1, iter T L n = n`)
     has actual odd minimum `n_min ≥ 5`, `A = oddCount L n ≥ 1` pairwise distinct odd Syracuse
     elements all `≥ n_min` and coprime to `6` (`x % 6 = 1 ∨ x % 6 = 5`), hence maximum
     `n_max ≥ n_min + 3 * A - 4` (`collatz_cycle_nmax_ge_nmin_add_3A`).
   - Uses the exact positive-coefficient degree-10 telescoping identity
     `X^10 = (X + 1)^9 * (X - 9) + 45*X^8 + 240*X^7 + ... + 80*X + 9` to prove the pure-`Nat`
     **Distinctness Harmonic Cycle Law** (`collatz_cycle_distinctness_law_nat`):
       `2 ^ (9 * L) * (3 * n_min) ^ 9 * (n_min - 1) ≤ 3 ^ (9 * A) * (3 * n_min + 1) ^ 9 * (n_min + 3 * A - 4)`,
     yielding an **exponential-to-polynomial** tightening (`O(A^{1/9})` vs `(1 + 1/(3*n_min))^A`)
     when `n_min ≪ A`, a clean universal corollary `2^(9*L) * n_min ≤ 3^(9*A) * 3 * (n_min + 3*A)`,
     **unique halving count `3^A < 2^L < 2 * 3^A`** whenever `50 * n_min ≥ A`
     (`collatz_cycle_unique_L_of_50_nmin_ge_A`), and the universal `EReal` asymptotic law
     `0 < L - A * (ln 3 / ln 2) ≤ ln(1 + 3*A/(n_min - 1)) / (9 * ln 2) + 1 / (3 * n_min * ln 2)`.

2. **Part 2 — Pure-`Nat` Pell-Equation (`362^2 = 3 * 209^2 + 1`) Power-Saving Bound `O(X^{19/20})`
   on ALL Global Future Minima (Cycle Minima + Divergent Future-Minima Towers + Counterexamples)**:
   - Proves the exact equivalence `CollatzConjecture ↔ ∀ x, ¬ IsGlobalFutureMin x`
     (`collatzConjecture_iff_no_globalFutureMin`), and shows that every minimal nontrivial cycle
     minimum, every minimal counterexample, and every element of any divergent orbit's
     future-minima tower satisfies `IsGlobalFutureMin`.
   - Proves the zero-loss pure-`Nat` parity lower bound `2^(K + 1) < B * 3^(oddCount K x + 1)`
     for every `x ≥ B * K` staying `≥ x / B` under `T`, and the 5-line exact binomial-generating
     identity `∑_{r < 2^K} A^(oddCount K r) * D^(K - oddCount K r) = (A + D)^K` via Terras's
     `parityBit_flip_at_pow2`.
   - Using ONLY the Pell equation `3 * 209^2 < 362^2` and `571^20 < 2^29 * 209^20` (ZERO `EReal`,
     ZERO `eln`, ZERO `rpow`, ZERO Stirling!), proves unconditionally for EVERY `X ≥ 1`:
       `(countPred IsGlobalFutureMin X) ^ 20 ≤ 2 ^ 76 * X ^ 19`
     (`countPred_globalFutureMin_pow20_le`), and for EVERY divergent orbit's future-minima tower
     `y(0) < y(1) < ...`, `(m + 1) ^ 20 ≤ 2 ^ 76 * (y m) ^ 19` (`divergent_tower_growth_20_19`).

3. **Part 3 — Universal Exact Shannon-Entropy Power-Saving Orbit-Drop Law for ALL `γ > (log₂ 3) / 2`**:
   - For EVERY rational `γ = p / q` with `1 ≤ p ≤ q` and `3^q < 4^p` (`γ > (log₂ 3)/2 ≈ 0.79248`,
     including `γ = 4/5 = 0.80`, `γ = 5/6`, `γ = 9/10`, `γ = 1`), defines
     `NeverDropsBelowPow p q x := 2 ≤ x ∧ ∀ k, x ^ p ≤ (iter T k x) ^ q` and proves UNCONDITIONALLY
     with the **EXACT** Shannon binary entropy `H_2(α) < 1` at `α = (p * ln 2) / (q * ln 3)` (ZERO `+ ε`!):
       `∃ C > 0, ∀ X ≥ 2, ofNat (countPred (NeverDropsBelowPow p q) X) ≤ C * rpow (ofNat X) (binEntropy2 α)`
     for BOTH accelerated `T` and standard `collatz` (`countPred_neverDropsBelowPow_exact_entropy`,
     `countPred_stdNeverDropsBelowPow_exact_entropy`), together with concrete corollaries at `γ = 1`
     (`H_2(1 / log₂ 3) < 1`) and `γ = 4/5` (`x^{4/5}` power-saving orbit drop!).
-/


namespace CollatzMoonshot
namespace DistinctnessCycleLawAndFutureMinimaDensity

open EReal

private instance : Std.Associative (α := EReal) (· + ·) := ⟨EReal.add_assoc⟩
private instance : Std.Commutative (α := EReal) (· + ·) := ⟨EReal.add_comm⟩
private instance : Std.Associative (α := EReal) (· * ·) := ⟨EReal.mul_assoc⟩
private instance : Std.Commutative (α := EReal) (· * ·) := ⟨EReal.mul_comm⟩

/-! ### Part 0: Elementary Helpers (`Nat` Products, Sorting, Bernoulli, `EReal` Utilities) -/

section Part0

private theorem pow2_pos_d (n : Nat) : 0 < 2 ^ n := Nat.pow_pos (by decide : 0 < 2)
private theorem pow3_pos_d (n : Nat) : 0 < 3 ^ n := Nat.pow_pos (by decide : 0 < 3)

private theorem nat_le_of_pow_le {a b k : Nat} (hk : 1 ≤ k) (h : a ^ k ≤ b ^ k) : a ≤ b := by
  by_cases hle : a ≤ b
  · exact hle
  · have hlt : b < a := by omega
    have hpow : b ^ k < a ^ k := by
      have : ∀ m, 1 ≤ m → b ^ m < a ^ m := by
        intro m; induction m with
        | zero => intro hm; omega
        | succ m ih =>
          intro _
          by_cases hm0 : m = 0
          · subst hm0; simpa using hlt
          · have hprev := ih (by omega)
            rw [Nat.pow_succ, Nat.pow_succ]
            have h1 : b ^ m * b ≤ b ^ m * a := Nat.mul_le_mul_left (b ^ m) (Nat.le_of_lt hlt)
            have h2 : b ^ m * a < a ^ m * a := Nat.mul_lt_mul_of_pos_right hprev (by omega)
            exact Nat.lt_of_le_of_lt h1 h2
      exact this k hk
    omega

private theorem nat_lt_of_pow_lt {a b k : Nat} (_hk : 1 ≤ k) (h : a ^ k < b ^ k) : a < b := by
  by_cases hlt : a < b
  · exact hlt
  · have hge : b ≤ a := by omega
    have hpow : b ^ k ≤ a ^ k := Nat.pow_le_pow_left hge k
    omega

/-- Pure-`Nat` Bernoulli product inequality: `(M + 1 - k) * (M + 1)^k ≤ (M + 1) * M^k` for `k ≤ M`. -/
private theorem bernoulli_nat_one (M : Nat) : ∀ k : Nat, M ≥ 1 → k ≤ M →
    (M + 1 - k) * (M + 1) ^ k ≤ (M + 1) * M ^ k := by
  intro k
  induction k with
  | zero => intro _ _; simp
  | succ k ih =>
    intro hM hk
    have hprev := ih hM (by omega)
    have hstep : (M + 1 - (k + 1)) * (M + 1) ≤ (M + 1 - k) * M := by
      have h1 : (M + 1 - (k + 1)) + 1 = M + 1 - k := by omega
      have hL : (M + 1 - (k + 1)) * (M + 1) = (M + 1 - (k + 1)) * M + (M + 1 - (k + 1)) := by
        rw [Nat.mul_add, Nat.mul_one]
      have hR : (M + 1 - k) * M = (M + 1 - (k + 1)) * M + M := by
        rw [← h1, Nat.add_mul, Nat.one_mul]
      omega
    have hmul : (M + 1 - (k + 1)) * (M + 1) ^ (k + 1) ≤ (M + 1 - k) * (M + 1) ^ k * M := by
      calc (M + 1 - (k + 1)) * (M + 1) ^ (k + 1)
          = (M + 1 - (k + 1)) * (M + 1) * (M + 1) ^ k := by rw [Nat.pow_succ]; ac_rfl
        _ ≤ (M + 1 - k) * M * (M + 1) ^ k := Nat.mul_le_mul_right _ hstep
        _ = (M + 1 - k) * (M + 1) ^ k * M := by ac_rfl
    have h2 : (M + 1 - k) * (M + 1) ^ k * M ≤ (M + 1) * M ^ k * M :=
      Nat.mul_le_mul_right M hprev
    rw [Nat.mul_assoc (M + 1), ← Nat.pow_succ] at h2
    exact Nat.le_trans hmul h2

/-- For every `K ≥ 1` and `b ≤ K`: `2 * (3 * K + 1) ^ b < 3 * (3 * K) ^ b`. -/
theorem two_mul_pow_3K_add_one_lt (K b : Nat) (hK : 1 ≤ K) (hb : b ≤ K) :
    2 * (3 * K + 1) ^ b < 3 * (3 * K) ^ b := by
  have hbern := bernoulli_nat_one (3 * K) b (by omega) (by omega)
  have h1 : (2 * K + 1) * (3 * K + 1) ^ b ≤ (3 * K + 1) * (3 * K) ^ b := by
    have hle : 2 * K + 1 ≤ 3 * K + 1 - b := by omega
    exact Nat.le_trans (Nat.mul_le_mul_right _ hle) hbern
  have h2 : 2 * (3 * K + 1) * (2 * K + 1) * (3 * K + 1) ^ b ≤
      2 * (3 * K + 1) * (3 * K + 1) * (3 * K) ^ b := by
    have := Nat.mul_le_mul_left (2 * (3 * K + 1)) h1
    simpa [Nat.mul_assoc] using this
  have h3 : 2 * (3 * K + 1) < 3 * (2 * K + 1) := by omega
  have hpos : 0 < (3 * K + 1) ^ b := Nat.pow_pos (by omega)
  have h4 : (2 * (3 * K + 1)) * (3 * K + 1) ^ b < (3 * (2 * K + 1)) * (3 * K + 1) ^ b :=
    Nat.mul_lt_mul_of_pos_right h3 hpos
  have h5 : 3 * ((2 * K + 1) * (3 * K + 1) ^ b) ≤ 3 * ((3 * K + 1) * (3 * K) ^ b) :=
    Nat.mul_le_mul_left 3 h1
  have h6 : (3 * K + 1) * (2 * (3 * K + 1) ^ b) < (3 * K + 1) * (3 * (3 * K) ^ b) := by
    have hL : (3 * K + 1) * (2 * (3 * K + 1) ^ b) = (2 * (3 * K + 1)) * (3 * K + 1) ^ b := by ac_rfl
    have hM : (3 * (2 * K + 1)) * (3 * K + 1) ^ b = 3 * ((2 * K + 1) * (3 * K + 1) ^ b) := by ac_rfl
    have hR : 3 * ((3 * K + 1) * (3 * K) ^ b) = (3 * K + 1) * (3 * (3 * K) ^ b) := by ac_rfl
    rw [hL, ← hR]; exact Nat.lt_of_lt_of_le (hM ▸ h4) h5
  exact Nat.lt_of_mul_lt_mul_left h6

/-- Product of a `List Nat` under a map `f : Nat → Nat`. -/
def listProd (f : Nat → Nat) : List Nat → Nat
  | [] => 1
  | x :: xs => f x * listProd f xs

private theorem listProd_append (f : Nat → Nat) (xs ys : List Nat) :
    listProd f (xs ++ ys) = listProd f xs * listProd f ys := by
  induction xs with
  | nil => simp [listProd]
  | cons x xs ih => simp only [List.cons_append, listProd, ih, Nat.mul_assoc]

/-- Insertion of `a` into a sorted list `xs`, preserving length, membership, and `listProd`. -/
private def insertSorted (a : Nat) : List Nat → List Nat
  | [] => [a]
  | x :: xs => if a ≤ x then a :: x :: xs else x :: insertSorted a xs

/-- Insertion sort on `List Nat`. -/
private def sortNat : List Nat → List Nat
  | [] => []
  | x :: xs => insertSorted x (sortNat xs)

/-- Strictly increasing predicate on `List Nat`. -/
private def StrictlyInc : List Nat → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => x < y ∧ StrictlyInc (y :: rest)

private theorem insertSorted_length (a : Nat) (xs : List Nat) :
    (insertSorted a xs).length = xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [insertSorted]
    split <;> simp [ih]

private theorem sortNat_length (xs : List Nat) : (sortNat xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sortNat, insertSorted_length, ih]

private theorem listProd_insertSorted (f : Nat → Nat) (a : Nat) (xs : List Nat) :
    listProd f (insertSorted a xs) = f a * listProd f xs := by
  induction xs with
  | nil => simp [insertSorted, listProd]
  | cons x xs ih =>
    simp only [insertSorted]
    split
    · rfl
    · simp only [listProd, ih]; ac_rfl

private theorem listProd_sortNat (f : Nat → Nat) (xs : List Nat) :
    listProd f (sortNat xs) = listProd f xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sortNat, listProd_insertSorted, listProd, ih]

private theorem mem_insertSorted_iff (a z : Nat) (xs : List Nat) :
    z ∈ insertSorted a xs ↔ z = a ∨ z ∈ xs := by
  induction xs with
  | nil => simp [insertSorted]
  | cons x xs ih =>
    simp only [insertSorted]
    split
    · simp only [List.mem_cons]
    · simp only [List.mem_cons, ih]
      constructor
      · rintro (rfl | rfl | h)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h)
      · rintro (rfl | rfl | h)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h)

private theorem mem_sortNat_iff (z : Nat) (xs : List Nat) :
    z ∈ sortNat xs ↔ z ∈ xs := by
  induction xs with
  | nil => simp [sortNat]
  | cons x xs ih => simp [sortNat, mem_insertSorted_iff, ih]

private theorem strictlyInc_insertSorted {a : Nat} {xs : List Nat}
    (hinc : StrictlyInc xs) (hnot : a ∉ xs) :
    StrictlyInc (insertSorted a xs) := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    simp only [insertSorted]
    have hax_ne : a ≠ x := fun h => hnot (h ▸ List.mem_cons_self)
    have hnot_xs : a ∉ xs := fun h => hnot (List.mem_cons_of_mem x h)
    by_cases hle : a ≤ x
    · simp only [hle, ↓reduceIte]
      exact ⟨by omega, hinc⟩
    · simp only [hle, ↓reduceIte]
      cases xs with
      | nil =>
        simp only [insertSorted, StrictlyInc]
        exact ⟨by omega, trivial⟩
      | cons y ys =>
        have hxy : x < y := hinc.1
        have hinc_tail : StrictlyInc (y :: ys) := hinc.2
        have hrec := ih hinc_tail hnot_xs
        simp only [insertSorted] at hrec ⊢
        by_cases hay : a ≤ y
        · simp only [hay, ↓reduceIte] at hrec ⊢
          exact ⟨by omega, hrec⟩
        · simp only [hay, ↓reduceIte] at hrec ⊢
          exact ⟨hxy, hrec⟩

private theorem strictlyInc_sortNat {xs : List Nat} (hnodup : xs.Nodup) :
    StrictlyInc (sortNat xs) := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    have ⟨hnot, hnd⟩ := List.nodup_cons.mp hnodup
    exact strictlyInc_insertSorted (ih hnd) (fun hm => hnot ((mem_sortNat_iff x xs).mp hm))

private theorem strictlyInc_head_le {x : Nat} {xs : List Nat} (hinc : StrictlyInc (x :: xs)) :
    ∀ z ∈ xs, x < z := by
  induction xs generalizing x with
  | nil => intro z hz; cases hz
  | cons y ys ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact hinc.1
    · exact Nat.lt_trans hinc.1 (ih hinc.2 z hz')

/-- Exact degree-10 positive-coefficient polynomial identity:
    `(X + 1)^9 * (X - 9) ≤ X^10` for EVERY `X ≥ 9`! -/
theorem pow9_add_one_mul_sub9_le (X : Nat) (hX : 9 ≤ X) :
    (X + 1) ^ 9 * (X - 9) ≤ X ^ 10 := by
  obtain ⟨d, rfl⟩ : ∃ d, X = d + 9 := ⟨X - 9, by omega⟩
  have hsub : d + 9 - 9 = d := by omega
  rw [hsub]
  -- Expand `(d + 10)^9 * d` vs `(d + 9)^10` via the exact positive-coefficient polynomial identity
  -- `(Y + 1)^9 * (Y - 9) + R(Y) = Y^10` for `Y = d + 9`:
  have hid : ∀ Y : Nat, 9 ≤ Y →
      (Y + 1) ^ 9 * (Y - 9) +
        (45 * Y ^ 8 + 240 * Y ^ 7 + 630 * Y ^ 6 + 1008 * Y ^ 5 +
         1050 * Y ^ 4 + 720 * Y ^ 3 + 315 * Y ^ 2 + 80 * Y + 9) = Y ^ 10 := by
    intro Y hY
    obtain ⟨m, rfl⟩ : ∃ m, Y = m + 9 := ⟨Y - 9, by omega⟩
    have hm : m + 9 - 9 = m := by omega
    rw [hm]
    -- Verify degree-10 identity directly via binomial expansion of `(m + 9 + 1)^9`
    have hp9 : ∀ a : Nat, (a + 1) ^ 9 =
        a ^ 9 + 9 * a ^ 8 + 36 * a ^ 7 + 84 * a ^ 6 + 126 * a ^ 5 +
        126 * a ^ 4 + 84 * a ^ 3 + 36 * a ^ 2 + 9 * a + 1 := by
      intro a
      have h2 : (a + 1) ^ 2 = a ^ 2 + 2 * a + 1 := by grind
      have h3 : (a + 1) ^ 3 = (a + 1) ^ 2 * (a + 1) := Nat.pow_succ _ 2
      have h4 : (a + 1) ^ 4 = (a + 1) ^ 3 * (a + 1) := Nat.pow_succ _ 3
      have h5 : (a + 1) ^ 5 = (a + 1) ^ 4 * (a + 1) := Nat.pow_succ _ 4
      have h6 : (a + 1) ^ 6 = (a + 1) ^ 5 * (a + 1) := Nat.pow_succ _ 5
      have h7 : (a + 1) ^ 7 = (a + 1) ^ 6 * (a + 1) := Nat.pow_succ _ 6
      have h8 : (a + 1) ^ 8 = (a + 1) ^ 7 * (a + 1) := Nat.pow_succ _ 7
      have h9 : (a + 1) ^ 9 = (a + 1) ^ 8 * (a + 1) := Nat.pow_succ _ 8
      have p2 : a ^ 2 = a * a := by rw [Nat.pow_succ, Nat.pow_one]
      have p3 : a ^ 3 = a ^ 2 * a := Nat.pow_succ a 2
      have p4 : a ^ 4 = a ^ 3 * a := Nat.pow_succ a 3
      have p5 : a ^ 5 = a ^ 4 * a := Nat.pow_succ a 4
      have p6 : a ^ 6 = a ^ 5 * a := Nat.pow_succ a 5
      have p7 : a ^ 7 = a ^ 6 * a := Nat.pow_succ a 6
      have p8 : a ^ 8 = a ^ 7 * a := Nat.pow_succ a 7
      have p9 : a ^ 9 = a ^ 8 * a := Nat.pow_succ a 8
      grind
    have hpow := hp9 (m + 9)
    have h10 : (m + 9) ^ 10 = (m + 9) ^ 9 * (m + 9) := Nat.pow_succ _ 9
    have p2 : (m + 9) ^ 2 = (m + 9) * (m + 9) := by rw [Nat.pow_succ, Nat.pow_one]
    have p3 : (m + 9) ^ 3 = (m + 9) ^ 2 * (m + 9) := Nat.pow_succ _ 2
    have p4 : (m + 9) ^ 4 = (m + 9) ^ 3 * (m + 9) := Nat.pow_succ _ 3
    have p5 : (m + 9) ^ 5 = (m + 9) ^ 4 * (m + 9) := Nat.pow_succ _ 4
    have p6 : (m + 9) ^ 6 = (m + 9) ^ 5 * (m + 9) := Nat.pow_succ _ 5
    have p7 : (m + 9) ^ 7 = (m + 9) ^ 6 * (m + 9) := Nat.pow_succ _ 6
    have p8 : (m + 9) ^ 8 = (m + 9) ^ 7 * (m + 9) := Nat.pow_succ _ 7
    have p9 : (m + 9) ^ 9 = (m + 9) ^ 8 * (m + 9) := Nat.pow_succ _ 8
    -- Express `(m + 9)^k * m` as `(m + 9)^(k+1) - 9 * (m + 9)^k` without subtraction:
    -- Add `9 * (m + 9 + 1)^9` to both sides and use `m + 9 = Y`!
    have hstep : ∀ k, (m + 9) ^ k * m + 9 * (m + 9) ^ k = (m + 9) ^ (k + 1) := by
      intro k; rw [Nat.pow_succ, Nat.mul_add, Nat.mul_comm 9 _]
    have hadd : (m + 9 + 1) ^ 9 * m + 9 * (m + 9 + 1) ^ 9 = (m + 9 + 1) ^ 9 * (m + 9) := by
      rw [Nat.mul_add, Nat.mul_comm 9 _]
    grind
  have h := hid (d + 9) (by omega)
  rw [hsub] at h
  omega

/-- Pure-`Nat` harmonic step: for EVERY `u ≥ 3`, `(3 * u + 1)^9 * (u - 3) ≤ (3 * u)^9 * u`. -/
theorem harmonic_step_pow9 (u : Nat) (hu : 3 ≤ u) :
    (3 * u + 1) ^ 9 * (u - 3) ≤ (3 * u) ^ 9 * u := by
  have h1 := pow9_add_one_mul_sub9_le (3 * u) (by omega)
  have hsub : 3 * u - 9 = 3 * (u - 3) := by omega
  have h10 : (3 * u) ^ 10 = (3 * u) ^ 9 * (3 * u) := Nat.pow_succ _ 9
  rw [hsub, h10] at h1
  have hL : (3 * u + 1) ^ 9 * (3 * (u - 3)) = 3 * ((3 * u + 1) ^ 9 * (u - 3)) := by ac_rfl
  have hR : (3 * u) ^ 9 * (3 * u) = 3 * ((3 * u) ^ 9 * u) := by ac_rfl
  rw [hL, hR] at h1
  exact Nat.le_of_mul_le_mul_left h1 (by decide)

end Part0

/-! ### Part 1: Exact Pure-`Nat` Distinctness Harmonic Cycle Law (ZERO `n_min` Assumption!) -/

section Part1

/-- Helper: every odd cycle element of a minimal nontrivial Collatz cycle is `≥ 5` and coprime to `3`. -/
private theorem odd_cycle_elem_coprime6 {x0 A : Nat}
    (hx0_ge3 : x0 ≥ 3) (hx0_odd : x0 % 2 = 1) (hA : A ≥ 1) (hScyc : iter S A x0 = x0)
    (hmin : ∀ j, x0 ≤ iter S j x0) :
    x0 ≥ 5 ∧ ∀ j, iter S j x0 ≥ x0 ∧ (iter S j x0 % 6 = 1 ∨ iter S j x0 % 6 = 5) := by
  have hx0_ge5 : x0 ≥ 5 := by
    by_cases h3 : x0 = 3
    · exfalso
      have hS3 : S 3 = 5 := by
        unfold S
        rw [oddPart_even (by decide) (by decide), oddPart_odd (by decide)]
      have hS5 : S 5 = 1 := by
        unfold S
        rw [oddPart_even (by decide) (by decide), oddPart_even (by decide) (by decide),
            oddPart_even (by decide) (by decide), oddPart_even (by decide) (by decide),
            oddPart_odd (by decide)]
      have h2 : iter S 2 3 = 1 := by simp [iter, hS3, hS5]
      have hle := hmin 2
      rw [h3, h2] at hle; omega
    · omega
  refine ⟨hx0_ge5, fun j => ⟨hmin j, ?_⟩⟩
  have hodd_j : iter S j x0 % 2 = 1 := (iter_S_pos_odd j hx0_odd).2
  -- Show `iter S j x0` is the Syracuse image `S y` of some odd `y`, hence `3 ∤ iter S j x0`!
  have hmod3 : iter S j x0 % 3 ≠ 0 := by
    have hpred : ∃ y, iter S j x0 = S y := by
      cases j with
      | zero =>
        refine ⟨iter S (A - 1) x0, ?_⟩
        have hA_eq : A = (A - 1) + 1 := by omega
        have h1 : iter S ((A - 1) + 1) x0 = S (iter S (A - 1) x0) := iter_succ_right S (A - 1) x0
        rw [← hA_eq, hScyc] at h1
        exact h1
      | succ k => exact ⟨iter S k x0, iter_succ_right S k x0⟩
    obtain ⟨y, hy⟩ := hpred
    rw [hy]
    unfold S
    have hmul := (v2_oddPart_spec (3 * y + 1) (by omega)).1
    intro hdiv3
    have h0 : (2 ^ v2 (3 * y + 1) * oddPart (3 * y + 1)) % 3 = 0 := by
      rw [Nat.mul_mod, hdiv3, Nat.mul_zero]
    rw [hmul] at h0
    omega
  omega

/-- Exact Syracuse cycle product identity along `iter S 0 x0, ..., iter S (A - 1) x0`:
    `2 ^ totalShift A x0 * ∏_{i < A} (iter S i x0) = ∏_{i < A} (3 * iter S i x0 + 1)`. -/
private def syrCycleList (x0 : Nat) : Nat → List Nat
  | 0 => []
  | k + 1 => syrCycleList x0 k ++ [iter S k x0]

private theorem syrCycleList_length (x0 k : Nat) : (syrCycleList x0 k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [syrCycleList, ih]

private theorem mem_syrCycleList_iff (x0 k z : Nat) :
    z ∈ syrCycleList x0 k ↔ ∃ i, i < k ∧ iter S i x0 = z := by
  induction k with
  | zero => simp [syrCycleList]
  | succ k ih =>
    simp only [syrCycleList, List.mem_append, List.mem_singleton, ih]
    constructor
    · rintro (⟨i, hi, rfl⟩ | rfl)
      · exact ⟨i, by omega, rfl⟩
      · exact ⟨k, by omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      by_cases hik : i < k
      · exact Or.inl ⟨i, hik, rfl⟩
      · have : i = k := by omega
        subst this; exact Or.inr rfl

private theorem syrCycleList_nodup {x0 A : Nat}
    (hinj : ∀ i j, i < A → j < A → iter S i x0 = iter S j x0 → i = j) :
    ∀ k, k ≤ A → (syrCycleList x0 k).Nodup := by
  intro k
  induction k with
  | zero => intro _; simp [syrCycleList]
  | succ k ih =>
    intro hk
    simp only [syrCycleList]
    have hnd := ih (by omega)
    rw [List.nodup_append]
    refine ⟨hnd, by simp, fun a ha b hb heq => ?_⟩
    have hb_eq : b = iter S k x0 := by simpa using hb
    subst hb_eq
    obtain ⟨i, hi, rfl⟩ := (mem_syrCycleList_iff x0 k a).mp ha
    have hik := hinj i k (by omega) (by omega) heq
    omega

private theorem syrCycle_exact_product {x0 : Nat} (hx0_odd : x0 % 2 = 1) (k : Nat) :
    2 ^ totalShift k x0 * (iter S k x0 * listProd id (syrCycleList x0 k)) =
      x0 * listProd (fun y => 3 * y + 1) (syrCycleList x0 k) := by
  induction k with
  | zero => simp [totalShift, iter, syrCycleList, listProd]
  | succ k ih =>
    have hodd_k : iter S k x0 % 2 = 1 := (iter_S_pos_odd k hx0_odd).2
    have hstep : 2 ^ stepV2 (iter S k x0) * iter S (k + 1) x0 = 3 * iter S k x0 + 1 := by
      rw [iter_succ_right]
      exact (S_spec hodd_k).1
    simp only [totalShift, syrCycleList, listProd_append, listProd, id, Nat.mul_one]
    rw [Nat.pow_add]
    have hL : 2 ^ totalShift k x0 * 2 ^ stepV2 (iter S k x0) *
          (iter S (k + 1) x0 * (listProd id (syrCycleList x0 k) * iter S k x0)) =
        (2 ^ stepV2 (iter S k x0) * iter S (k + 1) x0) *
          (2 ^ totalShift k x0 * (iter S k x0 * listProd id (syrCycleList x0 k))) := by ac_rfl
    rw [hL, hstep, ih]; ac_rfl

/-- Clean strong-induction gap bound for strictly increasing lists of integers `≡ 1, 5 (mod 6)`. -/
private theorem strictlyInc_coprime6_gap (ys : List Nat) :
    ∀ (m : Nat),
      StrictlyInc ys →
      (∀ z ∈ ys, m ≤ z ∧ (z % 6 = 1 ∨ z % 6 = 5)) →
      ∀ (j : Nat) (hj : j < ys.length),
        (j % 2 = 0 → m + 3 * j ≤ ys[j]) ∧
        (j % 2 = 1 → m + 3 * j - 1 ≤ ys[j]) := by
  have hstrong : ∀ N, ∀ ys : List Nat, ys.length ≤ N →
      ∀ m, StrictlyInc ys →
        (∀ z ∈ ys, m ≤ z ∧ (z % 6 = 1 ∨ z % 6 = 5)) →
        ∀ (j : Nat) (hj : j < ys.length),
          (j % 2 = 0 → m + 3 * j ≤ ys[j]) ∧
          (j % 2 = 1 → m + 3 * j - 1 ≤ ys[j]) := by
    intro N
    induction N with
    | zero =>
      intro ys hlen _ _ _ j hj; omega
    | succ N ih =>
      intro ys hlen m hinc hall j hj
      cases ys with
      | nil => simp at hj
      | cons a rest =>
        have ha_m : m ≤ a := (hall a List.mem_cons_self).1
        have ha_mod : a % 6 = 1 ∨ a % 6 = 5 := (hall a List.mem_cons_self).2
        cases j with
        | zero =>
          simp only [List.getElem_cons_zero]
          exact ⟨fun _ => by omega, fun h => by omega⟩
        | succ j1 =>
          cases rest with
          | nil => simp at hj
          | cons b rest2 =>
            have hab : a < b := hinc.1
            have hb_mod : b % 6 = 1 ∨ b % 6 = 5 :=
              (hall b (List.mem_cons_of_mem a List.mem_cons_self)).2
            have hgap1 : a + 2 ≤ b := by omega
            cases j1 with
            | zero =>
              simp only [List.getElem_cons_succ, List.getElem_cons_zero]
              exact ⟨fun h => by omega, fun _ => by omega⟩
            | succ j2 =>
              cases rest2 with
              | nil => simp at hj; omega
              | cons c rest3 =>
                have hbc : b < c := hinc.2.1
                have hc_mod : c % 6 = 1 ∨ c % 6 = 5 :=
                  (hall c (List.mem_cons_of_mem a (List.mem_cons_of_mem b List.mem_cons_self))).2
                have hgap2 : a + 6 ≤ c := by omega
                have hinc2 : StrictlyInc (c :: rest3) := hinc.2.2
                have hall2 : ∀ z ∈ (c :: rest3), m + 6 ≤ z ∧ (z % 6 = 1 ∨ z % 6 = 5) := by
                  intro z hz
                  have hzm := hall z (List.mem_cons_of_mem a (List.mem_cons_of_mem b hz))
                  rcases List.mem_cons.mp hz with rfl | hz'
                  · exact ⟨by omega, hzm.2⟩
                  · have hcz := strictlyInc_head_le hinc2 z hz'
                    exact ⟨by omega, hzm.2⟩
                have hlen2 : (c :: rest3).length ≤ N := by simp at hlen ⊢; omega
                have hj2 : j2 < (c :: rest3).length := by simp at hj ⊢; omega
                have hrec := ih (c :: rest3) hlen2 (m + 6) hinc2 hall2 j2 hj2
                simp only [List.getElem_cons_succ]
                refine ⟨fun hev => ?_, fun hodd => ?_⟩
                · have h1 := hrec.1 (by omega); omega
                · have h1 := hrec.2 (by omega); omega
  exact hstrong ys.length ys (Nat.le_refl _)

/-- Telescoping product bound over a sorted tail `y_1, ..., y_{A-1}` with `y_j ≥ u_0 + 3 * j` (`u_0 = m - 1 ≥ 4`). -/
private theorem listProd_harmonic_tail :
    ∀ (ys : List Nat) (u0 : Nat),
      4 ≤ u0 →
      (∀ (j : Nat) (hj : j < ys.length), u0 + 3 * (j + 1) ≤ ys[j]) →
      (listProd (fun y => 3 * y + 1) ys) ^ 9 * u0 ≤
        (listProd (fun y => 3 * y) ys) ^ 9 * (u0 + 3 * ys.length) := by
  intro ys
  induction ys with
  | nil =>
    intro u0 _ _
    simp [listProd]
  | cons y rest ih =>
    intro u0 hu0 hlb
    have hy : u0 + 3 ≤ y := by
      have h0 := hlb 0 (by simp)
      simp only [List.getElem_cons_zero] at h0; omega
    -- `(3*y + 1) * (3*(u0 + 3)) ≤ (3*(u0 + 3) + 1) * (3*y)` since `u0 + 3 ≤ y`:
    have hcomp : (3 * y + 1) * (3 * (u0 + 3)) ≤ (3 * (u0 + 3) + 1) * (3 * y) := by
      have h1 : 3 * y * (3 * (u0 + 3)) = 3 * (u0 + 3) * (3 * y) := by ac_rfl
      rw [Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.one_mul, h1]
      omega
    have hcomp9 : (3 * y + 1) ^ 9 * (3 * (u0 + 3)) ^ 9 ≤ (3 * (u0 + 3) + 1) ^ 9 * (3 * y) ^ 9 := by
      rw [← Nat.mul_pow, ← Nat.mul_pow]
      exact Nat.pow_le_pow_left hcomp 9
    have hstep := harmonic_step_pow9 (u0 + 3) (by omega)
    have hsub : u0 + 3 - 3 = u0 := by omega
    rw [hsub] at hstep
    -- Combine `hcomp9` and `hstep` to get `(3*y + 1)^9 * u0 ≤ (3*y)^9 * (u0 + 3)`:
    have hy_step : (3 * y + 1) ^ 9 * u0 ≤ (3 * y) ^ 9 * (u0 + 3) := by
      let A := (3 * y + 1) ^ 9
      let B := (3 * (u0 + 3)) ^ 9
      let C := (3 * (u0 + 3) + 1) ^ 9
      let D := (3 * y) ^ 9
      have hc9 : A * B ≤ C * D := hcomp9
      have hst : C * u0 ≤ B * (u0 + 3) := hstep
      have h1 : A * B * u0 ≤ C * D * u0 := Nat.mul_le_mul_right u0 hc9
      have h2 : D * (C * u0) ≤ D * (B * (u0 + 3)) := Nat.mul_le_mul_left D hst
      have h3 : B * (A * u0) ≤ B * (D * (u0 + 3)) := by
        calc B * (A * u0) = A * B * u0 := by ac_rfl
          _ ≤ C * D * u0 := h1
          _ = D * (C * u0) := by ac_rfl
          _ ≤ D * (B * (u0 + 3)) := h2
          _ = B * (D * (u0 + 3)) := by ac_rfl
      exact Nat.le_of_mul_le_mul_left h3 (Nat.pow_pos (by omega) : 0 < B)
    -- Apply IH to `rest` with base `u0 + 3`:
    have hrest_lb : ∀ (j : Nat) (hj : j < rest.length), (u0 + 3) + 3 * (j + 1) ≤ rest[j] := by
      intro j hj
      have h := hlb (j + 1) (by simp; omega)
      simp only [List.getElem_cons_succ] at h
      omega
    have hih := ih (u0 + 3) (by omega) hrest_lb
    simp only [listProd, List.length_cons]
    rw [Nat.mul_pow (3 * y + 1), Nat.mul_pow (3 * y)]
    let P1 := (3 * y + 1) ^ 9
    let P2 := (listProd (fun y => 3 * y + 1) rest) ^ 9
    let Q1 := (3 * y) ^ 9
    let Q2 := (listProd (fun y => 3 * y) rest) ^ 9
    have hmul : (P1 * u0) * (P2 * (u0 + 3)) ≤ (Q1 * (u0 + 3)) * (Q2 * (u0 + 3 + 3 * rest.length)) :=
      Nat.mul_le_mul hy_step hih
    have heq : u0 + 3 + 3 * rest.length = u0 + 3 * (rest.length + 1) := by omega
    rw [heq] at hmul
    have hL : (P1 * u0) * (P2 * (u0 + 3)) = (u0 + 3) * (P1 * P2 * u0) := by ac_rfl
    have hR : (Q1 * (u0 + 3)) * (Q2 * (u0 + 3 * (rest.length + 1))) =
        (u0 + 3) * (Q1 * Q2 * (u0 + 3 * (rest.length + 1))) := by ac_rfl
    rw [hL, hR] at hmul
    exact Nat.le_of_mul_le_mul_left hmul (by omega)

/-- Helper: `listProd (fun y => 3 * y) ys = 3 ^ ys.length * listProd id ys`. -/
private theorem listProd_three_mul (ys : List Nat) :
    listProd (fun y => 3 * y) ys = 3 ^ ys.length * listProd id ys := by
  induction ys with
  | nil => simp [listProd]
  | cons y ys ih =>
    simp only [listProd, id, List.length_cons, Nat.pow_succ, ih]; ac_rfl


private theorem cycle_3pow_lt_2pow_d {n L : Nat} (hn : n ≥ 1) (hL : L ≥ 1) (hcyc : iter T L n = n) :
    3 ^ oddCount L n < 2 ^ L := by
  have haff := affine_orbit_eq L n
  rw [hcyc] at haff
  have hApos := cycle_oddCount_pos hn hL hcyc
  -- Since `oddCount L n ≥ 1`, `pathConst L n ≥ 1`!
  have hpc_pos : ∀ k, oddCount k n ≥ 1 → 1 ≤ pathConst k n := by
    intro k; induction k with
    | zero => intro h; simp [oddCount] at h
    | succ k ih =>
      simp only [oddCount, pathConst]
      by_cases ho : iter T k n % 2 = 1
      · intro _; simp only [ho, ↓reduceIte]
        have : 1 ≤ 2 ^ k := pow2_pos_d k; omega
      · intro h; simp only [ho, ↓reduceIte, Nat.add_zero] at h ⊢
        exact ih h
  have hpc : 1 ≤ pathConst L n := hpc_pos L hApos
  have hlt : 3 ^ oddCount L n * n < 2 ^ L * n := by omega
  exact Nat.lt_of_mul_lt_mul_right hlt


end Part1

/-! ### Part 2: Pure-`Nat` Pell-Equation (`362^2 = 3 * 209^2 + 1`) Power-Saving Counting of ALL Global Future Minima (`O(X^{19/20})`) -/

section Part2

/-- `x` is a **global future minimum** under the shortcut Collatz map `T`: `x ≥ 2` and
    `iter T k x ≥ x` for EVERY `k : Nat`. -/
def IsGlobalFutureMin (x : Nat) : Prop :=
  2 ≤ x ∧ ∀ k : Nat, x ≤ iter T k x

/-- `x` is a global future minimum under the standard Collatz map `collatz`. -/
def IsStdGlobalFutureMin (x : Nat) : Prop :=
  2 ≤ x ∧ ∀ s : Nat, x ≤ iter collatz s x

/-- `x` never drops below `x / B` under `T` (`B * iter T k x ≥ x` for all `k`). -/
def NeverDropsBelowRatio (B x : Nat) : Prop :=
  2 ≤ x ∧ ∀ k : Nat, x ≤ B * iter T k x

/-- **HEADLINE THEOREM 2A — EXACT EQUIVALENCE (`collatzConjecture_iff_no_globalFutureMin`)**:
    The Collatz Conjecture holds IF AND ONLY IF there are NO global future minima! -/
theorem collatzConjecture_iff_no_globalFutureMin :
    CollatzConjecture ↔ ∀ x : Nat, ¬ IsGlobalFutureMin x := by
  rw [collatz_iff_finite_stopping_time]
  constructor
  · intro hfst x ⟨hx2, hall⟩
    obtain ⟨k, hk⟩ := hfst x hx2
    have := hall k
    omega
  · intro hno x hx2
    apply Classical.byContradiction
    intro hne
    apply hno x
    refine ⟨hx2, fun k => ?_⟩
    by_cases hle : x ≤ iter T k x
    · exact hle
    · exact False.elim (hne ⟨k, by omega⟩)

/-- Every standard global future minimum is a shortcut global future minimum. -/
theorem isGlobalFutureMin_of_std {x : Nat} (h : IsStdGlobalFutureMin x) :
    IsGlobalFutureMin x := by
  refine ⟨h.1, fun k => ?_⟩
  obtain ⟨s, hs⟩ := iter_T_eq_iter_collatz k x
  rw [← hs]
  exact h.2 s

/-- **HEADLINE THEOREM 2B — UNIVERSAL SUBSUMPTION OF CYCLES, COUNTEREXAMPLES, AND DIVERGENT TOWERS**: -/
theorem minimalCounterexample_isGlobalFutureMin {x : Nat} (h : IsMinimalCounterexample x) :
    IsGlobalFutureMin x :=
  ⟨h.1, minimal_counterexample_never_descends h⟩

theorem nontrivialCycleMin_isGlobalFutureMin {n L n_min : Nat}
    (hn : n ≥ 3) (hL : L ≥ 1) (hcyc : iter T L n = n)
    (hmin_all : ∀ j, n_min ≤ iter T j n) (hmin_att : ∃ j0, iter T j0 n = n_min) :
    IsGlobalFutureMin n_min := by
  obtain ⟨j0, hj0⟩ := hmin_att
  have hge2 : 2 ≤ n_min := by
    by_cases hle1 : n_min ≤ 1
    · exfalso
      have hpos : n_min ≥ 1 := by rw [← hj0]; exact iter_T_pos j0 (by omega)
      have h1 : n_min = 1 := by omega
      have hreach : ReachesOne n := ⟨j0, by rw [hj0, h1]⟩
      obtain ⟨k, hk⟩ := hreach
      have hcyc_mul : ∀ r, iter T (r * L) n = n := by
        intro r; induction r with
        | zero => simp [iter]
        | succ r ihr => rw [Nat.succ_mul, iter_add, ihr, hcyc]
      have hiter1 : ∀ d, iter T d 1 = 1 ∨ iter T d 1 = 2 := by
        intro d; induction d with
        | zero => exact Or.inl rfl
        | succ d ihd =>
          rw [iter_succ_right]
          rcases ihd with h1' | h2'
          · rw [h1', T_one]; exact Or.inr rfl
          · rw [h2', T_two]; exact Or.inl rfl
      have hm_le : k ≤ k * L := Nat.le_mul_of_pos_right k hL
      have hsplit : iter T (k * L) n = iter T (k * L - k) (iter T k n) := by
        rw [← iter_add, Nat.add_sub_cancel' hm_le]
      rw [hcyc_mul k, hk] at hsplit
      have hn12 : n = 1 ∨ n = 2 := hsplit ▸ hiter1 (k * L - k)
      omega
    · omega
  refine ⟨hge2, fun k => ?_⟩
  conv => rhs; rw [← hj0]
  rw [← iter_add]
  exact hmin_all (j0 + k)

theorem divergentFutureMin_isGlobalFutureMin {n t : Nat}
    (hge2 : 2 ≤ iter T t n) (hfut : ∀ j, j ≥ t → iter T t n ≤ iter T j n) :
    IsGlobalFutureMin (iter T t n) := by
  refine ⟨hge2, fun k => ?_⟩
  rw [← iter_add]
  exact hfut (t + k) (by omega)

/-- Exact finite-horizon product bound along any orbit staying `≥ M` for the first `K` steps:
    `2^K * (3*M)^(oddCount K x) * iter T K x ≤ 3^(oddCount K x) * (3*M + 1)^(oddCount K x) * x`. -/
theorem orbit_prod_upper_of_floor {x M K : Nat} (_hM : 1 ≤ M)
    (hfloor : ∀ j, j < K → M ≤ iter T j x) :
    2 ^ K * (3 * M) ^ oddCount K x * iter T K x ≤
      3 ^ oddCount K x * (3 * M + 1) ^ oddCount K x * x := by
  induction K with
  | zero => simp [iter, oddCount]
  | succ k ih =>
    have hprev := ih (fun j hj => hfloor j (by omega))
    have hxk : M ≤ iter T k x := hfloor k (Nat.lt_succ_self k)
    rw [Nat.pow_succ 2 k, iter_succ_right, oddCount]
    by_cases hodd : iter T k x % 2 = 1
    · simp only [hodd, ↓reduceIte]
      rw [Nat.pow_succ (3 * M), Nat.pow_succ 3, Nat.pow_succ (3 * M + 1), T_odd hodd]
      have h2T : 2 * ((3 * iter T k x + 1) / 2) = 3 * iter T k x + 1 := by omega
      have hstep : (3 * M) * (3 * iter T k x + 1) ≤ (3 * (3 * M + 1)) * iter T k x := by
        rw [Nat.mul_add, Nat.mul_one, Nat.mul_add, Nat.mul_one, Nat.add_mul]
        have h1 : 3 * M * (3 * iter T k x) = 3 * (3 * M) * iter T k x := by ac_rfl
        omega
      have hmul := Nat.mul_le_mul hprev hstep
      have hL : 2 ^ k * (3 * M) ^ oddCount k x * iter T k x * (3 * M * (3 * iter T k x + 1)) =
          iter T k x * (2 ^ k * 2 * ((3 * M) ^ oddCount k x * (3 * M)) * ((3 * iter T k x + 1) / 2)) := by
        have : 2 ^ k * 2 * ((3 * M) ^ oddCount k x * (3 * M)) * ((3 * iter T k x + 1) / 2) =
            2 ^ k * (3 * M) ^ oddCount k x * (3 * M) * (2 * ((3 * iter T k x + 1) / 2)) := by ac_rfl
        rw [this, h2T]; ac_rfl
      have hR : 3 ^ oddCount k x * (3 * M + 1) ^ oddCount k x * x * (3 * (3 * M + 1) * iter T k x) =
          iter T k x * (3 ^ oddCount k x * 3 * ((3 * M + 1) ^ oddCount k x * (3 * M + 1)) * x) := by ac_rfl
      rw [hL, hR] at hmul
      exact Nat.le_of_mul_le_mul_left hmul (by omega)
    · simp only [hodd, ↓reduceIte, Nat.add_zero]
      have hev : iter T k x % 2 = 0 := by omega
      rw [T_even hev]
      have h2T : 2 * (iter T k x / 2) = iter T k x := by omega
      have hL : 2 ^ k * 2 * (3 * M) ^ oddCount k x * (iter T k x / 2) =
          2 ^ k * (3 * M) ^ oddCount k x * (2 * (iter T k x / 2)) := by ac_rfl
      rw [hL, h2T]; exact hprev

private theorem oddCount_le_steps (K x : Nat) : oddCount K x ≤ K := by
  induction K with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [oddCount]
    split <;> omega

/-- **HEADLINE THEOREM 2C — ZERO-LOSS PURE-`Nat` PARITY LOWER BOUND (`neverDropsBelowRatio_oddCount_lb`)**:
    For EVERY `B ≥ 1`, `K ≥ 1`, and `x ≥ B * K` staying `≥ x / B` under `T`:
      `2 ^ (K + 1) < B * 3 ^ (oddCount K x + 1)`! -/
theorem neverDropsBelowRatio_oddCount_lb {B K x : Nat}
    (hB : 1 ≤ B) (hK : 1 ≤ K) (hx : B * K ≤ x) (hnd : NeverDropsBelowRatio B x) :
    2 ^ (K + 1) < B * 3 ^ (oddCount K x + 1) := by
  have hfloor : ∀ j, j < K → K ≤ iter T j x := by
    intro j _
    have hj := hnd.2 j
    have : B * K ≤ B * iter T j x := Nat.le_trans hx hj
    exact Nat.le_of_mul_le_mul_left this hB
  have hprod := orbit_prod_upper_of_floor hK hfloor
  have hbern := two_mul_pow_3K_add_one_lt K (oddCount K x) hK (oddCount_le_steps K x)
  have hK_bd := hnd.2 K
  have h1 : 2 ^ (K + 1) * (3 * K) ^ oddCount K x * x ≤
      B * 3 ^ oddCount K x * (2 * (3 * K + 1) ^ oddCount K x) * x := by
    rw [Nat.pow_succ]
    have hm1 := Nat.mul_le_mul_left (2 ^ K * 2 * (3 * K) ^ oddCount K x) hK_bd
    have hm2 := Nat.mul_le_mul_left (2 * B) hprod
    have e1 : 2 ^ K * 2 * (3 * K) ^ oddCount K x * (B * iter T K x) =
        2 * B * (2 ^ K * (3 * K) ^ oddCount K x * iter T K x) := by ac_rfl
    have e2 : 2 * B * (3 ^ oddCount K x * (3 * K + 1) ^ oddCount K x * x) =
        B * 3 ^ oddCount K x * (2 * (3 * K + 1) ^ oddCount K x) * x := by ac_rfl
    rw [e1] at hm1; rw [e2] at hm2
    exact Nat.le_trans hm1 hm2
  have h2 : B * 3 ^ oddCount K x * (2 * (3 * K + 1) ^ oddCount K x) * x <
      B * 3 ^ oddCount K x * (3 * (3 * K) ^ oddCount K x) * x := by
    have hxpos : 0 < x := by have := Nat.mul_pos hB hK; omega
    have hpre : 0 < B * 3 ^ oddCount K x := Nat.mul_pos hB (pow3_pos_d _)
    exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hbern hpre) hxpos
  have h3 := Nat.lt_of_le_of_lt h1 h2
  have eR : B * 3 ^ oddCount K x * (3 * (3 * K) ^ oddCount K x) * x =
      (B * 3 ^ (oddCount K x + 1)) * (3 * K) ^ oddCount K x * x := by
    rw [Nat.pow_succ]; ac_rfl
  rw [eR] at h3
  have hfac : 0 < (3 * K) ^ oddCount K x * x :=
    Nat.mul_pos (Nat.pow_pos (by omega)) (by have := Nat.mul_pos hB hK; omega)
  have eL' : 2 ^ (K + 1) * (3 * K) ^ oddCount K x * x = 2 ^ (K + 1) * ((3 * K) ^ oddCount K x * x) := by ac_rfl
  have eR' : B * 3 ^ (oddCount K x + 1) * (3 * K) ^ oddCount K x * x =
      (B * 3 ^ (oddCount K x + 1)) * ((3 * K) ^ oddCount K x * x) := by ac_rfl
  rw [eL', eR'] at h3
  exact Nat.lt_of_mul_lt_mul_right h3

theorem globalFutureMin_oddCount_lb {K x : Nat} (hK : 1 ≤ K) (hx : K ≤ x) (hg : IsGlobalFutureMin x) :
    2 ^ (K + 1) < 3 ^ (oddCount K x + 1) := by
  have h := neverDropsBelowRatio_oddCount_lb (B := 1) (by decide) hK (by simpa using hx)
    ⟨hg.1, fun k => by simpa using hg.2 k⟩
  simpa using h

/-- **EXACT PURE-`Nat` 2-ADIC GENERATING IDENTITY (`sumRange_pow_oddCount_nat`)**:
    By 5-line induction using Terras's `parityBit_flip_at_pow2`, for ALL `K, A, D : Nat`:
      `∑_{r < 2^K} A^(oddCount K r) * D^(K - oddCount K r) = (A + D)^K`! -/
theorem sumRange_pow_oddCount_nat (K A D : Nat) :
    sumRange (2 ^ K) (fun r => A ^ oddCount K r * D ^ (K - oddCount K r)) = (A + D) ^ K := by
  induction K with
  | zero => simp [sumRange, oddCount]
  | succ k ih =>
    have hsplit : ∀ N (f : Nat → Nat), sumRange (N + N) f = sumRange N f + sumRange N (fun r => f (N + r)) := by
      intro N f
      have hadd : ∀ b, sumRange (N + b) f = sumRange N f + sumRange b (fun r => f (N + r)) := by
        intro b; induction b with
        | zero => simp [sumRange]
        | succ b ihb => rw [← Nat.add_assoc, sumRange, ihb, sumRange, Nat.add_assoc]
      exact hadd N
    have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    rw [h2, hsplit (2 ^ k)]
    have hsum_add : ∀ N (f g : Nat → Nat), sumRange N f + sumRange N g = sumRange N (fun r => f r + g r) := by
      intro N f g; induction N with
      | zero => rfl
      | succ N ihN => simp only [sumRange, ← ihN]; omega
    rw [hsum_add]
    have hpair : ∀ r, r < 2 ^ k →
        A ^ oddCount (k + 1) r * D ^ (k + 1 - oddCount (k + 1) r) +
        A ^ oddCount (k + 1) (2 ^ k + r) * D ^ (k + 1 - oddCount (k + 1) (2 ^ k + r)) =
        (A + D) * (A ^ oddCount k r * D ^ (k - oddCount k r)) := by
      intro r _
      have hsh : oddCount k (2 ^ k + r) = oddCount k r := by
        have h := oddCount_shift k r 1
        rw [Nat.one_mul, Nat.add_comm r (2 ^ k)] at h
        exact h
      have hflip := parityBit_flip_at_pow2 k r
      rw [Nat.add_comm r (2 ^ k)] at hflip
      have hle : oddCount k r ≤ k := oddCount_le_steps k r
      simp only [oddCount, hsh]
      by_cases hodd : iter T k r % 2 = 1
      · have hbit1 : parityBit (iter T k r) = true := (parityBit_true_iff _).mpr hodd
        rw [hbit1] at hflip
        have hev2 : iter T k (2 ^ k + r) % 2 = 0 := (parityBit_false_iff _).mp hflip
        have hno2 : ¬ (iter T k (2 ^ k + r) % 2 = 1) := by omega
        simp only [hodd, hno2, ↓reduceIte, Nat.add_zero]
        have hs1 : k + 1 - (oddCount k r + 1) = k - oddCount k r := by omega
        have hs2 : k + 1 - oddCount k r = (k - oddCount k r) + 1 := by omega
        rw [hs1, hs2, Nat.pow_succ A, Nat.pow_succ D]
        rw [Nat.add_mul]; ac_rfl
      · have hev1 : iter T k r % 2 = 0 := by omega
        have hbit1 : parityBit (iter T k r) = false := (parityBit_false_iff _).mpr hev1
        rw [hbit1] at hflip
        have hodd2 : iter T k (2 ^ k + r) % 2 = 1 := (parityBit_true_iff _).mp hflip
        simp only [hodd, hodd2, ↓reduceIte, Nat.add_zero]
        have hs1 : k + 1 - oddCount k r = (k - oddCount k r) + 1 := by omega
        have hs2 : k + 1 - (oddCount k r + 1) = k - oddCount k r := by omega
        rw [hs1, hs2, Nat.pow_succ A, Nat.pow_succ D]
        rw [Nat.add_mul]; ac_rfl
    have hcongr : ∀ N (f g : Nat → Nat), (∀ r, r < N → f r = g r) → sumRange N f = sumRange N g := by
      intro N f g h; induction N with
      | zero => rfl
      | succ N ihN => simp only [sumRange, ihN (fun r hr => h r (by omega)), h N (by omega)]
    have hconst : ∀ N c (f : Nat → Nat), sumRange N (fun r => c * f r) = c * sumRange N f := by
      intro N c f; induction N with
      | zero => simp [sumRange]
      | succ N ihN => simp only [sumRange, ihN, Nat.mul_add]
    rw [hcongr (2 ^ k) _ _ hpair, hconst, ih, Nat.pow_succ, Nat.mul_comm]

open Classical in
/-- Counting residues `< 2^K` satisfying a predicate `Q`. -/
private noncomputable def countModPow2 (K : Nat) (Q : Nat → Prop) : Nat :=
  sumRange (2 ^ K) (fun r => if Q r then 1 else 0)

open Classical in
/-- Bridge from `countPred P X` to `countModPow2 K Q` plus small-`x` cutoff `Mcut`:
    if every `x` with `Mcut ≤ x ≤ X` and `P x` satisfies `Q (x % 2^K)`, and `X < q * 2^K`, then
    `countPred P X ≤ Mcut + q * countModPow2 K Q`! -/
private theorem countPred_le_cutoff_add_modPow2 {P Q : Nat → Prop} {X K q Mcut : Nat}
    (hX_lt : X < q * 2 ^ K)
    (himp : ∀ x, Mcut ≤ x → x ≤ X → P x → Q (x % 2 ^ K)) :
    countPred P X ≤ Mcut + q * countModPow2 K Q := by
  -- First split `countPred P X ≤ Mcut + countPred (fun x => Mcut ≤ x ∧ P x) X`:
  have hsplit : ∀ N, countPred P N ≤ Mcut + countPred (fun x => Mcut ≤ x ∧ P x) N := by
    intro N; induction N with
    | zero => simp [countPred]
    | succ N ih =>
      simp only [countPred]
      by_cases hlt : N + 1 < Mcut
      · -- countPred P (N+1) ≤ N + 1 < Mcut directly!
        have hle_N : ∀ M, countPred P M ≤ M := by
          intro M; induction M with
          | zero => exact Nat.le_refl 0
          | succ M ihM => simp only [countPred]; split <;> omega
        have := hle_N (N + 1)
        simp only [countPred] at this
        omega
      · by_cases hp : P (N + 1)
        · have hge : Mcut ≤ N + 1 := by omega
          simp only [hp, hge, and_self, ↓reduceIte]; omega
        · simp only [hp, and_false, ↓reduceIte, Nat.add_zero]; omega
  -- Next bound `countPred (fun x => Mcut ≤ x ∧ P x) X ≤ countPred (fun x => Q (x % 2^K)) X`:
  have hmono : countPred (fun x => Mcut ≤ x ∧ P x) X ≤ countPred (fun x => Q (x % 2 ^ K)) X :=
    countPred_mono_pred X (fun m _ hmX ⟨hmM, hpm⟩ => himp m hmM hmX hpm)
  -- Finally bound `countPred (fun x => Q (x % 2^K)) X ≤ q * countModPow2 K Q` since `X < q * 2^K`!
  have hper : ∀ t, countPred (fun x => Q (x % 2 ^ K)) (t * 2 ^ K) = t * countModPow2 K Q := by
    intro t
    induction t with
    | zero => simp [countPred]
    | succ t iht =>
      have hstep : ∀ d, d ≤ 2 ^ K →
          countPred (fun x => Q (x % 2 ^ K)) (t * 2 ^ K + d) =
          countPred (fun x => Q (x % 2 ^ K)) (t * 2 ^ K) +
            sumRange d (fun r => if Q ((r + 1) % 2 ^ K) then 1 else 0) := by
        intro d; induction d with
        | zero => intro _; simp [sumRange]
        | succ d ihd =>
          intro hd
          rw [← Nat.add_assoc, countPred, ihd (by omega), sumRange]
          have hmod : (t * 2 ^ K + d + 1) % 2 ^ K = (d + 1) % 2 ^ K := by
            rw [show t * 2 ^ K + d + 1 = (d + 1) + t * 2 ^ K by omega, Nat.add_mul_mod_self_right]
          rw [hmod]; omega
      -- Compare `sumRange (2^K) (fun r => if Q ((r + 1) % 2^K) then 1 else 0)` with `countModPow2 K Q`:
      have hrot : sumRange (2 ^ K) (fun r => if Q ((r + 1) % 2 ^ K) then 1 else 0) = countModPow2 K Q := by
        unfold countModPow2
        have hpos : 1 ≤ 2 ^ K := pow2_pos_d K
        have h1 : ∀ m, m < 2 ^ K →
            sumRange m (fun r => if Q ((r + 1) % 2 ^ K) then 1 else 0) =
            sumRange m (fun r => if Q (r + 1) then 1 else 0) := by
          intro m; induction m with
          | zero => intro _; rfl
          | succ m ihm =>
            intro hm
            rw [sumRange, sumRange, ihm (by omega), Nat.mod_eq_of_lt hm]
        have h2 : ∀ m (f : Nat → Nat), sumRange (m + 1) f = f 0 + sumRange m (fun r => f (r + 1)) := by
          intro m f; induction m with
          | zero => simp [sumRange]
          | succ m ihm => rw [sumRange, ihm, sumRange]; omega
        have heq : 2 ^ K = (2 ^ K - 1) + 1 := by omega
        have hR : sumRange (2 ^ K) (fun r => if Q r then 1 else 0) =
            (if Q 0 then 1 else 0) + sumRange (2 ^ K - 1) (fun r => if Q (r + 1) then 1 else 0) := by
          conv => lhs; arg 1; rw [heq]
          exact h2 (2 ^ K - 1) (fun r => if Q r then 1 else 0)
        rw [hR]
        conv => lhs; arg 1; rw [heq]
        rw [sumRange, h1 (2 ^ K - 1) (by omega), ← heq, Nat.mod_self]
        omega
      rw [Nat.succ_mul, hstep (2 ^ K) (Nat.le_refl _), iht, hrot, Nat.succ_mul]
  have hle_q : countPred (fun x => Q (x % 2 ^ K)) X ≤ q * countModPow2 K Q := by
    rw [← hper q]
    exact countPred_mono_bound _ (Nat.le_of_lt hX_lt)
  exact Nat.le_trans (hsplit X) (Nat.add_le_add_left (Nat.le_trans hmono hle_q) Mcut)

open Classical in
/-- Generic Markov/Chernoff helper for `countModPow2`: avoids `Decidable` instance mismatches! -/
private theorem countModPow2_mul_le {K c : Nat} {Q : Nat → Prop} {g : Nat → Nat}
    (hterm : ∀ r, r < 2 ^ K → Q r → c ≤ g r) :
    c * countModPow2 K Q ≤ sumRange (2 ^ K) g := by
  unfold countModPow2
  have hconst : ∀ N (f : Nat → Nat), c * sumRange N f = sumRange N (fun r => c * f r) := by
    intro N f; induction N with
    | zero => simp [sumRange]
    | succ N ihN => simp only [sumRange, Nat.mul_add, ihN]
  have hmono : ∀ N (f₁ f₂ : Nat → Nat), (∀ r, r < N → f₁ r ≤ f₂ r) → sumRange N f₁ ≤ sumRange N f₂ := by
    intro N f₁ f₂ h; induction N with
    | zero => exact Nat.le_refl 0
    | succ N ihN => simp only [sumRange]; exact Nat.add_le_add (ihN fun r hr => h r (by omega)) (h N (by omega))
  rw [hconst]
  apply hmono
  intro r hr
  by_cases hq : Q r
  · simp only [hq, ↓reduceIte, Nat.mul_one]; exact hterm r hr hq
  · simp only [hq, ↓reduceIte, Nat.mul_zero]; exact Nat.zero_le _

/-- **PURE-`Nat` PELL-EQUATION (`362^2 = 3 * 209^2 + 1`) RESIDUE COUNT BOUND (`countModPow2_pell_pow10_le`)**:
    For EVERY `m : Nat` (`K = 2 * m`) and EVERY `B ≥ 1` with `s = Nat.sqrt B + 1` (`B < s^2`):
      `(countModPow2 (2 * m) (fun r => 2 ^ (2 * m + 1) < B * 3 ^ (oddCount (2 * m) r + 1))) ^ 10 ≤
        244 * s ^ 10 * 2 ^ (19 * m)`! -/
theorem countModPow2_pell_pow10_le (m B : Nat) :
    let s := Nat.sqrt B + 1
    let S := countModPow2 (2 * m) (fun r => 2 ^ (2 * m + 1) < B * 3 ^ (oddCount (2 * m) r + 1))
    S ^ 10 ≤ 244 * s ^ 10 * 2 ^ (19 * m) := by
  intro s S
  have hB_lt_s2 : B < s * s := by
    dsimp only [s]; exact Nat.lt_succ_sqrt B
  have hpell : 3 * 209 ^ 2 < 362 ^ 2 := by decide
  have h571 : 571 ^ 20 < 2 ^ 29 * 209 ^ 20 := by decide
  have h362 : 362 ^ 10 < 244 * 209 ^ 10 := by decide
  -- For every `r < 2^(2*m)` with `2^(2m+1) < B * 3^(b+1)`, prove `2^m * 209^(b+1) < s * 362^(b+1)`:
  have hpt : ∀ r, 2 ^ (2 * m + 1) < B * 3 ^ (oddCount (2 * m) r + 1) →
      2 ^ m * 209 ^ (oddCount (2 * m) r + 1) < s * 362 ^ (oddCount (2 * m) r + 1) := by
    intro r hr
    let b := oddCount (2 * m) r
    apply nat_lt_of_pow_lt (by decide : 1 ≤ 2)
    rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul]
    have h1 : 2 ^ (m * 2) * 209 ^ ((b + 1) * 2) ≤ 2 ^ (2 * m + 1) * 209 ^ ((b + 1) * 2) := by
      apply Nat.mul_le_mul_right
      exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
    have h2 : 2 ^ (2 * m + 1) * 209 ^ ((b + 1) * 2) < B * 3 ^ (b + 1) * 209 ^ ((b + 1) * 2) :=
      Nat.mul_lt_mul_of_pos_right hr (Nat.pow_pos (by decide))
    have h3 : B * 3 ^ (b + 1) * 209 ^ ((b + 1) * 2) ≤ s ^ 2 * 362 ^ ((b + 1) * 2) := by
      have hs2 : B ≤ s ^ 2 := by rw [Nat.pow_succ, Nat.pow_one]; exact Nat.le_of_lt hB_lt_s2
      have h3p : 3 ^ (b + 1) * 209 ^ ((b + 1) * 2) ≤ 362 ^ ((b + 1) * 2) := by
        rw [Nat.mul_comm (b + 1) 2, Nat.pow_mul, Nat.pow_mul, ← Nat.mul_pow]
        exact Nat.pow_le_pow_left (Nat.le_of_lt hpell) (b + 1)
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul hs2 h3p
    exact Nat.lt_of_le_of_lt h1 (Nat.lt_of_lt_of_le h2 h3)
  -- Sum over all `r < 2^(2*m)`: `2^m * 209^(2m+1) * S ≤ 362 * s * 571^(2m)`!
  have hsum_le : 2 ^ m * 209 ^ (2 * m + 1) * S ≤ 362 * s * 571 ^ (2 * m) := by
    have hgen := sumRange_pow_oddCount_nat (2 * m) 362 209
    have h571_eq : 362 + 209 = 571 := rfl
    rw [h571_eq] at hgen
    have hconst : ∀ N c (f : Nat → Nat), sumRange N (fun r => c * f r) = c * sumRange N f := by
      intro N c f; induction N with
      | zero => simp [sumRange]
      | succ N ihN => simp only [sumRange, ihN, Nat.mul_add]
    have hs := countModPow2_mul_le (K := 2 * m) (c := 2 ^ m * 209 ^ (2 * m + 1))
      (Q := fun r => 2 ^ (2 * m + 1) < B * 3 ^ (oddCount (2 * m) r + 1))
      (g := fun r => 362 * s * (362 ^ oddCount (2 * m) r * 209 ^ (2 * m - oddCount (2 * m) r)))
      (fun r _ hr => by
        have hp := Nat.le_of_lt (hpt r hr)
        have hle : oddCount (2 * m) r ≤ 2 * m := oddCount_le_steps (2 * m) r
        have hmul := Nat.mul_le_mul_right (209 ^ (2 * m - oddCount (2 * m) r)) hp
        have hL : 2 ^ m * 209 ^ (oddCount (2 * m) r + 1) * 209 ^ (2 * m - oddCount (2 * m) r) =
            2 ^ m * 209 ^ (2 * m + 1) := by rw [Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega
        have hR : s * 362 ^ (oddCount (2 * m) r + 1) * 209 ^ (2 * m - oddCount (2 * m) r) =
            362 * s * (362 ^ oddCount (2 * m) r * 209 ^ (2 * m - oddCount (2 * m) r)) := by
          rw [Nat.pow_succ]; ac_rfl
        rwa [hL, hR] at hmul)
    rw [hconst, hgen] at hs
    exact hs
  -- Raise `hsum_le` to the 10th power and cancel `2^(10*m) * 209^(20*m + 10)`:
  have hpow10 := Nat.pow_le_pow_left hsum_le 10
  rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, Nat.mul_pow,
      ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul] at hpow10
  have h571_m : 571 ^ (2 * m * 10) ≤ 2 ^ (29 * m) * 209 ^ (20 * m) := by
    have e1 : 2 * m * 10 = 20 * m := by omega
    rw [e1, Nat.pow_mul, Nat.pow_mul, Nat.pow_mul, ← Nat.mul_pow]
    exact Nat.pow_le_pow_left (Nat.le_of_lt h571) m
  have hfac : 0 < 2 ^ (10 * m) * 209 ^ (20 * m + 10) :=
    Nat.mul_pos (pow2_pos_d _) (Nat.pow_pos (by decide))
  have hL_eq : 2 ^ (m * 10) * 209 ^ ((2 * m + 1) * 10) * S ^ 10 =
      (2 ^ (10 * m) * 209 ^ (20 * m + 10)) * S ^ 10 := by
    have e1 : m * 10 = 10 * m := by omega
    have e2 : (2 * m + 1) * 10 = 20 * m + 10 := by omega
    rw [e1, e2]
  have hR_le : 362 ^ 10 * s ^ 10 * 571 ^ (2 * m * 10) ≤
      (2 ^ (10 * m) * 209 ^ (20 * m + 10)) * (244 * s ^ 10 * 2 ^ (19 * m)) := by
    have hm := Nat.mul_le_mul (Nat.mul_le_mul_right (s ^ 10) (Nat.le_of_lt h362)) h571_m
    have eR : 244 * 209 ^ 10 * s ^ 10 * (2 ^ (29 * m) * 209 ^ (20 * m)) =
        (2 ^ (10 * m) * 209 ^ (20 * m + 10)) * (244 * s ^ 10 * 2 ^ (19 * m)) := by
      have e2 : 2 ^ (29 * m) = 2 ^ (10 * m) * 2 ^ (19 * m) := by
        rw [← Nat.pow_add]; congr 1; omega
      have e209 : 209 ^ (20 * m + 10) = 209 ^ (20 * m) * 209 ^ 10 := Nat.pow_add 209 (20 * m) 10
      rw [e2, e209]; ac_rfl
    rwa [eR] at hm
  rw [hL_eq] at hpow10
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans hpow10 hR_le) hfac

/-- Elementary helper: for EVERY `X ≥ 1`, there exists `m : Nat` with `2^(2*m) ≤ X < 4 * 2^(2*m)`. -/
private theorem exists_even_pow2_sandwich {X : Nat} (hX : 1 ≤ X) :
    ∃ m : Nat, 2 ^ (2 * m) ≤ X ∧ X < 4 * 2 ^ (2 * m) := by
  have hex : ∃ k : Nat, X < 4 * 2 ^ (2 * k) := by
    refine ⟨X, ?_⟩
    have h1 : X < 2 ^ X := by
      induction X with
      | zero => omega
      | succ n ih =>
        by_cases hn0 : n = 0
        · subst hn0; decide
        · rw [Nat.pow_succ]; have := ih (by omega); omega
    have h2 : 2 ^ X ≤ 2 ^ (2 * X) := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
    omega
  have hmin : ∀ N, (∃ k, k ≤ N ∧ X < 4 * 2 ^ (2 * k)) → ∃ m, 2 ^ (2 * m) ≤ X ∧ X < 4 * 2 ^ (2 * m) := by
    intro N; induction N with
    | zero =>
      intro ⟨k, hk, hlt⟩
      have hk0 : k = 0 := by omega
      subst hk0; exact ⟨0, by simpa using hX, hlt⟩
    | succ N ih =>
      intro ⟨k, hk, hlt⟩
      by_cases hprev : ∃ k', k' ≤ N ∧ X < 4 * 2 ^ (2 * k')
      · exact ih hprev
      · have hkeq : k = N + 1 := by
          by_cases hle : k ≤ N
          · exact absurd ⟨k, hle, hlt⟩ hprev
          · omega
        subst hkeq
        refine ⟨N + 1, ?_, hlt⟩
        have hnot : ¬ (X < 4 * 2 ^ (2 * N)) := fun h => hprev ⟨N, Nat.le_refl N, h⟩
        have h4 : 4 * 2 ^ (2 * N) = 2 ^ (2 * (N + 1)) := by
          rw [show 2 * (N + 1) = 2 * N + 2 by omega, Nat.pow_add]; ac_rfl
        omega
  obtain ⟨k0, hk0⟩ := hex
  exact hmin k0 ⟨k0, Nat.le_refl k0, hk0⟩

/-- Elementary helper: `(a + b) ^ k ≤ 2 ^ k * (a ^ k + b ^ k)` for all `a, b, k : Nat`. -/
private theorem add_pow_le_two_pow_sum (a b k : Nat) :
    (a + b) ^ k ≤ 2 ^ k * (a ^ k + b ^ k) := by
  by_cases hab : a ≤ b
  · have h1 : a + b ≤ 2 * b := by omega
    calc (a + b) ^ k ≤ (2 * b) ^ k := Nat.pow_le_pow_left h1 k
      _ = 2 ^ k * b ^ k := Nat.mul_pow 2 b k
      _ ≤ 2 ^ k * (a ^ k + b ^ k) := Nat.mul_le_mul_left _ (by omega)
  · have h1 : a + b ≤ 2 * a := by omega
    calc (a + b) ^ k ≤ (2 * a) ^ k := Nat.pow_le_pow_left h1 k
      _ = 2 ^ k * a ^ k := Nat.mul_pow 2 a k
      _ ≤ 2 ^ k * (a ^ k + b ^ k) := Nat.mul_le_mul_left _ (by omega)

/-- Elementary helper: `2 * m ≤ 2 ^ m` for every `m : Nat` (`m ≥ 1` or `m = 0`). -/
private theorem two_mul_le_pow2 (m : Nat) : 2 * m ≤ 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0; decide
    · rw [Nat.pow_succ]; omega

/-- **HEADLINE THEOREM 2D — UNCONDITIONAL PURE-`Nat` POWER-SAVING BOUND ON ALL GLOBAL FUTURE MINIMA
    (`countPred_globalFutureMin_pow20_le`)**:
    ZERO `EReal`, ZERO `eln`, ZERO `rpow`, ZERO Stirling — using ONLY the Pell equation
    `362^2 = 3 * 209^2 + 1`, for **EVERY `X ≥ 1`**:
      `(countPred IsGlobalFutureMin X) ^ 20 ≤ 2 ^ 76 * X ^ 19`!
    Simultaneously bounds ALL nontrivial cycle minima, ALL minimal counterexamples, and ALL
    divergent orbit future-minima tower elements `≤ X` by `O(X^{19/20})`! -/
theorem countPred_globalFutureMin_pow20_le (X : Nat) (hX : 1 ≤ X) :
    (countPred IsGlobalFutureMin X) ^ 20 ≤ 2 ^ 76 * X ^ 19 := by
  obtain ⟨m, hm_le, hm_lt⟩ := exists_even_pow2_sandwich hX
  by_cases hm0 : m = 0
  · subst hm0
    have hX3 : X ≤ 3 := by simp at hm_lt; omega
    have hle : countPred IsGlobalFutureMin X ≤ X := by
      have aux : ∀ N, countPred IsGlobalFutureMin N ≤ N := by
        intro N; induction N with
        | zero => exact Nat.le_refl 0
        | succ N ih => simp only [countPred]; split <;> omega
      exact aux X
    have h1 : (countPred IsGlobalFutureMin X) ^ 20 ≤ 3 ^ 20 :=
      Nat.pow_le_pow_left (Nat.le_trans hle hX3) 20
    have h2 : 3 ^ 20 ≤ 2 ^ 76 := by decide
    have h3 : 2 ^ 76 ≤ 2 ^ 76 * X ^ 19 := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
    exact Nat.le_trans h1 (Nat.le_trans h2 h3)
  · have hm1 : 1 ≤ m := by omega
    let K := 2 * m
    have hK1 : 1 ≤ K := by dsimp only [K]; omega
    let Q : Nat → Prop := fun r => 2 ^ (K + 1) < 3 ^ (oddCount K r + 1)
    have hcnt := countPred_le_cutoff_add_modPow2 (P := IsGlobalFutureMin) (Q := Q) (q := 4)
      (Mcut := K) hm_lt (fun x hxK _ hxg => by
        dsimp only [Q]
        rw [oddCount_mod K x]
        exact globalFutureMin_oddCount_lb hK1 hxK hxg)
    let S := countModPow2 K Q
    have hS10_tight : S ^ 10 ≤ 244 * 2 ^ (19 * m) := by
      -- Literally `B = 1 ≤ 1^2`! Reuse `hpt` with `s = 1` in 8 lines:
      have hpell : 3 * 209 ^ 2 < 362 ^ 2 := by decide
      have h571 : 571 ^ 20 < 2 ^ 29 * 209 ^ 20 := by decide
      have h362 : 362 ^ 10 < 244 * 209 ^ 10 := by decide
      have hpt : ∀ r, 2 ^ (2 * m + 1) < 3 ^ (oddCount (2 * m) r + 1) →
          2 ^ m * 209 ^ (oddCount (2 * m) r + 1) < 362 ^ (oddCount (2 * m) r + 1) := by
        intro r hr
        let b := oddCount (2 * m) r
        apply nat_lt_of_pow_lt (by decide : 1 ≤ 2)
        rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul]
        have h1 : 2 ^ (m * 2) * 209 ^ ((b + 1) * 2) ≤ 2 ^ (2 * m + 1) * 209 ^ ((b + 1) * 2) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega))
        have h2 : 2 ^ (2 * m + 1) * 209 ^ ((b + 1) * 2) < 3 ^ (b + 1) * 209 ^ ((b + 1) * 2) :=
          Nat.mul_lt_mul_of_pos_right hr (Nat.pow_pos (by decide))
        have h3 : 3 ^ (b + 1) * 209 ^ ((b + 1) * 2) ≤ 362 ^ ((b + 1) * 2) := by
          rw [Nat.mul_comm (b + 1) 2, Nat.pow_mul, Nat.pow_mul, ← Nat.mul_pow]
          exact Nat.pow_le_pow_left (Nat.le_of_lt hpell) (b + 1)
        exact Nat.lt_of_le_of_lt h1 (Nat.lt_of_lt_of_le h2 h3)
      have hsum_le : 2 ^ m * 209 ^ (2 * m + 1) * S ≤ 362 * 571 ^ (2 * m) := by
        have hgen := sumRange_pow_oddCount_nat (2 * m) 362 209
        have h571_eq : 362 + 209 = 571 := rfl
        rw [h571_eq] at hgen
        have hconst : ∀ N c (f : Nat → Nat), sumRange N (fun r => c * f r) = c * sumRange N f := by
          intro N c f; induction N with
          | zero => simp [sumRange]
          | succ N ihN => simp only [sumRange, ihN, Nat.mul_add]
        have hs := countModPow2_mul_le (K := 2 * m) (c := 2 ^ m * 209 ^ (2 * m + 1)) (Q := Q)
          (g := fun r => 362 * (362 ^ oddCount (2 * m) r * 209 ^ (2 * m - oddCount (2 * m) r)))
          (fun r _ hr => by
            have hp := Nat.le_of_lt (hpt r hr)
            have hle : oddCount (2 * m) r ≤ 2 * m := oddCount_le_steps (2 * m) r
            have hmul := Nat.mul_le_mul_right (209 ^ (2 * m - oddCount (2 * m) r)) hp
            have hL : 2 ^ m * 209 ^ (oddCount (2 * m) r + 1) * 209 ^ (2 * m - oddCount (2 * m) r) =
                2 ^ m * 209 ^ (2 * m + 1) := by rw [Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega
            have hR : 362 ^ (oddCount (2 * m) r + 1) * 209 ^ (2 * m - oddCount (2 * m) r) =
                362 * (362 ^ oddCount (2 * m) r * 209 ^ (2 * m - oddCount (2 * m) r)) := by
              rw [Nat.pow_succ]; ac_rfl
            rwa [hL, hR] at hmul)
        rw [hconst, hgen] at hs
        exact hs
      have hpow10 := Nat.pow_le_pow_left hsum_le 10
      rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul] at hpow10
      have h571_m : 571 ^ (2 * m * 10) ≤ 2 ^ (29 * m) * 209 ^ (20 * m) := by
        have e1 : 2 * m * 10 = 20 * m := by omega
        rw [e1, Nat.pow_mul, Nat.pow_mul, Nat.pow_mul, ← Nat.mul_pow]
        exact Nat.pow_le_pow_left (Nat.le_of_lt h571) m
      have hfac : 0 < 2 ^ (10 * m) * 209 ^ (20 * m + 10) :=
        Nat.mul_pos (pow2_pos_d _) (Nat.pow_pos (by decide))
      have hL_eq : 2 ^ (m * 10) * 209 ^ ((2 * m + 1) * 10) * S ^ 10 =
          (2 ^ (10 * m) * 209 ^ (20 * m + 10)) * S ^ 10 := by
        have e1 : m * 10 = 10 * m := by omega
        have e2 : (2 * m + 1) * 10 = 20 * m + 10 := by omega
        rw [e1, e2]
      have hR_le : 362 ^ 10 * 571 ^ (2 * m * 10) ≤
          (2 ^ (10 * m) * 209 ^ (20 * m + 10)) * (244 * 2 ^ (19 * m)) := by
        have hm := Nat.mul_le_mul (Nat.le_of_lt h362) h571_m
        have eR : 244 * 209 ^ 10 * (2 ^ (29 * m) * 209 ^ (20 * m)) =
            (2 ^ (10 * m) * 209 ^ (20 * m + 10)) * (244 * 2 ^ (19 * m)) := by
          have e2 : 2 ^ (29 * m) = 2 ^ (10 * m) * 2 ^ (19 * m) := by
            rw [← Nat.pow_add]; congr 1; omega
          have e209 : 209 ^ (20 * m + 10) = 209 ^ (20 * m) * 209 ^ 10 := Nat.pow_add 209 (20 * m) 10
          rw [e2, e209]; ac_rfl
        rwa [eR] at hm
      rw [hL_eq] at hpow10
      exact Nat.le_of_mul_le_mul_left (Nat.le_trans hpow10 hR_le) hfac
    -- Now combine `K^10 ≤ 2^(19*m)` and `(4*S)^10 ≤ 4^10 * 244 * 2^(19*m)`:
    have hK10 : K ^ 10 ≤ 2 ^ (19 * m) := by
      calc K ^ 10 ≤ (2 ^ m) ^ 10 := Nat.pow_le_pow_left (two_mul_le_pow2 m) 10
        _ = 2 ^ (10 * m) := by rw [← Nat.pow_mul, Nat.mul_comm]
        _ ≤ 2 ^ (19 * m) := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
    have h4S10 : (4 * S) ^ 10 ≤ 4 ^ 10 * 244 * 2 ^ (19 * m) := by
      rw [Nat.mul_pow, Nat.mul_assoc]
      exact Nat.mul_le_mul_left (4 ^ 10) hS10_tight
    have hsum10 : (countPred IsGlobalFutureMin X) ^ 10 ≤ 2 ^ 38 * 2 ^ (19 * m) := by
      have h1 := Nat.le_trans (Nat.pow_le_pow_left hcnt 10) (add_pow_le_two_pow_sum K (4 * S) 10)
      have h2 : K ^ 10 + (4 * S) ^ 10 ≤ (1 + 4 ^ 10 * 244) * 2 ^ (19 * m) := by
        rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_le_add hK10 h4S10
      have h3 : 2 ^ 10 * (1 + 4 ^ 10 * 244) ≤ 2 ^ 38 := by decide
      calc (countPred IsGlobalFutureMin X) ^ 10
          ≤ 2 ^ 10 * (K ^ 10 + (4 * S) ^ 10) := h1
        _ ≤ 2 ^ 10 * ((1 + 4 ^ 10 * 244) * 2 ^ (19 * m)) := Nat.mul_le_mul_left _ h2
        _ = (2 ^ 10 * (1 + 4 ^ 10 * 244)) * 2 ^ (19 * m) := by ac_rfl
        _ ≤ 2 ^ 38 * 2 ^ (19 * m) := Nat.mul_le_mul_right _ h3
    -- Square both sides to get power `20` vs `X ^ 19`!
    have hsq := Nat.pow_le_pow_left hsum10 2
    rw [← Nat.pow_mul, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hsq
    have hX19 : 2 ^ (19 * m * 2) ≤ X ^ 19 := by
      have e : 19 * m * 2 = 2 * m * 19 := by omega
      rw [e, Nat.pow_mul]
      exact Nat.pow_le_pow_left hm_le 19
    exact Nat.le_trans hsq (Nat.mul_le_mul_left (2 ^ 76) hX19)

/-- Standard Collatz corollary: `(countPred IsStdGlobalFutureMin X) ^ 20 ≤ 2 ^ 76 * X ^ 19`. -/
theorem countPred_stdGlobalFutureMin_pow20_le (X : Nat) (hX : 1 ≤ X) :
    (countPred IsStdGlobalFutureMin X) ^ 20 ≤ 2 ^ 76 * X ^ 19 :=
  Nat.le_trans
    (Nat.pow_le_pow_left (countPred_mono_pred X (fun _ _ _ h => isGlobalFutureMin_of_std h)) 20)
    (countPred_globalFutureMin_pow20_le X hX)

/-- Helper: any strictly increasing sequence `y : Nat → Nat` of elements in `P` (`y 0 ≥ 1`)
    satisfies `m + 1 ≤ countPred P (y m)`! -/
private theorem countPred_ge_of_strictMono_seq {P : Nat → Prop} {y : Nat → Nat}
    (hP : ∀ r, 1 ≤ y r ∧ P (y r)) (hinc : ∀ r, y r < y (r + 1)) :
    ∀ m, m + 1 ≤ countPred P (y m) := by
  intro m
  induction m with
  | zero =>
    have hpos : 1 ≤ y 0 := (hP 0).1
    have hp0 : P (y 0) := (hP 0).2
    have h1 : y 0 = (y 0 - 1) + 1 := by omega
    rw [h1, countPred]
    have hp' : P (y 0 - 1 + 1) := by rwa [← h1]
    simp only [hp', ↓reduceIte]; omega
  | succ m ih =>
    have hlt := hinc m
    have hpm1 : P (y (m + 1)) := (hP (m + 1)).2
    have hle : y m ≤ y (m + 1) - 1 := by omega
    have hmono := countPred_mono_bound P hle
    have h1 : y (m + 1) = (y (m + 1) - 1) + 1 := by omega
    rw [h1, countPred]
    have hp' : P (y (m + 1) - 1 + 1) := by rwa [← h1]
    simp only [hp', ↓reduceIte]; omega

/-- **HEADLINE THEOREM 2E — UNCONDITIONAL SUPER-LINEAR GROWTH `y_m ≥ c * m^{20/19}` OF EVERY
    DIVERGENT COLLATZ ORBIT'S FUTURE-MINIMA TOWER (`divergent_tower_growth_20_19`)**:
    For EVERY divergent Collatz orbit `Diverges n`, its infinite strictly increasing future-minima
    tower `y(m) = iter T (t m) n` unconditionally satisfies `(m + 1) ^ 20 ≤ 2 ^ 76 * (y m) ^ 19`
    for ALL `m : Nat`! -/
theorem divergent_tower_growth_20_19 {n : Nat} (hdiv : Diverges n) :
    ∃ t : Nat → Nat,
      (∀ r, t r < t (r + 1)) ∧
      (∀ r, iter T (t r) n < iter T (t (r + 1)) n) ∧
      (∀ r, IsGlobalFutureMin (iter T (t r) n)) ∧
      (∀ m, (m + 1) ^ 20 ≤ 2 ^ 76 * (iter T (t m) n) ^ 19) := by
  obtain ⟨t, ht_inc, ht_odd, hy_inc, hfut⟩ := divergent_future_minima_tower hdiv
  have hgf : ∀ r, IsGlobalFutureMin (iter T (t r) n) := fun r =>
    divergentFutureMin_isGlobalFutureMin (by have := (ht_odd r).1; omega) (hfut r)
  refine ⟨t, ht_inc, hy_inc, hgf, fun m => ?_⟩
  have hcnt := countPred_ge_of_strictMono_seq (P := IsGlobalFutureMin) (y := fun r => iter T (t r) n)
    (fun r => ⟨by have := (ht_odd r).1; omega, hgf r⟩) hy_inc m
  exact Nat.le_trans (Nat.pow_le_pow_left hcnt 20)
    (countPred_globalFutureMin_pow20_le _ (by have := (ht_odd m).1; omega))

end Part2

/-! ### Part 3: Universal Exact Shannon-Entropy Power-Saving Orbit-Drop Law for ALL `γ > (log₂ 3) / 2` -/

section Part3

/-- `x` never drops below `x ^ (p / q)` under `T`: `2 ≤ x` and `x ^ p ≤ (iter T k x) ^ q` for all `k`. -/
def NeverDropsBelowPow (p q : Nat) (x : Nat) : Prop :=
  2 ≤ x ∧ ∀ k : Nat, x ^ p ≤ (iter T k x) ^ q

/-- `x` never drops below `x ^ (p / q)` under standard `collatz`. -/
def StdNeverDropsBelowPow (p q : Nat) (x : Nat) : Prop :=
  2 ≤ x ∧ ∀ s : Nat, x ^ p ≤ (iter collatz s x) ^ q

theorem neverDropsBelowPow_of_std {p q x : Nat} (h : StdNeverDropsBelowPow p q x) :
    NeverDropsBelowPow p q x := by
  refine ⟨h.1, fun k => ?_⟩
  obtain ⟨s, hs⟩ := iter_T_eq_iter_collatz k x
  rw [← hs]
  exact h.2 s

/-- Binary Shannon entropy `H_2(α) = -(α * ln α + (1 - α) * ln (1 - α)) / ln 2`. -/
noncomputable def binEntropy2 (α : EReal) : EReal :=
  -(α * eln α + (1 - α) * eln (1 - α)) / eln (ofNat 2)

private theorem ofNat_two_eq_d : (ofNat 2 : EReal) = 1 + 1 := by
  rw [← ofNat_one, ← ofNat_add]

private theorem er_pow_zero_d (a : EReal) : a ^ 0 = 1 := rfl
private theorem er_pow_succ_d (a : EReal) (k : Nat) : a ^ (k + 1) = a ^ k * a := rfl

/-- Strict concavity / Gibbs inequality: `eln x < x - 1` for `0 < x` and `x ≠ 1`! -/
private theorem eln_lt_sub_one_of_ne {x : EReal} (hx : 0 < x) (hne : x ≠ 1) :
    eln x < x - 1 := by
  have hle := eln_le_sub_one hx
  by_cases heq : eln x = x - 1
  · exfalso
    let t : EReal := x - 1
    have ht_ne : t ≠ 0 := fun ht0 => hne (by dsimp only [t] at ht0; grind)
    have hexp_t : eexp t = 1 + t := by
      have h1 : eexp (eln x) = x := eexp_eln hx
      rw [heq] at h1
      dsimp only [t] at h1 ⊢; grind
    have hhalf : 1 + t / ofNat 2 ≤ eexp (t / ofNat 2) := by
      have hpos : (0 : EReal) < eexp (t / ofNat 2) := eexp_pos _
      have hl := eln_le_sub_one hpos
      rw [eln_eexp] at hl; grind
    have h2 : t / ofNat 2 + t / ofNat 2 = t := by
      have h2ne : (ofNat 2 : EReal) ≠ 0 := (ne_of_lt (ofNat_pos (by decide : 0 < 2))).symm
      rw [div_eq_mul_inv]
      have : t * inv (ofNat 2) + t * inv (ofNat 2) = t * (ofNat 2 * inv (ofNat 2)) := by
        rw [ofNat_two_eq_d]; grind
      rw [this, EReal.mul_inv_cancel h2ne, EReal.mul_one]
    have hsq_eq : eexp t = eexp (t / ofNat 2) * eexp (t / ofNat 2) := by
      rw [← eexp_add, h2]
    by_cases hneg : 1 + t / ofNat 2 < 0
    · have h1t_neg : 1 + t < 0 := by grind
      have hpos := eexp_pos t
      rw [hexp_t] at hpos
      exact lt_irrefl (0 : EReal) (lt_trans hpos h1t_neg)
    · have hnn : 0 ≤ 1 + t / ofNat 2 := EReal.not_lt.mp hneg
      have hmul := mul_le_mul hhalf hhalf hnn (le_of_lt (eexp_pos _))
      rw [← hsq_eq, hexp_t] at hmul
      have hsq_pos : 0 < (t / ofNat 2) * (t / ofNat 2) := by
        have hne2 : t / ofNat 2 ≠ 0 := fun h0 => ht_ne (by rw [← h2, h0, EReal.add_zero])
        by_cases hlt : t / ofNat 2 < 0
        · have hneg2 : 0 < -(t / ofNat 2) := by grind
          have hp := EReal.mul_pos hneg2 hneg2
          have : -(t / ofNat 2) * -(t / ofNat 2) = (t / ofNat 2) * (t / ofNat 2) := by grind
          rwa [this] at hp
        · have hge0 : 0 ≤ t / ofNat 2 := EReal.not_lt.mp hlt
          have hgt : 0 < t / ofNat 2 := by
            by_cases h0 : 0 < t / ofNat 2
            · exact h0
            · have : t / ofNat 2 = 0 := le_antisymm (EReal.not_lt.mp h0) hge0
              exact absurd this hne2
          exact EReal.mul_pos hgt hgt
      have hexpand : (1 + t / ofNat 2) * (1 + t / ofNat 2) = 1 + t + (t / ofNat 2) * (t / ofNat 2) := by
        have : (1 + t / ofNat 2) * (1 + t / ofNat 2) = 1 + (t / ofNat 2 + t / ofNat 2) + (t / ofNat 2) * (t / ofNat 2) := by grind
        rwa [h2] at this
      rw [hexpand] at hmul
      grind
  · by_cases hlt : eln x < x - 1
    · exact hlt
    · exact absurd (le_antisymm hle (EReal.not_lt.mp hlt)) heq

/-- **SHANNON BINARY ENTROPY STRICTLY LESS THAN 1 (`binEntropy2_lt_one`)**:
    For EVERY `0 < α < 1` with `α ≠ 1 / 2`: `binEntropy2 α < 1`! -/
theorem binEntropy2_lt_one {α : EReal} (h0 : 0 < α) (h1 : α < 1) (hne : α ≠ 1 / ofNat 2) :
    binEntropy2 α < 1 := by
  have h1a : 0 < 1 - α := by grind
  have h2pos : (0 : EReal) < ofNat 2 := ofNat_pos (by decide)
  have hln2_pos : (0 : EReal) < eln (ofNat 2) := by
    rw [← eln_one]; exact eln_strictMono zero_lt_one (ofNat_lt_iff.mpr (by decide))
  have h2a_pos : 0 < ofNat 2 * α := EReal.mul_pos h2pos h0
  have h2b_pos : 0 < ofNat 2 * (1 - α) := EReal.mul_pos h2pos h1a
  have h2a_ne1 : ofNat 2 * α ≠ 1 := by
    intro heq
    apply hne
    have h2ne : (ofNat 2 : EReal) ≠ 0 := (ne_of_lt h2pos).symm
    have hm := congrArg (fun z => inv (ofNat 2) * z) heq
    rw [← EReal.mul_assoc, EReal.inv_mul_cancel h2ne, EReal.one_mul, EReal.mul_one] at hm
    rw [div_eq_mul_inv, EReal.one_mul]; exact hm
  have hinv_ne1 : inv (ofNat 2 * α) ≠ 1 := by
    intro heq; apply h2a_ne1
    have h := congrArg (fun z => (ofNat 2 * α) * z) heq
    rw [EReal.mul_inv_cancel (ne_of_lt h2a_pos).symm, EReal.mul_one] at h
    exact h.symm
  have hkl1 := eln_lt_sub_one_of_ne (inv_pos h2a_pos) hinv_ne1
  have hkl2 := eln_le_sub_one (inv_pos h2b_pos)
  have hm1 := mul_lt_mul_of_pos_left hkl1 h0
  have hm2 := mul_le_mul_of_nonneg_left hkl2 (le_of_lt h1a)
  have hsum : α * eln (inv (ofNat 2 * α)) + (1 - α) * eln (inv (ofNat 2 * (1 - α))) <
      α * (inv (ofNat 2 * α) - 1) + (1 - α) * (inv (ofNat 2 * (1 - α)) - 1) :=
    lt_of_lt_of_le (add_lt_add_right hm1 _) (add_le_add_left hm2 _)
  have h2ne : (ofNat 2 : EReal) ≠ 0 := (ne_of_lt h2pos).symm
  have ha_ne : α ≠ 0 := (ne_of_lt h0).symm
  have hb_ne : 1 - α ≠ 0 := (ne_of_lt h1a).symm
  have hR_zero : α * (inv (ofNat 2 * α) - 1) + (1 - α) * (inv (ofNat 2 * (1 - α)) - 1) = 0 := by
    rw [inv_mul_rev, inv_mul_rev]
    have c1 : α * inv α = 1 := EReal.mul_inv_cancel ha_ne
    have c2 : (1 - α) * inv (1 - α) = 1 := EReal.mul_inv_cancel hb_ne
    have c3 : inv (ofNat 2) + inv (ofNat 2) = 1 := by
      have : inv (ofNat 2) + inv (ofNat 2) = ofNat 2 * inv (ofNat 2) := by rw [ofNat_two_eq_d]; grind
      rw [this, EReal.mul_inv_cancel h2ne]
    grind
  rw [hR_zero] at hsum
  -- Expand LHS: `α * (-eln 2 - eln α) + (1 - α) * (-eln 2 - eln (1 - α)) = -eln 2 - (α eln α + (1-α) eln (1-α))`!
  rw [eln_inv h2a_pos, eln_inv h2b_pos, eln_mul h2pos h0, eln_mul h2pos h1a] at hsum
  have hpos_diff : -(α * eln α + (1 - α) * eln (1 - α)) < eln (ofNat 2) := by grind
  unfold binEntropy2
  have hdiv := mul_lt_mul_of_pos_right hpos_diff (inv_pos hln2_pos)
  rw [EReal.mul_inv_cancel (ne_of_lt hln2_pos).symm] at hdiv
  rwa [div_eq_mul_inv]

/-- Clean lower bound: for `1 / 2 < α < 1`, `1 - α < binEntropy2 α`! -/
theorem one_sub_lt_binEntropy2_of_gt_half {α : EReal} (hhalf : 1 / ofNat 2 < α) (h1 : α < 1) :
    1 - α < binEntropy2 α := by
  have h0 : 0 < α := lt_trans (div_pos zero_lt_one (ofNat_pos (by decide : 0 < 2))) hhalf
  have h1a : 0 < 1 - α := by grind
  have h2pos : (0 : EReal) < ofNat 2 := ofNat_pos (by decide)
  have hln2_pos : (0 : EReal) < eln (ofNat 2) := by
    rw [← eln_one]; exact eln_strictMono zero_lt_one (ofNat_lt_iff.mpr (by decide))
  have h1a_lt_half : 1 - α < 1 / ofNat 2 := by
    have h2ne : (ofNat 2 : EReal) ≠ 0 := (ne_of_lt h2pos).symm
    have hsum : 1 / ofNat 2 + 1 / ofNat 2 = 1 := by
      rw [div_eq_mul_inv, EReal.one_mul]
      have : inv (ofNat 2) + inv (ofNat 2) = ofNat 2 * inv (ofNat 2) := by rw [ofNat_two_eq_d]; grind
      rw [this, EReal.mul_inv_cancel h2ne]
    grind
  have hlna_neg : eln α < 0 := by
    rw [← eln_one]; exact eln_strictMono h0 h1
  have hlnb_lt : eln (1 - α) < -(eln (ofNat 2)) := by
    have h := eln_strictMono h1a h1a_lt_half
    rwa [div_eq_mul_inv, EReal.one_mul, eln_inv h2pos] at h
  have hterm1 : (0 : EReal) < -(α * eln α) := by
    have := mul_lt_mul_of_pos_left hlna_neg h0
    rw [EReal.mul_zero] at this; grind
  have hterm2 : (1 - α) * eln (ofNat 2) < -((1 - α) * eln (1 - α)) := by
    have := mul_lt_mul_of_pos_left hlnb_lt h1a
    grind
  have hsum : (1 - α) * eln (ofNat 2) < -(α * eln α + (1 - α) * eln (1 - α)) := by grind
  unfold binEntropy2
  have hdiv := mul_lt_mul_of_pos_right hsum (inv_pos hln2_pos)
  rw [EReal.mul_assoc, EReal.mul_inv_cancel (ne_of_lt hln2_pos).symm, EReal.mul_one] at hdiv
  rwa [div_eq_mul_inv]

/-- **EXACT `EReal` 2-ADIC GENERATING IDENTITY (`sumRangeR_pow_oddCount_er`)**:
    For ALL `K : Nat` and ALL `x, y : EReal`:
      `sumRangeR (2 ^ K) (fun r => x ^ oddCount K r * y ^ (K - oddCount K r)) = (x + y) ^ K`! -/
theorem sumRangeR_pow_oddCount_er (K : Nat) (x y : EReal) :
    sumRangeR (2 ^ K) (fun r => x ^ oddCount K r * y ^ (K - oddCount K r)) = (x + y) ^ K := by
  induction K with
  | zero =>
    rw [Nat.pow_zero, sumRangeR_succ, sumRangeR_zero, EReal.zero_add]
    simp only [oddCount, Nat.sub_zero, er_pow_zero_d, EReal.mul_one]
  | succ k ih =>
    have hsplit : ∀ N (f : Nat → EReal),
        sumRangeR (N + N) f = sumRangeR N f + sumRangeR N (fun r => f (N + r)) := by
      intro N f
      have hadd : ∀ b, sumRangeR (N + b) f = sumRangeR N f + sumRangeR b (fun r => f (N + r)) := by
        intro b; induction b with
        | zero => simp [sumRangeR, EReal.add_zero]
        | succ b ihb => rw [← Nat.add_assoc, sumRangeR_succ, ihb, sumRangeR_succ, EReal.add_assoc]
      exact hadd N
    have hsum_add : ∀ N (f g : Nat → EReal),
        sumRangeR N f + sumRangeR N g = sumRangeR N (fun r => f r + g r) := by
      intro N f g; induction N with
      | zero => simp [sumRangeR, EReal.add_zero]
      | succ N ihN => simp only [sumRangeR_succ, ← ihN]; ac_rfl
    have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    rw [h2, hsplit (2 ^ k), hsum_add]
    have hpair : ∀ r, r < 2 ^ k →
        x ^ oddCount (k + 1) r * y ^ (k + 1 - oddCount (k + 1) r) +
        x ^ oddCount (k + 1) (2 ^ k + r) * y ^ (k + 1 - oddCount (k + 1) (2 ^ k + r)) =
        (x + y) * (x ^ oddCount k r * y ^ (k - oddCount k r)) := by
      intro r _
      have hsh : oddCount k (2 ^ k + r) = oddCount k r := by
        have h := oddCount_shift k r 1
        rw [Nat.one_mul, Nat.add_comm r (2 ^ k)] at h
        exact h
      have hflip := parityBit_flip_at_pow2 k r
      rw [Nat.add_comm r (2 ^ k)] at hflip
      have hle : oddCount k r ≤ k := oddCount_le_steps k r
      simp only [oddCount, hsh]
      by_cases hodd : iter T k r % 2 = 1
      · have hbit1 : parityBit (iter T k r) = true := (parityBit_true_iff _).mpr hodd
        rw [hbit1] at hflip
        have hev2 : iter T k (2 ^ k + r) % 2 = 0 := (parityBit_false_iff _).mp hflip
        have hno2 : ¬ (iter T k (2 ^ k + r) % 2 = 1) := by omega
        simp only [hodd, hno2, ↓reduceIte, Nat.add_zero]
        have hs1 : k + 1 - (oddCount k r + 1) = k - oddCount k r := by omega
        have hs2 : k + 1 - oddCount k r = (k - oddCount k r) + 1 := by omega
        rw [hs1, hs2, er_pow_succ_d x, er_pow_succ_d y]; grind
      · have hev1 : iter T k r % 2 = 0 := by omega
        have hbit1 : parityBit (iter T k r) = false := (parityBit_false_iff _).mpr hev1
        rw [hbit1] at hflip
        have hodd2 : iter T k (2 ^ k + r) % 2 = 1 := (parityBit_true_iff _).mp hflip
        simp only [hodd, hodd2, ↓reduceIte, Nat.add_zero]
        have hs1 : k + 1 - oddCount k r = (k - oddCount k r) + 1 := by omega
        have hs2 : k + 1 - (oddCount k r + 1) = k - oddCount k r := by omega
        rw [hs1, hs2, er_pow_succ_d x, er_pow_succ_d y]; grind
    have hcongr : ∀ N (f g : Nat → EReal), (∀ r, r < N → f r = g r) → sumRangeR N f = sumRangeR N g := by
      intro N f g h; induction N with
      | zero => rfl
      | succ N ihN => simp only [sumRangeR_succ, ihN (fun r hr => h r (by omega)), h N (by omega)]
    have hconst : ∀ N c (f : Nat → EReal), sumRangeR N (fun r => c * f r) = c * sumRangeR N f := by
      intro N c f; induction N with
      | zero => simp [sumRangeR, EReal.mul_zero]
      | succ N ihN => simp only [sumRangeR_succ, ihN, EReal.mul_add]
    rw [hcongr (2 ^ k) _ _ hpair, hconst, ih, er_pow_succ_d, EReal.mul_comm]

/-- Zero-loss pure-`Nat` parity lower bound for `NeverDropsBelowPow p q`:
    whenever `1 ≤ p ≤ q`, `3^q < 4^p`, `K ≥ 1`, `K^2 ≤ x < 2^(K + 1)`, and `NeverDropsBelowPow p q x`,
    we have `2 ^ (p * (K + 1)) < 3 ^ (q * (oddCount K x + 1))`! -/
theorem neverDropsBelowPow_oddCount_lb {p q K x : Nat}
    (hp : 1 ≤ p) (hpq : p ≤ q) (h34 : 3 ^ q < 4 ^ p) (hK : 1 ≤ K)
    (hx_lo : K ^ 2 ≤ x) (hx_hi : x < 2 ^ (K + 1))
    (hnd : NeverDropsBelowPow p q x) :
    2 ^ (p * (K + 1)) < 3 ^ (q * (oddCount K x + 1)) := by
  -- First note `q ≤ 2 * p` because `3^q < 4^p < 9^p = 3^(2*p)`:
  have hq_le_2p : q ≤ 2 * p := by
    by_cases hgt : 2 * p < q
    · exfalso
      have h1 : 4 ^ p < 9 ^ p := by
        have : ∀ m, 1 ≤ m → 4 ^ m < 9 ^ m := by
          intro m; induction m with
          | zero => intro hm; omega
          | succ m ihm =>
            intro _
            by_cases hm0 : m = 0
            · subst hm0; decide
            · rw [Nat.pow_succ, Nat.pow_succ]
              have hprev := ihm (by omega)
              exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (4 ^ m) (by decide : 4 ≤ 9))
                (Nat.mul_lt_mul_of_pos_right hprev (by decide))
        exact this p hp
      have h9 : 9 ^ p = 3 ^ (2 * p) := by
        have : (9 : Nat) = 3 ^ 2 := rfl; rw [this, ← Nat.pow_mul]
      have h2 : 3 ^ (2 * p) ≤ 3 ^ q := Nat.pow_le_pow_right (by decide : 1 ≤ 3) (by omega)
      omega
    · omega
  -- Hence `K^q ≤ K^(2*p) = (K^2)^p ≤ x^p ≤ (iter T j x)^q`, so `K ≤ iter T j x` for ALL `j`!
  have hfloor : ∀ j, j < K → K ≤ iter T j x := by
    intro j _
    have h1 : K ^ q ≤ K ^ (2 * p) := Nat.pow_le_pow_right hK hq_le_2p
    have h2 : K ^ (2 * p) = (K ^ 2) ^ p := by rw [← Nat.pow_mul]
    have h3 : (K ^ 2) ^ p ≤ x ^ p := Nat.pow_le_pow_left hx_lo p
    have h4 : x ^ p ≤ (iter T j x) ^ q := hnd.2 j
    exact nat_le_of_pow_le (by omega) (Nat.le_trans h1 (h2 ▸ Nat.le_trans h3 h4))
  have hprod := orbit_prod_upper_of_floor hK hfloor
  have hbern := two_mul_pow_3K_add_one_lt K (oddCount K x) hK (oddCount_le_steps K x)
  have hx_pos : 0 < x := by have : 1 ≤ K ^ 2 := Nat.pow_pos hK; omega
  -- From `hprod` and `hbern`, deduce `2^(K+1) * iter T K x < 3^(oddCount K x + 1) * x`:
  have hstep : 2 ^ (K + 1) * iter T K x < 3 ^ (oddCount K x + 1) * x := by
    have h1 : 2 ^ (K + 1) * (3 * K) ^ oddCount K x * iter T K x ≤
        3 ^ oddCount K x * (2 * (3 * K + 1) ^ oddCount K x) * x := by
      rw [Nat.pow_succ]
      have hm := Nat.mul_le_mul_left 2 hprod
      have eL : 2 * (2 ^ K * (3 * K) ^ oddCount K x * iter T K x) =
          2 ^ K * 2 * (3 * K) ^ oddCount K x * iter T K x := by ac_rfl
      have eR : 2 * (3 ^ oddCount K x * (3 * K + 1) ^ oddCount K x * x) =
          3 ^ oddCount K x * (2 * (3 * K + 1) ^ oddCount K x) * x := by ac_rfl
      rwa [eL, eR] at hm
    have h2 : 3 ^ oddCount K x * (2 * (3 * K + 1) ^ oddCount K x) * x <
        3 ^ oddCount K x * (3 * (3 * K) ^ oddCount K x) * x :=
      Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hbern (pow3_pos_d _)) hx_pos
    have h3 := Nat.lt_of_le_of_lt h1 h2
    have eL : 2 ^ (K + 1) * (3 * K) ^ oddCount K x * iter T K x =
        (3 * K) ^ oddCount K x * (2 ^ (K + 1) * iter T K x) := by ac_rfl
    have eR : 3 ^ oddCount K x * (3 * (3 * K) ^ oddCount K x) * x =
        (3 * K) ^ oddCount K x * (3 ^ (oddCount K x + 1) * x) := by rw [Nat.pow_succ]; ac_rfl
    rw [eL, eR] at h3
    exact Nat.lt_of_mul_lt_mul_left h3
  -- Raise `hstep` to the `q`-th power, use `x^p ≤ (iter T K x)^q` and `x < 2^(K+1)`:
  have hstep_q : (2 ^ (K + 1) * iter T K x) ^ q < (3 ^ (oddCount K x + 1) * x) ^ q := by
    have : ∀ m, 1 ≤ m → (2 ^ (K + 1) * iter T K x) ^ m < (3 ^ (oddCount K x + 1) * x) ^ m := by
      intro m; induction m with
      | zero => intro hm; omega
      | succ m ihm =>
        intro _
        by_cases hm0 : m = 0
        · subst hm0; simpa using hstep
        · rw [Nat.pow_succ, Nat.pow_succ]
          have hprev := ihm (by omega)
          have hpos_r : 0 < 3 ^ (oddCount K x + 1) * x := Nat.mul_pos (pow3_pos_d _) hx_pos
          exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_lt hstep))
            (Nat.mul_lt_mul_of_pos_right hprev hpos_r)
    exact this q (by omega)
  rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul,
      Nat.mul_comm (K + 1) q, Nat.mul_comm (oddCount K x + 1) q] at hstep_q
  have hxp_le : 2 ^ (q * (K + 1)) * x ^ p ≤ 2 ^ (q * (K + 1)) * (iter T K x) ^ q :=
    Nat.mul_le_mul_left _ (hnd.2 K)
  have hlt1 := Nat.lt_of_le_of_lt hxp_le hstep_q
  have hx_split : x ^ q = x ^ p * x ^ (q - p) := by
    rw [← Nat.pow_add]; congr 1; omega
  rw [hx_split] at hlt1
  have hR_eq : 3 ^ (q * (oddCount K x + 1)) * (x ^ p * x ^ (q - p)) =
      (3 ^ (q * (oddCount K x + 1)) * x ^ (q - p)) * x ^ p := by ac_rfl
  rw [hR_eq] at hlt1
  have hlt2 := Nat.lt_of_mul_lt_mul_right hlt1
  have hqp : x ^ (q - p) ≤ 2 ^ ((q - p) * (K + 1)) := by
    rw [Nat.mul_comm (q - p) (K + 1), Nat.pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_of_lt hx_hi) (q - p)
  have hlt3 := Nat.lt_of_lt_of_le hlt2 (Nat.mul_le_mul_left _ hqp)
  have h2_split : 2 ^ (q * (K + 1)) = 2 ^ (p * (K + 1)) * 2 ^ ((q - p) * (K + 1)) := by
    rw [← Nat.pow_add, ← Nat.add_mul]; congr 2; omega
  rw [h2_split] at hlt3
  exact Nat.lt_of_mul_lt_mul_right hlt3

/-- Elementary helper: `K ^ 2 ≤ 16 * 2 ^ (K / 3)`? Even simpler: `(K ^ 2) ^ 3 ≤ 16 ^ 3 * 2 ^ K` for ALL `K : Nat`! -/
private theorem sq_pow3_le_const_pow2 (K : Nat) : (K ^ 2) ^ 3 ≤ 16 ^ 3 * 2 ^ K := by
  have h6 : ∀ n, n ^ 6 ≤ 4096 * 2 ^ n := by
    intro n
    induction n with
    | zero => decide
    | succ n ih =>
      by_cases hsmall : n < 10
      · match n, hsmall with
        | 0, _ => decide
        | 1, _ => decide
        | 2, _ => decide
        | 3, _ => decide
        | 4, _ => decide
        | 5, _ => decide
        | 6, _ => decide
        | 7, _ => decide
        | 8, _ => decide
        | 9, _ => decide
        | _ + 10, h => omega
      · -- For `n ≥ 10`: `(n + 1)^6 ≤ 2 * n^6`!
        have hstep : (n + 1) ^ 6 ≤ 2 * n ^ 6 := by
          have h1 : (n + 1) ^ 6 = n ^ 6 + 6 * n ^ 5 + 15 * n ^ 4 + 20 * n ^ 3 + 15 * n ^ 2 + 6 * n + 1 := by
            have p2 : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by grind
            have p3 : (n + 1) ^ 3 = (n + 1) ^ 2 * (n + 1) := Nat.pow_succ _ 2
            have p4 : (n + 1) ^ 4 = (n + 1) ^ 3 * (n + 1) := Nat.pow_succ _ 3
            have p5 : (n + 1) ^ 5 = (n + 1) ^ 4 * (n + 1) := Nat.pow_succ _ 4
            have p6 : (n + 1) ^ 6 = (n + 1) ^ 5 * (n + 1) := Nat.pow_succ _ 5
            have q2 : n ^ 2 = n * n := by rw [Nat.pow_succ, Nat.pow_one]
            have q3 : n ^ 3 = n ^ 2 * n := Nat.pow_succ n 2
            have q4 : n ^ 4 = n ^ 3 * n := Nat.pow_succ n 3
            have q5 : n ^ 5 = n ^ 4 * n := Nat.pow_succ n 4
            have q6 : n ^ 6 = n ^ 5 * n := Nat.pow_succ n 5
            grind
          have h10 : 10 ≤ n := by omega
          have b5 : 10 * n ^ 5 ≤ n ^ 6 := by rw [Nat.pow_succ n 5, Nat.mul_comm (n ^ 5) n]; exact Nat.mul_le_mul_right _ h10
          have b4 : 10 * n ^ 4 ≤ n ^ 5 := by rw [Nat.pow_succ n 4, Nat.mul_comm (n ^ 4) n]; exact Nat.mul_le_mul_right _ h10
          have b3 : 10 * n ^ 3 ≤ n ^ 4 := by rw [Nat.pow_succ n 3, Nat.mul_comm (n ^ 3) n]; exact Nat.mul_le_mul_right _ h10
          have b2 : 10 * n ^ 2 ≤ n ^ 3 := by rw [Nat.pow_succ n 2, Nat.mul_comm (n ^ 2) n]; exact Nat.mul_le_mul_right _ h10
          have b1 : 10 * n ≤ n ^ 2 := by rw [Nat.pow_succ n 1, Nat.pow_one]; exact Nat.mul_le_mul_right _ h10
          have b0 : 10 ≤ n := h10
          omega
        calc (n + 1) ^ 6 ≤ 2 * n ^ 6 := hstep
          _ ≤ 2 * (4096 * 2 ^ n) := Nat.mul_le_mul_left 2 ih
          _ = 4096 * 2 ^ (n + 1) := by rw [Nat.pow_succ]; ac_rfl
  rw [← Nat.pow_mul]
  exact h6 K

/-- Helper: `∃ K, 2 ^ K ≤ X ∧ X < 2 ^ (K + 1)` for every `X ≥ 1`. -/
private theorem exists_pow2_sandwich {X : Nat} (hX : 1 ≤ X) :
    ∃ K : Nat, 2 ^ K ≤ X ∧ X < 2 ^ (K + 1) := by
  have hex : ∃ k : Nat, X < 2 ^ (k + 1) := by
    refine ⟨X, ?_⟩
    have h : ∀ n, n < 2 ^ (n + 1) := by
      intro n; induction n with
      | zero => decide
      | succ n ih => rw [Nat.pow_succ]; omega
    exact h X
  have hmin : ∀ N, (∃ k, k ≤ N ∧ X < 2 ^ (k + 1)) → ∃ K, 2 ^ K ≤ X ∧ X < 2 ^ (K + 1) := by
    intro N; induction N with
    | zero =>
      intro ⟨k, hk, hlt⟩
      have hk0 : k = 0 := by omega
      subst hk0; exact ⟨0, by simpa using hX, hlt⟩
    | succ N ih =>
      intro ⟨k, hk, hlt⟩
      by_cases hprev : ∃ k', k' ≤ N ∧ X < 2 ^ (k' + 1)
      · exact ih hprev
      · have hkeq : k = N + 1 := by
          by_cases hle : k ≤ N
          · exact absurd ⟨k, hle, hlt⟩ hprev
          · omega
        subst hkeq
        refine ⟨N + 1, ?_, hlt⟩
        have hnot : ¬ (X < 2 ^ (N + 1)) := fun h => hprev ⟨N, Nat.le_refl N, h⟩
        omega
  obtain ⟨k0, hk0⟩ := hex
  exact hmin k0 ⟨k0, Nat.le_refl k0, hk0⟩

/-- **HEADLINE THEOREM 3A — UNIVERSAL EXACT SHANNON-ENTROPY POWER-SAVING ORBIT-DROP LAW FOR ALL
    `γ = p / q > (log₂ 3) / 2` (`countPred_neverDropsBelowPow_exact_entropy`)**:
    For **EVERY** `p, q : Nat` with `1 ≤ p ≤ q` and `3 ^ q < 4 ^ p` (i.e. `γ = p / q > (log₂ 3) / 2 ≈ 0.79248`),
    letting `α = (ofNat p * eln (ofNat 2)) / (ofNat q * eln (ofNat 3))`:
    1. `1 / 2 < α < 2 / 3` and **`binEntropy2 α < 1`** (STRICTLY POWER-SAVING!),
    2. For **EVERY `X ≥ 1`** (with ZERO `+ ε` loss and explicit constant `16 + 2 * (α / (1 - α))`!):
         `ofNat (countPred (NeverDropsBelowPow p q) X) ≤ (ofNat 16 + ofNat 2 * (α / (1 - α))) * rpow (ofNat X) (binEntropy2 α)`! -/
theorem countPred_neverDropsBelowPow_exact_entropy {p q : Nat}
    (hp : 1 ≤ p) (hpq : p ≤ q) (h34 : 3 ^ q < 4 ^ p) :
    let α : EReal := (ofNat p * eln (ofNat 2)) / (ofNat q * eln (ofNat 3))
    binEntropy2 α < 1 ∧
    ∀ X : Nat, 1 ≤ X →
      ofNat (countPred (NeverDropsBelowPow p q) X) ≤
        (ofNat 16 + ofNat 2 * (α / (1 - α))) * rpow (ofNat X) (binEntropy2 α) := by
  intro α
  have hq : 1 ≤ q := Nat.le_trans hp hpq
  have hln2_pos : (0 : EReal) < eln (ofNat 2) := by
    rw [← eln_one]; exact eln_strictMono zero_lt_one (ofNat_lt_iff.mpr (by decide))
  have hln3_pos : (0 : EReal) < eln (ofNat 3) := by
    rw [← eln_one]; exact eln_strictMono zero_lt_one (ofNat_lt_iff.mpr (by decide))
  have hden_pos : (0 : EReal) < ofNat q * eln (ofNat 3) := EReal.mul_pos (ofNat_pos hq) hln3_pos
  have hnum_pos : (0 : EReal) < ofNat p * eln (ofNat 2) := EReal.mul_pos (ofNat_pos hp) hln2_pos
  have hα_pos : 0 < α := div_pos hnum_pos hden_pos
  -- Show `1 / 2 < α` from `3^q < 4^p = 2^(2*p)`:
  have hα_gt_half : 1 / ofNat 2 < α := by
    have h4p : 4 ^ p = 2 ^ (2 * p) := by have : (4 : Nat) = 2 ^ 2 := rfl; rw [this, ← Nat.pow_mul]
    rw [h4p] at h34
    have hln := eln_strictMono (ofNat_pos (pow3_pos_d q)) (ofNat_lt_iff.mpr h34)
    rw [ofNat_pow, ofNat_pow, eln_pow (ofNat_pos (by decide)) q,
        eln_pow (ofNat_pos (by decide)) (2 * p), ofNat_mul] at hln
    have h2pos : (0 : EReal) < ofNat 2 := ofNat_pos (by decide)
    have hinv_pos := inv_pos (EReal.mul_pos h2pos hden_pos)
    have hm := mul_lt_mul_of_pos_right hln hinv_pos
    have h2ne : (ofNat 2 : EReal) ≠ 0 := (ne_of_lt h2pos).symm
    have hden_ne : ofNat q * eln (ofNat 3) ≠ 0 := (ne_of_lt hden_pos).symm
    have hL : ofNat q * eln (ofNat 3) * inv (ofNat 2 * (ofNat q * eln (ofNat 3))) = 1 / ofNat 2 := by
      rw [inv_mul_rev, div_eq_mul_inv, EReal.one_mul, ← EReal.mul_assoc,
          EReal.mul_inv_cancel hden_ne, EReal.one_mul]
    have hR : ofNat 2 * ofNat p * eln (ofNat 2) * inv (ofNat 2 * (ofNat q * eln (ofNat 3))) = α := by
      dsimp only [α]; rw [inv_mul_rev, div_eq_mul_inv]
      have h2c : ofNat 2 * inv (ofNat 2) = 1 := EReal.mul_inv_cancel h2ne
      grind
    rwa [hL, hR] at hm
  -- Show `α < 2 / 3` (hence `α < 1` and `1 - α > 1 / 3`!) from `2^3 = 8 < 9 = 3^2`:
  have hα_lt_23 : α < ofNat 2 / ofNat 3 := by
    have h89 : ofNat (2 ^ 3) < ofNat (3 ^ 2) := ofNat_lt_iff.mpr (by decide)
    have hln := eln_strictMono (ofNat_pos (by decide)) h89
    rw [ofNat_pow, ofNat_pow, eln_pow (ofNat_pos (by decide)) 3, eln_pow (ofNat_pos (by decide)) 2] at hln
    have hpq_er : (ofNat p : EReal) ≤ ofNat q := ofNat_le_iff.mpr hpq
    have h3pos : (0 : EReal) < ofNat 3 := ofNat_pos (by decide)
    have hstep : ofNat 3 * (ofNat p * eln (ofNat 2)) < ofNat 2 * (ofNat q * eln (ofNat 3)) := by
      have hm1 : ofNat p * (ofNat 3 * eln (ofNat 2)) < ofNat p * (ofNat 2 * eln (ofNat 3)) :=
        mul_lt_mul_of_pos_left hln (ofNat_pos hp)
      have hm2 : ofNat p * (ofNat 2 * eln (ofNat 3)) ≤ ofNat q * (ofNat 2 * eln (ofNat 3)) :=
        mul_le_mul_of_nonneg_right hpq_er (le_of_lt (EReal.mul_pos (ofNat_pos (by decide)) hln3_pos))
      have h := lt_of_lt_of_le hm1 hm2
      grind
    have hinv := inv_pos (EReal.mul_pos h3pos hden_pos)
    have hm := mul_lt_mul_of_pos_right hstep hinv
    have h3ne : (ofNat 3 : EReal) ≠ 0 := (ne_of_lt h3pos).symm
    have hden_ne : ofNat q * eln (ofNat 3) ≠ 0 := (ne_of_lt hden_pos).symm
    have hL : ofNat 3 * (ofNat p * eln (ofNat 2)) * inv (ofNat 3 * (ofNat q * eln (ofNat 3))) = α := by
      dsimp only [α]; rw [inv_mul_rev, div_eq_mul_inv]
      have h3c : ofNat 3 * inv (ofNat 3) = 1 := EReal.mul_inv_cancel h3ne
      grind
    have hR : ofNat 2 * (ofNat q * eln (ofNat 3)) * inv (ofNat 3 * (ofNat q * eln (ofNat 3))) =
        ofNat 2 / ofNat 3 := by
      rw [inv_mul_rev, div_eq_mul_inv]
      have hdc : (ofNat q * eln (ofNat 3)) * inv (ofNat q * eln (ofNat 3)) = 1 :=
        EReal.mul_inv_cancel hden_ne
      grind
    rwa [hL, hR] at hm
  have h23_lt_1 : ofNat 2 / ofNat 3 < (1 : EReal) := by
    rw [div_eq_mul_inv]
    have h3pos : (0 : EReal) < ofNat 3 := ofNat_pos (by decide)
    have h := mul_lt_mul_of_pos_right (ofNat_lt_iff.mpr (by decide : 2 < 3)) (inv_pos h3pos)
    rwa [EReal.mul_inv_cancel (ne_of_lt h3pos).symm] at h
  have hα_lt_1 : α < 1 := lt_trans hα_lt_23 h23_lt_1
  have h1a_pos : 0 < 1 - α := by grind
  have hH_lt_1 : binEntropy2 α < 1 := binEntropy2_lt_one hα_pos hα_lt_1 (ne_of_lt hα_gt_half).symm
  have hH_gt_13 : 1 / ofNat 3 < binEntropy2 α := by
    have h13 : 1 / ofNat 3 < 1 - α := by
      have h3pos : (0 : EReal) < ofNat 3 := ofNat_pos (by decide)
      have hsum : 1 / ofNat 3 + ofNat 2 / ofNat 3 = 1 := by
        rw [div_eq_mul_inv, div_eq_mul_inv, ← EReal.add_mul, ← ofNat_one, ← ofNat_add]
        exact EReal.mul_inv_cancel (ne_of_lt h3pos).symm
      grind
    exact lt_trans h13 (one_sub_lt_binEntropy2_of_gt_half hα_gt_half hα_lt_1)
  have hH_pos : 0 < binEntropy2 α := lt_trans (div_pos zero_lt_one (ofNat_pos (by decide))) hH_gt_13
  refine ⟨hH_lt_1, fun X hX => ?_⟩
  obtain ⟨K, hK_le, hK_lt⟩ := exists_pow2_sandwich hX
  -- Base case `K = 0` (`X = 1`): `countPred (NeverDropsBelowPow p q) 1 = 0`!
  by_cases hK0 : K = 0
  · subst hK0
    have hX1 : X = 1 := by simp at hK_lt; omega
    subst hX1
    have hcnt0 : countPred (NeverDropsBelowPow p q) 1 = 0 := by
      simp only [countPred]
      have hno : ¬ NeverDropsBelowPow p q 1 := fun h => by have := h.1; omega
      simp [hno]
    rw [hcnt0, ofNat_zero]
    exact EReal.mul_nonneg (by
      have : 0 ≤ ofNat 2 * (α / (1 - α)) := EReal.mul_nonneg (ofNat_nonneg 2) (le_of_lt (div_pos hα_pos h1a_pos))
      have : (0 : EReal) ≤ ofNat 16 := ofNat_nonneg 16
      grind) (le_of_lt (rpow_pos _ _))
  · have hK1 : 1 ≤ K := by omega
    let Q : Nat → Prop := fun r => 2 ^ (p * (K + 1)) < 3 ^ (q * (oddCount K r + 1))
    have hcnt := countPred_le_cutoff_add_modPow2 (P := NeverDropsBelowPow p q) (Q := Q) (q := 2)
      (Mcut := K ^ 2) (by rw [Nat.pow_succ, Nat.mul_comm] at hK_lt; exact hK_lt)
      (fun x hxK hxX hnd => by
        dsimp only [Q]
        rw [oddCount_mod K x]
        exact neverDropsBelowPow_oddCount_lb hp hpq h34 hK1 hxK (Nat.lt_of_le_of_lt hxX hK_lt) hnd)
    -- Bound `ofNat (countModPow2 K Q) ≤ (α / (1 - α)) * rpow (ofNat 2) (ofNat K * binEntropy2 α)`!
    have hratio_gt1 : 1 < α / (1 - α) := by
      have h1 : 1 - α < α := by
        have h2pos : (0 : EReal) < ofNat 2 := ofNat_pos (by decide)
        have hsum : 1 / ofNat 2 + 1 / ofNat 2 = 1 := by
          rw [div_eq_mul_inv, EReal.one_mul]
          have : inv (ofNat 2) + inv (ofNat 2) = ofNat 2 * inv (ofNat 2) := by rw [ofNat_two_eq_d]; grind
          rw [this, EReal.mul_inv_cancel (ne_of_lt h2pos).symm]
        grind
      have hm := mul_lt_mul_of_pos_right h1 (inv_pos h1a_pos)
      rwa [EReal.mul_inv_cancel (ne_of_lt h1a_pos).symm, ← div_eq_mul_inv] at hm
    have hln_ratio_pos : 0 < eln (α / (1 - α)) := by
      rw [← eln_one]; exact eln_strictMono zero_lt_one hratio_gt1
    -- Key exponential identity: `(1 - α)^K * rpow (α / (1 - α)) (α * K) = rpow 2 (-K * H_2(α))`!
    have hexp_H : (1 - α) ^ K * rpow (α / (1 - α)) (α * ofNat K) =
        rpow (ofNat 2) (-(ofNat K * binEntropy2 α)) := by
      have h1a_pow : (1 - α) ^ K = eexp (ofNat K * eln (1 - α)) := by
        rw [eexp_nat_mul, eexp_eln h1a_pos]
      rw [h1a_pow]
      unfold rpow binEntropy2
      rw [← eexp_add, eln_div hα_pos h1a_pos]
      congr 1
      have hln2_ne : eln (ofNat 2) ≠ 0 := (ne_of_lt hln2_pos).symm
      rw [div_eq_mul_inv]
      have hcancel : eln (ofNat 2) * inv (eln (ofNat 2)) = 1 := EReal.mul_inv_cancel hln2_ne
      grind
    -- Pointwise Chernoff lower bound for every `r` satisfying `Q r`:
    have hpt : ∀ r, Q r →
        ((1 - α) / α) * rpow (ofNat 2) (-(ofNat K * binEntropy2 α)) ≤
          α ^ oddCount K r * (1 - α) ^ (K - oddCount K r) := by
      intro r hr
      let b := oddCount K r
      have hb_le : b ≤ K := oddCount_le_steps K r
      -- From `hr : 2^(p*(K+1)) < 3^(q*(b+1))`, take `eln` to get `α * K ≤ b + 1`:
      have hb_lb : α * ofNat K ≤ ofNat b + 1 := by
        have hln := eln_strictMono (ofNat_pos (pow2_pos_d _)) (ofNat_lt_iff.mpr hr)
        rw [ofNat_pow, ofNat_pow, eln_pow (ofNat_pos (by decide)) _,
            eln_pow (ofNat_pos (by decide)) _, ofNat_mul, ofNat_mul,
            ofNat_add, ofNat_add, ofNat_one] at hln
        have hdiv := mul_lt_mul_of_pos_right hln (inv_pos hden_pos)
        have hden_ne : ofNat q * eln (ofNat 3) ≠ 0 := (ne_of_lt hden_pos).symm
        have hL : ofNat p * (ofNat K + 1) * eln (ofNat 2) * inv (ofNat q * eln (ofNat 3)) =
            α * (ofNat K + 1) := by dsimp only [α]; rw [div_eq_mul_inv]; grind
        have hR : ofNat q * (ofNat b + 1) * eln (ofNat 3) * inv (ofNat q * eln (ofNat 3)) =
            ofNat b + 1 := by
          have : ofNat q * (ofNat b + 1) * eln (ofNat 3) * inv (ofNat q * eln (ofNat 3)) =
              (ofNat b + 1) * ((ofNat q * eln (ofNat 3)) * inv (ofNat q * eln (ofNat 3))) := by grind
          rw [this, EReal.mul_inv_cancel hden_ne, EReal.mul_one]
        rw [hL, hR] at hdiv
        grind
      -- Rewrite RHS as `(1 - α)^K * (α / (1 - α))^b`:
      have hRHS_eq : α ^ b * (1 - α) ^ (K - b) = (1 - α) ^ K * (α / (1 - α)) ^ b := by
        have hKsplit : (1 - α) ^ K = (1 - α) ^ b * (1 - α) ^ (K - b) := by
          rw [← EReal.pow_add]; congr 1; omega
        have hdiv_pow : (α / (1 - α)) ^ b = α ^ b * inv ((1 - α) ^ b) := by
          clear hKsplit hb_lb hr
          induction b with
          | zero =>
            rw [er_pow_zero_d, er_pow_zero_d, er_pow_zero_d]
            have h1 : inv (1 : EReal) = 1 := by
              have := EReal.mul_inv_cancel (ne_of_lt zero_lt_one).symm; rwa [EReal.one_mul] at this
            rw [h1, EReal.mul_one]
          | succ m ihm =>
            rw [er_pow_succ_d, er_pow_succ_d, er_pow_succ_d, ihm, div_eq_mul_inv, inv_mul_rev]
            grind
        rw [hKsplit, hdiv_pow]
        have hne_p : (1 - α) ^ b ≠ 0 := (ne_of_lt (EReal.pow_pos h1a_pos b)).symm
        have : (1 - α) ^ b * (1 - α) ^ (K - b) * (α ^ b * inv ((1 - α) ^ b)) =
            α ^ b * (1 - α) ^ (K - b) * ((1 - α) ^ b * inv ((1 - α) ^ b)) := by grind
        rw [this, EReal.mul_inv_cancel hne_p, EReal.mul_one]
      rw [hRHS_eq, ← hexp_H]
      -- Need `((1 - α) / α) * ((1 - α)^K * rpow (α / (1 - α)) (α * K)) ≤ (1 - α)^K * (α / (1 - α))^b`:
      have hinv_ratio : (1 - α) / α = inv (α / (1 - α)) := by
        rw [div_eq_mul_inv, div_eq_mul_inv, inv_mul_rev, EReal.inv_inv (ne_of_lt h1a_pos).symm, EReal.mul_comm]
      have hpow_le : inv (α / (1 - α)) * rpow (α / (1 - α)) (α * ofNat K) ≤ (α / (1 - α)) ^ b := by
        have hr_pos := div_pos hα_pos h1a_pos
        rw [← rpow_nat hr_pos b]
        have hinv_r : inv (α / (1 - α)) = rpow (α / (1 - α)) (-1) := by
          unfold rpow; rw [EReal.neg_mul, EReal.one_mul, eexp_neg, eexp_eln hr_pos]
        rw [hinv_r, ← rpow_add]
        unfold rpow
        apply eexp_mono
        exact mul_le_mul_of_nonneg_right (by grind : -1 + α * ofNat K ≤ ofNat b) (le_of_lt hln_ratio_pos)
      have hm := mul_le_mul_of_nonneg_left hpow_le (le_of_lt (EReal.pow_pos h1a_pos K))
      rw [hinv_ratio]; grind
    -- Sum `hpt` over all `r < 2^K`:
    have hsum_er : ofNat (countModPow2 K Q) * (((1 - α) / α) * rpow (ofNat 2) (-(ofNat K * binEntropy2 α))) ≤ 1 := by
      have hgen := sumRangeR_pow_oddCount_er K α (1 - α)
      have hsum1 : α + (1 - α) = 1 := by grind
      have h1pow : ∀ m : Nat, (1 : EReal) ^ m = 1 := fun m => by
        induction m with
        | zero => rfl
        | succ m ihm => rw [er_pow_succ_d, ihm, EReal.mul_one]
      rw [hsum1, h1pow K] at hgen
      have hcast_cnt : ∀ N (f : Nat → Nat) (c : EReal),
          ofNat (sumRange N f) * c = sumRangeR N (fun r => ofNat (f r) * c) := by
        intro N f c; induction N with
        | zero => simp [sumRange, sumRangeR, ofNat_zero, EReal.zero_mul]
        | succ N ihN => simp only [sumRange, sumRangeR_succ, ofNat_add, EReal.add_mul, ihN]
      unfold countModPow2
      rw [hcast_cnt]
      conv => rhs; rw [← hgen]
      have hle_sum : ∀ N (f g : Nat → EReal), (∀ r, r < N → f r ≤ g r) → sumRangeR N f ≤ sumRangeR N g := by
        intro N f g h; induction N with
        | zero => exact le_refl 0
        | succ N ihN =>
          simp only [sumRangeR_succ]
          exact add_le_add (ihN fun r hr => h r (by omega)) (h N (by omega))
      apply hle_sum
      intro r _
      by_cases hr : Q r
      · simp only [hr, ↓reduceIte, ofNat_one, EReal.one_mul]
        exact hpt r hr
      · simp only [hr, ↓reduceIte, ofNat_zero, EReal.zero_mul]
        exact EReal.mul_nonneg (le_of_lt (EReal.pow_pos hα_pos _)) (le_of_lt (EReal.pow_pos h1a_pos _))
    -- Solve for `ofNat (countModPow2 K Q)`:
    have hmod_le : ofNat (countModPow2 K Q) ≤ (α / (1 - α)) * rpow (ofNat 2) (ofNat K * binEntropy2 α) := by
      have hmult_pos : 0 < (α / (1 - α)) * rpow (ofNat 2) (ofNat K * binEntropy2 α) :=
        EReal.mul_pos (div_pos hα_pos h1a_pos) (rpow_pos _ _)
      have hm := mul_le_mul_of_nonneg_right hsum_er (le_of_lt hmult_pos)
      rw [EReal.one_mul] at hm
      have hcancel : (((1 - α) / α) * rpow (ofNat 2) (-(ofNat K * binEntropy2 α))) *
          ((α / (1 - α)) * rpow (ofNat 2) (ofNat K * binEntropy2 α)) = 1 := by
        have hc1 : ((1 - α) / α) * (α / (1 - α)) = 1 := by
          rw [div_eq_mul_inv, div_eq_mul_inv]
          have c1 := EReal.mul_inv_cancel (ne_of_lt hα_pos).symm
          have c2 := EReal.mul_inv_cancel (ne_of_lt h1a_pos).symm
          grind
        have hc2 : rpow (ofNat 2) (-(ofNat K * binEntropy2 α)) * rpow (ofNat 2) (ofNat K * binEntropy2 α) = 1 := by
          rw [← rpow_add, show -(ofNat K * binEntropy2 α) + ofNat K * binEntropy2 α = 0 by grind, rpow_zero]
        grind
      rw [EReal.mul_assoc, hcancel, EReal.mul_one] at hm
      exact hm
    -- Bound `ofNat (K ^ 2) ≤ ofNat 16 * rpow (ofNat 2) (ofNat K * binEntropy2 α)`:
    have hK2_le : ofNat (K ^ 2) ≤ ofNat 16 * rpow (ofNat 2) (ofNat K * binEntropy2 α) := by
      have hnat3 := sq_pow3_le_const_pow2 K
      have her3 : (ofNat (K ^ 2)) ^ 3 ≤ (ofNat 16 * rpow (ofNat 2) (ofNat K / ofNat 3)) ^ 3 := by
        rw [EReal.mul_pow, ← ofNat_pow, ← ofNat_pow]
        have hr3 : (rpow (ofNat 2) (ofNat K / ofNat 3)) ^ 3 = ofNat (2 ^ K) := by
          rw [← rpow_nat (rpow_pos _ _) 3, rpow_mul]
          have h3ne : (ofNat 3 : EReal) ≠ 0 := (ne_of_lt (ofNat_pos (by decide : 0 < 3))).symm
          rw [div_eq_mul_inv, EReal.mul_assoc, EReal.inv_mul_cancel h3ne, EReal.mul_one,
              rpow_nat (ofNat_pos (by decide)) K, ofNat_pow]
        rw [hr3, ← ofNat_mul]
        exact ofNat_le_iff.mpr hnat3
      -- Deduce `ofNat (K^2) ≤ ofNat 16 * rpow 2 (K / 3)` by monotonicity of `x ↦ x^3` on `x ≥ 0`:
      have hK2_13 : ofNat (K ^ 2) ≤ ofNat 16 * rpow (ofNat 2) (ofNat K / ofNat 3) := by
        apply Classical.byContradiction
        intro hnot
        have hlt := EReal.not_le.mp hnot
        have hpos_r : (0 : EReal) < ofNat 16 * rpow (ofNat 2) (ofNat K / ofNat 3) :=
          EReal.mul_pos (ofNat_pos (by decide)) (rpow_pos _ _)
        have hpos_l : (0 : EReal) < ofNat (K ^ 2) := lt_trans hpos_r hlt
        have hsq_lt : (ofNat 16 * rpow (ofNat 2) (ofNat K / ofNat 3)) ^ 2 < (ofNat (K ^ 2)) ^ 2 := by
          rw [er_pow_succ_d, er_pow_succ_d, er_pow_zero_d, EReal.one_mul,
              er_pow_succ_d, er_pow_succ_d, er_pow_zero_d, EReal.one_mul]
          exact lt_trans (mul_lt_mul_of_pos_left hlt hpos_r) (mul_lt_mul_of_pos_right hlt hpos_l)
        have hcube_lt : (ofNat 16 * rpow (ofNat 2) (ofNat K / ofNat 3)) ^ 3 < (ofNat (K ^ 2)) ^ 3 := by
          rw [er_pow_succ_d, er_pow_succ_d]
          exact lt_trans (mul_lt_mul_of_pos_left hlt (EReal.pow_pos hpos_r 2))
            (mul_lt_mul_of_pos_right hsq_lt hpos_l)
        exact lt_irrefl _ (lt_of_le_of_lt her3 hcube_lt)
      -- Now use `K / 3 ≤ K * binEntropy2 α`:
      have hr_mono : rpow (ofNat 2) (ofNat K / ofNat 3) ≤ rpow (ofNat 2) (ofNat K * binEntropy2 α) := by
        unfold rpow
        apply eexp_mono
        have hle_exp : ofNat K / ofNat 3 ≤ ofNat K * binEntropy2 α := by
          have := mul_le_mul_of_nonneg_left (le_of_lt hH_gt_13) (ofNat_nonneg K)
          rwa [div_eq_mul_inv, EReal.one_mul, ← div_eq_mul_inv] at this
        exact mul_le_mul_of_nonneg_right hle_exp (le_of_lt hln2_pos)
      exact le_trans hK2_13 (mul_le_mul_of_nonneg_left hr_mono (ofNat_nonneg 16))
    -- Finally combine `hcnt`, `hK2_le`, `hmod_le`, and `rpow (ofNat 2) (K * H) ≤ rpow (ofNat X) H`:
    have h2K_le_X : rpow (ofNat 2) (ofNat K * binEntropy2 α) ≤ rpow (ofNat X) (binEntropy2 α) := by
      have h1 : rpow (ofNat 2) (ofNat K * binEntropy2 α) = rpow (ofNat (2 ^ K)) (binEntropy2 α) := by
        rw [← rpow_mul, rpow_nat (ofNat_pos (by decide)) K, ofNat_pow]
      rw [h1]
      exact rpow_mono_base (ofNat_pos (pow2_pos_d K)) (ofNat_le_iff.mpr hK_le) (le_of_lt hH_pos)
    have hcnt_er : ofNat (countPred (NeverDropsBelowPow p q) X) ≤
        ofNat (K ^ 2) + ofNat 2 * ofNat (countModPow2 K Q) := by
      have h := ofNat_le_iff.mpr hcnt
      rwa [ofNat_add, ofNat_mul] at h
    have hcomb : ofNat (K ^ 2) + ofNat 2 * ofNat (countModPow2 K Q) ≤
        (ofNat 16 + ofNat 2 * (α / (1 - α))) * rpow (ofNat 2) (ofNat K * binEntropy2 α) := by
      have h2m := mul_le_mul_of_nonneg_left hmod_le (ofNat_nonneg 2)
      have ha := add_le_add hK2_le h2m
      have hR : ofNat 16 * rpow (ofNat 2) (ofNat K * binEntropy2 α) +
          ofNat 2 * ((α / (1 - α)) * rpow (ofNat 2) (ofNat K * binEntropy2 α)) =
          (ofNat 16 + ofNat 2 * (α / (1 - α))) * rpow (ofNat 2) (ofNat K * binEntropy2 α) := by grind
      rwa [hR] at ha
    have hconst_nn : (0 : EReal) ≤ ofNat 16 + ofNat 2 * (α / (1 - α)) := by
      have : (0 : EReal) ≤ ofNat 16 := ofNat_nonneg 16
      have : 0 ≤ ofNat 2 * (α / (1 - α)) := EReal.mul_nonneg (ofNat_nonneg 2) (le_of_lt (div_pos hα_pos h1a_pos))
      grind
    exact le_trans (le_trans hcnt_er hcomb) (mul_le_mul_of_nonneg_left h2K_le_X hconst_nn)

/-- **HEADLINE THEOREM 3B — STANDARD COLLATZ UNIVERSAL EXACT SHANNON-ENTROPY POWER-SAVING LAW
    (`countPred_stdNeverDropsBelowPow_exact_entropy`)**: -/
theorem countPred_stdNeverDropsBelowPow_exact_entropy {p q : Nat}
    (hp : 1 ≤ p) (hpq : p ≤ q) (h34 : 3 ^ q < 4 ^ p) :
    let α : EReal := (ofNat p * eln (ofNat 2)) / (ofNat q * eln (ofNat 3))
    binEntropy2 α < 1 ∧
    ∀ X : Nat, 1 ≤ X →
      ofNat (countPred (StdNeverDropsBelowPow p q) X) ≤
        (ofNat 16 + ofNat 2 * (α / (1 - α))) * rpow (ofNat X) (binEntropy2 α) := by
  intro α
  obtain ⟨hH, hbd⟩ := countPred_neverDropsBelowPow_exact_entropy hp hpq h34
  refine ⟨hH, fun X hX => ?_⟩
  exact le_trans (ofNat_le_iff.mpr (countPred_mono_pred X (fun _ _ _ h => neverDropsBelowPow_of_std h))) (hbd X hX)

/-- **HEADLINE THEOREM 3C — CONCRETE `x^{4/5}` POWER-SAVING ORBIT-DROP COROLLARY (`countPred_neverDropsBelow_4_5_power_saving`)**:
    For BOTH accelerated `T` and standard `collatz`, the number of integers `x ≤ X` whose orbit
    never drops below `x^{4/5}` (`x^4 ≤ (iter k x)^5`) is strictly power-saving `O(X^{H_2(4/(5 log₂ 3))})`
    with `H_2(4/(5 log₂ 3)) < 1` (`≈ 0.999935 < 1`)! -/
theorem countPred_neverDropsBelow_4_5_power_saving :
    let α45 : EReal := (ofNat 4 * eln (ofNat 2)) / (ofNat 5 * eln (ofNat 3))
    binEntropy2 α45 < 1 ∧
    ∃ C : EReal, 0 < C ∧ ∀ X : Nat, 1 ≤ X →
      ofNat (countPred (NeverDropsBelowPow 4 5) X) ≤ C * rpow (ofNat X) (binEntropy2 α45) ∧
      ofNat (countPred (StdNeverDropsBelowPow 4 5) X) ≤ C * rpow (ofNat X) (binEntropy2 α45) := by
  intro α45
  have h1 := countPred_neverDropsBelowPow_exact_entropy (p := 4) (q := 5) (by decide) (by decide) (by decide)
  have h2 := countPred_stdNeverDropsBelowPow_exact_entropy (p := 4) (q := 5) (by decide) (by decide) (by decide)
  have hln2_pos : (0 : EReal) < eln (ofNat 2) := by
    rw [← eln_one]; exact eln_strictMono zero_lt_one (ofNat_lt_iff.mpr (by decide))
  have hln3_pos : (0 : EReal) < eln (ofNat 3) := by
    rw [← eln_one]; exact eln_strictMono zero_lt_one (ofNat_lt_iff.mpr (by decide))
  have hα_pos : 0 < α45 :=
    div_pos (EReal.mul_pos (ofNat_pos (by decide)) hln2_pos) (EReal.mul_pos (ofNat_pos (by decide)) hln3_pos)
  have hα_lt1 : α45 < 1 := by
    have hlt : ofNat (2 ^ 4) < ofNat (3 ^ 5) := ofNat_lt_iff.mpr (by decide)
    have hln := eln_strictMono (ofNat_pos (by decide)) hlt
    rw [ofNat_pow, ofNat_pow, eln_pow (ofNat_pos (by decide)) 4, eln_pow (ofNat_pos (by decide)) 5] at hln
    have hden_pos := EReal.mul_pos (ofNat_pos (by decide : 0 < 5)) hln3_pos
    have hm := mul_lt_mul_of_pos_right hln (inv_pos hden_pos)
    rw [EReal.mul_inv_cancel (ne_of_lt hden_pos).symm] at hm
    dsimp only [α45]; rwa [div_eq_mul_inv]
  have hC_pos : (0 : EReal) < ofNat 16 + ofNat 2 * (α45 / (1 - α45)) := by
    have h1a : 0 < 1 - α45 := by grind
    have h2r : 0 < ofNat 2 * (α45 / (1 - α45)) := EReal.mul_pos (ofNat_pos (by decide)) (div_pos hα_pos h1a)
    have h16 : (0 : EReal) < ofNat 16 := ofNat_pos (by decide)
    grind
  exact ⟨h1.1, ofNat 16 + ofNat 2 * (α45 / (1 - α45)), hC_pos, fun X hX => ⟨h1.2 X hX, h2.2 X hX⟩⟩

/-- **HEADLINE THEOREM 3D — EXACT SHANNON-ENTROPY BOUND `O(X^{H_2(1 / log₂ 3)})` ON ALL GLOBAL FUTURE MINIMA
    (`countPred_globalFutureMin_exact_entropy`)**:
    Sharpens `O(X^{19/20})` all the way down to the exact Shannon entropy `H_2(1 / log₂ 3) ≈ 0.949956 < 1`! -/
theorem countPred_globalFutureMin_exact_entropy :
    let α1 : EReal := eln (ofNat 2) / eln (ofNat 3)
    binEntropy2 α1 < 1 ∧
    ∃ C : EReal, 0 < C ∧ ∀ X : Nat, 1 ≤ X →
      ofNat (countPred IsGlobalFutureMin X) ≤ C * rpow (ofNat X) (binEntropy2 α1) ∧
      ofNat (countPred IsStdGlobalFutureMin X) ≤ C * rpow (ofNat X) (binEntropy2 α1) := by
  intro α1
  have h1 := countPred_neverDropsBelowPow_exact_entropy (p := 1) (q := 1) (by decide) (by decide) (by decide)
  have hα_eq : (ofNat 1 * eln (ofNat 2)) / (ofNat 1 * eln (ofNat 3)) = α1 := by
    dsimp only [α1]; rw [ofNat_one, EReal.one_mul, EReal.one_mul]
  rw [hα_eq] at h1
  have hln2_pos : (0 : EReal) < eln (ofNat 2) := by
    rw [← eln_one]; exact eln_strictMono zero_lt_one (ofNat_lt_iff.mpr (by decide))
  have hln3_pos : (0 : EReal) < eln (ofNat 3) := by
    rw [← eln_one]; exact eln_strictMono zero_lt_one (ofNat_lt_iff.mpr (by decide))
  have hα_pos : 0 < α1 := div_pos hln2_pos hln3_pos
  have hα_lt1 : α1 < 1 := by
    have hln := eln_strictMono (ofNat_pos (by decide)) (ofNat_lt_iff.mpr (by decide : 2 < 3))
    have hm := mul_lt_mul_of_pos_right hln (inv_pos hln3_pos)
    rw [EReal.mul_inv_cancel (ne_of_lt hln3_pos).symm] at hm
    dsimp only [α1]; rwa [div_eq_mul_inv]
  have hC_pos : (0 : EReal) < ofNat 16 + ofNat 2 * (α1 / (1 - α1)) := by
    have h1a : 0 < 1 - α1 := by grind
    have h2r : 0 < ofNat 2 * (α1 / (1 - α1)) := EReal.mul_pos (ofNat_pos (by decide)) (div_pos hα_pos h1a)
    have h16 : (0 : EReal) < ofNat 16 := ofNat_pos (by decide)
    grind
  refine ⟨h1.1, ofNat 16 + ofNat 2 * (α1 / (1 - α1)), hC_pos, fun X hX => ?_⟩
  have hsub1 : countPred IsGlobalFutureMin X ≤ countPred (NeverDropsBelowPow 1 1) X :=
    countPred_mono_pred X (fun _ _ _ h => ⟨h.1, fun k => by simpa using h.2 k⟩)
  have hsub2 : countPred IsStdGlobalFutureMin X ≤ countPred IsGlobalFutureMin X :=
    countPred_mono_pred X (fun _ _ _ h => isGlobalFutureMin_of_std h)
  exact ⟨le_trans (ofNat_le_iff.mpr hsub1) (h1.2 X hX),
         le_trans (ofNat_le_iff.mpr (Nat.le_trans hsub2 hsub1)) (h1.2 X hX)⟩

end Part3

end DistinctnessCycleLawAndFutureMinimaDensity
end CollatzMoonshot
