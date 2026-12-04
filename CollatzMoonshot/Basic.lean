/-!
# CollatzMoonshot.Basic

Core definitions of the standard Collatz map, the shortcut (Terras) map `T`,
equivalence of their termination properties, strong-induction reduction to finite
stopping time, and fundamental obstruction properties of any minimal counterexample
(including no-descent and branch-coalescence elimination).

Every theorem in this file is completely verified with zero `sorry` and no custom axioms.
-/

namespace CollatzMoonshot

/-- The standard Collatz map: `n / 2` if even, `3 * n + 1` if odd. -/
def collatz (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

/-- The shortcut (Terras) Collatz map: `n / 2` if even, `(3 * n + 1) / 2` if odd. -/
def T (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- `iter f k n` is the `k`-fold iterate `f^[k] n`. -/
def iter (f : Nat → Nat) : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => iter f k (f n)

/-- `n` reaches `1` under the shortcut map `T`. -/
def ReachesOne (n : Nat) : Prop :=
  ∃ k, iter T k n = 1

/-- `n` reaches `1` under the standard Collatz map. -/
def StdReachesOne (n : Nat) : Prop :=
  ∃ k, iter collatz k n = 1

/-- The Collatz Conjecture (shortcut formulation). -/
def CollatzConjecture : Prop :=
  ∀ n, n ≥ 1 → ReachesOne n

/-- The Collatz Conjecture (standard formulation). -/
def StdCollatzConjecture : Prop :=
  ∀ n, n ≥ 1 → StdReachesOne n

/-- Finite stopping time property: every `n ≥ 2` eventually strictly decreases under `T`. -/
def FiniteStoppingTime : Prop :=
  ∀ n, n ≥ 2 → ∃ k, iter T k n < n

/-! ### Basic Iteration Lemmas -/

theorem iter_zero (f : Nat → Nat) (n : Nat) : iter f 0 n = n := rfl

theorem iter_succ_left (f : Nat → Nat) (k n : Nat) :
    iter f (k + 1) n = iter f k (f n) := rfl

theorem iter_succ_right (f : Nat → Nat) (k n : Nat) :
    iter f (k + 1) n = f (iter f k n) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => exact ih (f n)

theorem iter_add (f : Nat → Nat) (a b n : Nat) :
    iter f (a + b) n = iter f b (iter f a n) := by
  induction a generalizing n with
  | zero => simp [iter]
  | succ a ih =>
    rw [Nat.succ_add, iter_succ_left, ih (f n), iter_succ_left]

/-! ### Elementary Properties of `T` and `collatz` -/

theorem T_even {n : Nat} (h : n % 2 = 0) : T n = n / 2 := by
  simp [T, h]

theorem T_odd {n : Nat} (h : n % 2 = 1) : T n = (3 * n + 1) / 2 := by
  simp [T, h]

theorem T_zero : T 0 = 0 := rfl
theorem T_one : T 1 = 2 := rfl
theorem T_two : T 2 = 1 := rfl

theorem T_pos {n : Nat} (h : n ≥ 1) : T n ≥ 1 := by
  unfold T
  split <;> omega

theorem iter_T_pos {n : Nat} (k : Nat) (h : n ≥ 1) : iter T k n ≥ 1 := by
  induction k generalizing n with
  | zero => exact h
  | succ k ih => exact ih (T_pos h)

theorem collatz_even {n : Nat} (h : n % 2 = 0) : collatz n = n / 2 := by
  simp [collatz, h]

theorem collatz_odd {n : Nat} (h : n % 2 = 1) : collatz n = 3 * n + 1 := by
  simp [collatz, h]

theorem collatz_pos {n : Nat} (h : n ≥ 1) : collatz n ≥ 1 := by
  unfold collatz
  split <;> omega

/-! ### Equivalence Between Standard `collatz` and Shortcut `T` -/

/-- One step of `T` equals either 1 step (if even) or 2 steps (if odd) of `collatz`. -/
theorem T_eq_iter_collatz (n : Nat) :
    ∃ s, s ≥ 1 ∧ iter collatz s n = T n := by
  by_cases h : n % 2 = 0
  · refine ⟨1, by omega, ?_⟩
    simp [iter, collatz_even h, T_even h]
  · have hodd : n % 2 = 1 := by omega
    refine ⟨2, by omega, ?_⟩
    have heven : (3 * n + 1) % 2 = 0 := by omega
    simp [iter, collatz_odd hodd, collatz_even heven, T_odd hodd]

/-- Every iterate of `T` is an iterate of `collatz`. -/
theorem iter_T_eq_iter_collatz (k n : Nat) :
    ∃ s, iter collatz s n = iter T k n := by
  induction k generalizing n with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    obtain ⟨s1, _, hs1⟩ := T_eq_iter_collatz n
    obtain ⟨s2, hs2⟩ := ih (T n)
    refine ⟨s1 + s2, ?_⟩
    rw [iter_add, hs1, hs2, iter_succ_left]

/-- Every iterate of `collatz` either equals an iterate of `T` or its next `collatz` step does. -/
theorem iter_collatz_sync (s n : Nat) :
    (∃ k, iter T k n = iter collatz s n) ∨
    (∃ k, iter T k n = iter collatz (s + 1) n) := by
  induction s with
  | zero => exact Or.inl ⟨0, rfl⟩
  | succ s ih =>
    rcases ih with ⟨k, hk⟩ | ⟨k, hk⟩
    · let x := iter collatz s n
      by_cases h : x % 2 = 0
      · left
        refine ⟨k + 1, ?_⟩
        rw [iter_succ_right, hk, T_even h, iter_succ_right, collatz_even h]
      · have hodd : x % 2 = 1 := by omega
        have heven : (3 * x + 1) % 2 = 0 := by omega
        right
        refine ⟨k + 1, ?_⟩
        rw [iter_succ_right, hk, T_odd hodd, iter_succ_right, iter_succ_right,
            collatz_odd hodd, collatz_even heven]
    · left
      exact ⟨k, hk⟩

theorem reachesOne_of_iter (k n : Nat) (h : ReachesOne (iter T k n)) : ReachesOne n := by
  obtain ⟨j, hj⟩ := h
  exact ⟨k + j, by rw [iter_add, hj]⟩

theorem iter_T_one_reachesOne (k : Nat) : ReachesOne (iter T k 1) := by
  induction k with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    rw [iter_succ_right]
    obtain ⟨j, hj⟩ := ih
    -- Show iter T k 1 is 1 or 2 directly
    suffices h12 : ∀ m, iter T m 1 = 1 ∨ iter T m 1 = 2 by
      rcases h12 k with h1 | h2
      · rw [h1, T_one]; exact ⟨1, rfl⟩
      · rw [h2, T_two]; exact ⟨0, rfl⟩
    intro m
    induction m with
    | zero => exact Or.inl rfl
    | succ m ihm =>
      rw [iter_succ_right]
      rcases ihm with h1 | h2
      · rw [h1, T_one]; exact Or.inr rfl
      · rw [h2, T_two]; exact Or.inl rfl

/-- If `n` reaches `1`, then every iterate `T^[k] n` also reaches `1`. -/
theorem reachesOne_iter {n : Nat} (k : Nat) (h : ReachesOne n) :
    ReachesOne (iter T k n) := by
  obtain ⟨j, hj⟩ := h
  by_cases hle : k ≤ j
  · refine ⟨j - k, ?_⟩
    rw [← iter_add, Nat.add_sub_cancel' hle, hj]
  · have hlt : j ≤ k := by omega
    have hsplit : iter T k n = iter T (k - j) 1 := by
      rw [← hj, ← iter_add, Nat.add_sub_cancel' hlt]
    rw [hsplit]
    exact iter_T_one_reachesOne (k - j)

theorem reachesOne_iff_stdReachesOne (n : Nat) :
    ReachesOne n ↔ StdReachesOne n := by
  constructor
  · intro ⟨k, hk⟩
    obtain ⟨s, hs⟩ := iter_T_eq_iter_collatz k n
    exact ⟨s, by rw [hs, hk]⟩
  · intro ⟨s, hs⟩
    rcases iter_collatz_sync s n with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨k, by rw [hk, hs]⟩
    · have h4 : iter collatz (s + 1) n = 4 := by
        rw [iter_succ_right, hs]; decide
      rw [h4] at hk
      refine ⟨k + 2, ?_⟩
      rw [iter_add, hk]; decide

theorem collatzConjecture_iff_std :
    CollatzConjecture ↔ StdCollatzConjecture := by
  constructor <;> intro h n hn
  · exact (reachesOne_iff_stdReachesOne n).mp (h n hn)
  · exact (reachesOne_iff_stdReachesOne n).mpr (h n hn)

/-! ### Strong Induction Reduction to Finite Stopping Time -/

/--
**Well-Founded Descent Reduction**:
To prove the Collatz Conjecture for all `n ≥ 1`, it suffices to prove that every
`n ≥ 2` eventually drops strictly below `n` under `T`.
-/
theorem collatz_of_finite_stopping_time (h : FiniteStoppingTime) : CollatzConjecture := by
  intro n
  refine Nat.strongRecOn (motive := fun n => n ≥ 1 → ReachesOne n) n ?_
  intro n ih hn
  by_cases h1 : n = 1
  · subst h1; exact ⟨0, rfl⟩
  · have h2 : n ≥ 2 := by omega
    obtain ⟨k, hk⟩ := h n h2
    have hpos : iter T k n ≥ 1 := iter_T_pos k hn
    exact reachesOne_of_iter k n (ih (iter T k n) hk hpos)

theorem collatz_iff_finite_stopping_time :
    CollatzConjecture ↔ FiniteStoppingTime := by
  constructor
  · intro h n hn
    obtain ⟨k, hk⟩ := h n (by omega)
    exact ⟨k, by omega⟩
  · exact collatz_of_finite_stopping_time

/-! ### Minimal Counterexample Principle & Coalescence Obstruction -/

/-- `n` is a minimal counterexample to the Collatz Conjecture. -/
def IsMinimalCounterexample (n : Nat) : Prop :=
  n ≥ 2 ∧ ¬ ReachesOne n ∧ ∀ m, 1 ≤ m → m < n → ReachesOne m

/-- If any positive integer fails to reach `1`, there exists a smallest such integer. -/
theorem exists_minimal_counterexample (h : ¬ CollatzConjecture) :
    ∃ n, IsMinimalCounterexample n := by
  have hex : ∃ n, n ≥ 1 ∧ ¬ ReachesOne n := by
    apply Classical.byContradiction
    intro hne
    apply h
    intro n hn
    apply Classical.byContradiction
    intro hnr
    exact hne ⟨n, hn, hnr⟩
  obtain ⟨n0, hn0_pos, hn0_nr⟩ := hex
  -- Strong induction finds the least counterexample ≤ n0
  suffices ∀ bound, ∀ n ≤ bound, n ≥ 1 → ¬ ReachesOne n → ∃ m, IsMinimalCounterexample m from
    this n0 n0 (Nat.le_refl n0) hn0_pos hn0_nr
  intro bound
  induction bound with
  | zero =>
    intro n hle hpos _
    omega
  | succ b ih =>
    intro n hle hpos hnr
    by_cases hsmall : ∃ m, 1 ≤ m ∧ m < n ∧ ¬ ReachesOne m
    · obtain ⟨m, hm1, hmn, hmnr⟩ := hsmall
      exact ih m (by omega) hm1 hmnr
    · have hall : ∀ m, 1 ≤ m → m < n → ReachesOne m := by
        intro m hm1 hmn
        apply Classical.byContradiction
        intro hmnr
        exact hsmall ⟨m, hm1, hmn, hmnr⟩
      have hn2 : n ≥ 2 := by
        by_cases h1 : n = 1
        · subst h1; exact False.elim (hnr ⟨0, rfl⟩)
        · omega
      exact ⟨n, hn2, hnr, hall⟩

/-- A minimal counterexample can never drop strictly below itself. -/
theorem minimal_counterexample_never_descends {n : Nat}
    (hmin : IsMinimalCounterexample n) (k : Nat) :
    iter T k n ≥ n := by
  by_cases hge : iter T k n ≥ n
  · exact hge
  · have hdesc : iter T k n < n := by omega
    have hpos : iter T k n ≥ 1 := iter_T_pos k (by omega)
    have hreach := hmin.2.2 (iter T k n) hpos hdesc
    exact False.elim (hmin.2.1 (reachesOne_of_iter k n hreach))

/--
**Branch Coalescence Obstruction**:
A minimal counterexample `n` can never merge with the trajectory of any strictly
smaller positive integer `m < n`.
-/
theorem minimal_counterexample_no_coalescence {n m : Nat}
    (hmin : IsMinimalCounterexample n) (hm_pos : 1 ≤ m) (hm_lt : m < n)
    (a k : Nat) (hmerge : iter T a m = iter T k n) : False := by
  have hm_reach : ReachesOne m := hmin.2.2 m hm_pos hm_lt
  have h_img_reach : ReachesOne (iter T k n) := by
    rw [← hmerge]
    exact reachesOne_iter a hm_reach
  exact hmin.2.1 (reachesOne_of_iter k n h_img_reach)

/-! ### Universal Odd-Prefix Coalescence Family (Infinite Family of Eliminated Classes) -/

/-- Along odd steps, the map `n ↦ 2 * n + 1` commutes with `T`. -/
theorem T_two_mul_add_one {n : Nat} (hodd : n % 2 = 1) :
    T (2 * n + 1) = 2 * T n + 1 := by
  have hodd2 : (2 * n + 1) % 2 = 1 := by omega
  rw [T_odd hodd2, T_odd hodd]
  omega

/--
**Core Coalescence Identity**:
For every `x : Nat`, `T^[4] (16*x + 3) = T^[3] (8*x + 1)`.
-/
theorem T4_16x3_eq_T3_8x1 (x : Nat) :
    iter T 4 (16 * x + 3) = iter T 3 (8 * x + 1) := by
  have h1 : T (16 * x + 3) = 24 * x + 5 := by
    rw [T_odd (by omega)]; omega
  have h2 : T (24 * x + 5) = 36 * x + 8 := by
    rw [T_odd (by omega)]; omega
  have h3 : T (36 * x + 8) = 18 * x + 4 := by
    rw [T_even (by omega)]; omega
  have h4 : T (18 * x + 4) = 9 * x + 2 := by
    rw [T_even (by omega)]; omega
  have g1 : T (8 * x + 1) = 12 * x + 2 := by
    rw [T_odd (by omega)]; omega
  have g2 : T (12 * x + 2) = 6 * x + 1 := by
    rw [T_even (by omega)]; omega
  have g3 : T (6 * x + 1) = 9 * x + 2 := by
    rw [T_odd (by omega)]; omega
  simp [iter, h1, h2, h3, h4, g1, g2, g3]

/-- Iterated commutation of `n ↦ 2 * n + 1` through `s` consecutive odd steps. -/
theorem iter_T_two_mul_add_one (s n : Nat)
    (hodd : ∀ i, i < s → iter T i n % 2 = 1) :
    iter T s (2 * n + 1) = 2 * iter T s n + 1 := by
  induction s generalizing n with
  | zero => rfl
  | succ s ih =>
    have h0 : n % 2 = 1 := hodd 0 (by omega)
    rw [iter_succ_left, T_two_mul_add_one h0, iter_succ_left]
    apply ih (T n)
    intro i hi
    have := hodd (i + 1) (by omega)
    simpa [iter_succ_left] using this

/--
**Infinite Odd-Prefix Coalescence Theorem**:
For ANY `s : Nat` and ANY `n ≥ 1` whose first `s` iterates are odd and whose `s`-th
iterate satisfies `T^[s] n ≡ 1 (mod 8)`, the number `2 * n + 1` coalesces into the
orbit of `n` (`T^[s+4] (2*n+1) = T^[s+3] n`) and therefore **cannot** be a minimal
counterexample.

For `s = 0` this eliminates `16x + 3`; for `s = 2` it eliminates `64x + 15` (a class
that has *not* yet contracted since `3^4 = 81 > 64`), and similarly for every `s ≥ 0`.
-/
theorem no_minimal_counterexample_odd_prefix_coalescence {s n : Nat}
    (hn : n ≥ 1)
    (hodd : ∀ i, i < s → iter T i n % 2 = 1)
    (hmod : iter T s n % 8 = 1) :
    ¬ IsMinimalCounterexample (2 * n + 1) := by
  intro hmin
  have hcomm := iter_T_two_mul_add_one s n hodd
  let x := iter T s n / 8
  have hxs : iter T s n = 8 * x + 1 := by omega
  have hxs2 : 2 * (8 * x + 1) + 1 = 16 * x + 3 := by omega
  have hmerge : iter T (s + 3) n = iter T (s + 4) (2 * n + 1) := by
    rw [iter_add, iter_add, hcomm, hxs, hxs2, T4_16x3_eq_T3_8x1]
  exact minimal_counterexample_no_coalescence hmin hn (by omega) (s + 3) (s + 4) hmerge

end CollatzMoonshot
