import CollatzMoonshot.Basic

/-!
# CollatzMoonshot.Syracuse

Formalizes the **compressed Syracuse map** `S` on odd positive integers using the exact
2-adic valuation `v2` (count of trailing binary zeros / `ctz`), the standard formulation
used in modern analytic and Diophantine Collatz literature (Tao 2019, Simons–de Weger).

## Key Theorems Proven Completely (zero `sorry`, zero custom axioms)
1. `v2_mul_oddPart`: `∀ n ≥ 1, 2 ^ (v2 n) * oddPart n = n` and `oddPart n % 2 = 1`.
2. `syracuse_eq_iter_T`: One Syracuse step `S n` equals `iter T (v2 (3 * n + 1)) n`.
3. `collatz_iff_syracuse`: `CollatzConjecture ↔ (∀ n ≥ 1, n % 2 = 1 → ∃ m, iter S m n = 1)`.
4. `syracuse_orbit_eq`: Exact valuation-space orbit identity
   `2 ^ (totalShift m n) * iter S m n = 3 ^ m * n + syracuseConst m n`.
5. `syracuse_cycle_eq`: Every Syracuse cycle of `m ≥ 1` odd steps satisfies
   `3 ^ m < 2 ^ (totalShift m n)` and `(2 ^ (totalShift m n) - 3 ^ m) * n = syracuseConst m n`.
-/

namespace CollatzMoonshot

/-! ### 2-Adic Valuation `v2` and Odd Part `oddPart` -/

/-- The 2-adic valuation `v2 n`: number of factors of 2 dividing `n` (0 for `n = 0`). -/
def v2 (n : Nat) : Nat :=
  if h : n = 0 then 0
  else if n % 2 = 0 then 1 + v2 (n / 2)
  else 0
termination_by n
decreasing_by omega

/-- The odd part of `n`: `n / 2^(v2 n)`. -/
def oddPart (n : Nat) : Nat :=
  if h : n = 0 then 0
  else if n % 2 = 0 then oddPart (n / 2)
  else n
termination_by n
decreasing_by omega

theorem v2_odd {n : Nat} (h : n % 2 = 1) : v2 n = 0 := by
  unfold v2
  have hne : n ≠ 0 := by omega
  have hne2 : n % 2 ≠ 0 := by omega
  simp [hne, hne2]

theorem oddPart_odd {n : Nat} (h : n % 2 = 1) : oddPart n = n := by
  unfold oddPart
  have hne : n ≠ 0 := by omega
  have hne2 : n % 2 ≠ 0 := by omega
  simp [hne, hne2]

theorem v2_even {n : Nat} (hne : n ≠ 0) (heven : n % 2 = 0) :
    v2 n = 1 + v2 (n / 2) := by
  conv => lhs; unfold v2
  simp [hne, heven]

theorem oddPart_even {n : Nat} (hne : n ≠ 0) (heven : n % 2 = 0) :
    oddPart n = oddPart (n / 2) := by
  conv => lhs; unfold oddPart
  simp [hne, heven]

/-- Fundamental 2-adic factorization: for every `n ≥ 1`, `2^(v2 n) * oddPart n = n`,
`oddPart n ≥ 1`, and `oddPart n` is odd. -/
theorem v2_oddPart_spec (n : Nat) :
    n ≥ 1 → 2 ^ v2 n * oddPart n = n ∧ oddPart n ≥ 1 ∧ oddPart n % 2 = 1 := by
  refine Nat.strongRecOn (motive := fun n =>
    n ≥ 1 → 2 ^ v2 n * oddPart n = n ∧ oddPart n ≥ 1 ∧ oddPart n % 2 = 1) n ?_
  intro n ih hn
  have hne : n ≠ 0 := by omega
  by_cases heven : n % 2 = 0
  · have hhalf_pos : n / 2 ≥ 1 := by omega
    have hhalf_lt : n / 2 < n := by omega
    obtain ⟨hfac, hpos, hodd⟩ := ih (n / 2) hhalf_lt hhalf_pos
    rw [v2_even hne heven, oddPart_even hne heven]
    refine ⟨?_, hpos, hodd⟩
    calc
      2 ^ (1 + v2 (n / 2)) * oddPart (n / 2)
          = (2 * 2 ^ v2 (n / 2)) * oddPart (n / 2) := by rw [Nat.pow_add, Nat.pow_one]
      _ = 2 * (2 ^ v2 (n / 2) * oddPart (n / 2)) := by rw [Nat.mul_assoc]
      _ = 2 * (n / 2) := by rw [hfac]
      _ = n := by omega
  · have hodd : n % 2 = 1 := by omega
    rw [v2_odd hodd, oddPart_odd hodd]
    exact ⟨by simp, hn, hodd⟩

/-- Iterating `T` `v2 n` times on `n ≥ 1` strips all trailing zeros and yields `oddPart n`. -/
theorem iter_T_v2_eq_oddPart (n : Nat) :
    n ≥ 1 → iter T (v2 n) n = oddPart n := by
  refine Nat.strongRecOn (motive := fun n => n ≥ 1 → iter T (v2 n) n = oddPart n) n ?_
  intro n ih hn
  have hne : n ≠ 0 := by omega
  by_cases heven : n % 2 = 0
  · rw [v2_even hne heven, oddPart_even hne heven, Nat.add_comm, iter_succ_left, T_even heven]
    exact ih (n / 2) (by omega) (by omega)
  · have hodd : n % 2 = 1 := by omega
    rw [v2_odd hodd, oddPart_odd hodd]
    rfl

/-! ### The Syracuse Map `S` and Step Valuation `stepV2` -/

/-- Step 2-adic valuation `a(n) = v2 (3 * n + 1)`. -/
def stepV2 (n : Nat) : Nat := v2 (3 * n + 1)

/-- The Syracuse map: `S(n) = (3 * n + 1) / 2^(v2 (3 * n + 1))`. -/
def S (n : Nat) : Nat := oddPart (3 * n + 1)

theorem stepV2_ge_one {n : Nat} (hodd : n % 2 = 1) : stepV2 n ≥ 1 := by
  unfold stepV2
  have heven : (3 * n + 1) % 2 = 0 := by omega
  rw [v2_even (by omega) heven]
  omega

theorem S_spec {n : Nat} (hodd : n % 2 = 1) :
    2 ^ stepV2 n * S n = 3 * n + 1 ∧ S n ≥ 1 ∧ S n % 2 = 1 := by
  exact v2_oddPart_spec (3 * n + 1) (by omega)

theorem S_one : S 1 = 1 := by
  unfold S
  rw [oddPart_even (by decide) (by decide),
      oddPart_even (by decide) (by decide),
      oddPart_odd (by decide)]

theorem iter_S_pos_odd {n : Nat} (m : Nat) (hodd : n % 2 = 1) :
    iter S m n ≥ 1 ∧ iter S m n % 2 = 1 := by
  induction m generalizing n with
  | zero =>
    have hn : n ≥ 1 := by omega
    exact ⟨hn, hodd⟩
  | succ m ih =>
    have hS := S_spec hodd
    exact ih hS.2.2

/-- One Syracuse step `S n` equals exactly `stepV2 n` steps of the shortcut map `T`. -/
theorem S_eq_iter_T {n : Nat} (hodd : n % 2 = 1) :
    iter T (stepV2 n) n = S n := by
  unfold stepV2 S
  have heven : (3 * n + 1) % 2 = 0 := by omega
  rw [v2_even (by omega) heven, oddPart_even (by omega) heven]
  rw [Nat.add_comm, iter_succ_left, T_odd hodd]
  exact iter_T_v2_eq_oddPart ((3 * n + 1) / 2) (by omega)

/-! ### Exact Valuation-Space Orbit Identity -/

/-- Total 2-adic shift `A_m(n) = ∑_{j=0}^{m-1} v2(3 * S^[j] n + 1)`. -/
def totalShift : Nat → Nat → Nat
  | 0, _ => 0
  | m + 1, n => totalShift m n + stepV2 (iter S m n)

/-- Exact valuation-space path constant `C_m(n) = ∑_{j=0}^{m-1} 3^(m-1-j) * 2^(A_j(n))`. -/
def syracuseConst : Nat → Nat → Nat
  | 0, _ => 0
  | m + 1, n => 3 * syracuseConst m n + 2 ^ totalShift m n

/-- `iter S m n` equals `iter T (totalShift m n) n` for every odd `n`. -/
theorem iter_S_eq_iter_T_totalShift {n : Nat} (m : Nat) (hodd : n % 2 = 1) :
    iter T (totalShift m n) n = iter S m n := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [totalShift]
    rw [iter_add, ih, iter_succ_right]
    exact S_eq_iter_T (iter_S_pos_odd m hodd).2

/--
**Syracuse Exact Orbit Identity**:
For every odd `n` and every `m : Nat`:
`2 ^ (totalShift m n) * iter S m n = 3 ^ m * n + syracuseConst m n`.
-/
theorem syracuse_orbit_eq {n : Nat} (m : Nat) (hodd : n % 2 = 1) :
    2 ^ totalShift m n * iter S m n = 3 ^ m * n + syracuseConst m n := by
  induction m with
  | zero => simp [totalShift, syracuseConst, iter]
  | succ m ih =>
    simp only [totalShift, syracuseConst]
    rw [iter_succ_right, Nat.pow_add, Nat.mul_assoc]
    have hspec := (S_spec (iter_S_pos_odd m hodd).2).1
    rw [hspec, Nat.pow_succ]
    calc
      2 ^ totalShift m n * (3 * iter S m n + 1)
          = 3 * (2 ^ totalShift m n * iter S m n) + 2 ^ totalShift m n := by
            rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm (2 ^ totalShift m n) 3, Nat.mul_assoc]
      _ = 3 * (3 ^ m * n + syracuseConst m n) + 2 ^ totalShift m n := by rw [ih]
      _ = 3 ^ m * 3 * n + (3 * syracuseConst m n + 2 ^ totalShift m n) := by
            rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 3 (3 ^ m), Nat.add_assoc]

theorem syracuseConst_pos {n : Nat} {m : Nat} (hm : m ≥ 1) :
    syracuseConst m n ≥ 1 := by
  cases m with
  | zero => omega
  | succ m' =>
    simp only [syracuseConst]
    have := Nat.two_pow_pos (totalShift m' n)
    omega

/-- **Syracuse Cycle Equation**: every Syracuse cycle of `m ≥ 1` odd steps satisfies
`3^m < 2^(totalShift m n)` and `(2^(totalShift m n) - 3^m) * n = syracuseConst m n`. -/
theorem syracuse_cycle_eq {n m : Nat} (hodd : n % 2 = 1) (hm : m ≥ 1)
    (hcyc : iter S m n = n) :
    3 ^ m < 2 ^ totalShift m n ∧
    (2 ^ totalShift m n - 3 ^ m) * n = syracuseConst m n := by
  have heq := syracuse_orbit_eq m hodd
  rw [hcyc] at heq
  have hC := syracuseConst_pos (n := n) hm
  have hlt : 3 ^ m * n < 2 ^ totalShift m n * n := by omega
  have h3lt2 : 3 ^ m < 2 ^ totalShift m n := Nat.lt_of_mul_lt_mul_right hlt
  refine ⟨h3lt2, ?_⟩
  rw [Nat.sub_mul]
  omega

/-! ### Exact Equivalence: `CollatzConjecture ↔ SyracuseConjecture` -/

/-- The Syracuse formulation of the Collatz Conjecture (restricted to odd `n ≥ 1`). -/
def SyracuseConjecture : Prop :=
  ∀ n, n ≥ 1 → n % 2 = 1 → ∃ m, iter S m n = 1

/-- Every iterate `T^[k] n` of an odd `n` reaches some `S^[m] n` within `v2` even steps. -/
private theorem iter_T_to_iter_S {n : Nat} (k : Nat) (hodd : n % 2 = 1) :
    ∃ m, oddPart (iter T k n) = iter S m n := by
  induction k with
  | zero =>
    exact ⟨0, by simp [iter, oddPart_odd hodd]⟩
  | succ k ih =>
    obtain ⟨m, hm⟩ := ih
    rw [iter_succ_right]
    have hpos : iter T k n ≥ 1 := iter_T_pos k (by omega)
    by_cases heven : iter T k n % 2 = 0
    · rw [T_even heven]
      have hop := oddPart_even (by omega) heven
      exact ⟨m, by rw [← hop, hm]⟩
    · have hodd_x : iter T k n % 2 = 1 := by omega
      have hx_eq : iter T k n = iter S m n := by
        rw [← oddPart_odd hodd_x, hm]
      rw [T_odd hodd_x, hx_eq]
      refine ⟨m + 1, ?_⟩
      rw [iter_succ_right]
      unfold S
      have heven3 : (3 * iter S m n + 1) % 2 = 0 := by
        have := (iter_S_pos_odd m hodd).2
        omega
      exact (oddPart_even (by omega) heven3).symm

/-- **Exact Equivalence**: `CollatzConjecture ↔ SyracuseConjecture`. -/
theorem collatz_iff_syracuse : CollatzConjecture ↔ SyracuseConjecture := by
  constructor
  · intro hcol n hn hodd
    obtain ⟨k, hk⟩ := hcol n hn
    obtain ⟨m, hm⟩ := iter_T_to_iter_S k hodd
    rw [hk] at hm
    have hop1 : oddPart 1 = 1 := oddPart_odd (by decide)
    rw [hop1] at hm
    exact ⟨m, hm.symm⟩
  · intro hsyr n hn
    have hspec := v2_oddPart_spec n hn
    obtain ⟨m, hm⟩ := hsyr (oddPart n) hspec.2.1 hspec.2.2
    have h1 := iter_T_v2_eq_oddPart n hn
    have h2 := iter_S_eq_iter_T_totalShift m hspec.2.2
    refine ⟨v2 n + totalShift m (oddPart n), ?_⟩
    rw [iter_add, h1, h2, hm]

end CollatzMoonshot
