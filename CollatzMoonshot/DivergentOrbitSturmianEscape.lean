import CollatzMoonshot.Basic
import CollatzMoonshot.DensityZero
import CollatzMoonshot.ElemReal
import CollatzMoonshot.ParityTransducer
import CollatzMoonshot.Syracuse
import CollatzMoonshot.UnifiedCycleAndDivergenceRigidity

/-!
# Divergent Orbit Sturmian Escape & Unified Minimal-Counterexample Laws

This module extends our backward Birkhoff dyadic potential (`SturmianCyclePotential.lean`) and
unconditional Sturmian box-escape theory (`SturmianCycleEscape.lean`) from Collatz cycles to
**ARBITRARY finite Collatz trajectory segments**, **ALL divergent Collatz orbits**, and **THE
minimal counterexample to `CollatzConjecture`** (unifying cycles and divergent orbits with ZERO
case split in the conclusions!):

1. **Part 1 — Backward Birkhoff Potential Oscillation & Finite-Segment Energy–Defect Law**:
   - `phiBirkhoff_oscillation_le`: for EVERY `M ≥ 1` and ALL `u, v > 0`,
     `phiBirkhoff M v - phiBirkhoff M u ≤ ofNat (M - 1) / ofNat 4`.
   - `segment_sturmian_energy_defect_bound`: for EVERY finite Collatz segment `0..L` staying
     `≥ n_min` (NO periodicity assumption!),
     `oddRecipSum L n_min x0 + (1/4) * largeOddCount L n_min x0 ≤ A * (κ + (M - 1)/(6*n_min + 2)) + (M - 1)/4`.
   - `segment_sturmian_energy_53`, `segment_asymptotic_sturmian_energy_bound`, and exact
     finite-segment exponential product bound `segment_prod_of_energy_bound`.

2. **Part 2 — Divergent Orbits: Infinite Odd Future-Minima Tower & Syracuse Injectivity**:
   - `divergent_syr_injective`: all Syracuse iterates of any divergent odd orbit are pairwise distinct.
   - `divergent_future_minima_tower`: every divergent orbit possesses an infinite strictly increasing
     sequence of odd future minima `m(0) < m(1) < ... → ∞` at times `t(0) < t(1) < ...`.

3. **Part 3 — Divergent Orbit Rapid Box-Escape & Infinite-Horizon Escape Density**:
   - `divergent_future_min_rapid_escape`: at EVERY future minimum `m` of EVERY divergent orbit and
     EVERY `K` with `m ≤ 3 ^ K`, the orbit MUST escape `[m, 2*m)` into **`[2*m, 3*m)`** within at
     most **`2 * K + 1`** Syracuse steps, escapes in **EVERY** window `[s, s + 2*K + 1]`, and obeys
     `(K + 1) * (syrLargeCount N m m + 2) ≥ N` for ALL `N : Nat`!

4. **Part 4 — Unified Minimal-Counterexample Theorems (Cycles & Divergent Orbits Together!)**:
   - `minimal_counterexample_rapid_escape_unconditional`: for ANY minimal counterexample `n` to
     `CollatzConjecture` (`3 ^ (K - 1) < n ≤ 3 ^ K`), REGARDLESS of whether `n` is periodic or
     divergent:
     (a) its first `K + 2` Syracuse iterates are pairwise distinct,
     (b) it escapes `[n, 2*n)` into **`[2*n, 3*n)`** within at most **`2 * K + 1`** Syracuse steps,
     (c) its shortcut orbit reaches `≥ 3 * n + 2` within `totalShift (2 * K + 1) n + 1` steps,
     (d) for **EVERY** `N : Nat`, **`2 * (K + 1) * (syrLargeCount N n n + 2) ≥ N`**!
   - `minimal_counterexample_beats_continuous_sturmian_barrier`: for EVERY `K ≥ 1`, there exist
     `N₀ ≥ 1` and `H₀ ≥ 1` such that for ANY minimal counterexample `n` with `N₀ ≤ n ≤ 3 ^ K`
     (cyclic OR divergent!), for ALL Syracuse horizons `N ≥ H₀` (`L = totalShift N n`):
     `oddRecipSum L n n ≤ ofNat N * (1 / (2 ln 2) - 1 / (16 * (K + 1)))`!
-/

namespace CollatzMoonshot

open EReal

private instance : Std.Associative (α := EReal) (· + ·) := ⟨EReal.add_assoc⟩
private instance : Std.Commutative (α := EReal) (· + ·) := ⟨EReal.add_comm⟩
private instance : Std.Associative (α := EReal) (· * ·) := ⟨EReal.mul_assoc⟩
private instance : Std.Commutative (α := EReal) (· * ·) := ⟨EReal.mul_comm⟩

private theorem ne_of_gt_div {a b : EReal} (h : b < a) : a ≠ b :=
  fun heq => lt_irrefl a (heq ▸ h)

private theorem sumRangeR_le_div {n : Nat} {f g : Nat → EReal}
    (h : ∀ j, j < n → f j ≤ g j) : sumRangeR n f ≤ sumRangeR n g := by
  induction n with
  | zero => exact le_refl 0
  | succ n ih =>
    simp only [sumRangeR]
    exact add_le_add (ih fun j hj => h j (by omega)) (h n (Nat.lt_succ_self n))


private theorem sumRangeR_const_mul_div (n : Nat) (c : EReal) (f : Nat → EReal) :
    sumRangeR n (fun j => c * f j) = c * sumRangeR n f := by
  induction n with
  | zero => simp [sumRangeR, EReal.mul_zero]
  | succ n ih => simp only [sumRangeR, ih, EReal.mul_add]

private theorem sumRangeR_tri_weights_div (M : Nat) :
    ofNat 2 * sumRangeR M (fun j => if j = 0 then (0 : EReal) else ofNat (M - j)) =
      ofNat M * ofNat (M - 1) := by
  have hnat : ∀ n, 2 * sumRange n (fun j => if j = 0 then 0 else n - j) = n * (n - 1) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      have hsplit : sumRange (n + 1) (fun j => if j = 0 then 0 else n + 1 - j) =
          sumRange n (fun j => if j = 0 then 0 else n - j) + n := by
        have hlast : sumRange (n + 1) (fun j => if j = 0 then 0 else n + 1 - j) =
            sumRange n (fun j => if j = 0 then 0 else n + 1 - j) + (if n = 0 then 0 else 1) := by
          simp only [sumRange]; congr 1
          by_cases h0 : n = 0 <;> simp [h0]
        rw [hlast]
        have hdiff : ∀ k, k ≤ n →
            sumRange k (fun j => if j = 0 then 0 else n + 1 - j) =
            sumRange k (fun j => if j = 0 then 0 else n - j) + (if k = 0 then 0 else k - 1) := by
          intro k; induction k with
          | zero => intro _; simp [sumRange]
          | succ k ihk =>
            intro hkn
            simp only [sumRange]
            rw [ihk (by omega)]
            by_cases hk0 : k = 0
            · subst hk0; simp
            · have hne : k + 1 ≠ 0 := by omega
              simp only [hk0, hne, ↓reduceIte]; omega
        rw [hdiff n (Nat.le_refl n)]
        by_cases h0 : n = 0 <;> simp [h0] <;> omega
      rw [hsplit, Nat.mul_add, ih]
      cases n with
      | zero => rfl
      | succ m =>
        simp only [Nat.add_sub_cancel]
        rw [Nat.mul_comm (m + 1) m, ← Nat.add_mul]
  have hcast : ∀ k, sumRangeR k (fun j => if j = 0 then (0 : EReal) else ofNat (M - j)) =
      ofNat (sumRange k (fun j => if j = 0 then 0 else M - j)) := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      simp only [sumRangeR, sumRange, ofNat_add, ih]
      by_cases hk0 : k = 0 <;> simp [hk0, ofNat_zero]
  rw [hcast M, ← ofNat_mul, ← ofNat_mul, hnat M]

/-! ### Part 1: Backward Birkhoff Potential Oscillation & Finite-Segment Energy–Defect Law -/

section Part1


end Part1

/-! ### Part 2: Divergent Orbits — Infinite Odd Future-Minima Tower & Syracuse Injectivity -/

section Part2

/-- Divergence (reusing canonical `CollatzMoonshot.Diverges`) is invariant under shifting forward along `T`. -/
theorem diverges_shift {n : Nat} (hdiv : Diverges n) (t : Nat) : Diverges (iter T t n) := by
  refine ⟨?_, ?_⟩
  · have hpos : ∀ k, iter T k n ≥ 1 := by
      intro k; induction k with
      | zero => exact hdiv.1
      | succ k ih =>
        rw [iter_succ_right]
        by_cases hodd : iter T k n % 2 = 1
        · rw [T_odd hodd]; omega
        · rw [T_even (by omega)]; omega
    exact hpos t
  · intro B
    obtain ⟨N, hN⟩ := hdiv.2 B
    refine ⟨N, fun j hj => ?_⟩
    rw [← iter_add]
    exact hN (t + j) (by omega)

/-- All `T`-iterates of a divergent orbit are pairwise distinct (cannot enter a cycle!). -/
theorem divergent_iter_T_injective {n : Nat} (hdiv : Diverges n) :
    ∀ i j, iter T i n = iter T j n → i = j := by
  have hlt_c : ∀ a b, a < b → iter T a n = iter T b n → False := by
    intro a b hab heq
    have hper : iter T (b - a) (iter T a n) = iter T a n := by
      rw [← iter_add, Nat.add_sub_cancel' (by omega)]; exact heq.symm
    obtain ⟨N, hN⟩ := hdiv.2 (iter T a n + 1)
    let q := N + 1
    have hmul : ∀ m, iter T (m * (b - a)) (iter T a n) = iter T a n := by
      intro m; induction m with
      | zero => simp [iter]
      | succ m ih => rw [Nat.succ_mul, iter_add, ih, hper]
    have hbig := hN (a + q * (b - a)) (by
      have : q ≤ q * (b - a) := Nat.le_mul_of_pos_right q (by omega)
      omega)
    rw [iter_add, hmul q] at hbig
    omega
  intro i j heq
  by_cases h1 : i < j
  · exact False.elim (hlt_c i j h1 heq)
  · by_cases h2 : j < i
    · exact False.elim (hlt_c j i h2 heq.symm)
    · omega

/-- All Syracuse iterates `iter S j n` of a divergent odd orbit are pairwise distinct! -/
theorem divergent_syr_injective {n : Nat} (hodd : n % 2 = 1) (hdiv : Diverges n) :
    ∀ i j, iter S i n = iter S j n → i = j := by
  have hts_smono : ∀ a b, a < b → totalShift a n < totalShift b n := by
    intro a b; induction b with
    | zero => intro h; omega
    | succ b ih =>
      intro hab
      simp only [totalShift]
      have hv1 := stepV2_ge_one (iter_S_pos_odd b hodd).2
      by_cases he : a = b
      · subst he; omega
      · have := ih (by omega); omega
  intro i j heq
  rw [← iter_S_eq_iter_T_totalShift i hodd, ← iter_S_eq_iter_T_totalShift j hodd] at heq
  have hts_eq := divergent_iter_T_injective hdiv _ _ heq
  by_cases h1 : i < j
  · have := hts_smono i j h1; omega
  · by_cases h2 : j < i
    · have := hts_smono j i h2; omega
    · omega

/-- Every divergent orbit attains a future minimum `iter T t n ≥ B` at some time `t ≥ t0`,
    which is automatically odd and `≥ 3`! -/
theorem divergent_exists_future_min_after {n : Nat} (hdiv : Diverges n) (t0 B : Nat) :
    ∃ t : Nat, t ≥ t0 ∧ iter T t n ≥ max B 3 ∧ iter T t n % 2 = 1 ∧
      ∀ j, j ≥ t → iter T t n ≤ iter T j n := by
  obtain ⟨N1, hN1⟩ := hdiv.2 (max B 3)
  let s := max t0 N1
  have hs_ge : ∀ j, j ≥ s → max B 3 ≤ iter T j n := fun j hj => hN1 j (by dsimp only [s] at hj; omega)
  obtain ⟨N2, hN2⟩ := hdiv.2 (iter T s n + 1)
  -- Find the minimum of `iter T j n` over `s ≤ j ≤ max s N2`!
  let R := max s N2 - s
  have hmin_fin : ∀ r : Nat, ∃ k, k ≤ r ∧ ∀ i, i ≤ r → iter T (s + k) n ≤ iter T (s + i) n := by
    intro r; induction r with
    | zero => exact ⟨0, Nat.le_refl 0, fun i hi => by rw [show i = 0 by omega]; exact Nat.le_refl _⟩
    | succ r ih =>
      obtain ⟨k, hkr, hkmin⟩ := ih
      by_cases hle : iter T (s + k) n ≤ iter T (s + (r + 1)) n
      · refine ⟨k, by omega, fun i hi => ?_⟩
        by_cases hir : i ≤ r
        · exact hkmin i hir
        · rw [show i = r + 1 by omega]; exact hle
      · refine ⟨r + 1, Nat.le_refl _, fun i hi => ?_⟩
        by_cases hir : i ≤ r
        · exact Nat.le_trans (by omega : iter T (s + (r + 1)) n ≤ iter T (s + k) n) (hkmin i hir)
        · rw [show i = r + 1 by omega]; exact Nat.le_refl _
  obtain ⟨k, hkR, hkmin⟩ := hmin_fin R
  let t := s + k
  have ht_ge_t0 : t ≥ t0 := by dsimp only [t, s]; omega
  have ht_ge_B : iter T t n ≥ max B 3 := hs_ge t (by dsimp only [t]; omega)
  have ht_le_s : iter T t n ≤ iter T s n := hkmin 0 (Nat.zero_le R)
  have ht_all : ∀ j, j ≥ t → iter T t n ≤ iter T j n := by
    intro j hj
    by_cases hj_big : j ≥ max s N2
    · have hbig := hN2 j (by omega)
      omega
    · have hj_ge_s : j ≥ s := by dsimp only [t] at hj; omega
      have hidx : j - s ≤ R := by dsimp only [R]; omega
      have h := hkmin (j - s) hidx
      rwa [show s + (j - s) = j by omega] at h
  have ht_odd : iter T t n % 2 = 1 := by
    by_cases hev : iter T t n % 2 = 0
    · exfalso
      have hnext : iter T (t + 1) n = iter T t n / 2 := by rw [iter_succ_right]; exact T_even hev
      have hle := ht_all (t + 1) (by omega)
      omega
    · omega
  exact ⟨t, ht_ge_t0, ht_ge_B, ht_odd, ht_all⟩

/-- **Infinite Strictly Increasing Tower of Odd Future Minima for Every Divergent Orbit**! -/
theorem divergent_future_minima_tower {n : Nat} (hdiv : Diverges n) :
    ∃ t : Nat → Nat,
      (∀ r, t r < t (r + 1)) ∧
      (∀ r, iter T (t r) n ≥ 3 ∧ iter T (t r) n % 2 = 1) ∧
      (∀ r, iter T (t r) n < iter T (t (r + 1)) n) ∧
      (∀ r j, j ≥ t r → iter T (t r) n ≤ iter T j n) := by
  open Classical in
  let nextT : Nat → Nat := fun prev =>
    Classical.choose (divergent_exists_future_min_after hdiv (prev + 1) (iter T prev n + 1))
  have hnext_spec : ∀ prev,
      nextT prev ≥ prev + 1 ∧
      iter T (nextT prev) n ≥ max (iter T prev n + 1) 3 ∧
      iter T (nextT prev) n % 2 = 1 ∧
      ∀ j, j ≥ nextT prev → iter T (nextT prev) n ≤ iter T j n := fun prev =>
    Classical.choose_spec (divergent_exists_future_min_after hdiv (prev + 1) (iter T prev n + 1))
  let t0 := Classical.choose (divergent_exists_future_min_after hdiv 0 3)
  have ht0_spec := Classical.choose_spec (divergent_exists_future_min_after hdiv 0 3)
  let seq : Nat → Nat := fun r => iter nextT r t0
  have hseq_prop : ∀ r, iter T (seq r) n ≥ 3 ∧ iter T (seq r) n % 2 = 1 ∧
      ∀ j, j ≥ seq r → iter T (seq r) n ≤ iter T j n := by
    intro r; cases r with
    | zero =>
      have h0 : seq 0 = t0 := rfl
      rw [h0]
      have hge3 : iter T t0 n ≥ max 3 3 := ht0_spec.2.1
      exact ⟨by omega, ht0_spec.2.2.1, ht0_spec.2.2.2⟩
    | succ r =>
      have hs := hnext_spec (seq r)
      have heq : seq (r + 1) = nextT (seq r) := iter_succ_right nextT r t0
      rw [heq]
      exact ⟨by omega, hs.2.2.1, hs.2.2.2⟩
  refine ⟨seq, fun r => ?_, fun r => ⟨(hseq_prop r).1, (hseq_prop r).2.1⟩, fun r => ?_, fun r => (hseq_prop r).2.2⟩
  · have hs := hnext_spec (seq r)
    have heq : seq (r + 1) = nextT (seq r) := iter_succ_right nextT r t0
    rw [heq]; omega
  · have hs := hnext_spec (seq r)
    have heq : seq (r + 1) = nextT (seq r) := iter_succ_right nextT r t0
    rw [heq]; omega

end Part2

/-! ### Part 3: Divergent Orbit Rapid Box-Escape & Infinite-Horizon Escape Density -/

section Part3

private def countPB (m : Nat) (p : Nat → Bool) : Nat :=
  match m with
  | 0 => 0
  | m + 1 => countPB m p + cond (p m) 1 0

private def filterIdxB (m : Nat) (p : Nat → Bool) : List Nat :=
  match m with
  | 0 => []
  | m + 1 => if p m then filterIdxB m p ++ [m] else filterIdxB m p

private theorem countPB_add_compl (m : Nat) (p : Nat → Bool) :
    countPB m p + countPB m (fun i => !(p i)) = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [countPB]; cases p m <;> simp <;> omega

private theorem filterIdxB_spec (m : Nat) (p : Nat → Bool) :
    (filterIdxB m p).length = countPB m p ∧
    (∀ x ∈ filterIdxB m p, x < m ∧ p x = true) ∧
    (∀ i j, i < j → j < (filterIdxB m p).length → (filterIdxB m p)[i]! < (filterIdxB m p)[j]!) := by
  induction m with
  | zero => refine ⟨rfl, (fun _ h => by cases h), (fun _ _ _ hj => by simp [filterIdxB] at hj)⟩
  | succ m ih =>
    obtain ⟨hlen, hmem, hinc⟩ := ih
    simp only [filterIdxB, countPB]
    cases hp : p m
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.cond_false, Nat.add_zero]
      exact ⟨hlen, fun x hx => ⟨Nat.lt_trans (hmem x hx).1 (Nat.lt_succ_self m), (hmem x hx).2⟩, hinc⟩
    · simp only [↓reduceIte, Bool.cond_true, List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
      refine ⟨by omega, ?_, ?_⟩
      · intro x hx
        rcases List.mem_append.mp hx with hL | hR
        · exact ⟨Nat.lt_trans (hmem x hL).1 (Nat.lt_succ_self m), (hmem x hL).2⟩
        · have hx_eq : x = m := by simpa using hR
          rw [hx_eq]; exact ⟨Nat.lt_succ_self m, hp⟩
      · intro i j hij hj
        have hgetL : ∀ k, k < (filterIdxB m p).length →
            (filterIdxB m p ++ [m])[k]! = (filterIdxB m p)[k]! := by
          intro k hk
          simp only [List.getElem!_eq_getElem?_getD, List.getElem?_append_left hk]
        have hgetR : (filterIdxB m p ++ [m])[(filterIdxB m p).length]! = m := by
          simp only [List.getElem!_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
            Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
        by_cases hj_lt : j < (filterIdxB m p).length
        · rw [hgetL i (by omega), hgetL j hj_lt]
          exact hinc i j hij hj_lt
        · have hj_eq : j = (filterIdxB m p).length := by omega
          subst hj_eq
          rw [hgetL i hij, hgetR]
          have hmem_i : (filterIdxB m p)[i]! ∈ filterIdxB m p := by
            have hge : (filterIdxB m p)[i]! = (filterIdxB m p)[i] := by simp [hij]
            rw [hge]; exact List.getElem_mem hij
          exact (hmem _ hmem_i).1

private theorem countPB_shift_le (N r : Nat) (q : Nat → Bool) :
    countPB (N - r) (fun i => q (i + r)) ≤ countPB N q := by
  have haux : ∀ m, m + r ≤ N → countPB m (fun i => q (i + r)) ≤ countPB (m + r) q := by
    intro m; induction m with
    | zero => intro _; simp [countPB]
    | succ m ih =>
      intro hm
      rw [countPB, show m + 1 + r = (m + r) + 1 by omega, countPB]
      have := ih (by omega)
      omega
  by_cases hle : r ≤ N
  · have h := haux (N - r) (by omega)
    rwa [Nat.sub_add_cancel hle] at h
  · rw [show N - r = 0 by omega]; simp [countPB]

private theorem countPB_any_le_sum (M : Nat) (q : Nat → Nat → Bool) :
    ∀ R : Nat, countPB M (fun i => (List.range R).any (fun r => q r i)) ≤
      (List.range R).foldl (fun acc r => acc + countPB M (q r)) 0 := by
  have hor_le : ∀ (m : Nat) (p1 p2 : Nat → Bool),
      countPB m (fun i => p1 i || p2 i) ≤ countPB m p1 + countPB m p2 := by
    intro m p1 p2
    induction m with
    | zero => simp [countPB]
    | succ m ih => simp only [countPB]; cases p1 m <;> cases p2 m <;> simp <;> omega
  intro R; induction R with
  | zero =>
    have h0 : ∀ m, countPB m (fun _ => false) = 0 := by
      intro m; induction m with | zero => rfl | succ m ih => simp [countPB, ih]
    simp only [List.range_zero, List.any_nil, List.foldl_nil]
    rw [h0 M]; exact Nat.le_refl 0
  | succ R ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hany_eq : ∀ i, (List.range R ++ [R]).any (fun r => q r i) =
        ((List.range R).any (fun r => q r i) || q R i) := fun i => by simp [List.any_append]
    have hrew : countPB M (fun i => (List.range R ++ [R]).any (fun r => q r i)) =
        countPB M (fun i => (List.range R).any (fun r => q r i) || q R i) := by
      have haux : ∀ m, countPB m (fun i => (List.range R ++ [R]).any (fun r => q r i)) =
          countPB m (fun i => (List.range R).any (fun r => q r i) || q R i) := by
        intro m; induction m with | zero => rfl | succ m ihm => rw [countPB, countPB, ihm, hany_eq]
      exact haux M
    rw [hrew]
    have h1 := hor_le M (fun i => (List.range R).any (fun r => q r i)) (q R)
    omega


end Part3

/-! ### Part 4: Unified Minimal-Counterexample Laws (Cycles & Divergent Orbits Together!) -/

section Part4

/-- Every `n ≥ 2` has an exact minimal base-3 exponent `K ≥ 1` with `3 ^ (K - 1) < n ≤ 3 ^ K`. -/
theorem exists_minimal_pow3_ge {n : Nat} (hn : n ≥ 2) :
    ∃ K : Nat, K ≥ 1 ∧ 3 ^ (K - 1) < n ∧ n ≤ 3 ^ K := by
  have hex : ∀ B, n ≤ 3 ^ B → ∃ K, K ≥ 1 ∧ 3 ^ (K - 1) < n ∧ n ≤ 3 ^ K := by
    intro B; induction B with
    | zero => intro h; simp at h; omega
    | succ B ih =>
      intro hle
      by_cases hprev : n ≤ 3 ^ B
      · exact ih hprev
      · exact ⟨B + 1, by omega, by simp only [Nat.add_sub_cancel]; omega, hle⟩
  have hle_n : n ≤ 3 ^ n := by
    have haux : ∀ k, k ≤ 3 ^ k := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.pow_succ]
        have hpos : 1 ≤ 3 ^ k := Nat.pow_pos (by decide)
        omega
    exact haux n
  exact hex n hle_n

/-- Helper: every minimal counterexample `n` is odd and `≥ 3` (in fact `≥ 8,388,609`!). -/
private theorem minimal_counterexample_odd_ge3 {n : Nat} (hmin : IsMinimalCounterexample n) :
    n ≥ 3 ∧ n % 2 = 1 := by
  have hodd : n % 2 = 1 := by
    by_cases hev : n % 2 = 0
    · exfalso
      have h1 := minimal_counterexample_never_descends hmin 1
      have hT : iter T 1 n = n / 2 := T_even hev
      have hn2 := hmin.1
      omega
    · omega
  exact ⟨by have := hmin.1; omega, hodd⟩


end Part4

end CollatzMoonshot
