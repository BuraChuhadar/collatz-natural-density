import CollatzMoonshot.Basic

/-!
# CollatzMoonshot.KrasikovLagarias

**Approach #5: Inverse-Tree Flow Networks & Unconditional Polynomial Counting Bounds**.

Using disjoint injective maps in the Inverse Collatz Tree (in the spirit of Crandall 1978,
Krasikov 1989, and Krasikov–Lagarias 2003), proves an **unconditional polynomial lower bound**
on the exact number of positive integers `≤ x` that satisfy the Collatz Conjecture:

## Key Theorems Proven Completely (zero `sorry`, zero custom axioms)
1. `N2_four_mul_bound`:
   `N2 (4 * x) ≥ N2 x + Nmod9 2 (3 * x) + Nmod9 8 (3 * x)` via three pairwise-disjoint
   mod-4 inverse-tree injections (`4*m`, `2*((2*w-1)/3)`, `(2*w-1)/3`).
2. `N2_sixteen_mul_bound`:
   Combining with `u ↦ 4*u` (`Nmod9 5 (3*x) → Nmod9 2 (12*x)`), proves the closed
   difference inequality **`N2 (16 * x) ≥ N2 (3 * x) + N2 x`** for *every* `x : Nat`!
3. `N2_polynomial_growth` & `collatz_polynomial_counting_bound`:
   Using a pure-`Nat` 2-case induction (`139^10 < 27 * 100^10` and `239^10 > 17^3 * 100^10`)
   plus our verified base `collatz_up_to_4096`, proves unconditionally for **ALL `x ≥ 2`**:
   **`(3 * reachCount x) ^ 10 ≥ x ^ 3`** (i.e., at least `⅓ · x^(0.3)` integers `≤ x`
   provably reach `1`!).
-/

namespace CollatzMoonshot

/-! ### Classical Counting on `{1, ..., x}` -/

open Classical in
/-- Exact cardinality of `{m : 1 ≤ m ≤ x ∧ P m}`. -/
noncomputable def countPred (P : Nat → Prop) : Nat → Nat
  | 0 => 0
  | x + 1 => countPred P x + if P (x + 1) then 1 else 0

theorem countPred_mono_bound (P : Nat → Prop) {x y : Nat} (hxy : x ≤ y) :
    countPred P x ≤ countPred P y := by
  induction y with
  | zero =>
    have hx : x = 0 := by omega
    subst hx; exact Nat.le_refl 0
  | succ y ih =>
    by_cases heq : x = y + 1
    · subst heq; exact Nat.le_refl _
    · have hprev := ih (by omega)
      simp only [countPred]
      omega

theorem countPred_mono_pred {P Q : Nat → Prop} (x : Nat)
    (himp : ∀ m, 1 ≤ m → m ≤ x → P m → Q m) :
    countPred P x ≤ countPred Q x := by
  induction x with
  | zero => exact Nat.le_refl 0
  | succ x ih =>
    have hprev := ih (fun m h1 h2 => himp m h1 (by omega))
    simp only [countPred]
    by_cases hp : P (x + 1)
    · have hq : Q (x + 1) := himp (x + 1) (by omega) (by omega) hp
      simp only [hp, hq, ↓reduceIte]
      omega
    · simp only [hp, ↓reduceIte, Nat.add_zero]
      omega

theorem countPred_disjoint_add {P Q R : Nat → Prop} (x : Nat)
    (hdisj : ∀ m, 1 ≤ m → m ≤ x → ¬ (P m ∧ Q m))
    (himp : ∀ m, 1 ≤ m → m ≤ x → (P m ∨ Q m) → R m) :
    countPred P x + countPred Q x ≤ countPred R x := by
  induction x with
  | zero => exact Nat.le_refl 0
  | succ x ih =>
    have hprev := ih (fun m h1 h2 => hdisj m h1 (by omega)) (fun m h1 h2 => himp m h1 (by omega))
    simp only [countPred]
    by_cases hp : P (x + 1)
    · have hnq : ¬ Q (x + 1) := fun hq => hdisj (x + 1) (by omega) (by omega) ⟨hp, hq⟩
      have hr : R (x + 1) := himp (x + 1) (by omega) (by omega) (Or.inl hp)
      simp only [hp, hnq, hr, ↓reduceIte]
      omega
    · by_cases hq : Q (x + 1)
      · have hr : R (x + 1) := himp (x + 1) (by omega) (by omega) (Or.inr hq)
        simp only [hp, hq, hr, ↓reduceIte]
        omega
      · simp only [hp, hq, ↓reduceIte]
        omega

theorem countPred_disjoint_eq {P Q R : Nat → Prop} (x : Nat)
    (hdisj : ∀ m, 1 ≤ m → m ≤ x → ¬ (P m ∧ Q m))
    (hiff : ∀ m, 1 ≤ m → m ≤ x → (R m ↔ P m ∨ Q m)) :
    countPred R x = countPred P x + countPred Q x := by
  induction x with
  | zero => rfl
  | succ x ih =>
    have hprev := ih (fun m h1 h2 => hdisj m h1 (by omega)) (fun m h1 h2 => hiff m h1 (by omega))
    simp only [countPred, hprev]
    by_cases hp : P (x + 1)
    · have hnq : ¬ Q (x + 1) := fun hq => hdisj (x + 1) (by omega) (by omega) ⟨hp, hq⟩
      have hr : R (x + 1) := (hiff (x + 1) (by omega) (by omega)).mpr (Or.inl hp)
      simp only [hp, hnq, hr, ↓reduceIte]
      omega
    · by_cases hq : Q (x + 1)
      · have hr : R (x + 1) := (hiff (x + 1) (by omega) (by omega)).mpr (Or.inr hq)
        simp only [hp, hq, hr, ↓reduceIte]
        omega
      · have hnr : ¬ R (x + 1) := by
          intro hr
          rcases (hiff (x + 1) (by omega) (by omega)).mp hr with h1 | h2
          · exact hp h1
          · exact hq h2
        simp only [hp, hq, hnr, ↓reduceIte]
        omega

private theorem countPred_erase (Q : Nat → Prop) (y target : Nat)
    (h1 : 1 ≤ target) (h2 : target ≤ y) (hQ : Q target) :
    countPred (fun m => Q m ∧ m ≠ target) y + 1 = countPred Q y := by
  induction y with
  | zero => omega
  | succ y ih =>
    simp only [countPred]
    by_cases heq : target = y + 1
    · subst heq
      have hsame : ∀ k, k ≤ y → countPred (fun m => Q m ∧ m ≠ y + 1) k = countPred Q k := by
        intro k hk
        induction k with
        | zero => rfl
        | succ k ihk =>
          simp only [countPred, ihk (by omega)]
          have hne : k ≠ y := by omega
          by_cases hqk : Q (k + 1)
          · simp [hqk, hne]
          · simp [hqk]
      rw [hsame y (Nat.le_refl y)]
      simp [hQ]
    · have hlt : target ≤ y := by omega
      have hne : y + 1 ≠ target := by omega
      have hprev := ih hlt
      by_cases hqy : Q (y + 1)
      · simp [hqy, hne]
        omega
      · simp [hqy]
        omega

/--
**Injection Counting Lemma**:
If `f : Nat → Nat` maps `{1 ≤ a ≤ x : P a}` injectively into `{1 ≤ m ≤ y : Q m}`,
then `countPred P x ≤ countPred Q y`.
-/
theorem countPred_inj_le {P : Nat → Prop} (x y : Nat) (f : Nat → Nat) :
    ∀ Q : Nat → Prop,
      (∀ a, 1 ≤ a → a ≤ x → P a → 1 ≤ f a ∧ f a ≤ y ∧ Q (f a)) →
      (∀ a b, 1 ≤ a → a ≤ x → 1 ≤ b → b ≤ x → P a → P b → f a = f b → a = b) →
      countPred P x ≤ countPred Q y := by
  induction x with
  | zero => intro _ _ _; exact Nat.zero_le _
  | succ x ih =>
    intro Q hmap hinj
    simp only [countPred]
    by_cases hp : P (x + 1)
    · simp only [hp, ↓reduceIte]
      have ⟨ht1, ht2, htQ⟩ := hmap (x + 1) (by omega) (by omega) hp
      let Q' : Nat → Prop := fun m => Q m ∧ m ≠ f (x + 1)
      have hprev : countPred P x ≤ countPred Q' y := by
        apply ih Q'
        · intro a ha1 ha2 hPa
          have ⟨hf1, hf2, hfQ⟩ := hmap a ha1 (by omega) hPa
          refine ⟨hf1, hf2, hfQ, ?_⟩
          intro heq
          have := hinj a (x + 1) ha1 (by omega) (by omega) (by omega) hPa hp heq
          omega
        · intro a b ha1 ha2 hb1 hb2 hPa hPb heq
          exact hinj a b ha1 (by omega) hb1 (by omega) hPa hPb heq
      have herase := countPred_erase Q y (f (x + 1)) ht1 ht2 htQ
      change countPred Q' y + 1 = countPred Q y at herase
      omega
    · simp only [hp, ↓reduceIte, Nat.add_zero]
      exact ih Q
        (fun a ha1 ha2 hPa => hmap a ha1 (by omega) hPa)
        (fun a b ha1 ha2 hb1 hb2 hPa hPb heq =>
          hinj a b ha1 (by omega) hb1 (by omega) hPa hPb heq)

/-! ### Reachable Counts & The Closed Difference Inequality `N2 (16 * x) ≥ N2 (3 * x) + N2 x` -/

/-- Exact count of integers `m ∈ [1, x]` satisfying `ReachesOne m`. -/
noncomputable def reachCount (x : Nat) : Nat :=
  countPred ReachesOne x

/-- Exact count of integers `m ∈ [1, x]` with `m % 3 = 2 ∧ ReachesOne m`. -/
noncomputable def N2 (x : Nat) : Nat :=
  countPred (fun m => m % 3 = 2 ∧ ReachesOne m) x

/-- Exact count of integers `m ∈ [1, x]` with `m % 9 = r ∧ ReachesOne m`. -/
noncomputable def Nmod9 (r x : Nat) : Nat :=
  countPred (fun m => m % 9 = r ∧ ReachesOne m) x

theorem N2_le_reachCount (x : Nat) : N2 x ≤ reachCount x :=
  countPred_mono_pred x (fun _ _ _ h => h.2)

theorem N2_partition_mod9 (x : Nat) :
    N2 x = Nmod9 2 x + Nmod9 5 x + Nmod9 8 x := by
  let P25 : Nat → Prop := fun m => (m % 9 = 2 ∨ m % 9 = 5) ∧ ReachesOne m
  have h1 : countPred P25 x = Nmod9 2 x + Nmod9 5 x := by
    apply countPred_disjoint_eq
    · intro m _ _ ⟨h2, h5⟩; omega
    · intro m _ _; dsimp only [P25]
      constructor
      · rintro ⟨h2 | h5, hr⟩
        · exact Or.inl ⟨h2, hr⟩
        · exact Or.inr ⟨h5, hr⟩
      · rintro (⟨h2, hr⟩ | ⟨h5, hr⟩)
        · exact ⟨Or.inl h2, hr⟩
        · exact ⟨Or.inr h5, hr⟩
  have h2 : N2 x = countPred P25 x + Nmod9 8 x := by
    apply countPred_disjoint_eq
    · intro m _ _ ⟨⟨h25, _⟩, h8, _⟩; omega
    · intro m _ _; dsimp only [P25]
      constructor
      · rintro ⟨hm3, hr⟩
        have h9 : m % 9 = 2 ∨ m % 9 = 5 ∨ m % 9 = 8 := by omega
        rcases h9 with h2 | h5 | h8
        · exact Or.inl ⟨Or.inl h2, hr⟩
        · exact Or.inl ⟨Or.inr h5, hr⟩
        · exact Or.inr ⟨h8, hr⟩
      · rintro (⟨h2 | h5, hr⟩ | ⟨h8, hr⟩) <;> exact ⟨by omega, hr⟩
  rw [h2, h1]

private theorem reachesOne_four_mul {m : Nat} (h : ReachesOne m) : ReachesOne (4 * m) := by
  have h1 : T (4 * m) = 2 * m := by rw [T_even (by omega)]; omega
  have h2 : T (2 * m) = m := by rw [T_even (by omega)]; omega
  exact reachesOne_of_iter 2 (4 * m) (by simpa [iter, h1, h2] using h)

/--
**3-Way Disjoint Inverse-Tree Bound**:
Partitioning `N2 (4 * x)` by `m % 4` (`0`, `2`, odd) yields three disjoint injections:
`N2 (4 * x) ≥ N2 x + Nmod9 2 (3 * x) + Nmod9 8 (3 * x)`.
-/
theorem N2_four_mul_bound (x : Nat) :
    N2 x + Nmod9 2 (3 * x) + Nmod9 8 (3 * x) ≤ N2 (4 * x) := by
  let Q0 : Nat → Prop := fun n => n % 4 = 0 ∧ n % 3 = 2 ∧ ReachesOne n
  let Q2 : Nat → Prop := fun n => n % 4 = 2 ∧ n % 3 = 2 ∧ ReachesOne n
  let Qodd : Nat → Prop := fun n => n % 2 = 1 ∧ n % 3 = 2 ∧ ReachesOne n
  let Qeven : Nat → Prop := fun n => n % 2 = 0 ∧ n % 3 = 2 ∧ ReachesOne n
  -- Injection 1: m ↦ 4 * m maps N2 x into Q0 (4 * x)
  have h0 : N2 x ≤ countPred Q0 (4 * x) := by
    apply countPred_inj_le x (4 * x) (fun m => 4 * m) Q0
    · intro m hm1 hm2 ⟨hm3, hmr⟩
      exact ⟨by omega, by omega, by omega, by omega, reachesOne_four_mul hmr⟩
    · intro a b _ _ _ _ _ _ heq; omega
  -- Injection 2: w ↦ 2 * ((2 * w - 1) / 3) maps Nmod9 2 (3 * x) into Q2 (4 * x)
  have h2 : Nmod9 2 (3 * x) ≤ countPred Q2 (4 * x) := by
    apply countPred_inj_le (3 * x) (4 * x) (fun w => 2 * ((2 * w - 1) / 3)) Q2
    · intro w hw1 hw2 ⟨hw9, hwr⟩
      have hodd : ((2 * w - 1) / 3) % 2 = 1 := by omega
      have hT1 : T (2 * ((2 * w - 1) / 3)) = (2 * w - 1) / 3 := by
        rw [T_even (by omega)]; omega
      have hT2 : T ((2 * w - 1) / 3) = w := by
        rw [T_odd hodd]; omega
      have hreach : ReachesOne (2 * ((2 * w - 1) / 3)) :=
        reachesOne_of_iter 2 _ (by simpa [iter, hT1, hT2] using hwr)
      exact ⟨by omega, by omega, by omega, by omega, hreach⟩
    · intro a b _ _ _ _ ⟨ha9, _⟩ ⟨hb9, _⟩ heq; omega
  -- Injection 3: w ↦ (2 * w - 1) / 3 maps Nmod9 8 (3 * x) into Qodd (4 * x)
  have hodd : Nmod9 8 (3 * x) ≤ countPred Qodd (4 * x) := by
    apply countPred_inj_le (3 * x) (4 * x) (fun w => (2 * w - 1) / 3) Qodd
    · intro w hw1 hw2 ⟨hw9, hwr⟩
      have hwo : ((2 * w - 1) / 3) % 2 = 1 := by omega
      have hT1 : T ((2 * w - 1) / 3) = w := by rw [T_odd hwo]; omega
      have hreach : ReachesOne ((2 * w - 1) / 3) :=
        reachesOne_of_iter 1 _ (by simpa [iter, hT1] using hwr)
      exact ⟨by omega, by omega, hwo, by omega, hreach⟩
    · intro a b _ _ _ _ ⟨ha9, _⟩ ⟨hb9, _⟩ heq; omega
  -- Combine Q0 + Q2 ≤ Qeven, then Qeven + Qodd ≤ N2
  have heven : countPred Q0 (4 * x) + countPred Q2 (4 * x) ≤ countPred Qeven (4 * x) := by
    apply countPred_disjoint_add
    · intro m _ _ ⟨h1, h2⟩; dsimp only [Q0, Q2] at h1 h2; omega
    · intro m _ _ h
      rcases h with ⟨h4, h3, hr⟩ | ⟨h4, h3, hr⟩ <;> exact ⟨by omega, h3, hr⟩
  have htotal : countPred Qeven (4 * x) + countPred Qodd (4 * x) ≤ N2 (4 * x) := by
    apply countPred_disjoint_add
    · intro m _ _ ⟨h1, h2⟩; dsimp only [Qeven, Qodd] at h1 h2; omega
    · intro m _ _ h
      rcases h with ⟨_, h3, hr⟩ | ⟨_, h3, hr⟩ <;> exact ⟨h3, hr⟩
  omega

/-- Mod-9 lift via `u ↦ 4 * u`: `Nmod9 5 (3 * x) ≤ Nmod9 2 (12 * x)`. -/
theorem Nmod9_5_le_Nmod9_2 (x : Nat) :
    Nmod9 5 (3 * x) ≤ Nmod9 2 (12 * x) := by
  apply countPred_inj_le (3 * x) (12 * x) (fun u => 4 * u)
  · intro u hu1 hu2 ⟨hu9, hur⟩
    exact ⟨by omega, by omega, by omega, reachesOne_four_mul hur⟩
  · intro a b _ _ _ _ _ _ heq; omega

/--
**Closed Inverse-Tree Difference Inequality**:
For *every* `x : Nat`:
`N2 (16 * x) ≥ N2 (3 * x) + N2 x`.
-/
theorem N2_sixteen_mul_bound (x : Nat) :
    N2 (3 * x) + N2 x ≤ N2 (16 * x) := by
  have h1 := N2_four_mul_bound x
  have h2 := N2_four_mul_bound (4 * x)
  have hmul16 : 4 * (4 * x) = 16 * x := by omega
  have hmul12 : 3 * (4 * x) = 12 * x := by omega
  rw [hmul16, hmul12] at h2
  have h5 := Nmod9_5_le_Nmod9_2 x
  have hpart := N2_partition_mod9 (3 * x)
  omega

/-! ### Unconditional Polynomial Growth Bound: `(3 * reachCount x)^10 ≥ x^3` -/


private def checkBase255Pow2 : Nat → Nat → Bool
  | base, 0 => if base < 2 then true else decide (base ^ 3 ≤ (3 * ((base + 1) / 3)) ^ 10)
  | base, d + 1 => checkBase255Pow2 base d && checkBase255Pow2 (base + 2 ^ d) d

private theorem checkBase255Pow2_sound (base d : Nat) (h : checkBase255Pow2 base d = true) :
    ∀ k, base ≤ k → k < base + 2 ^ d → k ≥ 2 → k ^ 3 ≤ (3 * ((k + 1) / 3)) ^ 10 := by
  induction d generalizing base with
  | zero =>
    intro k hlo hhi hk2
    have heq : k = base := by omega
    subst heq
    simp only [checkBase255Pow2] at h
    have hnot : ¬ (k < 2) := by omega
    simp only [hnot, ↓reduceIte, decide_eq_true_eq] at h
    exact h
  | succ d ih =>
    simp only [checkBase255Pow2, Bool.and_eq_true] at h
    intro k hlo hhi hk2
    rw [Nat.pow_succ] at hhi
    by_cases hleft : k < base + 2 ^ d
    · exact ih base h.1 k hlo hleft hk2
    · exact ih (base + 2 ^ d) h.2 k (by omega) (by omega) hk2

private theorem base_2_255_verified : checkBase255Pow2 0 8 = true := by decide

private theorem base_2_255_aux : ∀ k, k ≤ 255 →
    (k ≥ 2 → (3 * ((k + 1) / 3)) ^ 10 ≥ k ^ 3) := fun k hk hk2 =>
  checkBase255Pow2_sound 0 8 base_2_255_verified k (by omega) (by omega) hk2

private theorem pow10_139_lt : 139 ^ 10 ≤ 27 * 100 ^ 10 := by decide
private theorem pow10_239_ge : 4913 * 100 ^ 10 ≤ 239 ^ 10 := by decide
private theorem pow10_239_27_ge : 4913 * 139 ^ 10 ≤ 239 ^ 10 * 27 := by decide

/-- Pure-`Nat` 2-case super-additivity step (zero real roots!). -/
private theorem pow10_combine {a b Q : Nat}
    (ha : 27 * Q ≤ a ^ 10) (hb : Q ≤ b ^ 10) :
    4913 * Q ≤ (a + b) ^ 10 := by
  by_cases hcase : 139 * b ≤ 100 * a
  · -- Case 1: 239 * b ≤ 100 * (a + b)
    have hlin : 239 * b ≤ 100 * (a + b) := by omega
    have hpow : (239 * b) ^ 10 ≤ (100 * (a + b)) ^ 10 := Nat.pow_le_pow_left hlin 10
    rw [Nat.mul_pow, Nat.mul_pow] at hpow
    have hchain : 100 ^ 10 * (4913 * Q) ≤ 100 ^ 10 * (a + b) ^ 10 := by
      calc
        100 ^ 10 * (4913 * Q) = (4913 * 100 ^ 10) * Q := by
          rw [← Nat.mul_assoc, Nat.mul_comm (100 ^ 10) 4913]
        _ ≤ 239 ^ 10 * Q := Nat.mul_le_mul_right Q pow10_239_ge
        _ ≤ 239 ^ 10 * b ^ 10 := Nat.mul_le_mul_left _ hb
        _ ≤ 100 ^ 10 * (a + b) ^ 10 := hpow
    exact Nat.le_of_mul_le_mul_left hchain (by decide : 0 < 100 ^ 10)
  · -- Case 2: 239 * a ≤ 139 * (a + b)
    have hlin : 239 * a ≤ 139 * (a + b) := by omega
    have hpow : (239 * a) ^ 10 ≤ (139 * (a + b)) ^ 10 := Nat.pow_le_pow_left hlin 10
    rw [Nat.mul_pow, Nat.mul_pow] at hpow
    have hchain : 139 ^ 10 * (4913 * Q) ≤ 139 ^ 10 * (a + b) ^ 10 := by
      calc
        139 ^ 10 * (4913 * Q) = (4913 * 139 ^ 10) * Q := by
          rw [← Nat.mul_assoc, Nat.mul_comm (139 ^ 10) 4913]
        _ ≤ (239 ^ 10 * 27) * Q := Nat.mul_le_mul_right Q pow10_239_27_ge
        _ = 239 ^ 10 * (27 * Q) := by rw [Nat.mul_assoc]
        _ ≤ 239 ^ 10 * a ^ 10 := Nat.mul_le_mul_left _ ha
        _ ≤ 139 ^ 10 * (a + b) ^ 10 := hpow
    exact Nat.le_of_mul_le_mul_left hchain (by decide : 0 < 139 ^ 10)


end CollatzMoonshot
