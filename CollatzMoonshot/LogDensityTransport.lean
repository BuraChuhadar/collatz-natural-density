import CollatzMoonshot.Basic
import CollatzMoonshot.DensityZero
import CollatzMoonshot.KrasikovLagarias

/-!
# CollatzMoonshot.LogDensityTransport

Formalizes the **Logarithmic-Density Transport & Iterative Scale-Collapse Architecture**
(pure core Lean 4, zero Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms).

## Why Logarithmic Density Changes Everything for Collatz
Natural density `countPred P X / X` lacks scale invariance under `n ↦ n / 2`, `n ↦ (3n+1)/2`,
and power compression `n ↦ ⌊n^(1/e)⌋`. Switching to **dyadic-shell logarithmic density**
(proved here to be equivalent within a factor of `2` to classical harmonic density
`(1 / log₂ X) · ∑_{n ≤ X, P n} 1/n → 0` entirely in exact `Nat` arithmetic) restores
unconditional invariance under all three operations and enables iterative collapse of Korec's
`n^{0.7925}` orbit-minimum barrier all the way to `n^ε` (and to arbitrary unbounded `f(n)`).

## Headline Theorems Proven Completely
1. **Exact Pure-`Nat` Harmonic–Dyadic Equivalence (`harmonic_dyadic_sandwich`,
   `hasLogDensityZero_iff_harmonic`)**:
   For every predicate `P` and every `J ≥ 1`, letting `W = (2^J - 1)!`:
   `W * logNum P J ≤ 2 * 2^J * harmNum P (2^J - 1)` and
   `2^J * harmNum P (2^J - 1) ≤ W * logNum P J`.
   Hence `HasLogDensityZero P ↔ HasHarmonicDensityZero P` with zero real numbers.
2. **Exact Pure-`Nat` Abel Summation & Korec Lift (`natDensityZero_implies_logDensityZero`,
   `korec_log_density_one`, `korec_min_orbit_log_density_one`)**:
   Every natural-density-zero set has logarithmic density zero; hence for every `p, q` with
   `q ≥ 1` and `3^q < 4^p`, logarithmic-density-1 of positive integers drop below `n^(p/q)`
   within logarithmic time `2^k ≤ n`.
3. **Unconditional Scale, Power-Root & Collatz Preimage Invariance**:
   - `logDensityZero_mul_preimage` & `logDensityZero_dilate_iff`: for every scale `a ≥ 1`,
     `HasLogDensityZero P → HasLogDensityZero (fun n => P (a * n))` and
     `HasLogDensityZero P ↔ HasLogDensityZero (fun m => ∃ n, 1 ≤ n ∧ m = a * n ∧ P n)`.
   - `logDensityZero_root_pullback`: for every integer root `e ≥ 1`,
     `HasLogDensityZero Q → HasLogDensityZero (fun n => ∃ m, m^e ≤ n ∧ n < (m + 1)^e ∧ Q m)`.
   - `logDensityZero_T_preimage` & `logDensityZero_iter_T_preimage`: for **every** fixed `k : Nat`,
     `HasLogDensityZero P → HasLogDensityZero (fun n => P (iter T k n))`.
4. **Deterministic Korec Contraction Map & Iterative Scale Collapse**:
   - Computable first-hit map `korecHit p q n` / `korecStep p q n = iter T (korecHit p q n) n`
     with exact unconditional two-sided scale sandwich `korecStep_bounds`:
     `n^p ≤ (2 * korecStep p q n)^q` and `(korecStep p q n)^q < n^p`.
   - `tao_scale_collapse_pow_step`, `tao_scale_collapse_iter_pow`,
     **`tao_scale_collapse_to_arbitrarily_small_pow`**: under the single scale-transport
     hypothesis `KorecLogPushforward 4 5`, iterating Korec's `4/5` contraction collapses orbit
     minima from `n^{0.7925}` down to **`min_k T^k(n) < n^(1/E)` for EVERY `E ≥ 1`** on a set
     of logarithmic density `1`.
   - **`tao_arbitrary_growth_iff_uniform_tail`**: exact `↔` diagonalization equivalence between
     "for every unbounded `f(n) → ∞`, `min_k T^k(n) < f(n)` on logarithmic density `1`" and the
     uniform finite-threshold tail bound `UniformBoundedOrbitMinTail`.
-/

namespace CollatzMoonshot

/-! ### Part 1: Pure-`Nat` Dyadic-Shell Logarithmic Density & Harmonic Equivalence -/

/-- Exact factorial `n!` in pure `Nat` (used as common denominator for harmonic sums). -/
def natFact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * natFact n

private theorem natFact_pos (n : Nat) : 0 < natFact n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos (by omega) ih

private theorem dvd_natFact {k n : Nat} (hk1 : 1 ≤ k) (hkn : k ≤ n) : k ∣ natFact n := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [natFact]
    by_cases heq : k = n + 1
    · subst heq; exact ⟨natFact n, rfl⟩
    · obtain ⟨q, hq⟩ := ih (by omega)
      refine ⟨(n + 1) * q, ?_⟩
      rw [hq, ← Nat.mul_assoc, Nat.mul_comm (n + 1) k, Nat.mul_assoc]

private theorem sumRange_add_split_ld (a b : Nat) (f : Nat → Nat) :
    sumRange (a + b) f = sumRange a f + sumRange b (fun j => f (a + j)) := by
  induction b with
  | zero => simp [sumRange]
  | succ b ih =>
    have h1 : a + (b + 1) = (a + b) + 1 := by omega
    rw [h1]
    simp only [sumRange, ih]
    omega

private theorem sumRange_le_ld (n : Nat) (f g : Nat → Nat) (h : ∀ i, i < n → f i ≤ g i) :
    sumRange n f ≤ sumRange n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [sumRange]
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h n (by omega)
    omega

private theorem sumRange_congr_ld (n : Nat) (f g : Nat → Nat) (h : ∀ i, i < n → f i = g i) :
    sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumRange, ih (fun i hi => h i (by omega)), h n (by omega)]

private theorem sumRange_add_ld (n : Nat) (f g : Nat → Nat) :
    sumRange n (fun i => f i + g i) = sumRange n f + sumRange n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumRange, ih]; omega

private theorem sumRange_mul_left_ld (n c : Nat) (f : Nat → Nat) :
    sumRange n (fun i => c * f i) = c * sumRange n f := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih => simp only [sumRange, ih, Nat.mul_add]

private theorem sumRange_mul_right_ld (n c : Nat) (f : Nat → Nat) :
    sumRange n (fun i => f i * c) = sumRange n f * c := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih => simp only [sumRange, ih, Nat.add_mul]

private theorem sumRange_const_ld (n c : Nat) :
    sumRange n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih => simp only [sumRange, ih, Nat.succ_mul]

private theorem le_two_pow_self (n : Nat) : n ≤ 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ]
    have hpos : 1 ≤ 2 ^ n := Nat.two_pow_pos n
    omega

/-- Number of integers in the dyadic shell `[2^j, 2^(j+1))` satisfying `P`. -/
noncomputable def shellCount (P : Nat → Prop) (j : Nat) : Nat :=
  countPred (fun n => 2 ^ j ≤ n ∧ P n) (2 ^ (j + 1) - 1)

/--
Exact pure-`Nat` numerator of the dyadic-shell logarithmic sum over `j < J`:
`logNum P J / (J * 2^J) = (1 / J) * ∑_{j=0}^{J-1} shellCount P j / 2^j`.
-/
noncomputable def logNum (P : Nat → Prop) (J : Nat) : Nat :=
  sumRange J (fun j => shellCount P j * 2 ^ (J - j))

open Classical in
/-- Exact pure-`Nat` numerator of `∑_{n=1}^{N} 1_{P n} / n` scaled by `N!`. -/
noncomputable def harmNum (P : Nat → Prop) (N : Nat) : Nat :=
  sumRange N (fun i => if P (i + 1) then natFact N / (i + 1) else 0)

open Classical in
private noncomputable def harmShell (P : Nat → Prop) (W j : Nat) : Nat :=
  sumRange (2 ^ j) (fun i => if P (2 ^ j + i) then W / (2 ^ j + i) else 0)

/-- Predicate `P` has **logarithmic density zero** (dyadic-shell formulation). -/
def HasLogDensityZero (P : Nat → Prop) : Prop :=
  ∀ M ≥ 1, ∃ J0, ∀ J ≥ J0, M * logNum P J ≤ J * 2 ^ J

/-- Predicate `P` has **logarithmic density one** (`{n ≥ 1 : ¬ P n}` has log density zero). -/
def HasLogDensityOne (P : Nat → Prop) : Prop :=
  HasLogDensityZero (fun n => 1 ≤ n ∧ ¬ P n)

/-- Classical harmonic logarithmic density zero along dyadic cutoffs `2^J - 1`. -/
def HasHarmonicDensityZero (P : Nat → Prop) : Prop :=
  ∀ M ≥ 1, ∃ J0, ∀ J ≥ J0, M * harmNum P (2 ^ J - 1) ≤ J * natFact (2 ^ J - 1)

/-- Classical asymptotic natural density zero. -/
def HasNatDensityZero (P : Nat → Prop) : Prop :=
  ∀ M ≥ 1, ∃ X0, ∀ X ≥ X0, M * countPred P X ≤ X

open Classical in
/-- Exact `sumRange` formula for `shellCount P j` over `[2^j, 2^(j+1))`. -/
theorem shellCount_eq_sumRange (P : Nat → Prop) (j : Nat) :
    shellCount P j = sumRange (2 ^ j) (fun i => if P (2 ^ j + i) then 1 else 0) := by
  unfold shellCount
  have hzero : ∀ m, m < 2 ^ j → countPred (fun n => 2 ^ j ≤ n ∧ P n) m = 0 := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [countPred, ih (by omega)]
      have hnot : ¬ (2 ^ j ≤ m + 1 ∧ P (m + 1)) := by omega
      simp [hnot]
  have hstep : ∀ d, countPred (fun n => 2 ^ j ≤ n ∧ P n) (2 ^ j - 1 + d) =
      sumRange d (fun i => if P (2 ^ j + i) then 1 else 0) := by
    intro d
    induction d with
    | zero =>
      simp only [Nat.add_zero, sumRange]
      exact hzero (2 ^ j - 1) (by have := Nat.two_pow_pos j; omega)
    | succ d ih =>
      have hadd : 2 ^ j - 1 + (d + 1) = (2 ^ j - 1 + d) + 1 := by omega
      have hval : (2 ^ j - 1 + d) + 1 = 2 ^ j + d := by have := Nat.two_pow_pos j; omega
      rw [hadd]
      simp only [countPred, sumRange, ih, hval]
      have hge : 2 ^ j ≤ 2 ^ j + d := by omega
      by_cases hp : P (2 ^ j + d)
      · have hboth : 2 ^ j ≤ 2 ^ j + d ∧ P (2 ^ j + d) := ⟨hge, hp⟩
        simp [hp, hboth]
      · simp [hp]
  have htop : 2 ^ (j + 1) - 1 = 2 ^ j - 1 + 2 ^ j := by
    rw [Nat.pow_succ]; have := Nat.two_pow_pos j; omega
  rw [htop]
  exact hstep (2 ^ j)

open Classical in
private theorem sumRange_harmShell_eq (P : Nat → Prop) (W J : Nat) :
    sumRange J (fun j => harmShell P W j) =
      sumRange (2 ^ J - 1) (fun i => if P (i + 1) then W / (i + 1) else 0) := by
  induction J with
  | zero => simp [sumRange]
  | succ J ih =>
    simp only [sumRange, ih]
    have hsplit_n : 2 ^ (J + 1) - 1 = (2 ^ J - 1) + 2 ^ J := by
      rw [Nat.pow_succ]; have := Nat.two_pow_pos J; omega
    rw [hsplit_n, sumRange_add_split_ld]
    congr 1
    unfold harmShell
    apply sumRange_congr_ld
    intro i _
    have hidx : 2 ^ J - 1 + i + 1 = 2 ^ J + i := by have := Nat.two_pow_pos J; omega
    rw [hidx]

/--
**Exact Pure-`Nat` Harmonic–Dyadic Sandwich Theorem**:
For every predicate `P` and every `J ≥ 1`, letting `W = (2^J - 1)!`,
the dyadic-shell numerator `logNum P J` and the harmonic numerator `harmNum P (2^J - 1)`
agree within an exact factor of `2`:
  `W * logNum P J ≤ 2 * 2^J * harmNum P (2^J - 1)`
  and `2^J * harmNum P (2^J - 1) ≤ W * logNum P J`.
-/
theorem harmonic_dyadic_sandwich (P : Nat → Prop) (J : Nat) :
    natFact (2 ^ J - 1) * logNum P J ≤ 2 * 2 ^ J * harmNum P (2 ^ J - 1) ∧
    2 ^ J * harmNum P (2 ^ J - 1) ≤ natFact (2 ^ J - 1) * logNum P J := by
  let W := natFact (2 ^ J - 1)
  have hshell_bounds : ∀ j, j < J →
      W * (shellCount P j * 2 ^ (J - j)) ≤ 2 * 2 ^ J * harmShell P W j ∧
      2 ^ J * harmShell P W j ≤ W * (shellCount P j * 2 ^ (J - j)) := by
    intro j hj
    rw [shellCount_eq_sumRange]
    unfold harmShell
    rw [← sumRange_mul_right_ld, ← sumRange_mul_left_ld, ← sumRange_mul_left_ld]
    have hpowJ : 2 ^ j * 2 ^ (J - j) = 2 ^ J := by
      rw [← Nat.pow_add]; congr 1; omega
    constructor
    · apply sumRange_le_ld
      intro i hi
      by_cases hp : P (2 ^ j + i)
      · simp only [hp, ↓reduceIte, Nat.one_mul]
        have hn1 : 1 ≤ 2 ^ j + i := by have := Nat.two_pow_pos j; omega
        have hn_le : 2 ^ j + i ≤ 2 ^ J - 1 := by
          have h2le : 2 ^ (j + 1) ≤ 2 ^ J := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
          rw [Nat.pow_succ] at h2le
          omega
        have hdvd : (2 ^ j + i) ∣ W := dvd_natFact hn1 hn_le
        have hmul_div : (2 ^ j + i) * (W / (2 ^ j + i)) = W := Nat.mul_div_cancel' hdvd
        have hlt2 : 2 ^ j + i ≤ 2 * 2 ^ j := by omega
        have hW_le : W ≤ 2 * 2 ^ j * (W / (2 ^ j + i)) := by
          calc
            W = (2 ^ j + i) * (W / (2 ^ j + i)) := hmul_div.symm
            _ ≤ 2 * 2 ^ j * (W / (2 ^ j + i)) := Nat.mul_le_mul_right _ hlt2
        calc
          W * 2 ^ (J - j) ≤ (2 * 2 ^ j * (W / (2 ^ j + i))) * 2 ^ (J - j) :=
            Nat.mul_le_mul_right _ hW_le
          _ = 2 * (2 ^ j * 2 ^ (J - j)) * (W / (2 ^ j + i)) := by
            rw [Nat.mul_assoc (2 * 2 ^ j), Nat.mul_comm (W / (2 ^ j + i)),
                ← Nat.mul_assoc (2 * 2 ^ j), Nat.mul_assoc 2 (2 ^ j)]
          _ = 2 * 2 ^ J * (W / (2 ^ j + i)) := by rw [hpowJ]
      · simp [hp]
    · rw [← sumRange_mul_left_ld]
      apply sumRange_le_ld
      intro i hi
      by_cases hp : P (2 ^ j + i)
      · simp only [hp, ↓reduceIte, Nat.one_mul]
        have hn1 : 1 ≤ 2 ^ j + i := by have := Nat.two_pow_pos j; omega
        have hn_le : 2 ^ j + i ≤ 2 ^ J - 1 := by
          have h2le : 2 ^ (j + 1) ≤ 2 ^ J := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
          rw [Nat.pow_succ] at h2le
          omega
        have hdvd : (2 ^ j + i) ∣ W := dvd_natFact hn1 hn_le
        have hmul_div : (2 ^ j + i) * (W / (2 ^ j + i)) = W := Nat.mul_div_cancel' hdvd
        have hge : 2 ^ j ≤ 2 ^ j + i := by omega
        have hleW : 2 ^ j * (W / (2 ^ j + i)) ≤ W := by
          calc
            2 ^ j * (W / (2 ^ j + i)) ≤ (2 ^ j + i) * (W / (2 ^ j + i)) :=
              Nat.mul_le_mul_right _ hge
            _ = W := hmul_div
        calc
          2 ^ J * (W / (2 ^ j + i)) = (2 ^ j * 2 ^ (J - j)) * (W / (2 ^ j + i)) := by rw [hpowJ]
          _ = (2 ^ j * (W / (2 ^ j + i))) * 2 ^ (J - j) := by
            rw [Nat.mul_assoc, Nat.mul_comm (2 ^ (J - j)), ← Nat.mul_assoc]
          _ ≤ W * 2 ^ (J - j) := Nat.mul_le_mul_right _ hleW
      · simp [hp]
  have hharm_eq : harmNum P (2 ^ J - 1) = sumRange J (fun j => harmShell P W j) := by
    unfold harmNum
    exact (sumRange_harmShell_eq P W J).symm
  unfold logNum
  rw [hharm_eq, ← sumRange_mul_left_ld, ← sumRange_mul_left_ld]
  constructor
  · exact sumRange_le_ld J _ _ (fun j hj => (hshell_bounds j hj).1)
  · rw [← sumRange_mul_left_ld]
    exact sumRange_le_ld J _ _ (fun j hj => (hshell_bounds j hj).2)

/-- Exact equivalence between dyadic-shell and harmonic logarithmic density zero. -/
theorem hasLogDensityZero_iff_harmonic (P : Nat → Prop) :
    HasLogDensityZero P ↔ HasHarmonicDensityZero P := by
  constructor
  · intro hlog M hM
    obtain ⟨J0, hJ0⟩ := hlog M hM
    refine ⟨J0, fun J hJ => ?_⟩
    have hsand := (harmonic_dyadic_sandwich P J).2
    have hlogJ := hJ0 J hJ
    have h1 : 2 ^ J * (M * harmNum P (2 ^ J - 1)) ≤ natFact (2 ^ J - 1) * (M * logNum P J) := by
      have hm := Nat.mul_le_mul_left M hsand
      calc
        2 ^ J * (M * harmNum P (2 ^ J - 1)) = M * (2 ^ J * harmNum P (2 ^ J - 1)) := by
          rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ J) M, Nat.mul_assoc]
        _ ≤ M * (natFact (2 ^ J - 1) * logNum P J) := hm
        _ = natFact (2 ^ J - 1) * (M * logNum P J) := by
          rw [← Nat.mul_assoc, Nat.mul_comm M (natFact _), Nat.mul_assoc]
    have h2 : natFact (2 ^ J - 1) * (M * logNum P J) ≤ 2 ^ J * (J * natFact (2 ^ J - 1)) := by
      have hm := Nat.mul_le_mul_left (natFact (2 ^ J - 1)) hlogJ
      calc
        natFact (2 ^ J - 1) * (M * logNum P J) ≤ natFact (2 ^ J - 1) * (J * 2 ^ J) := hm
        _ = 2 ^ J * (J * natFact (2 ^ J - 1)) := by
          rw [Nat.mul_comm J (2 ^ J), ← Nat.mul_assoc, Nat.mul_comm (natFact _) (2 ^ J),
              Nat.mul_assoc, Nat.mul_comm (natFact _) J]
    exact Nat.le_of_mul_le_mul_left (Nat.le_trans h1 h2) (Nat.two_pow_pos J)
  · intro hharm M hM
    obtain ⟨J0, hJ0⟩ := hharm (2 * M) (by omega)
    refine ⟨J0, fun J hJ => ?_⟩
    have hsand := (harmonic_dyadic_sandwich P J).1
    have hharmJ := hJ0 J hJ
    have h1 : natFact (2 ^ J - 1) * (M * logNum P J) ≤
        2 ^ J * ((2 * M) * harmNum P (2 ^ J - 1)) := by
      have hm := Nat.mul_le_mul_left M hsand
      calc
        natFact (2 ^ J - 1) * (M * logNum P J) = M * (natFact (2 ^ J - 1) * logNum P J) := by
          rw [← Nat.mul_assoc, Nat.mul_comm (natFact _) M, Nat.mul_assoc]
        _ ≤ M * (2 * 2 ^ J * harmNum P (2 ^ J - 1)) := hm
        _ = 2 ^ J * ((2 * M) * harmNum P (2 ^ J - 1)) := by
          rw [← Nat.mul_assoc M (2 * 2 ^ J), ← Nat.mul_assoc M 2 (2 ^ J), Nat.mul_comm M 2,
              Nat.mul_comm (2 * M) (2 ^ J), Nat.mul_assoc (2 ^ J)]
    have h2 : 2 ^ J * ((2 * M) * harmNum P (2 ^ J - 1)) ≤
        natFact (2 ^ J - 1) * (J * 2 ^ J) := by
      have hm := Nat.mul_le_mul_left (2 ^ J) hharmJ
      calc
        2 ^ J * ((2 * M) * harmNum P (2 ^ J - 1)) ≤ 2 ^ J * (J * natFact (2 ^ J - 1)) := hm
        _ = natFact (2 ^ J - 1) * (J * 2 ^ J) := by
          rw [Nat.mul_comm J (natFact _), ← Nat.mul_assoc, Nat.mul_comm (2 ^ J) (natFact _),
              Nat.mul_assoc, Nat.mul_comm (2 ^ J) J]
    exact Nat.le_of_mul_le_mul_left (Nat.le_trans h1 h2) (natFact_pos (2 ^ J - 1))

/-! ### Basic Monotonicity & Closure Laws for `shellCount`, `logNum`, and `HasLogDensityZero` -/

theorem shellCount_mono_pred {P Q : Nat → Prop} (j : Nat)
    (h : ∀ n, 2 ^ j ≤ n → n < 2 ^ (j + 1) → P n → Q n) :
    shellCount P j ≤ shellCount Q j := by
  unfold shellCount
  apply countPred_mono_pred
  intro n _ hle ⟨hge, hP⟩
  have hlt : n < 2 ^ (j + 1) := by have := Nat.two_pow_pos (j + 1); omega
  exact ⟨hge, h n hge hlt hP⟩

open Classical in
theorem shellCount_le_pow2 (P : Nat → Prop) (j : Nat) : shellCount P j ≤ 2 ^ j := by
  rw [shellCount_eq_sumRange]
  calc
    sumRange (2 ^ j) (fun i => if P (2 ^ j + i) then 1 else 0)
        ≤ sumRange (2 ^ j) (fun _ => 1) := by
          apply sumRange_le_ld; intro i _; by_cases h : P (2 ^ j + i) <;> simp [h]
    _ = 2 ^ j := by rw [sumRange_const_ld, Nat.mul_one]

open Classical in
theorem shellCount_union (P Q : Nat → Prop) (j : Nat) :
    shellCount (fun n => P n ∨ Q n) j ≤ shellCount P j + shellCount Q j := by
  rw [shellCount_eq_sumRange, shellCount_eq_sumRange, shellCount_eq_sumRange, ← sumRange_add_ld]
  apply sumRange_le_ld
  intro i _
  by_cases hp : P (2 ^ j + i) <;> by_cases hq : Q (2 ^ j + i) <;> simp [hp, hq]

theorem logNum_mono_pred {P Q : Nat → Prop} (J : Nat)
    (h : ∀ n, 1 ≤ n → P n → Q n) :
    logNum P J ≤ logNum Q J := by
  unfold logNum
  apply sumRange_le_ld
  intro j _
  apply Nat.mul_le_mul_right
  exact shellCount_mono_pred j (fun n hge _ hP => h n (by have := Nat.two_pow_pos j; omega) hP)

theorem logNum_union (P Q : Nat → Prop) (J : Nat) :
    logNum (fun n => P n ∨ Q n) J ≤ logNum P J + logNum Q J := by
  unfold logNum
  rw [← sumRange_add_ld]
  apply sumRange_le_ld
  intro j _
  rw [← Nat.add_mul]
  exact Nat.mul_le_mul_right _ (shellCount_union P Q j)

theorem logNum_le (P : Nat → Prop) (J : Nat) : logNum P J ≤ J * 2 ^ J := by
  unfold logNum
  calc
    sumRange J (fun j => shellCount P j * 2 ^ (J - j))
        ≤ sumRange J (fun _ => 2 ^ J) := by
          apply sumRange_le_ld
          intro j hj
          calc
            shellCount P j * 2 ^ (J - j) ≤ 2 ^ j * 2 ^ (J - j) :=
              Nat.mul_le_mul_right _ (shellCount_le_pow2 P j)
            _ = 2 ^ J := by rw [← Nat.pow_add]; congr 1; omega
    _ = J * 2 ^ J := sumRange_const_ld J (2 ^ J)

theorem logDensityZero_mono {P Q : Nat → Prop}
    (himp : ∀ n, 1 ≤ n → P n → Q n) (hQ : HasLogDensityZero Q) :
    HasLogDensityZero P := by
  intro M hM
  obtain ⟨J0, hJ0⟩ := hQ M hM
  exact ⟨J0, fun J hJ => Nat.le_trans (Nat.mul_le_mul_left M (logNum_mono_pred J himp)) (hJ0 J hJ)⟩

theorem logDensityZero_union {P Q : Nat → Prop}
    (hP : HasLogDensityZero P) (hQ : HasLogDensityZero Q) :
    HasLogDensityZero (fun n => P n ∨ Q n) := by
  intro M hM
  obtain ⟨J1, hJ1⟩ := hP (2 * M) (by omega)
  obtain ⟨J2, hJ2⟩ := hQ (2 * M) (by omega)
  refine ⟨max J1 J2, fun J hJ => ?_⟩
  have h1 := hJ1 J (Nat.le_trans (Nat.le_max_left J1 J2) hJ)
  have h2 := hJ2 J (Nat.le_trans (Nat.le_max_right J1 J2) hJ)
  have hu := Nat.mul_le_mul_left (2 * M) (logNum_union P Q J)
  rw [Nat.mul_add] at hu
  have htot : 2 * (M * logNum (fun n => P n ∨ Q n) J) ≤ 2 * (J * 2 ^ J) := by
    rw [← Nat.mul_assoc]; omega
  exact Nat.le_of_mul_le_mul_left htot (by decide : 0 < 2)

open Classical in
/-- Every bounded (finite) set of natural numbers has logarithmic density `0`. -/
theorem logDensityZero_of_bounded {P : Nat → Prop} (B : Nat) (hB : ∀ n, P n → n ≤ B) :
    HasLogDensityZero P := by
  intro M hM
  let j0 := B + 1
  refine ⟨max j0 (M * j0), fun J hJ => ?_⟩
  have hJge : j0 ≤ J := Nat.le_trans (Nat.le_max_left _ _) hJ
  have hJeq : j0 + (J - j0) = J := by omega
  have htail_zero : ∀ j, j0 ≤ j → shellCount P j = 0 := by
    intro j hj
    rw [shellCount_eq_sumRange]
    have h0 : ∀ k, sumRange k (fun i => if P (2 ^ j + i) then 1 else 0) = 0 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        simp only [sumRange, ih, Nat.zero_add]
        have hnot : ¬ P (2 ^ j + k) := by
          intro hP
          have hle := hB (2 ^ j + k) hP
          have h2j : j ≤ 2 ^ j := le_two_pow_self j
          dsimp only [j0] at hj
          omega
        simp [hnot]
    exact h0 (2 ^ j)
  have hlog_le : logNum P J ≤ j0 * 2 ^ J := by
    have hsplit : logNum P J =
        sumRange j0 (fun j => shellCount P j * 2 ^ (J - j)) +
        sumRange (J - j0) (fun i => shellCount P (j0 + i) * 2 ^ (J - (j0 + i))) := by
      unfold logNum
      calc
        sumRange J (fun j => shellCount P j * 2 ^ (J - j))
            = sumRange (j0 + (J - j0)) (fun j => shellCount P j * 2 ^ (J - j)) := by rw [hJeq]
        _ = sumRange j0 (fun j => shellCount P j * 2 ^ (J - j)) +
            sumRange (J - j0) (fun i => shellCount P (j0 + i) * 2 ^ (J - (j0 + i))) :=
              sumRange_add_split_ld j0 (J - j0) _
    have htail : sumRange (J - j0) (fun i => shellCount P (j0 + i) * 2 ^ (J - (j0 + i))) = 0 := by
      have h0 : ∀ k, sumRange k (fun i => shellCount P (j0 + i) * 2 ^ (J - (j0 + i))) = 0 := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih =>
          simp only [sumRange, ih, htail_zero (j0 + k) (by omega), Nat.zero_mul]
      exact h0 (J - j0)
    rw [hsplit, htail, Nat.add_zero]
    calc
      sumRange j0 (fun j => shellCount P j * 2 ^ (J - j))
          ≤ sumRange j0 (fun _ => 2 ^ J) := by
            apply sumRange_le_ld
            intro j hj
            calc
              shellCount P j * 2 ^ (J - j) ≤ 2 ^ j * 2 ^ (J - j) :=
                Nat.mul_le_mul_right _ (shellCount_le_pow2 P j)
              _ = 2 ^ J := by rw [← Nat.pow_add]; congr 1; omega
      _ = j0 * 2 ^ J := sumRange_const_ld j0 (2 ^ J)
  calc
    M * logNum P J ≤ M * (j0 * 2 ^ J) := Nat.mul_le_mul_left M hlog_le
    _ = (M * j0) * 2 ^ J := (Nat.mul_assoc M j0 (2 ^ J)).symm
    _ ≤ J * 2 ^ J := Nat.mul_le_mul_right _ (Nat.le_trans (Nat.le_max_right _ _) hJ)

/-! ### Part 2: Exact Pure-`Nat` Abel Summation & Unconditional Korec Logarithmic Lift -/

/--
**Exact Pure-`Nat` Abel Summation Theorem**:
Every predicate with asymptotic natural density `0` also has logarithmic density `0`.
-/
theorem natDensityZero_implies_logDensityZero {P : Nat → Prop} (hnat : HasNatDensityZero P) :
    HasLogDensityZero P := by
  intro M hM
  obtain ⟨X0, hX0⟩ := hnat (4 * M) (by omega)
  let j0 := X0 + 1
  refine ⟨max j0 (2 * M * j0), fun J hJ => ?_⟩
  have hJge : j0 ≤ J := Nat.le_trans (Nat.le_max_left _ _) hJ
  have hJeq : j0 + (J - j0) = J := by omega
  have hhead : logNum P J =
      sumRange j0 (fun j => shellCount P j * 2 ^ (J - j)) +
      sumRange (J - j0) (fun i => shellCount P (j0 + i) * 2 ^ (J - (j0 + i))) := by
    unfold logNum
    calc
      sumRange J (fun j => shellCount P j * 2 ^ (J - j))
          = sumRange (j0 + (J - j0)) (fun j => shellCount P j * 2 ^ (J - j)) := by rw [hJeq]
      _ = sumRange j0 (fun j => shellCount P j * 2 ^ (J - j)) +
          sumRange (J - j0) (fun i => shellCount P (j0 + i) * 2 ^ (J - (j0 + i))) :=
            sumRange_add_split_ld j0 (J - j0) _
  have h1 : sumRange j0 (fun j => shellCount P j * 2 ^ (J - j)) ≤ j0 * 2 ^ J := by
    calc
      sumRange j0 (fun j => shellCount P j * 2 ^ (J - j))
          ≤ sumRange j0 (fun _ => 2 ^ J) := by
            apply sumRange_le_ld
            intro j hj
            calc
              shellCount P j * 2 ^ (J - j) ≤ 2 ^ j * 2 ^ (J - j) :=
                Nat.mul_le_mul_right _ (shellCount_le_pow2 P j)
              _ = 2 ^ J := by rw [← Nat.pow_add]; congr 1; omega
      _ = j0 * 2 ^ J := sumRange_const_ld j0 (2 ^ J)
  have h2 : (2 * M) * sumRange (J - j0) (fun i => shellCount P (j0 + i) * 2 ^ (J - (j0 + i))) ≤
      (J - j0) * 2 ^ J := by
    rw [← sumRange_mul_left_ld]
    calc
      sumRange (J - j0) (fun i => (2 * M) * (shellCount P (j0 + i) * 2 ^ (J - (j0 + i))))
          ≤ sumRange (J - j0) (fun _ => 2 ^ J) := by
            apply sumRange_le_ld
            intro i hi
            let j := j0 + i
            have hXge : X0 ≤ 2 ^ (j + 1) - 1 := by
              have h1' : j ≤ 2 ^ j := le_two_pow_self j
              rw [Nat.pow_succ]
              have hpos := Nat.two_pow_pos j
              dsimp only [j, j0] at h1' ⊢
              omega
            have hsc_le : shellCount P j ≤ countPred P (2 ^ (j + 1) - 1) := by
              unfold shellCount
              exact countPred_mono_pred _ (fun _ _ _ h => h.2)
            have hbound := hX0 (2 ^ (j + 1) - 1) hXge
            have h4M : (4 * M) * shellCount P j ≤ 2 * 2 ^ j := by
              have hle1 := Nat.le_trans (Nat.mul_le_mul_left (4 * M) hsc_le) hbound
              have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ, Nat.mul_comm]
              omega
            have h2M : (2 * M) * shellCount P j ≤ 2 ^ j := by
              have h2eq : (4 * M) * shellCount P j = 2 * ((2 * M) * shellCount P j) := by
                rw [← Nat.mul_assoc]; congr 1; omega
              rw [h2eq] at h4M
              exact Nat.le_of_mul_le_mul_left h4M (by decide : 0 < 2)
            calc
              (2 * M) * (shellCount P j * 2 ^ (J - j))
                  = ((2 * M) * shellCount P j) * 2 ^ (J - j) := (Nat.mul_assoc _ _ _).symm
              _ ≤ 2 ^ j * 2 ^ (J - j) := Nat.mul_le_mul_right _ h2M
              _ = 2 ^ J := by rw [← Nat.pow_add]; congr 1; dsimp only [j]; omega
      _ = (J - j0) * 2 ^ J := sumRange_const_ld (J - j0) (2 ^ J)
  have h1_scaled : (2 * M) * sumRange j0 (fun j => shellCount P j * 2 ^ (J - j)) ≤ J * 2 ^ J := by
    calc
      (2 * M) * sumRange j0 (fun j => shellCount P j * 2 ^ (J - j))
          ≤ (2 * M) * (j0 * 2 ^ J) := Nat.mul_le_mul_left (2 * M) h1
      _ = (2 * M * j0) * 2 ^ J := (Nat.mul_assoc (2 * M) j0 (2 ^ J)).symm
      _ ≤ J * 2 ^ J := Nat.mul_le_mul_right _ (Nat.le_trans (Nat.le_max_right _ _) hJ)
  have h2_scaled : (2 * M) * sumRange (J - j0) (fun i => shellCount P (j0 + i) * 2 ^ (J - (j0 + i))) ≤
      J * 2 ^ J :=
    Nat.le_trans h2 (Nat.mul_le_mul_right _ (by omega))
  have htot : 2 * (M * logNum P J) ≤ 2 * (J * 2 ^ J) := by
    rw [← Nat.mul_assoc, hhead, Nat.mul_add]
    omega
  exact Nat.le_of_mul_le_mul_left htot (by decide : 0 < 2)


/-! ### Part 3: Unconditional Multiplicative, Power-Root & Collatz Preimage Invariance -/

/--
**Upward Shell-Shift Invariance**:
If every dyadic shell `j` of `Q` is bounded by `c` times shell `j + s` of `P`,
then `HasLogDensityZero P → HasLogDensityZero Q`.
-/
theorem logDensityZero_of_shell_shift_up {P Q : Nat → Prop} (c s : Nat) (hc : c ≥ 1)
    (hshift : ∀ j, shellCount Q j ≤ c * shellCount P (j + s))
    (hP : HasLogDensityZero P) :
    HasLogDensityZero Q := by
  intro M hM
  obtain ⟨J0, hJ0⟩ := hP (2 * c * 2 ^ s * M)
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hc) (Nat.two_pow_pos s)) hM)
  refine ⟨max J0 s, fun J hJ => ?_⟩
  have hJs_ge : J0 ≤ J + s := Nat.le_trans (Nat.le_max_left J0 s) (by omega)
  have hs_le : s ≤ J := Nat.le_trans (Nat.le_max_right J0 s) hJ
  have hlog_le : logNum Q J ≤ c * logNum P (J + s) := by
    unfold logNum
    have hsplit : logNum P (J + s) =
        sumRange s (fun j => shellCount P j * 2 ^ (J + s - j)) +
        sumRange J (fun j => shellCount P (s + j) * 2 ^ (J + s - (s + j))) := by
      unfold logNum
      have hcomm : J + s = s + J := Nat.add_comm J s
      calc
        sumRange (J + s) (fun j => shellCount P j * 2 ^ (J + s - j))
            = sumRange (s + J) (fun j => shellCount P j * 2 ^ (J + s - j)) := by rw [hcomm]
        _ = sumRange s (fun j => shellCount P j * 2 ^ (J + s - j)) +
            sumRange J (fun j => shellCount P (s + j) * 2 ^ (J + s - (s + j))) :=
              sumRange_add_split_ld s J _
    have htail_le : sumRange J (fun j => shellCount Q j * 2 ^ (J - j)) ≤
        c * sumRange J (fun j => shellCount P (s + j) * 2 ^ (J + s - (s + j))) := by
      rw [← sumRange_mul_left_ld]
      apply sumRange_le_ld
      intro j _
      have hexp : J + s - (s + j) = J - j := by omega
      have hcomm : s + j = j + s := Nat.add_comm s j
      rw [hexp, hcomm, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (hshift j)
    have hsub : sumRange J (fun j => shellCount P (s + j) * 2 ^ (J + s - (s + j))) ≤
        sumRange (J + s) (fun j => shellCount P j * 2 ^ (J + s - j)) := by
      have : sumRange (J + s) (fun j => shellCount P j * 2 ^ (J + s - j)) = logNum P (J + s) := rfl
      rw [this, hsplit]; exact Nat.le_add_left _ _
    exact Nat.le_trans htail_le (Nat.mul_le_mul_left c hsub)
  have hPbound := hJ0 (J + s) hJs_ge
  have hJs_le : J + s ≤ 2 * J := by omega
  have hpow_eq : 2 ^ (J + s) = 2 ^ s * 2 ^ J := by rw [Nat.pow_add, Nat.mul_comm]
  have h1 : (2 * 2 ^ s) * (M * logNum Q J) ≤ (2 * c * 2 ^ s * M) * logNum P (J + s) := by
    calc
      (2 * 2 ^ s) * (M * logNum Q J) ≤ (2 * 2 ^ s) * (M * (c * logNum P (J + s))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left M hlog_le)
      _ = (2 * c * 2 ^ s * M) * logNum P (J + s) := by
        rw [← Nat.mul_assoc M c, Nat.mul_comm M c, ← Nat.mul_assoc, ← Nat.mul_assoc,
            Nat.mul_assoc 2 (2 ^ s) c, Nat.mul_comm (2 ^ s) c, ← Nat.mul_assoc 2 c (2 ^ s)]
  have h2 : (2 * c * 2 ^ s * M) * logNum P (J + s) ≤ (2 * 2 ^ s) * (J * 2 ^ J) := by
    calc
      (2 * c * 2 ^ s * M) * logNum P (J + s) ≤ (J + s) * 2 ^ (J + s) := hPbound
      _ ≤ (2 * J) * (2 ^ s * 2 ^ J) := by
        rw [hpow_eq]; exact Nat.mul_le_mul_right _ hJs_le
      _ = (2 * 2 ^ s) * (J * 2 ^ J) := by
        rw [Nat.mul_assoc 2 J, ← Nat.mul_assoc J (2 ^ s), Nat.mul_comm J (2 ^ s),
            Nat.mul_assoc (2 ^ s) J, ← Nat.mul_assoc 2 (2 ^ s)]
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans h1 h2) (Nat.mul_pos (by decide) (Nat.two_pow_pos s))

/--
**Downward Shell-Shift Invariance**:
If every dyadic shell `j + s` of `Q` is bounded by `c` times shell `j` of `P`,
then `HasLogDensityZero P → HasLogDensityZero Q`.
-/
theorem logDensityZero_of_shell_shift_down {P Q : Nat → Prop} (c s : Nat) (hc : c ≥ 1)
    (hshift : ∀ j, shellCount Q (j + s) ≤ c * shellCount P j)
    (hP : HasLogDensityZero P) :
    HasLogDensityZero Q := by
  intro M hM
  obtain ⟨J0, hJ0⟩ := hP (2 * c * M) (Nat.mul_pos (Nat.mul_pos (by decide) hc) hM)
  refine ⟨max (J0 + s) (2 * M * s), fun J hJ => ?_⟩
  have hs_le : s ≤ J := Nat.le_trans (by omega : s ≤ J0 + s) (Nat.le_trans (Nat.le_max_left _ _) hJ)
  have hJeq : s + (J - s) = J := by omega
  have hsplit : logNum Q J =
      sumRange s (fun j => shellCount Q j * 2 ^ (J - j)) +
      sumRange (J - s) (fun i => shellCount Q (s + i) * 2 ^ (J - (s + i))) := by
    unfold logNum
    calc
      sumRange J (fun j => shellCount Q j * 2 ^ (J - j))
          = sumRange (s + (J - s)) (fun j => shellCount Q j * 2 ^ (J - j)) := by rw [hJeq]
      _ = sumRange s (fun j => shellCount Q j * 2 ^ (J - j)) +
          sumRange (J - s) (fun i => shellCount Q (s + i) * 2 ^ (J - (s + i))) :=
            sumRange_add_split_ld s (J - s) _
  have h1 : sumRange s (fun j => shellCount Q j * 2 ^ (J - j)) ≤ s * 2 ^ J := by
    calc
      sumRange s (fun j => shellCount Q j * 2 ^ (J - j))
          ≤ sumRange s (fun _ => 2 ^ J) := by
            apply sumRange_le_ld
            intro j hj
            calc
              shellCount Q j * 2 ^ (J - j) ≤ 2 ^ j * 2 ^ (J - j) :=
                Nat.mul_le_mul_right _ (shellCount_le_pow2 Q j)
              _ = 2 ^ J := by rw [← Nat.pow_add]; congr 1; omega
      _ = s * 2 ^ J := sumRange_const_ld s (2 ^ J)
  have h2 : sumRange (J - s) (fun i => shellCount Q (s + i) * 2 ^ (J - (s + i))) ≤
      c * logNum P (J - s) := by
    unfold logNum
    rw [← sumRange_mul_left_ld]
    apply sumRange_le_ld
    intro i _
    have hexp : J - (s + i) = (J - s) - i := by omega
    have hcomm : s + i = i + s := Nat.add_comm s i
    rw [hexp, hcomm, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (hshift i)
  have hPbound := hJ0 (J - s) (by have := Nat.le_trans (Nat.le_max_left _ _) hJ; omega)
  have hpart1 : (2 * M) * sumRange s (fun j => shellCount Q j * 2 ^ (J - j)) ≤ J * 2 ^ J := by
    calc
      (2 * M) * sumRange s (fun j => shellCount Q j * 2 ^ (J - j))
          ≤ (2 * M) * (s * 2 ^ J) := Nat.mul_le_mul_left _ h1
      _ = (2 * M * s) * 2 ^ J := (Nat.mul_assoc (2 * M) s (2 ^ J)).symm
      _ ≤ J * 2 ^ J := Nat.mul_le_mul_right _ (Nat.le_trans (Nat.le_max_right _ _) hJ)
  have hpart2 : (2 * M) * sumRange (J - s) (fun i => shellCount Q (s + i) * 2 ^ (J - (s + i))) ≤
      J * 2 ^ J := by
    calc
      (2 * M) * sumRange (J - s) (fun i => shellCount Q (s + i) * 2 ^ (J - (s + i)))
          ≤ (2 * M) * (c * logNum P (J - s)) := Nat.mul_le_mul_left _ h2
      _ = (2 * c * M) * logNum P (J - s) := by
        rw [← Nat.mul_assoc, Nat.mul_assoc 2 M c, Nat.mul_comm M c, ← Nat.mul_assoc 2 c M]
      _ ≤ (J - s) * 2 ^ (J - s) := hPbound
      _ ≤ J * 2 ^ J := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
  have htot : 2 * (M * logNum Q J) ≤ 2 * (J * 2 ^ J) := by
    rw [← Nat.mul_assoc, hsplit, Nat.mul_add]
    omega
  exact Nat.le_of_mul_le_mul_left htot (by decide : 0 < 2)

private theorem exists_pow2_sandwich {a : Nat} (ha : a ≥ 1) :
    ∃ s, 2 ^ s ≤ a ∧ a < 2 ^ (s + 1) := by
  have hgen : ∀ bound, a ≤ bound → ∃ s, 2 ^ s ≤ a ∧ a < 2 ^ (s + 1) := by
    intro bound
    induction bound with
    | zero => intro h; omega
    | succ b ih =>
      intro hle
      by_cases hlt : a ≤ b
      · exact ih hlt
      · have heq : a = b + 1 := by omega
        by_cases hb0 : b = 0
        · refine ⟨0, by omega, by omega⟩
        · have hb1 : 1 ≤ b := by omega
          have hgen_prev : ∃ s, 2 ^ s ≤ b ∧ b < 2 ^ (s + 1) := by
            clear ih hle hlt heq
            have hstrong : ∀ m, 1 ≤ m → ∃ s, 2 ^ s ≤ m ∧ m < 2 ^ (s + 1) := by
              intro m hm
              induction m with
              | zero => omega
              | succ m ihm =>
                cases m with
                | zero => exact ⟨0, by decide, by decide⟩
                | succ m' =>
                  obtain ⟨s, hs1, hs2⟩ := ihm (by omega)
                  by_cases hhit : m' + 2 < 2 ^ (s + 1)
                  · exact ⟨s, by omega, hhit⟩
                  · refine ⟨s + 1, by omega, ?_⟩
                    rw [Nat.pow_succ]; have := Nat.two_pow_pos (s + 1); omega
            exact hstrong b hb1
          obtain ⟨s, hs1, hs2⟩ := hgen_prev
          by_cases hhit : a < 2 ^ (s + 1)
          · exact ⟨s, by omega, hhit⟩
          · refine ⟨s + 1, by omega, ?_⟩
            rw [Nat.pow_succ]; have := Nat.two_pow_pos (s + 1); omega
  exact hgen a (Nat.le_refl a)

/--
**Unconditional Multiplicative Preimage Invariance**:
For EVERY positive integer scale `a ≥ 1`, `HasLogDensityZero P → HasLogDensityZero (fun n => P (a * n))`.
-/
theorem logDensityZero_mul_preimage {P : Nat → Prop} (a : Nat) (ha : a ≥ 1)
    (hP : HasLogDensityZero P) :
    HasLogDensityZero (fun n => P (a * n)) := by
  obtain ⟨s, hs1, hs2⟩ := exists_pow2_sandwich ha
  let Q1 : Nat → Prop := fun n => P (a * n) ∧ ∃ j, 2 ^ j ≤ n ∧ n < 2 ^ (j + 1) ∧ a * n < 2 ^ (j + s + 1)
  let Q2 : Nat → Prop := fun n => P (a * n) ∧ ∃ j, 2 ^ j ≤ n ∧ n < 2 ^ (j + 1) ∧ 2 ^ (j + s + 1) ≤ a * n
  have hQ1 : HasLogDensityZero Q1 := by
    apply logDensityZero_of_shell_shift_up 1 s (by decide) _ hP
    intro j
    rw [Nat.one_mul]
    unfold shellCount
    apply countPred_inj_le (2 ^ (j + 1) - 1) (2 ^ (j + s + 1) - 1) (fun n => a * n)
    · intro n _ hnle ⟨hge, hPa, j', hj'1, hj'2, hlt'⟩
      have hjeq : j' = j := by
        by_cases hlt : j' < j
        · have : 2 ^ (j' + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
          omega
        · by_cases hgt : j < j'
          · have : 2 ^ (j + 1) ≤ 2 ^ j' := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
            have := Nat.two_pow_pos (j + 1)
            omega
          · omega
      subst j'
      have hlow : 2 ^ (j + s) ≤ a * n := by
        rw [Nat.pow_add, Nat.mul_comm]
        exact Nat.mul_le_mul hs1 hge
      have hpos : 1 ≤ a * n := by have := Nat.two_pow_pos (j + s); omega
      exact ⟨hpos, by omega, hlow, hPa⟩
    · intro x y _ _ _ _ _ _ heq
      exact Nat.eq_of_mul_eq_mul_left ha heq
  have hQ2 : HasLogDensityZero Q2 := by
    apply logDensityZero_of_shell_shift_up 1 (s + 1) (by decide) _ hP
    intro j
    rw [Nat.one_mul]
    unfold shellCount
    apply countPred_inj_le (2 ^ (j + 1) - 1) (2 ^ (j + (s + 1) + 1) - 1) (fun n => a * n)
    · intro n _ hnle ⟨hge, hPa, j', hj'1, hj'2, hge'⟩
      have hjeq : j' = j := by
        by_cases hlt : j' < j
        · have : 2 ^ (j' + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
          omega
        · by_cases hgt : j < j'
          · have : 2 ^ (j + 1) ≤ 2 ^ j' := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
            have := Nat.two_pow_pos (j + 1)
            omega
          · omega
      subst j'
      have hhi : a * n < 2 ^ (j + (s + 1) + 1) := by
        have h1 : a * n < 2 ^ (s + 1) * 2 ^ (j + 1) := Nat.mul_lt_mul_of_lt_of_lt hs2 hj'2
        rw [← Nat.pow_add] at h1
        have hexp : s + 1 + (j + 1) = j + (s + 1) + 1 := by omega
        rwa [hexp] at h1
      have hlow : 2 ^ (j + (s + 1)) ≤ a * n := by
        have hexp : j + (s + 1) = j + s + 1 := by omega
        rwa [hexp]
      have hpos : 1 ≤ a * n := by have := Nat.two_pow_pos (j + (s + 1)); omega
      exact ⟨hpos, by omega, hlow, hPa⟩
    · intro x y _ _ _ _ _ _ heq
      exact Nat.eq_of_mul_eq_mul_left ha heq
  apply logDensityZero_mono (Q := fun n => Q1 n ∨ Q2 n) _ (logDensityZero_union hQ1 hQ2)
  intro n hn hPa
  obtain ⟨j, hj1, hj2⟩ := exists_pow2_sandwich hn
  by_cases hsplit : a * n < 2 ^ (j + s + 1)
  · exact Or.inl ⟨hPa, j, hj1, hj2, hsplit⟩
  · exact Or.inr ⟨hPa, j, hj1, hj2, by omega⟩

/--
**Exact Multiplicative Dilation Invariance (`HasLogDensityZero P ↔ HasLogDensityZero (a · P)`)**:
For EVERY positive integer scale `a ≥ 1`, scaling a set `P` by `a` preserves logarithmic density `0`
in **both** directions.
-/
theorem logDensityZero_dilate_iff {P : Nat → Prop} (a : Nat) (ha : a ≥ 1) :
    HasLogDensityZero P ↔ HasLogDensityZero (fun m => ∃ n, 1 ≤ n ∧ m = a * n ∧ P n) := by
  let aP : Nat → Prop := fun m => ∃ n, 1 ≤ n ∧ m = a * n ∧ P n
  constructor
  · intro hP
    obtain ⟨s, hs1, hs2⟩ := exists_pow2_sandwich ha
    -- For `m = a*n ∈ [2^(j + s + 1), 2^(j + s + 2))`, `n` lies in shell `j` or `j + 1`.
    let R1 : Nat → Prop := fun m => ∃ n, 1 ≤ n ∧ m = a * n ∧ P n ∧ ∃ j, 2 ^ j ≤ n ∧ n < 2 ^ (j + 1) ∧ m < 2 ^ (j + s + 1)
    let R2 : Nat → Prop := fun m => ∃ n, 1 ≤ n ∧ m = a * n ∧ P n ∧ ∃ j, 2 ^ j ≤ n ∧ n < 2 ^ (j + 1) ∧ 2 ^ (j + s + 1) ≤ m
    have hR1 : HasLogDensityZero R1 := by
      apply logDensityZero_of_shell_shift_down 1 s (by decide) _ hP
      intro j
      rw [Nat.one_mul]
      unfold shellCount
      apply countPred_inj_le (2 ^ (j + s + 1) - 1) (2 ^ (j + 1) - 1) (fun m => m / a)
      · intro m _ hmle ⟨hge, n, hn1, hmeq, hPn, j', hj'1, hj'2, hm_lt'⟩
        have hdiv : m / a = n := by rw [hmeq, Nat.mul_div_cancel_left n ha]
        rw [hdiv]
        have hjeq : j' = j := by
          by_cases hlt : j' < j
          · have : 2 ^ (j' + s + 1) ≤ 2 ^ (j + s) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
            omega
          · by_cases hgt : j < j'
            · have hlow' : 2 ^ (j' + s) ≤ a * n := by
                rw [Nat.pow_add, Nat.mul_comm]; exact Nat.mul_le_mul hs1 hj'1
              have hstep : 2 ^ (j + s + 1) ≤ 2 ^ (j' + s) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
              have := Nat.two_pow_pos (j + s + 1)
              omega
            · omega
        subst hjeq
        exact ⟨hn1, by omega, hj'1, hPn⟩
      · intro x y _ _ _ _ ⟨_, nx, _, hx, _⟩ ⟨_, ny, _, hy, _⟩ heq
        rw [hx, hy, Nat.mul_div_cancel_left nx ha, Nat.mul_div_cancel_left ny ha] at heq
        rw [hx, hy, heq]
    have hR2 : HasLogDensityZero R2 := by
      apply logDensityZero_of_shell_shift_down 1 (s + 1) (by decide) _ hP
      intro j
      rw [Nat.one_mul]
      unfold shellCount
      apply countPred_inj_le (2 ^ (j + (s + 1) + 1) - 1) (2 ^ (j + 1) - 1) (fun m => m / a)
      · intro m _ hmle ⟨hge, n, hn1, hmeq, hPn, j', hj'1, hj'2, hm_ge'⟩
        have hdiv : m / a = n := by rw [hmeq, Nat.mul_div_cancel_left n ha]
        rw [hdiv]
        have hjeq : j' = j := by
          by_cases hlt : j' < j
          · have hhi' : a * n < 2 ^ (j' + s + 2) := by
              have h1 := Nat.mul_lt_mul_of_lt_of_lt hs2 hj'2
              rw [← Nat.pow_add] at h1
              have hexp : s + 1 + (j' + 1) = j' + s + 2 := by omega
              rwa [hexp] at h1
            have hstep : 2 ^ (j' + s + 2) ≤ 2 ^ (j + (s + 1)) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
            omega
          · by_cases hgt : j < j'
            · have hstep : 2 ^ (j + (s + 1) + 1) ≤ 2 ^ (j' + s + 1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
              have := Nat.two_pow_pos (j + (s + 1) + 1)
              omega
            · omega
        subst hjeq
        exact ⟨hn1, by omega, hj'1, hPn⟩
      · intro x y _ _ _ _ ⟨_, nx, _, hx, _⟩ ⟨_, ny, _, hy, _⟩ heq
        rw [hx, hy, Nat.mul_div_cancel_left nx ha, Nat.mul_div_cancel_left ny ha] at heq
        rw [hx, hy, heq]
    apply logDensityZero_mono (Q := fun m => R1 m ∨ R2 m) _ (logDensityZero_union hR1 hR2)
    intro m _ ⟨n, hn1, hmeq, hPn⟩
    obtain ⟨j, hj1, hj2⟩ := exists_pow2_sandwich hn1
    by_cases hsplit : m < 2 ^ (j + s + 1)
    · exact Or.inl ⟨n, hn1, hmeq, hPn, j, hj1, hj2, hsplit⟩
    · exact Or.inr ⟨n, hn1, hmeq, hPn, j, hj1, hj2, by omega⟩
  · intro haP
    have hpre := logDensityZero_mul_preimage a ha haP
    apply logDensityZero_mono _ hpre
    intro n hn hPn
    exact ⟨n, hn, rfl, hPn⟩

private theorem countPred_fiber_le {P Q : Nat → Prop} (x y F : Nat) (π : Nat → Nat)
    (hmap : ∀ n, 1 ≤ n → n ≤ x → P n → 1 ≤ π n ∧ π n ≤ y ∧ Q (π n))
    (hfiber : ∀ m, 1 ≤ m → m ≤ y → Q m → countPred (fun n => P n ∧ π n = m) x ≤ F) :
    countPred P x ≤ F * countPred Q y := by
  induction y generalizing P with
  | zero =>
    have h0 : ∀ k, k ≤ x → countPred P k = 0 := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ihk =>
        simp only [countPred, ihk (by omega), Nat.zero_add]
        have hnot : ¬ P (k + 1) := by
          intro hP
          have ⟨h1, h2, _⟩ := hmap (k + 1) (by omega) (by omega) hP
          omega
        simp [hnot]
    rw [h0 x (Nat.le_refl x)]
    exact Nat.zero_le _
  | succ y ih =>
    have hsplit : countPred P x =
        countPred (fun n => P n ∧ π n ≤ y) x + countPred (fun n => P n ∧ π n = y + 1) x := by
      apply countPred_disjoint_eq x
      · intro n _ _ h; omega
      · intro n hn1 hnx
        constructor
        · intro hP
          have ⟨_, hle, _⟩ := hmap n hn1 hnx hP
          by_cases heq : π n = y + 1
          · exact Or.inr ⟨hP, heq⟩
          · exact Or.inl ⟨hP, by omega⟩
        · rintro (⟨hP, _⟩ | ⟨hP, _⟩) <;> exact hP
    have hprev : countPred (fun n => P n ∧ π n ≤ y) x ≤ F * countPred Q y := by
      apply ih
      · intro n hn1 hnx ⟨hP, hle⟩
        have ⟨h1, _, hQ⟩ := hmap n hn1 hnx hP
        exact ⟨h1, hle, hQ⟩
      · intro m hm1 hmy hQm
        have hmono : countPred (fun n => (P n ∧ π n ≤ y) ∧ π n = m) x ≤
            countPred (fun n => P n ∧ π n = m) x :=
          countPred_mono_pred x (fun _ _ _ h => ⟨h.1.1, h.2⟩)
        exact Nat.le_trans hmono (hfiber m hm1 (by omega) hQm)
    rw [hsplit]
    simp only [countPred]
    by_cases hQy : Q (y + 1)
    · simp only [hQy, ↓reduceIte, Nat.mul_add, Nat.mul_one]
      have hlast := hfiber (y + 1) (by omega) (Nat.le_refl _) hQy
      omega
    · simp only [hQy, ↓reduceIte, Nat.add_zero]
      have hlast0 : countPred (fun n => P n ∧ π n = y + 1) x = 0 := by
        have h0 : ∀ k, k ≤ x → countPred (fun n => P n ∧ π n = y + 1) k = 0 := by
          intro k hk
          induction k with
          | zero => rfl
          | succ k ihk =>
            simp only [countPred, ihk (by omega), Nat.zero_add]
            have hnot : ¬ (P (k + 1) ∧ π (k + 1) = y + 1) := by
              rintro ⟨hP, heq⟩
              have ⟨_, _, hQ⟩ := hmap (k + 1) (by omega) (by omega) hP
              rw [heq] at hQ
              exact hQy hQ
            simp [hnot]
        exact h0 x (Nat.le_refl x)
      omega

private theorem pow_succ_sub_le (m d : Nat) :
    (m + 1) ^ d - m ^ d ≤ d * (m + 1) ^ (d - 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    cases d with
    | zero => simp
    | succ d' =>
      have hsub : d' + 1 + 1 - 1 = d' + 1 := by omega
      rw [hsub]
      have h1' : (m + 1) ^ (d' + 2) = (m + 1) ^ (d' + 1) * m + (m + 1) ^ (d' + 1) := by
        rw [Nat.pow_succ, Nat.mul_add, Nat.mul_one]
      have h2' : m ^ (d' + 2) = m ^ (d' + 1) * m := Nat.pow_succ m (d' + 1)
      have hle_pow : m ^ (d' + 1) ≤ (m + 1) ^ (d' + 1) := Nat.pow_le_pow_left (by omega) _
      have hle_mul : m ^ (d' + 1) * m ≤ (m + 1) ^ (d' + 1) * m := Nat.mul_le_mul_right m hle_pow
      have hstep1 : (m + 1) ^ (d' + 2) - m ^ (d' + 2) =
          ((m + 1) ^ (d' + 1) - m ^ (d' + 1)) * m + (m + 1) ^ (d' + 1) := by
        have hsm : ((m + 1) ^ (d' + 1) - m ^ (d' + 1)) * m =
            (m + 1) ^ (d' + 1) * m - m ^ (d' + 1) * m := Nat.sub_mul _ _ _
        rw [h1', h2', hsm]; omega
      have hih : (m + 1) ^ (d' + 1) - m ^ (d' + 1) ≤ (d' + 1) * (m + 1) ^ d' := by
        simpa using ih
      have hstep2 : ((m + 1) ^ (d' + 1) - m ^ (d' + 1)) * m ≤
          (d' + 1) * (m + 1) ^ (d' + 1) := by
        calc
          ((m + 1) ^ (d' + 1) - m ^ (d' + 1)) * m
              ≤ ((d' + 1) * (m + 1) ^ d') * (m + 1) := Nat.mul_le_mul hih (by omega)
          _ = (d' + 1) * ((m + 1) ^ d' * (m + 1)) := Nat.mul_assoc _ _ _
          _ = (d' + 1) * (m + 1) ^ (d' + 1) := by rw [← Nat.pow_succ]
      rw [hstep1]
      have hadd : (d' + 1 + 1) * (m + 1) ^ (d' + 1) =
          (d' + 1) * (m + 1) ^ (d' + 1) + (m + 1) ^ (d' + 1) := Nat.succ_mul _ _
      omega

private theorem countPred_interval_le (a b x : Nat) :
    countPred (fun n => a ≤ n ∧ n < b) x ≤ b - a := by
  have hlen : countPred (fun _ => True) (b - a) = b - a := by
    have : ∀ k, countPred (fun _ => True) k = k := by
      intro k; induction k with | zero => rfl | succ k ih => simp [countPred, ih]
    exact this _
  rw [← hlen]
  apply countPred_inj_le x (b - a) (fun n => n - a + 1)
  · intro n _ _ ⟨h1, h2⟩
    exact ⟨by omega, by omega, trivial⟩
  · intro u v _ _ _ _ ⟨hu1, _⟩ ⟨hv1, _⟩ heq
    omega

open Classical in
/--
**Unconditional Power-Root Pullback Invariance (`n ↦ ⌊n^(1/e)⌋`)**:
For EVERY integer root `e ≥ 1` and EVERY predicate `Q`, if `Q` has logarithmic density `0`,
then the set of integers `n` whose `e`-th integer root `m` (`m^e ≤ n < (m+1)^e`) satisfies `Q`
also has logarithmic density `0`!
-/
theorem logDensityZero_root_pullback {Q : Nat → Prop} (e : Nat) (he : e ≥ 1)
    (hQ : HasLogDensityZero Q) :
    HasLogDensityZero (fun n => ∃ m, m ^ e ≤ n ∧ n < (m + 1) ^ e ∧ Q m) := by
  let R : Nat → Prop := fun n => ∃ m, m ^ e ≤ n ∧ n < (m + 1) ^ e ∧ Q m
  -- Exact shell bound: on shell `j = e * i + r` (`r < e`),
  -- `shellCount R j ≤ (e * 2^(e - 1) * 2^((e - 1) * i)) * shellCount Q i`!
  have hshell_root : ∀ i r, r < e →
      shellCount R (e * i + r) ≤ (e * 2 ^ (e - 1) * 2 ^ ((e - 1) * i)) * shellCount Q i := by
    intro i r hr
    let j := e * i + r
    let F := e * 2 ^ (e - 1) * 2 ^ ((e - 1) * i)
    -- Unique `e`-th root extraction on `R n`
    have hroot_uniq : ∀ n m1 m2, m1 ^ e ≤ n → n < (m1 + 1) ^ e → m2 ^ e ≤ n → n < (m2 + 1) ^ e → m1 = m2 := by
      intro n m1 m2 h1a h1b h2a h2b
      by_cases hlt : m1 < m2
      · have : (m1 + 1) ^ e ≤ m2 ^ e := Nat.pow_le_pow_left (by omega) e
        omega
      · by_cases hgt : m2 < m1
        · have : (m2 + 1) ^ e ≤ m1 ^ e := Nat.pow_le_pow_left (by omega) e
          omega
        · omega
    -- Classical root function `π` on `Nat`
    let π : Nat → Nat := fun n =>
      if h : ∃ m, m ^ e ≤ n ∧ n < (m + 1) ^ e then Classical.choose h else 0
    have hπ_spec : ∀ n m, m ^ e ≤ n → n < (m + 1) ^ e → π n = m := by
      intro n m h1 h2
      have hex : ∃ m', m' ^ e ≤ n ∧ n < (m' + 1) ^ e := ⟨m, h1, h2⟩
      simp only [π, hex, ↓reduceDIte]
      have hspec := Classical.choose_spec hex
      exact hroot_uniq n (Classical.choose hex) m hspec.1 hspec.2 h1 h2
    unfold shellCount
    apply countPred_fiber_le (2 ^ (j + 1) - 1) (2 ^ (i + 1) - 1) F π
    · intro n _ hnle ⟨hge, m, hm1, hm2, hQm⟩
      rw [hπ_spec n m hm1 hm2]
      have hm_lt : m < 2 ^ (i + 1) := by
        by_cases hbad : 2 ^ (i + 1) ≤ m
        · have hp1 : (2 ^ (i + 1)) ^ e ≤ m ^ e := Nat.pow_le_pow_left hbad e
          have hp2 : (2 ^ (i + 1)) ^ e = 2 ^ (e * i + e) := by
            rw [← Nat.pow_mul, Nat.add_mul, Nat.one_mul, Nat.mul_comm i e]
          have hp3 : 2 ^ (j + 1) ≤ 2 ^ (e * i + e) :=
            Nat.pow_le_pow_right (by decide : 0 < 2) (by dsimp only [j]; omega)
          have hpos := Nat.two_pow_pos (j + 1)
          omega
        · omega
      have hm_ge : 2 ^ i ≤ m := by
        by_cases hbad : m < 2 ^ i
        · have hp1 : (m + 1) ^ e ≤ (2 ^ i) ^ e := Nat.pow_le_pow_left (by omega) e
          have hp2 : (2 ^ i) ^ e = 2 ^ (e * i) := by rw [← Nat.pow_mul, Nat.mul_comm]
          have hp3 : 2 ^ (e * i) ≤ 2 ^ j :=
            Nat.pow_le_pow_right (by decide : 0 < 2) (by dsimp only [j]; omega)
          dsimp only [j] at hp3 hge
          omega
        · omega
      have hm_pos : 1 ≤ m := by have := Nat.two_pow_pos i; omega
      have h2pos := Nat.two_pow_pos (i + 1)
      exact ⟨hm_pos, by omega, hm_ge, hQm⟩
    · intro m _ hmle ⟨_, _⟩
      have hm_lt : m < 2 ^ (i + 1) := by have := Nat.two_pow_pos (i + 1); omega
      have hsub_le : countPred (fun n => (2 ^ j ≤ n ∧ R n) ∧ π n = m) (2 ^ (j + 1) - 1) ≤
          countPred (fun n => m ^ e ≤ n ∧ n < (m + 1) ^ e) (2 ^ (j + 1) - 1) := by
        apply countPred_mono_pred
        intro n _ _ ⟨⟨_, m', hm'1, hm'2, _⟩, hπeq⟩
        have hm'eq : m' = m := by rw [← hπeq, hπ_spec n m' hm'1 hm'2]
        subst hm'eq
        exact ⟨hm'1, hm'2⟩
      have hdiff_le : (m + 1) ^ e - m ^ e ≤ F := by
        have hd := pow_succ_sub_le m e
        have hme : (m + 1) ^ (e - 1) ≤ 2 ^ (e - 1) * 2 ^ ((e - 1) * i) := by
          calc
            (m + 1) ^ (e - 1) ≤ (2 ^ (i + 1)) ^ (e - 1) := Nat.pow_le_pow_left (by omega) (e - 1)
            _ = 2 ^ ((i + 1) * (e - 1)) := (Nat.pow_mul _ _ _).symm
            _ = 2 ^ ((e - 1) * i + (e - 1)) := by
              congr 1; rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
            _ = 2 ^ (e - 1) * 2 ^ ((e - 1) * i) := by rw [Nat.pow_add, Nat.mul_comm]
        dsimp only [F]
        calc
          (m + 1) ^ e - m ^ e ≤ e * (m + 1) ^ (e - 1) := hd
          _ ≤ e * (2 ^ (e - 1) * 2 ^ ((e - 1) * i)) := Nat.mul_le_mul_left e hme
          _ = e * 2 ^ (e - 1) * 2 ^ ((e - 1) * i) := (Nat.mul_assoc _ _ _).symm
      exact Nat.le_trans hsub_le (Nat.le_trans (countPred_interval_le (m ^ e) ((m + 1) ^ e) _) hdiff_le)
  -- Now lift shell-by-shell to `HasLogDensityZero R`!
  intro M hM
  let C := e * e * 2 ^ (e - 1)
  have hCpos : C ≥ 1 := by
    dsimp only [C]
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.two_pow_pos (e - 1))
  obtain ⟨K0, hK0⟩ := hQ (C * M) (Nat.mul_pos hCpos hM)
  refine ⟨max 1 (e * K0), fun J hJ => ?_⟩
  have hJ1 : 1 ≤ J := Nat.le_trans (Nat.le_max_left _ _) hJ
  have hJeK0 : e * K0 ≤ J := Nat.le_trans (Nat.le_max_right _ _) hJ
  let K := (J + e - 1) / e
  have hK_ge : K0 ≤ K := by
    dsimp only [K]
    have hmul : e * K0 ≤ J + e - 1 := by omega
    have hdiv := Nat.div_le_div_right (c := e) hmul
    rwa [Nat.mul_div_cancel_left K0 (by omega : 0 < e)] at hdiv
  have hK_le : K ≤ J := by
    dsimp only [K]
    have hmul : J + e - 1 ≤ e * J := by
      have h1 : 1 * (e - 1) ≤ J * (e - 1) := Nat.mul_le_mul_right (e - 1) hJ1
      have h2 : J + J * (e - 1) = e * J := by
        rw [Nat.mul_comm J (e - 1)]
        have : e = 1 + (e - 1) := by omega
        calc
          J + (e - 1) * J = 1 * J + (e - 1) * J := by rw [Nat.one_mul]
          _ = (1 + (e - 1)) * J := (Nat.add_mul 1 (e - 1) J).symm
          _ = e * J := by rw [← this]
      omega
    have hdiv := Nat.div_le_div_right (c := e) hmul
    rwa [Nat.mul_div_cancel_left J (by omega : 0 < e)] at hdiv
  have hJ_le_eK : J ≤ e * K := by
    dsimp only [K]
    have hdm := Nat.div_add_mod (J + e - 1) e
    have hmod := Nat.mod_lt (J + e - 1) (by omega : 0 < e)
    omega
  -- Bound `logNum R J ≤ C * 2^(J - K) * logNum Q K`!
  have hterm : ∀ j, j < J →
      shellCount R j * 2 ^ (J - j) ≤
        e * 2 ^ (e - 1) * 2 ^ (J - K) * (shellCount Q (j / e) * 2 ^ (K - j / e)) := by
    intro j hj
    let i := j / e
    let r := j % e
    have hjeq : j = e * i + r := (Nat.div_add_mod j e).symm
    have hr : r < e := Nat.mod_lt j (by omega : 0 < e)
    have hi_lt : i < K := by
      dsimp only [i]
      have hlt : j < e * K := by omega
      exact Nat.div_lt_of_lt_mul hlt
    have hsc := hshell_root i r hr
    rw [← hjeq] at hsc
    have hexp_le : (e - 1) * i + (J - j) ≤ (J - K) + (K - i) := by
      have hei : i + (e - 1) * i = e * i := by
        have he1 : e = 1 + (e - 1) := by omega
        calc
          i + (e - 1) * i = 1 * i + (e - 1) * i := by rw [Nat.one_mul]
          _ = (1 + (e - 1)) * i := (Nat.add_mul 1 (e - 1) i).symm
          _ = e * i := by rw [← he1]
      omega
    have hpow_le : 2 ^ ((e - 1) * i) * 2 ^ (J - j) ≤ 2 ^ (J - K) * 2 ^ (K - i) := by
      rw [← Nat.pow_add, ← Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide : 0 < 2) hexp_le
    calc
      shellCount R j * 2 ^ (J - j)
          ≤ (e * 2 ^ (e - 1) * 2 ^ ((e - 1) * i) * shellCount Q i) * 2 ^ (J - j) :=
            Nat.mul_le_mul_right _ hsc
      _ = e * 2 ^ (e - 1) * shellCount Q i * (2 ^ ((e - 1) * i) * 2 ^ (J - j)) := by
            rw [Nat.mul_assoc (e * 2 ^ (e - 1)) (2 ^ ((e - 1) * i)) (shellCount Q i),
                Nat.mul_comm (2 ^ ((e - 1) * i)) (shellCount Q i),
                ← Nat.mul_assoc (e * 2 ^ (e - 1)) (shellCount Q i),
                Nat.mul_assoc (e * 2 ^ (e - 1) * shellCount Q i)]
      _ ≤ e * 2 ^ (e - 1) * shellCount Q i * (2 ^ (J - K) * 2 ^ (K - i)) :=
            Nat.mul_le_mul_left _ hpow_le
      _ = e * 2 ^ (e - 1) * 2 ^ (J - K) * (shellCount Q i * 2 ^ (K - i)) := by
            rw [← Nat.mul_assoc (e * 2 ^ (e - 1) * shellCount Q i),
                Nat.mul_assoc (e * 2 ^ (e - 1)) (shellCount Q i) (2 ^ (J - K)),
                Nat.mul_comm (shellCount Q i) (2 ^ (J - K)),
                ← Nat.mul_assoc (e * 2 ^ (e - 1)) (2 ^ (J - K)),
                Nat.mul_assoc (e * 2 ^ (e - 1) * 2 ^ (J - K))]
  -- Sum `f (j / e)` over `j < J ≤ e * K` bounded by `e * sumRange K f`!
  have hsum_div : ∀ (g : Nat → Nat),
      sumRange J (fun j => g (j / e)) ≤ e * sumRange K g := by
    intro g
    have hle1 : sumRange J (fun j => g (j / e)) ≤ sumRange (e * K) (fun j => g (j / e)) := by
      have hdiff : J + (e * K - J) = e * K := by omega
      rw [← hdiff, sumRange_add_split_ld]
      exact Nat.le_add_right _ _
    have heq2 : ∀ m, sumRange (e * m) (fun j => g (j / e)) = e * sumRange m g := by
      intro m
      induction m with
      | zero => simp [sumRange]
      | succ m ihm =>
        have hm1 : e * (m + 1) = e * m + e := by rw [Nat.mul_add, Nat.mul_one]
        rw [hm1, sumRange_add_split_ld, ihm]
        have hblock : sumRange e (fun r => g ((e * m + r) / e)) = e * g m := by
          have hcongr : sumRange e (fun r => g ((e * m + r) / e)) = sumRange e (fun _ => g m) := by
            apply sumRange_congr_ld
            intro r hr
            congr 1
            have hdiv : (e * m + r) / e = m + r / e := by
              rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_right _ _ (by omega : 0 < e), Nat.add_comm]
            rw [hdiv, Nat.div_eq_of_lt hr, Nat.add_zero]
          rw [hcongr, sumRange_const_ld]
        rw [hblock]
        simp only [sumRange, Nat.mul_add]
    exact Nat.le_trans hle1 (by rw [heq2 K]; exact Nat.le_refl _)
  have hlogR_le : logNum R J ≤ C * 2 ^ (J - K) * logNum Q K := by
    let g : Nat → Nat := fun i => e * 2 ^ (e - 1) * 2 ^ (J - K) * (shellCount Q i * 2 ^ (K - i))
    have h1 : logNum R J ≤ sumRange J (fun j => g (j / e)) := by
      unfold logNum
      exact sumRange_le_ld J _ _ (fun j hj => hterm j hj)
    have h2 : sumRange J (fun j => g (j / e)) ≤ e * sumRange K g := hsum_div g
    have h3 : e * sumRange K g = C * 2 ^ (J - K) * logNum Q K := by
      dsimp only [g, C]
      unfold logNum
      rw [sumRange_mul_left_ld, ← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.mul_assoc]
    exact Nat.le_trans (Nat.le_trans h1 h2) (by rw [h3]; exact Nat.le_refl _)
  have hQbound := hK0 K hK_ge
  have hpowJK : 2 ^ (J - K) * 2 ^ K = 2 ^ J := by
    rw [← Nat.pow_add]; congr 1; omega
  calc
    M * logNum R J ≤ M * (C * 2 ^ (J - K) * logNum Q K) := Nat.mul_le_mul_left M hlogR_le
    _ = 2 ^ (J - K) * ((C * M) * logNum Q K) := by
          rw [Nat.mul_assoc C (2 ^ (J - K)), ← Nat.mul_assoc M C, Nat.mul_comm M C,
              ← Nat.mul_assoc (C * M) (2 ^ (J - K)), Nat.mul_comm (C * M) (2 ^ (J - K)),
              Nat.mul_assoc (2 ^ (J - K))]
    _ ≤ 2 ^ (J - K) * (K * 2 ^ K) := Nat.mul_le_mul_left _ hQbound
    _ = K * (2 ^ (J - K) * 2 ^ K) := by
          rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ (J - K)) K, Nat.mul_assoc]
    _ = K * 2 ^ J := by rw [hpowJK]
    _ ≤ J * 2 ^ J := Nat.mul_le_mul_right _ hK_le

/--
**Unconditional One-Step Collatz Preimage Invariance (`T⁻¹`)**:
For EVERY predicate `P : Nat → Prop`, `HasLogDensityZero P → HasLogDensityZero (fun n => P (T n))`.
-/
theorem logDensityZero_T_preimage {P : Nat → Prop} (hP : HasLogDensityZero P) :
    HasLogDensityZero (fun n => P (T n)) := by
  let Peven : Nat → Prop := fun n => n % 2 = 0 ∧ P (T n)
  let Podd1 : Nat → Prop := fun n => n % 2 = 1 ∧ P (T n) ∧ ∃ j, 2 ^ j ≤ n ∧ n < 2 ^ (j + 1) ∧ T n < 2 ^ (j + 1)
  let Podd2 : Nat → Prop := fun n => n % 2 = 1 ∧ P (T n) ∧ ∃ j, 2 ^ j ≤ n ∧ n < 2 ^ (j + 1) ∧ 2 ^ (j + 1) ≤ T n
  have hEven : HasLogDensityZero Peven := by
    apply logDensityZero_of_shell_shift_down 1 1 (by decide) _ hP
    intro j
    rw [Nat.one_mul]
    unfold shellCount
    apply countPred_inj_le (2 ^ (j + 1 + 1) - 1) (2 ^ (j + 1) - 1) T
    · intro n _ hnle ⟨hge, heven, hPT⟩
      have hTeq : T n = n / 2 := by unfold T; simp [heven]
      rw [hTeq]
      have hpow1 : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ, Nat.mul_comm]
      have hpow2 : 2 ^ (j + 1 + 1) = 2 * 2 ^ (j + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      have hpos := Nat.two_pow_pos j
      exact ⟨by omega, by omega, by omega, by rw [← hTeq]; exact hPT⟩
    · intro x y _ _ _ _ ⟨_, hxe, _⟩ ⟨_, hye, _⟩ hTeq
      unfold T at hTeq
      simp only [hxe, hye, ↓reduceIte] at hTeq
      omega
  have hOdd1 : HasLogDensityZero Podd1 := by
    apply logDensityZero_of_shell_shift_up 1 0 (by decide) _ hP
    intro j
    rw [Nat.one_mul, Nat.add_zero]
    unfold shellCount
    apply countPred_inj_le (2 ^ (j + 1) - 1) (2 ^ (j + 1) - 1) T
    · intro n _ hnle ⟨hge, hodd, hPT, j', hj'1, hj'2, hTlt⟩
      have hjeq : j' = j := by
        by_cases hlt : j' < j
        · have : 2 ^ (j' + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
          omega
        · by_cases hgt : j < j'
          · have : 2 ^ (j + 1) ≤ 2 ^ j' := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
            have := Nat.two_pow_pos (j + 1); omega
          · omega
      subst j'
      have hTeq : T n = (3 * n + 1) / 2 := by
        unfold T
        have hne : n % 2 ≠ 0 := by omega
        simp [hne]
      have hTge : 2 ^ j ≤ T n := by rw [hTeq]; omega
      have hpos : 1 ≤ T n := by have := Nat.two_pow_pos j; omega
      exact ⟨hpos, by omega, hTge, hPT⟩
    · intro x y _ _ _ _ ⟨_, hxo, _⟩ ⟨_, hyo, _⟩ hTeq
      unfold T at hTeq
      have hne1 : x % 2 ≠ 0 := by omega
      have hne2 : y % 2 ≠ 0 := by omega
      simp only [hne1, hne2, ↓reduceIte] at hTeq
      omega
  have hOdd2 : HasLogDensityZero Podd2 := by
    apply logDensityZero_of_shell_shift_up 1 1 (by decide) _ hP
    intro j
    rw [Nat.one_mul]
    unfold shellCount
    apply countPred_inj_le (2 ^ (j + 1) - 1) (2 ^ (j + 1 + 1) - 1) T
    · intro n _ hnle ⟨hge, hodd, hPT, j', hj'1, hj'2, hTge⟩
      have hjeq : j' = j := by
        by_cases hlt : j' < j
        · have : 2 ^ (j' + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
          omega
        · by_cases hgt : j < j'
          · have : 2 ^ (j + 1) ≤ 2 ^ j' := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
            have := Nat.two_pow_pos (j + 1); omega
          · omega
      subst j'
      have hTeq : T n = (3 * n + 1) / 2 := by
        unfold T
        have hne : n % 2 ≠ 0 := by omega
        simp [hne]
      have hTlt : T n < 2 ^ (j + 1 + 1) := by
        rw [hTeq]
        have hpow : 2 ^ (j + 1 + 1) = 2 * 2 ^ (j + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
        omega
      have hpos : 1 ≤ T n := by have := Nat.two_pow_pos (j + 1); omega
      exact ⟨hpos, by omega, hTge, hPT⟩
    · intro x y _ _ _ _ ⟨_, hxo, _⟩ ⟨_, hyo, _⟩ hTeq
      unfold T at hTeq
      have hne1 : x % 2 ≠ 0 := by omega
      have hne2 : y % 2 ≠ 0 := by omega
      simp only [hne1, hne2, ↓reduceIte] at hTeq
      omega
  apply logDensityZero_mono (Q := fun n => Peven n ∨ (Podd1 n ∨ Podd2 n)) _
    (logDensityZero_union hEven (logDensityZero_union hOdd1 hOdd2))
  intro n hn hPT
  by_cases heven : n % 2 = 0
  · exact Or.inl ⟨heven, hPT⟩
  · have hodd : n % 2 = 1 := by omega
    obtain ⟨j, hj1, hj2⟩ := exists_pow2_sandwich hn
    by_cases hsplit : T n < 2 ^ (j + 1)
    · exact Or.inr (Or.inl ⟨hodd, hPT, j, hj1, hj2, hsplit⟩)
    · exact Or.inr (Or.inr ⟨hodd, hPT, j, hj1, hj2, by omega⟩)

/--
**Unconditional `k`-Step Collatz Preimage Invariance (`(T^[k])⁻¹`)**:
For EVERY fixed step count `k : Nat` and EVERY predicate `P`,
`HasLogDensityZero P → HasLogDensityZero (fun n => P (iter T k n))`.
-/
theorem logDensityZero_iter_T_preimage (k : Nat) {P : Nat → Prop} (hP : HasLogDensityZero P) :
    HasLogDensityZero (fun n => P (iter T k n)) := by
  induction k generalizing P with
  | zero => exact hP
  | succ k ih =>
    have hstep : ∀ n, iter T (k + 1) n = iter T k (T n) := fun n => by
      simp [iter]
    have hpre := logDensityZero_T_preimage (ih hP)
    apply logDensityZero_mono _ hpre
    intro n _ h
    rwa [← hstep n]

private theorem iter_succ_outer (f : Nat → Nat) (k n : Nat) :
    iter f (k + 1) n = f (iter f k n) := by
  have h := iter_add f k 1 n
  exact h

/-! ### Part 4: Deterministic Korec First-Hit Contraction & Tao Iterative Scale-Collapse -/

/-- Bounded upward search for the first `k` in `[start, start + fuel)` satisfying `pred k`. -/
def firstHitUp (pred : Nat → Bool) : Nat → Nat → Option Nat
  | _, 0 => none
  | k, fuel + 1 => if pred k then some k else firstHitUp pred (k + 1) fuel

private theorem firstHitUp_some_spec (pred : Nat → Bool) (start fuel k : Nat)
    (h : firstHitUp pred start fuel = some k) :
    start ≤ k ∧ k < start + fuel ∧ pred k = true ∧ ∀ j, start ≤ j → j < k → pred j = false := by
  induction fuel generalizing start with
  | zero => simp [firstHitUp] at h
  | succ fuel ih =>
    simp only [firstHitUp] at h
    by_cases hp : pred start = true
    · simp only [hp, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨Nat.le_refl _, by omega, hp, fun j hj1 hj2 => by omega⟩
    · have hpf : pred start = false := by
        cases hb : pred start
        · rfl
        · exact False.elim (hp hb)
      simp only [hpf, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨h1, h2, h3, h4⟩ := ih (start + 1) h
      refine ⟨by omega, by omega, h3, ?_⟩
      intro j hj1 hj2
      by_cases hj0 : j = start
      · subst hj0; exact hpf
      · exact h4 j (by omega) hj2

private theorem firstHitUp_exists_some (pred : Nat → Bool) (start fuel : Nat)
    (hex : ∃ k, start ≤ k ∧ k < start + fuel ∧ pred k = true) :
    ∃ k, firstHitUp pred start fuel = some k := by
  induction fuel generalizing start with
  | zero =>
    obtain ⟨k, h1, h2, _⟩ := hex; omega
  | succ fuel ih =>
    simp only [firstHitUp]
    by_cases hp : pred start = true
    · exact ⟨start, by simp [hp]⟩
    · have hpf : pred start = false := by
        cases hb : pred start
        · rfl
        · exact False.elim (hp hb)
      simp only [hpf, Bool.false_eq_true, ↓reduceIte]
      apply ih (start + 1)
      obtain ⟨k, h1, h2, h3⟩ := hex
      have hne : k ≠ start := fun heq => by subst heq; exact hp h3
      exact ⟨k, by omega, by omega, h3⟩

/-- Computable first Korec contraction time `k ≤ log₂ n` where `(T^[k] n)^q < n^p` (`0` if none). -/
def korecHit (p q n : Nat) : Nat :=
  match firstHitUp (fun k => decide (2 ^ k ≤ n ∧ (iter T k n) ^ q < n ^ p)) 0 (n + 1) with
  | some k => k
  | none => 0

/-- Deterministic first-hit Korec contraction map `n ↦ T^[korecHit p q n] n`. -/
def korecStep (p q n : Nat) : Nat :=
  iter T (korecHit p q n) n

/-- Every output of `korecStep p q n` lies on the forward Collatz orbit of `n`. -/
theorem korecStep_in_orbit (p q n : Nat) :
    korecStep p q n = iter T (korecHit p q n) n := rfl

private theorem two_mul_T_ge (x : Nat) : x ≤ 2 * T x := by
  unfold T
  by_cases h : x % 2 = 0
  · simp [h]; omega
  · simp [h]; omega

/--
**Unconditional Two-Sided Scale Sandwich for `korecStep`**:
Whenever `p < q`, `n ≥ 2`, and `n` is Korec-good (`∃ k, 2^k ≤ n ∧ (T^[k] n)^q < n^p`),
the deterministic first-hit landing point `m = korecStep p q n` satisfies BOTH:
- `2 ^ (korecHit p q n) ≤ n`,
- `m ^ q < n ^ p` (strict contraction below `n^(p/q)`), AND
- `n ^ p ≤ (2 * m) ^ q` (no runaway drop: `m` lands in `[½ n^(p/q), n^(p/q))`)!
-/
theorem korecStep_bounds {p q n : Nat} (hpq : p < q) (hn : n ≥ 2)
    (hgood : ∃ k, 2 ^ k ≤ n ∧ (iter T k n) ^ q < n ^ p) :
    2 ^ korecHit p q n ≤ n ∧
    (korecStep p q n) ^ q < n ^ p ∧
    n ^ p ≤ (2 * korecStep p q n) ^ q := by
  let pred : Nat → Bool := fun k => decide (2 ^ k ≤ n ∧ (iter T k n) ^ q < n ^ p)
  have hex : ∃ k, 0 ≤ k ∧ k < 0 + (n + 1) ∧ pred k = true := by
    obtain ⟨k, hk1, hk2⟩ := hgood
    have hkle : k ≤ n := Nat.le_trans (le_two_pow_self k) hk1
    refine ⟨k, Nat.zero_le k, by omega, ?_⟩
    dsimp only [pred]
    exact decide_eq_true ⟨hk1, hk2⟩
  obtain ⟨k0, hk0⟩ := firstHitUp_exists_some pred 0 (n + 1) hex
  have ⟨_, _, hpred_true, hmin⟩ := firstHitUp_some_spec pred 0 (n + 1) k0 hk0
  have hhit_eq : korecHit p q n = k0 := by
    unfold korecHit; dsimp only [pred] at hk0; rw [hk0]
  have hstep_eq : korecStep p q n = iter T k0 n := by unfold korecStep; rw [hhit_eq]
  dsimp only [pred] at hpred_true
  have ⟨hk0_pow, hk0_lt⟩ := of_decide_eq_true hpred_true
  rw [hhit_eq, hstep_eq]
  refine ⟨hk0_pow, hk0_lt, ?_⟩
  -- `k0 ≥ 1` because `p < q` and `n ≥ 2` imply `n^p ≤ n^q`.
  have hk0_pos : k0 ≥ 1 := by
    by_cases h0 : k0 = 0
    · subst h0
      simp only [iter] at hk0_lt
      have hle : n ^ p ≤ n ^ q := Nat.pow_le_pow_right (by omega : 0 < n) (by omega)
      omega
    · omega
  have hprev_false := hmin (k0 - 1) (Nat.zero_le _) (by omega)
  dsimp only [pred] at hprev_false
  have hprev_pow : 2 ^ (k0 - 1) ≤ n :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)) hk0_pow
  have hprev_ge : n ^ p ≤ (iter T (k0 - 1) n) ^ q := by
    by_cases hlt : (iter T (k0 - 1) n) ^ q < n ^ p
    · have htrue : decide (2 ^ (k0 - 1) ≤ n ∧ (iter T (k0 - 1) n) ^ q < n ^ p) = true :=
        decide_eq_true ⟨hprev_pow, hlt⟩
      rw [htrue] at hprev_false
      cases hprev_false
    · omega
  have hstep_prev : iter T k0 n = T (iter T (k0 - 1) n) := by
    have hk : k0 = (k0 - 1) + 1 := by omega
    calc
      iter T k0 n = iter T ((k0 - 1) + 1) n := by rw [← hk]
      _ = T (iter T (k0 - 1) n) := iter_succ_outer T (k0 - 1) n
  have h2ge : iter T (k0 - 1) n ≤ 2 * iter T k0 n := by
    rw [hstep_prev]; exact two_mul_T_ge _
  exact Nat.le_trans hprev_ge (Nat.pow_le_pow_left h2ge q)

/--
**Logarithmic-Scale Pushforward of the Deterministic Korec Contraction Map (`KorecLogPushforward p q`)**:
The single open analytic transport hypothesis isolated by Terence Tao's logarithmic-density
program (extending our unconditional `logDensityZero_iter_T_preimage` from fixed `k` to
the deterministic stopping time `korecHit p q n ≤ log₂ n`):
pulling back any logarithmic-density-zero set `Q` along `korecStep p q` preserves
logarithmic density zero.
-/
def KorecLogPushforward (p q : Nat) : Prop :=
  ∀ Q : Nat → Prop, HasLogDensityZero Q →
    HasLogDensityZero (fun n => Q (korecStep p q n))

/-- Every iterate of `korecStep p q` stays on the forward Collatz orbit of `n`. -/
theorem iter_korecStep_in_orbit (p q t n : Nat) :
    ∃ k, iter (korecStep p q) t n = iter T k n := by
  induction t with
  | zero => exact ⟨0, rfl⟩
  | succ t ih =>
    obtain ⟨k1, hk1⟩ := ih
    rw [iter_succ_outer, hk1]
    unfold korecStep
    refine ⟨k1 + korecHit p q (iter T k1 n), ?_⟩
    exact (iter_add T k1 (korecHit p q (iter T k1 n)) n).symm

/-- Iterating `KorecLogPushforward p q` preserves `HasLogDensityZero` for any fixed depth `t`. -/
theorem iter_korecStep_log_pullback {p q : Nat} (hpush : KorecLogPushforward p q) (t : Nat)
    {Q : Nat → Prop} (hQ : HasLogDensityZero Q) :
    HasLogDensityZero (fun n => Q (iter (korecStep p q) t n)) := by
  induction t generalizing Q with
  | zero => exact hQ
  | succ t ih =>
    have hstep : ∀ n, iter (korecStep p q) (t + 1) n = iter (korecStep p q) t (korecStep p q n) := by
      intro n; simp [iter]
    have hpre := hpush _ (ih hQ)
    apply logDensityZero_mono _ hpre
    intro n _ h
    rwa [← hstep n]

private theorem pow_lt_pow_left_ld {a b e : Nat} (h : a < b) (he : e ≥ 1) : a ^ e < b ^ e := by
  induction e with
  | zero => omega
  | succ e ih =>
    cases e with
    | zero => simpa using h
    | succ e' =>
      have hprev := ih (by omega)
      rw [Nat.pow_succ a (e' + 1), Nat.pow_succ b (e' + 1)]
      by_cases ha0 : a = 0
      · subst ha0
        rw [Nat.mul_zero]
        exact Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
      · have h1 : a ^ (e' + 1) * a < b ^ (e' + 1) * a :=
          Nat.mul_lt_mul_of_pos_right hprev (by omega)
        have h2 : b ^ (e' + 1) * a < b ^ (e' + 1) * b :=
          Nat.mul_lt_mul_of_pos_left h (Nat.pow_pos (by omega))
        omega

private theorem iter_T_pos_ld (k n : Nat) (hn : n ≥ 1) : iter T k n ≥ 1 := by
  induction k with
  | zero => exact hn
  | succ k ih =>
    rw [iter_succ_outer]
    have := two_mul_T_ge (iter T k n)
    omega


/--
**Uniform Finite-Threshold Orbit-Minimum Tail Bound (`UniformBoundedOrbitMinTail`)**:
For every tolerance `1/M`, there exists a finite threshold `B` such that the set of integers
whose Collatz orbit stays `≥ B` forever has upper logarithmic density `≤ 1/M`.
-/
def UniformBoundedOrbitMinTail : Prop :=
  ∀ M ≥ 1, ∃ B, ∃ J0, ∀ J ≥ J0,
    M * logNum (fun n => ∀ k, B ≤ iter T k n) J ≤ J * 2 ^ J

/--
**Headline Diagonalization Theorem (`tao_arbitrary_growth_iff_uniform_tail`)**:
Tao's "almost all orbits attain almost bounded values" property
(`∀ f → ∞, min_k T^k(n) < f(n)` on a set of logarithmic density `1`) is **logically equivalent**
to the uniform finite-threshold tail condition `UniformBoundedOrbitMinTail`!
-/
theorem tao_arbitrary_growth_iff_uniform_tail :
    (∀ f : Nat → Nat, (∀ B, ∃ N0, ∀ n ≥ N0, B ≤ f n) →
      HasLogDensityZero (fun n => ∀ k, f n ≤ iter T k n)) ↔
    UniformBoundedOrbitMinTail := by
  constructor
  · -- `→`: Contrapositive diagonalization constructing an explicit unbounded `f`!
    intro hAll
    apply Classical.byContradiction
    intro hnot
    unfold UniformBoundedOrbitMinTail at hnot
    have hexM : ∃ M, M ≥ 1 ∧ ∀ B J0, ∃ J, J ≥ J0 ∧
        J * 2 ^ J < M * logNum (fun n => ∀ k, B ≤ iter T k n) J :=
      Classical.byContradiction fun hnoM => hnot fun M hM =>
        Classical.byContradiction fun hnoB => hnoM ⟨M, hM, fun B J0 =>
          Classical.byContradiction fun hnoJ => hnoB ⟨B, J0, fun J hJ =>
            Classical.byContradiction fun hgt => hnoJ ⟨J, hJ, by omega⟩⟩⟩
    obtain ⟨M, hM, hbad⟩ := hexM
    -- Build strictly increasing sequence `seq : Nat → Nat` where `seq (m+1)` witnesses failure at `B = m+1`.
    let seq : Nat → Nat :=
      Nat.rec 1 (fun m prev => Classical.choose (hbad (m + 1) (prev + 1)))
    have hseq_step : ∀ m, seq (m + 1) ≥ seq m + 1 ∧
        seq (m + 1) * 2 ^ seq (m + 1) < M * logNum (fun n => ∀ k, m + 1 ≤ iter T k n) (seq (m + 1)) := by
      intro m
      exact Classical.choose_spec (hbad (m + 1) (seq m + 1))
    have hseq_mono : ∀ a b, a ≤ b → seq a ≤ seq b := by
      intro a b hab
      obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
      induction d with
      | zero => exact Nat.le_refl _
      | succ d ih =>
        have h1 : a + (d + 1) = (a + d) + 1 := by omega
        rw [h1]
        have hst := (hseq_step (a + d)).1
        omega
    have hseq_ge : ∀ m, m + 1 ≤ seq m := by
      intro m
      induction m with
      | zero => exact Nat.le_refl 1
      | succ m ih =>
        have hst := (hseq_step m).1
        omega
    -- Construct unbounded `f n = #{k < n : 2 ^ seq k ≤ n}`!
    let f : Nat → Nat := fun n => sumRange n (fun k => if 2 ^ seq k ≤ n then 1 else 0)
    have hf_unb : ∀ B, ∃ N0, ∀ n ≥ N0, B ≤ f n := by
      intro B
      refine ⟨2 ^ seq B, fun n hn => ?_⟩
      have hB_le_n : B ≤ n := by
        have h1 : B ≤ seq B := by have := hseq_ge B; omega
        have h2 : seq B ≤ 2 ^ seq B := le_two_pow_self (seq B)
        omega
      have hsplit : n = B + (n - B) := by omega
      dsimp only [f]
      rw [hsplit, sumRange_add_split_ld]
      have hfirst : sumRange B (fun k => if 2 ^ seq k ≤ B + (n - B) then 1 else 0) = B := by
        have hcongr : sumRange B (fun k => if 2 ^ seq k ≤ B + (n - B) then 1 else 0) =
            sumRange B (fun _ => 1) := by
          apply sumRange_congr_ld
          intro k hk
          have hle : 2 ^ seq k ≤ B + (n - B) := by
            have h1 : seq k ≤ seq B := hseq_mono k B (by omega)
            have h2 : 2 ^ seq k ≤ 2 ^ seq B := Nat.pow_le_pow_right (by decide : 0 < 2) h1
            omega
          simp [hle]
        rw [hcongr, sumRange_const_ld, Nat.mul_one]
      omega
    have hf_le : ∀ m n, n < 2 ^ seq (m + 1) → f n ≤ m + 1 := by
      intro m n hlt
      dsimp only [f]
      by_cases hnm : n ≤ m + 1
      · calc
          sumRange n (fun k => if 2 ^ seq k ≤ n then 1 else 0)
              ≤ sumRange n (fun _ => 1) := by
                apply sumRange_le_ld; intro k _; by_cases h : 2 ^ seq k ≤ n <;> simp [h]
          _ = n := by rw [sumRange_const_ld, Nat.mul_one]
          _ ≤ m + 1 := hnm
      · have hsplit : n = (m + 1) + (n - (m + 1)) := by omega
        rw [hsplit, sumRange_add_split_ld]
        have hfirst : sumRange (m + 1) (fun k => if 2 ^ seq k ≤ m + 1 + (n - (m + 1)) then 1 else 0) ≤ m + 1 := by
          calc
            sumRange (m + 1) (fun k => if 2 ^ seq k ≤ m + 1 + (n - (m + 1)) then 1 else 0)
                ≤ sumRange (m + 1) (fun _ => 1) := by
                  apply sumRange_le_ld; intro k _; by_cases h : 2 ^ seq k ≤ m + 1 + (n - (m + 1)) <;> simp [h]
            _ = m + 1 := by rw [sumRange_const_ld, Nat.mul_one]
        have htail : sumRange (n - (m + 1)) (fun j => if 2 ^ seq (m + 1 + j) ≤ m + 1 + (n - (m + 1)) then 1 else 0) = 0 := by
          have h0 : ∀ r, sumRange r (fun j => if 2 ^ seq (m + 1 + j) ≤ m + 1 + (n - (m + 1)) then 1 else 0) = 0 := by
            intro r
            induction r with
            | zero => rfl
            | succ r ihr =>
              simp only [sumRange, ihr, Nat.zero_add]
              have hgt : ¬ (2 ^ seq (m + 1 + r) ≤ m + 1 + (n - (m + 1))) := by
                have h1 : seq (m + 1) ≤ seq (m + 1 + r) := hseq_mono (m + 1) (m + 1 + r) (by omega)
                have h2 : 2 ^ seq (m + 1) ≤ 2 ^ seq (m + 1 + r) := Nat.pow_le_pow_right (by decide : 0 < 2) h1
                omega
              simp [hgt]
          exact h0 _
        omega
    obtain ⟨J0, hJ0⟩ := hAll f hf_unb M hM
    let J := seq (J0 + 1)
    have hJge : J ≥ J0 := by have := hseq_ge (J0 + 1); omega
    have hlog_le : logNum (fun n => ∀ k, J0 + 1 ≤ iter T k n) J ≤
        logNum (fun n => ∀ k, f n ≤ iter T k n) J := by
      unfold logNum
      apply sumRange_le_ld
      intro j hj
      apply Nat.mul_le_mul_right
      apply shellCount_mono_pred
      intro n _ hlt hge k
      have hn_lt : n < 2 ^ seq (J0 + 1) := by
        have h1 : 2 ^ (j + 1) ≤ 2 ^ J := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        dsimp only [J] at h1
        omega
      have hf_n := hf_le J0 n hn_lt
      have hk := hge k
      omega
    have hupper := hJ0 J hJge
    have hlower := (hseq_step J0).2
    have hmul := Nat.mul_le_mul_left M hlog_le
    dsimp only [J] at hupper hmul
    omega
  · -- `←`: Uniform tail immediately yields `HasLogDensityZero` for every unbounded `f`!
    intro hunif f hf_unb M hM
    obtain ⟨B, J1, hJ1⟩ := hunif (2 * M) (by omega)
    obtain ⟨N0, hN0⟩ := hf_unb B
    have hfin : HasLogDensityZero (fun n => n ≤ N0) := logDensityZero_of_bounded N0 (fun _ h => h)
    obtain ⟨J2, hJ2⟩ := hfin (2 * M) (by omega)
    refine ⟨max J1 J2, fun J hJ => ?_⟩
    have h1 := hJ1 J (Nat.le_trans (Nat.le_max_left J1 J2) hJ)
    have h2 := hJ2 J (Nat.le_trans (Nat.le_max_right J1 J2) hJ)
    have hmono : logNum (fun n => ∀ k, f n ≤ iter T k n) J ≤
        logNum (fun n => n ≤ N0 ∨ ∀ k, B ≤ iter T k n) J := by
      apply logNum_mono_pred
      intro n _ hge
      by_cases hn : n ≤ N0
      · exact Or.inl hn
      · right
        intro k
        have hfn := hN0 n (by omega)
        have hk := hge k
        omega
    have hu := Nat.le_trans hmono (logNum_union (fun n => n ≤ N0) (fun n => ∀ k, B ≤ iter T k n) J)
    have hmul := Nat.mul_le_mul_left (2 * M) hu
    rw [Nat.mul_add] at hmul
    have htot : 2 * (M * logNum (fun n => ∀ k, f n ≤ iter T k n) J) ≤ 2 * (J * 2 ^ J) := by
      rw [← Nat.mul_assoc]; omega
    exact Nat.le_of_mul_le_mul_left htot (by decide : 0 < 2)

end CollatzMoonshot
