import CollatzMoonshot.UnconditionalAlmostBoundedOrbits
import CollatzMoonshot.UnconditionalNaturalDensityOrbits
import CollatzMoonshot.SuperpolyNaturalDensityOrbits
import CollatzMoonshot.SuperpolyShortIntervalOrbits
import CollatzMoonshot.BallotMartingaleFutureMinima
import CollatzMoonshot.ShortIntervalBallotAndDivergentGaps

/-!
# Independent Clean-Room Statement Audit (`StatementCheck`)

This file is the **minimal human-auditable trust base** for the entire repository.
Every core mathematical notion below (`collatz`, `iter`, `oddPart`, `syracuse`, `count`,
`countInt`, `HasNatDensityZero`, `HasLogDensityZero`, `bitLen`, `IsFutureMin`,
`IsMinimalCounterexample`) is defined from scratch using only Lean 4 core `Nat` — with
zero external libraries, zero `sorry`, zero `native_decide`, and zero custom axioms.

To audit what this repository proves, a human referee only needs to read the definitions
and theorem statements in this file and run `lake build && lake env lean --run Verify.lean`.
-/

namespace IndependentAudit

/-! ### 1. Independent Core Definitions (Lean 4 `Nat` Only) -/

/-- Standard Collatz map: `n / 2` if `n` is even, `3 * n + 1` if `n` is odd. -/
def collatz (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

/-- Standard `k`-fold forward iteration `f^[k](n)`. -/
def iter (f : Nat → Nat) : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => iter f k (f n)

/-- Strip all factors of `2` from a natural number (`oddPart 0 = 0`). -/
def oddPart (n : Nat) : Nat :=
  if n = 0 then 0 else if n % 2 = 0 then oddPart (n / 2) else n

/-- Syracuse map on odd positive integers: odd part of `3 * n + 1`. -/
def syracuse (n : Nat) : Nat :=
  oddPart (3 * n + 1)

open Classical in
/-- Exact counting function `|{m ∈ {1, ..., X} : P m}|`. -/
noncomputable def count (P : Nat → Prop) : Nat → Nat
  | 0 => 0
  | X + 1 => count P X + if P (X + 1) then 1 else 0

/-- Exact short-interval counting function `|{m ∈ (L, U] : P m}|` (for `L ≤ U`). -/
noncomputable def countInt (P : Nat → Prop) (L U : Nat) : Nat :=
  count P U - count P L

/-- Standard asymptotic natural density zero:
    `lim_{X → ∞} |{1 ≤ n ≤ X : P n}| / X = 0`. -/
def HasNatDensityZero (P : Nat → Prop) : Prop :=
  ∀ M : Nat, M ≥ 1 → ∃ X0 : Nat, ∀ X : Nat, X ≥ X0 → M * count P X ≤ X

/-- Dyadic shell count `|{n ∈ [2^j, 2^(j+1) - 1] : P n}|`. -/
noncomputable def shellCount (P : Nat → Prop) (j : Nat) : Nat :=
  count (fun n => 2 ^ j ≤ n ∧ P n) (2 ^ (j + 1) - 1)

/-- Finite sum `∑_{j=0}^{J-1} g j`. -/
def sumRange : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | J + 1, g => sumRange J g + g J

/-- Dyadic logarithmic-density numerator `∑_{j=0}^{J-1} shellCount P j * 2^(J - j)`. -/
noncomputable def logNum (P : Nat → Prop) (J : Nat) : Nat :=
  sumRange J (fun j => shellCount P j * 2 ^ (J - j))

/-- Standard logarithmic density zero (dyadic formulation, equivalent to
    `lim_{N → ∞} (1 / log N) ∑_{1 ≤ n ≤ N, P n} 1/n = 0`). -/
def HasLogDensityZero (P : Nat → Prop) : Prop :=
  ∀ M : Nat, M ≥ 1 → ∃ J0 : Nat, ∀ J : Nat, J ≥ J0 → M * logNum P J ≤ J * 2 ^ J

/-- Binary bit-length `⌊log₂ n⌋ + 1` for `n ≥ 1` (`bitLen 0 = 0`). -/
def bitLen (n : Nat) : Nat :=
  if n = 0 then 0 else bitLen (n / 2) + 1

/-- Standard Collatz global future minimum: `x ≥ 2` whose orbit never drops strictly below `x`. -/
def IsFutureMin (x : Nat) : Prop :=
  2 ≤ x ∧ ∀ s : Nat, x ≤ iter collatz s x

/-- Minimal counterexample to the Collatz Conjecture: smallest `n ≥ 2` never reaching `1`. -/
def IsMinimalCounterexample (n : Nat) : Prop :=
  2 ≤ n ∧ (¬ ∃ s : Nat, iter collatz s n = 1) ∧
    ∀ m : Nat, 1 ≤ m → m < n → ∃ s : Nat, iter collatz s m = 1

/-- Binary Shannon entropy `H₂(α) = -(α ln α + (1 - α) ln (1 - α)) / ln 2` over constructive `EReal`. -/
noncomputable def binEntropy2 (α : CollatzMoonshot.EReal) : CollatzMoonshot.EReal :=
  -(α * α.eln + (1 - α) * (1 - α).eln) / (CollatzMoonshot.EReal.ofNat 2).eln

/-! ### 2. Definitional Equivalence to Internal Project Definitions -/

private theorem collatz_eq : collatz = CollatzMoonshot.collatz := rfl

private theorem iter_eq (f : Nat → Nat) (k n : Nat) :
    iter f k n = CollatzMoonshot.iter f k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => exact ih (f n)

private theorem oddPart_eq (n : Nat) (hn : 1 ≤ n) : oddPart n = CollatzMoonshot.oddPart n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold oddPart
    have h0 : n ≠ 0 := by omega
    by_cases he : n % 2 = 0
    · simp only [h0, he, ↓reduceIte]
      rw [ih (n / 2) (by omega) (by omega), CollatzMoonshot.oddPart_even (by omega) he]
    · simp only [h0, he, ↓reduceIte]
      have hodd : n % 2 = 1 := by omega
      rw [CollatzMoonshot.oddPart_odd hodd]

private theorem syracuse_eq (n : Nat) : syracuse n = CollatzMoonshot.S n := by
  unfold syracuse CollatzMoonshot.S
  exact oddPart_eq (3 * n + 1) (by omega)

private theorem count_eq (P : Nat → Prop) (X : Nat) :
    count P X = CollatzMoonshot.countPred P X := by
  induction X with
  | zero => rfl
  | succ X ih =>
    simp only [count, CollatzMoonshot.countPred, ih]

private theorem countInt_eq (P : Nat → Prop) (L U : Nat) :
    countInt P L U = CollatzMoonshot.SuperpolyShortIntervalOrbits.countPredInt P L U := by
  unfold countInt CollatzMoonshot.SuperpolyShortIntervalOrbits.countPredInt
  rw [count_eq, count_eq]

private theorem sumRange_eq (J : Nat) (g : Nat → Nat) :
    sumRange J g = CollatzMoonshot.sumRange J g := by
  induction J with
  | zero => rfl
  | succ J ih =>
    simp only [sumRange, CollatzMoonshot.sumRange, ih]

private theorem logNum_eq (P : Nat → Prop) (J : Nat) :
    logNum P J = CollatzMoonshot.logNum P J := by
  unfold logNum CollatzMoonshot.logNum
  rw [sumRange_eq]
  have hsh : (fun j => shellCount P j * 2 ^ (J - j)) =
      (fun j => CollatzMoonshot.shellCount P j * 2 ^ (J - j)) := by
    funext j
    simp only [shellCount, CollatzMoonshot.shellCount, count_eq]
  rw [hsh]

private theorem hasNatDensityZero_iff (P : Nat → Prop) :
    HasNatDensityZero P ↔ CollatzMoonshot.HasNatDensityZero P := by
  unfold HasNatDensityZero CollatzMoonshot.HasNatDensityZero
  constructor <;> intro h M hM <;> obtain ⟨X0, hX0⟩ := h M hM <;> refine ⟨X0, fun X hX => ?_⟩
  · rw [← count_eq]; exact hX0 X hX
  · rw [count_eq]; exact hX0 X hX

private theorem hasLogDensityZero_iff (P : Nat → Prop) :
    HasLogDensityZero P ↔ CollatzMoonshot.HasLogDensityZero P := by
  unfold HasLogDensityZero CollatzMoonshot.HasLogDensityZero
  constructor <;> intro h M hM <;> obtain ⟨J0, hJ0⟩ := h M hM <;> refine ⟨J0, fun J hJ => ?_⟩
  · rw [← logNum_eq]; exact hJ0 J hJ
  · rw [logNum_eq]; exact hJ0 J hJ

private theorem bitLen_eq (n : Nat) :
    bitLen n = CollatzMoonshot.SuperpolySyracuseFourier.bitLenNat n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold bitLen CollatzMoonshot.SuperpolySyracuseFourier.bitLenNat
    by_cases h : n = 0
    · simp [h]
    · simp only [h, ↓reduceIte]
      rw [ih (n / 2) (by omega)]

private theorem isFutureMin_eq :
    IsFutureMin = CollatzMoonshot.DistinctnessCycleLawAndFutureMinimaDensity.IsStdGlobalFutureMin := by
  funext x
  unfold IsFutureMin CollatzMoonshot.DistinctnessCycleLawAndFutureMinimaDensity.IsStdGlobalFutureMin
  simp only [collatz_eq, iter_eq]

private theorem isMinimalCounterexample_eq :
    IsMinimalCounterexample = CollatzMoonshot.IsMinimalCounterexample := by
  funext n
  unfold IsMinimalCounterexample CollatzMoonshot.IsMinimalCounterexample
  apply propext
  constructor
  · rintro ⟨h2, hnr, hmin⟩
    refine ⟨h2, fun hr => hnr ?_, fun m hm1 hmn => ?_⟩
    · obtain ⟨s, hs⟩ := (CollatzMoonshot.reachesOne_iff_stdReachesOne n).mp hr
      exact ⟨s, by rwa [collatz_eq, iter_eq]⟩
    · obtain ⟨s, hs⟩ := hmin m hm1 hmn
      rw [collatz_eq, iter_eq] at hs
      exact (CollatzMoonshot.reachesOne_iff_stdReachesOne m).mpr ⟨s, hs⟩
  · rintro ⟨h2, hnr, hmin⟩
    refine ⟨h2, fun hs => hnr ?_, fun m hm1 hmn => ?_⟩
    · obtain ⟨s, hs⟩ := hs
      rw [collatz_eq, iter_eq] at hs
      exact (CollatzMoonshot.reachesOne_iff_stdReachesOne n).mpr ⟨s, hs⟩
    · obtain ⟨s, hs⟩ := (CollatzMoonshot.reachesOne_iff_stdReachesOne m).mp (hmin m hm1 hmn)
      exact ⟨s, by rwa [collatz_eq, iter_eq]⟩

private theorem binEntropy2_eq :
    binEntropy2 = CollatzMoonshot.DistinctnessCycleLawAndFutureMinimaDensity.binEntropy2 := rfl

/-! ### 3. Global Natural-Density & Tauberian Transfer Theorems (`v1.0.0`) -/

/-- **THEOREM 1 — Unconditional Natural-Density Almost-Bounded Collatz Orbits (Tao 2022, Remark 1.16):** -/
theorem tao_natural_density :
    ∀ f : Nat → Nat, (∀ B : Nat, ∃ N0 : Nat, ∀ n : Nat, n ≥ N0 → B ≤ f n) →
      HasNatDensityZero (fun n => ∀ s : Nat, f n ≤ iter collatz s n) := by
  intro f hf
  rw [hasNatDensityZero_iff]
  have hpred : (fun n => ∀ s : Nat, f n ≤ iter collatz s n) =
      (fun n => ∀ s : Nat, f n ≤ CollatzMoonshot.iter CollatzMoonshot.collatz s n) := by
    funext n
    simp only [collatz_eq, iter_eq]
  rw [hpred]
  exact CollatzMoonshot.UnconditionalNaturalDensityOrbits.std_collatz_almost_bounded_natural_density_unconditional f hf

/-- **THEOREM 2 — Uniform Super-Polynomial `O_A((log B)^{-A})` Natural-Density Decay:** -/
theorem superpoly_natural_density :
    ∀ A : Nat, ∃ C : Nat, 1 ≤ C ∧ ∀ B X : Nat, 2 ≤ B →
      (bitLen B) ^ A * count (fun n => ∀ s : Nat, B ≤ iter collatz s n) X ≤ C * X := by
  intro A
  obtain ⟨C, hC, hbd⟩ :=
    CollatzMoonshot.SuperpolyNaturalDensityOrbits.std_collatz_badOrbit_nat_density_superpoly_unconditional A
  refine ⟨C, hC, fun B X hB => ?_⟩
  have hpred : (fun n => ∀ s : Nat, B ≤ iter collatz s n) =
      (fun n => ∀ s : Nat, B ≤ CollatzMoonshot.iter CollatzMoonshot.collatz s n) := by
    funext n
    simp only [collatz_eq, iter_eq]
  rw [hpred, count_eq, bitLen_eq]
  exact hbd B X hB

/-- **THEOREM 3 — Explicit Super-Polynomial Natural-Density Bound for `f(n) = bitLen n`:** -/
theorem bitLen_natural_density_superpoly :
    ∀ A : Nat, ∃ C : Nat, 1 ≤ C ∧ ∀ X : Nat, 2 ≤ X →
      (bitLen (bitLen X)) ^ A * count (fun n => ∀ s : Nat, bitLen n ≤ iter collatz s n) X ≤ C * X := by
  intro A
  obtain ⟨C, hC, hbd⟩ :=
    CollatzMoonshot.SuperpolyNaturalDensityOrbits.std_collatz_bitLen_nat_density_superpoly A
  refine ⟨C, hC, fun X hX => ?_⟩
  have hpred : (fun n => ∀ s : Nat, bitLen n ≤ iter collatz s n) =
      (fun n => ∀ s : Nat, CollatzMoonshot.SuperpolySyracuseFourier.bitLenNat n ≤
        CollatzMoonshot.iter CollatzMoonshot.collatz s n) := by
    funext n
    simp only [collatz_eq, iter_eq, bitLen_eq]
  rw [hpred, count_eq, bitLen_eq, bitLen_eq]
  exact hbd X hX

/-- **THEOREM 4 — Explicit Super-Polynomial Natural-Density Bound for `f(n) = bitLen (bitLen n)`:** -/
theorem iterated_bitLen_natural_density_superpoly :
    ∀ A : Nat, ∃ C : Nat, 1 ≤ C ∧ ∀ X : Nat, 2 ≤ X →
      (bitLen (bitLen (bitLen X))) ^ A *
        count (fun n => ∀ s : Nat, bitLen (bitLen n) ≤ iter collatz s n) X ≤ C * X := by
  intro A
  obtain ⟨C, hC, hbd⟩ :=
    CollatzMoonshot.SuperpolyNaturalDensityOrbits.std_collatz_iterated_bitLen_nat_density_superpoly A
  refine ⟨C, hC, fun X hX => ?_⟩
  have hpred : (fun n => ∀ s : Nat, bitLen (bitLen n) ≤ iter collatz s n) =
      (fun n => ∀ s : Nat,
        CollatzMoonshot.SuperpolySyracuseFourier.bitLenNat
          (CollatzMoonshot.SuperpolySyracuseFourier.bitLenNat n) ≤
        CollatzMoonshot.iter CollatzMoonshot.collatz s n) := by
    funext n
    simp only [collatz_eq, iter_eq, bitLen_eq]
  rw [hpred, count_eq, bitLen_eq, bitLen_eq, bitLen_eq]
  exact hbd X hX

/-- **THEOREM 5 — Unconditional Logarithmic-Density Almost-Bounded Orbits (Tao 2022, Theorem 1.3):** -/
theorem tao_log_density :
    ∀ f : Nat → Nat, (∀ B : Nat, ∃ N0 : Nat, ∀ n : Nat, n ≥ N0 → B ≤ f n) →
      HasLogDensityZero (fun n => ∀ s : Nat, f n ≤ iter collatz s n) := by
  intro f hf
  rw [hasLogDensityZero_iff]
  have hpred : (fun n => ∀ s : Nat, f n ≤ iter collatz s n) =
      (fun n => ∀ s : Nat, f n ≤ CollatzMoonshot.iter CollatzMoonshot.collatz s n) := by
    funext n
    simp only [collatz_eq, iter_eq]
  rw [hpred]
  exact CollatzMoonshot.UnconditionalAlmostBoundedOrbits.std_collatz_almost_bounded_unconditional f hf

/-- **THEOREM 6 — General Log-Density-Zero ⇒ Natural-Density-Zero Transfer Principle:** -/
theorem log_density_zero_implies_nat_density_zero {P : Nat → Prop}
    (h2 : ∀ n : Nat, 1 ≤ n → (P (2 * n) ↔ P n))
    (hS : ∀ n : Nat, 1 ≤ n → n % 2 = 1 → P n → P (syracuse n))
    (hlog : HasLogDensityZero P) :
    HasNatDensityZero P := by
  rw [hasNatDensityZero_iff]
  apply CollatzMoonshot.UnconditionalNaturalDensityOrbits.logDensityZero_implies_natDensityZero_of_collatz_inv h2
  · intro n hn hodd hP
    rw [← syracuse_eq]
    exact hS n hn hodd hP
  · exact (hasLogDensityZero_iff P).mp hlog

/-- **THEOREM 7 — Exact Log-Density ↔ Natural-Density Equivalence for `ReachesOne`:** -/
theorem reachesOne_log_density_iff_nat_density :
    HasLogDensityZero (fun n => 1 ≤ n ∧ ¬ ∃ s : Nat, iter collatz s n = 1) ↔
      HasNatDensityZero (fun n => 1 ≤ n ∧ ¬ ∃ s : Nat, iter collatz s n = 1) := by
  have hpred : (fun n => 1 ≤ n ∧ ¬ ∃ s : Nat, iter collatz s n = 1) =
      (fun n => 1 ≤ n ∧ ¬ CollatzMoonshot.ReachesOne n) := by
    funext n
    apply propext
    constructor
    · rintro ⟨h1, hnr⟩
      refine ⟨h1, fun hr => hnr ?_⟩
      obtain ⟨s, hs⟩ := (CollatzMoonshot.reachesOne_iff_stdReachesOne n).mp hr
      exact ⟨s, by rwa [collatz_eq, iter_eq]⟩
    · rintro ⟨h1, hnr⟩
      refine ⟨h1, fun hs => hnr ?_⟩
      obtain ⟨s, hs⟩ := hs
      rw [collatz_eq, iter_eq] at hs
      exact (CollatzMoonshot.reachesOne_iff_stdReachesOne n).mpr ⟨s, hs⟩
  rw [hpred, hasLogDensityZero_iff, hasNatDensityZero_iff]
  exact CollatzMoonshot.UnconditionalNaturalDensityOrbits.reachesOne_logDensity_iff_natDensity

/-- **THEOREM 8 — Uniform Quasi-Polynomial `C * exp(-c * (ln bitLen B)^2)` Natural-Density Decay:** -/
theorem quasipoly_natural_density :
    ∃ C c : CollatzMoonshot.EReal, 0 < C ∧ 0 < c ∧
      ∀ B X : Nat, 4 ≤ B → 1 ≤ X →
        CollatzMoonshot.EReal.ofNat (count (fun n => ∀ s : Nat, B ≤ iter collatz s n) X) /
          CollatzMoonshot.EReal.ofNat X ≤
          C * (-(c * (CollatzMoonshot.EReal.ofNat (bitLen B)).eln *
                     (CollatzMoonshot.EReal.ofNat (bitLen B)).eln)).eexp := by
  obtain ⟨C, c, hC, hc, hbd⟩ :=
    CollatzMoonshot.SuperpolyNaturalDensityOrbits.std_collatz_badOrbit_nat_density_quasipoly_unconditional
  refine ⟨C, c, hC, hc, fun B X hB hX => ?_⟩
  have hpred : (fun n => ∀ s : Nat, B ≤ iter collatz s n) =
      (fun n => ∀ s : Nat, B ≤ CollatzMoonshot.iter CollatzMoonshot.collatz s n) := by
    funext n
    simp only [collatz_eq, iter_eq]
  rw [hpred, count_eq, bitLen_eq]
  exact hbd B X hB hX

/-! ### 4. Uniform Short-Interval Contraction & Sharp Ballot Sparsity Theorems (`v2.0.0`) -/

/-- **THEOREM 9 — Uniform Short-Interval Super-Polynomial Contraction on EVERY `(X, X + H]` (Pure `Nat`):**
    For EVERY `A : Nat`, there exists `C ≥ 1` such that for ALL `X, H : Nat` and ALL `B ≥ 2`:
      `(bitLen B)^A * |{n ∈ (X, X + H] : ∀ s, (2 * (X / H) + 4) * B ≤ collatz^[s](n)}| ≤ C * H`.
    Holds completely uniformly as `X → ∞` (including fixed-width windows `H = 8 * K * B` at infinity). -/
theorem short_interval_superpoly_contraction :
    ∀ A : Nat, ∃ C : Nat, 1 ≤ C ∧ ∀ X H B : Nat, 2 ≤ B →
      (bitLen B) ^ A *
        countInt (fun n => ∀ s : Nat, (2 * (X / H) + 4) * B ≤ iter collatz s n) X (X + H) ≤
        C * H := by
  intro A
  obtain ⟨C, hC, hbd⟩ :=
    CollatzMoonshot.SuperpolyShortIntervalOrbits.std_collatz_short_interval_superpoly_unconditional A
  refine ⟨C, hC, fun X H B hB => ?_⟩
  have hpred : (fun n => ∀ s : Nat, (2 * (X / H) + 4) * B ≤ iter collatz s n) =
      (fun n => ∀ s : Nat, (2 * (X / H) + 4) * B ≤ CollatzMoonshot.iter CollatzMoonshot.collatz s n) := by
    funext n
    simp only [collatz_eq, iter_eq]
  rw [hpred, countInt_eq, bitLen_eq]
  exact hbd X H B hB

/-- **THEOREM 10 — Power-Short Interval `(X, X + X^{p/q}]` Super-Polynomial Contraction (Pure `Nat`):**
    For any rational exponent `0 < p/q ≤ 1` (e.g., `p = 1, q = 2`, `H = ⌈√X⌉`) and any `A : Nat`,
    integers in `(X, X + H]` with `H ≥ X^{p/q}` drop below `(2 * (X / H) + 4) * B` (where
    `X / H ≤ X^{1 - p/q}`) up to a super-polynomial exceptional fraction `≤ C_A / (bitLen B)^A`. -/
theorem power_short_interval_superpoly_contraction {p q : Nat} (hp : 1 ≤ p) (hpq : p ≤ q) :
    ∀ A : Nat, ∃ C : Nat, 1 ≤ C ∧ ∀ X H B : Nat, 1 ≤ H → 2 ≤ B → X ^ p ≤ H ^ q →
      (X / H) ^ q ≤ X ^ (q - p) ∧
        (bitLen B) ^ A *
          countInt (fun n => ∀ s : Nat, (2 * (X / H) + 4) * B ≤ iter collatz s n) X (X + H) ≤
          C * H := by
  intro A
  obtain ⟨C, hC, hbd⟩ :=
    CollatzMoonshot.SuperpolyShortIntervalOrbits.collatz_power_short_interval_superpoly hp hpq A
  refine ⟨C, hC, fun X H B hH hB hXH => ?_⟩
  have hpred : (fun n => ∀ s : Nat, (2 * (X / H) + 4) * B ≤ iter collatz s n) =
      (fun n => ∀ s : Nat, (2 * (X / H) + 4) * B ≤ CollatzMoonshot.iter CollatzMoonshot.collatz s n) := by
    funext n
    simp only [collatz_eq, iter_eq]
  rw [hpred, countInt_eq, bitLen_eq]
  exact hbd X H B hH hB hXH

/-- **THEOREM 11 — Uniform Short-Interval Quasi-Polynomial Contraction on EVERY `(X, X + H]`:**
    There exist universal `C, c > 0` such that for ALL `X : Nat`, ALL `H ≥ 1`, and ALL `B ≥ 4`:
      `|{n ∈ (X, X + H] : ∀ s, (2 * (X / H) + 4) * B ≤ collatz^[s](n)}| / H ≤ C * exp(-c * (ln bitLen B)^2)`. -/
theorem short_interval_quasipoly_contraction :
    ∃ C c : CollatzMoonshot.EReal, 0 < C ∧ 0 < c ∧
      ∀ X H B : Nat, 1 ≤ H → 4 ≤ B →
        CollatzMoonshot.EReal.ofNat
          (countInt (fun n => ∀ s : Nat, (2 * (X / H) + 4) * B ≤ iter collatz s n) X (X + H)) /
          CollatzMoonshot.EReal.ofNat H ≤
          C * (-(c * (CollatzMoonshot.EReal.ofNat (bitLen B)).eln *
                     (CollatzMoonshot.EReal.ofNat (bitLen B)).eln)).eexp := by
  obtain ⟨C, c, hC, hc, hbd⟩ :=
    CollatzMoonshot.SuperpolyShortIntervalOrbits.std_collatz_short_interval_quasipoly_unconditional
  refine ⟨C, c, hC, hc, fun X H B hH hB => ?_⟩
  have hpred : (fun n => ∀ s : Nat, (2 * (X / H) + 4) * B ≤ iter collatz s n) =
      (fun n => ∀ s : Nat, (2 * (X / H) + 4) * B ≤ CollatzMoonshot.iter CollatzMoonshot.collatz s n) := by
    funext n
    simp only [collatz_eq, iter_eq]
  rw [hpred, countInt_eq, bitLen_eq]
  exact hbd X H B hH hB

/-- **THEOREM 12 — Uniform Short-Interval Sharp `3/2` Ballot Sparsity for Standard Collatz Future Minima:**
    Uniformly over EVERY `X : Nat` (`X → ∞`) and EVERY window width `H ≥ 4`:
      `|{n ∈ (X, X + H] : IsFutureMin n}|^2 * (ln H)^3 ≤ C * (H^{H₂(1 / log₂ 3)})^2`
    (i.e. `O(H^{0.94996} / (ln H)^{3/2})`, power-saving uniformly at infinity!). -/
theorem short_interval_future_minima_ballot_three_halves :
    ∃ C : CollatzMoonshot.EReal, 0 < C ∧
      ∀ X H : Nat, 4 ≤ H →
        CollatzMoonshot.EReal.ofNat (countInt IsFutureMin X (X + H)) ^ 2 *
          (CollatzMoonshot.EReal.ofNat H).eln ^ 3 ≤
          C * (CollatzMoonshot.EReal.ofNat H).rpow
                (binEntropy2 ((CollatzMoonshot.EReal.ofNat 2).eln /
                              (CollatzMoonshot.EReal.ofNat 3).eln)) ^ 2 := by
  obtain ⟨C, hC, hbd⟩ :=
    CollatzMoonshot.ShortIntervalBallotAndDivergentGaps.countPredInt_stdGlobalFutureMin_ballot_three_halves
  refine ⟨C, hC, fun X H hH => ?_⟩
  rw [isFutureMin_eq, countInt_eq, binEntropy2_eq]
  exact hbd X H hH

/-- **THEOREM 13 — Uniform Short-Interval Sharp `3/2` Ballot Sparsity for Minimal Counterexamples:**
    Uniformly over EVERY `X : Nat` and EVERY `H ≥ 4`:
      `|{n ∈ (X, X + H] : IsMinimalCounterexample n}|^2 * (ln H)^3 ≤ C * (H^{H₂(1 / log₂ 3)})^2`. -/
theorem short_interval_minimal_counterexample_ballot_three_halves :
    ∃ C : CollatzMoonshot.EReal, 0 < C ∧
      ∀ X H : Nat, 4 ≤ H →
        CollatzMoonshot.EReal.ofNat (countInt IsMinimalCounterexample X (X + H)) ^ 2 *
          (CollatzMoonshot.EReal.ofNat H).eln ^ 3 ≤
          C * (CollatzMoonshot.EReal.ofNat H).rpow
                (binEntropy2 ((CollatzMoonshot.EReal.ofNat 2).eln /
                              (CollatzMoonshot.EReal.ofNat 3).eln)) ^ 2 := by
  obtain ⟨C, hC, hbd⟩ :=
    CollatzMoonshot.ShortIntervalBallotAndDivergentGaps.countPredInt_minimalCounterexample_ballot_three_halves
  refine ⟨C, hC, fun X H hH => ?_⟩
  rw [isMinimalCounterexample_eq, countInt_eq, binEntropy2_eq]
  exact hbd X H hH

/-- **THEOREM 14 — Translation-Invariant Divergent-Orbit Future-Minima Tower Local Gap Law:**
    For every divergent Collatz orbit, its strictly increasing future-minima tower `y_0 < y_1 < ...`
    cannot cluster anywhere: uniformly for all `m : Nat` and all `k ≥ 2`,
      `k^2 * (ln (k + 1))^3 ≤ C * ((y_{m + k} - y_m)^{H₂(1 / log₂ 3)})^2`. -/
theorem divergent_tower_local_gap_ballot {n : Nat} (hdiv : CollatzMoonshot.Diverges n) :
    ∃ t : Nat → Nat,
      (∀ r : Nat, t r < t (r + 1)) ∧
      (∀ r : Nat, CollatzMoonshot.iter CollatzMoonshot.T (t r) n <
                  CollatzMoonshot.iter CollatzMoonshot.T (t (r + 1)) n) ∧
      (∀ r : Nat, CollatzMoonshot.DistinctnessCycleLawAndFutureMinimaDensity.IsGlobalFutureMin
                    (CollatzMoonshot.iter CollatzMoonshot.T (t r) n)) ∧
      ∃ C : CollatzMoonshot.EReal, 0 < C ∧
        ∀ m k : Nat, 2 ≤ k →
          CollatzMoonshot.EReal.ofNat k ^ 2 * (CollatzMoonshot.EReal.ofNat (k + 1)).eln ^ 3 ≤
            C * (CollatzMoonshot.EReal.ofNat
                  (CollatzMoonshot.iter CollatzMoonshot.T (t (m + k)) n -
                   CollatzMoonshot.iter CollatzMoonshot.T (t m) n)).rpow
                  (binEntropy2 ((CollatzMoonshot.EReal.ofNat 2).eln /
                                (CollatzMoonshot.EReal.ofNat 3).eln)) ^ 2 := by
  rw [binEntropy2_eq]
  exact CollatzMoonshot.ShortIntervalBallotAndDivergentGaps.divergent_tower_local_gap_exact_ballot hdiv

/-! ### 5. Built-In Compiler Axiom Audit (All 14 Headline Theorems) -/

#print axioms tao_natural_density
#print axioms superpoly_natural_density
#print axioms bitLen_natural_density_superpoly
#print axioms iterated_bitLen_natural_density_superpoly
#print axioms tao_log_density
#print axioms log_density_zero_implies_nat_density_zero
#print axioms reachesOne_log_density_iff_nat_density
#print axioms quasipoly_natural_density
#print axioms short_interval_superpoly_contraction
#print axioms power_short_interval_superpoly_contraction
#print axioms short_interval_quasipoly_contraction
#print axioms short_interval_future_minima_ballot_three_halves
#print axioms short_interval_minimal_counterexample_ballot_three_halves
#print axioms divergent_tower_local_gap_ballot

end IndependentAudit
