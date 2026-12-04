import CollatzMoonshot.Basic
import CollatzMoonshot.ParityTransducer

/-!
# CollatzMoonshot.DensityZero

Proves two dual foundational results about modular descent sieves modulo `2^K`:

1. **Terras's 1976 Asymptotic Density-Zero Theorem (`terras_exponential_decay`,
   `terras_asymptotic_density_zero`)**:
   Using a pure-integer exponential moment generating function
   `W_K(r) = 7^(oddCount K r) * 4^(K - oddCount K r)` and the Parity-Bit Flip Lemma,
   we prove in elementary `Nat` arithmetic (zero real analysis, zero Mathlib, zero `sorry`):
   - `∑_{r < 2^K} W_K(r) = 11^K`
   - `nonContractingCount (2*m) * 128^m ≤ 121^m * 2^(2*m)` (explicit exponential decay `(121/128)^m`)
   - `∀ M ≥ 1, ∃ K, M * nonContractingCount K < 2^K` (explicitly `K = 26 * M`).

2. **Finite-Modulus Incompleteness Theorem (`finite_modulus_incompleteness`)**:
   For *every* `K ≥ 1`, the residue `2^K - 1` (the `K`-bit truncation of the 2-adic fixed
   point `-1 ∈ ℤ₂`) satisfies `oddCount K (2^K - 1) = K`, so `nonContractingCount K ≥ 1`.
   Thus the surviving density vanishes exponentially yet is *never* zero at any finite modulus `2^K`.
-/

namespace CollatzMoonshot

/-! ### Finite Sums over `[0, n)` -/

/-- `sumRange n f = f 0 + f 1 + ... + f (n - 1)`. -/
def sumRange : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumRange n f + f n

theorem sumRange_add (a b : Nat) (f : Nat → Nat) :
    sumRange (a + b) f = sumRange a f + sumRange b (fun i => f (a + i)) := by
  induction b with
  | zero => simp [sumRange]
  | succ b ih =>
    rw [Nat.add_succ, sumRange, ih, sumRange, Nat.add_assoc]

theorem sumRange_add_fn (n : Nat) (f g : Nat → Nat) :
    sumRange n (fun i => f i + g i) = sumRange n f + sumRange n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumRange, ih]
    omega

theorem sumRange_mul_left (n c : Nat) (f : Nat → Nat) :
    sumRange n (fun i => c * f i) = c * sumRange n f := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih =>
    simp only [sumRange, ih, Nat.mul_add]

theorem sumRange_le_sumRange (n : Nat) (f g : Nat → Nat)
    (h : ∀ i, i < n → f i ≤ g i) :
    sumRange n f ≤ sumRange n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [sumRange]
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h n (by omega)
    omega

theorem sumRange_ge_elem {n i : Nat} (hi : i < n) (f : Nat → Nat) :
    f i ≤ sumRange n f := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sumRange]
    by_cases heq : i = n
    · subst heq; omega
    · have := ih (by omega); omega

/-! ### Exponential Moment Identity `∑_{r < 2^K} W_K(r) = 11^K` -/

theorem oddCount_le (k n : Nat) : oddCount k n ≤ k := by
  induction k with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [oddCount]
    split <;> omega

/-- Pure-integer exponential tilt weight `W_K(r) = 7^(oddCount K r) * 4^(K - oddCount K r)`. -/
def chernoffWeight (k r : Nat) : Nat :=
  7 ^ oddCount k r * 4 ^ (k - oddCount k r)

/--
**Pair-Flip Identity**:
For every `k, r`, the pair `(r, r + 2^k)` splits into one even step (`× 4`) and one
odd step (`× 7`), so `W_{k+1}(r) + W_{k+1}(r + 2^k) = 11 * W_k(r)`.
-/
theorem chernoffWeight_pair_sum (k r : Nat) :
    chernoffWeight (k + 1) r + chernoffWeight (k + 1) (r + 2 ^ k) =
    11 * chernoffWeight k r := by
  have hoc_shift : oddCount k (r + 2 ^ k) = oddCount k r := by
    have := oddCount_shift k r 1
    simpa using this
  have hflip := parityBit_flip_at_pow2 k r
  have hle : oddCount k r ≤ k := oddCount_le k r
  have hstep_even : ∀ x, oddCount k x = oddCount k r → iter T k x % 2 = 0 →
      chernoffWeight (k + 1) x = 4 * chernoffWeight k r := by
    intro x hx hpar
    unfold chernoffWeight
    have hnot : ¬ (iter T k x % 2 = 1) := by omega
    simp only [oddCount, hnot, ↓reduceIte, Nat.add_zero, hx]
    have hsub : k + 1 - oddCount k r = (k - oddCount k r) + 1 := by omega
    rw [hsub, Nat.pow_succ]
    calc
      7 ^ oddCount k r * (4 ^ (k - oddCount k r) * 4)
          = (7 ^ oddCount k r * 4 ^ (k - oddCount k r)) * 4 := by rw [← Nat.mul_assoc]
      _ = 4 * (7 ^ oddCount k r * 4 ^ (k - oddCount k r)) := by rw [Nat.mul_comm]
  have hstep_odd : ∀ x, oddCount k x = oddCount k r → iter T k x % 2 = 1 →
      chernoffWeight (k + 1) x = 7 * chernoffWeight k r := by
    intro x hx hpar
    unfold chernoffWeight
    simp only [oddCount, hpar, ↓reduceIte, hx]
    have hsub : k + 1 - (oddCount k r + 1) = k - oddCount k r := by omega
    rw [hsub, Nat.pow_succ]
    calc
      7 ^ oddCount k r * 7 * 4 ^ (k - oddCount k r)
          = 7 * 7 ^ oddCount k r * 4 ^ (k - oddCount k r) := by rw [Nat.mul_comm (7 ^ oddCount k r) 7]
      _ = 7 * (7 ^ oddCount k r * 4 ^ (k - oddCount k r)) := by rw [Nat.mul_assoc]
  by_cases hpar : iter T k r % 2 = 1
  · have hpb : parityBit (iter T k r) = true := (parityBit_true_iff _).mpr hpar
    rw [hpb] at hflip
    have hpar2 : iter T k (r + 2 ^ k) % 2 = 0 := (parityBit_false_iff _).mp hflip
    rw [hstep_odd r rfl hpar, hstep_even (r + 2 ^ k) hoc_shift hpar2]
    omega
  · have hpar0 : iter T k r % 2 = 0 := by omega
    have hpb : parityBit (iter T k r) = false := (parityBit_false_iff _).mpr hpar0
    rw [hpb] at hflip
    have hpar2 : iter T k (r + 2 ^ k) % 2 = 1 := (parityBit_true_iff _).mp hflip
    rw [hstep_even r rfl hpar0, hstep_odd (r + 2 ^ k) hoc_shift hpar2]
    omega

/-- **Exact Moment Identity**: `∑_{r=0}^{2^k - 1} W_k(r) = 11^k`. -/
theorem sumRange_chernoffWeight (k : Nat) :
    sumRange (2 ^ k) (chernoffWeight k) = 11 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    rw [h2, sumRange_add]
    have hcomm : sumRange (2 ^ k) (fun i => chernoffWeight (k + 1) (2 ^ k + i)) =
                 sumRange (2 ^ k) (fun i => chernoffWeight (k + 1) (i + 2 ^ k)) := by
      have hfn : (fun i => chernoffWeight (k + 1) (2 ^ k + i)) =
                 (fun i => chernoffWeight (k + 1) (i + 2 ^ k)) := by
        funext i; rw [Nat.add_comm (2 ^ k) i]
      rw [hfn]
    rw [hcomm, ← sumRange_add_fn]
    have hpair : (fun i => chernoffWeight (k + 1) i + chernoffWeight (k + 1) (i + 2 ^ k)) =
                 (fun i => 11 * chernoffWeight k i) := by
      funext i; exact chernoffWeight_pair_sum k i
    rw [hpair, sumRange_mul_left, ih, Nat.pow_succ, Nat.mul_comm]

/-! ### Terras's Exponential Decay & Density-Zero Theorem -/

/-- Number of residue classes `r ∈ [0, 2^k)` that have NOT affinely contracted (`3^c ≥ 2^k`). -/
def nonContractingCount (k : Nat) : Nat :=
  sumRange (2 ^ k) (fun r => if 2 ^ k ≤ 3 ^ oddCount k r then 1 else 0)

private theorem le_of_sq_le_sq {a b : Nat} (h : a * a ≤ b * b) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · have hgt : b < a := by omega
    have h1 : b * b ≤ a * b := Nat.mul_le_mul_right b (Nat.le_of_lt hgt)
    have h2 : a * b < a * a := Nat.mul_lt_mul_of_pos_left hgt (by omega)
    omega

private theorem pow_mul_pow_eq_sq (a b : Nat) : (a * b) * (a * b) = (a * a) * (b * b) := by
  calc
    (a * b) * (a * b) = a * (b * (a * b)) := by rw [Nat.mul_assoc]
    _ = a * ((b * a) * b) := by rw [← Nat.mul_assoc b a b]
    _ = a * ((a * b) * b) := by rw [Nat.mul_comm b a]
    _ = a * (a * (b * b)) := by rw [Nat.mul_assoc a b b]
    _ = (a * a) * (b * b) := by rw [← Nat.mul_assoc]

private theorem pow_sq (a k : Nat) : a ^ k * a ^ k = (a * a) ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.pow_succ, Nat.pow_succ, pow_mul_pow_eq_sq, ih]

/--
Key lower bound: for any `r` that fails to contract at depth `2 * m` (`3^c ≥ 2^(2*m)`),
its Chernoff weight satisfies `W_{2m}(r) ≥ 32^m` (via `7^2 = 49 > 48 = 3 * 16`).
-/
theorem chernoffWeight_ge_of_nonContracting (m r : Nat)
    (hnc : 2 ^ (2 * m) ≤ 3 ^ oddCount (2 * m) r) :
    32 ^ m ≤ chernoffWeight (2 * m) r := by
  apply le_of_sq_le_sq
  unfold chernoffWeight
  have hle : oddCount (2 * m) r ≤ 2 * m := oddCount_le (2 * m) r
  have h49 : (3 * 16) ^ oddCount (2 * m) r ≤ 49 ^ oddCount (2 * m) r :=
    Nat.pow_le_pow_left (by decide : 3 * 16 ≤ 49) (oddCount (2 * m) r)
  calc
    32 ^ m * 32 ^ m
        = 32 ^ (m + m) := (Nat.pow_add 32 m m).symm
    _ = 32 ^ (2 * m) := by rw [Nat.two_mul]
    _ = (2 * 16) ^ (2 * m) := rfl
    _ = 2 ^ (2 * m) * 16 ^ (2 * m) := Nat.mul_pow 2 16 (2 * m)
    _ ≤ 3 ^ oddCount (2 * m) r * 16 ^ (2 * m) := Nat.mul_le_mul_right _ hnc
    _ = 3 ^ oddCount (2 * m) r * (16 ^ oddCount (2 * m) r * 16 ^ (2 * m - oddCount (2 * m) r)) := by
        rw [← Nat.pow_add, Nat.add_sub_cancel' hle]
    _ = (3 ^ oddCount (2 * m) r * 16 ^ oddCount (2 * m) r) * 16 ^ (2 * m - oddCount (2 * m) r) := by
        rw [← Nat.mul_assoc]
    _ = (3 * 16) ^ oddCount (2 * m) r * 16 ^ (2 * m - oddCount (2 * m) r) := by rw [← Nat.mul_pow]
    _ ≤ 49 ^ oddCount (2 * m) r * 16 ^ (2 * m - oddCount (2 * m) r) := Nat.mul_le_mul_right _ h49
    _ = (7 ^ oddCount (2 * m) r * 7 ^ oddCount (2 * m) r) *
        (4 ^ (2 * m - oddCount (2 * m) r) * 4 ^ (2 * m - oddCount (2 * m) r)) := by
        rw [pow_sq 7 (oddCount (2 * m) r), pow_sq 4 (2 * m - oddCount (2 * m) r)]
    _ = (7 ^ oddCount (2 * m) r * 4 ^ (2 * m - oddCount (2 * m) r)) *
        (7 ^ oddCount (2 * m) r * 4 ^ (2 * m - oddCount (2 * m) r)) :=
        (pow_mul_pow_eq_sq _ _).symm

/--
**Terras Exponential Decay Bound**:
For every `m : Nat`, the fraction of non-contracting residue classes at depth `2 * m`
is bounded exponentially by `(121 / 128)^m`:
`nonContractingCount (2 * m) * 128^m ≤ 121^m * 2^(2 * m)`.
-/
theorem terras_exponential_decay (m : Nat) :
    nonContractingCount (2 * m) * 128 ^ m ≤ 121 ^ m * 2 ^ (2 * m) := by
  have hmarkov : nonContractingCount (2 * m) * 32 ^ m ≤ 121 ^ m := by
    unfold nonContractingCount
    rw [Nat.mul_comm, ← sumRange_mul_left]
    have hstep : sumRange (2 ^ (2 * m)) (fun r => 32 ^ m * if 2 ^ (2 * m) ≤ 3 ^ oddCount (2 * m) r then 1 else 0)
                 ≤ sumRange (2 ^ (2 * m)) (chernoffWeight (2 * m)) := by
      apply sumRange_le_sumRange
      intro r _
      by_cases h : 2 ^ (2 * m) ≤ 3 ^ oddCount (2 * m) r
      · simp only [h, ↓reduceIte, Nat.mul_one]
        exact chernoffWeight_ge_of_nonContracting m r h
      · simp only [h, ↓reduceIte, Nat.mul_zero]
        exact Nat.zero_le _
    have h121 : 11 ^ (2 * m) = 121 ^ m := by
      calc
        11 ^ (2 * m) = (11 ^ 2) ^ m := Nat.pow_mul 11 2 m
        _ = 121 ^ m := rfl
    rw [sumRange_chernoffWeight, h121] at hstep
    exact hstep
  have hpow4 : 2 ^ (2 * m) = 4 ^ m := by
    calc
      2 ^ (2 * m) = (2 ^ 2) ^ m := Nat.pow_mul 2 2 m
      _ = 4 ^ m := rfl
  have h128 : 128 ^ m = 32 ^ m * 4 ^ m := by
    calc
      128 ^ m = (32 * 4) ^ m := rfl
      _ = 32 ^ m * 4 ^ m := Nat.mul_pow 32 4 m
  calc
    nonContractingCount (2 * m) * 128 ^ m
        = nonContractingCount (2 * m) * (32 ^ m * 4 ^ m) := by rw [h128]
    _ = (nonContractingCount (2 * m) * 32 ^ m) * 4 ^ m := by rw [← Nat.mul_assoc]
    _ ≤ 121 ^ m * 4 ^ m := Nat.mul_le_mul_right _ hmarkov
    _ = 121 ^ m * 2 ^ (2 * m) := by rw [hpow4]

private theorem two_mul_121_pow13_lt : 2 * 121 ^ 13 < 128 ^ 13 := by decide

private theorem lt_two_pow_self (M : Nat) : M < 2 ^ M := by
  induction M with
  | zero => decide
  | succ M ih =>
    rw [Nat.pow_succ]
    have : 1 ≤ 2 ^ M := Nat.two_pow_pos M
    omega

private theorem pow_lt_pow_of_lt {a b k : Nat} (hk : k ≥ 1) (hab : a < b) :
    a ^ k < b ^ k := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simpa using hab
    | succ k' =>
      have hprev := ih (by omega)
      have hbpos : 0 < b := by omega
      have h1 : a ^ (k' + 1) * a ≤ a ^ (k' + 1) * b :=
        Nat.mul_le_mul_left _ (Nat.le_of_lt hab)
      have h2 : a ^ (k' + 1) * b < b ^ (k' + 1) * b :=
        Nat.mul_lt_mul_of_pos_right hprev hbpos
      show a ^ (k' + 1) * a < b ^ (k' + 1) * b
      exact Nat.lt_of_le_of_lt h1 h2

/--
**Terras's 1976 Asymptotic Density-Zero Theorem**:
For *every* precision threshold `M ≥ 1`, at depth `K = 26 * M` the fraction of residue
classes modulo `2^K` that fail to contract (`3^c ≥ 2^K`) is strictly less than `1 / M`:
`M * nonContractingCount (26 * M) < 2 ^ (26 * M)`.
-/
theorem terras_asymptotic_density_zero (M : Nat) (hM : M ≥ 1) :
    M * nonContractingCount (26 * M) < 2 ^ (26 * M) := by
  let m := 13 * M
  have h2m : 2 * m = 26 * M := by dsimp only [m]; omega
  have hdecay := terras_exponential_decay m
  rw [h2m] at hdecay
  have hbase : (2 * 121 ^ 13) ^ M < (128 ^ 13) ^ M :=
    pow_lt_pow_of_lt hM two_mul_121_pow13_lt
  have h2M_121 : 2 ^ M * 121 ^ m < 128 ^ m := by
    have hL : (2 * 121 ^ 13) ^ M = 2 ^ M * 121 ^ m := by
      rw [Nat.mul_pow, ← Nat.pow_mul]
    have hR : (128 ^ 13) ^ M = 128 ^ m := by
      rw [← Nat.pow_mul]
    rw [hL, hR] at hbase
    exact hbase
  have hM_121 : M * 121 ^ m < 128 ^ m := by
    have h121_pos : 0 < 121 ^ m := by
      induction m with
      | zero => decide
      | succ k ih => rw [Nat.pow_succ]; omega
    have hMlt : M * 121 ^ m < 2 ^ M * 121 ^ m :=
      Nat.mul_lt_mul_of_pos_right (lt_two_pow_self M) h121_pos
    exact Nat.lt_trans hMlt h2M_121
  have h2pow_pos : 0 < 2 ^ (26 * M) := Nat.two_pow_pos (26 * M)
  have hmul_strict : M * (121 ^ m * 2 ^ (26 * M)) < 128 ^ m * 2 ^ (26 * M) := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right hM_121 h2pow_pos
  have hchain : (M * nonContractingCount (26 * M)) * 128 ^ m < 2 ^ (26 * M) * 128 ^ m := by
    calc
      (M * nonContractingCount (26 * M)) * 128 ^ m
          = M * (nonContractingCount (26 * M) * 128 ^ m) := by rw [Nat.mul_assoc]
      _ ≤ M * (121 ^ m * 2 ^ (26 * M)) := Nat.mul_le_mul_left M hdecay
      _ < 128 ^ m * 2 ^ (26 * M) := hmul_strict
      _ = 2 ^ (26 * M) * 128 ^ m := Nat.mul_comm _ _
  exact Nat.lt_of_mul_lt_mul_right hchain

/-! ### Finite-Modulus Incompleteness Theorem (The 2-Adic `-1` Obstruction) -/

private theorem pow3_pos (i : Nat) : 0 < 3 ^ i := by
  induction i with
  | zero => decide
  | succ j ih => rw [Nat.pow_succ]; omega

/-- Exact orbit of `2^K - 1` for the first `K` steps: `T^[i] (2^K - 1) = 3^i * 2^(K - i) - 1`. -/
theorem iter_T_all_ones (K i : Nat) (hi : i ≤ K) :
    iter T i (2 ^ K - 1) = 3 ^ i * 2 ^ (K - i) - 1 := by
  induction i with
  | zero => simp [iter]
  | succ i ih =>
    rw [iter_succ_right, ih (by omega)]
    have hsub : K - i = (K - (i + 1)) + 1 := by omega
    rw [hsub, Nat.pow_succ]
    have hpow2_pos : 0 < 2 ^ (K - (i + 1)) := Nat.two_pow_pos _
    have hpow3_pos : 0 < 3 ^ i := pow3_pos i
    have heven_mul : 3 ^ i * (2 ^ (K - (i + 1)) * 2) = 2 * (3 ^ i * 2 ^ (K - (i + 1))) := by
      calc
        3 ^ i * (2 ^ (K - (i + 1)) * 2) = (3 ^ i * 2 ^ (K - (i + 1))) * 2 := by rw [← Nat.mul_assoc]
        _ = 2 * (3 ^ i * 2 ^ (K - (i + 1))) := Nat.mul_comm _ _
    have hpos_prod : 1 ≤ 3 ^ i * 2 ^ (K - (i + 1)) := Nat.mul_pos hpow3_pos hpow2_pos
    rw [heven_mul]
    have hodd : (2 * (3 ^ i * 2 ^ (K - (i + 1))) - 1) % 2 = 1 := by omega
    rw [T_odd hodd, Nat.pow_succ]
    have h3assoc : 3 ^ i * 3 * 2 ^ (K - (i + 1)) = 3 * (3 ^ i * 2 ^ (K - (i + 1))) := by
      calc
        3 ^ i * 3 * 2 ^ (K - (i + 1)) = (3 * 3 ^ i) * 2 ^ (K - (i + 1)) := by rw [Nat.mul_comm (3 ^ i) 3]
        _ = 3 * (3 ^ i * 2 ^ (K - (i + 1))) := by rw [Nat.mul_assoc]
    rw [h3assoc]
    omega

/-- `2^K - 1` undergoes `K` consecutive odd steps, so `oddCount K (2^K - 1) = K`. -/
theorem oddCount_all_ones (K : Nat) : oddCount K (2 ^ K - 1) = K := by
  suffices ∀ i, i ≤ K → oddCount i (2 ^ K - 1) = i from this K (Nat.le_refl K)
  intro i hi
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [oddCount, ih (by omega)]
    rw [iter_T_all_ones K i (by omega)]
    have hsub : K - i = (K - (i + 1)) + 1 := by omega
    rw [hsub, Nat.pow_succ]
    have hpow2_pos : 0 < 2 ^ (K - (i + 1)) := Nat.two_pow_pos _
    have hpow3_pos : 0 < 3 ^ i := pow3_pos i
    have hpos_prod : 1 ≤ 3 ^ i * 2 ^ (K - (i + 1)) := Nat.mul_pos hpow3_pos hpow2_pos
    have heven_mul : 3 ^ i * (2 ^ (K - (i + 1)) * 2) = 2 * (3 ^ i * 2 ^ (K - (i + 1))) := by
      rw [← Nat.mul_assoc, Nat.mul_comm]
    rw [heven_mul]
    have hodd : (2 * (3 ^ i * 2 ^ (K - (i + 1))) - 1) % 2 = 1 := by omega
    simp [hodd]

/--
**Finite-Modulus Incompleteness Theorem**:
For *every* modulus depth `K : Nat`, at least one residue class modulo `2^K` fails to
contract (`nonContractingCount K ≥ 1`), explicitly witnessed by `2^K - 1` (the `K`-bit
truncation of the 2-adic fixed point `-1 ∈ ℤ₂`).
-/
theorem finite_modulus_incompleteness (K : Nat) :
    nonContractingCount K ≥ 1 := by
  unfold nonContractingCount
  have hpow : 0 < 2 ^ K := Nat.two_pow_pos K
  have hlt : 2 ^ K - 1 < 2 ^ K := by omega
  have hge := sumRange_ge_elem hlt (fun r => if 2 ^ K ≤ 3 ^ oddCount K r then 1 else 0)
  rw [oddCount_all_ones] at hge
  have h2le3 : 2 ^ K ≤ 3 ^ K := Nat.pow_le_pow_left (by decide : 2 ≤ 3) K
  simp only [h2le3, ↓reduceIte] at hge
  exact hge

end CollatzMoonshot
