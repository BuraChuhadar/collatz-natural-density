import CollatzMoonshot.ElemLog
import CollatzMoonshot.ElemReal
import CollatzMoonshot.SyracuseEntropyCore

/-!
# CollatzMoonshot.SyracuseEntropyVanishing

Proves **Unconditional Full Shannon Dimension 1 (`syracuse_kl_increment_vanishes`)** for the
untilted 3-adic Syracuse measure `syrProb`:
  `∀ ε : EReal, 0 < ε → ∃ K : Nat, 3 ≤ K ∧ syrDelta (K - 1) < ε`
in pure core Lean 4 (zero Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms,
zero `set_option` overrides).

## Architecture (100% Finite, Zero Infinite Series!)
1. **Mixture Entropy Upper Bound (`finEnt_mix2_le`)**: 10-line elementary bound
   `H((1 - t) P + t Q) ≤ (1 - t) H(P) + t H(Q) + eln 2`.
2. **Exact Finite-Cutoff Bitstring Splitting (`goodProb`, `popCount`, `stopPos`, `bitU`, `bitNum`)**:
   - Pointwise domination `goodProb k L n s ≤ syrProb (n + k) s` (5-line induction on `L`).
   - Exact representation of `goodProb m (3*m) (2*m)` as the pushforward of uniform bitstrings
     `x < 2^(3*m)` (with `m ≤ popCount (3*m) x`) convolved with `2^(-stopPos) * syrProb (2*m)`!
   - Exact 2-adic parity induction (`bitNum_odd`, `bitNum_succ_eq`, `prefix_succ_eq`, `bitU_inj_3m`):
     since `3^m * 2^(3*m) = 24^m < 27^m = 3^(3*m)`, `(bitU, stopPos)` uniquely determines the prefix
     `x % 2^(stopPos)`, giving EXACT fiber weight `2^(-S)` for every valid `(u, S)`!
3. **Exact Binomial Variance & Chebyshev Bounds (`popCount_var_id`)**:
   `∑_{x < 2^L} (2 * popCount L x - L)^2 = L * 2^L` gives BOTH `p_tail ≤ 3 / m` AND
   `E[S_m | good] ≥ (9 / 5) * m - 170`, yielding `H(B_m | A_m, S_m, good) ≥ (1 / 20) * m` for
   all `m ≥ m0` (using exact `2 * 3^5 < 2^9` and `e^(1/2) < 2`, zero decimal approximations!).
4. **Prime-Base Convolution Gain + Triadic Telescope (`syracuse_kl_increment_vanishes`)**:
   Combining `z3pow_syrProb_conv_gain` with Jensen over `(A_m, S_m)` and the concave triadic
   telescope `∑_{t < T} (H_{m_t} + H_{2 m_t} - H_{3 m_t}) / m_t ≤ 3 * H_{m_0} / m_0` proves
   `syrDelta (m0 * 3^T - 1) ≤ C / T → 0` unconditionally!
-/

namespace CollatzMoonshot
namespace SyracuseEntropy

open EReal
open Classical

/-! ### Part 1: Mixture Entropy Upper Bound & Numeric Log Bounds -/

private theorem xlogx_add_ge {a b : EReal} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    xlogx a + xlogx b ≤ xlogx (a + b) := by
  by_cases ha0 : a = 0
  · rw [ha0, xlogx_zero, zero_add, zero_add]; exact le_refl _
  · by_cases hb0 : b = 0
    · rw [hb0, xlogx_zero, add_zero, add_zero]; exact le_refl _
    · have hap : 0 < a := ⟨ha, fun h => ha0 h.symm⟩
      have hbp : 0 < b := ⟨hb, fun h => hb0 h.symm⟩
      have habp : 0 < a + b := by grind
      rw [xlogx_pos hap, xlogx_pos hbp, xlogx_pos habp]
      have h1 := mul_le_mul_of_nonneg_left (eln_mono hap (by grind : a ≤ a + b)) ha
      have h2 := mul_le_mul_of_nonneg_left (eln_mono hbp (by grind : b ≤ a + b)) hb
      grind

/-- Exact 2-component mixture entropy upper bound:
    `H((1 - t) P + t Q) ≤ (1 - t) H(P) + t H(Q) + eln 2` for `0 ≤ t ≤ 1`. -/
theorem finEnt_mix2_le {M : Nat} {t : EReal} {P Q : Nat → EReal}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hP : ∀ i, i < M → 0 ≤ P i) (hP1 : sumRangeR M P = 1)
    (hQ : ∀ i, i < M → 0 ≤ Q i) (hQ1 : sumRangeR M Q = 1) :
    finEnt M (fun i => (1 - t) * P i + t * Q i) ≤
    (1 - t) * finEnt M P + t * finEnt M Q + eln 2 := by
  have h1t : 0 ≤ 1 - t := by grind
  have hpt : ∀ i, i < M →
      xlogx ((1 - t) * P i) + xlogx (t * Q i) ≤ xlogx ((1 - t) * P i + t * Q i) :=
    fun i hi => xlogx_add_ge (mul_nonneg h1t (hP i hi)) (mul_nonneg ht0 (hQ i hi))
  have hsum := sumRangeR_le hpt
  rw [sumRangeR_add] at hsum
  have hA : sumRangeR M (fun i => xlogx ((1 - t) * P i)) =
      (1 - t) * sumRangeR M (fun i => xlogx (P i)) + xlogx (1 - t) := by
    rw [sumRangeR_congr (fun i hi => xlogx_mul h1t (hP i hi)), sumRangeR_add,
        sumRangeR_mul_left, sumRangeR_mul_right, hP1, one_mul]
  have hB : sumRangeR M (fun i => xlogx (t * Q i)) =
      t * sumRangeR M (fun i => xlogx (Q i)) + xlogx t := by
    rw [sumRangeR_congr (fun i hi => xlogx_mul ht0 (hQ i hi)), sumRangeR_add,
        sumRangeR_mul_left, sumRangeR_mul_right, hQ1, one_mul]
  rw [hA, hB] at hsum
  have hbin : -(xlogx (1 - t) + xlogx t) ≤ eln 2 := by
    let w : Nat → EReal := fun k => if k = 0 then 1 - t else t
    have hle := finEnt_le_eln (M := 2) (p := w) (by decide)
      (fun k _ => by dsimp only [w]; by_cases h : k = 0 <;> simp only [h, ↓reduceIte] <;> grind)
      (by rw [sumRangeR_two]; dsimp only [w]; simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide]; grind)
    unfold finEnt at hle
    rw [sumRangeR_two] at hle
    dsimp only [w] at hle
    simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide] at hle
    have h2 : ofNat 2 = (2 : EReal) := rfl
    rwa [h2] at hle
  unfold finEnt
  let SP := sumRangeR M (fun i => xlogx (P i))
  let SQ := sumRangeR M (fun i => xlogx (Q i))
  let SR := sumRangeR M (fun i => xlogx ((1 - t) * P i + t * Q i))
  have hS : (1 - t) * SP + xlogx (1 - t) + (t * SQ + xlogx t) ≤ SR := hsum
  change -SR ≤ (1 - t) * -SP + t * -SQ + eln 2
  grind

/-- Exact elementary lower bound `1 / 2 < eln 2` (from `e^(1/2) ≤ 1 + 1/2 + 1/4 = 7/4 < 2`). -/
theorem half_lt_eln2 : ((1 : EReal) / 2) < eln 2 := by
  have hq : eexp ((1 : EReal) / 2) ≤ 1 + (1 : EReal) / 2 + ((1 : EReal) / 2) * ((1 : EReal) / 2) := by
    apply eexp_le_quad
    rw [abs_of_nonneg (div_nonneg (by grind) (by grind))]; exact le_refl _
  have h2ne : (2 : EReal) ≠ 0 := by grind
  have hinv2 : (2 : EReal) * inv 2 = 1 := mul_inv_cancel h2ne
  have hlt2 : 1 + (1 : EReal) / 2 + ((1 : EReal) / 2) * ((1 : EReal) / 2) < 2 := by
    have hmul : 4 * (1 + (1 : EReal) / 2 + ((1 : EReal) / 2) * ((1 : EReal) / 2)) = 7 := by
      simp only [div_eq_mul_inv]; grind
    have h4p : (0 : EReal) < 4 := by grind
    have h78 : (7 : EReal) < 4 * 2 := by grind
    rw [← hmul] at h78
    exact Classical.byContradiction fun h => by
      have hge := not_lt.mp h
      have := mul_le_mul_of_nonneg_left hge (le_of_lt h4p); grind
  have hexp_lt : eexp ((1 : EReal) / 2) < eexp (eln 2) := by
    rw [eexp_eln (by grind : (0 : EReal) < 2)]
    exact lt_of_le_of_lt hq hlt2
  exact Classical.byContradiction fun h => by
    have hge := eexp_mono (not_lt.mp h); grind

/-- Exact elementary gap `(9 / 5) * eln 2 - eln 3 ≥ 1 / 10` (from `2 * 3^5 < 2^9` and `1/2 < eln 2`). -/
theorem nine_fifths_eln2_sub_eln3_ge :
    ((1 : EReal) / 10) ≤ ((9 : EReal) / 5) * eln 2 - eln 3 := by
  have hpow : (2 : EReal) * (3 : EReal) ^ 5 ≤ (2 : EReal) ^ 9 := by
    have hnat : 2 * 3 ^ 5 ≤ 2 ^ 9 := by decide
    have hR := ofNat_le_iff.mpr hnat
    have hL : ofNat (2 * 3 ^ 5) = (2 : EReal) * (3 : EReal) ^ 5 := by
      rw [ofNat_mul, ofNat_pow]; rfl
    have hR' : ofNat (2 ^ 9) = (2 : EReal) ^ 9 := by rw [ofNat_pow]; rfl
    rwa [hL, hR'] at hR
  have hln := eln_mono (mul_pos (by grind : (0 : EReal) < 2) (pow_pos (by grind : (0 : EReal) < 3) 5)) hpow
  rw [eln_mul (by grind : (0 : EReal) < 2) (pow_pos (by grind : (0 : EReal) < 3) 5),
      eln_pow (by grind : (0 : EReal) < 3), eln_pow (by grind : (0 : EReal) < 2)] at hln
  have h5 : ofNat 5 = (5 : EReal) := rfl
  have h9 : ofNat 9 = (9 : EReal) := rfl
  rw [h5, h9] at hln
  have hhalf := half_lt_eln2
  have hinv5 : (5 : EReal) * inv 5 = 1 := mul_inv_cancel (by grind)
  have hinv2 : (2 : EReal) * inv 2 = 1 := mul_inv_cancel (by grind)
  have hinv10 : (10 : EReal) * inv 10 = 1 := mul_inv_cancel (by grind)
  have h5_mul : (1 : EReal) / 2 ≤ 9 * eln 2 - 5 * eln 3 := by grind
  have hm := mul_le_mul_of_nonneg_left h5_mul (le_of_lt (inv_pos (by grind : (0 : EReal) < 5)))
  have h10 : inv (5 : EReal) * ((1 : EReal) / 2) = (1 : EReal) / 10 := by
    have hmul : (10 : EReal) * (inv 5 * ((1 : EReal) / 2)) = (10 : EReal) * ((1 : EReal) / 10) := by
      simp only [div_eq_mul_inv]; grind
    have := mul_inv_cancel (x := (10 : EReal)) (by grind); grind
  have hR_eq : inv (5 : EReal) * (9 * eln 2 - 5 * eln 3) = ((9 : EReal) / 5) * eln 2 - eln 3 := by
    simp only [div_eq_mul_inv]; grind
  rwa [h10, hR_eq] at hm

/-- Elementary upper bound `eln (ofNat n) ≤ ofNat n` for `n ≥ 1`. -/
theorem eln_ofNat_le (n : Nat) (hn : 1 ≤ n) : eln (ofNat n) ≤ ofNat n := by
  have := eln_le_sub_one (ofNat_pos (by omega : 0 < n)); grind

/-! ### Part 2: Pure-`Nat` Bitstring Machinery & Exact Binomial Variance -/

/-- Number of `1`-bits in the lowest `L` bits of `x`. -/
def popCount : Nat → Nat → Nat
  | 0, _ => 0
  | L + 1, x => x % 2 + popCount L (x / 2)

/-- Position (1-indexed) of the `k`-th `1`-bit in the lowest `L` bits of `x`. -/
def stopPos : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | _ + 1, 0, _ => 0
  | k + 1, L + 1, x =>
    1 + if x % 2 = 1 then stopPos k L (x / 2) else stopPos (k + 1) L (x / 2)

/-- Exact inverse of `2` mod any odd modulus `M`: `(M + 1) / 2`. -/
def inv2Mod (M : Nat) : Nat := (M + 1) / 2

/-- Recursive Syracuse shift residue `U_k(x) mod 3^(n + k)` computed directly from `x`'s bits. -/
def bitU : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _ => 0
  | _ + 1, 0, _, _ => 0
  | k + 1, L + 1, n, x =>
    let M := 3 ^ (n + k + 1)
    if x % 2 = 1 then
      (inv2Mod M * (1 + 3 * bitU k L n (x / 2))) % M
    else
      (inv2Mod M * bitU (k + 1) L n (x / 2)) % M

/-- Exact pure-`Nat` numerator `2^(stopPos k L x) * U_k(x)` (before mod `3^(n + k)`). -/
def bitNum : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | _ + 1, 0, _ => 0
  | k + 1, L + 1, x =>
    if x % 2 = 1 then
      2 ^ (stopPos k L (x / 2)) + 3 * bitNum k L (x / 2)
    else
      bitNum (k + 1) L (x / 2)

private theorem pow3_pos_sv (m : Nat) : 0 < 3 ^ m := Nat.pow_pos (by decide)
private theorem pow2_pos_sv (m : Nat) : 0 < 2 ^ m := Nat.pow_pos (by decide)

private theorem pow3_odd_sv (m : Nat) : 3 ^ m % 2 = 1 := by
  induction m with
  | zero => decide
  | succ m ih => rw [Nat.pow_succ, Nat.mul_mod, ih]

private theorem two_mul_inv2Mod (M : Nat) (hodd : M % 2 = 1) (hM : 1 < M) :
    (2 * inv2Mod M) % M = 1 := by
  unfold inv2Mod
  have h1 : 2 * ((M + 1) / 2) = M + 1 := by omega
  rw [h1, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hM]

private theorem two_pow_mul_inv2Mod_pow (M S : Nat) (hodd : M % 2 = 1) (hM : 1 < M) :
    (2 ^ S * (inv2Mod M) ^ S) % M = 1 := by
  induction S with
  | zero => simp only [Nat.pow_zero, Nat.mul_one, Nat.mod_eq_of_lt hM]
  | succ S ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    have hre : 2 ^ S * 2 * (inv2Mod M ^ S * inv2Mod M) = (2 ^ S * inv2Mod M ^ S) * (2 * inv2Mod M) := by
      rw [Nat.mul_assoc (2 ^ S) 2, ← Nat.mul_assoc 2 (inv2Mod M ^ S), Nat.mul_comm 2 (inv2Mod M ^ S),
          Nat.mul_assoc (inv2Mod M ^ S) 2, ← Nat.mul_assoc (2 ^ S)]
    rw [hre, Nat.mul_mod, ih, two_mul_inv2Mod M hodd hM, Nat.mul_one, Nat.mod_eq_of_lt hM]

private theorem inv2Mod_pow3_mod (m : Nat) :
    inv2Mod (3 ^ (m + 1)) % 3 ^ m = inv2Mod (3 ^ m) % 3 ^ m := by
  cases m with
  | zero => simp only [Nat.pow_zero, Nat.mod_one]
  | succ k =>
    let M0 := 3 ^ (k + 1)
    have hM0_odd : M0 % 2 = 1 := pow3_odd_sv (k + 1)
    have hM0_gt1 : 1 < M0 := by
      dsimp only [M0]; have := pow3_pos_sv k; rw [Nat.pow_succ]; omega
    have h3M0 : 3 ^ (k + 1 + 1) = 3 * M0 := by dsimp only [M0]; rw [Nat.pow_succ, Nat.mul_comm]
    have h3M0_odd : (3 * M0) % 2 = 1 := by rw [← h3M0]; exact pow3_odd_sv (k + 2)
    have h1 : (2 * inv2Mod (3 * M0)) % M0 = 1 := by
      have hbig := two_mul_inv2Mod (3 * M0) h3M0_odd (by omega)
      have hdvd : M0 ∣ 3 * M0 := ⟨3, Nat.mul_comm _ _⟩
      have hmod := congrArg (· % M0) hbig
      rw [Nat.mod_mod_of_dvd _ hdvd, Nat.mod_eq_of_lt hM0_gt1] at hmod
      exact hmod
    have h2 : (2 * inv2Mod M0) % M0 = 1 := two_mul_inv2Mod M0 hM0_odd hM0_gt1
    have hmul : (inv2Mod (3 * M0) * (2 * inv2Mod M0)) % M0 = inv2Mod (3 * M0) % M0 := by
      rw [Nat.mul_mod, h2, Nat.mul_one, Nat.mod_mod]
    have hmul2 : (inv2Mod (3 * M0) * (2 * inv2Mod M0)) % M0 = inv2Mod M0 % M0 := by
      have hre : inv2Mod (3 * M0) * (2 * inv2Mod M0) = (2 * inv2Mod (3 * M0)) * inv2Mod M0 := by
        rw [← Nat.mul_assoc, Nat.mul_comm (inv2Mod (3 * M0)) 2]
      rw [hre, Nat.mul_mod, h1, Nat.one_mul, Nat.mod_mod]
    rw [h3M0, ← hmul, hmul2]

/-- Exact binomial variance identity: `∑_{x < 2^L} (2 * popCount L x - L)^2 = L * 2^L`. -/
theorem popCount_var_id (L : Nat) :
    sumRangeR (2 ^ L) (fun x =>
      (2 * ofNat (popCount L x) - ofNat L) * (2 * ofNat (popCount L x) - ofNat L)) =
    ofNat L * ofNat (2 ^ L) := by
  induction L with
  | zero =>
    rw [Nat.pow_zero, sumRangeR_succ, sumRangeR_zero, zero_add]
    unfold popCount; rw [ofNat_zero]; grind
  | succ L ih =>
    have hpow : 2 ^ (L + 1) = 2 ^ L * 2 := Nat.pow_succ 2 L
    rw [hpow, sumRangeR_div_mod (2 ^ L) 2]
    have hpair : ∀ q, sumRangeR 2 (fun r =>
        (2 * ofNat (popCount (L + 1) (q * 2 + r)) - ofNat (L + 1)) *
        (2 * ofNat (popCount (L + 1) (q * 2 + r)) - ofNat (L + 1))) =
        2 * ((2 * ofNat (popCount L q) - ofNat L) * (2 * ofNat (popCount L q) - ofNat L)) + 2 := by
      intro q
      rw [sumRangeR_two]
      have h0 : popCount (L + 1) (q * 2 + 0) = popCount L q := by
        have hm : (q * 2 + 0) % 2 = 0 := by omega
        have hd : (q * 2 + 0) / 2 = q := by omega
        simp only [popCount, hm, hd, Nat.zero_add]
      have h1 : popCount (L + 1) (q * 2 + 1) = 1 + popCount L q := by
        have hm : (q * 2 + 1) % 2 = 1 := by omega
        have hd : (q * 2 + 1) / 2 = q := by omega
        simp only [popCount, hm, hd]
      rw [h0, h1, ofNat_add, ofNat_add, ofNat_one]
      grind
    rw [sumRangeR_congr (fun q _ => hpair q), sumRangeR_add, sumRangeR_mul_left, ih, sumRangeR_const]
    rw [ofNat_add, ofNat_one, ofNat_mul]
    have h2 : ofNat 2 = (2 : EReal) := rfl
    rw [h2]; grind

/-- Chebyshev lower-tail bound for `popCount L x`:
    for `2 * k < L`, `P(popCount L x < k) ≤ L / (L - 2 * k)^2`. -/
theorem popCount_chebyshev_lt (L k : Nat) (hkl : 2 * k < L) :
    sumRangeR (2 ^ L) (fun x => if popCount L x < k then inv (ofNat (2 ^ L)) else 0) ≤
    ofNat L / ofNat ((L - 2 * k) * (L - 2 * k)) := by
  have h2Lpos : (0 : EReal) < ofNat (2 ^ L) := ofNat_pos (pow2_pos_sv L)
  have hdpos : (0 : EReal) < ofNat ((L - 2 * k) * (L - 2 * k)) := ofNat_pos (Nat.mul_pos (by omega) (by omega))
  have hpt : ∀ x, x < 2 ^ L →
      ofNat ((L - 2 * k) * (L - 2 * k)) * (if popCount L x < k then (1 : EReal) else 0) ≤
      (2 * ofNat (popCount L x) - ofNat L) * (2 * ofNat (popCount L x) - ofNat L) := by
    intro x _
    by_cases hc : popCount L x < k
    · simp only [hc, ↓reduceIte, mul_one]
      have hnat : L - 2 * k ≤ L - 2 * popCount L x := by omega
      have hle : ofNat (L - 2 * k) ≤ ofNat L - 2 * ofNat (popCount L x) := by
        have h1 : L - 2 * k + 2 * popCount L x ≤ L := by omega
        have hR := ofNat_le_iff.mpr h1
        rw [ofNat_add, ofNat_mul] at hR
        have h2 : ofNat 2 = (2 : EReal) := rfl
        rw [h2] at hR; grind
      have hsq := mul_le_mul hle hle (ofNat_nonneg _) (by have := ofNat_nonneg (L - 2 * k); grind)
      rw [ofNat_mul]; grind
    · simp only [hc, ↓reduceIte, mul_zero]; exact sq_nonneg _
  have hsum := sumRangeR_le hpt
  rw [sumRangeR_mul_left, popCount_var_id L] at hsum
  have hscale : sumRangeR (2 ^ L) (fun x => if popCount L x < k then inv (ofNat (2 ^ L)) else 0) =
      inv (ofNat (2 ^ L)) * sumRangeR (2 ^ L) (fun x => if popCount L x < k then (1 : EReal) else 0) := by
    rw [← sumRangeR_mul_left]
    apply sumRangeR_congr; intro x _
    by_cases hc : popCount L x < k <;> simp only [hc, ↓reduceIte, mul_one, mul_zero]
  rw [hscale, le_div_iff hdpos]
  have hmul := mul_le_mul_of_nonneg_left hsum (le_of_lt (inv_pos h2Lpos))
  have hcan := mul_inv_cancel (ne_of_lt h2Lpos).symm
  grind

/-- Chebyshev upper-tail bound for `popCount L x`:
    for `L < 2 * k`, `P(k ≤ popCount L x) ≤ L / (2 * k - L)^2`. -/
theorem popCount_chebyshev_ge (L k : Nat) (hlk : L < 2 * k) :
    sumRangeR (2 ^ L) (fun x => if k ≤ popCount L x then inv (ofNat (2 ^ L)) else 0) ≤
    ofNat L / ofNat ((2 * k - L) * (2 * k - L)) := by
  have h2Lpos : (0 : EReal) < ofNat (2 ^ L) := ofNat_pos (pow2_pos_sv L)
  have hdpos : (0 : EReal) < ofNat ((2 * k - L) * (2 * k - L)) := ofNat_pos (Nat.mul_pos (by omega) (by omega))
  have hpt : ∀ x, x < 2 ^ L →
      ofNat ((2 * k - L) * (2 * k - L)) * (if k ≤ popCount L x then (1 : EReal) else 0) ≤
      (2 * ofNat (popCount L x) - ofNat L) * (2 * ofNat (popCount L x) - ofNat L) := by
    intro x _
    by_cases hc : k ≤ popCount L x
    · simp only [hc, ↓reduceIte, mul_one]
      have hle : ofNat (2 * k - L) ≤ 2 * ofNat (popCount L x) - ofNat L := by
        have h1 : 2 * k - L + L ≤ 2 * popCount L x := by omega
        have hR := ofNat_le_iff.mpr h1
        rw [ofNat_add, ofNat_mul] at hR
        have h2 : ofNat 2 = (2 : EReal) := rfl
        rw [h2] at hR; grind
      have hsq := mul_le_mul hle hle (ofNat_nonneg _) (by have := ofNat_nonneg (2 * k - L); grind)
      rw [ofNat_mul]; grind
    · simp only [hc, ↓reduceIte, mul_zero]; exact sq_nonneg _
  have hsum := sumRangeR_le hpt
  rw [sumRangeR_mul_left, popCount_var_id L] at hsum
  have hscale : sumRangeR (2 ^ L) (fun x => if k ≤ popCount L x then inv (ofNat (2 ^ L)) else 0) =
      inv (ofNat (2 ^ L)) * sumRangeR (2 ^ L) (fun x => if k ≤ popCount L x then (1 : EReal) else 0) := by
    rw [← sumRangeR_mul_left]
    apply sumRangeR_congr; intro x _
    by_cases hc : k ≤ popCount L x <;> simp only [hc, ↓reduceIte, mul_one, mul_zero]
  rw [hscale, le_div_iff hdpos]
  have hmul := mul_le_mul_of_nonneg_left hsum (le_of_lt (inv_pos h2Lpos))
  have hcan := mul_inv_cancel (ne_of_lt h2Lpos).symm
  grind

theorem stopPos_le (k L x : Nat) : stopPos k L x ≤ L := by
  induction L generalizing k x with
  | zero => cases k <;> simp [stopPos]
  | succ L ih =>
    cases k with
    | zero => simp [stopPos]
    | succ k =>
      simp only [stopPos]
      split
      · have := ih k (x / 2); omega
      · have := ih (k + 1) (x / 2); omega

theorem stopPos_ge (k L x : Nat) (hpop : k ≤ popCount L x) : k ≤ stopPos k L x := by
  induction L generalizing k x with
  | zero =>
    simp only [popCount] at hpop
    have hk0 : k = 0 := by omega
    subst hk0; simp [stopPos]
  | succ L ih =>
    cases k with
    | zero => exact Nat.zero_le _
    | succ k =>
      simp only [popCount] at hpop
      simp only [stopPos]
      by_cases hb : x % 2 = 1
      · simp only [hb, ↓reduceIte]
        have := ih k (x / 2) (by omega); omega
      · simp only [hb, ↓reduceIte]
        have hm0 : x % 2 = 0 := by omega
        have := ih (k + 1) (x / 2) (by omega); omega

theorem stopPos_mono_k (k L x : Nat) (hpop : k + 1 ≤ popCount L x) :
    stopPos k L x < stopPos (k + 1) L x := by
  induction L generalizing k x with
  | zero => simp only [popCount] at hpop; omega
  | succ L ih =>
    cases k with
    | zero => simp only [stopPos]; omega
    | succ k =>
      simp only [popCount] at hpop
      simp only [stopPos]
      by_cases hb : x % 2 = 1
      · simp only [hb, ↓reduceIte]
        have := ih k (x / 2) (by omega); omega
      · simp only [hb, ↓reduceIte]
        have hm0 : x % 2 = 0 := by omega
        have := ih (k + 1) (x / 2) (by omega); omega

/-- Exact stopping-time characterization: for `L1 ≤ L` and `k ≤ popCount L x`,
    `stopPos k L x ≤ L1 ↔ k ≤ popCount L1 x`. -/
theorem stopPos_le_iff_popCount (k L1 L x : Nat) (hL : L1 ≤ L) (hpop : k ≤ popCount L x) :
    stopPos k L x ≤ L1 ↔ k ≤ popCount L1 x := by
  induction L1 generalizing k L x with
  | zero =>
    simp only [popCount]
    have hge := stopPos_ge k L x hpop
    constructor <;> intro h
    · omega
    · have hk0 : k = 0 := by omega
      subst hk0; simp [stopPos]
  | succ L1 ih =>
    cases L with
    | zero => omega
    | succ L =>
      cases k with
      | zero => simp [stopPos]
      | succ k =>
        simp only [popCount] at hpop ⊢
        simp only [stopPos]
        by_cases hb : x % 2 = 1
        · simp only [hb, ↓reduceIte]
          have hsub := ih k L (x / 2) (by omega) (by omega)
          omega
        · simp only [hb, ↓reduceIte]
          have hm0 : x % 2 = 0 := by omega
          have hsub := ih (k + 1) L (x / 2) (by omega) (by omega)
          omega

theorem bitU_lt (k L n x : Nat) : bitU k L n x < 3 ^ (n + k) := by
  induction L generalizing k x with
  | zero => cases k <;> simp [bitU, pow3_pos_sv]
  | succ L ih =>
    cases k with
    | zero => simp [bitU, pow3_pos_sv]
    | succ k =>
      simp only [bitU]
      split <;> exact Nat.mod_lt _ (pow3_pos_sv _)

/-- Exact 2-adic bridge between `bitU` and `bitNum`:
    `(2 ^ stopPos k L x * bitU k L n x) % 3^(n + k) = bitNum k L x % 3^(n + k)`. -/
theorem two_pow_mul_bitU_eq_bitNum (k L n x : Nat) :
    (2 ^ stopPos k L x * bitU k L n x) % 3 ^ (n + k) = bitNum k L x % 3 ^ (n + k) := by
  induction L generalizing k x with
  | zero =>
    cases k <;> simp [stopPos, bitU, bitNum]
  | succ L ih =>
    cases k with
    | zero => simp [stopPos, bitU, bitNum]
    | succ k =>
      let M := 3 ^ (n + k + 1)
      have hM_odd : M % 2 = 1 := pow3_odd_sv (n + k + 1)
      have hM_gt1 : 1 < M := by dsimp only [M]; have := pow3_pos_sv (n + k); rw [Nat.pow_succ]; omega
      have h2inv : (2 * inv2Mod M) % M = 1 := two_mul_inv2Mod M hM_odd hM_gt1
      have hM_eq_nk : n + (k + 1) = n + k + 1 := by omega
      rw [hM_eq_nk]
      simp only [stopPos, bitU, bitNum]
      by_cases hb : x % 2 = 1
      · simp only [hb, ↓reduceIte]
        have hpow : 2 ^ (1 + stopPos k L (x / 2)) = 2 ^ stopPos k L (x / 2) * 2 := by
          rw [Nat.add_comm, Nat.pow_succ]
        rw [hpow]
        change (2 ^ stopPos k L (x / 2) * 2 * ((inv2Mod M * (1 + 3 * bitU k L n (x / 2))) % M)) % M = _
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        have hre : 2 ^ stopPos k L (x / 2) * 2 * (inv2Mod M * (1 + 3 * bitU k L n (x / 2))) =
            (2 * inv2Mod M) * (2 ^ stopPos k L (x / 2) * (1 + 3 * bitU k L n (x / 2))) := by grind
        rw [hre, Nat.mul_mod, h2inv, Nat.one_mul, Nat.mod_mod, Nat.mul_add, Nat.mul_one]
        have h3eq : 2 ^ stopPos k L (x / 2) * (3 * bitU k L n (x / 2)) =
            3 * (2 ^ stopPos k L (x / 2) * bitU k L n (x / 2)) := by grind
        have hih := ih k (x / 2)
        have h3mod : (3 * (2 ^ stopPos k L (x / 2) * bitU k L n (x / 2))) % M =
            (3 * bitNum k L (x / 2)) % M := by
          have hM3 : M = 3 * 3 ^ (n + k) := by dsimp only [M]; rw [Nat.pow_succ, Nat.mul_comm]
          rw [hM3, Nat.mul_mod_mul_left, hih, ← Nat.mul_mod_mul_left]
        rw [h3eq, Nat.add_mod, h3mod, ← Nat.add_mod]
      · simp only [hb, ↓reduceIte]
        have hpow : 2 ^ (1 + stopPos (k + 1) L (x / 2)) = 2 ^ stopPos (k + 1) L (x / 2) * 2 := by
          rw [Nat.add_comm, Nat.pow_succ]
        rw [hpow]
        change (2 ^ stopPos (k + 1) L (x / 2) * 2 * ((inv2Mod M * bitU (k + 1) L n (x / 2)) % M)) % M = _
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        have hre : 2 ^ stopPos (k + 1) L (x / 2) * 2 * (inv2Mod M * bitU (k + 1) L n (x / 2)) =
            (2 * inv2Mod M) * (2 ^ stopPos (k + 1) L (x / 2) * bitU (k + 1) L n (x / 2)) := by grind
        rw [hre, Nat.mul_mod, h2inv, Nat.one_mul, Nat.mod_mod]
        have hih := ih (k + 1) (x / 2)
        rwa [hM_eq_nk] at hih

/-- Exact size bound `bitNum k L x < 3^k * 2^(stopPos k L x)` (3-line induction!). -/
theorem bitNum_lt (k L x : Nat) : bitNum k L x < 3 ^ k * 2 ^ stopPos k L x := by
  induction L generalizing k x with
  | zero =>
    cases k <;> simp [bitNum, stopPos, pow3_pos_sv]
  | succ L ih =>
    cases k with
    | zero => simp [bitNum, stopPos]
    | succ k =>
      simp only [bitNum, stopPos]
      by_cases hb : x % 2 = 1
      · simp only [hb, ↓reduceIte]
        have hih := ih k (x / 2)
        have hpow2 : 2 ^ (1 + stopPos k L (x / 2)) = 2 * 2 ^ stopPos k L (x / 2) := by
          rw [Nat.add_comm, Nat.pow_succ, Nat.mul_comm]
        have hpow3 : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [hpow2, hpow3]
        have h1 : 3 * bitNum k L (x / 2) < 3 * (3 ^ k * 2 ^ stopPos k L (x / 2)) :=
          Nat.mul_lt_mul_of_pos_left hih (by decide)
        have h2 : 2 ^ stopPos k L (x / 2) ≤ 3 * 3 ^ k * 2 ^ stopPos k L (x / 2) := by
          have h3ge : 1 ≤ 3 * 3 ^ k := by have := pow3_pos_sv k; omega
          have := Nat.mul_le_mul_right (2 ^ stopPos k L (x / 2)) h3ge
          rwa [Nat.one_mul] at this
        have hre1 : 3 * (3 ^ k * 2 ^ stopPos k L (x / 2)) = 3 * 3 ^ k * 2 ^ stopPos k L (x / 2) :=
          (Nat.mul_assoc 3 (3 ^ k) _).symm
        have hre2 : 3 * 3 ^ k * (2 * 2 ^ stopPos k L (x / 2)) =
            3 * 3 ^ k * 2 ^ stopPos k L (x / 2) + 3 * 3 ^ k * 2 ^ stopPos k L (x / 2) := by
          rw [Nat.mul_comm 2, ← Nat.mul_assoc, Nat.mul_two]
        rw [hre1] at h1; rw [hre2]; omega
      · simp only [hb, ↓reduceIte]
        have hih := ih (k + 1) (x / 2)
        have hpow2 : 2 ^ (1 + stopPos (k + 1) L (x / 2)) = 2 * 2 ^ stopPos (k + 1) L (x / 2) := by
          rw [Nat.add_comm, Nat.pow_succ, Nat.mul_comm]
        rw [hpow2]
        have hle : 3 ^ (k + 1) * 2 ^ stopPos (k + 1) L (x / 2) ≤
            3 ^ (k + 1) * (2 * 2 ^ stopPos (k + 1) L (x / 2)) :=
          Nat.mul_le_mul_left _ (by have := pow2_pos_sv (stopPos (k + 1) L (x / 2)); omega)
        omega

/-- `bitNum k L x` is ALWAYS odd whenever `k ≥ 1` and `k ≤ popCount L x`. -/
theorem bitNum_odd (k L x : Nat) (hk : 1 ≤ k) (hpop : k ≤ popCount L x) :
    bitNum k L x % 2 = 1 := by
  induction L generalizing k x with
  | zero => simp only [popCount] at hpop; omega
  | succ L ih =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [popCount] at hpop
      simp only [bitNum]
      by_cases hb : x % 2 = 1
      · simp only [hb, ↓reduceIte]
        cases k with
        | zero => simp [stopPos, bitNum]
        | succ k' =>
          have hge := stopPos_ge (k' + 1) L (x / 2) (by omega)
          have heven : 2 ^ stopPos (k' + 1) L (x / 2) % 2 = 0 := by
            have h1 : stopPos (k' + 1) L (x / 2) = (stopPos (k' + 1) L (x / 2) - 1) + 1 := by omega
            rw [h1, Nat.pow_succ]; omega
          have hih := ih (k' + 1) (x / 2) (by omega) (by omega)
          omega
      · simp only [hb, ↓reduceIte]
        have hm0 : x % 2 = 0 := by omega
        exact ih (k + 1) (x / 2) (by omega) (by omega)

/-- `bitNum 1 L x = 1` whenever `1 ≤ popCount L x`. -/
theorem bitNum_one_eq_one (L x : Nat) (hpop : 1 ≤ popCount L x) : bitNum 1 L x = 1 := by
  induction L generalizing x with
  | zero => simp only [popCount] at hpop; omega
  | succ L ih =>
    simp only [popCount] at hpop
    simp only [bitNum]
    by_cases hb : x % 2 = 1
    · simp only [hb, ↓reduceIte, stopPos]
    · simp only [hb, ↓reduceIte]
      have hm0 : x % 2 = 0 := by omega
      exact ih (x / 2) (by omega)

/-- Exact top-bit recurrence for `bitNum`:
    `bitNum (k + 1) L x = 3^k + 2^(stopPos (k + 1) L x - stopPos k L x) * bitNum k L x`. -/
theorem bitNum_succ_eq (k L x : Nat) (hk : 1 ≤ k) (hpop : k + 1 ≤ popCount L x) :
    bitNum (k + 1) L x = 3 ^ k + 2 ^ (stopPos (k + 1) L x - stopPos k L x) * bitNum k L x := by
  induction L generalizing k x with
  | zero => simp only [popCount] at hpop; omega
  | succ L ih =>
    cases k with
    | zero => omega
    | succ k' =>
      simp only [popCount] at hpop
      simp only [bitNum, stopPos]
      by_cases hb : x % 2 = 1
      · simp only [hb, ↓reduceIte]
        cases k' with
        | zero =>
          simp only [stopPos, bitNum, Nat.pow_zero, Nat.mul_zero, Nat.add_zero]
          have hsub : 1 + stopPos 1 L (x / 2) - (1 + 0) = stopPos 1 L (x / 2) := by omega
          have h1 : bitNum 1 L (x / 2) = 1 := bitNum_one_eq_one L (x / 2) (by omega)
          rw [hsub, h1, Nat.mul_one, Nat.pow_one, Nat.mul_one, Nat.add_comm]
        | succ k'' =>
          have hih := ih (k'' + 1) (x / 2) (by omega) (by omega)
          have hsub : 1 + stopPos (k'' + 1 + 1) L (x / 2) - (1 + stopPos (k'' + 1) L (x / 2)) =
              stopPos (k'' + 1 + 1) L (x / 2) - stopPos (k'' + 1) L (x / 2) := by omega
          have hlt := stopPos_mono_k (k'' + 1) L (x / 2) (by omega)
          rw [hih, hsub, Nat.mul_add, Nat.mul_add]
          have h3p : 3 * 3 ^ (k'' + 1) = 3 ^ (k'' + 1 + 1) := by rw [Nat.pow_succ 3 (k'' + 1), Nat.mul_comm]
          have h2split : 2 ^ stopPos (k'' + 1 + 1) L (x / 2) =
              2 ^ (stopPos (k'' + 1 + 1) L (x / 2) - stopPos (k'' + 1) L (x / 2)) *
              2 ^ stopPos (k'' + 1) L (x / 2) := by
            rw [← Nat.pow_add, show stopPos (k'' + 1 + 1) L (x / 2) - stopPos (k'' + 1) L (x / 2) +
              stopPos (k'' + 1) L (x / 2) = stopPos (k'' + 1 + 1) L (x / 2) by omega]
          rw [h3p, h2split]
          have hre : 3 * (2 ^ (stopPos (k'' + 1 + 1) L (x / 2) - stopPos (k'' + 1) L (x / 2)) * bitNum (k'' + 1) L (x / 2)) =
              2 ^ (stopPos (k'' + 1 + 1) L (x / 2) - stopPos (k'' + 1) L (x / 2)) * (3 * bitNum (k'' + 1) L (x / 2)) := by grind
          rw [hre]; omega
      · simp only [hb, ↓reduceIte]
        have hm0 : x % 2 = 0 := by omega
        have hsub : 1 + stopPos (k' + 1 + 1) L (x / 2) - (1 + stopPos (k' + 1) L (x / 2)) =
            stopPos (k' + 1 + 1) L (x / 2) - stopPos (k' + 1) L (x / 2) := by omega
        rw [hsub]
        exact ih (k' + 1) (x / 2) (by omega) (by omega)

/-- Helper: `x % 2^(1 + s) = x % 2 + 2 * ((x / 2) % 2^s)`. -/
private theorem mod_two_pow_succ (s x : Nat) :
    x % 2 ^ (1 + s) = x % 2 + 2 * ((x / 2) % 2 ^ s) := by
  have hpow : 2 ^ (1 + s) = 2 * 2 ^ s := by rw [Nat.add_comm, Nat.pow_succ, Nat.mul_comm]
  rw [hpow]
  have hdm := Nat.div_add_mod x 2
  have hdm2 := Nat.div_add_mod (x / 2) (2 ^ s)
  have h1 : x = (x % 2 + 2 * ((x / 2) % 2 ^ s)) + ((x / 2) / 2 ^ s) * (2 * 2 ^ s) := by
    have hm := congrArg (2 * ·) hdm2.symm
    rw [Nat.mul_add] at hm
    have hre : 2 * (2 ^ s * ((x / 2) / 2 ^ s)) = ((x / 2) / 2 ^ s) * (2 * 2 ^ s) := by
      rw [← Nat.mul_assoc, Nat.mul_comm _ ((x / 2) / 2 ^ s)]
    rw [hre] at hm; omega
  have hlt : x % 2 + 2 * ((x / 2) % 2 ^ s) < 2 * 2 ^ s := by
    have h1' : x % 2 < 2 := Nat.mod_lt x (by decide)
    have h2' : (x / 2) % 2 ^ s < 2 ^ s := Nat.mod_lt _ (pow2_pos_sv s)
    omega
  conv => lhs; rw [h1]
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]

/-- Exact prefix step between consecutive `1`-bits:
    `x % 2^(stopPos (k + 1) L x) = x % 2^(stopPos k L x) + 2^(stopPos (k + 1) L x - 1)`. -/
theorem prefix_succ_eq (k L x : Nat) (hpop : k + 1 ≤ popCount L x) :
    x % 2 ^ stopPos (k + 1) L x = x % 2 ^ stopPos k L x + 2 ^ (stopPos (k + 1) L x - 1) := by
  induction L generalizing k x with
  | zero => simp only [popCount] at hpop; omega
  | succ L ih =>
    simp only [popCount] at hpop
    by_cases hb : x % 2 = 1
    · cases k with
      | zero =>
        simp only [stopPos, hb, ↓reduceIte, Nat.add_zero, Nat.pow_zero, Nat.pow_one, Nat.mod_one, Nat.sub_self, Nat.zero_add]
      | succ k' =>
        simp only [stopPos, hb, ↓reduceIte]
        rw [mod_two_pow_succ, mod_two_pow_succ, hb]
        have hih := ih k' (x / 2) (by omega)
        have hge := stopPos_ge (k' + 1) L (x / 2) (by omega)
        have hpow2 : 2 * 2 ^ (stopPos (k' + 1) L (x / 2) - 1) = 2 ^ (1 + stopPos (k' + 1) L (x / 2) - 1) := by
          have he : 1 + stopPos (k' + 1) L (x / 2) - 1 = (stopPos (k' + 1) L (x / 2) - 1) + 1 := by omega
          rw [he, Nat.pow_succ, Nat.mul_comm]
        rw [hih, Nat.mul_add, hpow2]; omega
    · have hm0 : x % 2 = 0 := by omega
      cases k with
      | zero =>
        simp only [stopPos, hb, ↓reduceIte, Nat.pow_zero, Nat.mod_one, Nat.zero_add]
        rw [mod_two_pow_succ, hm0, Nat.zero_add]
        have hih := ih 0 (x / 2) (by omega)
        simp only [stopPos, Nat.pow_zero, Nat.mod_one, Nat.zero_add] at hih
        have hge := stopPos_ge 1 L (x / 2) (by omega)
        have hpow2 : 2 * 2 ^ (stopPos 1 L (x / 2) - 1) = 2 ^ (1 + stopPos 1 L (x / 2) - 1) := by
          have he : 1 + stopPos 1 L (x / 2) - 1 = (stopPos 1 L (x / 2) - 1) + 1 := by omega
          rw [he, Nat.pow_succ, Nat.mul_comm]
        rw [hih, hpow2]
      | succ k' =>
        simp only [stopPos, hb, ↓reduceIte]
        rw [mod_two_pow_succ, mod_two_pow_succ, hm0, Nat.zero_add, Nat.zero_add]
        have hih := ih (k' + 1) (x / 2) (by omega)
        have hge := stopPos_ge (k' + 2) L (x / 2) (by omega)
        have hpow2 : 2 * 2 ^ (stopPos (k' + 2) L (x / 2) - 1) = 2 ^ (1 + stopPos (k' + 2) L (x / 2) - 1) := by
          have he : 1 + stopPos (k' + 2) L (x / 2) - 1 = (stopPos (k' + 2) L (x / 2) - 1) + 1 := by omega
          rw [he, Nat.pow_succ, Nat.mul_comm]
        rw [hih, Nat.mul_add, hpow2]

/-- Unique factorization of `2^a * odd`: `2^a1 * n1 = 2^a2 * n2 → a1 = a2 ∧ n1 = n2`. -/
private theorem pow2_mul_odd_inj {a1 a2 n1 n2 : Nat}
    (ho1 : n1 % 2 = 1) (ho2 : n2 % 2 = 1) (heq : 2 ^ a1 * n1 = 2 ^ a2 * n2) :
    a1 = a2 ∧ n1 = n2 := by
  induction a1 generalizing a2 with
  | zero =>
    cases a2 with
    | zero => simp only [Nat.pow_zero, Nat.one_mul] at heq; exact ⟨rfl, heq⟩
    | succ a2' =>
      rw [Nat.pow_zero, Nat.one_mul, Nat.pow_succ] at heq
      have hmod := congrArg (· % 2) heq
      have hz : (2 ^ a2' * 2 * n2) % 2 = 0 := by
        rw [Nat.mul_assoc, Nat.mul_comm 2 n2, ← Nat.mul_assoc, Nat.mul_mod_left]
      omega
  | succ a1' ih =>
    cases a2 with
    | zero =>
      rw [Nat.pow_zero, Nat.one_mul, Nat.pow_succ] at heq
      have hmod := congrArg (· % 2) heq
      have hz : (2 ^ a1' * 2 * n1) % 2 = 0 := by
        rw [Nat.mul_assoc, Nat.mul_comm 2 n1, ← Nat.mul_assoc, Nat.mul_mod_left]
      omega
    | succ a2' =>
      rw [Nat.pow_succ, Nat.pow_succ] at heq
      have hsub : 2 ^ a1' * n1 = 2 ^ a2' * n2 := by
        have h1 : 2 * (2 ^ a1' * n1) = 2 ^ a1' * 2 * n1 := by grind
        have h2 : 2 * (2 ^ a2' * n2) = 2 ^ a2' * 2 * n2 := by grind
        omega
      obtain ⟨ha, hn⟩ := ih hsub
      exact ⟨by omega, hn⟩

/-- **Exact 2-adic Parity Induction Injectivity (`bitNum_inj`)**:
    `(bitNum k L x, stopPos k L x)` uniquely determines the stopped bitstring prefix
    `x % 2^(stopPos k L x)`! -/
theorem bitNum_inj (k L x y : Nat)
    (hx : k ≤ popCount L x) (hy : k ≤ popCount L y)
    (hS : stopPos k L x = stopPos k L y)
    (hN : bitNum k L x = bitNum k L y) :
    x % 2 ^ stopPos k L x = y % 2 ^ stopPos k L y := by
  induction k with
  | zero => simp only [stopPos, Nat.pow_zero, Nat.mod_one]
  | succ k ih =>
    cases k with
    | zero =>
      have hpx := prefix_succ_eq 0 L x hx
      have hpy := prefix_succ_eq 0 L y hy
      simp only [stopPos, Nat.pow_zero, Nat.mod_one, Nat.zero_add] at hpx hpy
      rw [hpx, hpy, hS]
    | succ k' =>
      have hnx := bitNum_succ_eq (k' + 1) L x (by omega) hx
      have hny := bitNum_succ_eq (k' + 1) L y (by omega) hy
      rw [hnx, hny] at hN
      have hmul_eq : 2 ^ (stopPos (k' + 1 + 1) L x - stopPos (k' + 1) L x) * bitNum (k' + 1) L x =
          2 ^ (stopPos (k' + 1 + 1) L y - stopPos (k' + 1) L y) * bitNum (k' + 1) L y := by omega
      have hox := bitNum_odd (k' + 1) L x (by omega) (by omega)
      have hoy := bitNum_odd (k' + 1) L y (by omega) (by omega)
      obtain ⟨ha, hNprev⟩ := pow2_mul_odd_inj hox hoy hmul_eq
      have hltx := stopPos_mono_k (k' + 1) L x hx
      have hlty := stopPos_mono_k (k' + 1) L y hy
      have hSprev : stopPos (k' + 1) L x = stopPos (k' + 1) L y := by omega
      have hpref_prev := ih (by omega) (by omega) hSprev hNprev
      rw [prefix_succ_eq (k' + 1) L x hx, prefix_succ_eq (k' + 1) L y hy, hpref_prev, hS]

/-- Congruence: matching the stopped prefix `x % 2^(stopPos k L x) = y % 2^(stopPos k L x)`
    preserves `k ≤ popCount L`, `stopPos`, and `bitU`! -/
theorem bitU_congr_mod (k L n x y : Nat) (hx : k ≤ popCount L x)
    (hpref : x % 2 ^ stopPos k L x = y % 2 ^ stopPos k L x) :
    k ≤ popCount L y ∧ stopPos k L y = stopPos k L x ∧ bitU k L n y = bitU k L n x := by
  induction L generalizing k x y with
  | zero =>
    simp only [popCount] at hx
    have hk0 : k = 0 := by omega
    subst hk0; simp [stopPos, bitU]
  | succ L ih =>
    cases k with
    | zero => simp [stopPos, bitU]
    | succ k =>
      simp only [popCount] at hx ⊢
      simp only [stopPos, bitU] at hpref ⊢
      have hbit : x % 2 = y % 2 := by
        have h1 := congrArg (· % 2) hpref
        have hdvd : ∀ s, (x % 2 ^ (1 + s)) % 2 = x % 2 := fun s => by
          have hpow : 2 ^ (1 + s) = 2 * 2 ^ s := by rw [Nat.add_comm, Nat.pow_succ, Nat.mul_comm]
          rw [hpow, Nat.mod_mul_right_mod]
        have hdvd2 : ∀ s, (y % 2 ^ (1 + s)) % 2 = y % 2 := fun s => by
          have hpow : 2 ^ (1 + s) = 2 * 2 ^ s := by rw [Nat.add_comm, Nat.pow_succ, Nat.mul_comm]
          rw [hpow, Nat.mod_mul_right_mod]
        rw [hdvd, hdvd2] at h1; exact h1
      by_cases hb : x % 2 = 1
      · have hby : y % 2 = 1 := by omega
        simp only [hb, hby, ↓reduceIte] at hpref ⊢
        rw [mod_two_pow_succ, mod_two_pow_succ, hb, hby] at hpref
        have hpref' : (x / 2) % 2 ^ stopPos k L (x / 2) = (y / 2) % 2 ^ stopPos k L (x / 2) := by omega
        obtain ⟨hp', hS', hU'⟩ := ih k (x / 2) (y / 2) (by omega) hpref'
        exact ⟨by omega, by omega, by rw [hU']⟩
      · have hby : y % 2 ≠ 1 := by omega
        have hm0 : x % 2 = 0 := by omega
        have hm0y : y % 2 = 0 := by omega
        simp only [hb, hby, ↓reduceIte] at hpref ⊢
        rw [mod_two_pow_succ, mod_two_pow_succ, hm0, hm0y] at hpref
        have hpref' : (x / 2) % 2 ^ stopPos (k + 1) L (x / 2) = (y / 2) % 2 ^ stopPos (k + 1) L (x / 2) := by omega
        obtain ⟨hp', hS', hU'⟩ := ih (k + 1) (x / 2) (y / 2) (by omega) hpref'
        exact ⟨by omega, by omega, by rw [hU']⟩

/-- **Injectivity at `(k = m, L = 3 * m, n = 2 * m)`**:
    Since `3^m * 2^(3*m) = 24^m < 27^m = 3^(3*m)`, `(bitU, stopPos)` uniquely determines
    the stopped prefix `x % 2^(stopPos m (3*m) x)`! -/
theorem bitU_inj_3m (m : Nat) (hm : 1 ≤ m) (x y : Nat)
    (hx : m ≤ popCount (3 * m) x) (hy : m ≤ popCount (3 * m) y)
    (hU : bitU m (3 * m) (2 * m) x = bitU m (3 * m) (2 * m) y)
    (hS : stopPos m (3 * m) x = stopPos m (3 * m) y) :
    x % 2 ^ stopPos m (3 * m) x = y % 2 ^ stopPos m (3 * m) y := by
  have h24_lt_27 : 3 ^ m * 2 ^ (3 * m) < 3 ^ (2 * m + m) := by
    have hL : 3 ^ m * 2 ^ (3 * m) = 24 ^ m := by
      rw [Nat.pow_mul, show 2 ^ 3 = 8 by decide, ← Nat.mul_pow]
    have hR : 3 ^ (2 * m + m) = 27 ^ m := by
      rw [show 2 * m + m = 3 * m by omega, Nat.pow_mul]
    rw [hL, hR]
    have hstep : ∀ d, 1 ≤ d → 24 ^ d < 27 ^ d := by
      intro d hd
      induction d with
      | zero => omega
      | succ d ih =>
        cases d with
        | zero => decide
        | succ d' =>
          rw [Nat.pow_succ, Nat.pow_succ]
          have h1 := ih (by omega)
          have := Nat.mul_lt_mul_of_pos_right h1 (by decide : 0 < 24)
          have := Nat.mul_lt_mul_of_pos_left (by decide : 24 < 27) (Nat.pow_pos (by decide : 0 < 27) (n := d' + 1))
          omega
    exact hstep m hm
  have hNx_lt : bitNum m (3 * m) x < 3 ^ (2 * m + m) :=
    Nat.lt_trans (bitNum_lt m (3 * m) x)
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (stopPos_le m (3 * m) x))) h24_lt_27)
  have hNy_lt : bitNum m (3 * m) y < 3 ^ (2 * m + m) :=
    Nat.lt_trans (bitNum_lt m (3 * m) y)
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (stopPos_le m (3 * m) y))) h24_lt_27)
  have hbx := two_pow_mul_bitU_eq_bitNum m (3 * m) (2 * m) x
  have hby := two_pow_mul_bitU_eq_bitNum m (3 * m) (2 * m) y
  rw [Nat.mod_eq_of_lt hNx_lt] at hbx
  rw [Nat.mod_eq_of_lt hNy_lt] at hby
  have hN : bitNum m (3 * m) x = bitNum m (3 * m) y := by rw [← hbx, ← hby, hS, hU]
  exact bitNum_inj m (3 * m) x y hx hy hS hN

/-- Exact prefix mass: among `x < 2^L`, the fraction with `x % 2^S = r` (`S ≤ L, r < 2^S`) is `2^(-S)`. -/
theorem count_mod_pow2 (L S r : Nat) (hSL : S ≤ L) (hr : r < 2 ^ S) :
    sumRangeR (2 ^ L) (fun x => if x % 2 ^ S = r then inv (ofNat (2 ^ L)) else 0) =
    inv (ofNat (2 ^ S)) := by
  have hpow : 2 ^ L = 2 ^ (L - S) * 2 ^ S := by
    rw [← Nat.pow_add, show L - S + S = L by omega]
  rw [hpow, sumRangeR_mul_decomp (2 ^ (L - S)) (2 ^ S)]
  have hcongr : sumRangeR (2 ^ S) (fun u => sumRangeR (2 ^ (L - S)) (fun j =>
      if (u + j * 2 ^ S) % 2 ^ S = r then inv (ofNat (2 ^ (L - S) * 2 ^ S)) else 0)) =
      sumRangeR (2 ^ S) (fun u => if u = r then ofNat (2 ^ (L - S)) * inv (ofNat (2 ^ (L - S) * 2 ^ S)) else 0) := by
    apply sumRangeR_congr; intro u hu
    have hmod : ∀ j, (u + j * 2 ^ S) % 2 ^ S = u := fun j => by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hu]
    by_cases he : u = r
    · subst he; simp only [↓reduceIte]
      rw [sumRangeR_congr (g := fun _ => inv (ofNat (2 ^ (L - S) * 2 ^ S)))
            (fun j _ => by rw [hmod j]; simp only [↓reduceIte]),
          sumRangeR_const]
    · simp only [he, ↓reduceIte]
      rw [sumRangeR_congr (g := fun _ => 0) (fun j _ => by rw [hmod j]; simp only [he, ↓reduceIte]),
          sumRangeR_zero_fn]
  rw [hcongr, sumRangeR_ite_eq (2 ^ S) r _ hr, ofNat_mul, inv_mul_rev]
  have hcan := mul_inv_cancel (ne_of_lt (ofNat_pos (pow2_pos_sv (L - S)))).symm
  grind

/-- `popCount L1 x` depends only on `x % 2^L1`. -/
theorem popCount_mod_pow2 (L1 x : Nat) : popCount L1 (x % 2 ^ L1) = popCount L1 x := by
  induction L1 generalizing x with
  | zero => rfl
  | succ L1 ih =>
    have hpow : 2 ^ (L1 + 1) = 2 ^ (1 + L1) := by rw [Nat.add_comm]
    rw [hpow, mod_two_pow_succ]
    simp only [popCount]
    have hbit : (x % 2 + 2 * ((x / 2) % 2 ^ L1)) % 2 = x % 2 := by omega
    have hdiv : (x % 2 + 2 * ((x / 2) % 2 ^ L1)) / 2 = (x / 2) % 2 ^ L1 := by omega
    rw [hbit, hdiv, ih (x / 2)]

/-- Projection of any `popCount L1` event from `[0, 2^L)` down to `[0, 2^L1)`. -/
theorem sumRangeR_popCount_proj (L1 L : Nat) (hL : L1 ≤ L) (P : Nat → Bool) :
    sumRangeR (2 ^ L) (fun x => if P (popCount L1 x) then inv (ofNat (2 ^ L)) else 0) =
    sumRangeR (2 ^ L1) (fun u => if P (popCount L1 u) then inv (ofNat (2 ^ L1)) else 0) := by
  have hpow : 2 ^ L = 2 ^ (L - L1) * 2 ^ L1 := by
    rw [← Nat.pow_add, show L - L1 + L1 = L by omega]
  rw [hpow, sumRangeR_mul_decomp (2 ^ (L - L1)) (2 ^ L1)]
  apply sumRangeR_congr; intro u hu
  have hpc : ∀ j, popCount L1 (u + j * 2 ^ L1) = popCount L1 u := fun j => by
    rw [← popCount_mod_pow2 L1 (u + j * 2 ^ L1), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hu]
  rw [sumRangeR_congr (fun j _ => by rw [hpc j]), sumRangeR_const]
  cases hP : P (popCount L1 u)
  · simp only [Bool.false_eq_true, ↓reduceIte, mul_zero]
  · simp only [↓reduceIte, ofNat_mul, inv_mul_rev]
    have hcan := mul_inv_cancel (ne_of_lt (ofNat_pos (pow2_pos_sv (L - L1)))).symm
    grind

/-! ### Part 3: Finite-Cutoff Sub-Distribution `goodProb` & Exact Bitstring Formula -/

/-- Exact finite-cutoff Syracuse sub-distribution `goodProb k L n s`:
    takes at most `L` coin flips to absorb `k` odd steps before falling back to `syrProb n`. -/
noncomputable def goodProb : Nat → Nat → Nat → Nat → EReal
  | 0, _, n, s => syrProb n s
  | _ + 1, 0, _, _ => 0
  | k + 1, L + 1, n, s =>
    ((1 : EReal) / 2) * goodProb (k + 1) L n ((2 * s) % 3 ^ (n + k + 1)) +
    ((1 : EReal) / 2) * (if ((2 * s) % 3 ^ (n + k + 1)) % 3 = 1 then
      goodProb k L n (((2 * s) % 3 ^ (n + k + 1)) / 3) else 0)

theorem goodProb_nonneg (k L n s : Nat) : 0 ≤ goodProb k L n s := by
  induction L generalizing k s with
  | zero =>
    cases k with
    | zero => exact syrProb_nonneg n s
    | succ k => exact le_refl 0
  | succ L ih =>
    cases k with
    | zero => exact syrProb_nonneg n s
    | succ k =>
      simp only [goodProb]
      have h1 := mul_nonneg (div_nonneg (by grind : (0 : EReal) ≤ 1) (by grind : (0 : EReal) ≤ 2))
        (ih (k + 1) ((2 * s) % 3 ^ (n + k + 1)))
      have h2 : 0 ≤ ((1 : EReal) / 2) * (if ((2 * s) % 3 ^ (n + k + 1)) % 3 = 1 then
          goodProb k L n (((2 * s) % 3 ^ (n + k + 1)) / 3) else 0) := by
        split
        · exact mul_nonneg (div_nonneg (by grind : (0 : EReal) ≤ 1) (by grind : (0 : EReal) ≤ 2)) (ih k _)
        · rw [mul_zero]; exact le_refl 0
      grind

/-- **5-Line Pointwise Domination**: `goodProb k L n s ≤ syrProb (n + k) s` for ALL `k, L, n, s`! -/
theorem goodProb_le_syrProb (k L n s : Nat) : goodProb k L n s ≤ syrProb (n + k) s := by
  induction L generalizing k s with
  | zero =>
    cases k with
    | zero => exact le_refl _
    | succ k => exact syrProb_nonneg (n + k + 1) s
  | succ L ih =>
    cases k with
    | zero => exact le_refl _
    | succ k =>
      simp only [goodProb]
      rw [show n + (k + 1) = (n + k) + 1 by omega, syrProb_two_term (n + k) s]
      have hhalf : (0 : EReal) ≤ (1 : EReal) / 2 := div_nonneg (by grind) (by grind)
      have h1 := mul_le_mul_of_nonneg_left (ih (k + 1) ((2 * s) % 3 ^ (n + k + 1))) hhalf
      have h2 : ((1 : EReal) / 2) * (if ((2 * s) % 3 ^ (n + k + 1)) % 3 = 1 then
          goodProb k L n (((2 * s) % 3 ^ (n + k + 1)) / 3) else 0) ≤
          ((1 : EReal) / 2) * (if ((2 * s) % 3 ^ (n + k + 1)) % 3 = 1 then
          syrProb (n + k) (((2 * s) % 3 ^ (n + k + 1)) / 3) else 0) := by
        apply mul_le_mul_of_nonneg_left _ hhalf
        split
        · exact ih k _
        · exact le_refl 0
      exact add_le_add h1 h2

/-- Helper: multiplying by `2` is injective mod `3^(m+1)`. -/
private theorem mul2_mod_pow3_iff (m a b : Nat) :
    (2 * a) % 3 ^ (m + 1) = (2 * b) % 3 ^ (m + 1) ↔ a % 3 ^ (m + 1) = b % 3 ^ (m + 1) := by
  let M := 3 ^ (m + 1)
  have hM_odd : M % 2 = 1 := pow3_odd_sv (m + 1)
  have hM_gt1 : 1 < M := by dsimp only [M]; have := pow3_pos_sv m; rw [Nat.pow_succ]; omega
  have h2inv : (2 * inv2Mod M) % M = 1 := two_mul_inv2Mod M hM_odd hM_gt1
  constructor
  · intro h
    have hmul := congrArg (fun t => (inv2Mod M * t) % M) h
    have hsimp : ∀ z, (inv2Mod M * ((2 * z) % M)) % M = z % M := fun z => by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc, Nat.mul_comm (inv2Mod M) 2,
          Nat.mul_mod (2 * inv2Mod M), h2inv, Nat.one_mul, Nat.mod_mod]
    rwa [hsimp a, hsimp b] at hmul
  · intro h; rw [Nat.mul_mod, h, ← Nat.mul_mod]

/-- **Exact Bitstring Pushforward Identity (`goodProb_eq_bitstring_sum`)**:
    For ALL `L, k, n` and ALL `s < 3^(n + k)`, `goodProb k L n s` equals the exact uniform average
    over bitstrings `x < 2^L` with `k ≤ popCount L x` of `bitU k L n x + 3^k * 2^(-stopPos) * Y`
    where `Y ~ syrProb n`! -/
theorem goodProb_eq_bitstring_sum (k L n s : Nat) (hs : s < 3 ^ (n + k)) :
    goodProb k L n s =
      inv (ofNat (2 ^ L)) *
        sumRangeR (2 ^ L) (fun x =>
          if k ≤ popCount L x then
            sumRangeR (3 ^ n) (fun y =>
              if (bitU k L n x + 3 ^ k * ((inv2Mod (3 ^ (n + k))) ^ (stopPos k L x) * y)) % 3 ^ (n + k) = s
              then syrProb n y else 0)
          else 0) := by
  induction L generalizing k s with
  | zero =>
    cases k with
    | zero =>
      simp only [goodProb, Nat.pow_zero, Nat.add_zero] at hs ⊢
      rw [sumRangeR_succ, sumRangeR_zero, zero_add]
      simp only [popCount, Nat.le_refl, ↓reduceIte, bitU, stopPos, Nat.pow_zero, Nat.one_mul, Nat.zero_add]
      have hinv1 : inv (ofNat 1) = 1 := by
        have := mul_inv_cancel (x := (1 : EReal)) (by grind); rw [ofNat_one]; grind
      rw [hinv1, one_mul]
      have hcongr : sumRangeR (3 ^ n) (fun y => if y % 3 ^ n = s then syrProb n y else 0) =
          sumRangeR (3 ^ n) (fun y => if y = s then syrProb n s else 0) := by
        apply sumRangeR_congr; intro y hy
        rw [Nat.mod_eq_of_lt hy]
        by_cases he : y = s <;> simp only [he, ↓reduceIte]
      rw [hcongr, sumRangeR_ite_eq (3 ^ n) s _ hs]
    | succ k =>
      simp only [goodProb, Nat.pow_zero]
      rw [sumRangeR_succ, sumRangeR_zero, zero_add]
      simp only [popCount, show ¬ (k + 1 ≤ 0) by omega, ↓reduceIte, mul_zero]
  | succ L ih =>
    cases k with
    | zero =>
      simp only [goodProb, Nat.add_zero] at hs ⊢
      have hinner : ∀ x, x < 2 ^ (L + 1) →
          (if 0 ≤ popCount (L + 1) x then
            sumRangeR (3 ^ n) (fun y =>
              if (bitU 0 (L + 1) n x + 3 ^ 0 * ((inv2Mod (3 ^ n)) ^ (stopPos 0 (L + 1) x) * y)) % 3 ^ n = s
              then syrProb n y else 0)
          else 0) = syrProb n s := by
        intro x _
        simp only [Nat.zero_le, ↓reduceIte, bitU, stopPos, Nat.pow_zero, Nat.one_mul, Nat.zero_add]
        have hcongr : sumRangeR (3 ^ n) (fun y => if y % 3 ^ n = s then syrProb n y else 0) =
            sumRangeR (3 ^ n) (fun y => if y = s then syrProb n s else 0) := by
          apply sumRangeR_congr; intro y hy
          rw [Nat.mod_eq_of_lt hy]
          by_cases he : y = s <;> simp only [he, ↓reduceIte]
        rw [hcongr, sumRangeR_ite_eq (3 ^ n) s _ hs]
      rw [sumRangeR_congr hinner, sumRangeR_const]
      have hcan := inv_mul_cancel (ne_of_lt (ofNat_pos (pow2_pos_sv (L + 1)))).symm
      grind
    | succ k =>
      have hM_eq_nk : n + (k + 1) = n + k + 1 := by omega
      rw [hM_eq_nk] at hs ⊢
      let M := 3 ^ (n + k + 1)
      let M0 := 3 ^ (n + k)
      have hM_odd : M % 2 = 1 := pow3_odd_sv (n + k + 1)
      have hM_gt1 : 1 < M := by dsimp only [M]; have := pow3_pos_sv (n + k); rw [Nat.pow_succ]; omega
      have h2inv : (2 * inv2Mod M) % M = 1 := two_mul_inv2Mod M hM_odd hM_gt1
      have hM_eq : M = 3 * M0 := by dsimp only [M, M0]; rw [Nat.pow_succ, Nat.mul_comm]
      have h2pow : 2 ^ (L + 1) = 2 ^ L * 2 := Nat.pow_succ 2 L
      rw [h2pow, sumRangeR_div_mod (2 ^ L) 2]
      have hsplit : sumRangeR (2 ^ L) (fun q => sumRangeR 2 (fun r =>
          if k + 1 ≤ popCount (L + 1) (q * 2 + r) then
            sumRangeR (3 ^ n) (fun y =>
              if (bitU (k + 1) (L + 1) n (q * 2 + r) +
                  3 ^ (k + 1) * (inv2Mod M ^ stopPos (k + 1) (L + 1) (q * 2 + r) * y)) % M = s
              then syrProb n y else 0)
          else 0)) =
          sumRangeR (2 ^ L) (fun q =>
            if k + 1 ≤ popCount L q then
              sumRangeR (3 ^ n) (fun y =>
                if (bitU (k + 1) L n q + 3 ^ (k + 1) * (inv2Mod M ^ stopPos (k + 1) L q * y)) % M = (2 * s) % M
                then syrProb n y else 0)
            else 0) +
          sumRangeR (2 ^ L) (fun q =>
            if ((2 * s) % M) % 3 = 1 then
              if k ≤ popCount L q then
                sumRangeR (3 ^ n) (fun y =>
                  if (bitU k L n q + 3 ^ k * (inv2Mod M0 ^ stopPos k L q * y)) % M0 = ((2 * s) % M) / 3
                  then syrProb n y else 0)
              else 0
            else 0) := by
        rw [← sumRangeR_add]
        apply sumRangeR_congr; intro q _
        rw [sumRangeR_two]
        congr 1
        · -- Even branch `r = 0`: `q * 2 + 0`
          have hm0 : (q * 2 + 0) % 2 = 0 := by omega
          have hd0 : (q * 2 + 0) / 2 = q := by omega
          have hpop0 : popCount (L + 1) (q * 2 + 0) = popCount L q := by
            simp only [popCount, hm0, hd0, Nat.zero_add]
          have hst0 : stopPos (k + 1) (L + 1) (q * 2 + 0) = 1 + stopPos (k + 1) L q := by
            simp only [stopPos, hm0, hd0, show (0 : Nat) ≠ 1 by decide, ↓reduceIte]
          have hU0 : bitU (k + 1) (L + 1) n (q * 2 + 0) = (inv2Mod M * bitU (k + 1) L n q) % M := by
            simp only [bitU, hm0, hd0, show (0 : Nat) ≠ 1 by decide, ↓reduceIte]; rfl
          rw [hpop0, hst0, hU0]
          by_cases hpk : k + 1 ≤ popCount L q
          · simp only [hpk, ↓reduceIte]
            apply sumRangeR_congr; intro y _
            have hcond_iff :
                ((inv2Mod M * bitU (k + 1) L n q) % M +
                  3 ^ (k + 1) * (inv2Mod M ^ (1 + stopPos (k + 1) L q) * y)) % M = s ↔
                (bitU (k + 1) L n q + 3 ^ (k + 1) * (inv2Mod M ^ stopPos (k + 1) L q * y)) % M = (2 * s) % M := by
              have hslt : s < M := hs
              have hstep_mod := mul2_mod_pow3_iff (n + k)
                ((inv2Mod M * bitU (k + 1) L n q) % M +
                  3 ^ (k + 1) * (inv2Mod M ^ (1 + stopPos (k + 1) L q) * y)) s
              change _ % M = s ↔ _
              rw [← Nat.mod_eq_of_lt hslt, ← hstep_mod]
              have hL_mul : (2 * ((inv2Mod M * bitU (k + 1) L n q) % M +
                  3 ^ (k + 1) * (inv2Mod M ^ (1 + stopPos (k + 1) L q) * y))) % M =
                  (bitU (k + 1) L n q + 3 ^ (k + 1) * (inv2Mod M ^ stopPos (k + 1) L q * y)) % M := by
                rw [Nat.mul_add]
                have ht1 : (2 * ((inv2Mod M * bitU (k + 1) L n q) % M)) % M = bitU (k + 1) L n q % M := by
                  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc,
                      Nat.mul_mod (2 * inv2Mod M), h2inv, Nat.one_mul, Nat.mod_mod]
                have ht2 : (2 * (3 ^ (k + 1) * (inv2Mod M ^ (1 + stopPos (k + 1) L q) * y))) % M =
                    (3 ^ (k + 1) * (inv2Mod M ^ stopPos (k + 1) L q * y)) % M := by
                  have hp : inv2Mod M ^ (1 + stopPos (k + 1) L q) = inv2Mod M * inv2Mod M ^ stopPos (k + 1) L q := by
                    rw [Nat.add_comm, Nat.pow_succ, Nat.mul_comm]
                  rw [hp]
                  have hre : 2 * (3 ^ (k + 1) * (inv2Mod M * inv2Mod M ^ stopPos (k + 1) L q * y)) =
                      (2 * inv2Mod M) * (3 ^ (k + 1) * (inv2Mod M ^ stopPos (k + 1) L q * y)) := by grind
                  rw [hre, Nat.mul_mod, h2inv, Nat.one_mul, Nat.mod_mod]
                rw [Nat.add_mod, ht1, ht2, ← Nat.add_mod]
              rw [hL_mul, Nat.mod_eq_of_lt hslt]
            by_cases hc : (bitU (k + 1) L n q + 3 ^ (k + 1) * (inv2Mod M ^ stopPos (k + 1) L q * y)) % M = (2 * s) % M
            · simp only [hc, hcond_iff.mpr hc, ↓reduceIte]
            · have hc' : ((inv2Mod M * bitU (k + 1) L n q) % M +
                  3 ^ (k + 1) * (inv2Mod M ^ (1 + stopPos (k + 1) L q) * y)) % M ≠ s := fun h => hc (hcond_iff.mp h)
              simp only [hc, hc', ↓reduceIte]
          · simp only [hpk, ↓reduceIte]
        · -- Odd branch `r = 1`: `q * 2 + 1`
          have hm1 : (q * 2 + 1) % 2 = 1 := by omega
          have hd1 : (q * 2 + 1) / 2 = q := by omega
          have hpop1 : popCount (L + 1) (q * 2 + 1) = 1 + popCount L q := by
            simp only [popCount, hm1, hd1]
          have hst1 : stopPos (k + 1) (L + 1) (q * 2 + 1) = 1 + stopPos k L q := by
            simp only [stopPos, hm1, hd1, ↓reduceIte]
          have hU1 : bitU (k + 1) (L + 1) n (q * 2 + 1) = (inv2Mod M * (1 + 3 * bitU k L n q)) % M := by
            simp only [bitU, hm1, hd1, ↓reduceIte]; rfl
          rw [hpop1, hst1, hU1]
          have hpk_iff : k + 1 ≤ 1 + popCount L q ↔ k ≤ popCount L q := by omega
          by_cases hpk : k ≤ popCount L q
          · simp only [hpk, hpk_iff.mpr hpk, ↓reduceIte]
            have hcond_iff : ∀ y,
                ((inv2Mod M * (1 + 3 * bitU k L n q)) % M +
                  3 ^ (k + 1) * (inv2Mod M ^ (1 + stopPos k L q) * y)) % M = s ↔
                (((2 * s) % M) % 3 = 1 ∧
                  (bitU k L n q + 3 ^ k * (inv2Mod M0 ^ stopPos k L q * y)) % M0 = ((2 * s) % M) / 3) := by
              intro y
              have hslt : s < M := hs
              have hstep_mod := mul2_mod_pow3_iff (n + k)
                ((inv2Mod M * (1 + 3 * bitU k L n q)) % M +
                  3 ^ (k + 1) * (inv2Mod M ^ (1 + stopPos k L q) * y)) s
              rw [← Nat.mod_eq_of_lt hslt, ← hstep_mod]
              have hL_mul : (2 * ((inv2Mod M * (1 + 3 * bitU k L n q)) % M +
                  3 ^ (k + 1) * (inv2Mod M ^ (1 + stopPos k L q) * y))) % M =
                  1 + 3 * ((bitU k L n q + 3 ^ k * (inv2Mod M0 ^ stopPos k L q * y)) % M0) := by
                rw [Nat.mul_add]
                have ht1 : (2 * ((inv2Mod M * (1 + 3 * bitU k L n q)) % M)) % M = (1 + 3 * bitU k L n q) % M := by
                  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc,
                      Nat.mul_mod (2 * inv2Mod M), h2inv, Nat.one_mul, Nat.mod_mod]
                have ht2 : (2 * (3 ^ (k + 1) * (inv2Mod M ^ (1 + stopPos k L q) * y))) % M =
                    (3 * (3 ^ k * (inv2Mod M ^ stopPos k L q * y))) % M := by
                  have hp : inv2Mod M ^ (1 + stopPos k L q) = inv2Mod M * inv2Mod M ^ stopPos k L q := by
                    rw [Nat.add_comm, Nat.pow_succ, Nat.mul_comm]
                  have h3p : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
                  rw [hp, h3p]
                  have hre : 2 * (3 * 3 ^ k * (inv2Mod M * inv2Mod M ^ stopPos k L q * y)) =
                      (2 * inv2Mod M) * (3 * (3 ^ k * (inv2Mod M ^ stopPos k L q * y))) := by grind
                  rw [hre, Nat.mul_mod, h2inv, Nat.one_mul, Nat.mod_mod]
                rw [Nat.add_mod, ht1, ht2, ← Nat.add_mod]
                have hinv_pow : (inv2Mod M ^ stopPos k L q) % M0 = (inv2Mod M0 ^ stopPos k L q) % M0 := by
                  have hstep : ∀ e, (inv2Mod M ^ e) % M0 = (inv2Mod M0 ^ e) % M0 := by
                    intro e
                    induction e with
                    | zero => rfl
                    | succ e ihe =>
                      rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, ihe, inv2Mod_pow3_mod (n + k), ← Nat.mul_mod]
                  exact hstep _
                have hinner_mod : (bitU k L n q + 3 ^ k * (inv2Mod M ^ stopPos k L q * y)) % M0 =
                    (bitU k L n q + 3 ^ k * (inv2Mod M0 ^ stopPos k L q * y)) % M0 := by
                  rw [Nat.add_mod, Nat.mul_mod (3 ^ k), Nat.mul_mod (inv2Mod M ^ _), hinv_pow,
                      ← Nat.mul_mod (inv2Mod M0 ^ _), ← Nat.mul_mod (3 ^ k), ← Nat.add_mod]
                have h13 : 1 + 3 * bitU k L n q + 3 * (3 ^ k * (inv2Mod M ^ stopPos k L q * y)) =
                    1 + 3 * (bitU k L n q + 3 ^ k * (inv2Mod M ^ stopPos k L q * y)) := by grind
                have hdiv3 : ∀ A, (1 + 3 * A) % M = 1 + 3 * (A % M0) := by
                  intro A
                  have hdm := Nat.div_add_mod A M0
                  have h1 : 1 + 3 * A = (1 + 3 * (A % M0)) + (A / M0) * M := by
                    have hm := congrArg (3 * ·) hdm.symm
                    rw [Nat.mul_add] at hm
                    have hre : 3 * (M0 * (A / M0)) = (A / M0) * M := by rw [hM_eq]; grind
                    rw [hre] at hm; omega
                  have hlt : 1 + 3 * (A % M0) < M := by
                    have hmodlt : A % M0 < M0 := Nat.mod_lt A (pow3_pos_sv (n + k))
                    omega
                  conv => lhs; rw [h1]
                  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
                rw [h13, hdiv3, hinner_mod]
              rw [hL_mul, Nat.mod_eq_of_lt hslt]
              constructor
              · intro heq
                have heq' : 1 + 3 * ((bitU k L n q + 3 ^ k * (inv2Mod M0 ^ stopPos k L q * y)) % M0) = (2 * s) % M := heq
                omega
              · intro ⟨hm3, hd3⟩
                change 1 + 3 * ((bitU k L n q + 3 ^ k * (inv2Mod M0 ^ stopPos k L q * y)) % M0) = (2 * s) % M
                rw [hd3]; omega
            by_cases hc3 : ((2 * s) % M) % 3 = 1
            · simp only [hc3, ↓reduceIte]
              apply sumRangeR_congr; intro y _
              by_cases hsub : (bitU k L n q + 3 ^ k * (inv2Mod M0 ^ stopPos k L q * y)) % M0 = ((2 * s) % M) / 3
              · simp only [hsub, (hcond_iff y).mpr ⟨hc3, hsub⟩, ↓reduceIte]
              · have hne : ((inv2Mod M * (1 + 3 * bitU k L n q)) % M +
                    3 ^ (k + 1) * (inv2Mod M ^ (1 + stopPos k L q) * y)) % M ≠ s :=
                  fun h => hsub ((hcond_iff y).mp h).2
                simp only [hsub, hne, ↓reduceIte]
            · simp only [hc3, ↓reduceIte]
              rw [sumRangeR_congr (g := fun _ => 0) (fun y _ => by
                have hne : ((inv2Mod M * (1 + 3 * bitU k L n q)) % M +
                    3 ^ (k + 1) * (inv2Mod M ^ (1 + stopPos k L q) * y)) % M ≠ s :=
                  fun h => hc3 ((hcond_iff y).mp h).1
                simp only [hne, ↓reduceIte]), sumRangeR_zero_fn]
          · have hpk' : ¬ (k + 1 ≤ 1 + popCount L q) := fun h => hpk (hpk_iff.mp h)
            simp only [hpk, hpk', ↓reduceIte]
            split <;> rfl
      rw [hsplit, mul_add]
      have hinv_split : inv (ofNat (2 ^ L * 2)) = ((1 : EReal) / 2) * inv (ofNat (2 ^ L)) := by
        rw [ofNat_mul, inv_mul_rev, div_eq_mul_inv]
        have h2 : ofNat 2 = (2 : EReal) := rfl
        rw [h2]; grind
      rw [hinv_split, mul_assoc, mul_assoc]
      simp only [goodProb]
      congr 1
      · congr 1
        have hih := ih (k + 1) ((2 * s) % M) (by rw [hM_eq_nk]; exact Nat.mod_lt _ (pow3_pos_sv _))
        rw [hM_eq_nk] at hih; exact hih
      · congr 1
        by_cases hc3 : ((2 * s) % M) % 3 = 1
        · dsimp only [M] at hc3 ⊢
          simp only [hc3, ↓reduceIte]
          have hdivlt : ((2 * s) % M) / 3 < M0 := by
            have hltM : (2 * s) % M < M := Nat.mod_lt (2 * s) (pow3_pos_sv (n + k + 1))
            omega
          exact ih k (((2 * s) % M) / 3) hdivlt
        · dsimp only [M] at hc3 ⊢
          simp only [hc3, ↓reduceIte, sumRangeR_zero_fn, mul_zero]

/-! ### Part 4: Scale-Splitting Entropy Gain & Triadic Telescope (`syracuse_kl_increment_vanishes`) -/

/-- Exact total mass of `goodProb k L n` equals `P(k ≤ popCount L x)`. -/
theorem sumRangeR_goodProb (k L n : Nat) :
    sumRangeR (3 ^ (n + k)) (goodProb k L n) =
    sumRangeR (2 ^ L) (fun x => if k ≤ popCount L x then inv (ofNat (2 ^ L)) else 0) := by
  rw [sumRangeR_congr (fun s hs => goodProb_eq_bitstring_sum k L n s hs), sumRangeR_mul_left, sumRangeR_swap]
  rw [← sumRangeR_mul_left]
  apply sumRangeR_congr; intro x _
  by_cases hpk : k ≤ popCount L x
  · simp only [hpk, ↓reduceIte]
    rw [sumRangeR_swap]
    have hinner : sumRangeR (3 ^ n) (fun y => sumRangeR (3 ^ (n + k)) (fun s =>
        if (bitU k L n x + 3 ^ k * (inv2Mod (3 ^ (n + k)) ^ stopPos k L x * y)) % 3 ^ (n + k) = s
        then syrProb n y else 0)) =
        sumRangeR (3 ^ n) (syrProb n) := by
      apply sumRangeR_congr; intro y _
      exact sumRangeR_ite_eq_symm (3 ^ (n + k)) _ (syrProb n y) (Nat.mod_lt _ (pow3_pos_sv _))
    rw [hinner, syrProb_sum_one n, mul_one]
  · simp only [hpk, ↓reduceIte, sumRangeR_zero_fn, mul_zero]

/-- Elementary sublinear log bound: for `m ≥ 20000`, `eln (ofNat (3 * m + 1)) ≤ ofNat m / 40`. -/
private theorem eln_3m1_le {m : Nat} (hm : 20000 ≤ m) :
    eln (ofNat (3 * m + 1)) ≤ ofNat m / 40 := by
  have h80p : (0 : EReal) < 80 := by grind
  have h40p : (0 : EReal) < 40 := by grind
  have hinv80 : (80 : EReal) * inv 80 = 1 := mul_inv_cancel (by grind)
  have hinv40 : (40 : EReal) * inv 40 = 1 := mul_inv_cancel (by grind)
  have hhalf : ofNat m / 80 + ofNat m / 80 = ofNat m / 40 := by
    have hmul : (80 : EReal) * (ofNat m / 80 + ofNat m / 80) = (80 : EReal) * (ofNat m / 40) := by
      simp only [div_eq_mul_inv]; grind
    have := inv_mul_cancel (x := (80 : EReal)) (by grind); grind
  have he1 : 1 + ofNat m / 80 ≤ eexp (ofNat m / 80) := one_add_le_eexp _
  have hm_nn : (0 : EReal) ≤ ofNat m / 80 := div_nonneg (ofNat_nonneg m) (by grind)
  have hsq : (1 + ofNat m / 80) * (1 + ofNat m / 80) ≤ eexp (ofNat m / 40) := by
    rw [← hhalf, eexp_add]
    exact mul_le_mul he1 he1 (by grind) (le_of_lt (eexp_pos _))
  have hpoly : ofNat (3 * m + 1) ≤ (1 + ofNat m / 80) * (1 + ofNat m / 80) := by
    have hnat : 6400 * (3 * m + 1) ≤ 6400 + 160 * m + m * m := by
      have hm2 : 20000 * m ≤ m * m := Nat.mul_le_mul_right m hm
      omega
    have hR := ofNat_le_iff.mpr hnat
    have hL : ofNat (6400 * (3 * m + 1)) = 6400 * ofNat (3 * m + 1) := by rw [ofNat_mul]; rfl
    have hR' : ofNat (6400 + 160 * m + m * m) = 6400 * ((1 + ofNat m / 80) * (1 + ofNat m / 80)) := by
      rw [ofNat_add, ofNat_add, ofNat_mul, ofNat_mul]
      have h6400 : ofNat 6400 = (6400 : EReal) := rfl
      have h160 : ofNat 160 = (160 : EReal) := rfl
      rw [h6400, h160]; simp only [div_eq_mul_inv]; grind
    rw [hL, hR'] at hR
    have hm1 := mul_le_mul_of_nonneg_left hR (le_of_lt (inv_pos (by grind : (0 : EReal) < 6400)))
    have hcan := inv_mul_cancel (x := (6400 : EReal)) (by grind)
    grind
  have hle := eln_mono (ofNat_pos (by omega : 0 < 3 * m + 1)) (le_trans hpoly hsq)
  rwa [eln_eexp] at hle

-- ============================================================================
-- Modular private definitions & lemmas for `syrKL_split_gain`
-- ============================================================================

private noncomputable def pGoodF (m : Nat) : EReal :=
  sumRangeR (2 ^ (3 * m)) (fun x => if m ≤ popCount (3 * m) x then inv (ofNat (2 ^ (3 * m))) else 0)

private noncomputable def normGoodF (m : Nat) (s : Nat) : EReal :=
  goodProb m (3 * m) (2 * m) s / pGoodF m

private noncomputable def pAF (m : Nat) (a : Nat) : EReal :=
  sumRangeR (3 ^ (2 * m)) (fun z => normGoodF m (a + z * 3 ^ m))

private noncomputable def JUSF (m : Nat) (u S : Nat) : EReal :=
  (sumRangeR (2 ^ (3 * m)) (fun x =>
    if m ≤ popCount (3 * m) x ∧ bitU m (3 * m) (2 * m) x = u ∧ stopPos m (3 * m) x = S
    then inv (ofNat (2 ^ (3 * m))) else 0)) / pGoodF m

private noncomputable def pSF (m : Nat) (S : Nat) : EReal :=
  sumRangeR (3 ^ (3 * m)) (fun u => JUSF m u S)

private noncomputable def meanSF (m : Nat) : EReal :=
  sumRangeR (3 * m + 1) (fun S => ofNat S * pSF m S)

private noncomputable def JASBF (m : Nat) (idx b : Nat) : EReal :=
  JUSF m (idx / (3 * m + 1) + b * 3 ^ m) (idx % (3 * m + 1))

private noncomputable def pASF (m : Nat) (idx : Nat) : EReal :=
  sumRangeR (3 ^ (2 * m)) (fun b => JASBF m idx b)

private noncomputable def QasF (m : Nat) (idx b : Nat) : EReal :=
  if 0 < pASF m idx then JASBF m idx b / pASF m idx else 0

private noncomputable def HBgivenASF (m : Nat) : EReal :=
  sumRangeR (3 ^ m * (3 * m + 1)) (fun idx => pASF m idx * finEnt (3 ^ (2 * m)) (QasF m idx))

private theorem one_sub_pGoodF_eq (m : Nat) :
    1 - pGoodF m =
    sumRangeR (2 ^ (3 * m)) (fun x => if popCount (3 * m) x < m then inv (ofNat (2 ^ (3 * m))) else 0) := by
  have hsum1 : sumRangeR (2 ^ (3 * m)) (fun x =>
      (if m ≤ popCount (3 * m) x then inv (ofNat (2 ^ (3 * m))) else 0) +
      (if popCount (3 * m) x < m then inv (ofNat (2 ^ (3 * m))) else 0)) = 1 := by
    have hconst : sumRangeR (2 ^ (3 * m)) (fun x =>
        (if m ≤ popCount (3 * m) x then inv (ofNat (2 ^ (3 * m))) else 0) +
        (if popCount (3 * m) x < m then inv (ofNat (2 ^ (3 * m))) else 0)) =
        sumRangeR (2 ^ (3 * m)) (fun _ => inv (ofNat (2 ^ (3 * m)))) := by
      apply sumRangeR_congr; intro x _
      by_cases h : m ≤ popCount (3 * m) x
      · have h' : ¬ (popCount (3 * m) x < m) := by omega
        simp only [h, h', ↓reduceIte, add_zero]
      · have h' : popCount (3 * m) x < m := by omega
        simp only [h, h', ↓reduceIte, zero_add]
    rw [hconst, sumRangeR_const]
    exact mul_inv_cancel (ne_of_lt (ofNat_pos (pow2_pos_sv (3 * m)))).symm
  rw [sumRangeR_add] at hsum1
  unfold pGoodF; grind

private theorem one_sub_pGoodF_nonneg (m : Nat) : 0 ≤ 1 - pGoodF m := by
  rw [one_sub_pGoodF_eq]
  exact sumRangeR_nonneg fun x _ => by
    split
    · exact le_of_lt (inv_pos (ofNat_pos (pow2_pos_sv (3 * m))))
    · exact le_refl 0

private theorem one_sub_pGoodF_le (m : Nat) (hm : 1 ≤ m) : 1 - pGoodF m ≤ 3 / ofNat m := by
  rw [one_sub_pGoodF_eq]
  have hcheb := popCount_chebyshev_lt (3 * m) m (by omega)
  have hsub : 3 * m - 2 * m = m := by omega
  rw [hsub, ofNat_mul, ofNat_mul] at hcheb
  have h3 : ofNat 3 = (3 : EReal) := rfl
  rw [h3] at hcheb
  have hmpos : (0 : EReal) < ofNat m := ofNat_pos (by omega)
  have hcan := mul_inv_cancel (ne_of_lt hmpos).symm
  have hsimp : 3 * ofNat m / (ofNat m * ofNat m) = 3 / ofNat m := by
    rw [div_eq_mul_inv, div_eq_mul_inv, inv_mul_rev]; grind
  rwa [hsimp] at hcheb

private theorem pGoodF_ge_half (m : Nat) (hm : 6 ≤ m) : (1 : EReal) / 2 ≤ pGoodF m := by
  have htail := one_sub_pGoodF_le m (by omega)
  have hm6 : (6 : EReal) ≤ ofNat m := ofNat_le_iff.mpr hm
  have h2can : ((1 : EReal) / 2) * 2 = 1 := div_mul_cancel (by grind)
  have h3m_le : 3 / ofNat m ≤ (1 : EReal) / 2 := by
    rw [div_le_iff (ofNat_pos (by omega : 0 < m))]
    have hmul := mul_le_mul_of_nonneg_left hm6 (div_nonneg (by grind : (0 : EReal) ≤ 1) (by grind : (0 : EReal) ≤ 2))
    grind
  grind

private theorem pGoodF_pos (m : Nat) (hm : 6 ≤ m) : 0 < pGoodF m :=
  lt_of_lt_of_le (div_pos (by grind) (by grind)) (pGoodF_ge_half m hm)

private theorem normGoodF_nonneg (m : Nat) (hm : 6 ≤ m) (s : Nat) : 0 ≤ normGoodF m s :=
  div_nonneg (goodProb_nonneg m (3 * m) (2 * m) s) (le_of_lt (pGoodF_pos m hm))

private theorem normGoodF_sum_one (m : Nat) (hm : 6 ≤ m) :
    sumRangeR (3 ^ (3 * m)) (normGoodF m) = 1 := by
  unfold normGoodF
  rw [sumRangeR_congr (fun s _ => div_eq_mul_inv _ _), sumRangeR_mul_right]
  have htot := sumRangeR_goodProb m (3 * m) (2 * m)
  rw [show 2 * m + m = 3 * m by omega] at htot
  rw [htot]
  exact mul_inv_cancel (ne_of_lt (pGoodF_pos m hm)).symm

private theorem ent3m_ge_normGoodF (m : Nat) (hm : 6 ≤ m) :
    pGoodF m * finEnt (3 ^ (3 * m)) (normGoodF m) ≤ finEnt (3 ^ (3 * m)) (syrProb (3 * m)) := by
  have hpg_pos := pGoodF_pos m hm
  have hpg_ne : pGoodF m ≠ 0 := (ne_of_lt hpg_pos).symm
  have hpt_nn := one_sub_pGoodF_nonneg m
  have h2m_m : 2 * m + m = 3 * m := by omega
  by_cases hpt0 : 1 - pGoodF m = 0
  · have hpg1 : pGoodF m = 1 := by grind
    have hdiff0 : sumRangeR (3 ^ (3 * m)) (fun s => syrProb (3 * m) s - goodProb m (3 * m) (2 * m) s) = 0 := by
      rw [sumRangeR_sub, syrProb_sum_one (3 * m)]
      have htot := sumRangeR_goodProb m (3 * m) (2 * m); rw [h2m_m] at htot
      change 1 - pGoodF m = 0 at hpt0; rw [htot]; exact hpt0
    have heq_s : ∀ s, s < 3 ^ (3 * m) → normGoodF m s = syrProb (3 * m) s := by
      intro s hs
      have hnn : ∀ u, u < 3 ^ (3 * m) → 0 ≤ syrProb (3 * m) u - goodProb m (3 * m) (2 * m) u := fun u _ => by
        have := goodProb_le_syrProb m (3 * m) (2 * m) u; rw [h2m_m] at this; grind
      have h0 := sumRangeR_eq_zero_of_nonneg hnn hdiff0 s hs
      unfold normGoodF; rw [hpg1, div_eq_mul_inv]
      have hinv1 : inv (1 : EReal) = 1 := by have := mul_inv_cancel (x := (1 : EReal)) (by grind); grind
      rw [hinv1, mul_one]; grind
    rw [hpg1, one_mul, finEnt_congr heq_s]; exact le_refl _
  · have hptp : 0 < 1 - pGoodF m := ⟨hpt_nn, fun h => hpt0 h.symm⟩
    let normBad : Nat → EReal := fun s => (syrProb (3 * m) s - goodProb m (3 * m) (2 * m) s) / (1 - pGoodF m)
    have hnb_nn : ∀ s, s < 3 ^ (3 * m) → 0 ≤ normBad s := fun s _ => by
      dsimp only [normBad]
      have := goodProb_le_syrProb m (3 * m) (2 * m) s; rw [h2m_m] at this
      exact div_nonneg (by grind) (le_of_lt hptp)
    have hnb_sum : sumRangeR (3 ^ (3 * m)) normBad = 1 := by
      dsimp only [normBad]
      rw [sumRangeR_congr (fun s _ => div_eq_mul_inv _ _), sumRangeR_mul_right,
          sumRangeR_sub, syrProb_sum_one (3 * m)]
      have htot := sumRangeR_goodProb m (3 * m) (2 * m); rw [h2m_m] at htot
      rw [htot]; exact mul_inv_cancel hpt0
    have hmix := finEnt_mix2_ge (M := 3 ^ (3 * m)) (t := 1 - pGoodF m) (P := normGoodF m) (Q := normBad)
      hpt_nn (by have := le_of_lt hpg_pos; grind) (fun s _ => normGoodF_nonneg m hm s) hnb_nn
    have hmix_eq : ∀ s, s < 3 ^ (3 * m) →
        (1 - (1 - pGoodF m)) * normGoodF m s + (1 - pGoodF m) * normBad s = syrProb (3 * m) s := by
      intro s _
      have h1t : 1 - (1 - pGoodF m) = pGoodF m := by grind
      rw [h1t]; dsimp only [normBad]; unfold normGoodF
      rw [mul_comm (pGoodF m), div_mul_cancel hpg_ne, mul_comm (1 - pGoodF m), div_mul_cancel hpt0]; grind
    rw [finEnt_congr hmix_eq] at hmix
    have h1t : 1 - (1 - pGoodF m) = pGoodF m := by grind
    rw [h1t] at hmix
    have hterm_nn : 0 ≤ (1 - pGoodF m) * finEnt (3 ^ (3 * m)) normBad :=
      mul_nonneg hpt_nn (finEnt_nonneg hnb_nn hnb_sum)
    grind

private theorem pAF_nonneg (m : Nat) (hm : 6 ≤ m) (a : Nat) : 0 ≤ pAF m a :=
  sumRangeR_nonneg fun z _ => normGoodF_nonneg m hm (a + z * 3 ^ m)

private theorem pAF_sum_one (m : Nat) (hm : 6 ≤ m) : sumRangeR (3 ^ m) (pAF m) = 1 := by
  have hM3 : 3 ^ (3 * m) = 3 ^ (2 * m) * 3 ^ m := by
    rw [← Nat.pow_add, show 2 * m + m = 3 * m by omega]
  have h := sumRangeR_mul_decomp (3 ^ (2 * m)) (3 ^ m) (normGoodF m)
  rw [← hM3, normGoodF_sum_one m hm] at h
  exact h.symm

private theorem pAF_le_syrProb (m : Nat) (hm : 6 ≤ m) (a : Nat) (ha : a < 3 ^ m) :
    pGoodF m * pAF m a ≤ syrProb m a := by
  have hpg_ne : pGoodF m ≠ 0 := (ne_of_lt (pGoodF_pos m hm)).symm
  have h1 : pGoodF m * pAF m a = sumRangeR (3 ^ (2 * m)) (fun z => goodProb m (3 * m) (2 * m) (a + z * 3 ^ m)) := by
    unfold pAF normGoodF
    rw [← sumRangeR_mul_left]
    exact sumRangeR_congr fun z _ => by rw [mul_comm, div_mul_cancel hpg_ne]
  rw [h1, ← projMod_syrProb (M := 3 * m) (k := m) (by omega) a ha]
  unfold projMod
  rw [show 3 * m - m = 2 * m by omega]
  exact sumRangeR_le fun z _ => by
    have := goodProb_le_syrProb m (3 * m) (2 * m) (a + z * 3 ^ m)
    rwa [show 2 * m + m = 3 * m by omega] at this

private theorem entA_ge_syrProb (m : Nat) (hm : 6 ≤ m) :
    finEnt (3 ^ m) (syrProb m) - 3 * eln 3 - eln 2 ≤ pGoodF m * finEnt (3 ^ m) (pAF m) := by
  have hpg_pos := pGoodF_pos m hm
  have hpt_nn := one_sub_pGoodF_nonneg m
  have hpt_le := one_sub_pGoodF_le m (by omega)
  by_cases hpt0 : 1 - pGoodF m = 0
  · have hpg1 : pGoodF m = 1 := by grind
    have hdiff0 : sumRangeR (3 ^ m) (fun a => syrProb m a - pGoodF m * pAF m a) = 0 := by
      rw [sumRangeR_sub, syrProb_sum_one m, sumRangeR_mul_left, pAF_sum_one m hm, hpg1]; grind
    have heq : ∀ a, a < 3 ^ m → pAF m a = syrProb m a := by
      intro a ha
      have h0 := sumRangeR_eq_zero_of_nonneg (fun u hu => by have := pAF_le_syrProb m hm u hu; grind) hdiff0 a ha
      rw [hpg1, one_mul] at h0; grind
    rw [hpg1, one_mul, finEnt_congr heq]
    have hln3p : 0 ≤ eln 3 := by rw [← eln_one]; exact eln_mono (by grind) (by grind)
    have hln2p : 0 ≤ eln 2 := by rw [← eln_one]; exact eln_mono (by grind) (by grind)
    grind
  · have hptp : 0 < 1 - pGoodF m := ⟨hpt_nn, fun h => hpt0 h.symm⟩
    let qA : Nat → EReal := fun a => (syrProb m a - pGoodF m * pAF m a) / (1 - pGoodF m)
    have hqA_nn : ∀ a, a < 3 ^ m → 0 ≤ qA a := fun a ha =>
      div_nonneg (by have := pAF_le_syrProb m hm a ha; grind) (le_of_lt hptp)
    have hqA_sum : sumRangeR (3 ^ m) qA = 1 := by
      dsimp only [qA]
      rw [sumRangeR_congr (fun a _ => div_eq_mul_inv _ _), sumRangeR_mul_right,
          sumRangeR_sub, syrProb_sum_one m, sumRangeR_mul_left, pAF_sum_one m hm, mul_one]
      exact mul_inv_cancel hpt0
    have hmix := finEnt_mix2_le (M := 3 ^ m) (t := 1 - pGoodF m) (P := pAF m) (Q := qA)
      hpt_nn (by have := le_of_lt hpg_pos; grind) (fun a _ => pAF_nonneg m hm a) (pAF_sum_one m hm) hqA_nn hqA_sum
    have hmix_eq : ∀ a, a < 3 ^ m → (1 - (1 - pGoodF m)) * pAF m a + (1 - pGoodF m) * qA a = syrProb m a := by
      intro a _
      have h1t : 1 - (1 - pGoodF m) = pGoodF m := by grind
      rw [h1t]; dsimp only [qA]; rw [mul_comm (1 - pGoodF m), div_mul_cancel hpt0]; grind
    rw [finEnt_congr hmix_eq] at hmix
    have h1t : 1 - (1 - pGoodF m) = pGoodF m := by grind
    rw [h1t] at hmix
    have hqA_le : finEnt (3 ^ m) qA ≤ ofNat m * eln 3 := by
      have hle := finEnt_le_eln (M := 3 ^ m) (pow3_pos_sv m) hqA_nn hqA_sum
      have hln : eln (ofNat (3 ^ m)) = ofNat m * eln 3 := by
        have h3 : ofNat 3 = (3 : EReal) := rfl
        rw [ofNat_pow, h3, eln_pow (by grind : (0 : EReal) < 3)]
      rwa [hln] at hle
    have hpt_qA : (1 - pGoodF m) * finEnt (3 ^ m) qA ≤ 3 * eln 3 := by
      have hm1 := mul_le_mul_of_nonneg_left hqA_le hpt_nn
      have hm2 := mul_le_mul_of_nonneg_right hpt_le
        (mul_nonneg (ofNat_nonneg m) (by rw [← eln_one]; exact eln_mono (by grind : (0 : EReal) < 1) (by grind : (1 : EReal) ≤ 3)))
      have hcan := mul_inv_cancel (ne_of_lt (ofNat_pos (by omega : 0 < m))).symm
      have h3eq : (3 / ofNat m) * (ofNat m * eln 3) = 3 * eln 3 := by rw [div_eq_mul_inv]; grind
      rw [h3eq] at hm2
      exact le_trans hm1 hm2
    grind

private theorem JUSF_nonneg (m : Nat) (hm : 6 ≤ m) (u S : Nat) : 0 ≤ JUSF m u S :=
  div_nonneg (sumRangeR_nonneg fun x _ => by
    split
    · exact le_of_lt (inv_pos (ofNat_pos (pow2_pos_sv (3 * m))))
    · exact le_refl 0) (le_of_lt (pGoodF_pos m hm))

private theorem JUSF_atom (m : Nat) (hm : 6 ≤ m) (u S : Nat) (hS : S < 3 * m + 1)
    (hpos : 0 < JUSF m u S) : JUSF m u S = inv (ofNat (2 ^ S)) / pGoodF m := by
  have hsum_pos : 0 < sumRangeR (2 ^ (3 * m)) (fun x =>
      if m ≤ popCount (3 * m) x ∧ bitU m (3 * m) (2 * m) x = u ∧ stopPos m (3 * m) x = S
      then inv (ofNat (2 ^ (3 * m))) else 0) := by
    unfold JUSF at hpos
    exact Classical.byContradiction fun hle => by
      have hle0 := not_lt.mp hle
      have h0 : sumRangeR (2 ^ (3 * m)) (fun x =>
          if m ≤ popCount (3 * m) x ∧ bitU m (3 * m) (2 * m) x = u ∧ stopPos m (3 * m) x = S
          then inv (ofNat (2 ^ (3 * m))) else 0) = 0 :=
        le_antisymm hle0 (sumRangeR_nonneg fun x _ => by
          split
          · exact le_of_lt (inv_pos (ofNat_pos (pow2_pos_sv (3 * m))))
          · exact le_refl 0)
      rw [h0, div_eq_mul_inv, zero_mul] at hpos; exact lt_irrefl 0 hpos
  have hex : ∃ x0, x0 < 2 ^ (3 * m) ∧ m ≤ popCount (3 * m) x0 ∧
      bitU m (3 * m) (2 * m) x0 = u ∧ stopPos m (3 * m) x0 = S := by
    apply Classical.byContradiction; intro hall
    have h0 : sumRangeR (2 ^ (3 * m)) (fun x =>
        if m ≤ popCount (3 * m) x ∧ bitU m (3 * m) (2 * m) x = u ∧ stopPos m (3 * m) x = S
        then inv (ofNat (2 ^ (3 * m))) else 0) = 0 := by
      rw [sumRangeR_congr (g := fun _ => 0) (fun x hx => by
        have hnot : ¬ (m ≤ popCount (3 * m) x ∧ bitU m (3 * m) (2 * m) x = u ∧ stopPos m (3 * m) x = S) :=
          fun hc => hall ⟨x, hx, hc⟩
        simp only [hnot, ↓reduceIte]), sumRangeR_zero_fn]
    rw [h0] at hsum_pos; exact lt_irrefl 0 hsum_pos
  obtain ⟨x0, _, hx0_pop, hx0_U, hx0_S⟩ := hex
  unfold JUSF; congr 1
  have hcongr : sumRangeR (2 ^ (3 * m)) (fun x =>
      if m ≤ popCount (3 * m) x ∧ bitU m (3 * m) (2 * m) x = u ∧ stopPos m (3 * m) x = S
      then inv (ofNat (2 ^ (3 * m))) else 0) =
      sumRangeR (2 ^ (3 * m)) (fun x => if x % 2 ^ S = x0 % 2 ^ S then inv (ofNat (2 ^ (3 * m))) else 0) := by
    apply sumRangeR_congr; intro x _
    have hiff : (m ≤ popCount (3 * m) x ∧ bitU m (3 * m) (2 * m) x = u ∧ stopPos m (3 * m) x = S) ↔
        x % 2 ^ S = x0 % 2 ^ S := by
      constructor
      · intro ⟨hp, hU, hSx⟩
        have hinj := bitU_inj_3m m (by omega) x x0 hp hx0_pop (by rw [hU, hx0_U]) (by rw [hSx, hx0_S])
        rwa [hSx, hx0_S] at hinj
      · intro hpref
        rw [← hx0_S] at hpref
        obtain ⟨hp, hSx, hUx⟩ := bitU_congr_mod m (3 * m) (2 * m) x0 x hx0_pop hpref.symm
        exact ⟨hp, by rw [hUx, hx0_U], by rw [hSx, hx0_S]⟩
    by_cases h : x % 2 ^ S = x0 % 2 ^ S
    · simp only [h, hiff.mpr h, and_self, ↓reduceIte]
    · have h' : ¬ (m ≤ popCount (3 * m) x ∧ bitU m (3 * m) (2 * m) x = u ∧ stopPos m (3 * m) x = S) :=
        fun hc => h (hiff.mp hc)
      simp only [h, h', ↓reduceIte]
  rw [hcongr]
  exact count_mod_pow2 (3 * m) S (x0 % 2 ^ S) (by omega) (Nat.mod_lt _ (pow2_pos_sv S))

private theorem JUSF_sum_one (m : Nat) (hm : 6 ≤ m) :
    sumRangeR (3 ^ (3 * m)) (fun u => sumRangeR (3 * m + 1) (fun S => JUSF m u S)) = 1 := by
  have hpg_ne : pGoodF m ≠ 0 := (ne_of_lt (pGoodF_pos m hm)).symm
  unfold JUSF
  have h1 : sumRangeR (3 ^ (3 * m)) (fun u => sumRangeR (3 * m + 1) (fun S =>
      (sumRangeR (2 ^ (3 * m)) (fun x =>
        if m ≤ popCount (3 * m) x ∧ bitU m (3 * m) (2 * m) x = u ∧ stopPos m (3 * m) x = S
        then inv (ofNat (2 ^ (3 * m))) else 0)) / pGoodF m)) =
      (sumRangeR (2 ^ (3 * m)) (fun x => sumRangeR (3 ^ (3 * m)) (fun u => sumRangeR (3 * m + 1) (fun S =>
        if m ≤ popCount (3 * m) x ∧ bitU m (3 * m) (2 * m) x = u ∧ stopPos m (3 * m) x = S
        then inv (ofNat (2 ^ (3 * m))) else 0)))) / pGoodF m := by
    rw [div_eq_mul_inv]
    have hpull : sumRangeR (3 ^ (3 * m)) (fun u => sumRangeR (3 * m + 1) (fun S =>
        (sumRangeR (2 ^ (3 * m)) (fun x =>
          if m ≤ popCount (3 * m) x ∧ bitU m (3 * m) (2 * m) x = u ∧ stopPos m (3 * m) x = S
          then inv (ofNat (2 ^ (3 * m))) else 0)) / pGoodF m)) =
        (sumRangeR (3 ^ (3 * m)) (fun u => sumRangeR (3 * m + 1) (fun S =>
          sumRangeR (2 ^ (3 * m)) (fun x =>
            if m ≤ popCount (3 * m) x ∧ bitU m (3 * m) (2 * m) x = u ∧ stopPos m (3 * m) x = S
            then inv (ofNat (2 ^ (3 * m))) else 0)))) * inv (pGoodF m) := by
      rw [← sumRangeR_mul_right]
      apply sumRangeR_congr; intro u _
      rw [← sumRangeR_mul_right]
      exact sumRangeR_congr fun S _ => div_eq_mul_inv _ _
    rw [hpull]; congr 1
    rw [sumRangeR_congr (fun u _ => sumRangeR_swap (3 * m + 1) (2 ^ (3 * m)) _),
        sumRangeR_swap (3 ^ (3 * m)) (2 ^ (3 * m)) _]
  rw [h1]
  have hpick : sumRangeR (2 ^ (3 * m)) (fun x => sumRangeR (3 ^ (3 * m)) (fun u => sumRangeR (3 * m + 1) (fun S =>
      if m ≤ popCount (3 * m) x ∧ bitU m (3 * m) (2 * m) x = u ∧ stopPos m (3 * m) x = S
      then inv (ofNat (2 ^ (3 * m))) else 0))) = pGoodF m := by
    unfold pGoodF
    apply sumRangeR_congr; intro x _
    by_cases hp : m ≤ popCount (3 * m) x
    · simp only [hp, true_and, ↓reduceIte]
      have hinner : ∀ u, sumRangeR (3 * m + 1) (fun S =>
          if bitU m (3 * m) (2 * m) x = u ∧ stopPos m (3 * m) x = S then inv (ofNat (2 ^ (3 * m))) else 0) =
          if bitU m (3 * m) (2 * m) x = u then inv (ofNat (2 ^ (3 * m))) else 0 := by
        intro u
        by_cases hu : bitU m (3 * m) (2 * m) x = u
        · simp only [hu, true_and, ↓reduceIte]
          exact sumRangeR_ite_eq_symm (3 * m + 1) (stopPos m (3 * m) x) _ (by have := stopPos_le m (3 * m) x; omega)
        · simp only [hu, false_and, ↓reduceIte, sumRangeR_zero_fn]
      rw [sumRangeR_congr (fun u _ => hinner u)]
      have hult : bitU m (3 * m) (2 * m) x < 3 ^ (3 * m) := by
        have := bitU_lt m (3 * m) (2 * m) x; rwa [show 2 * m + m = 3 * m by omega] at this
      exact sumRangeR_ite_eq_symm (3 ^ (3 * m)) (bitU m (3 * m) (2 * m) x) _ hult
    · simp only [hp, false_and, ↓reduceIte, sumRangeR_zero_fn]
  rw [hpick, div_eq_mul_inv, mul_inv_cancel hpg_ne]

private theorem JUSF_ent_eq (m : Nat) (hm : 6 ≤ m) :
    -(sumRangeR (3 ^ (3 * m)) (fun u => sumRangeR (3 * m + 1) (fun S => xlogx (JUSF m u S)))) =
    eln (pGoodF m) + eln 2 * meanSF m := by
  have hpg_pos := pGoodF_pos m hm
  have hpt : ∀ u, u < 3 ^ (3 * m) → ∀ S, S < 3 * m + 1 →
      -(xlogx (JUSF m u S)) = JUSF m u S * (eln (pGoodF m) + eln 2 * ofNat S) := by
    intro u _ S hS
    by_cases h0 : JUSF m u S = 0
    · rw [h0, xlogx_zero, zero_mul]; grind
    · have hpos : 0 < JUSF m u S := ⟨JUSF_nonneg m hm u S, fun h => h0 h.symm⟩
      have hat := JUSF_atom m hm u S hS hpos
      rw [xlogx_pos hpos, hat, eln_div (inv_pos (ofNat_pos (pow2_pos_sv S))) hpg_pos,
          eln_inv (ofNat_pos (pow2_pos_sv S))]
      have hln2 : eln (ofNat (2 ^ S)) = ofNat S * eln 2 := by
        have h2 : ofNat 2 = (2 : EReal) := rfl
        rw [ofNat_pow, h2, eln_pow (by grind : (0 : EReal) < 2)]
      rw [hln2, ← hat]; grind
  have hneg : -(sumRangeR (3 ^ (3 * m)) (fun u => sumRangeR (3 * m + 1) (fun S => xlogx (JUSF m u S)))) =
      sumRangeR (3 ^ (3 * m)) (fun u => sumRangeR (3 * m + 1) (fun S => -(xlogx (JUSF m u S)))) := by
    have h1 : -(sumRangeR (3 ^ (3 * m)) (fun u => sumRangeR (3 * m + 1) (fun S => xlogx (JUSF m u S)))) =
        (-1 : EReal) * sumRangeR (3 ^ (3 * m)) (fun u => sumRangeR (3 * m + 1) (fun S => xlogx (JUSF m u S))) := by grind
    rw [h1, ← sumRangeR_mul_left]
    apply sumRangeR_congr; intro u _
    rw [← sumRangeR_mul_left]
    exact sumRangeR_congr fun S _ => by grind
  rw [hneg, sumRangeR_congr (fun u hu => sumRangeR_congr (fun S hS => hpt u hu S hS))]
  have hsep : sumRangeR (3 ^ (3 * m)) (fun u => sumRangeR (3 * m + 1) (fun S =>
        JUSF m u S * (eln (pGoodF m) + eln 2 * ofNat S))) =
      sumRangeR (3 ^ (3 * m)) (fun u => sumRangeR (3 * m + 1) (fun S => JUSF m u S * eln (pGoodF m))) +
      sumRangeR (3 ^ (3 * m)) (fun u => sumRangeR (3 * m + 1) (fun S => JUSF m u S * (eln 2 * ofNat S))) := by
    rw [← sumRangeR_add]
    exact sumRangeR_congr fun u _ => by
      rw [← sumRangeR_add]; exact sumRangeR_congr fun S _ => mul_add _ _ _
  rw [hsep]
  congr 1
  · rw [sumRangeR_congr (fun u _ => sumRangeR_mul_right (eln (pGoodF m)) (3 * m + 1) _),
        sumRangeR_mul_right, JUSF_sum_one m hm, one_mul]
  · rw [sumRangeR_swap]
    unfold meanSF pSF
    rw [← sumRangeR_mul_left]
    apply sumRangeR_congr; intro S _
    rw [sumRangeR_mul_right]; grind

private theorem pSF_eq (m : Nat) (S : Nat) :
    pSF m S =
    (sumRangeR (2 ^ (3 * m)) (fun x =>
      if m ≤ popCount (3 * m) x ∧ stopPos m (3 * m) x = S then inv (ofNat (2 ^ (3 * m))) else 0)) / pGoodF m := by
  unfold pSF JUSF
  rw [sumRangeR_congr (fun u _ => div_eq_mul_inv _ _), sumRangeR_mul_right, div_eq_mul_inv]
  congr 1
  rw [sumRangeR_swap]
  apply sumRangeR_congr; intro x _
  by_cases h1 : m ≤ popCount (3 * m) x ∧ stopPos m (3 * m) x = S
  · simp only [h1.1, h1.2, true_and, and_true, ↓reduceIte]
    have hult : bitU m (3 * m) (2 * m) x < 3 ^ (3 * m) := by
      have := bitU_lt m (3 * m) (2 * m) x; rwa [show 2 * m + m = 3 * m by omega] at this
    exact sumRangeR_ite_eq_symm (3 ^ (3 * m)) (bitU m (3 * m) (2 * m) x) _ hult
  · have hnot : ∀ u, ¬ (m ≤ popCount (3 * m) x ∧ bitU m (3 * m) (2 * m) x = u ∧ stopPos m (3 * m) x = S) :=
      fun u ⟨ha, _, hc⟩ => h1 ⟨ha, hc⟩
    simp only [h1, ↓reduceIte]
    rw [sumRangeR_congr (g := fun _ => 0) (fun u _ => by simp only [hnot u, ↓reduceIte]), sumRangeR_zero_fn]

private theorem smallS_eq (m : Nat) (L1 : Nat) :
    sumRangeR (3 * m + 1) (fun S => if S ≤ L1 then pSF m S else 0) =
    (sumRangeR (2 ^ (3 * m)) (fun x =>
      if m ≤ popCount (3 * m) x ∧ stopPos m (3 * m) x ≤ L1 then inv (ofNat (2 ^ (3 * m))) else 0)) / pGoodF m := by
  rw [sumRangeR_congr (fun S _ => by rw [pSF_eq m S]), div_eq_mul_inv]
  have hcongr : sumRangeR (3 * m + 1) (fun S => if S ≤ L1 then
      (sumRangeR (2 ^ (3 * m)) (fun x =>
        if m ≤ popCount (3 * m) x ∧ stopPos m (3 * m) x = S then inv (ofNat (2 ^ (3 * m))) else 0)) / pGoodF m
      else 0) =
      sumRangeR (3 * m + 1) (fun S => (if S ≤ L1 then
        sumRangeR (2 ^ (3 * m)) (fun x =>
          if m ≤ popCount (3 * m) x ∧ stopPos m (3 * m) x = S then inv (ofNat (2 ^ (3 * m))) else 0)
        else 0) * inv (pGoodF m)) :=
    sumRangeR_congr fun S _ => by
      by_cases hSL : S ≤ L1
      · simp only [hSL, ↓reduceIte, div_eq_mul_inv]
      · simp only [hSL, ↓reduceIte, zero_mul]
  rw [hcongr, sumRangeR_mul_right]; congr 1
  have hpull : sumRangeR (3 * m + 1) (fun S => if S ≤ L1 then
      sumRangeR (2 ^ (3 * m)) (fun x =>
        if m ≤ popCount (3 * m) x ∧ stopPos m (3 * m) x = S then inv (ofNat (2 ^ (3 * m))) else 0)
      else 0) =
      sumRangeR (3 * m + 1) (fun S => sumRangeR (2 ^ (3 * m)) (fun x =>
        if S ≤ L1 ∧ m ≤ popCount (3 * m) x ∧ stopPos m (3 * m) x = S then inv (ofNat (2 ^ (3 * m))) else 0)) := by
    apply sumRangeR_congr; intro S _
    by_cases hSL : S ≤ L1
    · simp only [hSL, true_and, ↓reduceIte]
    · simp only [hSL, false_and, ↓reduceIte, sumRangeR_zero_fn]
  rw [hpull, sumRangeR_swap]
  apply sumRangeR_congr; intro x _
  by_cases hgood : m ≤ popCount (3 * m) x ∧ stopPos m (3 * m) x ≤ L1
  · have hcongr2 : sumRangeR (3 * m + 1) (fun S =>
        if S ≤ L1 ∧ m ≤ popCount (3 * m) x ∧ stopPos m (3 * m) x = S then inv (ofNat (2 ^ (3 * m))) else 0) =
        sumRangeR (3 * m + 1) (fun S => if stopPos m (3 * m) x = S then inv (ofNat (2 ^ (3 * m))) else 0) := by
      apply sumRangeR_congr; intro S _
      by_cases he : stopPos m (3 * m) x = S
      · subst he; simp only [hgood.1, hgood.2, and_self, ↓reduceIte]
      · simp only [he, and_false, ↓reduceIte]
    rw [hcongr2, sumRangeR_ite_eq_symm (3 * m + 1) (stopPos m (3 * m) x) _ (by have := stopPos_le m (3 * m) x; omega)]
    simp only [hgood, and_self, ↓reduceIte]
  · simp only [hgood, ↓reduceIte]
    rw [sumRangeR_congr (g := fun _ => 0) (fun S _ => by
      have hnot : ¬ (S ≤ L1 ∧ m ≤ popCount (3 * m) x ∧ stopPos m (3 * m) x = S) := by
        intro ⟨h1, h2, h3⟩; exact hgood ⟨h2, by omega⟩
      simp only [hnot, ↓reduceIte]), sumRangeR_zero_fn]

private theorem smallS_le_cheb (m : Nat) (hm : 20000 ≤ m) :
    sumRangeR (3 * m + 1) (fun S => if S ≤ (9 * m) / 5 then pSF m S else 0) ≤ 100 / ofNat m := by
  let L1 := (9 * m) / 5
  have hL1_le : L1 ≤ 3 * m := by dsimp only [L1]; omega
  have hL1_lt_2m : L1 < 2 * m := by dsimp only [L1]; omega
  have hm6 : 6 ≤ m := by omega
  rw [smallS_eq m L1]
  have hnum_le : sumRangeR (2 ^ (3 * m)) (fun x =>
      if m ≤ popCount (3 * m) x ∧ stopPos m (3 * m) x ≤ L1 then inv (ofNat (2 ^ (3 * m))) else 0) ≤
      sumRangeR (2 ^ (3 * m)) (fun x => if m ≤ popCount L1 x then inv (ofNat (2 ^ (3 * m))) else 0) := by
    apply sumRangeR_le; intro x _
    by_cases h : m ≤ popCount (3 * m) x ∧ stopPos m (3 * m) x ≤ L1
    · have hpc : m ≤ popCount L1 x := (stopPos_le_iff_popCount m L1 (3 * m) x hL1_le h.1).mp h.2
      simp only [h, hpc, ↓reduceIte]; exact le_refl _
    · simp only [h, ↓reduceIte]
      split
      · exact le_of_lt (inv_pos (ofNat_pos (pow2_pos_sv (3 * m))))
      · exact le_refl 0
  have hproj := sumRangeR_popCount_proj L1 (3 * m) hL1_le (fun c => decide (m ≤ c))
  have hproj_eq : sumRangeR (2 ^ (3 * m)) (fun x => if m ≤ popCount L1 x then inv (ofNat (2 ^ (3 * m))) else 0) =
      sumRangeR (2 ^ L1) (fun u => if m ≤ popCount L1 u then inv (ofNat (2 ^ L1)) else 0) := by
    have hL_c : sumRangeR (2 ^ (3 * m)) (fun x => if m ≤ popCount L1 x then inv (ofNat (2 ^ (3 * m))) else 0) =
        sumRangeR (2 ^ (3 * m)) (fun x => if decide (m ≤ popCount L1 x) then inv (ofNat (2 ^ (3 * m))) else 0) :=
      sumRangeR_congr fun x _ => by by_cases h : m ≤ popCount L1 x <;> simp [h]
    have hR_c : sumRangeR (2 ^ L1) (fun u => if m ≤ popCount L1 u then inv (ofNat (2 ^ L1)) else 0) =
        sumRangeR (2 ^ L1) (fun u => if decide (m ≤ popCount L1 u) then inv (ofNat (2 ^ L1)) else 0) :=
      sumRangeR_congr fun u _ => by by_cases h : m ≤ popCount L1 u <;> simp [h]
    rw [hL_c, hR_c]; exact hproj
  have hcheb := popCount_chebyshev_ge L1 m hL1_lt_2m
  have h50 : ofNat L1 / ofNat ((2 * m - L1) * (2 * m - L1)) ≤ 50 / ofNat m := by
    have hnat : L1 * m ≤ 50 * ((2 * m - L1) * (2 * m - L1)) := by
      have hd : m / 5 ≤ 2 * m - L1 := by dsimp only [L1]; omega
      have hL1_ub : L1 ≤ 2 * m := by dsimp only [L1]; omega
      have hsq : (m / 5) * (m / 5) ≤ (2 * m - L1) * (2 * m - L1) := Nat.mul_le_mul hd hd
      have h25 : L1 * m ≤ 50 * ((m / 5) * (m / 5)) := by
        have hm5 : m ≤ 5 * (m / 5) + 4 := by omega
        have hm5_ge : 4000 ≤ m / 5 := by omega
        have h1 : m * m ≤ (5 * (m / 5) + 4) * (5 * (m / 5) + 4) := Nat.mul_le_mul hm5 hm5
        have h2 : (5 * (m / 5) + 4) * (5 * (m / 5) + 4) =
            25 * ((m / 5) * (m / 5)) + 40 * (m / 5) + 16 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
          have : 5 * (m / 5) * (5 * (m / 5)) = 25 * ((m / 5) * (m / 5)) := by
            rw [Nat.mul_assoc 5, ← Nat.mul_assoc (m / 5) 5, Nat.mul_comm (m / 5) 5,
                Nat.mul_assoc 5 (m / 5), ← Nat.mul_assoc 5 5]
          omega
        have h3 : 40 * (m / 5) + 16 ≤ (m / 5) * (m / 5) := by
          have := Nat.mul_le_mul_right (m / 5) hm5_ge; omega
        have h5L1 : 5 * L1 ≤ 9 * m := by dsimp only [L1]; omega
        have hmul5 := Nat.mul_le_mul_right m h5L1
        rw [Nat.mul_assoc 5 L1 m, Nat.mul_assoc 9 m m] at hmul5
        omega
      have h50s := Nat.mul_le_mul_left 50 hsq
      omega
    have hR := ofNat_le_iff.mpr hnat
    rw [ofNat_mul, ofNat_mul] at hR
    have h50eq : ofNat 50 = (50 : EReal) := rfl
    rw [h50eq] at hR
    have hmpos : (0 : EReal) < ofNat m := ofNat_pos (by omega)
    have hdpos : (0 : EReal) < ofNat ((2 * m - L1) * (2 * m - L1)) :=
      ofNat_pos (Nat.mul_pos (by dsimp only [L1]; omega) (by dsimp only [L1]; omega))
    rw [div_le_iff hdpos]
    have hcan := mul_inv_cancel (ne_of_lt hmpos).symm
    have hm1 := mul_le_mul_of_nonneg_right hR (le_of_lt (inv_pos hmpos))
    clear hnum_le hproj hproj_eq hcheb hnat hL1_le hL1_lt_2m hm hm6
    rw [div_eq_mul_inv]; grind
  have hnum_le50 : sumRangeR (2 ^ (3 * m)) (fun x =>
      if m ≤ popCount (3 * m) x ∧ stopPos m (3 * m) x ≤ L1 then inv (ofNat (2 ^ (3 * m))) else 0) ≤
      50 / ofNat m :=
    le_trans hnum_le (by rw [hproj_eq]; exact le_trans hcheb h50)
  have hdiv_le : (sumRangeR (2 ^ (3 * m)) (fun x =>
      if m ≤ popCount (3 * m) x ∧ stopPos m (3 * m) x ≤ L1 then inv (ofNat (2 ^ (3 * m))) else 0)) / pGoodF m ≤
      (50 / ofNat m) / ((1 : EReal) / 2) := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul hnum_le50 (inv_le_inv (div_pos (by grind) (by grind)) (pGoodF_ge_half m hm6))
      (le_of_lt (inv_pos (pGoodF_pos m hm6))) (div_nonneg (by grind) (ofNat_nonneg m))
  have h100 : (50 / ofNat m) / ((1 : EReal) / 2) = 100 / ofNat m := by
    clear hnum_le hproj hproj_eq hcheb h50 hnum_le50 hdiv_le hL1_le hL1_lt_2m hm hm6
    have h2ne : (2 : EReal) ≠ 0 := by grind
    have hinv2 : (2 : EReal) * inv 2 = 1 := mul_inv_cancel h2ne
    have hinv_half : inv ((1 : EReal) / 2) = 2 := by
      have := mul_inv_cancel (x := (1 : EReal) / 2) (by
        intro h0; have := congrArg (· * 2) h0; rw [div_mul_cancel h2ne, zero_mul] at this; grind)
      simp only [div_eq_mul_inv] at this ⊢; grind
    rw [div_eq_mul_inv (y := (1 : EReal) / 2), hinv_half, div_eq_mul_inv, div_eq_mul_inv]; grind
  rwa [h100] at hdiv_le

private theorem meanSF_ge (m : Nat) (hm : 20000 ≤ m) :
    ((9 : EReal) / 5) * ofNat m - 201 ≤ meanSF m := by
  have hm6 : 6 ≤ m := by omega
  let L1 := (9 * m) / 5
  have hpS_sum : sumRangeR (3 * m + 1) (pSF m) = 1 := by
    unfold pSF; rw [sumRangeR_swap, JUSF_sum_one m hm6]
  have hpS_nn : ∀ S, S < 3 * m + 1 → 0 ≤ pSF m S := fun S _ =>
    sumRangeR_nonneg fun u _ => JUSF_nonneg m hm6 u S
  have hsmall := smallS_le_cheb m hm
  have hpt : ∀ S, S < 3 * m + 1 →
      ofNat L1 * (if S ≤ L1 then 0 else pSF m S) ≤ ofNat S * pSF m S := by
    intro S hS
    by_cases hle : S ≤ L1
    · simp only [hle, ↓reduceIte, mul_zero]; exact mul_nonneg (ofNat_nonneg S) (hpS_nn S hS)
    · simp only [hle, ↓reduceIte]
      exact mul_le_mul_of_nonneg_right (ofNat_le_iff.mpr (by omega)) (hpS_nn S hS)
  have hsum := sumRangeR_le hpt
  rw [sumRangeR_mul_left] at hsum
  have hcomp : sumRangeR (3 * m + 1) (fun S => if S ≤ L1 then 0 else pSF m S) =
      1 - sumRangeR (3 * m + 1) (fun S => if S ≤ L1 then pSF m S else 0) := by
    have hadd : sumRangeR (3 * m + 1) (fun S => (if S ≤ L1 then pSF m S else 0) + (if S ≤ L1 then 0 else pSF m S)) =
        sumRangeR (3 * m + 1) (pSF m) :=
      sumRangeR_congr fun S _ => by by_cases h : S ≤ L1 <;> simp only [h, ↓reduceIte, add_zero, zero_add]
    rw [sumRangeR_add, hpS_sum] at hadd; grind
  rw [hcomp] at hsum
  have hbig : ofNat L1 * (1 - 100 / ofNat m) ≤ meanSF m :=
    le_trans (mul_le_mul_of_nonneg_left (by grind) (ofNat_nonneg L1)) hsum
  have hL1_lo : ((9 : EReal) / 5) * ofNat m - 1 ≤ ofNat L1 := by
    have hnat : 9 * m ≤ 5 * L1 + 5 := by dsimp only [L1]; omega
    have hR := ofNat_le_iff.mpr hnat
    rw [ofNat_add, ofNat_mul, ofNat_mul] at hR
    have h5 : ofNat 5 = (5 : EReal) := rfl
    have h9 : ofNat 9 = (9 : EReal) := rfl
    rw [h5, h9] at hR
    have hinv5 : inv (5 : EReal) * 5 = 1 := inv_mul_cancel (by grind)
    have hm1 := mul_le_mul_of_nonneg_left hR (le_of_lt (inv_pos (by grind : (0 : EReal) < 5)))
    have hR1 : inv (5 : EReal) * (5 * ofNat L1 + 5) = ofNat L1 + 1 := by
      rw [mul_add, ← mul_assoc, hinv5, one_mul]
    rw [hR1] at hm1
    have hL1 : inv (5 : EReal) * (9 * ofNat m) = ((9 : EReal) / 5) * ofNat m := by
      rw [div_eq_mul_inv]; grind
    rw [hL1] at hm1
    clear hnat hm hm6 hsmall hpt hsum hcomp hbig hpS_sum hpS_nn hR h5 h9 hinv5 hR1 hL1
    grind
  have hL1_hi : ofNat L1 ≤ 2 * ofNat m := by
    have hR := ofNat_le_iff.mpr (show L1 ≤ 2 * m by dsimp only [L1]; omega)
    rw [ofNat_mul] at hR; exact hR
  have hprod : ofNat L1 * (100 / ofNat m) ≤ 200 := by
    have hm1 := mul_le_mul_of_nonneg_right hL1_hi (div_nonneg (by grind : (0 : EReal) ≤ 100) (ofNat_nonneg m))
    have hcan := mul_inv_cancel (ne_of_lt (ofNat_pos (by omega : 0 < m))).symm
    clear hm hm6 hsmall hpt hsum hcomp hbig hpS_sum hpS_nn hL1_lo hL1_hi
    have h200 : (2 * ofNat m) * (100 / ofNat m) = 200 := by rw [div_eq_mul_inv]; grind
    rwa [h200] at hm1
  have hexp : ofNat L1 * (1 - 100 / ofNat m) = ofNat L1 - ofNat L1 * (100 / ofNat m) := by grind
  rw [hexp] at hbig
  clear hm hm6 hsmall hpt hsum hcomp hpS_sum hpS_nn hL1_hi hexp
  grind

private theorem pASF_nonneg (m : Nat) (hm : 6 ≤ m) (idx : Nat) : 0 ≤ pASF m idx :=
  sumRangeR_nonneg fun _ _ => JUSF_nonneg m hm _ _

private theorem pASF_sum_one (m : Nat) (hm : 6 ≤ m) :
    sumRangeR (3 ^ m * (3 * m + 1)) (pASF m) = 1 := by
  have hL1p : 0 < 3 * m + 1 := Nat.zero_lt_succ _
  have hM3 : 3 ^ (3 * m) = 3 ^ (2 * m) * 3 ^ m := by
    rw [← Nat.pow_add, show 2 * m + m = 3 * m by omega]
  unfold pASF
  rw [sumRangeR_div_mod (3 ^ m) (3 * m + 1)]
  have h1 : sumRangeR (3 ^ m) (fun a => sumRangeR (3 * m + 1) (fun S =>
        sumRangeR (3 ^ (2 * m)) (fun b => JASBF m (a * (3 * m + 1) + S) b))) =
      sumRangeR (3 ^ (3 * m)) (fun u => sumRangeR (3 * m + 1) (fun S => JUSF m u S)) := by
    rw [hM3, sumRangeR_mul_decomp (3 ^ (2 * m)) (3 ^ m)]
    apply sumRangeR_congr; intro a _
    rw [sumRangeR_swap]
    apply sumRangeR_congr; intro b _
    apply sumRangeR_congr; intro S hS
    have hdiv : (a * (3 * m + 1) + S) / (3 * m + 1) = a := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hL1p, Nat.div_eq_of_lt hS, Nat.zero_add]
    have hmod : (a * (3 * m + 1) + S) % (3 * m + 1) = S := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hS]
    unfold JASBF; rw [hdiv, hmod]
  rw [h1, JUSF_sum_one m hm]

private theorem HBgivenASF_ge (m : Nat) (hm : 20000 ≤ m) :
    ofNat m / 20 ≤ HBgivenASF m := by
  have hm6 : 6 ≤ m := by omega
  have hL1p : 0 < 3 * m + 1 := Nat.zero_lt_succ _
  have hM3 : 3 ^ (3 * m) = 3 ^ (2 * m) * 3 ^ m := by
    rw [← Nat.pow_add, show 2 * m + m = 3 * m by omega]
  have hchain := finEnt_chain_rule (3 ^ m * (3 * m + 1)) (3 ^ (2 * m)) (JASBF m)
    (fun _ _ _ _ => JUSF_nonneg m hm6 _ _)
  dsimp only at hchain
  have hJASB_ent : -(sumRangeR (3 ^ m * (3 * m + 1)) (fun idx =>
        sumRangeR (3 ^ (2 * m)) (fun b => xlogx (JASBF m idx b)))) =
      -(sumRangeR (3 ^ (3 * m)) (fun u => sumRangeR (3 * m + 1) (fun S => xlogx (JUSF m u S)))) := by
    congr 1
    rw [sumRangeR_div_mod (3 ^ m) (3 * m + 1), hM3, sumRangeR_mul_decomp (3 ^ (2 * m)) (3 ^ m)]
    apply sumRangeR_congr; intro a _
    rw [sumRangeR_swap]
    apply sumRangeR_congr; intro b _
    apply sumRangeR_congr; intro S hS
    have hdiv : (a * (3 * m + 1) + S) / (3 * m + 1) = a := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hL1p, Nat.div_eq_of_lt hS, Nat.zero_add]
    have hmod : (a * (3 * m + 1) + S) % (3 * m + 1) = S := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hS]
    unfold JASBF; rw [hdiv, hmod]
  rw [hJASB_ent, JUSF_ent_eq m hm6] at hchain
  have hpAS_ent_le : finEnt (3 ^ m * (3 * m + 1)) (pASF m) ≤ ofNat m * eln 3 + ofNat m / 40 := by
    have hle := finEnt_le_eln (M := 3 ^ m * (3 * m + 1)) (Nat.mul_pos (pow3_pos_sv m) hL1p)
      (fun idx _ => pASF_nonneg m hm6 idx) (pASF_sum_one m hm6)
    have hln : eln (ofNat (3 ^ m * (3 * m + 1))) = ofNat m * eln 3 + eln (ofNat (3 * m + 1)) := by
      rw [ofNat_mul, eln_mul (ofNat_pos (pow3_pos_sv m)) (ofNat_pos hL1p)]
      have h3 : ofNat 3 = (3 : EReal) := rfl
      rw [ofNat_pow, h3, eln_pow (by grind : (0 : EReal) < 3)]
    rw [hln] at hle
    have h3m1 := eln_3m1_le hm
    clear hchain hJASB_ent hL1p hM3 hm hm6
    grind
  have hln_pg : -(eln 2) ≤ eln (pGoodF m) := by
    have h1 := eln_mono (div_pos (by grind) (by grind)) (pGoodF_ge_half m hm6)
    rw [div_eq_mul_inv, one_mul, eln_inv (by grind : (0 : EReal) < 2)] at h1; exact h1
  have hln2_pos : 0 < eln 2 := lt_trans (div_pos (by grind) (by grind)) half_lt_eln2
  have hln2_le1 : eln 2 ≤ 1 := by have := eln_le_sub_one (by grind : (0 : EReal) < 2); grind
  have hgap := nine_fifths_eln2_sub_eln3_ge
  have hmean_mul := mul_le_mul_of_nonneg_left (meanSF_ge m hm) (le_of_lt hln2_pos)
  have hgap_mul := mul_le_mul_of_nonneg_right hgap (ofNat_nonneg m)
  have hm20k : (20000 : EReal) ≤ ofNat m := ofNat_le_iff.mpr hm
  have hchain_rw : HBgivenASF m = eln (pGoodF m) + eln 2 * meanSF m - finEnt (3 ^ m * (3 * m + 1)) (pASF m) := by
    have hch : eln (pGoodF m) + eln 2 * meanSF m = finEnt (3 ^ m * (3 * m + 1)) (pASF m) + HBgivenASF m := hchain
    clear hchain hJASB_ent hL1p hM3 hm hm6 hpAS_ent_le hln_pg hmean_mul hgap_mul hm20k
    grind
  rw [hchain_rw]
  clear hchain hJASB_ent hL1p hM3 hm hm6 hchain_rw
  have hinv10 : (10 : EReal) * inv 10 = 1 := mul_inv_cancel (by grind)
  have hinv20 : (20 : EReal) * inv 20 = 1 := mul_inv_cancel (by grind)
  have hinv40 : (40 : EReal) * inv 40 = 1 := mul_inv_cancel (by grind)
  have h40_eq : ofNat m / 10 - ofNat m / 40 - ofNat m / 20 = ofNat m / 40 := by
    have hmul : (40 : EReal) * (ofNat m / 10 - ofNat m / 40 - ofNat m / 20) = (40 : EReal) * (ofNat m / 40) := by
      simp only [div_eq_mul_inv]; grind
    have := inv_mul_cancel (x := (40 : EReal)) (by grind); grind
  have hconst_le : (202 : EReal) ≤ ofNat m / 40 := by
    rw [le_div_iff (by grind : (0 : EReal) < 40)]; grind
  have h10_eq : ((1 : EReal) / 10) * ofNat m = ofNat m / 10 := by simp only [div_eq_mul_inv]; grind
  have h1 : eln 2 * (((9 : EReal) / 5) * ofNat m - 201) - ofNat m * eln 3 =
      (((9 : EReal) / 5) * eln 2 - eln 3) * ofNat m - 201 * eln 2 := by grind
  grind

private theorem normGoodF_decomp (m : Nat) (hm : 6 ≤ m) (a : Nat) (ha : a < 3 ^ m)
    (z : Nat) (hz : z < 3 ^ (2 * m)) :
    normGoodF m (a + z * 3 ^ m) =
    sumRangeR (3 * m + 1) (fun S => pASF m (a * (3 * m + 1) + S) *
      convZ (3 ^ (2 * m)) (fun x => syrProb (2 * m) ((2 ^ S * x) % 3 ^ (2 * m)))
        (QasF m (a * (3 * m + 1) + S)) z) := by
  let L := 3 * m
  let M1 := 3 ^ m
  let M2 := 3 ^ (2 * m)
  let M3 := 3 ^ (3 * m)
  have hL1p : 0 < L + 1 := Nat.zero_lt_succ L
  have hM1p : 0 < M1 := pow3_pos_sv m
  have hM2p : 0 < M2 := pow3_pos_sv (2 * m)
  have hM3_eq : M3 = M2 * M1 := by
    dsimp only [M3, M2, M1]; rw [← Nat.pow_add, show 2 * m + m = 3 * m by omega]
  have h2m_m : 2 * m + m = 3 * m := by omega
  have hs_lt : a + z * M1 < M3 := by
    rw [hM3_eq]; have := Nat.mul_le_mul_right M1 (show z + 1 ≤ M2 by omega); rw [Nat.add_mul, Nat.one_mul] at this; omega
  unfold normGoodF
  rw [goodProb_eq_bitstring_sum m L (2 * m) (a + z * M1) (by rwa [h2m_m])]
  -- Step A: Expand RHS using `pASF * QasF = JASBF`
  have hRHS_eq : sumRangeR (L + 1) (fun S => pASF m (a * (L + 1) + S) *
      convZ M2 (fun x => syrProb (2 * m) ((2 ^ S * x) % M2)) (QasF m (a * (L + 1) + S)) z) =
      sumRangeR (L + 1) (fun S => sumRangeR M2 (fun x => sumRangeR M2 (fun b =>
        if (x + b) % M2 = z then syrProb (2 * m) ((2 ^ S * x) % M2) * JUSF m (a + b * M1) S else 0))) := by
    apply sumRangeR_congr; intro S hS
    let idx := a * (L + 1) + S
    have hdiv : idx / (L + 1) = a := by
      dsimp only [idx]; rw [Nat.add_comm, Nat.add_mul_div_right _ _ hL1p, Nat.div_eq_of_lt hS, Nat.zero_add]
    have hmod : idx % (L + 1) = S := by
      dsimp only [idx]; rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hS]
    unfold convZ
    rw [← sumRangeR_mul_left]
    apply sumRangeR_congr; intro x _
    rw [← sumRangeR_mul_left]
    apply sumRangeR_congr; intro b hb
    by_cases hxb : (x + b) % M2 = z
    · simp only [hxb, ↓reduceIte]
      have hmul_Q : pASF m idx * QasF m idx b = JUSF m (a + b * M1) S := by
        by_cases hp0 : pASF m idx = 0
        · have hJ0 := sumRangeR_eq_zero_of_nonneg (fun b' _ => JUSF_nonneg m hm _ _) hp0 b hb
          unfold JASBF at hJ0; rw [hdiv, hmod] at hJ0
          rw [hp0, zero_mul, hJ0]
        · have hpp : 0 < pASF m idx := ⟨pASF_nonneg m hm idx, fun h => hp0 h.symm⟩
          unfold QasF; simp only [hpp, ↓reduceIte]
          rw [mul_comm, div_mul_cancel hp0]; unfold JASBF; rw [hdiv, hmod]
      rw [← hmul_Q]; grind
    · simp only [hxb, ↓reduceIte, mul_zero]
  rw [hRHS_eq]
  -- Step B: Reindex `x ↦ (inv2Mod M2 ^ S * y) % M2`
  have hRHS_y : sumRangeR (L + 1) (fun S => sumRangeR M2 (fun x => sumRangeR M2 (fun b =>
      if (x + b) % M2 = z then syrProb (2 * m) ((2 ^ S * x) % M2) * JUSF m (a + b * M1) S else 0))) =
      sumRangeR (L + 1) (fun S => sumRangeR M2 (fun y => sumRangeR M2 (fun b =>
        if (b + inv2Mod M2 ^ S * y) % M2 = z then syrProb (2 * m) y * JUSF m (a + b * M1) S else 0))) := by
    apply sumRangeR_congr; intro S _
    have hM2_odd : M2 % 2 = 1 := pow3_odd_sv (2 * m)
    have hM2_gt1 : 1 < M2 := by
      dsimp only [M2]; have := pow3_pos_sv (2 * m - 1); have he : 2 * m = (2 * m - 1) + 1 := by omega
      rw [he, Nat.pow_succ]; omega
    have hinv2S : (2 ^ S * inv2Mod M2 ^ S) % M2 = 1 := two_pow_mul_inv2Mod_pow M2 S hM2_odd hM2_gt1
    have hbij := sumRangeR_bij M2 (fun y => (inv2Mod M2 ^ S * y) % M2) (fun x => (2 ^ S * x) % M2)
      (fun x => sumRangeR M2 (fun b => if (x + b) % M2 = z then syrProb (2 * m) ((2 ^ S * x) % M2) * JUSF m (a + b * M1) S else 0))
      (fun _ _ => Nat.mod_lt _ hM2p) (fun _ _ => Nat.mod_lt _ hM2p)
      (fun y hy => by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc,
            Nat.mul_mod (2 ^ S * _), hinv2S, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hy])
      (fun x hx => by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc, Nat.mul_comm (inv2Mod M2 ^ S),
            Nat.mul_mod (2 ^ S * _), hinv2S, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hx])
    rw [← hbij]
    apply sumRangeR_congr; intro y hy
    apply sumRangeR_congr; intro b _
    have h2x : (2 ^ S * ((inv2Mod M2 ^ S * y) % M2)) % M2 = y := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc,
          Nat.mul_mod (2 ^ S * _), hinv2S, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hy]
    have hmod_eq : ((inv2Mod M2 ^ S * y) % M2 + b) % M2 = (b + inv2Mod M2 ^ S * y) % M2 := by
      rw [Nat.add_comm, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [h2x, hmod_eq]
  rw [hRHS_y]
  -- Step C: Unfold `JUSF` and pull `x < 2^L` outside
  unfold JUSF
  have hpull_div : sumRangeR (L + 1) (fun S => sumRangeR M2 (fun y => sumRangeR M2 (fun b =>
      if (b + inv2Mod M2 ^ S * y) % M2 = z then
        syrProb (2 * m) y * ((sumRangeR (2 ^ L) (fun x =>
          if m ≤ popCount L x ∧ bitU m L (2 * m) x = a + b * M1 ∧ stopPos m L x = S
          then inv (ofNat (2 ^ L)) else 0)) / pGoodF m)
      else 0))) =
      (sumRangeR (2 ^ L) (fun x =>
        sumRangeR (L + 1) (fun S => sumRangeR M2 (fun y => sumRangeR M2 (fun b =>
          if (b + inv2Mod M2 ^ S * y) % M2 = z ∧ m ≤ popCount L x ∧ bitU m L (2 * m) x = a + b * M1 ∧ stopPos m L x = S
          then syrProb (2 * m) y * inv (ofNat (2 ^ L)) else 0))))) / pGoodF m := by
    rw [div_eq_mul_inv]
    have h1 : sumRangeR (L + 1) (fun S => sumRangeR M2 (fun y => sumRangeR M2 (fun b =>
        if (b + inv2Mod M2 ^ S * y) % M2 = z then
          syrProb (2 * m) y * ((sumRangeR (2 ^ L) (fun x =>
            if m ≤ popCount L x ∧ bitU m L (2 * m) x = a + b * M1 ∧ stopPos m L x = S
            then inv (ofNat (2 ^ L)) else 0)) / pGoodF m)
        else 0))) =
        sumRangeR (L + 1) (fun S => sumRangeR M2 (fun y => sumRangeR M2 (fun b =>
          sumRangeR (2 ^ L) (fun x =>
            (if (b + inv2Mod M2 ^ S * y) % M2 = z ∧ m ≤ popCount L x ∧ bitU m L (2 * m) x = a + b * M1 ∧ stopPos m L x = S
             then syrProb (2 * m) y * inv (ofNat (2 ^ L)) else 0) * inv (pGoodF m))))) := by
      apply sumRangeR_congr; intro S _
      apply sumRangeR_congr; intro y _
      apply sumRangeR_congr; intro b _
      by_cases hbz : (b + inv2Mod M2 ^ S * y) % M2 = z
      · simp only [hbz, true_and, ↓reduceIte, div_eq_mul_inv]
        rw [← sumRangeR_mul_right, ← sumRangeR_mul_left]
        apply sumRangeR_congr; intro x _
        by_cases hc : m ≤ popCount L x ∧ bitU m L (2 * m) x = a + b * M1 ∧ stopPos m L x = S
        · simp only [hc, and_self, ↓reduceIte]; grind
        · simp only [hc, ↓reduceIte, mul_zero, zero_mul]
      · simp only [hbz, false_and, ↓reduceIte, zero_mul, sumRangeR_zero_fn]
    rw [h1]
    rw [sumRangeR_congr (fun S _ => by
      rw [sumRangeR_congr (fun y _ => by
        rw [sumRangeR_congr (fun b _ => sumRangeR_mul_right (inv (pGoodF m)) (2 ^ L) _), sumRangeR_mul_right]),
        sumRangeR_mul_right]), sumRangeR_mul_right]
    congr 1
    rw [sumRangeR_congr (fun S _ => by
      rw [sumRangeR_congr (fun y _ => sumRangeR_swap M2 (2 ^ L) _), sumRangeR_swap M2 (2 ^ L) _]),
      sumRangeR_swap (L + 1) (2 ^ L) _]
  rw [hpull_div]; congr 1
  rw [← sumRangeR_mul_left]
  apply sumRangeR_congr; intro x _
  by_cases hpop : m ≤ popCount L x
  · simp only [hpop, true_and, ↓reduceIte]
    rw [← sumRangeR_mul_left]
    have hSlt : stopPos m L x < L + 1 := by have := stopPos_le m L x; omega
    have hpickS : sumRangeR (L + 1) (fun S => sumRangeR M2 (fun y => sumRangeR M2 (fun b =>
        if (b + inv2Mod M2 ^ S * y) % M2 = z ∧ bitU m L (2 * m) x = a + b * M1 ∧ stopPos m L x = S
        then syrProb (2 * m) y * inv (ofNat (2 ^ L)) else 0))) =
        sumRangeR M2 (fun y => sumRangeR M2 (fun b =>
          if (b + inv2Mod M2 ^ stopPos m L x * y) % M2 = z ∧ bitU m L (2 * m) x = a + b * M1
          then syrProb (2 * m) y * inv (ofNat (2 ^ L)) else 0)) := by
      have hcongr : sumRangeR (L + 1) (fun S => sumRangeR M2 (fun y => sumRangeR M2 (fun b =>
          if (b + inv2Mod M2 ^ S * y) % M2 = z ∧ bitU m L (2 * m) x = a + b * M1 ∧ stopPos m L x = S
          then syrProb (2 * m) y * inv (ofNat (2 ^ L)) else 0))) =
          sumRangeR (L + 1) (fun S => if stopPos m L x = S then
            sumRangeR M2 (fun y => sumRangeR M2 (fun b =>
              if (b + inv2Mod M2 ^ stopPos m L x * y) % M2 = z ∧ bitU m L (2 * m) x = a + b * M1
              then syrProb (2 * m) y * inv (ofNat (2 ^ L)) else 0)) else 0) := by
        apply sumRangeR_congr; intro S _
        by_cases hSx : stopPos m L x = S
        · subst hSx; simp only [and_true, ↓reduceIte]
        · simp only [hSx, and_false, ↓reduceIte, sumRangeR_zero_fn]
      rw [hcongr, sumRangeR_ite_eq_symm (L + 1) (stopPos m L x) _ hSlt]
    rw [hpickS]
    apply sumRangeR_congr; intro y _
    let u := bitU m L (2 * m) x
    let Sx := stopPos m L x
    have hult : u < M3 := by have := bitU_lt m L (2 * m) x; rwa [h2m_m] at this
    have hdiv_lt : u / M1 < M2 := by
      have hdm := Nat.div_add_mod u M1
      by_cases h : u / M1 < M2
      · exact h
      · have := Nat.mul_le_mul_left M1 (show M2 ≤ u / M1 by omega)
        rw [Nat.mul_comm M1 M2, ← hM3_eq] at this; omega
    have hinv_M2 : (inv2Mod M3 ^ Sx) % M2 = (inv2Mod M2 ^ Sx) % M2 := by
      have hbase : inv2Mod M3 % M2 = inv2Mod M2 % M2 := by
        have hiter : ∀ d, inv2Mod (3 ^ (2 * m + d)) % M2 = inv2Mod M2 % M2 := by
          intro d
          induction d with
          | zero => rfl
          | succ d ihd =>
            have hstep := inv2Mod_pow3_mod (2 * m + d)
            have hdvd : M2 ∣ 3 ^ (2 * m + d) := ⟨3 ^ d, by dsimp only [M2]; rw [Nat.pow_add]⟩
            obtain ⟨q, hq⟩ := hdvd
            have hm1 : inv2Mod (3 ^ (2 * m + d + 1)) % M2 = (inv2Mod (3 ^ (2 * m + d + 1)) % 3 ^ (2 * m + d)) % M2 := by
              rw [hq, Nat.mod_mul_right_mod]
            have hm2 : inv2Mod (3 ^ (2 * m + d)) % M2 = (inv2Mod (3 ^ (2 * m + d)) % 3 ^ (2 * m + d)) % M2 := by
              rw [hq, Nat.mod_mul_right_mod]
            rw [show 2 * m + (d + 1) = 2 * m + d + 1 by omega, hm1, hstep, ← hm2, ihd]
        have := hiter m; rwa [h2m_m] at this
      have hpow_step : ∀ e, (inv2Mod M3 ^ e) % M2 = (inv2Mod M2 ^ e) % M2 := by
        intro e
        induction e with
        | zero => rfl
        | succ e ihe => rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, ihe, hbase, ← Nat.mul_mod]
      exact hpow_step Sx
    have hcond_M3 : (u + M1 * (inv2Mod M3 ^ Sx * y)) % M3 = a + z * M1 ↔
        (u % M1 = a ∧ (u / M1 + inv2Mod M2 ^ Sx * y) % M2 = z) := by
      have hdm := Nat.div_add_mod u M1
      have hsum : u + M1 * (inv2Mod M3 ^ Sx * y) = u % M1 + (u / M1 + inv2Mod M3 ^ Sx * y) * M1 := by
        rw [Nat.add_mul, Nat.mul_comm M1 (u / M1), Nat.mul_comm M1 (inv2Mod M3 ^ Sx * y)] at *; omega
      have hmod_M3 : (u % M1 + (u / M1 + inv2Mod M3 ^ Sx * y) * M1) % M3 =
          u % M1 + ((u / M1 + inv2Mod M3 ^ Sx * y) % M2) * M1 := by
        have hdm2 := Nat.div_add_mod (u / M1 + inv2Mod M3 ^ Sx * y) M2
        have h1 : u % M1 + (u / M1 + inv2Mod M3 ^ Sx * y) * M1 =
            (u % M1 + ((u / M1 + inv2Mod M3 ^ Sx * y) % M2) * M1) +
            ((u / M1 + inv2Mod M3 ^ Sx * y) / M2) * M3 := by
          have hm := congrArg (· * M1) hdm2.symm
          rw [Nat.add_mul (M2 * _)] at hm
          have hre : M2 * ((u / M1 + inv2Mod M3 ^ Sx * y) / M2) * M1 =
              ((u / M1 + inv2Mod M3 ^ Sx * y) / M2) * M3 := by
            rw [Nat.mul_comm M2, Nat.mul_assoc, hM3_eq]
          rw [hre] at hm; omega
        have hlt : u % M1 + ((u / M1 + inv2Mod M3 ^ Sx * y) % M2) * M1 < M3 := by
          have h1' := Nat.mod_lt u hM1p
          have h2' := Nat.mod_lt (u / M1 + inv2Mod M3 ^ Sx * y) hM2p
          have hle := Nat.mul_le_mul_right M1 (show (u / M1 + inv2Mod M3 ^ Sx * y) % M2 + 1 ≤ M2 by omega)
          rw [Nat.add_mul, Nat.one_mul, ← hM3_eq] at hle; omega
        rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
      have htop_mod : (u / M1 + inv2Mod M3 ^ Sx * y) % M2 = (u / M1 + inv2Mod M2 ^ Sx * y) % M2 := by
        rw [Nat.add_mod, Nat.mul_mod (inv2Mod M3 ^ Sx), hinv_M2, ← Nat.mul_mod (inv2Mod M2 ^ Sx), ← Nat.add_mod]
      rw [hsum, hmod_M3, htop_mod]
      constructor
      · intro heq
        have hmod := congrArg (· % M1) heq
        rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right, Nat.mod_mod, Nat.mod_eq_of_lt ha] at hmod
        have hmul : ((u / M1 + inv2Mod M2 ^ Sx * y) % M2) * M1 = z * M1 := by omega
        exact ⟨hmod, Nat.eq_of_mul_eq_mul_right hM1p hmul⟩
      · intro ⟨h1, h2⟩; rw [h1, h2]
    by_cases hua : u % M1 = a
    · have hu_eq : ∀ b, b < M2 → (u = a + b * M1 ↔ b = u / M1) := by
        intro b _
        have hdm := Nat.div_add_mod u M1
        constructor
        · intro heq; rw [heq, Nat.add_mul_div_right _ _ hM1p, Nat.div_eq_of_lt ha, Nat.zero_add]
        · intro heq; rw [heq, ← hua, Nat.mul_comm (u / M1) M1]; omega
      have hpick_b : sumRangeR M2 (fun b =>
          if (b + inv2Mod M2 ^ Sx * y) % M2 = z ∧ u = a + b * M1
          then syrProb (2 * m) y * inv (ofNat (2 ^ L)) else 0) =
          if (u / M1 + inv2Mod M2 ^ Sx * y) % M2 = z
          then syrProb (2 * m) y * inv (ofNat (2 ^ L)) else 0 := by
        have hcongr : sumRangeR M2 (fun b =>
            if (b + inv2Mod M2 ^ Sx * y) % M2 = z ∧ u = a + b * M1
            then syrProb (2 * m) y * inv (ofNat (2 ^ L)) else 0) =
            sumRangeR M2 (fun b => if b = u / M1 then
              (if (u / M1 + inv2Mod M2 ^ Sx * y) % M2 = z
               then syrProb (2 * m) y * inv (ofNat (2 ^ L)) else 0) else 0) := by
          apply sumRangeR_congr; intro b hb
          by_cases hbu : b = u / M1
          · rw [hbu]
            have hu' : u = a + u / M1 * M1 := (hu_eq (u / M1) hdiv_lt).mpr rfl
            by_cases htop : (u / M1 + inv2Mod M2 ^ Sx * y) % M2 = z
            · simp only [htop, true_and, ↓reduceIte]
              split
              · rfl
              · next h => exact absurd hu' h
            · simp only [htop, false_and, ↓reduceIte]
          · have hne : u ≠ a + b * M1 := fun hc => hbu ((hu_eq b hb).mp hc)
            simp only [hbu, hne, and_false, ↓reduceIte]
        rw [hcongr, sumRangeR_ite_eq M2 (u / M1) _ hdiv_lt]
      rw [hpick_b]
      rw [h2m_m]
      change inv (ofNat (2 ^ L)) * (if (u + M1 * (inv2Mod M3 ^ Sx * y)) % M3 = a + z * M1 then syrProb (2 * m) y else 0) = _
      by_cases htop : (u / M1 + inv2Mod M2 ^ Sx * y) % M2 = z
      · have hM3c : (u + M1 * (inv2Mod M3 ^ Sx * y)) % M3 = a + z * M1 := hcond_M3.mpr ⟨hua, htop⟩
        simp only [hM3c, htop, ↓reduceIte]; grind
      · have hM3c : (u + M1 * (inv2Mod M3 ^ Sx * y)) % M3 ≠ a + z * M1 :=
          fun h => htop (hcond_M3.mp h).2
        simp only [hM3c, htop, ↓reduceIte, mul_zero]
    · have hM3c : (u + M1 * (inv2Mod M3 ^ Sx * y)) % M3 ≠ a + z * M1 :=
        fun h => hua (hcond_M3.mp h).1
      rw [h2m_m]
      change inv (ofNat (2 ^ L)) * (if (u + M1 * (inv2Mod M3 ^ Sx * y)) % M3 = a + z * M1 then syrProb (2 * m) y else 0) = _
      simp only [hM3c, ↓reduceIte, mul_zero]
      symm
      rw [sumRangeR_congr (g := fun _ => 0) (fun b _ => by
        have hne : u ≠ a + b * M1 := fun hc => hua (by
          rw [hc, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha])
        change (if (b + inv2Mod M2 ^ Sx * y) % M2 = z ∧ u = a + b * M1 then _ else 0) = 0
        simp only [hne, and_false, ↓reduceIte]), sumRangeR_zero_fn]
  · simp only [hpop, false_and, and_false, ↓reduceIte, mul_zero]
    symm
    rw [sumRangeR_congr (g := fun _ => 0) (fun _ _ => by
      rw [sumRangeR_congr (g := fun _ => 0) (fun _ _ => sumRangeR_zero_fn M2), sumRangeR_zero_fn M2]),
      sumRangeR_zero_fn (L + 1)]

private theorem cond_normGoodF_ge (m : Nat) (hm : 6 ≤ m) :
    sumRangeR (3 ^ m * (3 * m + 1)) (fun idx =>
      pASF m idx * finEnt (3 ^ (2 * m))
        (convZ (3 ^ (2 * m)) (fun x => syrProb (2 * m) ((2 ^ (idx % (3 * m + 1)) * x) % 3 ^ (2 * m)))
          (QasF m idx))) ≤
    sumRangeR (3 ^ m) (fun a =>
      pAF m a * finEnt (3 ^ (2 * m)) (fun z => if 0 < pAF m a then normGoodF m (a + z * 3 ^ m) / pAF m a else 0)) := by
  let L := 3 * m
  let M1 := 3 ^ m
  let M2 := 3 ^ (2 * m)
  have hM2p : 0 < M2 := pow3_pos_sv (2 * m)
  rw [sumRangeR_div_mod M1 (L + 1)]
  apply sumRangeR_le; intro a ha
  have hpA_eq_sum : pAF m a = sumRangeR (L + 1) (fun S => pASF m (a * (L + 1) + S)) := by
    unfold pAF
    rw [sumRangeR_congr (fun z hz => normGoodF_decomp m hm a ha z hz), sumRangeR_swap]
    apply sumRangeR_congr; intro S _
    rw [sumRangeR_mul_left]
    by_cases hp0 : pASF m (a * (L + 1) + S) = 0
    · rw [hp0, zero_mul]
    · have hpp : 0 < pASF m (a * (L + 1) + S) := ⟨pASF_nonneg m hm _, fun h => hp0 h.symm⟩
      have hQsum : sumRangeR M2 (QasF m (a * (L + 1) + S)) = 1 := by
        unfold QasF
        rw [sumRangeR_congr (g := fun b => JASBF m (a * (L + 1) + S) b * inv (pASF m (a * (L + 1) + S)))
              (fun b _ => by simp only [hpp, ↓reduceIte, div_eq_mul_inv]),
            sumRangeR_mul_right]
        exact mul_inv_cancel hp0
      have hSsum : sumRangeR M2 (fun x => syrProb (2 * m) ((2 ^ S * x) % M2)) = 1 := by
        have h2m1 : 2 * m = (2 * m - 1) + 1 := by omega
        have hbij := sumRangeR_mul_two_pow_bij (2 * m - 1) S (syrProb (2 * m))
        rw [← h2m1] at hbij
        dsimp only [M2]; rw [hbij, syrProb_sum_one (2 * m)]
      rw [convZ_sum_one hM2p hSsum hQsum, mul_one]
  by_cases hpA0 : pAF m a = 0
  · rw [hpA0, zero_mul]
    rw [hpA_eq_sum] at hpA0
    have hz := sumRangeR_eq_zero_of_nonneg (fun S _ => pASF_nonneg m hm _) hpA0
    rw [sumRangeR_congr (g := fun _ => 0) (fun S hS => by rw [hz S hS, zero_mul]), sumRangeR_zero_fn]
    exact le_refl 0
  · have hpAp : 0 < pAF m a := ⟨pAF_nonneg m hm a, fun h => hpA0 h.symm⟩
    let wS : Nat → EReal := fun S => pASF m (a * (L + 1) + S) / pAF m a
    let PS : Nat → Nat → EReal := fun S =>
      convZ M2 (fun x => syrProb (2 * m) ((2 ^ S * x) % M2)) (QasF m (a * (L + 1) + S))
    have hwS_nn : ∀ S, S < L + 1 → 0 ≤ wS S := fun S _ =>
      div_nonneg (pASF_nonneg m hm _) (le_of_lt hpAp)
    have hwS_1 : sumRangeR (L + 1) wS = 1 := by
      dsimp only [wS]
      rw [sumRangeR_congr (fun S _ => div_eq_mul_inv _ _), sumRangeR_mul_right, ← hpA_eq_sum]
      exact mul_inv_cancel hpA0
    have hPS_nn : ∀ S, S < L + 1 → ∀ z, z < M2 → 0 ≤ PS S z := fun S _ z _ =>
      convZ_nonneg (fun _ _ => syrProb_nonneg _ _) (fun b _ => by
        unfold QasF; split
        · exact div_nonneg (JUSF_nonneg m hm _ _) (le_of_lt (by assumption))
        · exact le_refl 0) z
    have hconc := finEnt_concave_sum (L + 1) M2 wS PS hwS_nn hwS_1 hPS_nn
    have hmix_eq : ∀ z, z < M2 → sumRangeR (L + 1) (fun S => wS S * PS S z) =
        if 0 < pAF m a then normGoodF m (a + z * M1) / pAF m a else 0 := by
      intro z hz
      simp only [hpAp, ↓reduceIte]
      rw [normGoodF_decomp m hm a ha z hz, div_eq_mul_inv, ← sumRangeR_mul_right]
      apply sumRangeR_congr; intro S _
      dsimp only [wS, PS]; rw [div_eq_mul_inv]; grind
    rw [finEnt_congr hmix_eq] at hconc
    have hmul := mul_le_mul_of_nonneg_left hconc (le_of_lt hpAp)
    have hL_eq : pAF m a * sumRangeR (L + 1) (fun S => wS S * finEnt M2 (PS S)) =
        sumRangeR (L + 1) (fun S => pASF m (a * (L + 1) + S) *
          finEnt M2 (convZ M2 (fun x => syrProb (2 * m) ((2 ^ ((a * (L + 1) + S) % (L + 1)) * x) % M2))
            (QasF m (a * (L + 1) + S)))) := by
      rw [← sumRangeR_mul_left]
      apply sumRangeR_congr; intro S hS
      have hmod : (a * (L + 1) + S) % (L + 1) = S := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hS]
      dsimp only [wS, PS]; rw [hmod]
      have hcan := mul_inv_cancel hpA0
      rw [div_eq_mul_inv]; grind
    rwa [hL_eq] at hmul

private theorem conv_gain_bound (m : Nat) (hm : 6 ≤ m) :
    finEnt (3 ^ (2 * m)) (syrProb (2 * m)) +
      (syrDelta (2 * m - 1) / 135) * ((HBgivenASF m * HBgivenASF m) / ofNat (2 * m)) ≤
    sumRangeR (3 ^ m * (3 * m + 1)) (fun idx =>
      pASF m idx * finEnt (3 ^ (2 * m))
        (convZ (3 ^ (2 * m)) (fun x => syrProb (2 * m) ((2 ^ (idx % (3 * m + 1)) * x) % 3 ^ (2 * m)))
          (QasF m idx))) := by
  let K_AS := 3 ^ m * (3 * m + 1)
  let M2 := 3 ^ (2 * m)
  have hpt : ∀ idx, idx < K_AS →
      pASF m idx * (finEnt M2 (syrProb (2 * m)) +
        (syrDelta (2 * m - 1) / 135) * ((finEnt M2 (QasF m idx) * finEnt M2 (QasF m idx)) / ofNat (2 * m))) ≤
      pASF m idx * finEnt M2 (convZ M2 (fun x => syrProb (2 * m) ((2 ^ (idx % (3 * m + 1)) * x) % M2)) (QasF m idx)) := by
    intro idx _
    by_cases hp0 : pASF m idx = 0
    · rw [hp0, zero_mul, zero_mul]; exact le_refl 0
    · have hpp : 0 < pASF m idx := ⟨pASF_nonneg m hm idx, fun h => hp0 h.symm⟩
      apply mul_le_mul_of_nonneg_left _ (pASF_nonneg m hm idx)
      have hQnn : ∀ b, b < M2 → 0 ≤ QasF m idx b := fun b _ => by
        unfold QasF; simp only [hpp, ↓reduceIte]
        exact div_nonneg (JUSF_nonneg m hm _ _) (le_of_lt hpp)
      have hQ1 : sumRangeR M2 (QasF m idx) = 1 := by
        unfold QasF
        rw [sumRangeR_congr (g := fun b => JASBF m idx b * inv (pASF m idx))
              (fun b _ => by simp only [hpp, ↓reduceIte, div_eq_mul_inv]),
            sumRangeR_mul_right]
        exact mul_inv_cancel hp0
      have hg := z3pow_syrProb_conv_gain (2 * m) (idx % (3 * m + 1)) (by omega) (QasF m idx) hQnn hQ1
      grind
  have hsum := sumRangeR_le hpt
  have hL_exp : sumRangeR K_AS (fun idx => pASF m idx * (finEnt M2 (syrProb (2 * m)) +
        (syrDelta (2 * m - 1) / 135) * ((finEnt M2 (QasF m idx) * finEnt M2 (QasF m idx)) / ofNat (2 * m)))) =
      finEnt M2 (syrProb (2 * m)) +
      ((syrDelta (2 * m - 1) / 135) / ofNat (2 * m)) *
        sumRangeR K_AS (fun idx => pASF m idx * (finEnt M2 (QasF m idx) * finEnt M2 (QasF m idx))) := by
    rw [sumRangeR_congr (fun idx _ => mul_add _ _ _), sumRangeR_add, sumRangeR_mul_right, pASF_sum_one m hm, one_mul]
    congr 1
    rw [← sumRangeR_mul_left]
    exact sumRangeR_congr fun idx _ => by simp only [div_eq_mul_inv]; grind
  rw [hL_exp] at hsum
  have hjen := sumRangeR_jensen_sq K_AS (pASF m) (fun idx => finEnt M2 (QasF m idx)) (fun idx _ => pASF_nonneg m hm idx)
  rw [pASF_sum_one m hm, one_mul] at hjen
  have hcoef_nn : 0 ≤ (syrDelta (2 * m - 1) / 135) / ofNat (2 * m) :=
    div_nonneg (div_nonneg (syrDelta_nonneg _) (by grind)) (ofNat_nonneg _)
  have hm_jen : ((syrDelta (2 * m - 1) / 135) / ofNat (2 * m)) * (HBgivenASF m * HBgivenASF m) ≤
      ((syrDelta (2 * m - 1) / 135) / ofNat (2 * m)) *
        sumRangeR K_AS (fun idx => pASF m idx * (finEnt M2 (QasF m idx) * finEnt M2 (QasF m idx))) :=
    mul_le_mul_of_nonneg_left hjen hcoef_nn
  have hrew : ((syrDelta (2 * m - 1) / 135) / ofNat (2 * m)) * (HBgivenASF m * HBgivenASF m) =
      (syrDelta (2 * m - 1) / 135) * ((HBgivenASF m * HBgivenASF m) / ofNat (2 * m)) := by
    simp only [div_eq_mul_inv]; grind
  rw [hrew] at hm_jen
  exact le_trans (add_le_add_left hm_jen _) hsum

/-- **Core Scale-Splitting Entropy Gain (`syrKL_split_gain`)**:
    For EVERY `m ≥ 20000`:
      `(syrDelta (2 * m - 1) / 216000) * ofNat m ≤
        syrKL m + syrKL (2 * m) - syrKL (3 * m) + 10 * eln 3`. -/
theorem syrKL_split_gain (m : Nat) (hm : 20000 ≤ m) :
    (syrDelta (2 * m - 1) / 216000) * ofNat m ≤
    syrKL m + syrKL (2 * m) - syrKL (3 * m) + 10 * eln 3 := by
  have hm6 : 6 ≤ m := by omega
  have hM3_eq : 3 ^ (3 * m) = 3 ^ (2 * m) * 3 ^ m := by
    rw [← Nat.pow_add, show 2 * m + m = 3 * m by omega]
  -- Chain rule on `normGoodF m`
  have hchain_ng := finEnt_chain_rule (3 ^ m) (3 ^ (2 * m)) (fun a z => normGoodF m (a + z * 3 ^ m))
    (fun _ _ _ _ => normGoodF_nonneg m hm6 _)
  dsimp only at hchain_ng
  have hng_L : -(sumRangeR (3 ^ m) (fun a => sumRangeR (3 ^ (2 * m)) (fun z => xlogx (normGoodF m (a + z * 3 ^ m))))) =
      finEnt (3 ^ (3 * m)) (normGoodF m) := by
    unfold finEnt; congr 1; rw [hM3_eq, sumRangeR_mul_decomp (3 ^ (2 * m)) (3 ^ m)]
  rw [hng_L] at hchain_ng
  have hchain_pA : finEnt (3 ^ (3 * m)) (normGoodF m) =
      finEnt (3 ^ m) (pAF m) +
      sumRangeR (3 ^ m) (fun a => pAF m a * finEnt (3 ^ (2 * m))
        (fun z => if 0 < pAF m a then normGoodF m (a + z * 3 ^ m) / pAF m a else 0)) := hchain_ng
  have hstep := le_trans (conv_gain_bound m hm6) (cond_normGoodF_ge m hm6)
  have hng_ent_ge : finEnt (3 ^ m) (pAF m) + finEnt (3 ^ (2 * m)) (syrProb (2 * m)) +
      (syrDelta (2 * m - 1) / 135) * ((HBgivenASF m * HBgivenASF m) / ofNat (2 * m)) ≤
      finEnt (3 ^ (3 * m)) (normGoodF m) := by
    rw [hchain_pA]; clear hchain_ng hchain_pA hng_L hM3_eq hm hm6; grind
  have hcomb := le_trans (mul_le_mul_of_nonneg_left hng_ent_ge (le_of_lt (pGoodF_pos m hm6))) (ent3m_ge_normGoodF m hm6)
  -- Bound `pGoodF m * H(syrProb (2*m)) ≥ H(syrProb (2*m)) - 6 * eln 3`
  have hEnt2m_pg : finEnt (3 ^ (2 * m)) (syrProb (2 * m)) - 6 * eln 3 ≤
      pGoodF m * finEnt (3 ^ (2 * m)) (syrProb (2 * m)) := by
    have hle := finEnt_le_eln (M := 3 ^ (2 * m)) (pow3_pos_sv (2 * m))
      (fun s _ => syrProb_nonneg (2 * m) s) (syrProb_sum_one (2 * m))
    have hln : eln (ofNat (3 ^ (2 * m))) = ofNat (2 * m) * eln 3 := by
      have h3 : ofNat 3 = (3 : EReal) := rfl
      rw [ofNat_pow, h3, eln_pow (by grind : (0 : EReal) < 3)]
    rw [hln, ofNat_mul] at hle
    have h2eq : ofNat 2 = (2 : EReal) := rfl
    rw [h2eq] at hle
    have hpt_le : (1 - pGoodF m) * finEnt (3 ^ (2 * m)) (syrProb (2 * m)) ≤ 6 * eln 3 := by
      have hm1 := mul_le_mul_of_nonneg_left hle (one_sub_pGoodF_nonneg m)
      have h2m_nn : (0 : EReal) ≤ 2 * ofNat m := mul_nonneg (by grind) (ofNat_nonneg m)
      have hln3_nn : (0 : EReal) ≤ eln 3 := by
        rw [← eln_one]; exact eln_mono (by grind : (0 : EReal) < 1) (by grind : (1 : EReal) ≤ 3)
      have hm2 := mul_le_mul_of_nonneg_right (one_sub_pGoodF_le m (by omega)) (mul_nonneg h2m_nn hln3_nn)
      have hcan := mul_inv_cancel (ne_of_lt (ofNat_pos (by omega : 0 < m))).symm
      clear hchain_ng hchain_pA hng_L hstep hng_ent_ge hcomb hM3_eq hm hm6 hle hln h2m_nn hln3_nn
      have h6eq : (3 / ofNat m) * (2 * ofNat m * eln 3) = 6 * eln 3 := by rw [div_eq_mul_inv]; grind
      rw [h6eq] at hm2
      exact le_trans hm1 hm2
    clear hchain_ng hchain_pA hng_L hstep hng_ent_ge hcomb hM3_eq hm hm6 hle hln
    grind
  -- Bound convolution gain term from below using `pGoodF m ≥ 1/2` and `HBgivenASF m ≥ m / 20`
  have hgain_lb : (syrDelta (2 * m - 1) / 216000) * ofNat m ≤
      pGoodF m * ((syrDelta (2 * m - 1) / 135) * ((HBgivenASF m * HBgivenASF m) / ofNat (2 * m))) := by
    have hHB := HBgivenASF_ge m hm
    have hsq_lb : (ofNat m / 20) * (ofNat m / 20) ≤ HBgivenASF m * HBgivenASF m :=
      mul_le_mul hHB hHB (div_nonneg (ofNat_nonneg m) (by grind))
        (le_trans (div_nonneg (ofNat_nonneg m) (by grind)) hHB)
    have hdiv_lb := mul_le_mul_of_nonneg_right hsq_lb (le_of_lt (inv_pos (ofNat_pos (by omega : 0 < 2 * m))))
    have hdel_lb := mul_le_mul_of_nonneg_left hdiv_lb (div_nonneg (syrDelta_nonneg (2 * m - 1)) (by grind : (0 : EReal) ≤ 135))
    have hpg_lb := mul_le_mul (pGoodF_ge_half m hm6) hdel_lb
      (mul_nonneg (div_nonneg (syrDelta_nonneg (2 * m - 1)) (by grind : (0 : EReal) ≤ 135))
        (mul_nonneg (sq_nonneg _) (le_of_lt (inv_pos (ofNat_pos (by omega : 0 < 2 * m))))))
      (le_of_lt (pGoodF_pos m hm6))
    have hident : ((1 : EReal) / 2) * ((syrDelta (2 * m - 1) / 135) *
        (((ofNat m / 20) * (ofNat m / 20)) * inv (ofNat (2 * m)))) =
        (syrDelta (2 * m - 1) / 216000) * ofNat m := by
      have hmpos : (0 : EReal) < ofNat m := ofNat_pos (by omega)
      have h2m_eq : ofNat (2 * m) = 2 * ofNat m := by rw [ofNat_mul]; rfl
      rw [h2m_eq, inv_mul_rev]
      have hcanm := mul_inv_cancel (ne_of_lt hmpos).symm
      clear hchain_ng hng_L hstep hng_ent_ge hcomb hEnt2m_pg hM3_eq hm hm6 hHB hsq_lb hdiv_lb hdel_lb hpg_lb
      have hinv2 := mul_inv_cancel (x := (2 : EReal)) (by grind)
      have hinv135 := mul_inv_cancel (x := (135 : EReal)) (by grind)
      have hinv20 := mul_inv_cancel (x := (20 : EReal)) (by grind)
      have hinv216k := mul_inv_cancel (x := (216000 : EReal)) (by grind)
      have hmul : (216000 : EReal) * (((1 : EReal) / 2) * ((syrDelta (2 * m - 1) / 135) *
          (((ofNat m / 20) * (ofNat m / 20)) * (inv (ofNat m) * inv 2)))) =
          (216000 : EReal) * ((syrDelta (2 * m - 1) / 216000) * ofNat m) := by
        simp only [div_eq_mul_inv]; grind
      have hinv216k' := inv_mul_cancel (x := (216000 : EReal)) (by grind)
      grind
    rw [div_eq_mul_inv (y := ofNat (2 * m))]
    rwa [hident] at hpg_lb
  have hKL_ident : finEnt (3 ^ (3 * m)) (syrProb (3 * m)) - finEnt (3 ^ m) (syrProb m) -
      finEnt (3 ^ (2 * m)) (syrProb (2 * m)) =
      syrKL m + syrKL (2 * m) - syrKL (3 * m) := by
    unfold syrKL
    rw [ofNat_mul, ofNat_mul]
    have h2 : ofNat 2 = (2 : EReal) := rfl
    have h3 : ofNat 3 = (3 : EReal) := rfl
    rw [h2, h3]; clear hchain_ng hng_L hstep hng_ent_ge hcomb hEnt2m_pg hgain_lb hM3_eq hm hm6; grind
  have hEntA := entA_ge_syrProb m hm6
  have hln2_le_ln3 : eln 2 ≤ eln 3 := eln_mono (by grind) (by grind)
  clear hchain_ng hng_L hstep hng_ent_ge hM3_eq hm hm6
  grind

/-- Concave upper bound `syrKL (2 * m) ≤ 2 * syrKL m` (immediate from `syrDelta_antitone`!). -/
theorem syrKL_two_mul_le (m : Nat) : syrKL (2 * m) ≤ 2 * syrKL m := by
  rw [syrKL_eq_sum_delta (2 * m), syrKL_eq_sum_delta m, show 2 * m = m + m by omega, sumRangeR_append]
  have hsecond : sumRangeR m (fun j => syrDelta (m + j)) ≤ sumRangeR m syrDelta :=
    sumRangeR_le fun j _ => syrDelta_anti_le (by omega)
  grind

/-- Elementary triadic bound `syrKL m / m ≤ eln 3`. -/
private theorem syrKL_div_le_eln3 (m : Nat) (hm : 1 ≤ m) :
    syrKL m / ofNat m ≤ eln 3 := by
  unfold syrKL
  have hnn := finEnt_nonneg (M := 3 ^ m) (p := syrProb m) (fun s _ => syrProb_nonneg m s) (syrProb_sum_one m)
  rw [div_le_iff (ofNat_pos (by omega : 0 < m))]
  grind

/-- **HEADLINE THEOREM (Unconditional Full Shannon Dimension 1 for the 3-adic Syracuse Measure)**:
    For EVERY `ε > 0`, there exists `K ≥ 3` such that `syrDelta (K - 1) < ε`!
    Equivalently, `lim_{K → ∞} (K * ln 3 - H(μ_K)) / K = 0` unconditionally! -/
theorem syracuse_kl_increment_vanishes :
    ∀ ε : EReal, 0 < ε → ∃ K : Nat, 3 ≤ K ∧ syrDelta (K - 1) < ε := by
  intro ε hε
  let m0 := 20000
  have hm0_ge : 20000 ≤ m0 := Nat.le_refl _
  -- Step 1: For every `t : Nat`, at `m_t = m0 * 3^t`:
  -- `syrDelta (2 * m_t - 1) / 216000 ≤ 3 * (syrKL m_t / m_t - syrKL (3 * m_t) / (3 * m_t)) + 10 * eln 3 / m_t`
  have hstep_t : ∀ t : Nat,
      let mt := m0 * 3 ^ t
      syrDelta (2 * mt - 1) / 216000 ≤
      3 * (syrKL mt / ofNat mt - syrKL (3 * mt) / ofNat (3 * mt)) + 10 * eln 3 / ofNat mt := by
    intro t mt
    have hmt_ge : 20000 ≤ mt := by
      dsimp only [mt, m0]; have := pow3_pos_sv t
      have := Nat.mul_le_mul_left 20000 this; omega
    have hmt_pos : (0 : EReal) < ofNat mt := ofNat_pos (by omega)
    have hcan := mul_inv_cancel (ne_of_lt hmt_pos).symm
    have hinv3 := mul_inv_cancel (x := (3 : EReal)) (by grind)
    have hsp := syrKL_split_gain mt hmt_ge
    have h2m := syrKL_two_mul_le mt
    have hcomb : (syrDelta (2 * mt - 1) / 216000) * ofNat mt ≤
        3 * syrKL mt - syrKL (3 * mt) + 10 * eln 3 := by grind
    have hmul := mul_le_mul_of_nonneg_right hcomb (le_of_lt (inv_pos hmt_pos))
    have hL : (syrDelta (2 * mt - 1) / 216000) * ofNat mt * inv (ofNat mt) =
        syrDelta (2 * mt - 1) / 216000 := by grind
    have hR : (3 * syrKL mt - syrKL (3 * mt) + 10 * eln 3) * inv (ofNat mt) =
        3 * (syrKL mt / ofNat mt - syrKL (3 * mt) / ofNat (3 * mt)) + 10 * eln 3 / ofNat mt := by
      have h3mt : ofNat (3 * mt) = 3 * ofNat mt := by rw [ofNat_mul]; rfl
      rw [h3mt]; simp only [div_eq_mul_inv, inv_mul_rev]; grind
    rwa [hL, hR] at hmul
  -- Step 2: Telescope `∑_{t < T}` for any `T ≥ 1`!
  have htelesc : ∀ T : Nat, 1 ≤ T →
      ofNat T * (syrDelta (m0 * 3 ^ T - 1) / 216000) ≤ 4 * eln 3 := by
    intro T hT
    have hsum_le : sumRangeR T (fun t => syrDelta (2 * (m0 * 3 ^ t) - 1) / 216000) ≤
        sumRangeR T (fun t =>
          3 * (syrKL (m0 * 3 ^ t) / ofNat (m0 * 3 ^ t) -
               syrKL (3 * (m0 * 3 ^ t)) / ofNat (3 * (m0 * 3 ^ t))) +
          10 * eln 3 / ofNat (m0 * 3 ^ t)) :=
      sumRangeR_le fun t _ => hstep_t t
    -- Lower bound LHS by `T * syrDelta (m0 * 3^T - 1) / 216000` using `syrDelta_anti_le`!
    have hLHS_ge : ofNat T * (syrDelta (m0 * 3 ^ T - 1) / 216000) ≤
        sumRangeR T (fun t => syrDelta (2 * (m0 * 3 ^ t) - 1) / 216000) := by
      rw [← sumRangeR_const]
      apply sumRangeR_le; intro t ht
      apply mul_le_mul_of_nonneg_right _ (le_of_lt (inv_pos (by grind : (0 : EReal) < 216000)))
      apply syrDelta_anti_le
      have hpow : 3 ^ (t + 1) ≤ 3 ^ T := Nat.pow_le_pow_right (by decide) (by omega)
      have hmul := Nat.mul_le_mul_left m0 hpow
      rw [Nat.pow_succ] at hmul
      have hpos : 0 < m0 * 3 ^ t := Nat.mul_pos (by dsimp only [m0]; omega) (pow3_pos_sv t)
      omega
    -- Exact telescoping of the first RHS sum!
    have htel : ∀ N : Nat,
        sumRangeR N (fun t => syrKL (m0 * 3 ^ t) / ofNat (m0 * 3 ^ t) -
          syrKL (3 * (m0 * 3 ^ t)) / ofNat (3 * (m0 * 3 ^ t))) =
        syrKL m0 / ofNat m0 - syrKL (m0 * 3 ^ N) / ofNat (m0 * 3 ^ N) := by
      intro N
      induction N with
      | zero => rw [sumRangeR_zero, Nat.pow_zero, Nat.mul_one]; grind
      | succ N ih =>
        rw [sumRangeR_succ, ih]
        have h3eq : 3 * (m0 * 3 ^ N) = m0 * 3 ^ (N + 1) := by
          rw [Nat.pow_succ]; grind
        rw [h3eq]; grind
    -- Bound the geometric tail sum `∑_{t < T} 10 * eln 3 / (m0 * 3^t) ≤ eln 3`!
    have hgeom : sumRangeR T (fun t => 10 * eln 3 / ofNat (m0 * 3 ^ t)) ≤ eln 3 := by
      have hpt : ∀ t, t < T → 10 * eln 3 / ofNat (m0 * 3 ^ t) ≤ (10 * eln 3 / ofNat m0) * ((1 : EReal) / 2) ^ t := by
        intro t _
        have h2le3 : 2 ^ t ≤ 3 ^ t := Nat.pow_le_pow_left (by decide) t
        have hinv_le : inv (ofNat (3 ^ t)) ≤ ((1 : EReal) / 2) ^ t := by
          have hhalf_pow : ∀ k : Nat, ((1 : EReal) / 2) ^ k = inv (ofNat (2 ^ k)) := by
            intro k
            induction k with
            | zero =>
              rw [Nat.pow_zero, ofNat_one]
              change (1 : EReal) = inv 1
              have := mul_inv_cancel (x := (1 : EReal)) (by grind); grind
            | succ k ihk =>
              change ((1 : EReal) / 2) ^ k * ((1 : EReal) / 2) = inv (ofNat (2 ^ (k + 1)))
              rw [ihk, Nat.pow_succ, ofNat_mul, inv_mul_rev, div_eq_mul_inv]
              have h2 : ofNat 2 = (2 : EReal) := rfl; rw [h2]; grind
          rw [hhalf_pow t]
          exact inv_le_inv (ofNat_pos (pow2_pos_sv t)) (ofNat_le_iff.mpr h2le3)
        rw [ofNat_mul, div_eq_mul_inv, inv_mul_rev, div_eq_mul_inv]
        have h10nn : 0 ≤ 10 * eln 3 * inv (ofNat m0) :=
          mul_nonneg (mul_nonneg (by grind) (by rw [← eln_one]; exact eln_mono (by grind) (by grind)))
            (le_of_lt (inv_pos (ofNat_pos (by dsimp only [m0]; omega))))
        have hm1 := mul_le_mul_of_nonneg_left hinv_le h10nn
        have hL_eq : 10 * eln 3 * (inv (ofNat (3 ^ t)) * inv (ofNat m0)) =
            (10 * eln 3 * inv (ofNat m0)) * inv (ofNat (3 ^ t)) := by grind
        rwa [← hL_eq] at hm1
      have hs := sumRangeR_le hpt
      rw [sumRangeR_mul_left] at hs
      have hhalf_le2 : sumRangeR T (fun t => ((1 : EReal) / 2) ^ t) ≤ 2 := by
        have h := half_pow_sum T
        have hnn : (0 : EReal) ≤ ((1 : EReal) / 2) ^ T * 2 :=
          mul_nonneg (pow_nonneg (div_nonneg (by grind) (by grind)) T) (by grind)
        grind
      have h10nn : 0 ≤ 10 * eln 3 / ofNat m0 :=
        div_nonneg (mul_nonneg (by grind) (by rw [← eln_one]; exact eln_mono (by grind) (by grind)))
          (ofNat_nonneg m0)
      have hm2 := mul_le_mul_of_nonneg_left hhalf_le2 h10nn
      have h20 : (10 * eln 3 / ofNat m0) * 2 ≤ eln 3 := by
        have hle1 : (20 : EReal) / ofNat m0 ≤ 1 := by
          rw [div_le_iff (ofNat_pos (by dsimp only [m0]; omega))]
          have : ofNat 20 ≤ ofNat m0 := ofNat_le_iff.mpr (by dsimp only [m0]; omega)
          have h20eq : ofNat 20 = (20 : EReal) := rfl; rw [h20eq] at this; grind
        have hln3_nn : 0 ≤ eln 3 := by rw [← eln_one]; exact eln_mono (by grind) (by grind)
        have h1 := mul_le_mul_of_nonneg_right hle1 hln3_nn
        have heq : (10 * eln 3 / ofNat m0) * 2 = ((20 : EReal) / ofNat m0) * eln 3 := by
          simp only [div_eq_mul_inv]; grind
        rw [heq]; grind
      exact le_trans hs (le_trans hm2 h20)
    rw [sumRangeR_add, sumRangeR_mul_left, htel T] at hsum_le
    have hKL0_le := syrKL_div_le_eln3 m0 (by dsimp only [m0]; omega)
    have hKLT_nn : 0 ≤ syrKL (m0 * 3 ^ T) / ofNat (m0 * 3 ^ T) :=
      div_nonneg (syrKL_nonneg _) (ofNat_nonneg _)
    have htotal : 3 * (syrKL m0 / ofNat m0 - syrKL (m0 * 3 ^ T) / ofNat (m0 * 3 ^ T)) +
        sumRangeR T (fun t => 10 * eln 3 / ofNat (m0 * 3 ^ t)) ≤ 4 * eln 3 := by grind
    exact le_trans hLHS_ge (le_trans hsum_le htotal)
  -- Step 3: Choose `T : Nat` large enough via Archimedean `exists_nat_gt`!
  obtain ⟨T0, hT0⟩ := exists_nat_gt ((4 * eln 3 * 216000) / ε)
  let T := T0 + 1
  have hT_ge1 : 1 ≤ T := by dsimp only [T]; omega
  have hT_gt : (4 * eln 3 * 216000) / ε < ofNat T := by
    have h1 : ofNat T0 < ofNat T := by
      dsimp only [T]; rw [ofNat_add, ofNat_one]; grind
    exact lt_trans hT0 h1
  have hbound := htelesc T hT_ge1
  refine ⟨m0 * 3 ^ T, ?_, ?_⟩
  · have := pow3_pos_sv T; dsimp only [m0]; omega
  · have hT_pos : (0 : EReal) < ofNat T := ofNat_pos (by omega)
    have h216p : (0 : EReal) < 216000 := by grind
    have hmul_lt := mul_lt_mul_of_pos_right hT_gt hε
    rw [div_mul_cancel (ne_of_lt hε).symm] at hmul_lt
    have hmul_b := mul_le_mul_of_nonneg_right hbound (le_of_lt h216p)
    have hcan := div_mul_cancel (x := syrDelta (m0 * 3 ^ T - 1)) (by grind : (216000 : EReal) ≠ 0)
    have hL : ofNat T * (syrDelta (m0 * 3 ^ T - 1) / 216000) * 216000 =
        ofNat T * syrDelta (m0 * 3 ^ T - 1) := by rw [mul_assoc, hcan]
    rw [hL] at hmul_b
    have hstrict : ofNat T * syrDelta (m0 * 3 ^ T - 1) < ofNat T * ε := lt_of_le_of_lt hmul_b hmul_lt
    have hfin := mul_lt_mul_of_pos_left hstrict (inv_pos hT_pos)
    have hcanT := inv_mul_cancel (ne_of_lt hT_pos).symm
    grind

end SyracuseEntropy
end CollatzMoonshot

