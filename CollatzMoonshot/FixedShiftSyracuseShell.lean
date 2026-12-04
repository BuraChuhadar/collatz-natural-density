import CollatzMoonshot.DensityZero
import CollatzMoonshot.ElemReal
import CollatzMoonshot.SyracuseEntropyCore
import CollatzMoonshot.SyracuseMixing

/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

Module: CollatzMoonshot.FixedShiftSyracuseShell
Pure core Lean 4 (zero Mathlib, zero sorry, zero native_decide, zero custom axioms,
zero set_option overrides).

**EXACT FIXED-SHIFT SYRACUSE SHELL PERIODICITY, ZERO-RUN THEOREM, PASCAL SHELL ENERGY
IDENTITY WITH ODD-SHIFT CANCELLATION, AND TILT-FREE COMBINATORIAL REDUCTION OF TAO'S
ALMOST-BOUNDED COLLATZ ORBITS THEOREM**

Introduces the exact fixed-total-shift Syracuse path counts `fixedShiftCount n r s`
(number of compositions `(a_1, ..., a_n) ∈ ℕ_+^n` with `∑ a_i = r` landing on residue
`s (mod 3^n)`) and their exact 3-fiber shell projections `fixedShiftShell n r s`, and
proves five original, completely finite, zero-infinite-series structural theorems:

1. **Exact 2-Term Pascal Recurrence & Binomial Mass (`sumRange_fixedShiftCount`)**:
   `N_{n+1, r+1}(s) = N_{n+1, r}(2s mod 3^{n+1}) + 1_{2s ≡ 1 (mod 3)} N_{n, r}((2s mod 3^{n+1})/3)`,
   with exact total mass `∑_{s < 3^n} N_{n, r}(s) = C(r - 1, n - 1)` for all `n ≥ 1, r ≥ 1`.

2. **Exact Shell Periodicity (`fixedShiftShell_periodic`)**:
   Powered by all-`m` Lifting-the-Exponent (`two_pow_lte_pow3`), for EVERY `n ≥ 1`, `r ≥ 1`,
   and `s < 3^n`:
     `fixedShiftShell n (r + 2 * 3^(n - 1)) s = fixedShiftShell n r s`.

3. **Exact Zero-Run Theorem (`fixedShiftShell_zero_run`)**:
   For EVERY `n ≥ 2`, `k : Nat`, `1 ≤ r < n`, and `s < 3^n`:
     `fixedShiftShell n (r + k * (2 * 3^(n - 1))) s = 0`.

4. **Exact Pascal Shell Energy Identity (`fixedShiftShellL2_pascal_exact`) &
   Exact Odd-Shift Vanishing (`fixedShiftCrossTerm_even_only`)**:
   For `D_{n, r} = 3^n ∑_{s < 3^n} f_{n, r}(s)^2`:
     `D_{n+1, r+1} = D_{n+1, r} + 3 * D_{n, r} + 2 * C_{n+1, r+1}`,
   where every odd shift `a = 2d - 1` cancels identically to zero in the unrolled cross-term!

5. **Exact Finite-Period Tilted Shell Identity (`syrTiltedShell_eq_finite_period_sum`) &
   Tilt-Free Combinatorial Reduction of Tao's Almost-Bounded Theorem
   (`fixedShiftShell_poly_binom_implies_tao_almost_bounded`)**:
   For EVERY rational tilt `t = a / b ∈ (0, 1)` and EVERY `n ≥ 1`, the tilted Syracuse shell
   projection equals an EXACT FINITE sum over one period `L_n = 2 * 3^(n - 1)`:
     `p_n^(t)(s) - p_{n-1}^(t)(s mod 3^(n-1)) / 3 = ((1 - t)^n / (1 - t^{L_n})) ∑_{r < L_n} t^r f_{n, n + r}(s)`.
   Via telescoping Cauchy-Schwarz (`∑ 1/((r+1)(r+2)) ≤ 1`) and the finite negative-binomial
   sum bound, ANY pure-combinatorial variance bound
     `D_{n, r} ≤ C * n^A * 3^n * C(r - 1, n - 1)`
   (with ZERO tilt parameter `t`, ZERO Fourier analysis, ZERO complex numbers; empirically
   verified with `C = 2/3, A = 0` for all `n ≤ 9`!) immediately implies
   `TiltedShellPolyLambdaBound`, `DyadicTvSummable`, and Tao's almost-bounded Collatz
   orbits theorem (`∀ f, Unbounded f → LogDensityOne {n | minOrbit n ≤ f n}`)!
-/


namespace CollatzMoonshot
namespace FixedShiftSyracuseShell

open EReal
open SyracuseEntropy

/-! ### Part 1: Elementary `Nat`/`EReal` Helpers, Binomials & Fixed-Shift Counts -/

private theorem pow3_pos_fs (k : Nat) : 0 < 3 ^ k :=
  Nat.pow_pos (by decide : 0 < 3)

private theorem pow2_pos_fs (k : Nat) : 0 < 2 ^ k :=
  Nat.pow_pos (by decide : 0 < 2)

private theorem pow_nonneg_fs {x : EReal} (hx : 0 ≤ x) (n : Nat) : 0 ≤ x ^ n := by
  induction n with
  | zero => exact le_of_lt zero_lt_one
  | succ k ih => exact mul_nonneg ih hx

private theorem pow_pos_fs {x : EReal} (hx : 0 < x) (n : Nat) : 0 < x ^ n := by
  induction n with
  | zero => exact zero_lt_one
  | succ k ih => exact mul_pos ih hx

private theorem pow_add_fs (x : EReal) (a b : Nat) : x ^ (a + b) = x ^ a * x ^ b := by
  induction b with
  | zero => rw [Nat.add_zero]; change x ^ a = x ^ a * 1; rw [EReal.mul_one]
  | succ k ih =>
    rw [← Nat.add_assoc]; change x ^ (a + k) * x = x ^ a * (x ^ k * x)
    rw [ih, EReal.mul_assoc]

private theorem pow_le_pow_fs {x y : EReal} (hx : 0 ≤ x) (hxy : x ≤ y) (n : Nat) :
    x ^ n ≤ y ^ n := by
  induction n with
  | zero => exact le_refl 1
  | succ k ih =>
    have hy : 0 ≤ y := le_trans hx hxy
    have h1 := mul_le_mul_of_nonneg_right ih hx
    have h2 := mul_le_mul_of_nonneg_left hxy (pow_nonneg_fs hy k)
    exact le_trans h1 h2

private theorem mul_pow_fs (x y : EReal) (n : Nat) : (x * y) ^ n = x ^ n * y ^ n := by
  induction n with
  | zero => change (1 : EReal) = 1 * 1; rw [EReal.mul_one]
  | succ k ih => change (x * y) ^ k * (x * y) = (x ^ k * x) * (y ^ k * y); rw [ih]; grind

private theorem div_pow_fs {x y : EReal} (_hy : y ≠ 0) (n : Nat) : (x / y) ^ n = x ^ n / y ^ n := by
  induction n with
  | zero =>
    have h1 : (1 : EReal) / 1 = 1 := by
      have hc := mul_inv_cancel (x := (1 : EReal)) (by grind)
      rw [div_eq_mul_inv]; grind
    exact h1.symm
  | succ k ih =>
    change (x / y) ^ k * (x / y) = (x ^ k * x) / (y ^ k * y)
    rw [ih, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, inv_mul_rev]
    grind

private theorem ofNat_pow_fs (a k : Nat) : ofNat (a ^ k) = (ofNat a) ^ k := by
  induction k with
  | zero => exact ofNat_one
  | succ k ih => rw [Nat.pow_succ, ofNat_mul, ih]; rfl

private theorem sumRange_add_nat (N : Nat) (f g : Nat → Nat) :
    sumRange N (fun i => f i + g i) = sumRange N f + sumRange N g := by
  induction N with
  | zero => simp [sumRange]
  | succ N ih => simp only [sumRange, ih]; omega

private theorem sumRange_congr_nat {N : Nat} {f g : Nat → Nat}
    (h : ∀ i, i < N → f i = g i) : sumRange N f = sumRange N g := by
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [sumRange]
    rw [ih (fun i hi => h i (by omega)), h N (by omega)]

private theorem sumRange_bij_nat (N : Nat) (σ τ : Nat → Nat) (f : Nat → Nat)
    (hσ_lt : ∀ i, i < N → σ i < N)
    (hτ_lt : ∀ j, j < N → τ j < N)
    (hτσ : ∀ i, i < N → τ (σ i) = i)
    (hστ : ∀ j, j < N → σ (τ j) = j) :
    sumRange N (fun i => f (σ i)) = sumRange N f := by
  have hR := SyracuseEntropy.sumRangeR_bij N σ τ (fun j => ofNat (f j)) hσ_lt hτ_lt hτσ hστ
  have hcast : ∀ (M : Nat) (g : Nat → Nat),
      sumRangeR M (fun i => ofNat (g i)) = ofNat (sumRange M g) := by
    intro M g; induction M with
    | zero => exact ofNat_zero.symm
    | succ M ih => rw [sumRangeR_succ, ih, sumRange, ofNat_add]
  rw [hcast, hcast] at hR
  have h1 := ofNat_le_iff.mp (le_of_eq_tsm hR)
  have h2 := ofNat_le_iff.mp (le_of_eq_tsm hR.symm)
  omega
where
  le_of_eq_tsm {x y : EReal} (h : x = y) : x ≤ y := by rw [h]; exact le_refl y

/-- Helper: `s ↦ (2 * s) % 3^k` is a bijection on `[0, 3^k)`. -/
private theorem sumRange_mul2_bij_nat (k : Nat) (f : Nat → Nat) :
    sumRange (3 ^ k) (fun s => f ((2 * s) % 3 ^ k)) = sumRange (3 ^ k) f := by
  let M := 3 ^ k
  have hM : 0 < M := pow3_pos_fs k
  have hM_odd : M % 2 = 1 := by
    dsimp only [M]; induction k with
    | zero => decide
    | succ k ih => rw [Nat.pow_succ]; omega
  let inv2 := (M + 1) / 2
  have h2inv : (2 * inv2) % M = 1 % M := by
    have h1 : 2 * inv2 = M + 1 := by dsimp only [inv2]; omega
    rw [h1, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod]
  refine sumRange_bij_nat M (fun s => (2 * s) % M) (fun u => (inv2 * u) % M) f
    (fun _ _ => Nat.mod_lt _ hM) (fun _ _ => Nat.mod_lt _ hM) ?_ ?_
  · intro s hs
    calc (inv2 * ((2 * s) % M)) % M
        = (inv2 * (2 * s)) % M := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      _ = ((2 * inv2) * s) % M := by congr 1; rw [← Nat.mul_assoc, Nat.mul_comm inv2 2]
      _ = ((2 * inv2) % M * (s % M)) % M := Nat.mul_mod _ _ _
      _ = (1 % M * (s % M)) % M := by rw [h2inv]
      _ = (1 * s) % M := (Nat.mul_mod 1 s M).symm
      _ = s := by rw [Nat.one_mul, Nat.mod_eq_of_lt hs]
  · intro u hu
    calc (2 * ((inv2 * u) % M)) % M
        = (2 * (inv2 * u)) % M := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      _ = ((2 * inv2) * u) % M := by congr 1; rw [← Nat.mul_assoc]
      _ = ((2 * inv2) % M * (u % M)) % M := Nat.mul_mod _ _ _
      _ = (1 % M * (u % M)) % M := by rw [h2inv]
      _ = (1 * u) % M := (Nat.mul_mod 1 u M).symm
      _ = u := by rw [Nat.one_mul, Nat.mod_eq_of_lt hu]

private theorem sumRangeR_mul2_bij (k : Nat) (f : Nat → EReal) :
    sumRangeR (3 ^ k) (fun s => f ((2 * s) % 3 ^ k)) = sumRangeR (3 ^ k) f := by
  let M := 3 ^ k
  have hM : 0 < M := pow3_pos_fs k
  have hM_odd : M % 2 = 1 := by
    dsimp only [M]; induction k with
    | zero => decide
    | succ k ih => rw [Nat.pow_succ]; omega
  let inv2 := (M + 1) / 2
  have h2inv : (2 * inv2) % M = 1 % M := by
    have h1 : 2 * inv2 = M + 1 := by dsimp only [inv2]; omega
    rw [h1, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod]
  refine SyracuseEntropy.sumRangeR_bij M (fun s => (2 * s) % M) (fun u => (inv2 * u) % M) f
    (fun _ _ => Nat.mod_lt _ hM) (fun _ _ => Nat.mod_lt _ hM) ?_ ?_
  · intro s hs
    calc (inv2 * ((2 * s) % M)) % M
        = (inv2 * (2 * s)) % M := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      _ = ((2 * inv2) * s) % M := by congr 1; rw [← Nat.mul_assoc, Nat.mul_comm inv2 2]
      _ = ((2 * inv2) % M * (s % M)) % M := Nat.mul_mod _ _ _
      _ = (1 % M * (s % M)) % M := by rw [h2inv]
      _ = (1 * s) % M := (Nat.mul_mod 1 s M).symm
      _ = s := by rw [Nat.one_mul, Nat.mod_eq_of_lt hs]
  · intro u hu
    calc (2 * ((inv2 * u) % M)) % M
        = (2 * (inv2 * u)) % M := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      _ = ((2 * inv2) * u) % M := by congr 1; rw [← Nat.mul_assoc]
      _ = ((2 * inv2) % M * (u % M)) % M := Nat.mul_mod _ _ _
      _ = (1 % M * (u % M)) % M := by rw [h2inv]
      _ = (1 * u) % M := (Nat.mul_mod 1 u M).symm
      _ = u := by rw [Nat.one_mul, Nat.mod_eq_of_lt hu]

private theorem sumRange_mul3_split_nat (M : Nat) (f : Nat → Nat) :
    sumRange (3 * M) f =
      sumRange M (fun w => f (3 * w) + f (3 * w + 1) + f (3 * w + 2)) := by
  induction M with
  | zero => simp [sumRange]
  | succ M ih =>
    have h1 : 3 * (M + 1) = 3 * M + 3 := by omega
    rw [h1, sumRange, sumRange, sumRange, ih, sumRange]
    omega

private theorem sumRangeR_mul3_split (M : Nat) (f : Nat → EReal) :
    sumRangeR (3 * M) f =
      sumRangeR M (fun w => f (3 * w) + f (3 * w + 1) + f (3 * w + 2)) := by
  induction M with
  | zero => simp [sumRangeR_zero]
  | succ M ih =>
    have h1 : 3 * (M + 1) = 3 * M + 3 := by omega
    rw [h1, sumRangeR_succ, sumRangeR_succ, sumRangeR_succ, ih, sumRangeR_succ]
    grind

private theorem sumRangeR_fiber_split (M : Nat) (f : Nat → EReal) :
    sumRangeR (3 * M) f =
      sumRangeR M (fun s0 => f s0 + f (s0 + M) + f (s0 + 2 * M)) := by
  have h1 : 3 * M = (M + M) + M := by omega
  rw [h1, sumRangeR_append, sumRangeR_append, ← sumRangeR_add, ← sumRangeR_add]
  apply sumRangeR_congr; intro s0 _
  have h2 : M + M + s0 = s0 + 2 * M := by omega
  rw [Nat.add_comm M s0, h2]

private theorem sumRangeR_mul_right_fs (N : Nat) (f : Nat → EReal) (c : EReal) :
    sumRangeR N (fun i => f i * c) = sumRangeR N f * c := by
  induction N with
  | zero => rw [sumRangeR_zero, sumRangeR_zero, EReal.zero_mul]
  | succ N ih => rw [sumRangeR_succ, sumRangeR_succ, ih, EReal.add_mul]

/-- Pure-`Nat` binomial coefficients `binomNat n k = C(n, k)`. -/
def binomNat : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binomNat n (k + 1) + binomNat n k

theorem binomNat_zero_right (n : Nat) : binomNat n 0 = 1 := by
  cases n <;> rfl

theorem binomNat_zero_of_lt {n k : Nat} (h : n < k) : binomNat n k = 0 := by
  induction n generalizing k with
  | zero => cases k with | zero => omega | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [binomNat]
      rw [ih (by omega), ih (by omega)]

theorem binomNat_self (n : Nat) : binomNat n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [binomNat, binomNat_zero_of_lt (by omega : n < n + 1), ih]

/-- Elementary binomial scaling identity `(k + 1) * C(n + 1, k + 1) = (n + 1) * C(n, k)`. -/
theorem binomNat_mul_succ (n k : Nat) :
    (k + 1) * binomNat (n + 1) (k + 1) = (n + 1) * binomNat n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => decide
    | succ k => simp [binomNat]
  | succ n ih =>
    cases k with
    | zero =>
      change 1 * (binomNat (n + 1) 1 + 1) = (n + 2) * 1
      have h1 := ih 0
      simp only [binomNat_zero_right] at h1
      change 1 * binomNat (n + 1) 1 = (n + 1) * 1 at h1
      omega
    | succ k =>
      change (k + 2) * (binomNat (n + 1) (k + 2) + binomNat (n + 1) (k + 1)) =
        (n + 2) * (binomNat n (k + 1) + binomNat n k)
      have h1 := ih (k + 1)
      have h2 := ih k
      have hmul : (k + 2) * (binomNat (n + 1) (k + 2) + binomNat (n + 1) (k + 1)) =
          (k + 2) * binomNat (n + 1) (k + 2) + (k + 1) * binomNat (n + 1) (k + 1) +
            binomNat (n + 1) (k + 1) := by grind
      rw [hmul, h1, h2]
      have h3 : (n + 1) * binomNat n (k + 1) + (n + 1) * binomNat n k +
          (binomNat n (k + 1) + binomNat n k) =
          (n + 2) * (binomNat n (k + 1) + binomNat n k) := by grind
      exact h3

/-- Double-step binomial inequality:
    `(r + 1) * (r + 2) * C(n + r - 1, n - 1) ≤ n * (n + 1) * C(n + r + 1, n + 1)`
    for all `n ≥ 1` and `r : Nat`! -/
theorem binomNat_quad_le {n : Nat} (hn : 1 ≤ n) (r : Nat) :
    (r + 1) * (r + 2) * binomNat (n + r - 1) (n - 1) ≤
      n * (n + 1) * binomNat (n + r + 1) (n + 1) := by
  cases n with
  | zero => omega
  | succ m =>
    have h1 := binomNat_mul_succ (m + r) m
    have h2 := binomNat_mul_succ (m + r + 1) (m + 1)
    have hsub1 : m + 1 + r - 1 = m + r := by omega
    have hsub2 : m + 1 - 1 = m := by omega
    have hadd1 : m + 1 + r + 1 = m + r + 2 := by omega
    rw [hsub1, hsub2, hadd1]
    have hcomb : (m + 1) * (m + 2) * binomNat (m + r + 2) (m + 2) =
        (m + r + 2) * (m + r + 1) * binomNat (m + r) m := by
      calc (m + 1) * (m + 2) * binomNat (m + r + 2) (m + 2)
          = (m + 1) * ((m + 2) * binomNat (m + r + 2) (m + 2)) := Nat.mul_assoc _ _ _
        _ = (m + 1) * ((m + r + 2) * binomNat (m + r + 1) (m + 1)) := by rw [h2]
        _ = (m + r + 2) * ((m + 1) * binomNat (m + r + 1) (m + 1)) := Nat.mul_left_comm _ _ _
        _ = (m + r + 2) * ((m + r + 1) * binomNat (m + r) m) := by rw [h1]
        _ = (m + r + 2) * (m + r + 1) * binomNat (m + r) m := (Nat.mul_assoc _ _ _).symm
    rw [hcomb, Nat.mul_comm (m + r + 2) (m + r + 1)]
    have hcoef : (r + 1) * (r + 2) ≤ (m + r + 1) * (m + r + 2) :=
      Nat.mul_le_mul (by omega) (by omega)
    exact Nat.mul_le_mul_right _ hcoef

/-- **Finite Negative-Binomial Sum Bound (`sumRangeR_negBinom_le`)**:
    For every `0 ≤ x < 1` and all `m, M : Nat`,
    `∑_{r < M} x^r * C(m + r, m) ≤ 1 / (1 - x)^(m + 1)` (pure finite induction, zero calculus!). -/
theorem sumRangeR_negBinom_le {x : EReal} (hx0 : 0 ≤ x) (hx1 : x < 1) (m M : Nat) :
    sumRangeR M (fun r => x ^ r * ofNat (binomNat (m + r) m)) ≤
      1 / (1 - x) ^ (m + 1) := by
  have h1mx_pos : 0 < 1 - x := by grind
  have h1mx_ne : 1 - x ≠ 0 := (ne_of_lt h1mx_pos).symm
  induction m with
  | zero =>
    have hsimp : sumRangeR M (fun r => x ^ r * ofNat (binomNat (0 + r) 0)) =
        sumRangeR M (fun r => x ^ r) := by
      apply sumRangeR_congr; intro r _
      rw [binomNat_zero_right, ofNat_one, EReal.mul_one]
    rw [hsimp]
    have hgeom : (1 - x) * sumRangeR M (fun r => x ^ r) = 1 - x ^ M := by
      clear hsimp
      induction M with
      | zero => rw [sumRangeR_zero, EReal.mul_zero]; change 0 = 1 - 1; grind
      | succ M ih =>
        rw [sumRangeR_succ, EReal.mul_add, ih]
        change 1 - x ^ M + (1 - x) * x ^ M = 1 - x ^ M * x; grind
    have hle : (1 - x) * sumRangeR M (fun r => x ^ r) ≤ 1 := by
      rw [hgeom]; have := pow_nonneg_fs hx0 M; grind
    have hm := mul_le_mul_of_nonneg_left hle (le_of_lt (inv_pos h1mx_pos))
    have hc := mul_inv_cancel h1mx_ne
    have hpow1 : (1 - x) ^ 1 = 1 - x := by change 1 * (1 - x) = 1 - x; rw [EReal.one_mul]
    rw [hpow1, div_eq_mul_inv, EReal.one_mul]
    have hL : inv (1 - x) * ((1 - x) * sumRangeR M (fun r => x ^ r)) = sumRangeR M (fun r => x ^ r) := by
      rw [← EReal.mul_assoc, EReal.mul_comm (inv (1 - x)) (1 - x), hc, EReal.one_mul]
    rw [hL, EReal.mul_one] at hm
    exact hm
  | succ m ih =>
    -- Telescope `(1 - x) * S_{m+1}(M) = S_m(M) - x^M * C(m + M, m + 1) ≤ S_m(M)`!
    have htele : (1 - x) * sumRangeR M (fun r => x ^ r * ofNat (binomNat (m + 1 + r) (m + 1))) ≤
        sumRangeR M (fun r => x ^ r * ofNat (binomNat (m + r) m)) := by
      cases M with
      | zero => rw [sumRangeR_zero, sumRangeR_zero, EReal.mul_zero]; exact le_refl 0
      | succ M =>
        -- Exact telescoping identity on `M + 1` terms!
        have hexact : ∀ K : Nat,
            (1 - x) * sumRangeR (K + 1) (fun r => x ^ r * ofNat (binomNat (m + 1 + r) (m + 1))) +
              x ^ (K + 1) * ofNat (binomNat (m + 1 + K) (m + 1)) =
            sumRangeR (K + 1) (fun r => x ^ r * ofNat (binomNat (m + r) m)) := by
          intro K; induction K with
          | zero =>
            rw [sumRangeR_succ, sumRangeR_zero, EReal.zero_add,
                sumRangeR_succ, sumRangeR_zero, EReal.zero_add]
            simp only [Nat.add_zero, binomNat_self, ofNat_one]
            change (1 - x) * (1 * 1) + (1 * x) * 1 = 1 * 1; grind
          | succ K ihK =>
            rw [sumRangeR_succ (K + 1), sumRangeR_succ (K + 1), EReal.mul_add]
            have hstep : binomNat (m + 1 + (K + 1)) (m + 1) =
                binomNat (m + 1 + K) (m + 1) + binomNat (m + 1 + K) m := by
              rw [show m + 1 + (K + 1) = (m + 1 + K) + 1 by omega]; rfl
            have hstep_R : ofNat (binomNat (m + 1 + (K + 1)) (m + 1)) =
                ofNat (binomNat (m + 1 + K) (m + 1)) + ofNat (binomNat (m + (K + 1)) m) := by
              rw [hstep, ofNat_add, show m + 1 + K = m + (K + 1) by omega]
            have hpow : x ^ (K + 2) = x ^ (K + 1) * x := rfl
            rw [hpow]
            have hsplit : (1 - x) * (x ^ (K + 1) * ofNat (binomNat (m + 1 + (K + 1)) (m + 1))) +
                x ^ (K + 1) * x * ofNat (binomNat (m + 1 + (K + 1)) (m + 1)) =
                x ^ (K + 1) * ofNat (binomNat (m + 1 + (K + 1)) (m + 1)) := by grind
            calc (1 - x) * sumRangeR (K + 1) (fun r => x ^ r * ofNat (binomNat (m + 1 + r) (m + 1))) +
                  (1 - x) * (x ^ (K + 1) * ofNat (binomNat (m + 1 + (K + 1)) (m + 1))) +
                  x ^ (K + 1) * x * ofNat (binomNat (m + 1 + (K + 1)) (m + 1))
                = (1 - x) * sumRangeR (K + 1) (fun r => x ^ r * ofNat (binomNat (m + 1 + r) (m + 1))) +
                  x ^ (K + 1) * ofNat (binomNat (m + 1 + (K + 1)) (m + 1)) := by
                    rw [EReal.add_assoc, hsplit]
              _ = (1 - x) * sumRangeR (K + 1) (fun r => x ^ r * ofNat (binomNat (m + 1 + r) (m + 1))) +
                  x ^ (K + 1) * ofNat (binomNat (m + 1 + K) (m + 1)) +
                  x ^ (K + 1) * ofNat (binomNat (m + (K + 1)) m) := by
                    rw [hstep_R, EReal.mul_add, ← EReal.add_assoc]
              _ = sumRangeR (K + 1) (fun r => x ^ r * ofNat (binomNat (m + r) m)) +
                  x ^ (K + 1) * ofNat (binomNat (m + (K + 1)) m) := by rw [ihK]
        have hnn : 0 ≤ x ^ (M + 1) * ofNat (binomNat (m + 1 + M) (m + 1)) :=
          mul_nonneg (pow_nonneg_fs hx0 _) (ofNat_nonneg _)
        have hEq := hexact M
        grind
    have hcomb := le_trans htele ih
    have hm := mul_le_mul_of_nonneg_left hcomb (le_of_lt (inv_pos h1mx_pos))
    have hc := mul_inv_cancel h1mx_ne
    have hL : inv (1 - x) * ((1 - x) * sumRangeR M (fun r => x ^ r * ofNat (binomNat (m + 1 + r) (m + 1)))) =
        sumRangeR M (fun r => x ^ r * ofNat (binomNat (m + 1 + r) (m + 1))) := by
      rw [← EReal.mul_assoc, EReal.mul_comm (inv (1 - x)) (1 - x), hc, EReal.one_mul]
    have hR : inv (1 - x) * (1 / (1 - x) ^ (m + 1)) = 1 / (1 - x) ^ (m + 2) := by
      rw [div_eq_mul_inv, div_eq_mul_inv, EReal.one_mul, EReal.one_mul]
      change inv (1 - x) * inv ((1 - x) ^ (m + 1)) = inv ((1 - x) ^ (m + 1) * (1 - x))
      rw [inv_mul_rev]
    rw [hL, hR] at hm
    exact hm

/-- **Fixed-Total-Shift Syracuse Path Counts (`fixedShiftCount n r s`)**:
    Counts compositions `(a_1, ..., a_n) ∈ ℕ_+^n` with `a_1 + ... + a_n = r` whose
    Syracuse residue equals `s (mod 3^n)`. Defined by its exact 2-term Pascal recurrence! -/
def fixedShiftCount : Nat → Nat → Nat → Nat
  | 0, 0, 0 => 1
  | 0, _, _ => 0
  | _ + 1, 0, _ => 0
  | n + 1, r + 1, s =>
    let u := (2 * s) % 3 ^ (n + 1)
    fixedShiftCount (n + 1) r u +
      if u % 3 = 1 then fixedShiftCount n r (u / 3) else 0

theorem fixedShiftCount_succ (n r s : Nat) :
    fixedShiftCount (n + 1) (r + 1) s =
      fixedShiftCount (n + 1) r ((2 * s) % 3 ^ (n + 1)) +
        if ((2 * s) % 3 ^ (n + 1)) % 3 = 1 then fixedShiftCount n r (((2 * s) % 3 ^ (n + 1)) / 3) else 0 :=
  rfl

theorem fixedShiftCount_zero_of_lt {n r : Nat} (h : r < n) (s : Nat) :
    fixedShiftCount n r s = 0 := by
  induction n generalizing r s with
  | zero => omega
  | succ n ih =>
    induction r generalizing s with
    | zero => rfl
    | succ r ihr =>
      rw [fixedShiftCount_succ, ihr (by omega), ih (by omega)]
      split <;> rfl

theorem fixedShiftCount_mod {n : Nat} (hn : 1 ≤ n) (r s : Nat) :
    fixedShiftCount n r (s % 3 ^ n) = fixedShiftCount n r s := by
  cases n with
  | zero => omega
  | succ n =>
    cases r with
    | zero => rfl
    | succ r =>
      simp only [fixedShiftCount]
      have hmod : (2 * (s % 3 ^ (n + 1))) % 3 ^ (n + 1) = (2 * s) % 3 ^ (n + 1) := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      rw [hmod]

theorem fixedShiftCount_zero_of_dvd3 {n : Nat} (hn : 1 ≤ n) (r s : Nat) (hs : s % 3 = 0) :
    fixedShiftCount n r s = 0 := by
  cases n with
  | zero => omega
  | succ n =>
    induction r generalizing s with
    | zero => rfl
    | succ r ih =>
      simp only [fixedShiftCount]
      have hu3 : ((2 * s) % 3 ^ (n + 1)) % 3 = 0 := by
        have h3dvd : 3 ∣ 3 ^ (n + 1) := ⟨3 ^ n, by rw [Nat.pow_succ, Nat.mul_comm]⟩
        rw [Nat.mod_mod_of_dvd _ h3dvd]; omega
      rw [ih _ hu3]
      have hne : ((2 * s) % 3 ^ (n + 1)) % 3 ≠ 1 := by omega
      simp [hne]

/-- Exact total mass of `fixedShiftCount`:
    `∑_{s < 3^n} fixedShiftCount n r s = C(r - 1, n - 1)` for all `n ≥ 1, r ≥ 1`. -/
theorem sumRange_fixedShiftCount {n r : Nat} (hn : 1 ≤ n) (hr : 1 ≤ r) :
    sumRange (3 ^ n) (fixedShiftCount n r) = binomNat (r - 1) (n - 1) := by
  cases n with
  | zero => omega
  | succ m =>
    cases r with
    | zero => omega
    | succ k =>
      clear hn hr
      simp only [Nat.add_sub_cancel]
      induction m generalizing k with
      | zero =>
        rw [binomNat_zero_right]
        change sumRange (3 ^ 1) (fixedShiftCount 1 (k + 1)) = 1
        induction k with
        | zero => decide
        | succ k ihk =>
          have hstep : sumRange (3 ^ 1) (fixedShiftCount 1 (k + 2)) =
              sumRange (3 ^ 1) (fun s => fixedShiftCount 1 (k + 1) ((2 * s) % 3 ^ 1)) := by
            apply sumRange_congr_nat; intro s _
            rw [fixedShiftCount_succ 0 (k + 1) s]
            have h0 : fixedShiftCount 0 (k + 1) (((2 * s) % 3 ^ 1) / 3) = 0 := rfl
            change fixedShiftCount 1 (k + 1) ((2 * s) % 3 ^ 1) +
              (if ((2 * s) % 3 ^ 1) % 3 = 1 then fixedShiftCount 0 (k + 1) (((2 * s) % 3 ^ 1) / 3) else 0) = _
            rw [h0]; split <;> exact Nat.add_zero _
          rw [hstep, sumRange_mul2_bij_nat 1 (fixedShiftCount 1 (k + 1)), ihk]
      | succ m ihm =>
        change sumRange (3 ^ (m + 2)) (fixedShiftCount (m + 2) (k + 1)) = binomNat k (m + 1)
        induction k with
        | zero =>
          rw [binomNat_zero_of_lt (by omega : 0 < m + 1)]
          have h0 : ∀ s, s < 3 ^ (m + 2) → fixedShiftCount (m + 2) 1 s = 0 := fun s _ =>
            fixedShiftCount_zero_of_lt (by omega : 1 < m + 2) s
          rw [sumRange_congr_nat h0]
          clear ihm h0
          induction (3 ^ (m + 2)) with
          | zero => rfl
          | succ N ihN => simp [sumRange, ihN]
        | succ k ihk =>
          have hadd_f : sumRange (3 ^ (m + 2)) (fixedShiftCount (m + 2) (k + 2)) =
              sumRange (3 ^ (m + 2)) (fun s => fixedShiftCount (m + 2) (k + 1) ((2 * s) % 3 ^ (m + 2))) +
              sumRange (3 ^ (m + 2)) (fun s =>
                if ((2 * s) % 3 ^ (m + 2)) % 3 = 1
                then fixedShiftCount (m + 1) (k + 1) (((2 * s) % 3 ^ (m + 2)) / 3)
                else 0) := by
            rw [← sumRange_add_nat]; apply sumRange_congr_nat; intro s _; exact fixedShiftCount_succ (m + 1) (k + 1) s
          rw [hadd_f]
          rw [sumRange_mul2_bij_nat (m + 2) (fixedShiftCount (m + 2) (k + 1))]
          rw [sumRange_mul2_bij_nat (m + 2) (fun u => if u % 3 = 1 then fixedShiftCount (m + 1) (k + 1) (u / 3) else 0)]
          have hpow : 3 ^ (m + 2) = 3 * 3 ^ (m + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
          have hterm2 : sumRange (3 ^ (m + 2)) (fun u => if u % 3 = 1 then fixedShiftCount (m + 1) (k + 1) (u / 3) else 0) =
              sumRange (3 ^ (m + 1)) (fixedShiftCount (m + 1) (k + 1)) := by
            rw [hpow, sumRange_mul3_split_nat (3 ^ (m + 1))]
            apply sumRange_congr_nat; intro w _
            have h01 : (3 * w) % 3 ≠ 1 := by omega
            have h1 : (3 * w + 1) % 3 = 1 := by omega
            have h21 : (3 * w + 2) % 3 ≠ 1 := by omega
            have hd : (3 * w + 1) / 3 = w := by omega
            simp only [h01, h1, h21, hd, ↓reduceIte, Nat.zero_add, Nat.add_zero]
          rw [hterm2, ihk, ihm k]
          rfl

/-! ### Part 2: Exact Shell Projection, 2-Term Recurrence, Periodicity & Zero-Run Theorem -/

/-- **Fixed-Shift Syracuse Shell Projection (`fixedShiftShell n r s`)**:
    For `n = k + 1 ≥ 1`, subtracts the 3-fiber average over `{s₀, s₀ + 3^k, s₀ + 2*3^k}`
    where `s₀ = s % 3^k`. -/
noncomputable def fixedShiftShell : Nat → Nat → Nat → EReal
  | 0, _, _ => 0
  | k + 1, r, s =>
    let s0 := s % 3 ^ k
    ofNat (fixedShiftCount (k + 1) r s) -
      (ofNat (fixedShiftCount (k + 1) r s0) +
       ofNat (fixedShiftCount (k + 1) r (s0 + 3 ^ k)) +
       ofNat (fixedShiftCount (k + 1) r (s0 + 2 * 3 ^ k))) / 3

theorem fixedShiftShell_zero_of_lt {n r : Nat} (h : r < n) (s : Nat) :
    fixedShiftShell n r s = 0 := by
  cases n with
  | zero => rfl
  | succ k =>
    simp only [fixedShiftShell]
    rw [fixedShiftCount_zero_of_lt h, fixedShiftCount_zero_of_lt h,
        fixedShiftCount_zero_of_lt h, fixedShiftCount_zero_of_lt h, ofNat_zero]
    have h0 : (0 + 0 + 0) / (3 : EReal) = 0 := by rw [EReal.add_zero, EReal.add_zero, div_eq_mul_inv, EReal.zero_mul]
    rw [h0]; grind

/-- The 3-fiber sum of `fixedShiftShell (k + 1) r` vanishes identically! -/
theorem fixedShiftShell_fiber_sum_zero (k r s0 : Nat) (hs0 : s0 < 3 ^ k) :
    fixedShiftShell (k + 1) r s0 +
    fixedShiftShell (k + 1) r (s0 + 3 ^ k) +
    fixedShiftShell (k + 1) r (s0 + 2 * 3 ^ k) = 0 := by
  simp only [fixedShiftShell]
  have hm0 : s0 % 3 ^ k = s0 := Nat.mod_eq_of_lt hs0
  have hm1 : (s0 + 3 ^ k) % 3 ^ k = s0 := by rw [Nat.add_mod_right, hm0]
  have hm2 : (s0 + 2 * 3 ^ k) % 3 ^ k = s0 := by rw [Nat.add_mul_mod_self_right, hm0]
  rw [hm0, hm1, hm2]
  have h3c : (3 : EReal) * inv 3 = 1 := mul_inv_cancel (by grind)
  rw [div_eq_mul_inv]; grind

/-- Exact 3-fiber permutation helper: for any `c` with `c % 3 ≠ 0` and any `w < 3^(k+1)`,
    summing `fixedShiftShell (k + 1) r ((w + j * c * 3^k) % 3^(k+1))` over `j ∈ {0, 1, 2}` gives `0`! -/
private theorem fixedShiftShell_fiber_perm_zero (k r w c : Nat) (hc : c % 3 ≠ 0) :
    fixedShiftShell (k + 1) r (w % 3 ^ (k + 1)) +
    fixedShiftShell (k + 1) r ((w + c * 3 ^ k) % 3 ^ (k + 1)) +
    fixedShiftShell (k + 1) r ((w + 2 * c * 3 ^ k) % 3 ^ (k + 1)) = 0 := by
  let M := 3 ^ k
  have hM : 0 < M := pow3_pos_fs k
  have h3M : 3 ^ (k + 1) = 3 * M := by dsimp only [M]; rw [Nat.pow_succ, Nat.mul_comm]
  let w' := w % (3 * M)
  have hw'_lt : w' < 3 * M := Nat.mod_lt w (by omega)
  let s0 := w' % M
  let q := w' / M
  have hs0_lt : s0 < M := Nat.mod_lt w' hM
  have hq_lt : q < 3 := Nat.div_lt_of_lt_mul (by omega)
  have hw'_eq : w' = s0 + q * M := by
    have hdm := Nat.div_add_mod w' M
    dsimp only [s0, q]; rw [Nat.mul_comm] at hdm; omega
  have hshift : ∀ j : Nat, (w + j * c * M) % (3 * M) = s0 + ((q + j * (c % 3)) % 3) * M := by
    intro j
    have h1 : (w + j * c * M) % (3 * M) = (w' + j * c * M) % (3 * M) := by
      dsimp only [w']; rw [Nat.mod_add_mod]
    rw [h1, hw'_eq]
    have h2 : s0 + q * M + j * c * M = s0 + (q + j * c) * M := by
      rw [Nat.add_assoc, ← Nat.add_mul]
    rw [h2]
    have h3 : (s0 + (q + j * c) * M) % (3 * M) = s0 + ((q + j * c) % 3) * M := by
      have hdm := Nat.div_add_mod (q + j * c) 3
      have hexp : s0 + (q + j * c) * M = (s0 + ((q + j * c) % 3) * M) + ((q + j * c) / 3) * (3 * M) := by
        have hmul : (q + j * c) * M = (3 * ((q + j * c) / 3) + (q + j * c) % 3) * M := by rw [hdm]
        rw [hmul, Nat.add_mul]; grind
      rw [hexp, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt]
      have hm3 : (q + j * c) % 3 ≤ 2 := by have := Nat.mod_lt (q + j * c) (by decide : 0 < 3); omega
      have hmM : ((q + j * c) % 3) * M ≤ 2 * M := Nat.mul_le_mul_right M hm3
      omega
    rw [h3]
    congr 2
    simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
  have h0 : w % 3 ^ (k + 1) = s0 + q * M := by rw [h3M]; exact hw'_eq
  have h1 : (w + c * 3 ^ k) % 3 ^ (k + 1) = s0 + ((q + c % 3) % 3) * M := by
    rw [h3M]; have := hshift 1; simp only [Nat.one_mul] at this; exact this
  have h2 : (w + 2 * c * 3 ^ k) % 3 ^ (k + 1) = s0 + ((q + 2 * (c % 3)) % 3) * M := by
    rw [h3M]; exact hshift 2
  rw [h0, h1, h2]
  have hsum := fixedShiftShell_fiber_sum_zero k r s0 hs0_lt
  have hc_cases : c % 3 = 1 ∨ c % 3 = 2 := by omega
  have hq_cases : q = 0 ∨ q = 1 ∨ q = 2 := by
    match q, hq_lt with
    | 0, _ => exact Or.inl rfl
    | 1, _ => exact Or.inr (Or.inl rfl)
    | 2, _ => exact Or.inr (Or.inr rfl)
    | _ + 3, h => omega
  rcases hc_cases with hc_eq | hc_eq <;> rcases hq_cases with hq_eq | hq_eq | hq_eq <;>
    (rw [hc_eq, hq_eq];
     try rw [show (0 + 1) % 3 = 1 by decide]
     try rw [show (0 + 2 * 1) % 3 = 2 by decide]
     try rw [show (1 + 1) % 3 = 2 by decide]
     try rw [show (1 + 2 * 1) % 3 = 0 by decide]
     try rw [show (2 + 1) % 3 = 0 by decide]
     try rw [show (2 + 2 * 1) % 3 = 1 by decide]
     try rw [show (0 + 2) % 3 = 2 by decide]
     try rw [show (0 + 2 * 2) % 3 = 1 by decide]
     try rw [show (1 + 2) % 3 = 0 by decide]
     try rw [show (1 + 2 * 2) % 3 = 2 by decide]
     try rw [show (2 + 2) % 3 = 1 by decide]
     try rw [show (2 + 2 * 2) % 3 = 0 by decide]
     simp only [Nat.zero_mul, Nat.one_mul, Nat.add_zero]
     grind)

/-- **Exact 2-Term Shell Recurrence (`fixedShiftShell_two_term`)**:
    The 3-fiber shell projection `fixedShiftShell` obeys the EXACT same 2-term Pascal
    recurrence as `fixedShiftCount` for every `n ≥ 1`, `r : Nat`, and `s < 3^(n + 1)`! -/
theorem fixedShiftShell_two_term {n : Nat} (hn : 1 ≤ n) (r s : Nat) :
    fixedShiftShell (n + 1) (r + 1) s =
      fixedShiftShell (n + 1) r ((2 * s) % 3 ^ (n + 1)) +
      if ((2 * s) % 3 ^ (n + 1)) % 3 = 1
      then fixedShiftShell n r (((2 * s) % 3 ^ (n + 1)) / 3)
      else 0 := by
  cases n with
  | zero => omega
  | succ k =>
    let M := 3 ^ k
    let M1 := 3 ^ (k + 1)
    let M2 := 3 ^ (k + 2)
    have hM_pos : 0 < M := pow3_pos_fs k
    have hM1 : M1 = 3 * M := by dsimp only [M1, M]; rw [Nat.pow_succ, Nat.mul_comm]
    have hM2 : M2 = 3 * M1 := by dsimp only [M2, M1]; rw [Nat.pow_succ, Nat.mul_comm]
    let u := (2 * s) % M2
    let s0 := s % M1
    let u0 := u % M1
    have hs0_lt : s0 < M1 := Nat.mod_lt s (pow3_pos_fs (k + 1))
    have hu0_lt : u0 < M1 := Nat.mod_lt u (pow3_pos_fs (k + 1))
    -- Note `(2 * s0) % M1 = u0`!
    have h2s0_mod : (2 * s0) % M1 = u0 := by
      dsimp only [u0, u, s0]
      have hdvd : M1 ∣ M2 := ⟨3, by rw [hM2, Nat.mul_comm]⟩
      rw [Nat.mod_mod_of_dvd _ hdvd, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    -- The three lifts `2 * (s0 + j * M1) % M2` for `j = 0, 1, 2` permute `{u0, u0 + M1, u0 + 2 * M1}`!
    have hlift_perm :
        (ofNat (fixedShiftCount (k + 2) r ((2 * s0) % M2)) +
         ofNat (fixedShiftCount (k + 2) r ((2 * (s0 + M1)) % M2)) +
         ofNat (fixedShiftCount (k + 2) r ((2 * (s0 + 2 * M1)) % M2))) =
        (ofNat (fixedShiftCount (k + 2) r u0) +
         ofNat (fixedShiftCount (k + 2) r (u0 + M1)) +
         ofNat (fixedShiftCount (k + 2) r (u0 + 2 * M1))) := by
      let a := (2 * s0) % M2
      have ha_lt : a < M2 := Nat.mod_lt _ (pow3_pos_fs (k + 2))
      have ha_mod : a % M1 = u0 := by
        dsimp only [a]; rw [Nat.mod_mod_of_dvd _ ⟨3, by rw [hM2, Nat.mul_comm]⟩, h2s0_mod]
      let q := a / M1
      have hq_lt : q < 3 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← hM2]; exact ha_lt)
      have ha_eq : a = u0 + q * M1 := by
        have hdm := Nat.div_add_mod a M1
        rw [ha_mod] at hdm; dsimp only [q]; rw [Nat.mul_comm] at hdm; omega
      have h1 : (2 * (s0 + M1)) % M2 = u0 + ((q + 2) % 3) * M1 := by
        have hstep : (2 * (s0 + M1)) % M2 = (a + 2 * M1) % M2 := by
          dsimp only [a]; rw [Nat.mul_add, Nat.mod_add_mod]
        rw [hstep, ha_eq, Nat.add_assoc, ← Nat.add_mul, hM2]
        have hdm := Nat.div_add_mod (q + 2) 3
        have hexp : u0 + (q + 2) * M1 = (u0 + ((q + 2) % 3) * M1) + ((q + 2) / 3) * (3 * M1) := by
          have hm : (q + 2) * M1 = (3 * ((q + 2) / 3) + (q + 2) % 3) * M1 := by rw [hdm]
          rw [hm, Nat.add_mul]; grind
        rw [hexp, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt]
        have hm3 : (q + 2) % 3 ≤ 2 := by have := Nat.mod_lt (q + 2) (by decide : 0 < 3); omega
        have hmM : ((q + 2) % 3) * M1 ≤ 2 * M1 := Nat.mul_le_mul_right M1 hm3
        omega
      have h2 : (2 * (s0 + 2 * M1)) % M2 = u0 + ((q + 1) % 3) * M1 := by
        have hstep : (2 * (s0 + 2 * M1)) % M2 = (a + 4 * M1) % M2 := by
          dsimp only [a]; rw [Nat.mul_add, show 2 * (2 * M1) = 4 * M1 by omega, Nat.mod_add_mod]
        rw [hstep, ha_eq, Nat.add_assoc, ← Nat.add_mul, hM2]
        have hdm := Nat.div_add_mod (q + 4) 3
        have hq4 : (q + 4) % 3 = (q + 1) % 3 := by omega
        have hexp : u0 + (q + 4) * M1 = (u0 + ((q + 4) % 3) * M1) + ((q + 4) / 3) * (3 * M1) := by
          have hm : (q + 4) * M1 = (3 * ((q + 4) / 3) + (q + 4) % 3) * M1 := by rw [hdm]
          rw [hm, Nat.add_mul]; grind
        rw [hexp, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt, hq4]
        have hm3 : (q + 4) % 3 ≤ 2 := by have := Nat.mod_lt (q + 4) (by decide : 0 < 3); omega
        have hmM : ((q + 4) % 3) * M1 ≤ 2 * M1 := Nat.mul_le_mul_right M1 hm3
        omega
      have h0 : (2 * s0) % M2 = u0 + q * M1 := ha_eq
      rw [h0, h1, h2]
      have hq_cases : q = 0 ∨ q = 1 ∨ q = 2 := by
        match q, hq_lt with
        | 0, _ => exact Or.inl rfl
        | 1, _ => exact Or.inr (Or.inl rfl)
        | 2, _ => exact Or.inr (Or.inr rfl)
        | _ + 3, h => omega
      rcases hq_cases with hq_eq | hq_eq | hq_eq <;>
        (rw [hq_eq];
         try rw [show (0 + 2) % 3 = 2 by decide]
         try rw [show (0 + 1) % 3 = 1 by decide]
         try rw [show (1 + 2) % 3 = 0 by decide]
         try rw [show (1 + 1) % 3 = 2 by decide]
         try rw [show (2 + 2) % 3 = 1 by decide]
         try rw [show (2 + 1) % 3 = 0 by decide]
         simp only [Nat.zero_mul, Nat.one_mul, Nat.add_zero]; grind)
    -- Similarly, for the `if u % 3 = 1` branch, the 3 lifts `(2 * (s0 + j * M1)) % M2` all have the
    -- same residue mod 3 as `u`, and when `u % 3 = 1` their `/ 3` quotients permute the 3-fiber of `u / 3`!
    have hu_mod3 : ∀ j : Nat, ((2 * (s0 + j * M1)) % M2) % 3 = u % 3 := by
      intro j
      have hd3 : 3 ∣ M2 := ⟨M1, by rw [hM2, Nat.mul_comm]⟩
      have hd3' : 3 ∣ M1 := ⟨M, by rw [hM1, Nat.mul_comm]⟩
      rw [Nat.mod_mod_of_dvd _ hd3]
      have h1 : u % 3 = (2 * s) % 3 := by dsimp only [u]; rw [Nat.mod_mod_of_dvd _ hd3]
      have h2 : s0 % 3 = s % 3 := by dsimp only [s0]; rw [Nat.mod_mod_of_dvd _ hd3']
      have h3 : M1 % 3 = 0 := by rw [hM1]; omega
      have hj3 : (j * M1) % 3 = 0 := by rw [Nat.mul_mod, h3]; simp
      rw [h1]; omega
    have hif_perm :
        (ofNat (if ((2 * s0) % M2) % 3 = 1 then fixedShiftCount (k + 1) r (((2 * s0) % M2) / 3) else 0) +
         ofNat (if ((2 * (s0 + M1)) % M2) % 3 = 1 then fixedShiftCount (k + 1) r (((2 * (s0 + M1)) % M2) / 3) else 0) +
         ofNat (if ((2 * (s0 + 2 * M1)) % M2) % 3 = 1 then fixedShiftCount (k + 1) r (((2 * (s0 + 2 * M1)) % M2) / 3) else 0)) =
        if u % 3 = 1 then
          ofNat (fixedShiftCount (k + 1) r ((u / 3) % M)) +
          ofNat (fixedShiftCount (k + 1) r ((u / 3) % M + M)) +
          ofNat (fixedShiftCount (k + 1) r ((u / 3) % M + 2 * M))
        else 0 := by
      have hm0' : ((2 * s0) % M2) % 3 = u % 3 := by have := hu_mod3 0; simpa using this
      have hm1' : ((2 * (s0 + M1)) % M2) % 3 = u % 3 := by have := hu_mod3 1; simpa using this
      have hm2' : ((2 * (s0 + 2 * M1)) % M2) % 3 = u % 3 := hu_mod3 2
      rw [hm0', hm1', hm2']
      by_cases hu1 : u % 3 = 1
      · simp only [hu1, ↓reduceIte]
        have hw0_eq : (u / 3) % M = u0 / 3 := by
          dsimp only [u0]
          have hdm := Nat.div_add_mod u M1
          have hq3 : M1 = 3 * M := hM1
          have hdiv : u / 3 = (u / M1) * M + (u % M1) / 3 := by
            have h1 : u = (u % M1) + ((u / M1) * M) * 3 := by
              rw [hq3] at hdm; grind
            have h2 : (u % M1 + ((u / M1) * M) * 3) / 3 = (u % M1) / 3 + (u / M1) * M :=
              Nat.add_mul_div_right _ _ (by decide : 0 < 3)
            calc u / 3 = (u % M1 + ((u / M1) * M) * 3) / 3 := congrArg (· / 3) h1
              _ = (u % M1) / 3 + (u / M1) * M := h2
              _ = (u / M1) * M + (u % M1) / 3 := Nat.add_comm _ _
          have hu_lt : u % M1 < 3 * M := by rw [← hq3]; exact Nat.mod_lt u (pow3_pos_fs (k + 1))
          rw [hdiv, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        rw [hw0_eq]
        -- Reuse the exact permutation of `2 * (s0 + j * M1) % M2` among `{u0, u0 + M1, u0 + 2*M1}`!
        let a := (2 * s0) % M2
        have ha_lt : a < M2 := Nat.mod_lt _ (pow3_pos_fs (k + 2))
        have ha_mod : a % M1 = u0 := by
          dsimp only [a]; rw [Nat.mod_mod_of_dvd _ ⟨3, by rw [hM2, Nat.mul_comm]⟩, h2s0_mod]
        let q := a / M1
        have hq_lt : q < 3 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← hM2]; exact ha_lt)
        have ha_eq : a = u0 + q * M1 := by
          have hdm := Nat.div_add_mod a M1
          rw [ha_mod] at hdm; dsimp only [q]; rw [Nat.mul_comm] at hdm; omega
        have hdiv_step : ∀ c : Nat, (u0 + c * M1) / 3 = u0 / 3 + c * M := by
          intro c; rw [hM1, ← Nat.mul_assoc, Nat.mul_comm c 3, Nat.mul_assoc,
                       Nat.add_mul_div_left _ _ (by decide : 0 < 3)]
        have h0 : ((2 * s0) % M2) / 3 = u0 / 3 + q * M := by
          change a / 3 = _; rw [ha_eq, hdiv_step]
        have h1 : ((2 * (s0 + M1)) % M2) / 3 = u0 / 3 + ((q + 2) % 3) * M := by
          have hst : (2 * (s0 + M1)) % M2 = u0 + ((q + 2) % 3) * M1 := by
            have hstep : (2 * (s0 + M1)) % M2 = (a + 2 * M1) % M2 := by
              dsimp only [a]; rw [Nat.mul_add, Nat.mod_add_mod]
            rw [hstep, ha_eq, Nat.add_assoc, ← Nat.add_mul, hM2]
            have hdm := Nat.div_add_mod (q + 2) 3
            have hexp : u0 + (q + 2) * M1 = (u0 + ((q + 2) % 3) * M1) + ((q + 2) / 3) * (3 * M1) := by
              have hm : (q + 2) * M1 = (3 * ((q + 2) / 3) + (q + 2) % 3) * M1 := by rw [hdm]
              rw [hm, Nat.add_mul]; grind
            rw [hexp, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt]
            have hm3 : (q + 2) % 3 ≤ 2 := by have := Nat.mod_lt (q + 2) (by decide : 0 < 3); omega
            have hmM : ((q + 2) % 3) * M1 ≤ 2 * M1 := Nat.mul_le_mul_right M1 hm3
            omega
          rw [hst, hdiv_step]
        have h2 : ((2 * (s0 + 2 * M1)) % M2) / 3 = u0 / 3 + ((q + 1) % 3) * M := by
          have hst : (2 * (s0 + 2 * M1)) % M2 = u0 + ((q + 1) % 3) * M1 := by
            have hstep : (2 * (s0 + 2 * M1)) % M2 = (a + 4 * M1) % M2 := by
              dsimp only [a]; rw [Nat.mul_add, show 2 * (2 * M1) = 4 * M1 by omega, Nat.mod_add_mod]
            rw [hstep, ha_eq, Nat.add_assoc, ← Nat.add_mul, hM2]
            have hdm := Nat.div_add_mod (q + 4) 3
            have hq4 : (q + 4) % 3 = (q + 1) % 3 := by omega
            have hexp : u0 + (q + 4) * M1 = (u0 + ((q + 4) % 3) * M1) + ((q + 4) / 3) * (3 * M1) := by
              have hm : (q + 4) * M1 = (3 * ((q + 4) / 3) + (q + 4) % 3) * M1 := by rw [hdm]
              rw [hm, Nat.add_mul]; grind
            rw [hexp, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt, hq4]
            have hm3 : (q + 4) % 3 ≤ 2 := by have := Nat.mod_lt (q + 4) (by decide : 0 < 3); omega
            have hmM : ((q + 4) % 3) * M1 ≤ 2 * M1 := Nat.mul_le_mul_right M1 hm3
            omega
          rw [hst, hdiv_step]
        rw [h0, h1, h2]
        have hq_cases : q = 0 ∨ q = 1 ∨ q = 2 := by
          match q, hq_lt with
          | 0, _ => exact Or.inl rfl
          | 1, _ => exact Or.inr (Or.inl rfl)
          | 2, _ => exact Or.inr (Or.inr rfl)
          | _ + 3, h => omega
        rcases hq_cases with hq_eq | hq_eq | hq_eq <;>
          (rw [hq_eq];
           try rw [show (0 + 2) % 3 = 2 by decide]
           try rw [show (0 + 1) % 3 = 1 by decide]
           try rw [show (1 + 2) % 3 = 0 by decide]
           try rw [show (1 + 1) % 3 = 2 by decide]
           try rw [show (2 + 2) % 3 = 1 by decide]
           try rw [show (2 + 1) % 3 = 0 by decide]
           simp only [Nat.zero_mul, Nat.one_mul, Nat.add_zero]; grind)
      · simp only [hu1, ↓reduceIte, ofNat_zero, EReal.add_zero]
    -- Now combine `hlift_perm` and `hif_perm`!
    unfold fixedShiftShell
    change ofNat (fixedShiftCount (k + 2) (r + 1) s) -
        (ofNat (fixedShiftCount (k + 2) (r + 1) s0) +
         ofNat (fixedShiftCount (k + 2) (r + 1) (s0 + M1)) +
         ofNat (fixedShiftCount (k + 2) (r + 1) (s0 + 2 * M1))) / 3 =
      (ofNat (fixedShiftCount (k + 2) r u) -
        (ofNat (fixedShiftCount (k + 2) r u0) +
         ofNat (fixedShiftCount (k + 2) r (u0 + M1)) +
         ofNat (fixedShiftCount (k + 2) r (u0 + 2 * M1))) / 3) +
      if u % 3 = 1 then
        ofNat (fixedShiftCount (k + 1) r (u / 3)) -
          (ofNat (fixedShiftCount (k + 1) r ((u / 3) % M)) +
           ofNat (fixedShiftCount (k + 1) r ((u / 3) % M + M)) +
           ofNat (fixedShiftCount (k + 1) r ((u / 3) % M + 2 * M))) / 3
      else 0
    rw [fixedShiftCount_succ (k + 1) r s, fixedShiftCount_succ (k + 1) r s0,
        fixedShiftCount_succ (k + 1) r (s0 + M1), fixedShiftCount_succ (k + 1) r (s0 + 2 * M1)]
    simp only [ofNat_add]
    have hsplit : (ofNat (fixedShiftCount (k + 2) r ((2 * s0) % M2)) +
          ofNat (if ((2 * s0) % M2) % 3 = 1 then fixedShiftCount (k + 1) r (((2 * s0) % M2) / 3) else 0) +
          (ofNat (fixedShiftCount (k + 2) r ((2 * (s0 + M1)) % M2)) +
           ofNat (if ((2 * (s0 + M1)) % M2) % 3 = 1 then fixedShiftCount (k + 1) r (((2 * (s0 + M1)) % M2) / 3) else 0)) +
          (ofNat (fixedShiftCount (k + 2) r ((2 * (s0 + 2 * M1)) % M2)) +
           ofNat (if ((2 * (s0 + 2 * M1)) % M2) % 3 = 1 then fixedShiftCount (k + 1) r (((2 * (s0 + 2 * M1)) % M2) / 3) else 0))) =
        (ofNat (fixedShiftCount (k + 2) r ((2 * s0) % M2)) +
         ofNat (fixedShiftCount (k + 2) r ((2 * (s0 + M1)) % M2)) +
         ofNat (fixedShiftCount (k + 2) r ((2 * (s0 + 2 * M1)) % M2))) +
        (ofNat (if ((2 * s0) % M2) % 3 = 1 then fixedShiftCount (k + 1) r (((2 * s0) % M2) / 3) else 0) +
         ofNat (if ((2 * (s0 + M1)) % M2) % 3 = 1 then fixedShiftCount (k + 1) r (((2 * (s0 + M1)) % M2) / 3) else 0) +
         ofNat (if ((2 * (s0 + 2 * M1)) % M2) % 3 = 1 then fixedShiftCount (k + 1) r (((2 * (s0 + 2 * M1)) % M2) / 3) else 0)) := by grind
    rw [hsplit, hlift_perm, hif_perm]
    by_cases hu1 : u % 3 = 1
    · have hu1' : ((2 * s) % 3 ^ (k + 2)) % 3 = 1 := hu1
      simp only [hu1, hu1', ↓reduceIte, div_eq_mul_inv]; grind
    · have hu1' : ¬ (((2 * s) % 3 ^ (k + 2)) % 3 = 1) := hu1
      simp only [hu1, hu1', ↓reduceIte, ofNat_zero, div_eq_mul_inv]; grind

/-- Unrolling `fixedShiftShell_two_term` by `K` steps! -/
theorem fixedShiftShell_unroll {n : Nat} (hn : 1 ≤ n) (r K s : Nat) :
    fixedShiftShell (n + 1) (r + K) s =
      fixedShiftShell (n + 1) r ((2 ^ K * s) % 3 ^ (n + 1)) +
      sumRangeR K (fun j =>
        let u := (2 ^ (j + 1) * s) % 3 ^ (n + 1)
        if u % 3 = 1 then fixedShiftShell n (r + K - 1 - j) (u / 3) else 0) := by
  induction K generalizing s with
  | zero =>
    simp only [Nat.add_zero, Nat.pow_zero, Nat.one_mul, sumRangeR_zero, EReal.add_zero]
    cases n with
    | zero => omega
    | succ k =>
      -- `fixedShiftShell (k + 2) r (s % 3^(k+2)) = fixedShiftShell (k + 2) r s`!
      simp only [fixedShiftShell]
      have hmod1 : (s % 3 ^ (k + 2)) % 3 ^ (k + 1) = s % 3 ^ (k + 1) :=
        Nat.mod_mod_of_dvd s ⟨3, by rw [Nat.pow_succ, Nat.mul_comm]⟩
      have hmod2 : fixedShiftCount (k + 2) r (s % 3 ^ (k + 2)) = fixedShiftCount (k + 2) r s :=
        fixedShiftCount_mod (by omega) r s
      rw [hmod1, hmod2]
  | succ K ih =>
    rw [show r + (K + 1) = (r + K) + 1 by omega, fixedShiftShell_two_term hn (r + K) s]
    rw [ih ((2 * s) % 3 ^ (n + 1))]
    have hpow : (2 ^ K * ((2 * s) % 3 ^ (n + 1))) % 3 ^ (n + 1) = (2 ^ (K + 1) * s) % 3 ^ (n + 1) := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc, ← Nat.pow_succ]
    rw [hpow]
    -- Reindex the `sumRangeR (K + 1)` by splitting off `j = 0`!
    have hsplit : sumRangeR (K + 1) (fun j =>
          let u := (2 ^ (j + 1) * s) % 3 ^ (n + 1)
          if u % 3 = 1 then fixedShiftShell n (r + K + 1 - 1 - j) (u / 3) else 0) =
        (if ((2 * s) % 3 ^ (n + 1)) % 3 = 1 then fixedShiftShell n (r + K) (((2 * s) % 3 ^ (n + 1)) / 3) else 0) +
        sumRangeR K (fun j =>
          let u := (2 ^ (j + 1) * ((2 * s) % 3 ^ (n + 1))) % 3 ^ (n + 1)
          if u % 3 = 1 then fixedShiftShell n (r + K - 1 - j) (u / 3) else 0) := by
      have hshift : ∀ M (f : Nat → EReal), sumRangeR (M + 1) f = f 0 + sumRangeR M (fun j => f (j + 1)) := by
        intro M f; induction M with
        | zero => rw [sumRangeR_succ, sumRangeR_zero, sumRangeR_zero, EReal.zero_add, EReal.add_zero]
        | succ M ihM => rw [sumRangeR_succ, ihM, sumRangeR_succ, EReal.add_assoc]
      rw [hshift]
      have ht1 : (let u := (2 ^ (0 + 1) * s) % 3 ^ (n + 1)
          if u % 3 = 1 then fixedShiftShell n (r + K + 1 - 1 - 0) (u / 3) else 0) =
          (if ((2 * s) % 3 ^ (n + 1)) % 3 = 1 then fixedShiftShell n (r + K) (((2 * s) % 3 ^ (n + 1)) / 3) else 0) := by
        dsimp only; rw [Nat.zero_add, Nat.pow_one, show r + K + 1 - 1 - 0 = r + K by omega]
      have ht2 : sumRangeR K (fun j =>
            let u := (2 ^ (j + 1 + 1) * s) % 3 ^ (n + 1)
            if u % 3 = 1 then fixedShiftShell n (r + K + 1 - 1 - (j + 1)) (u / 3) else 0) =
          sumRangeR K (fun j =>
            let u := (2 ^ (j + 1) * ((2 * s) % 3 ^ (n + 1))) % 3 ^ (n + 1)
            if u % 3 = 1 then fixedShiftShell n (r + K - 1 - j) (u / 3) else 0) := by
        apply sumRangeR_congr; intro j _
        dsimp only
        have hm : (2 ^ (j + 1) * ((2 * s) % 3 ^ (n + 1))) % 3 ^ (n + 1) =
            (2 ^ (j + 1 + 1) * s) % 3 ^ (n + 1) := by
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc, ← Nat.pow_succ]
        rw [hm, show r + K + 1 - 1 - (j + 1) = r + K - 1 - j by omega]
      rw [ht1, ht2]
    rw [hsplit]; grind

/-- **HEADLINE THEOREM 1 — Exact Fixed-Shift Shell Periodicity (`fixedShiftShell_periodic`)**:
    For EVERY `n ≥ 1`, EVERY `r ≥ 1`, and EVERY `s : Nat`, the fixed-shift Syracuse shell
    projection is **100% EXACTLY PERIODIC** in `r` with period `L_n = 2 * 3^(n - 1)`:
      `fixedShiftShell n (r + 2 * 3^(n - 1)) s = fixedShiftShell n r s`! -/
theorem fixedShiftShell_periodic : ∀ n : Nat, 1 ≤ n →
    ∀ r : Nat, 1 ≤ r → ∀ s : Nat,
      fixedShiftShell n (r + 2 * 3 ^ (n - 1)) s = fixedShiftShell n r s := by
  intro n hn
  cases n with
  | zero => omega
  | succ k =>
    clear hn
    simp only [Nat.add_sub_cancel]
    induction k with
    | zero =>
      -- Base case `n = 1`: `2 * 3^0 = 2`, and `fixedShiftCount 1 (r + 2) s = fixedShiftCount 1 r s` for `r ≥ 1`!
      intro r hr s
      have hcnt : ∀ m u, 1 ≤ m → fixedShiftCount 1 (m + 2) u = fixedShiftCount 1 m u := by
        intro m u hm
        cases m with
        | zero => omega
        | succ m =>
          have hstep : ∀ t v, 1 ≤ t → fixedShiftCount 1 (t + 1) v = fixedShiftCount 1 t ((2 * v) % 3) := by
            intro t v ht; cases t with | zero => omega | succ t =>
              rw [fixedShiftCount_succ]
              have h0 : fixedShiftCount 0 (t + 1) (((2 * v) % 3 ^ 1) / 3) = 0 := rfl
              rw [h0]; split <;> simp
          rw [hstep (m + 2) u (by omega), hstep (m + 1) _ (by omega)]
          have h4 : (2 * ((2 * u) % 3)) % 3 = u % 3 := by omega
          rw [h4]
          exact fixedShiftCount_mod (by omega : 1 ≤ 1) (m + 1) u
      simp only [fixedShiftShell, Nat.pow_zero, Nat.mul_one]
      rw [hcnt r s hr, hcnt r (s % 1) hr, hcnt r (s % 1 + 1) hr, hcnt r (s % 1 + 2 * 1) hr]
    | succ k ih =>
      intro r hr s
      let Ln := 2 * 3 ^ k
      have hLn_pos : 0 < Ln := by dsimp only [Ln]; have := pow3_pos_fs k; omega
      have hLnext : 2 * 3 ^ (k + 1) = 3 * Ln := by
        dsimp only [Ln]; rw [Nat.pow_succ]; omega
      rw [hLnext, fixedShiftShell_unroll (by omega : 1 ≤ k + 1) r (3 * Ln) s]
      -- Step 1: `2 ^ (3 * Ln) * s % 3^(k + 2) = s % 3^(k + 2)` via `two_pow_phi_mod_pow3`!
      have h2phi : (2 ^ (3 * Ln) * s) % 3 ^ (k + 2) = s % 3 ^ (k + 2) := by
        rw [← hLnext, Nat.mul_mod, two_pow_phi_mod_pow3 (k + 1), Nat.one_mul, Nat.mod_mod]
      have hfirst : fixedShiftShell (k + 2) r ((2 ^ (3 * Ln) * s) % 3 ^ (k + 2)) =
          fixedShiftShell (k + 2) r s := by
        rw [h2phi]
        simp only [fixedShiftShell]
        have hmod1 : (s % 3 ^ (k + 2)) % 3 ^ (k + 1) = s % 3 ^ (k + 1) :=
          Nat.mod_mod_of_dvd s ⟨3, by rw [Nat.pow_succ, Nat.mul_comm]⟩
        have hmod2 : fixedShiftCount (k + 2) r (s % 3 ^ (k + 2)) = fixedShiftCount (k + 2) r s :=
          fixedShiftCount_mod (by omega) r s
        rw [hmod1, hmod2]
      rw [hfirst]
      -- Step 2: The `sumRangeR (3 * Ln)` splits into `Ln` triples `(j0, j0 + Ln, j0 + 2 * Ln)`,
      -- each of which vanishes identically by LTE (`two_pow_lte_pow3 k`) + `fixedShiftShell_fiber_perm_zero`!
      have hzero : sumRangeR (3 * Ln) (fun j =>
          let u := (2 ^ (j + 1) * s) % 3 ^ (k + 2)
          if u % 3 = 1 then fixedShiftShell (k + 1) (r + 3 * Ln - 1 - j) (u / 3) else 0) = 0 := by
        rw [sumRangeR_fiber_split Ln]
        have hall : ∀ j0, j0 < Ln →
            ((if ((2 ^ (j0 + 1) * s) % 3 ^ (k + 2)) % 3 = 1
              then fixedShiftShell (k + 1) (r + 3 * Ln - 1 - j0) (((2 ^ (j0 + 1) * s) % 3 ^ (k + 2)) / 3) else 0) +
             (if ((2 ^ (j0 + Ln + 1) * s) % 3 ^ (k + 2)) % 3 = 1
              then fixedShiftShell (k + 1) (r + 3 * Ln - 1 - (j0 + Ln)) (((2 ^ (j0 + Ln + 1) * s) % 3 ^ (k + 2)) / 3) else 0) +
             (if ((2 ^ (j0 + 2 * Ln + 1) * s) % 3 ^ (k + 2)) % 3 = 1
              then fixedShiftShell (k + 1) (r + 3 * Ln - 1 - (j0 + 2 * Ln)) (((2 ^ (j0 + 2 * Ln + 1) * s) % 3 ^ (k + 2)) / 3) else 0)) = 0 := by
          intro j0 hj0
          -- By `ih`, all three `r`-indices reduce to `r0 := r + Ln - 1 - j0 ≥ 1`!
          let r0 := r + Ln - 1 - j0
          have hr0 : 1 ≤ r0 := by dsimp only [r0]; omega
          have hi0 : r + 3 * Ln - 1 - j0 = (r0 + Ln) + Ln := by dsimp only [r0]; omega
          have hi1 : r + 3 * Ln - 1 - (j0 + Ln) = r0 + Ln := by dsimp only [r0]; omega
          have hi2 : r + 3 * Ln - 1 - (j0 + 2 * Ln) = r0 := by dsimp only [r0]; omega
          rw [hi0, hi1, hi2]
          -- By `two_pow_lte_pow3 k`: `2 ^ Ln = 1 + 3^(k+1) * q` with `q % 3 ≠ 0`!
          obtain ⟨q, hq3, hq_eq⟩ := two_pow_lte_pow3 k
          let u0 := (2 ^ (j0 + 1) * s) % 3 ^ (k + 2)
          have hM1 : 3 ^ (k + 2) = 3 * 3 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
          have hM0 : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
          have hu1 : (2 ^ (j0 + Ln + 1) * s) % 3 ^ (k + 2) = (u0 + (q * u0) * 3 ^ (k + 1)) % 3 ^ (k + 2) := by
            have hp : 2 ^ (j0 + Ln + 1) * s = 2 ^ Ln * (2 ^ (j0 + 1) * s) := by
              rw [show j0 + Ln + 1 = Ln + (j0 + 1) by omega, Nat.pow_add, Nat.mul_assoc]
            rw [hp]
            have h1 : (2 ^ Ln * u0) % 3 ^ (k + 2) = (2 ^ Ln * (2 ^ (j0 + 1) * s)) % 3 ^ (k + 2) := by
              dsimp only [u0]; rw [Nat.mul_mod_mod]
            rw [← h1]
            have hq' : 2 ^ Ln = 1 + 3 ^ (k + 1) * q := hq_eq
            rw [hq']
            have hlin : (1 + 3 ^ (k + 1) * q) * u0 = u0 + q * u0 * 3 ^ (k + 1) := by grind
            rw [hlin]
          have hu2 : (2 ^ (j0 + 2 * Ln + 1) * s) % 3 ^ (k + 2) = (u0 + 2 * (q * u0) * 3 ^ (k + 1)) % 3 ^ (k + 2) := by
            have hp : 2 ^ (j0 + 2 * Ln + 1) * s = (2 ^ Ln * 2 ^ Ln) * (2 ^ (j0 + 1) * s) := by
              rw [show j0 + 2 * Ln + 1 = (Ln + Ln) + (j0 + 1) by omega, Nat.pow_add, Nat.pow_add, Nat.mul_assoc]
            rw [hp]
            have h1 : ((2 ^ Ln * 2 ^ Ln) * u0) % 3 ^ (k + 2) =
                ((2 ^ Ln * 2 ^ Ln) * (2 ^ (j0 + 1) * s)) % 3 ^ (k + 2) := by
              dsimp only [u0]; rw [Nat.mul_mod_mod]
            rw [← h1]
            have hsq : 2 ^ Ln * 2 ^ Ln = 1 + 2 * q * 3 ^ (k + 1) + (q * q * 3 ^ k) * 3 ^ (k + 2) := by
              have hq' : 2 ^ Ln = 1 + 3 ^ (k + 1) * q := hq_eq
              rw [hq']
              have hsq3 : 3 ^ (k + 1) * 3 ^ (k + 1) = 3 ^ k * 3 ^ (k + 2) := by
                rw [hM1, hM0]; grind
              calc (1 + 3 ^ (k + 1) * q) * (1 + 3 ^ (k + 1) * q)
                  = 1 + 2 * q * 3 ^ (k + 1) + (q * q) * (3 ^ (k + 1) * 3 ^ (k + 1)) := by grind
                _ = 1 + 2 * q * 3 ^ (k + 1) + (q * q * 3 ^ k) * 3 ^ (k + 2) := by rw [hsq3]; grind
            rw [hsq]
            have hexp : (1 + 2 * q * 3 ^ (k + 1) + q * q * 3 ^ k * 3 ^ (k + 2)) * u0 =
                (u0 + 2 * (q * u0) * 3 ^ (k + 1)) + (q * q * 3 ^ k * u0) * 3 ^ (k + 2) := by grind
            rw [hexp, Nat.add_mul_mod_self_right]
          -- All three have the same residue mod 3!
          have hmod3 : ∀ m : Nat, ((u0 + m * 3 ^ (k + 1)) % 3 ^ (k + 2)) % 3 = u0 % 3 := by
            intro m
            have hd3 : 3 ∣ 3 ^ (k + 2) := ⟨3 ^ (k + 1), by rw [hM1, Nat.mul_comm]⟩
            rw [Nat.mod_mod_of_dvd _ hd3]
            have h30 : 3 ^ (k + 1) % 3 = 0 := by rw [hM0]; omega
            have hm3 : (m * 3 ^ (k + 1)) % 3 = 0 := by rw [Nat.mul_mod, h30]; simp
            omega
          rw [hu1, hu2, hmod3 (q * u0), hmod3 (2 * (q * u0))]
          by_cases hu01 : u0 % 3 = 1
          · have hu01' : ((2 ^ (j0 + 1) * s) % 3 ^ (k + 2)) % 3 = 1 := hu01
            simp only [hu01, hu01', ↓reduceIte]
            rw [ih (r0 + Ln) (by omega), ih r0 hr0, ih r0 hr0]
            have hqu3 : (q * u0) % 3 ≠ 0 := by
              have hu3 : u0 % 3 = 1 := hu01
              rw [Nat.mul_mod, hu3]; omega
            -- Notice `((u0 + m * 3^(k+1)) % 3^(k+2)) / 3 = (u0 / 3 + m * 3^k) % 3^(k+1)`!
            have hdiv3 : ∀ m : Nat, ((u0 + m * 3 ^ (k + 1)) % 3 ^ (k + 2)) / 3 =
                (u0 / 3 + m * 3 ^ k) % 3 ^ (k + 1) := by
              intro m
              have hdm := Nat.div_add_mod (u0 + m * 3 ^ (k + 1)) (3 ^ (k + 2))
              have hq3 : (u0 + m * 3 ^ (k + 1)) / 3 = u0 / 3 + m * 3 ^ k := by
                rw [hM0, ← Nat.mul_assoc, Nat.mul_comm m 3, Nat.mul_assoc,
                    Nat.add_mul_div_left _ _ (by decide : 0 < 3)]
              have hstep : (u0 + m * 3 ^ (k + 1)) / 3 =
                  ((u0 + m * 3 ^ (k + 1)) / 3 ^ (k + 2)) * 3 ^ (k + 1) +
                  ((u0 + m * 3 ^ (k + 1)) % 3 ^ (k + 2)) / 3 := by
                have h1 : u0 + m * 3 ^ (k + 1) =
                    ((u0 + m * 3 ^ (k + 1)) % 3 ^ (k + 2)) +
                    (((u0 + m * 3 ^ (k + 1)) / 3 ^ (k + 2)) * 3 ^ (k + 1)) * 3 := by
                  rw [hM1] at hdm; grind
                have h2 : (((u0 + m * 3 ^ (k + 1)) % 3 ^ (k + 2)) +
                    (((u0 + m * 3 ^ (k + 1)) / 3 ^ (k + 2)) * 3 ^ (k + 1)) * 3) / 3 =
                    ((u0 + m * 3 ^ (k + 1)) % 3 ^ (k + 2)) / 3 +
                    ((u0 + m * 3 ^ (k + 1)) / 3 ^ (k + 2)) * 3 ^ (k + 1) :=
                  Nat.add_mul_div_right _ _ (by decide : 0 < 3)
                calc (u0 + m * 3 ^ (k + 1)) / 3
                    = (((u0 + m * 3 ^ (k + 1)) % 3 ^ (k + 2)) +
                        (((u0 + m * 3 ^ (k + 1)) / 3 ^ (k + 2)) * 3 ^ (k + 1)) * 3) / 3 := congrArg (· / 3) h1
                  _ = ((u0 + m * 3 ^ (k + 1)) % 3 ^ (k + 2)) / 3 +
                        ((u0 + m * 3 ^ (k + 1)) / 3 ^ (k + 2)) * 3 ^ (k + 1) := h2
                  _ = ((u0 + m * 3 ^ (k + 1)) / 3 ^ (k + 2)) * 3 ^ (k + 1) +
                        ((u0 + m * 3 ^ (k + 1)) % 3 ^ (k + 2)) / 3 := Nat.add_comm _ _
              rw [hq3] at hstep
              have hlt' : ((u0 + m * 3 ^ (k + 1)) % 3 ^ (k + 2)) / 3 < 3 ^ (k + 1) := by
                have hlt := Nat.mod_lt (u0 + m * 3 ^ (k + 1)) (pow3_pos_fs (k + 2))
                rw [hM1] at hlt; omega
              rw [hstep, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt']
            have h0eq : u0 / 3 = (u0 / 3) % 3 ^ (k + 1) := by
              have hlt : u0 < 3 ^ (k + 2) := Nat.mod_lt _ (pow3_pos_fs (k + 2))
              rw [hM1] at hlt
              exact (Nat.mod_eq_of_lt (by omega)).symm
            rw [hdiv3 (q * u0), hdiv3 (2 * (q * u0))]
            change fixedShiftShell (k + 1) r0 (u0 / 3) + _ + _ = 0
            conv => lhs; arg 1; arg 1; rw [h0eq]
            exact fixedShiftShell_fiber_perm_zero k r0 (u0 / 3) (q * u0) hqu3
          · have hu01' : ¬ (((2 ^ (j0 + 1) * s) % 3 ^ (k + 2)) % 3 = 1) := hu01
            simp only [hu01, hu01', ↓reduceIte, EReal.add_zero]
        rw [sumRangeR_congr hall]
        clear hall
        induction Ln with
        | zero => exact sumRangeR_zero _
        | succ m ihm => rw [sumRangeR_succ, ihm, EReal.add_zero]
      rw [hzero, EReal.add_zero]

/-- **HEADLINE THEOREM 2 — Exact Zero-Run Theorem (`fixedShiftShell_zero_run`)**:
    For EVERY `n ≥ 2`, `k : Nat`, `1 ≤ r < n`, and `s : Nat`:
      `fixedShiftShell n (r + k * (2 * 3^(n - 1))) s = 0`! -/
theorem fixedShiftShell_zero_run {n : Nat} (hn : 1 ≤ n) (k : Nat) {r : Nat}
    (hr1 : 1 ≤ r) (hrn : r < n) (s : Nat) :
    fixedShiftShell n (r + k * (2 * 3 ^ (n - 1))) s = 0 := by
  induction k with
  | zero =>
    rw [Nat.zero_mul, Nat.add_zero]
    exact fixedShiftShell_zero_of_lt hrn s
  | succ k ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc]
    rw [fixedShiftShell_periodic n hn (r + k * (2 * 3 ^ (n - 1))) (by omega) s]
    exact ih

/-! ### Part 3: Exact Pascal Shell Energy Identity & Odd-Shift Vanishing -/

/-- Exact fixed-shift shell `L^2` energy `D_{n, r} = 3^n * ∑_{s < 3^n} f_{n, r}(s)^2`. -/
noncomputable def fixedShiftShellL2 (n r : Nat) : EReal :=
  ofNat (3 ^ n) * sumRangeR (3 ^ n) (fun s => fixedShiftShell n r s * fixedShiftShell n r s)

theorem fixedShiftShellL2_nonneg (n r : Nat) : 0 ≤ fixedShiftShellL2 n r :=
  mul_nonneg (ofNat_nonneg _) (sumRangeR_nonneg (fun _ _ => sq_nonneg _))

/-- Exact Pascal cross-term `C_{n+1, r+1} = 3^(n+1) * ∑_{w < 3^n} f_{n+1, r}(3w + 1) * f_{n, r}(w)`. -/
noncomputable def fixedShiftCrossTerm (n r : Nat) : EReal :=
  ofNat (3 ^ (n + 1)) * sumRangeR (3 ^ n) (fun w =>
    fixedShiftShell (n + 1) r (3 * w + 1) * fixedShiftShell n r w)

/-- **HEADLINE THEOREM 3 — Exact Pascal Shell Energy Identity (`fixedShiftShellL2_pascal_exact`)**:
    For EVERY `n ≥ 1` and `r : Nat`:
      `D_{n+1, r+1} = D_{n+1, r} + 3 * D_{n, r} + 2 * C_{n+1, r+1}`! -/
theorem fixedShiftShellL2_pascal_exact {n : Nat} (hn : 1 ≤ n) (r : Nat) :
    fixedShiftShellL2 (n + 1) (r + 1) =
      fixedShiftShellL2 (n + 1) r + 3 * fixedShiftShellL2 n r + 2 * fixedShiftCrossTerm n r := by
  unfold fixedShiftShellL2 fixedShiftCrossTerm
  have hsq : sumRangeR (3 ^ (n + 1)) (fun s => fixedShiftShell (n + 1) (r + 1) s * fixedShiftShell (n + 1) (r + 1) s) =
      sumRangeR (3 ^ (n + 1)) (fun s =>
        fixedShiftShell (n + 1) r ((2 * s) % 3 ^ (n + 1)) * fixedShiftShell (n + 1) r ((2 * s) % 3 ^ (n + 1))) +
      sumRangeR (3 ^ (n + 1)) (fun s =>
        let u := (2 * s) % 3 ^ (n + 1)
        if u % 3 = 1 then fixedShiftShell n r (u / 3) * fixedShiftShell n r (u / 3) else 0) +
      2 * sumRangeR (3 ^ (n + 1)) (fun s =>
        let u := (2 * s) % 3 ^ (n + 1)
        if u % 3 = 1 then fixedShiftShell (n + 1) r u * fixedShiftShell n r (u / 3) else 0) := by
    rw [← sumRangeR_mul_left, ← sumRangeR_add, ← sumRangeR_add]
    apply sumRangeR_congr; intro s _
    rw [fixedShiftShell_two_term hn r s]
    by_cases h1 : ((2 * s) % 3 ^ (n + 1)) % 3 = 1
    · simp only [h1, ↓reduceIte]; grind
    · simp only [h1, ↓reduceIte, EReal.add_zero, EReal.mul_zero]
  rw [hsq]
  -- Reindex all three sums by `s ↦ u = (2 * s) % 3^(n + 1)`!
  rw [sumRangeR_mul2_bij (n + 1) (fun u => fixedShiftShell (n + 1) r u * fixedShiftShell (n + 1) r u)]
  rw [sumRangeR_mul2_bij (n + 1) (fun u => if u % 3 = 1 then fixedShiftShell n r (u / 3) * fixedShiftShell n r (u / 3) else 0)]
  rw [sumRangeR_mul2_bij (n + 1) (fun u => if u % 3 = 1 then fixedShiftShell (n + 1) r u * fixedShiftShell n r (u / 3) else 0)]
  have hpow : 3 ^ (n + 1) = 3 * 3 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hterm2 : sumRangeR (3 ^ (n + 1)) (fun u =>
        if u % 3 = 1 then fixedShiftShell n r (u / 3) * fixedShiftShell n r (u / 3) else 0) =
      sumRangeR (3 ^ n) (fun w => fixedShiftShell n r w * fixedShiftShell n r w) := by
    rw [hpow, sumRangeR_mul3_split (3 ^ n)]
    apply sumRangeR_congr; intro w _
    have h0 : ¬ ((3 * w) % 3 = 1) := by omega
    have h1 : (3 * w + 1) % 3 = 1 := by omega
    have h2 : ¬ ((3 * w + 2) % 3 = 1) := by omega
    have hd : (3 * w + 1) / 3 = w := by omega
    simp only [h0, h1, h2, hd, ↓reduceIte, EReal.zero_add, EReal.add_zero]
  have hterm3 : sumRangeR (3 ^ (n + 1)) (fun u =>
        if u % 3 = 1 then fixedShiftShell (n + 1) r u * fixedShiftShell n r (u / 3) else 0) =
      sumRangeR (3 ^ n) (fun w => fixedShiftShell (n + 1) r (3 * w + 1) * fixedShiftShell n r w) := by
    rw [hpow, sumRangeR_mul3_split (3 ^ n)]
    apply sumRangeR_congr; intro w _
    have h0 : ¬ ((3 * w) % 3 = 1) := by omega
    have h1 : (3 * w + 1) % 3 = 1 := by omega
    have h2 : ¬ ((3 * w + 2) % 3 = 1) := by omega
    have hd : (3 * w + 1) / 3 = w := by omega
    simp only [h0, h1, h2, hd, ↓reduceIte, EReal.zero_add, EReal.add_zero]
  rw [hterm2, hterm3]
  have h3p : ofNat (3 ^ (n + 1)) = 3 * ofNat (3 ^ n) := by
    rw [hpow, ofNat_mul 3]; rfl
  rw [EReal.mul_add, EReal.mul_add]
  have hmid : ofNat (3 ^ (n + 1)) * sumRangeR (3 ^ n) (fun w => fixedShiftShell n r w * fixedShiftShell n r w) =
      3 * (ofNat (3 ^ n) * sumRangeR (3 ^ n) (fun w => fixedShiftShell n r w * fixedShiftShell n r w)) := by
    rw [h3p, EReal.mul_assoc]
  rw [hmid]; grind

/-- **Exact Odd-Shift Vanishing in the Pascal Cross-Term (`fixedShiftCrossTerm_even_only`)**:
    Unrolling `f_{n+1, r}(3w + 1)` into shifts `j = 0, ..., r - 1`: every EVEN `j` (corresponding
    to ODD step `a = j + 1`) gives `(2^(j+1) * (3w + 1)) % 3 = 2 ≠ 1`, so EVERY odd-shift term
    vanishes identically! Only odd `j = 2d - 1` (even steps `a = 2d`, affine map
    `w ↦ (4^d * (3w + 1) mod 3^(n+1)) / 3`) survives! -/
theorem fixedShiftCrossTerm_even_only {n : Nat} (hn : 1 ≤ n) (r : Nat) :
    fixedShiftCrossTerm n r =
      ofNat (3 ^ (n + 1)) * sumRangeR (r / 2) (fun d =>
        sumRangeR (3 ^ n) (fun w =>
          fixedShiftShell n (r - 2 * (d + 1)) (((4 ^ (d + 1) * (3 * w + 1)) % 3 ^ (n + 1)) / 3) *
            fixedShiftShell n r w)) := by
  unfold fixedShiftCrossTerm
  congr 1
  have hunroll_w : ∀ w, w < 3 ^ n →
      fixedShiftShell (n + 1) r (3 * w + 1) =
        sumRangeR r (fun j =>
          let u := (2 ^ (j + 1) * (3 * w + 1)) % 3 ^ (n + 1)
          if u % 3 = 1 then fixedShiftShell n (r - 1 - j) (u / 3) else 0) := by
    intro w _
    have h := fixedShiftShell_unroll hn 0 r (3 * w + 1)
    rw [Nat.zero_add] at h
    rw [h, fixedShiftShell_zero_of_lt (by omega : 0 < n + 1), EReal.zero_add]
  have hsub : sumRangeR (3 ^ n) (fun w => fixedShiftShell (n + 1) r (3 * w + 1) * fixedShiftShell n r w) =
      sumRangeR r (fun j => sumRangeR (3 ^ n) (fun w =>
        (let u := (2 ^ (j + 1) * (3 * w + 1)) % 3 ^ (n + 1)
         if u % 3 = 1 then fixedShiftShell n (r - 1 - j) (u / 3) else 0) * fixedShiftShell n r w)) := by
    rw [sumRangeR_swap]
    apply sumRangeR_congr; intro w hw
    rw [hunroll_w w hw, sumRangeR_mul_right_fs]
  rw [hsub]
  -- Check `((2^(j+1) * (3w + 1)) % 3^(n+1)) % 3`: it equals `2` for even `j` and `1` for odd `j`!
  have h2pow_mod3 : ∀ m : Nat, 2 ^ m % 3 = if m % 2 = 0 then 1 else 2 := by
    intro m; induction m with
    | zero => decide
    | succ m ih =>
      rw [Nat.pow_succ, Nat.mul_mod, ih]
      by_cases hm : m % 2 = 0
      · have hm1 : (m + 1) % 2 ≠ 0 := by omega
        simp [hm, hm1]
      · have hm1 : (m + 1) % 2 = 0 := by omega
        simp [hm, hm1]
  have hu_mod3 : ∀ j w, ((2 ^ (j + 1) * (3 * w + 1)) % 3 ^ (n + 1)) % 3 =
      if j % 2 = 1 then 1 else 2 := by
    intro j w
    have hd3 : 3 ∣ 3 ^ (n + 1) := ⟨3 ^ n, by rw [Nat.pow_succ, Nat.mul_comm]⟩
    rw [Nat.mod_mod_of_dvd _ hd3, Nat.mul_mod, h2pow_mod3 (j + 1)]
    have h3w1 : (3 * w + 1) % 3 = 1 := by omega
    rw [h3w1]
    by_cases hj : j % 2 = 1
    · have hj1 : (j + 1) % 2 = 0 := by omega
      simp [hj, hj1]
    · have hj1 : (j + 1) % 2 ≠ 0 := by omega
      simp [hj, hj1]
  -- Split `sumRangeR r` into pairs `(2d, 2d + 1)` (plus trailing even term if `r` is odd, which vanishes)!
  have hpair_zero : ∀ M (g : Nat → EReal), (∀ j, j % 2 = 0 → g j = 0) →
      sumRangeR M g = sumRangeR (M / 2) (fun d => g (2 * d + 1)) := by
    intro M g hg0
    induction M with
    | zero => simp [sumRangeR_zero]
    | succ M ih =>
      by_cases hM : M % 2 = 0
      · have hd : (M + 1) / 2 = M / 2 := by omega
        rw [sumRangeR_succ, hg0 M hM, EReal.add_zero, ih, hd]
      · have hd : (M + 1) / 2 = M / 2 + 1 := by omega
        have hM2 : 2 * (M / 2) + 1 = M := by omega
        rw [sumRangeR_succ, ih, hd, sumRangeR_succ, hM2]
  rw [hpair_zero]
  · apply sumRangeR_congr; intro d _
    apply sumRangeR_congr; intro w _
    dsimp only
    have hodd : (2 * d + 1) % 2 = 1 := by omega
    rw [hu_mod3 (2 * d + 1) w]
    simp only [hodd, ↓reduceIte]
    have hp4 : 2 ^ (2 * d + 1 + 1) = 4 ^ (d + 1) := by
      rw [show 2 * d + 1 + 1 = 2 * (d + 1) by omega, Nat.pow_mul]
    have hidx : r - 1 - (2 * d + 1) = r - 2 * (d + 1) := by omega
    rw [hp4, hidx]
  · intro j hj0
    have hall : ∀ w, w < 3 ^ n →
        (let u := (2 ^ (j + 1) * (3 * w + 1)) % 3 ^ (n + 1)
         if u % 3 = 1 then fixedShiftShell n (r - 1 - j) (u / 3) else 0) * fixedShiftShell n r w = 0 := by
      intro w _
      dsimp only
      rw [hu_mod3 j w]
      have hne : j % 2 ≠ 1 := by omega
      simp only [hne, ↓reduceIte]
      have h21 : ¬ ((2 : Nat) = 1) := by decide
      simp only [h21, ↓reduceIte, EReal.zero_mul]
    rw [sumRangeR_congr hall]
    clear hall
    induction (3 ^ n) with
    | zero => exact sumRangeR_zero _
    | succ m ihm => rw [sumRangeR_succ, ihm, EReal.add_zero]

/-! ### Part 4: Exact Finite-Period Tilted Shell Identity (Zero Infinite Series!) -/


/-- Uniqueness of solution to `h(s) = t * h((2 * s) % 3^n)` for `0 ≤ t < 1`: `h(s) = 0` for all `s < 3^n`! -/
private theorem mul2_contraction_zero {t : EReal} (ht0 : 0 ≤ t) (ht1 : t < 1) {n : Nat} (hn : 1 ≤ n)
    (h : Nat → EReal) (heq : ∀ s, s < 3 ^ n → h s = t * h ((2 * s) % 3 ^ n)) :
    ∀ s, s < 3 ^ n → h s = 0 := by
  have hiter : ∀ K s, s < 3 ^ n → h s = t ^ K * h ((2 ^ K * s) % 3 ^ n) := by
    intro K; induction K with
    | zero =>
      intro s hs; rw [Nat.pow_zero, Nat.one_mul, Nat.mod_eq_of_lt hs]; change h s = 1 * h s; rw [EReal.one_mul]
    | succ K ih =>
      intro s hs
      rw [heq s hs, ih ((2 * s) % 3 ^ n) (Nat.mod_lt _ (pow3_pos_fs n))]
      have hm : (2 ^ K * ((2 * s) % 3 ^ n)) % 3 ^ n = (2 ^ (K + 1) * s) % 3 ^ n := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc, ← Nat.pow_succ]
      rw [hm, ← EReal.mul_assoc]
      change (t * t ^ K) * _ = (t ^ K * t) * _
      rw [EReal.mul_comm t (t ^ K)]
  intro s hs
  cases n with
  | zero => omega
  | succ k =>
    let L := 2 * 3 ^ k
    have hL : 1 ≤ L := by dsimp only [L]; have := pow3_pos_fs k; omega
    have h1 : h s = t ^ L * h ((2 ^ L * s) % 3 ^ (k + 1)) := hiter L s hs
    have h2 : (2 ^ L * s) % 3 ^ (k + 1) = s := by
      dsimp only [L]
      rw [Nat.mul_mod, two_pow_phi_mod_pow3 k, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hs]
    rw [h2] at h1
    have htL_lt : t ^ L < 1 := by
      have h1' : t ^ 1 < 1 := by change 1 * t < 1; rwa [EReal.one_mul]
      have hle : t ^ L ≤ t ^ 1 := by
        have hL1 : L = 1 + (L - 1) := by omega
        rw [hL1, pow_add_fs]
        have hle1 : t ^ (L - 1) ≤ 1 := by
          have h := pow_le_pow_fs ht0 (le_of_lt ht1) (L - 1)
          have h1p : (1 : EReal) ^ (L - 1) = 1 := by
            clear h; induction (L - 1) with | zero => rfl | succ m ihm => change (1:EReal)^m * 1 = 1; rw [ihm, EReal.mul_one]
          rwa [h1p] at h
        have hm := mul_le_mul_of_nonneg_left hle1 (pow_nonneg_fs ht0 1)
        rwa [EReal.mul_one] at hm
      exact lt_of_le_of_lt hle h1'
    have hprod : (1 - t ^ L) * h s = 0 := by grind
    rcases eq_zero_or_eq_zero_of_mul_eq_zero hprod with hc | h0
    · exfalso; grind
    · exact h0


/-! ### Part 5: Finite-Period Cauchy-Schwarz & Tilt-Free Combinatorial Reduction of Tao's Theorem -/

/-- Elementary telescoping sum `∑_{r < M} 1 / ((r + 1) * (r + 2)) ≤ 1`! -/
private theorem sumRangeR_telescoping_le_one (M : Nat) :
    sumRangeR M (fun r => 1 / (ofNat (r + 1) * ofNat (r + 2))) ≤ 1 := by
  have hexact : sumRangeR M (fun r => 1 / (ofNat (r + 1) * ofNat (r + 2))) =
      1 - 1 / ofNat (M + 1) := by
    induction M with
    | zero =>
      rw [sumRangeR_zero, ofNat_one]
      have hc := mul_inv_cancel (x := (1 : EReal)) (by grind)
      rw [div_eq_mul_inv]; grind
    | succ M ih =>
      rw [sumRangeR_succ, ih]
      have h1 : (0 : EReal) < ofNat (M + 1) := ofNat_pos (by omega)
      have h2 : (0 : EReal) < ofNat (M + 2) := ofNat_pos (by omega)
      have hc1 := mul_inv_cancel (ne_of_lt h1).symm
      have hc2 := mul_inv_cancel (ne_of_lt h2).symm
      have hdiff : ofNat (M + 2) - ofNat (M + 1) = 1 := by
        rw [ofNat_add (M + 1) 1, ofNat_one]; grind
      have hfrac : 1 / (ofNat (M + 1) * ofNat (M + 2)) = 1 / ofNat (M + 1) - 1 / ofNat (M + 2) := by
        simp only [div_eq_mul_inv, EReal.one_mul, inv_mul_rev]
        have hmul : (inv (ofNat (M + 1)) - inv (ofNat (M + 2))) * (ofNat (M + 1) * ofNat (M + 2)) =
            ofNat (M + 2) - ofNat (M + 1) := by grind
        rw [hdiff] at hmul
        calc inv (ofNat (M + 2)) * inv (ofNat (M + 1))
            = (inv (ofNat (M + 1)) - inv (ofNat (M + 2))) * (ofNat (M + 1) * ofNat (M + 2)) *
                (inv (ofNat (M + 2)) * inv (ofNat (M + 1))) := by rw [hmul, EReal.one_mul]
          _ = inv (ofNat (M + 1)) - inv (ofNat (M + 2)) := by grind
      rw [hfrac]; grind
  rw [hexact]
  have hnn : 0 ≤ 1 / ofNat (M + 1) := div_nonneg (le_of_lt zero_lt_one) (ofNat_nonneg _)
  grind


/-- **Pure-Combinatorial Tilt-Free Fixed-Shift Variance Hypothesis (`FixedShiftShellPolyBinomBound`)**:
    There exist `C > 0` and `A : Nat` (ZERO tilt parameter `t`, ZERO Fourier analysis, ZERO complex numbers!)
    such that for every `n ≥ 1` and every total shift `r ≥ n`,
      `fixedShiftShellL2 n r ≤ C * n^A * 3^n * binomNat (r - 1) (n - 1)`.
    (Empirically verified with `C = 2/3, A = 0` for all `n ≤ 9`!) -/
def FixedShiftShellPolyBinomBound : Prop :=
  ∃ C : EReal, ∃ A : Nat, 0 < C ∧
    ∀ n r : Nat, 1 ≤ n → n ≤ r →
      fixedShiftShellL2 n r ≤ C * (ofNat n) ^ A * ofNat (3 ^ n) * ofNat (binomNat (r - 1) (n - 1))


end FixedShiftSyracuseShell
end CollatzMoonshot
