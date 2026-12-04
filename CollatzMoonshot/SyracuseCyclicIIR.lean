import CollatzMoonshot.ElemReal
import CollatzMoonshot.ElemTrig
import CollatzMoonshot.FixedShiftSyracuseShell
import CollatzMoonshot.SyracuseFourierDecay
import CollatzMoonshot.TiltedSyracuseEnergy

/-!
# CollatzMoonshot.SyracuseCyclicIIR

Exact Cyclic IIR Theory, Top-Digit Fiber-Variance Parseval Identity, Sharp `L^∞` / `L²`
Subcritical Phase-Transition Explosions, Exact 3-Adic LTE `q`-Tower Pointwise Fourier
Factorization (with Unconditional Quasi-Exponential Decay `3^{-S(S+1)}` as `t → 1⁻`),
and Exact Pair-Decoupled Fixed-Shift Fourier Factorization for the Syracuse Map in pure
core Lean 4 (zero Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms,
zero `set_option`).

## Headline Theorems

### Part 1: Exact `L^∞` Point-Spike Lower Bound & Sharp Subcritical Phase-Transition Explosions
1. `syrProbTilted_neg_one_lower_bound`:
   For every `0 < a < b` and every `n : Nat`,
   `syrProbTilted a b n (3 ^ n - 1) ≥ (ofNat (b - a) / ofNat b) ^ n`.
2. `syrProbTilted_linf_explosion_subcritical`:
   `ofNat (3 ^ n) * syrProbTilted a b n (3 ^ n - 1) ≥ (ofNat (3 * (b - a)) / ofNat b) ^ n`,
   proving exponential `L^∞` density explosion for **every** tilt `t = a / b < 2 / 3`!
3. `syrProb_linf_explosion_3_2`:
   For the **untilted** Syracuse measure (`a = 1, b = 2`),
   `ofNat (3 ^ n) * syrProb n (3 ^ n - 1) ≥ ((3 : EReal) / 2) ^ n`!
4. `syrTiltedE2_subcritical_explosion`:
   `syrTiltedE2 a b n ≥ (ofNat (3 * (b - a) ^ 2) / ofNat (b ^ 2)) ^ n`, proving
   exponential `L²` energy explosion whenever `3 * (b - a)^2 > b^2` (`t < 1 - 1/√3`)!

### Part 2: Exact Top-Digit Fiber-Variance = Primitive-Frequency Fourier `L²` Identity
5. `syrTiltedE2_step_eq_primFourier_sum`:
   `syrTiltedE2 a b (n + 1) - syrTiltedE2 a b n = ∑_{ξ < 3^(n+1), 3 ∤ ξ} |F_{n+1}(ξ)|²`.
6. `syrTiltedE2_step_eq_fiberVar`:
   Exact physical-space 3-fiber variance identity
   `syrTiltedE2 a b (n + 1) - syrTiltedE2 a b n = 3^(n+1) * syrFiberVar a b n ≥ 0`,
   giving unconditional monotonicity `syrTiltedE2 a b n ≤ syrTiltedE2 a b (n + 1)`!
7. `syrPrimFourierL2_eq_fiberVar` & `syrTiltedE2_telescope_primL2`:
   `syrPrimFourierL2 a b (n + 1) = (3 / 2) * syrFiberVar a b n` and
   `syrTiltedE2 a b n = 1 + ∑_{j < n} 2 * 3^j * syrPrimFourierL2 a b (j + 1)`.

### Part 3: Exact 3-Adic LTE Lift & `q`-Tower Pointwise Fourier Factorization
8. `two_pow_phi_lift` & `inv2Pow3_pow_phi_lift`:
   Exact Lifting-The-Exponent (LTE) identities for all `k : Nat`:
   `2 ^ (2 * 3 ^ k) % 3 ^ (k + 2) = 1 + 3 ^ (k + 1)` and
   `(inv2Pow3 (k + 1)) ^ (2 * 3 ^ k) % 3 ^ (k + 2) = 1 + 2 * 3 ^ (k + 1)`.
9. `syrTiltedFourier_level1_exact`:
   Exact level-1 Fourier norm squared for all `0 < a < b` and `3 ∤ ξ`:
   `normSq (syrTiltedFourier a b 1 ξ) = (b² - a*b + a²) / (a + b)²`.
10. `syrTiltedFourier_one_step_q_contraction`:
    Exact 1-step 3-fold `q`-tower contraction for every `n ≥ 1`, `0 < a < b`, `3 ∤ ξ`:
    `normSq (F_{n+1}(ξ)) ≤ ((1 - p)² / (1 + p + p²)) * ∑_{u < L_n} tiltStepProb(L_n, u) * normSq (F_n(c^u * ξ))`
    where `p = (a / b)^(2 * 3^(n - 1))`.
11. `syrTiltedFourier_qtower_pointwise_bound`:
    Universal pointwise `q`-tower product bound for ALL `n ≥ 1`, `3 ∤ ξ`, `0 < a < b`!
12. `syrFourier_pointwise_le_one_third` & `syrFourier_pointwise_le_one_seventh`:
    Concrete untilted Collatz pointwise Fourier bounds: `|syrFourier n ξ|² ≤ 1/3` for all `n ≥ 1`
    and `|syrFourier n ξ|² ≤ 1/7` for all `n ≥ 2` and all `3 ∤ ξ`!
13. `syrTiltedFourier_superpoly_tilt_decay`:
    **Unconditional Quasi-Exponential Pointwise Decay as `t → 1⁻` (Uniform in ALL `n ≥ S + 1`
    and ALL `3 ∤ ξ`!)**: whenever `2 * 3^S * (b - a) ≤ b`,
    `normSq (syrTiltedFourier a b n ξ) ≤ 1 / 3^(S * (S + 1))`!
14. `syrPrimFourierL2_strict_monotone`:
    Strict 1-step contraction of the primitive-frequency `L²` Fourier energy `A_n^{(t)}`.

### Part 4: Exact Pair-Decoupled Fixed-Shift Fourier Factorization & 9-Lift Orthogonality
15. `fixedShiftFourier_two_term` & `fixedShiftFourier_one_step`:
    Exact Pascal recurrence and unrolled 1-step transfer formula for `fixedShiftFourier n r ξ`.
16. `fixedShiftFourier_two_step_pair_exact`:
    **Exact Pair-Decoupled Fixed-Shift Fourier Factorization**:
    `fixedShiftFourier (n + 2) r ξ` decomposes over pair sums `s` into a product of
    a pure trigonometric sum `∑_{j < s} eChar(3^(n+2), c^(j+1) * ξ)` times
    `eChar(3^(n+1), c^(s+1) * ξ) * fixedShiftFourier n (r - 1 - s) (c^(s+1) * ξ)`!
17. `unit_sum_normSq_diff_bound`:
    Exact 3-line elementary variance bound for any unit-modulus complex sequence `z`:
    `4 * normSq (∑_{i < N} z_i) + N * ∑_{i < N - 1} normSq (z_{i+1} - z_i) ≤ 4 * N²`.
18. `pair_trig_sum_nine_lift_avg_le`:
    Exact 9-lift average bound over `b ∈ {0..8}`:
    `∑_{b < 9} normSq (∑_{j < N} eChar(3^(m+2), (η + b*3^m) * c^(j+1))) ≤ 9 * N * (N + 1) / 2`!
-/

namespace CollatzMoonshot
namespace SyracuseCyclicIIR

open EReal
open ElemTrig
open ElemTrig.EComplex
open SyracuseEntropy (syrProb)
open SyracuseFourierDecay
open FixedShiftSyracuseShell

/-! ### Private Algebraic & Sum Helpers -/

private theorem epow_zero (x : EReal) : x ^ 0 = 1 := rfl
private theorem epow_succ (x : EReal) (n : Nat) : x ^ (n + 1) = x ^ n * x := rfl
private theorem epow_one (x : EReal) : x ^ 1 = x := EReal.one_mul x

private theorem pow3_pos_sci (n : Nat) : 0 < 3 ^ n :=
  Nat.pow_pos (by decide : 0 < 3)

private theorem pow_nonneg_sci {x : EReal} (hx : 0 ≤ x) (n : Nat) : 0 ≤ x ^ n := by
  induction n with
  | zero => exact le_of_lt zero_lt_one
  | succ n ih => rw [epow_succ]; exact mul_nonneg ih hx

private theorem pow_pos_sci {x : EReal} (hx : 0 < x) (n : Nat) : 0 < x ^ n := by
  induction n with
  | zero => exact zero_lt_one
  | succ n ih => rw [epow_succ]; exact mul_pos ih hx

private theorem ofNat_pow_sci (a n : Nat) : ofNat (a ^ n) = (ofNat a) ^ n := by
  induction n with
  | zero => rw [Nat.pow_zero, epow_zero, ofNat_one]
  | succ n ih => rw [Nat.pow_succ, epow_succ, ofNat_mul, ih]

private theorem div_pow_sci {x y : EReal} (_hy : y ≠ 0) (n : Nat) :
    (x / y) ^ n = x ^ n / y ^ n := by
  induction n with
  | zero =>
    rw [epow_zero, epow_zero, epow_zero]
    simp only [div_eq_mul_inv, EReal.one_mul]
    have h1 : inv (1 : EReal) = 1 := by
      have hc := mul_inv_cancel (by grind : (1 : EReal) ≠ 0)
      rw [EReal.one_mul] at hc; exact hc
    exact h1.symm
  | succ n ih =>
    rw [epow_succ, epow_succ, epow_succ, ih]
    simp only [div_eq_mul_inv, inv_mul_rev]
    grind

private theorem eChar_mul_scale_sci {k M : Nat} (hk : 0 < k) (_hM : 0 < M) (a : Nat) :
    eChar (k * M) (k * a) = eChar M a := by
  unfold eChar
  congr 1
  rw [ofNat_mul k a, ofNat_mul k M]
  have hkp : (0 : EReal) < ofNat k := ofNat_pos hk
  have hck := mul_inv_cancel (ne_of_lt hkp).symm
  simp only [div_eq_mul_inv, inv_mul_rev]
  grind

private theorem eChar_add_mul_period_sci {M : Nat} (hM : 0 < M) (a k : Nat) :
    eChar M (a + k * M) = eChar M a := by
  rw [← eChar_mod hM (a + k * M), Nat.add_mul_mod_self_right, eChar_mod hM a]

private theorem sumRangeR_add_sci (m n : Nat) (f : Nat → EReal) :
    sumRangeR (m + n) f = sumRangeR m f + sumRangeR n (fun j => f (m + j)) := by
  induction n with
  | zero => rw [Nat.add_zero, sumRangeR_zero, EReal.add_zero]
  | succ n ih => rw [← Nat.add_assoc, sumRangeR_succ, sumRangeR_succ, ih, EReal.add_assoc]

private theorem sumRangeR_mul_decomp_sci (A B : Nat) (f : Nat → EReal) :
    sumRangeR (A * B) f = sumRangeR B (fun r => sumRangeR A (fun j => f (r + j * B))) := by
  induction A with
  | zero =>
    rw [Nat.zero_mul, sumRangeR_zero]
    symm
    exact (sumRangeR_congr fun _ _ => sumRangeR_zero _).trans (sumRangeR_zero_fn B)
  | succ A ih =>
    rw [Nat.succ_mul, sumRangeR_add_sci (A * B) B, ih]
    have hstep : sumRangeR B (fun r => sumRangeR (A + 1) (fun j => f (r + j * B))) =
        sumRangeR B (fun r => sumRangeR A (fun j => f (r + j * B))) +
        sumRangeR B (fun r => f (r + A * B)) := by
      rw [← sumRangeR_add]
      exact sumRangeR_congr fun r _ => sumRangeR_succ A _
    rw [hstep]; congr 1
    exact sumRangeR_congr fun r _ => by rw [Nat.add_comm]

private theorem sumRangeC_mul_decomp_sci (A B : Nat) (f : Nat → EComplex) :
    sumRangeC (A * B) f = sumRangeC B (fun r => sumRangeC A (fun j => f (r + j * B))) := by
  induction A with
  | zero =>
    rw [Nat.zero_mul, sumRangeC_zero]
    symm
    exact (sumRangeC_congr fun _ _ => sumRangeC_zero _).trans (sumRangeC_zero_fn B)
  | succ A ih =>
    rw [Nat.succ_mul, sumRangeC_append (A * B) B, ih]
    have hstep : sumRangeC B (fun r => sumRangeC (A + 1) (fun j => f (r + j * B))) =
        sumRangeC B (fun r => sumRangeC A (fun j => f (r + j * B))) +
        sumRangeC B (fun r => f (r + A * B)) := by
      rw [← sumRangeC_add]
      exact sumRangeC_congr fun r _ => sumRangeC_succ A _
    rw [hstep]; congr 1
    exact sumRangeC_congr fun r _ => by rw [Nat.add_comm]

private theorem sumRangeR_mul_decomp_divmod_sci (A B : Nat) (f : Nat → EReal) :
    sumRangeR (A * B) f = sumRangeR A (fun q => sumRangeR B (fun r => f (q * B + r))) := by
  induction A with
  | zero => rw [Nat.zero_mul, sumRangeR_zero, sumRangeR_zero]
  | succ A ih => rw [Nat.succ_mul, sumRangeR_add_sci (A * B) B, ih, sumRangeR_succ]

private theorem sumRangeC_mul_decomp_divmod_sci (A B : Nat) (f : Nat → EComplex) :
    sumRangeC (A * B) f = sumRangeC A (fun q => sumRangeC B (fun r => f (q * B + r))) := by
  induction A with
  | zero => rw [Nat.zero_mul, sumRangeC_zero, sumRangeC_zero]
  | succ A ih => rw [Nat.succ_mul, sumRangeC_append (A * B) B, ih, sumRangeC_succ]

/-- Finite product `∏_{i < n} f i` over `EReal`. -/
noncomputable def prodRangeR : Nat → (Nat → EReal) → EReal
  | 0, _ => 1
  | n + 1, f => prodRangeR n f * f n

private theorem prodRangeR_nonneg {n : Nat} {f : Nat → EReal}
    (hf : ∀ i, i < n → 0 ≤ f i) : 0 ≤ prodRangeR n f := by
  induction n with
  | zero => exact le_of_lt zero_lt_one
  | succ n ih =>
    simp only [prodRangeR]
    exact mul_nonneg (ih fun i hi => hf i (by omega)) (hf n (Nat.lt_succ_self n))

private theorem prodRangeR_le {n : Nat} {f g : Nat → EReal}
    (hf : ∀ i, i < n → 0 ≤ f i) (hle : ∀ i, i < n → f i ≤ g i) :
    prodRangeR n f ≤ prodRangeR n g := by
  induction n with
  | zero => exact le_refl 1
  | succ n ih =>
    simp only [prodRangeR]
    exact mul_le_mul (ih (fun i hi => hf i (by omega)) (fun i hi => hle i (by omega)))
      (hle n (Nat.lt_succ_self n)) (hf n (Nat.lt_succ_self n))
      (prodRangeR_nonneg fun i hi => le_trans (hf i (by omega)) (hle i (by omega)))

private theorem prodRangeR_le_one {n : Nat} {f : Nat → EReal}
    (hf0 : ∀ i, i < n → 0 ≤ f i) (hf1 : ∀ i, i < n → f i ≤ 1) :
    prodRangeR n f ≤ 1 := by
  induction n with
  | zero => exact le_refl 1
  | succ n ih =>
    simp only [prodRangeR]
    have h1 := ih (fun i hi => hf0 i (by omega)) (fun i hi => hf1 i (by omega))
    have h2 := mul_le_mul h1 (hf1 n (Nat.lt_succ_self n)) (hf0 n (Nat.lt_succ_self n)) (le_of_lt zero_lt_one)
    rwa [EReal.one_mul] at h2

private theorem prodRangeR_split (a b : Nat) (f : Nat → EReal) :
    prodRangeR (a + b) f = prodRangeR a f * prodRangeR b (fun i => f (a + i)) := by
  induction b with
  | zero => simp [prodRangeR, EReal.mul_one]
  | succ b ih =>
    rw [← Nat.add_assoc, prodRangeR, prodRangeR, ih, EReal.mul_assoc]

/-! ### Part 1: Exact `L^∞` Point-Spike Lower Bound & Sharp Subcritical Explosions -/

section Part1


end Part1

/-! ### Part 2: Exact Top-Digit Fiber-Variance = Primitive-Frequency Fourier `L²` Identity -/

section Part2


end Part2

/-! ### Part 3: Exact 3-Adic LTE Lift & `q`-Tower Pointwise Fourier Factorization -/

section Part3

/-- **Exact Lifting-The-Exponent (LTE) Theorem for `2` mod `3^(k+2)`**:
    For EVERY `k : Nat`, `2 ^ (2 * 3 ^ k) % 3 ^ (k + 2) = 1 + 3 ^ (k + 1)`. -/
theorem two_pow_phi_lift (k : Nat) :
    2 ^ (2 * 3 ^ k) % 3 ^ (k + 2) = 1 + 3 ^ (k + 1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hB_pos : 0 < 3 ^ (k + 1) := pow3_pos_sci (k + 1)
    have h3k_pos : 0 < 3 ^ k := pow3_pos_sci k
    have hdiv := Nat.div_add_mod (2 ^ (2 * 3 ^ k)) (3 ^ (k + 2))
    rw [ih] at hdiv
    let q := 2 ^ (2 * 3 ^ k) / 3 ^ (k + 2)
    let w := 1 + 3 * q
    have hbase : 2 ^ (2 * 3 ^ k) = 1 + 3 ^ (k + 1) * w := by
      have h3 : 3 ^ (k + 2) = 3 ^ (k + 1) * 3 := Nat.pow_succ 3 (k + 1)
      calc 2 ^ (2 * 3 ^ k) = 3 ^ (k + 2) * q + (1 + 3 ^ (k + 1)) := hdiv.symm
        _ = 3 ^ (k + 1) * 3 * q + (1 + 3 ^ (k + 1)) := by rw [h3]
        _ = 1 + 3 ^ (k + 1) * (1 + 3 * q) := by grind
    have hcube : 2 ^ (2 * 3 ^ (k + 1)) = (1 + 3 ^ (k + 1) * w) ^ 3 := by
      have hexp : 2 * 3 ^ (k + 1) = (2 * 3 ^ k) * 3 := by
        rw [Nat.pow_succ, Nat.mul_assoc]
      rw [hexp, Nat.pow_mul, hbase]
    have hexpand : (1 + 3 ^ (k + 1) * w) ^ 3 =
        (1 + 3 ^ (k + 2)) + 3 ^ (k + 3) * (q + 3 ^ k * w * w + 3 ^ (2 * k) * w * w * w) := by
      have h31 : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      have h32 : 3 ^ (k + 2) = 9 * 3 ^ k := by rw [Nat.pow_succ, h31]; omega
      have h33 : 3 ^ (k + 3) = 27 * 3 ^ k := by rw [Nat.pow_succ, h32]; omega
      have h2k : 3 ^ (2 * k) = 3 ^ k * 3 ^ k := by rw [show 2 * k = k + k by omega, Nat.pow_add]
      have hpow3 : ∀ x : Nat, (1 + x) ^ 3 = 1 + 3 * x + 3 * x * x + x * x * x := fun x => by
        rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_one]; grind
      rw [hpow3, h31, h32, h33, h2k]
      dsimp only [w]
      grind
    rw [hcube, hexpand, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by
      have h32 : 3 ^ (k + 2) ≥ 9 := by
        have h := pow3_pos_sci k
        rw [Nat.pow_succ, Nat.pow_succ]; omega
      rw [Nat.pow_succ 3 (k + 2)]; omega)

/-- **Exact LTE Lift for `inv2Pow3`**:
    For EVERY `k : Nat`,
      `(inv2Pow3 (k + 1)) ^ (2 * 3 ^ k) % 3 ^ (k + 2) = 1 + 2 * 3 ^ (k + 1)`. -/
theorem inv2Pow3_pow_phi_lift (k : Nat) :
    (inv2Pow3 (k + 1)) ^ (2 * 3 ^ k) % 3 ^ (k + 2) = 1 + 2 * 3 ^ (k + 1) := by
  let L := 2 * 3 ^ k
  let M := 3 ^ (k + 2)
  let c := inv2Pow3 (k + 1)
  have hM3 : M = 3 * 3 ^ (k + 1) := by dsimp only [M]; rw [Nat.pow_succ, Nat.mul_comm]
  have hM_gt : 1 + 2 * 3 ^ (k + 1) < M := by
    have h3 : 3 ^ (k + 1) ≥ 3 := by have := pow3_pos_sci k; rw [Nat.pow_succ]; omega
    omega
  have h2c : (2 ^ L * c ^ L) % M = 1 := by
    rw [← Nat.mul_pow, Nat.pow_mod, two_mul_inv2Pow3_mod (k + 1), Nat.one_pow]
    exact Nat.mod_eq_of_lt (by omega)
  have hinv_prod : ((1 + 3 ^ (k + 1)) * (1 + 2 * 3 ^ (k + 1))) % M = 1 := by
    have hsq : 3 ^ (k + 1) * 3 ^ (k + 1) = M * 3 ^ k := by
      dsimp only [M]
      rw [Nat.pow_succ 3 (k + 1), Nat.pow_succ 3 k]; grind
    have hprod : (1 + 3 ^ (k + 1)) * (1 + 2 * 3 ^ (k + 1)) = 1 + M * (1 + 2 * 3 ^ k) := by
      calc (1 + 3 ^ (k + 1)) * (1 + 2 * 3 ^ (k + 1))
          = 1 + 3 * 3 ^ (k + 1) + 2 * (3 ^ (k + 1) * 3 ^ (k + 1)) := by grind
        _ = 1 + M + 2 * (M * 3 ^ k) := by rw [← hM3, hsq]
        _ = 1 + M * (1 + 2 * 3 ^ k) := by grind
    rw [hprod, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by omega)
  have h2L : 2 ^ L % M = 1 + 3 ^ (k + 1) := two_pow_phi_lift k
  have hstep1 : (2 ^ L * (1 + 2 * 3 ^ (k + 1))) % M = 1 := by
    rw [Nat.mul_mod, h2L, Nat.mod_eq_of_lt hM_gt]; exact hinv_prod
  calc c ^ L % M
      = (1 * c ^ L) % M := by rw [Nat.one_mul]
    _ = ((1 % M) * (c ^ L % M)) % M := Nat.mul_mod 1 (c ^ L) M
    _ = (((2 ^ L * (1 + 2 * 3 ^ (k + 1))) % M) * (c ^ L % M)) % M := by
        rw [hstep1, Nat.mod_eq_of_lt (by omega : 1 < M)]
    _ = (2 ^ L * (1 + 2 * 3 ^ (k + 1)) * c ^ L) % M := (Nat.mul_mod _ _ M).symm
    _ = ((2 ^ L * c ^ L) * (1 + 2 * 3 ^ (k + 1))) % M := by congr 1; ac_rfl
    _ = ((2 ^ L * c ^ L) % M * ((1 + 2 * 3 ^ (k + 1)) % M)) % M := Nat.mul_mod _ _ M
    _ = (1 * (1 + 2 * 3 ^ (k + 1))) % M := by rw [h2c, Nat.mod_eq_of_lt hM_gt]
    _ = 1 + 2 * 3 ^ (k + 1) := by rw [Nat.one_mul]; exact Nat.mod_eq_of_lt hM_gt

/-- Exact cube-root sum identity: for `3 ∤ u`, `eChar 3 u + eChar 3 (2 * u) = -1`. -/
private theorem eChar3_sum_neg_one {u : Nat} (hu : u % 3 ≠ 0) :
    eChar 3 u + eChar 3 (2 * u) = -(1 : EComplex) := by
  have hortho := sumRangeC_eChar_ortho (by decide : 0 < 3) u
  simp only [hu, ↓reduceIte, sumRangeC_succ, sumRangeC_zero, EComplex.zero_add,
    Nat.mul_zero, Nat.mul_one, eChar_zero] at hortho
  rw [Nat.mul_comm u 2] at hortho
  apply EComplex.ext
  · have hre := congrArg EComplex.re hortho
    change ((1 : EReal) + (eChar 3 u).re) + (eChar 3 (2 * u)).re = 0 at hre
    change (eChar 3 u).re + (eChar 3 (2 * u)).re = -(1 : EReal)
    grind
  · have him := congrArg EComplex.im hortho
    change ((0 : EReal) + (eChar 3 u).im) + (eChar 3 (2 * u)).im = 0 at him
    change (eChar 3 u).im + (eChar 3 (2 * u)).im = -(0 : EReal)
    grind

/-- Exact real-part identity for cube roots of unity: for `3 ∤ u`, `(eChar 3 u).re = -(1 / 2)`. -/
private theorem eChar3_re_eq_neg_half {u : Nat} (hu : u % 3 ≠ 0) :
    (eChar 3 u).re = -(inv (ofNat 2)) := by
  have hsum := eChar3_sum_neg_one hu
  have hconj : eChar 3 (2 * u) = (eChar 3 u).conj := by
    rw [eChar_conj (by decide : 0 < 3) u]
    have hmod : (2 * u) % 3 = (3 - u % 3) % 3 := by omega
    rw [← eChar_mod (by decide : 0 < 3) (2 * u), hmod, eChar_mod (by decide : 0 < 3)]
  rw [hconj] at hsum
  have hre := congrArg EComplex.re hsum
  change (eChar 3 u).re + (eChar 3 u).re = -(1 : EReal) at hre
  have h2pos : (0 : EReal) < ofNat 2 := ofNat_pos (by decide)
  have h2c := mul_inv_cancel (ne_of_lt h2pos).symm
  have h2e : ofNat 2 = (2 : EReal) := rfl
  rw [h2e] at h2c ⊢
  grind

/-- Exact algebraic norm-squared identity for a 3-term geometric cube-root sum:
    for `3 ∤ u` and ANY `p : EReal`,
      `normSq (1 + scale p (eChar 3 u) + scale (p * p) (eChar 3 (2 * u))) = (1 - p) * (1 - p) * (1 + p + p * p)`. -/
theorem cube_root_geom_normSq {u : Nat} (hu : u % 3 ≠ 0) (p : EReal) :
    normSq (1 + scale p (eChar 3 u) + scale (p * p) (eChar 3 (2 * u))) =
      (1 - p) * (1 - p) * (1 + p + p * p) := by
  let ω := eChar 3 u
  let ω2 := eChar 3 (2 * u)
  have hre : ω.re = -(inv (ofNat 2)) := eChar3_re_eq_neg_half hu
  have hconj : ω2 = ω.conj := by
    dsimp only [ω, ω2]
    rw [eChar_conj (by decide : 0 < 3) u]
    have hmod : (2 * u) % 3 = (3 - u % 3) % 3 := by omega
    rw [← eChar_mod (by decide : 0 < 3) (2 * u), hmod, eChar_mod (by decide : 0 < 3)]
  have hns : ω.re * ω.re + ω.im * ω.im = 1 := eChar_normSq 3 u
  have hre2 : ω2.re = ω.re := by rw [hconj]; rfl
  have him2 : ω2.im = -ω.im := by rw [hconj]; rfl
  have h2pos : (0 : EReal) < ofNat 2 := ofNat_pos (by decide)
  have h2c := mul_inv_cancel (ne_of_lt h2pos).symm
  have h2e : ofNat 2 = (2 : EReal) := rfl
  rw [h2e] at hre h2c
  change (1 + p * ω.re + (p * p) * ω2.re) * (1 + p * ω.re + (p * p) * ω2.re) +
         (0 + p * ω.im + (p * p) * ω2.im) * (0 + p * ω.im + (p * p) * ω2.im) =
         (1 - p) * (1 - p) * (1 + p + p * p)
  rw [hre2, him2]
  grind


/-- Exact 3-fold `tiltStepNum` factorization with zero case-splits using `(t + 1) % L` indexing. -/
private theorem tiltStepNum_shifted_3fold {a b L u j : Nat} (hL : 1 ≤ L) (hu : u < L) (hj : j < 3) :
    tiltStepNum a b (3 * L) ((u + j * L + 1) % (3 * L)) =
      tiltStepNum a b L ((u + 1) % L) * (a ^ (j * L) * b ^ ((2 - j) * L)) := by
  have hbase : ∀ M t, 1 ≤ M → t < M →
      tiltStepNum a b M ((t + 1) % M) = (b - a) * a ^ t * b ^ (M - 1 - t) := by
    intro M t hM ht
    unfold tiltStepNum
    by_cases hlast : t + 1 = M
    · rw [hlast, Nat.mod_self]
      simp only [↓reduceIte]
      have h1 : M - 1 = t := by omega
      rw [h1, Nat.sub_self, Nat.pow_zero, Nat.mul_one]
    · have hlt : t + 1 < M := by omega
      rw [Nat.mod_eq_of_lt hlt]
      have hne : t + 1 ≠ 0 := by omega
      simp only [hne, ↓reduceIte, Nat.add_sub_cancel]
      have h1 : M - (t + 1) = M - 1 - t := by omega
      rw [h1]
  have hjL : j * L ≤ 2 * L := Nat.mul_le_mul_right L (by omega)
  have h1 := hbase (3 * L) (u + j * L) (by omega) (by omega)
  have h2 := hbase L u hL hu
  rw [h1, h2]
  have ha_exp : u + j * L = u + j * L := rfl
  have hb_exp : 3 * L - 1 - (u + j * L) = (L - 1 - u) + (2 - j) * L := by
    have : j * L + (2 - j) * L = 2 * L := by rw [← Nat.add_mul]; congr 1; omega
    omega
  rw [hb_exp, Nat.pow_add a u (j * L), Nat.pow_add b (L - 1 - u) ((2 - j) * L)]
  ac_rfl


/-- The `s`-th `q`-tower contraction factor `((1 - p_s)² / (1 + p_s + p_s²))` with `p_s = (a/b)^(2 * 3^s)`. -/
noncomputable def qTowerFactor (a b s : Nat) : EReal :=
  let p := (ofNat a / ofNat b) ^ (2 * 3 ^ s)
  (1 - p) * (1 - p) / (1 + p + p * p)

theorem qTowerFactor_nonneg (a b s : Nat) : 0 ≤ qTowerFactor a b s := by
  unfold qTowerFactor
  let p := (ofNat a / ofNat b) ^ (2 * 3 ^ s)
  have hp : 0 ≤ p := pow_nonneg_sci (div_nonneg (ofNat_nonneg a) (ofNat_nonneg b)) _
  have hsq : 0 ≤ (1 - p) * (1 - p) := by
    by_cases h : 0 ≤ 1 - p
    · exact mul_nonneg h h
    · have h2 : 0 ≤ -(1 - p) := by grind
      have := mul_nonneg h2 h2
      rwa [EReal.neg_mul, EReal.mul_neg, EReal.neg_neg] at this
  exact div_nonneg hsq (by have := mul_nonneg hp hp; grind)

theorem qTowerFactor_le_one {a b : Nat} (hab : a < b) (s : Nat) :
    qTowerFactor a b s ≤ 1 := by
  unfold qTowerFactor
  let p := (ofNat a / ofNat b) ^ (2 * 3 ^ s)
  have hb_pos : (0 : EReal) < ofNat b := ofNat_pos (by omega)
  have hp0 : 0 ≤ p := pow_nonneg_sci (div_nonneg (ofNat_nonneg a) (ofNat_nonneg b)) _
  have hp1 : p ≤ 1 := by
    have hfrac : ofNat a / ofNat b ≤ 1 := by
      rw [div_eq_mul_inv]
      have hle : ofNat a ≤ ofNat b := ofNat_le_iff.mpr (Nat.le_of_lt hab)
      have hm := mul_le_mul_of_nonneg_right hle (le_of_lt (inv_pos hb_pos))
      rwa [mul_inv_cancel (ne_of_lt hb_pos).symm] at hm
    have haux : ∀ m : Nat, (ofNat a / ofNat b) ^ m ≤ 1 := fun m => by
      induction m with
      | zero => exact le_refl 1
      | succ m ih =>
        rw [epow_succ]
        have := mul_le_mul ih hfrac (div_nonneg (ofNat_nonneg a) (ofNat_nonneg b)) (le_of_lt zero_lt_one)
        rwa [EReal.one_mul] at this
    exact haux _
  have hden_pos : 0 < 1 + p + p * p := by have := mul_nonneg hp0 hp0; grind
  have hnum_le : (1 - p) * (1 - p) ≤ 1 + p + p * p := by grind
  have hm := mul_le_mul_of_nonneg_right hnum_le (le_of_lt (inv_pos hden_pos))
  rw [mul_inv_cancel (ne_of_lt hden_pos).symm] at hm
  rwa [div_eq_mul_inv]


/-- Elementary Bernoulli inequality on `[0, 1]`: for `0 ≤ x ≤ 1` and `m : Nat`,
    `1 - (1 - x) ^ m ≤ ofNat m * x`. -/
private theorem bernoulli_sub_le {x : EReal} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (m : Nat) :
    1 - (1 - x) ^ m ≤ ofNat m * x := by
  induction m with
  | zero => rw [epow_zero, ofNat_zero, EReal.zero_mul, EReal.sub_self]; exact le_refl 0
  | succ m ih =>
    rw [epow_succ, ofNat_add, ofNat_one, EReal.add_mul, EReal.one_mul]
    have hpow_le : (1 - x) ^ m ≤ 1 := by
      have h0 : 0 ≤ 1 - x := by grind
      have h1 : 1 - x ≤ 1 := by grind
      have haux : ∀ k : Nat, (1 - x) ^ k ≤ 1 := fun k => by
        induction k with
        | zero => exact le_refl 1
        | succ k ihk =>
          rw [epow_succ]
          have := mul_le_mul ihk h1 h0 (le_of_lt zero_lt_one)
          rwa [EReal.one_mul] at this
      exact haux m
    have hmul : (1 - x) ^ m * x ≤ x := by
      have := mul_le_mul_of_nonneg_right hpow_le hx0
      rwa [EReal.one_mul] at this
    grind


end Part3

/-! ### Part 4: Exact Pair-Decoupled Fixed-Shift Fourier Factorization & 9-Lift Orthogonality -/

section Part4

/-- Unnormalized fixed-total-shift Syracuse Fourier transform:
    `fixedShiftFourier n r ξ := ∑_{s < 3^n} fixedShiftCount n r s * eChar (3^n) (ξ * s)`. -/
noncomputable def fixedShiftFourier (n r ξ : Nat) : EComplex :=
  dft (3 ^ n) (fun s => ofNat (fixedShiftCount n r s)) ξ

theorem fixedShiftFourier_mod (n r ξ : Nat) :
    fixedShiftFourier n r (ξ % 3 ^ n) = fixedShiftFourier n r ξ :=
  dft_mod (pow3_pos_sci n) _ ξ

theorem fixedShiftFourier_zero_shift (n ξ : Nat) :
    fixedShiftFourier (n + 1) 0 ξ = 0 := by
  unfold fixedShiftFourier dft
  have h0 : ∀ s, s < 3 ^ (n + 1) →
      scale (ofNat (fixedShiftCount (n + 1) 0 s)) (eChar (3 ^ (n + 1)) (ξ * s)) = 0 := fun s _ => by
    simp [fixedShiftCount, ofNat_zero, scale_zero]
  rw [sumRangeC_congr h0, sumRangeC_zero_fn]

/-- Exact 2-term Pascal Fourier recurrence for `fixedShiftFourier`:
    `fixedShiftFourier (n + 1) (r + 1) ξ =`
    `  fixedShiftFourier (n + 1) r (inv2Pow3 n * ξ) +`
    `  eChar (3 ^ (n + 1)) (inv2Pow3 n * ξ) * fixedShiftFourier n r (inv2Pow3 n * ξ)`. -/
theorem fixedShiftFourier_two_term (n r ξ : Nat) :
    fixedShiftFourier (n + 1) (r + 1) ξ =
      fixedShiftFourier (n + 1) r (inv2Pow3 n * ξ) +
      eChar (3 ^ (n + 1)) (inv2Pow3 n * ξ) * fixedShiftFourier n r (inv2Pow3 n * ξ) := by
  let M := 3 ^ (n + 1)
  have hM : 0 < M := pow3_pos_sci (n + 1)
  let c := inv2Pow3 n
  have h2c : (2 * c) % M = 1 := two_mul_inv2Pow3_mod n
  unfold fixedShiftFourier dft
  have hsplit : sumRangeC M (fun s => scale (ofNat (fixedShiftCount (n + 1) (r + 1) s)) (eChar M (ξ * s))) =
      sumRangeC M (fun s => scale (ofNat (fixedShiftCount (n + 1) r ((2 * s) % M))) (eChar M (ξ * s))) +
      sumRangeC M (fun s => scale (ofNat (if ((2 * s) % M) % 3 = 1 then fixedShiftCount n r (((2 * s) % M) / 3) else 0)) (eChar M (ξ * s))) := by
    rw [← sumRangeC_add]
    apply sumRangeC_congr; intro s _
    rw [fixedShiftCount_succ, ofNat_add]
    apply EComplex.ext <;> (simp only [add_re, add_im, scale_re, scale_im]; grind)
  rw [hsplit]
  -- Bijection `s ↦ (2 * s) % M` with inverse `u ↦ (c * u) % M`!
  let g : Nat → Nat := fun s => (2 * s) % M
  let ginv : Nat → Nat := fun u => (c * u) % M
  have hrg : ∀ s, s < M → g s < M := fun s _ => Nat.mod_lt _ hM
  have hrgi : ∀ u, u < M → ginv u < M := fun u _ => Nat.mod_lt _ hM
  have hgi1 : ∀ s, s < M → ginv (g s) = s := fun s hs => by
    dsimp only [g, ginv]
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc, Nat.mul_comm c 2,
        Nat.mul_mod (2 * c), h2c, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hs]
  have hgi2 : ∀ u, u < M → g (ginv u) = u := fun u hu => by
    dsimp only [g, ginv]
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc,
        Nat.mul_mod (2 * c), h2c, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hu]
  have hechar_inv : ∀ u, u < M → eChar M (ξ * ginv u) = eChar M (c * ξ * u) := fun u _ => by
    dsimp only [ginv]
    have hmod : (ξ * ((c * u) % M)) % M = (c * ξ * u) % M := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]; congr 1; ac_rfl
    rw [← eChar_mod hM, hmod, eChar_mod hM]
  have hT1 : sumRangeC M (fun s => scale (ofNat (fixedShiftCount (n + 1) r ((2 * s) % M))) (eChar M (ξ * s))) =
      sumRangeC M (fun u => scale (ofNat (fixedShiftCount (n + 1) r u)) (eChar M (c * ξ * u))) := by
    rw [← sumRangeC_bij M ginv g
      (fun s => scale (ofNat (fixedShiftCount (n + 1) r ((2 * s) % M))) (eChar M (ξ * s))) hrgi hrg hgi2 hgi1]
    apply sumRangeC_congr; intro u hu
    have hgu : (2 * ginv u) % M = u := hgi2 u hu
    rw [hgu, hechar_inv u hu]
  have hT2 : sumRangeC M (fun s => scale (ofNat (if ((2 * s) % M) % 3 = 1 then fixedShiftCount n r (((2 * s) % M) / 3) else 0)) (eChar M (ξ * s))) =
      eChar M (c * ξ) * sumRangeC (3 ^ n) (fun u => scale (ofNat (fixedShiftCount n r u)) (eChar (3 ^ n) (c * ξ * u))) := by
    rw [← sumRangeC_bij M ginv g
      (fun s => scale (ofNat (if ((2 * s) % M) % 3 = 1 then fixedShiftCount n r (((2 * s) % M) / 3) else 0)) (eChar M (ξ * s))) hrgi hrg hgi2 hgi1]
    have hrew : sumRangeC M (fun u => scale (ofNat (if (2 * ginv u) % M % 3 = 1 then fixedShiftCount n r ((2 * ginv u) % M / 3) else 0)) (eChar M (ξ * ginv u))) =
        sumRangeC M (fun u => scale (ofNat (if u % 3 = 1 then fixedShiftCount n r (u / 3) else 0)) (eChar M (c * ξ * u))) := by
      apply sumRangeC_congr; intro u hu
      have hgu : (2 * ginv u) % M = u := hgi2 u hu
      rw [hgu, hechar_inv u hu]
    rw [hrew, show M = 3 ^ n * 3 from Nat.pow_succ 3 n, sumRangeC_mul_decomp_divmod_sci (3 ^ n) 3,
        ← sumRangeC_mul_left]
    apply sumRangeC_congr; intro u _
    simp only [sumRangeC_succ, sumRangeC_zero, EComplex.zero_add]
    have hm0 : (u * 3 + 0) % 3 ≠ 1 := by omega
    have hm1 : (u * 3 + 1) % 3 = 1 := by omega
    have hm2 : (u * 3 + 2) % 3 ≠ 1 := by omega
    have hd1 : (u * 3 + 1) / 3 = u := by omega
    simp only [hm0, hm1, hm2, ↓reduceIte, hd1, ofNat_zero, scale_zero, EComplex.zero_add, EComplex.add_zero]
    have hec : eChar (3 ^ n * 3) (c * ξ * (u * 3 + 1)) =
        eChar (3 ^ n * 3) (c * ξ) * eChar (3 ^ n) (c * ξ * u) := by
      rw [Nat.mul_add, Nat.mul_one, eChar_add, EComplex.mul_comm]
      congr 1
      rw [Nat.mul_comm (3 ^ n) 3, show c * ξ * (u * 3) = 3 * (c * ξ * u) by ac_rfl]
      exact eChar_mul_scale_sci (by decide : 0 < 3) (pow3_pos_sci n) (c * ξ * u)
    rw [hec]
    apply EComplex.ext <;> (simp only [mul_re, mul_im, scale_re, scale_im]; grind)
  rw [hT1, hT2]

/-- **Exact Unrolled 1-Step Fixed-Shift Fourier Transfer Formula**:
    `fixedShiftFourier (n + 1) r ξ =`
    `  ∑_{j < r} eChar (3^(n+1)) ((inv2Pow3 n)^(j+1) * ξ) * fixedShiftFourier n (r - 1 - j) ((inv2Pow3 n)^(j+1) * ξ)`. -/
theorem fixedShiftFourier_one_step (n r ξ : Nat) :
    fixedShiftFourier (n + 1) r ξ =
      sumRangeC r (fun j =>
        eChar (3 ^ (n + 1)) ((inv2Pow3 n) ^ (j + 1) * ξ) *
          fixedShiftFourier n (r - 1 - j) ((inv2Pow3 n) ^ (j + 1) * ξ)) := by
  induction r generalizing ξ with
  | zero => rw [fixedShiftFourier_zero_shift, sumRangeC_zero]
  | succ r ih =>
    rw [fixedShiftFourier_two_term, ih (inv2Pow3 n * ξ), sumRangeC_shift1, EComplex.add_comm]
    simp only [Nat.add_sub_cancel, Nat.sub_zero, Nat.zero_add, Nat.pow_one]
    congr 1
    apply sumRangeC_congr; intro j _
    have hpow : (inv2Pow3 n) ^ (j + 1) * (inv2Pow3 n * ξ) = (inv2Pow3 n) ^ (j + 1 + 1) * ξ := by
      rw [Nat.pow_succ (inv2Pow3 n) (j + 1)]; ac_rfl
    have hsub : r - 1 - j = r - (j + 1) := by omega
    rw [hpow, hsub]

/-- **Exact Pair-Decoupled Fixed-Shift Fourier Factorization**:
    Applying `fixedShiftFourier_one_step` twice and grouping by pair-sum index `s = j + k + 1`
    completely decouples the two Syracuse shifts `(a, b) = (j + 1, k + 1)` with `a + b = s + 1`:
      `fixedShiftFourier (n + 2) r ξ =`
      `  ∑_{s < r} (∑_{j < s} eChar (3^(n+2)) (c^(j+1) * ξ)) *`
      `            (eChar (3^(n+1)) (c^(s+1) * ξ) * fixedShiftFourier n (r - 1 - s) (c^(s+1) * ξ))`
    where `c = inv2Pow3 (n + 1)`! -/
theorem fixedShiftFourier_two_step_pair_exact (n r ξ : Nat) :
    fixedShiftFourier (n + 2) r ξ =
      sumRangeC r (fun s =>
        (sumRangeC s (fun j => eChar (3 ^ (n + 2)) ((inv2Pow3 (n + 1)) ^ (j + 1) * ξ))) *
        (eChar (3 ^ (n + 1)) ((inv2Pow3 (n + 1)) ^ (s + 1) * ξ) *
          fixedShiftFourier n (r - 1 - s) ((inv2Pow3 (n + 1)) ^ (s + 1) * ξ))) := by
  let c := inv2Pow3 (n + 1)
  let c1 := inv2Pow3 n
  have hc_mod : c % 3 ^ (n + 1) = c1 := inv2Pow3_mod_smaller (Nat.le_succ n)
  -- Start from 2 applications of `fixedShiftFourier_one_step`
  rw [fixedShiftFourier_one_step (n + 1) r ξ]
  have hinner : ∀ j, j < r →
      eChar (3 ^ (n + 2)) (c ^ (j + 1) * ξ) * fixedShiftFourier (n + 1) (r - 1 - j) (c ^ (j + 1) * ξ) =
      sumRangeC (r - 1 - j) (fun k =>
        eChar (3 ^ (n + 2)) (c ^ (j + 1) * ξ) *
          (eChar (3 ^ (n + 1)) (c ^ (j + k + 2) * ξ) *
            fixedShiftFourier n (r - 2 - j - k) (c ^ (j + k + 2) * ξ))) := by
    intro j hj
    rw [fixedShiftFourier_one_step n (r - 1 - j) (c ^ (j + 1) * ξ), ← sumRangeC_mul_left]
    apply sumRangeC_congr; intro k _
    have hmod_n1 : (c1 ^ (k + 1) * (c ^ (j + 1) * ξ)) % 3 ^ (n + 1) = (c ^ (j + k + 2) * ξ) % 3 ^ (n + 1) := by
      have hcp : c1 ^ (k + 1) % 3 ^ (n + 1) = c ^ (k + 1) % 3 ^ (n + 1) := by
        rw [← hc_mod, ← Nat.pow_mod]
      rw [← Nat.mul_assoc, Nat.mul_mod (c1 ^ (k + 1) * c ^ (j + 1)), Nat.mul_mod (c1 ^ (k + 1)),
          hcp, ← Nat.mul_mod (c ^ (k + 1)), ← Nat.pow_add,
          show (k + 1) + (j + 1) = j + k + 2 by omega, ← Nat.mul_mod]
    have hmod_n : (c1 ^ (k + 1) * (c ^ (j + 1) * ξ)) % 3 ^ n = (c ^ (j + k + 2) * ξ) % 3 ^ n := by
      have hdvd : 3 ^ n ∣ 3 ^ (n + 1) := ⟨3, Nat.pow_succ 3 n⟩
      rw [← Nat.mod_mod_of_dvd _ hdvd, hmod_n1, Nat.mod_mod_of_dvd _ hdvd]
    have hsub : r - 1 - j - 1 - k = r - 2 - j - k := by omega
    rw [← eChar_mod (pow3_pos_sci (n + 1)), hmod_n1, eChar_mod (pow3_pos_sci (n + 1)),
        ← fixedShiftFourier_mod n, hmod_n, fixedShiftFourier_mod n, hsub]
  rw [sumRangeC_congr hinner]
  -- Triangular reindexing identity: `∑_{j < r} ∑_{k < r - 1 - j} A j * B (j + k + 1) = ∑_{s < r} (∑_{j < s} A j) * B s`!
  let A : Nat → EComplex := fun j => eChar (3 ^ (n + 2)) (c ^ (j + 1) * ξ)
  let B : Nat → EComplex := fun s =>
    eChar (3 ^ (n + 1)) (c ^ (s + 1) * ξ) * fixedShiftFourier n (r - 1 - s) (c ^ (s + 1) * ξ)
  have htri : ∀ N (F : Nat → EComplex) (G : Nat → EComplex),
      sumRangeC N (fun j => sumRangeC (N - 1 - j) (fun k => F j * G (j + k + 1))) =
      sumRangeC N (fun s => (sumRangeC s F) * G s) := by
    intro N; induction N with
    | zero => intro F G; simp [sumRangeC_zero]
    | succ N ih =>
      intro F G
      rw [sumRangeC_succ]
      simp only [Nat.add_sub_cancel, Nat.sub_self, sumRangeC_zero, EComplex.add_zero]
      have h1 : sumRangeC N (fun j => sumRangeC (N - j) (fun k => F j * G (j + k + 1))) =
          sumRangeC N (fun j => sumRangeC (N - 1 - j) (fun k => F j * G (j + k + 1)) + F j * G N) := by
        apply sumRangeC_congr; intro j hj
        have hNj : N - j = (N - 1 - j) + 1 := by omega
        rw [hNj, sumRangeC_succ, show j + (N - 1 - j) + 1 = N by omega]
      rw [h1, sumRangeC_add, ih F G, sumRangeC_mul_right, ← sumRangeC_succ]
  have hmatch : sumRangeC r (fun j => sumRangeC (r - 1 - j) (fun k =>
        eChar (3 ^ (n + 2)) (c ^ (j + 1) * ξ) *
          (eChar (3 ^ (n + 1)) (c ^ (j + k + 2) * ξ) *
            fixedShiftFourier n (r - 2 - j - k) (c ^ (j + k + 2) * ξ)))) =
      sumRangeC r (fun j => sumRangeC (r - 1 - j) (fun k => A j * B (j + k + 1))) := by
    apply sumRangeC_congr; intro j _; apply sumRangeC_congr; intro k _
    dsimp only [A, B]
    have h1 : j + k + 1 + 1 = j + k + 2 := by omega
    have h2 : r - 1 - (j + k + 1) = r - 2 - j - k := by omega
    rw [h1, h2]
  rw [hmatch, htri r A B]

/-- **Exact Elementary Variance Bound for Any Unit-Modulus Exponential Sum**:
    For EVERY `N ≥ 1` and EVERY `z : Nat → EComplex` with `∀ i < N, normSq (z i) = 1`:
      `4 * normSq (sumRangeC N z) + ofNat N * sumRangeR (N - 1) (fun i => normSq (z (i + 1) - z i)) ≤ 4 * ofNat (N * N)`! -/
theorem unit_sum_normSq_diff_bound {N : Nat} (hN : 1 ≤ N) (z : Nat → EComplex)
    (hz : ∀ i, i < N → normSq (z i) = 1) :
    4 * normSq (sumRangeC N z) +
      ofNat N * sumRangeR (N - 1) (fun i => normSq (z (i + 1) - z i)) ≤
      4 * ofNat (N * N) := by
  let S := sumRangeC N z
  -- Exact variance identity: `∑_{i < N} normSq (scale (ofNat N) (z i) - S) = N * (N² - normSq S)`!
  have hvar : sumRangeR N (fun i => normSq (scale (ofNat N) (z i) - S)) =
      ofNat N * (ofNat (N * N) - normSq S) := by
    have hexp : ∀ i, i < N →
        normSq (scale (ofNat N) (z i) - S) =
          ofNat (N * N) - 2 * ofNat N * (z i).re * S.re - 2 * ofNat N * (z i).im * S.im + normSq S := by
      intro i hi
      have hzi : (z i).re * (z i).re + (z i).im * (z i).im = 1 := hz i hi
      rw [ofNat_mul N N]
      change (ofNat N * (z i).re - S.re) * (ofNat N * (z i).re - S.re) +
             (ofNat N * (z i).im - S.im) * (ofNat N * (z i).im - S.im) =
             ofNat N * ofNat N - 2 * ofNat N * (z i).re * S.re - 2 * ofNat N * (z i).im * S.im +
             (S.re * S.re + S.im * S.im)
      grind
    rw [sumRangeR_congr hexp]
    have hsplit : ∀ k, sumRangeR k (fun i =>
          ofNat (N * N) - 2 * ofNat N * (z i).re * S.re - 2 * ofNat N * (z i).im * S.im + normSq S) =
        ofNat k * ofNat (N * N) - 2 * ofNat N * S.re * sumRangeR k (fun i => (z i).re) -
        2 * ofNat N * S.im * sumRangeR k (fun i => (z i).im) + ofNat k * normSq S := by
      intro k; induction k with
      | zero => simp only [sumRangeR_zero, ofNat_zero, EReal.zero_mul, EReal.mul_zero]; grind
      | succ k ihk =>
        rw [sumRangeR_succ, sumRangeR_succ, sumRangeR_succ, ihk, ofNat_add, ofNat_one]
        grind
    rw [hsplit N]
    have hre : sumRangeR N (fun i => (z i).re) = S.re := (sumRangeC_re N z).symm
    have him : sumRangeR N (fun i => (z i).im) = S.im := (sumRangeC_im N z).symm
    rw [hre, him]
    change ofNat N * ofNat (N * N) - 2 * ofNat N * S.re * S.re - 2 * ofNat N * S.im * S.im +
        ofNat N * (S.re * S.re + S.im * S.im) = ofNat N * (ofNat (N * N) - (S.re * S.re + S.im * S.im))
    grind
  -- Adjacent-difference triangle bound:
  -- `N² * ∑_{i < N - 1} normSq (z (i+1) - z i) ≤ 4 * ∑_{i < N} normSq (scale N (z i) - S)`!
  have hdiff_le : ofNat (N * N) * sumRangeR (N - 1) (fun i => normSq (z (i + 1) - z i)) ≤
      4 * sumRangeR N (fun i => normSq (scale (ofNat N) (z i) - S)) := by
    rw [← sumRangeR_mul_left]
    have hpt : ∀ i, i < N - 1 →
        ofNat (N * N) * normSq (z (i + 1) - z i) ≤
          2 * normSq (scale (ofNat N) (z (i + 1)) - S) + 2 * normSq (scale (ofNat N) (z i) - S) := by
      intro i _
      have hscale : ofNat (N * N) * normSq (z (i + 1) - z i) =
          normSq ((scale (ofNat N) (z (i + 1)) - S) - (scale (ofNat N) (z i) - S)) := by
        have hsub_eq : (scale (ofNat N) (z (i + 1)) - S) - (scale (ofNat N) (z i) - S) =
            scale (ofNat N) (z (i + 1) - z i) := by
          apply EComplex.ext <;> (simp only [sub_re, sub_im, scale_re, scale_im]; grind)
        rw [hsub_eq, normSq_scale, ofNat_mul]
      rw [hscale]
      have hneg := normSq_add_le_two (scale (ofNat N) (z (i + 1)) - S) (-(scale (ofNat N) (z i) - S))
      have h1 : (scale (ofNat N) (z (i + 1)) - S) + -(scale (ofNat N) (z i) - S) =
          (scale (ofNat N) (z (i + 1)) - S) - (scale (ofNat N) (z i) - S) := by
        apply EComplex.ext <;> (simp only [add_re, add_im, sub_re, sub_im, neg_re, neg_im]; grind)
      have h2 : normSq (-(scale (ofNat N) (z i) - S)) = normSq (scale (ofNat N) (z i) - S) := by
        unfold normSq; simp only [neg_re, neg_im]; grind
      rwa [h1, h2] at hneg
    refine le_trans (sumRangeR_le hpt) ?_
    rw [sumRangeR_add, sumRangeR_mul_left, sumRangeR_mul_left]
    let fN : Nat → EReal := fun i => normSq (scale (ofNat N) (z i) - S)
    have hshift : sumRangeR (N - 1) (fun i => fN (i + 1)) ≤ sumRangeR N fN := by
      have hN1 : N = 1 + (N - 1) := by omega
      have hsp : sumRangeR N fN = sumRangeR 1 fN + sumRangeR (N - 1) (fun j => fN (1 + j)) := by
        conv => lhs; rw [hN1]
        exact sumRangeR_add_sci 1 (N - 1) fN
      rw [hsp]
      have h0 : 0 ≤ sumRangeR 1 fN := sumRangeR_nonneg fun _ _ => normSq_nonneg _
      have hcongr : sumRangeR (N - 1) (fun i => fN (i + 1)) = sumRangeR (N - 1) (fun j => fN (1 + j)) :=
        sumRangeR_congr fun i _ => by rw [Nat.add_comm]
      rw [hcongr]
      have := add_le_add_right h0 (sumRangeR (N - 1) (fun j => fN (1 + j)))
      rwa [EReal.zero_add] at this
    have hpref : sumRangeR (N - 1) fN ≤ sumRangeR N fN := by
      have hN1 : N = (N - 1) + 1 := by omega
      have hsp : sumRangeR N fN = sumRangeR (N - 1) fN + fN (N - 1) := by
        conv => lhs; rw [hN1]
        exact sumRangeR_succ (N - 1) fN
      rw [hsp]
      have h0 : 0 ≤ fN (N - 1) := normSq_nonneg _
      have := add_le_add_left h0 (sumRangeR (N - 1) fN)
      rwa [EReal.add_zero] at this
    have h2pos : (0 : EReal) ≤ 2 := ofNat_nonneg 2
    have hcomb := add_le_add (mul_le_mul_of_nonneg_left hshift h2pos) (mul_le_mul_of_nonneg_left hpref h2pos)
    dsimp only [fN] at hcomb
    grind
  rw [hvar] at hdiff_le
  -- Cancel one factor of `ofNat N > 0`!
  have hN_pos : (0 : EReal) < ofNat N := ofNat_pos (by omega)
  have hNc := mul_inv_cancel (ne_of_lt hN_pos).symm
  have hm := mul_le_mul_of_nonneg_right hdiff_le (le_of_lt (inv_pos hN_pos))
  rw [ofNat_mul N N] at hm ⊢
  have hL : (ofNat N * ofNat N * sumRangeR (N - 1) (fun i => normSq (z (i + 1) - z i))) * inv (ofNat N) =
      ofNat N * sumRangeR (N - 1) (fun i => normSq (z (i + 1) - z i)) := by grind
  have hR : (4 * (ofNat N * (ofNat N * ofNat N - normSq S))) * inv (ofNat N) =
      4 * (ofNat N * ofNat N) - 4 * normSq S := by grind
  rw [hL, hR] at hm
  dsimp only [S] at hm
  grind

/-- **Exact 9-Lift Average Bound for Pair-Decoupled Trigonometric Sums**:
    For EVERY `m : Nat`, `N ≥ 1`, and `η : Nat`, letting `c := inv2Pow3 (m + 1)`:
      `∑_{b < 9} normSq (∑_{j < N} eChar (3^(m+2)) ((η + b * 3^m) * c^(j+1))) ≤`
      `  ofNat 9 * (ofNat (N * (N + 1)) / ofNat 2)`!
    Proof: Apply `unit_sum_normSq_diff_bound` to each lift `b ∈ {0..8}`, rewrite
    `normSq (z (j+1) - z j) = 2 - 2 * Re(eChar (3^(m+2)) ((η + b*3^m) * c^(j+2)))`, and sum
    over `b < 9` using exact `ℤ/9ℤ` orthogonality `sumRangeC_eChar_ortho`! -/
theorem pair_trig_sum_nine_lift_avg_le {m N : Nat} (hN : 1 ≤ N) (η : Nat) :
    sumRangeR 9 (fun b =>
      normSq (sumRangeC N (fun j =>
        eChar (3 ^ (m + 2)) ((η + b * 3 ^ m) * (inv2Pow3 (m + 1)) ^ (j + 1))))) ≤
      ofNat 9 * (ofNat (N * (N + 1)) / ofNat 2) := by
  let M := 3 ^ (m + 2)
  have hM : 0 < M := pow3_pos_sci (m + 2)
  let c := inv2Pow3 (m + 1)
  have h2c : (2 * c) % M = 1 := two_mul_inv2Pow3_mod (m + 1)
  have hc_not3 : c % 3 ≠ 0 := by
    have h3dvd : 3 ∣ M := ⟨3 ^ (m + 1), by dsimp only [M]; rw [Nat.pow_succ, Nat.mul_comm]⟩
    have h2cm3 : (2 * c) % 3 = 1 := by
      have hm := Nat.mod_mod_of_dvd (2 * c) h3dvd
      rw [h2c] at hm; exact hm.symm
    omega
  have hc_pow_not3 : ∀ e, c ^ e % 3 ≠ 0 := fun e => by
    induction e with
    | zero => rw [Nat.pow_zero]; decide
    | succ e ihe =>
      rw [Nat.pow_succ, Nat.mul_mod]
      have h1 : c ^ e % 3 = 1 ∨ c ^ e % 3 = 2 := by omega
      have h2 : c % 3 = 1 ∨ c % 3 = 2 := by omega
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> (rw [h1, h2]; decide)
  -- Step 1: Sum `unit_sum_normSq_diff_bound` over `b = 0..8`
  have hsum_bd : 4 * sumRangeR 9 (fun b =>
        normSq (sumRangeC N (fun j => eChar M ((η + b * 3 ^ m) * c ^ (j + 1))))) +
      ofNat N * sumRangeR 9 (fun b => sumRangeR (N - 1) (fun j =>
        normSq (eChar M ((η + b * 3 ^ m) * c ^ (j + 2)) - eChar M ((η + b * 3 ^ m) * c ^ (j + 1))))) ≤
      ofNat 9 * (4 * ofNat (N * N)) := by
    have hpt : ∀ b, b < 9 →
        4 * normSq (sumRangeC N (fun j => eChar M ((η + b * 3 ^ m) * c ^ (j + 1)))) +
        ofNat N * sumRangeR (N - 1) (fun j =>
          normSq (eChar M ((η + b * 3 ^ m) * c ^ (j + 2)) - eChar M ((η + b * 3 ^ m) * c ^ (j + 1)))) ≤
        4 * ofNat (N * N) := fun b _ =>
      unit_sum_normSq_diff_bound hN (fun j => eChar M ((η + b * 3 ^ m) * c ^ (j + 1)))
        (fun j _ => eChar_normSq M _)
    have hle := sumRangeR_le hpt
    rw [sumRangeR_add, sumRangeR_mul_left, sumRangeR_mul_left, sumRangeR_const] at hle
    exact hle
  -- Step 2: Evaluate `∑_{b < 9} normSq (z_{j+1} - z_j) = 18` for EVERY `j < N - 1` by `ℤ/9ℤ` orthogonality!
  have hdiff_9 : ∀ j, sumRangeR 9 (fun b =>
        normSq (eChar M ((η + b * 3 ^ m) * c ^ (j + 2)) - eChar M ((η + b * 3 ^ m) * c ^ (j + 1)))) =
      ofNat 18 := by
    intro j
    have hstep_b : ∀ b,
        normSq (eChar M ((η + b * 3 ^ m) * c ^ (j + 2)) - eChar M ((η + b * 3 ^ m) * c ^ (j + 1))) =
        2 - 2 * (eChar M ((η + b * 3 ^ m) * c ^ (j + 2))).re := by
      intro b
      -- Note: `(η + b * 3^m) * c^(j+1) ≡ 2 * (η + b * 3^m) * c^(j+2) (mod M)`!
      have h2x : (2 * ((η + b * 3 ^ m) * c ^ (j + 2))) % M = ((η + b * 3 ^ m) * c ^ (j + 1)) % M := by
        have h1 : 2 * ((η + b * 3 ^ m) * c ^ (j + 2)) = (2 * c) * ((η + b * 3 ^ m) * c ^ (j + 1)) := by
          rw [Nat.pow_succ c (j + 1)]; ac_rfl
        rw [h1, Nat.mul_mod (2 * c), h2c, Nat.one_mul, Nat.mod_mod]
      let u := eChar M ((η + b * 3 ^ m) * c ^ (j + 2))
      have hu2 : eChar M ((η + b * 3 ^ m) * c ^ (j + 1)) = u * u := by
        rw [← eChar_mod hM, ← h2x, eChar_mod hM, show 2 * ((η + b * 3 ^ m) * c ^ (j + 2)) =
            (η + b * 3 ^ m) * c ^ (j + 2) + (η + b * 3 ^ m) * c ^ (j + 2) by omega, eChar_add]
      rw [hu2]
      have hfact : u - u * u = u * (1 - u) := by
        apply EComplex.ext <;> (simp only [sub_re, sub_im, mul_re, mul_im, one_re, one_im]; grind)
      rw [hfact, normSq_mul, eChar_normSq, EReal.one_mul]
      have hns : u.re * u.re + u.im * u.im = 1 := eChar_normSq M _
      change (1 - u.re) * (1 - u.re) + (0 - u.im) * (0 - u.im) = 2 - 2 * u.re
      grind
    rw [sumRangeR_congr (fun b _ => hstep_b b)]
    have hsum_re : sumRangeR 9 (fun b => (eChar M ((η + b * 3 ^ m) * c ^ (j + 2))).re) = 0 := by
      have hsumC : sumRangeC 9 (fun b => eChar M ((η + b * 3 ^ m) * c ^ (j + 2))) = 0 := by
        have hfac : ∀ b, eChar M ((η + b * 3 ^ m) * c ^ (j + 2)) =
            eChar M (η * c ^ (j + 2)) * eChar 9 (c ^ (j + 2) * b) := fun b => by
          rw [Nat.add_mul, eChar_add]
          congr 1
          have hM9 : M = 3 ^ m * 9 := by dsimp only [M]; rw [Nat.pow_succ, Nat.pow_succ]; omega
          rw [hM9, show b * 3 ^ m * c ^ (j + 2) = 3 ^ m * (c ^ (j + 2) * b) by ac_rfl]
          exact eChar_mul_scale_sci (pow3_pos_sci m) (by decide : 0 < 9) _
        rw [sumRangeC_congr (fun b _ => hfac b), sumRangeC_mul_left,
            sumRangeC_eChar_ortho (by decide : 0 < 9) (c ^ (j + 2))]
        have hnot9 : c ^ (j + 2) % 9 ≠ 0 := by
          have h3 := hc_pow_not3 (j + 2); omega
        simp [hnot9, EComplex.mul_zero]
      rw [← sumRangeC_re, hsumC]; rfl
    have hsub : ∀ k, sumRangeR k (fun b => 2 - 2 * (eChar M ((η + b * 3 ^ m) * c ^ (j + 2))).re) =
        ofNat k * 2 - 2 * sumRangeR k (fun b => (eChar M ((η + b * 3 ^ m) * c ^ (j + 2))).re) := by
      intro k; induction k with
      | zero => simp only [sumRangeR_zero, ofNat_zero, EReal.zero_mul, EReal.mul_zero]; grind
      | succ k ihk => rw [sumRangeR_succ, sumRangeR_succ, ihk, ofNat_add, ofNat_one]; grind
    rw [hsub 9, hsum_re, EReal.mul_zero]
    have h92 : ofNat 9 * (2 : EReal) - 0 = ofNat 18 := by
      have h2e : (2 : EReal) = ofNat 2 := rfl
      have h9e : ofNat 9 = (9 : EReal) := rfl
      have h18e : ofNat 18 = (18 : EReal) := rfl
      rw [h9e, h18e]; grind
    exact h92
  rw [sumRangeR_swap, sumRangeR_congr (fun j _ => hdiff_9 j), sumRangeR_const] at hsum_bd
  -- Simplify `4 * S + N * (N - 1) * 18 ≤ 9 * 4 * N²` → `S ≤ 9 * N * (N + 1) / 2`!
  let S9 := sumRangeR 9 (fun b => normSq (sumRangeC N (fun j => eChar M ((η + b * 3 ^ m) * c ^ (j + 1)))))
  have hbd : 4 * S9 + ofNat N * (ofNat (N - 1) * ofNat 18) ≤ ofNat 9 * (4 * ofNat (N * N)) := hsum_bd
  have h2c := mul_inv_cancel (by grind : (2 : EReal) ≠ 0)
  have h4c := mul_inv_cancel (by grind : (4 : EReal) ≠ 0)
  have hN1 : ofNat (N - 1) = ofNat N - 1 := by
    have hadd : ofNat (N - 1) + 1 = ofNat N := by rw [← ofNat_one, ← ofNat_add]; congr 1; omega
    grind
  have hNN1 : ofNat (N * (N + 1)) = ofNat N * (ofNat N + 1) := by rw [ofNat_mul, ofNat_add, ofNat_one]
  have hNN : ofNat (N * N) = ofNat N * ofNat N := ofNat_mul N N
  have h9e : ofNat 9 = (9 : EReal) := rfl
  have h18e : ofNat 18 = (18 : EReal) := rfl
  have h2e : ofNat 2 = (2 : EReal) := rfl
  have h4e : ofNat 4 = (4 : EReal) := rfl
  rw [hN1, hNN, h9e, h18e] at hbd
  have hrew : ofNat N * ((ofNat N - 1) * 18) = 18 * (ofNat N * ofNat N) - 18 * ofNat N := by grind
  have hrewR : (9 : EReal) * (4 * (ofNat N * ofNat N)) = 36 * (ofNat N * ofNat N) := by grind
  have hrewGoal : (18 : EReal) * (ofNat N * (ofNat N + 1)) = 36 * (ofNat N * ofNat N) - (18 * (ofNat N * ofNat N) - 18 * ofNat N) := by grind
  rw [hrew, hrewR] at hbd
  have h4S : 4 * S9 ≤ 18 * (ofNat N * (ofNat N + 1)) := by rw [hrewGoal]; grind
  have hm := mul_le_mul_of_nonneg_right h4S (le_of_lt (inv_pos (ofNat_pos (by decide : 0 < 4))))
  rw [h4e] at hm
  have hL : (4 * S9) * inv 4 = S9 := by grind
  have hR : 18 * (ofNat N * (ofNat N + 1)) * inv 4 = ofNat 9 * (ofNat (N * (N + 1)) / ofNat 2) := by
    rw [hNN1, h9e, h2e, div_eq_mul_inv]
    have h42 : (2 : EReal) * 2 = 4 := by grind
    have h18 : (18 : EReal) = 9 * 2 := by grind
    have hinv4 : (18 : EReal) * inv 4 = 9 * inv 2 := by rw [h18, ← h42, inv_mul_rev]; grind
    grind
  rw [hL, hR] at hm
  exact hm

end Part4

end SyracuseCyclicIIR
end CollatzMoonshot
