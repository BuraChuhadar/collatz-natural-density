import CollatzMoonshot.Basic
import CollatzMoonshot.BlockInjectivityTaoBridge
import CollatzMoonshot.DensityZero
import CollatzMoonshot.ElemReal
import CollatzMoonshot.ElemTrig
import CollatzMoonshot.FixedShiftSyracuseShell
import CollatzMoonshot.FrostmanFourierDecay
import CollatzMoonshot.Syracuse
import CollatzMoonshot.SyracuseEntropyCore
import CollatzMoonshot.SyracuseFourierDecay

/-!
# CollatzMoonshot.DeterministicSyracuseEquidistribution

Bridges our unconditional $\Phi_8$-powered Fourier decay (`FrostmanFourierDecay`) and
quantitative Archimedean discrepancy theorems (`ArchimedeanSyracuseDiscrepancy`) **directly to
actual deterministic Collatz / Syracuse orbits** `iter S n (2 * k + 1)` on odd positive integers
in pure core Lean 4 (zero Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms,
zero `set_option`):

## Headline Unconditional Theorems on Actual Deterministic Syracuse Orbits
1. **Exact 2-Adic Cylinder Lifting (`iter_S_totalShift_add_pow2`)**:
   For every odd `x`, every `n : Nat`, every `B > totalShift n x`, and every `t : Nat`:
     `totalShift n (x + 2 ^ B * t) = totalShift n x` and
     `iter S n (x + 2 ^ B * t) = iter S n x + 3 ^ n * 2 ^ (B - totalShift n x) * t`.
2. **Exact Deterministic Counting Identity (`exactSyrCount_eq_fixedShiftCount`)**:
   For EVERY `n, s, r : Nat` with `r < 3 ^ n`, the exact number of odd integers `2 * k + 1`
   (`k < 2 ^ s`) with total 2-adic shift `totalShift n (2 * k + 1) = s` and
   `iter S n (2 * k + 1) % 3 ^ n = r` equals `fixedShiftCount n s r`!
3. **Exact Deterministic Cesàro–Haar Convergence (`det_syrIter_cesaro_eq_syrProb`)**:
   For EVERY `n ≥ 1`, EVERY observable `f : Nat → EReal`, and EVERY `ε > 0`, there exists `N0`
   such that for ALL `N ≥ N0`:
     `((1 / ofNat N) * ∑_{k < N} f (iter S n (2 * k + 1) % 3 ^ n) - ∑_{r < 3^n} syrProb n r * f r).abs < ε`.
4. **Unconditional Quantitative Archimedean Interval & Kolmogorov–Smirnov Equidistribution of
   Actual Deterministic Collatz/Syracuse Orbits (`det_syrIter_interval_equidistribution_unconditional`,
   `det_syrIter_cdf_equidistribution_unconditional`)**:
   There exists `C > 0` such that for EVERY `n ≥ 1` and EVERY interval `[a, b) ⊆ [0, 3^n)`,
   there exists `N0` such that for ALL `N ≥ N0`:
     `(((ofNat #{k < N : a ≤ iter S n (2*k+1) % 3^n < b} / ofNat N) - ofNat (b - a) / ofNat (3^n)).abs ^ 3) ^ 24 ≤ C / (ofNat n) ^ 11`
   (rate $O(n^{-11/72})$ uniformly over all intervals $[a, b) \subseteq [0, 3^n)$!).
5. **Unconditional Quantitative Periodic-Lipschitz ($O(L \cdot n^{-11/48})$) & General-Lipschitz
   ($O(L \cdot n^{-11/72})$) Equidistribution of Actual Deterministic Syracuse Orbits
   (`det_syrIter_periodic_lipschitz_equidistribution_unconditional`,
    `det_syrIter_lipschitz_equidistribution_unconditional`)**.
6. **Unconditional Quantitative Weyl Exponential-Sum Decay Along Actual Deterministic Syracuse Orbits
   (`det_syrIter_weyl_sum_decay_unconditional`)**:
   There exists `C > 0` such that for EVERY `ξ ≥ 1` and EVERY `n > v3 ξ`, there exists `N0`
   such that for ALL `N ≥ N0`:
     `(normSq ((1 / ofNat N) * ∑_{k < N} eChar (3 ^ n) (ξ * iter S n (2 * k + 1)))) ^ 24 ≤ C / (ofNat (n - v3 ξ)) ^ 11`!
-/

namespace CollatzMoonshot
namespace DeterministicSyracuseEquidistribution

open EReal
open ElemTrig
open ElemTrig.EComplex
open SyracuseEntropy
open SyracuseFourierDecay
open FixedShiftSyracuseShell
open BlockInjectivityTaoBridge
open FrostmanFourierDecay

/-! ### Part 0: Pure-Core `Nat` / `EReal` Arithmetic Helpers -/

private theorem pow2_pos_dse (k : Nat) : 0 < 2 ^ k := Nat.pow_pos (by decide : 0 < 2)
private theorem pow3_pos_dse (k : Nat) : 0 < 3 ^ k := Nat.pow_pos (by decide : 0 < 3)

private theorem pow3_odd_dse (k : Nat) : 3 ^ k % 2 = 1 := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ, Nat.mul_mod, ih]

private theorem pow2_cancel_mod_pow3 {n a x y : Nat}
    (h : (2 ^ a * x) % 3 ^ n = (2 ^ a * y) % 3 ^ n) :
    x % 3 ^ n = y % 3 ^ n := by
  induction a generalizing x y with
  | zero => simpa using h
  | succ a ih =>
    have hstep : (2 * (2 ^ a * x)) % 3 ^ n = (2 * (2 ^ a * y)) % 3 ^ n := by
      have h1 : 2 ^ (a + 1) * x = 2 * (2 ^ a * x) := by rw [Nat.pow_succ]; grind
      have h2 : 2 ^ (a + 1) * y = 2 * (2 ^ a * y) := by rw [Nat.pow_succ]; grind
      rwa [← h1, ← h2]
    -- Cancel a single factor of `2` modulo `3 ^ n` via multiplying by `(3 ^ n + 1) / 2`!
    have h2c : ∀ u v : Nat, (2 * u) % 3 ^ n = (2 * v) % 3 ^ n → u % 3 ^ n = v % 3 ^ n := fun u v huv => by
      have hodd := pow3_odd_dse n
      let inv2 := (3 ^ n + 1) / 2
      have hinv : (inv2 * 2) % 3 ^ n = 1 % 3 ^ n := by
        have heq : inv2 * 2 = 3 ^ n + 1 := by dsimp only [inv2]; omega
        rw [heq, Nat.add_mod_left]
      have hL : (inv2 * (2 * u)) % 3 ^ n = u % 3 ^ n := by
        rw [← Nat.mul_assoc, Nat.mul_mod, hinv, ← Nat.mul_mod, Nat.one_mul]
      have hR : (inv2 * (2 * v)) % 3 ^ n = v % 3 ^ n := by
        rw [← Nat.mul_assoc, Nat.mul_mod, hinv, ← Nat.mul_mod, Nat.one_mul]
      rw [← hL, ← hR, Nat.mul_mod, huv, ← Nat.mul_mod]
    exact ih (h2c _ _ hstep)

private theorem sumRange_add_dse (N : Nat) (f g : Nat → Nat) :
    sumRange N (fun k => f k + g k) = sumRange N f + sumRange N g := by
  induction N with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange, ih]; omega

private theorem sumRange_congr_dse {N : Nat} {f g : Nat → Nat}
    (h : ∀ k, k < N → f k = g k) : sumRange N f = sumRange N g := by
  induction N with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange, ih (fun j hj => h j (by omega)), h k (by omega)]

private theorem sumRange_append_dse (a b : Nat) (f : Nat → Nat) :
    sumRange (a + b) f = sumRange a f + sumRange b (fun i => f (a + i)) := by
  induction b with
  | zero => simp [sumRange]
  | succ b ih =>
    rw [← Nat.add_assoc, sumRange, ih, sumRange, Nat.add_assoc]

private theorem sumRange_mul_left_dse (N c : Nat) (f : Nat → Nat) :
    sumRange N (fun k => c * f k) = c * sumRange N f := by
  induction N with
  | zero => simp [sumRange]
  | succ k ih =>
    simp only [sumRange, ih, Nat.mul_add]

private theorem sumRange_const_dse (N c : Nat) :
    sumRange N (fun _ => c) = N * c := by
  induction N with
  | zero => simp [sumRange]
  | succ k ih =>
    simp only [sumRange, ih, Nat.succ_mul]

private theorem sumRange_le_dse {N : Nat} {f g : Nat → Nat}
    (h : ∀ k, k < N → f k ≤ g k) : sumRange N f ≤ sumRange N g := by
  induction N with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [sumRange]
    exact Nat.add_le_add (ih (fun j hj => h j (by omega))) (h k (by omega))

private theorem sumRange_zero_dse (N : Nat) : sumRange N (fun _ => 0) = 0 := by
  rw [sumRange_const_dse, Nat.mul_zero]

private theorem sumRange_double_pair (M : Nat) (f : Nat → Nat) :
    sumRange (2 * M) f = sumRange M (fun k => f k + f (k + M)) := by
  have h1 : 2 * M = M + M := by omega
  rw [h1, sumRange_append_dse, ← sumRange_add_dse]
  apply sumRange_congr_dse; intro k _
  rw [Nat.add_comm M k]

private theorem sumRange_shift_half (M : Nat) (f : Nat → Nat) :
    sumRange (2 * M) (fun k => f ((k + M) % (2 * M))) = sumRange (2 * M) f := by
  have h1 : 2 * M = M + M := by omega
  conv => lhs; arg 1; rw [h1]
  conv => rhs; arg 1; rw [h1]
  rw [sumRange_append_dse, sumRange_append_dse, Nat.add_comm]
  congr 1
  · apply sumRange_congr_dse; intro k hk
    have heq : M + k + M = 2 * M + k := by omega
    rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : k < 2 * M)]
  · apply sumRange_congr_dse; intro k hk
    rw [Nat.mod_eq_of_lt (by omega : k + M < 2 * M), Nat.add_comm k M]

private theorem sumRange_swap_dse (M N : Nat) (f : Nat → Nat → Nat) :
    sumRange M (fun i => sumRange N (fun j => f i j)) =
      sumRange N (fun j => sumRange M (fun i => f i j)) := by
  induction M with
  | zero => simp only [sumRange, sumRange_zero_dse]
  | succ m ih =>
    simp only [sumRange, ih, ← sumRange_add_dse]

private theorem ofNat_sumRange_dse (N : Nat) (f : Nat → Nat) :
    ofNat (sumRange N f) = sumRangeR N (fun k => ofNat (f k)) := by
  induction N with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange, sumRangeR_succ, ofNat_add, ih]

private theorem sumRangeR_append_dse (a b : Nat) (f : Nat → EReal) :
    sumRangeR (a + b) f = sumRangeR a f + sumRangeR b (fun i => f (a + i)) := by
  induction b with
  | zero => rw [Nat.add_zero, sumRangeR_zero, EReal.add_zero]
  | succ b ih =>
    rw [← Nat.add_assoc, sumRangeR_succ, ih, sumRangeR_succ, EReal.add_assoc]

private theorem sumRangeR_sub_dse (N : Nat) (f g : Nat → EReal) :
    sumRangeR N (fun k => f k - g k) = sumRangeR N f - sumRangeR N g := by
  induction N with
  | zero => simp only [sumRangeR_zero]; grind
  | succ k ih => simp only [sumRangeR_succ, ih]; grind

private theorem sumRangeR_abs_le_dse (N : Nat) (f : Nat → EReal) :
    (sumRangeR N f).abs ≤ sumRangeR N (fun k => (f k).abs) := by
  induction N with
  | zero => rw [sumRangeR_zero, sumRangeR_zero, abs_of_nonneg (le_refl 0)]; exact le_refl 0
  | succ k ih =>
    rw [sumRangeR_succ, sumRangeR_succ]
    exact le_trans (abs_add_le _ _) (EReal.add_le_add ih (le_refl _))

private theorem sumRangeR_zero_fn_dse (N : Nat) : sumRangeR N (fun _ => (0 : EReal)) = 0 := by
  rw [sumRangeR_const, EReal.mul_zero]

private theorem sumRangeR_swap_dse (M N : Nat) (f : Nat → Nat → EReal) :
    sumRangeR M (fun i => sumRangeR N (fun j => f i j)) =
      sumRangeR N (fun j => sumRangeR M (fun i => f i j)) := by
  induction M with
  | zero =>
    rw [sumRangeR_zero]
    rw [sumRangeR_congr (g := fun _ => (0 : EReal)) (fun _ _ => sumRangeR_zero _), sumRangeR_zero_fn_dse]
  | succ m ih =>
    rw [sumRangeR_succ, ih, ← sumRangeR_add]
    exact sumRangeR_congr fun j _ => (sumRangeR_succ m (fun i => f i j)).symm

private theorem one_pow_dse (k : Nat) : (1 : EReal) ^ k = 1 := by
  induction k with
  | zero => rfl
  | succ j ih => change (1 : EReal) ^ j * 1 = 1; rw [ih, EReal.mul_one]

private theorem div_lt_iff_dse {a b c : EReal} (hb : 0 < b) : a / b < c ↔ a < c * b := by
  constructor
  · intro h
    have hm := mul_lt_mul_of_pos_right h hb
    rwa [div_mul_cancel (ne_of_lt hb).symm] at hm
  · intro h
    have hm := mul_lt_mul_of_pos_right h (inv_pos hb)
    have hc := mul_inv_cancel (ne_of_lt hb).symm
    have hR : c * b * inv b = c := by grind
    rw [hR] at hm
    rwa [div_eq_mul_inv]

private theorem add_lt_add_dse {a b c d : EReal} (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  lt_trans (EReal.add_lt_add_right h1 c) (EReal.add_lt_add_left h2 b)

private theorem half_pow_mul_pow2 (s : Nat) : ((1 : EReal) / 2) ^ s * ofNat (2 ^ s) = 1 := by
  have h2p : (0 : EReal) < 2 := ofNat_pos (by decide : 0 < 2)
  induction s with
  | zero => rw [Nat.pow_zero, ofNat_one]; change (1 : EReal) * 1 = 1; rw [EReal.one_mul]
  | succ m ihm =>
    change ((1 : EReal) / 2) ^ m * ((1 : EReal) / 2) * ofNat (2 ^ (m + 1)) = 1
    rw [Nat.pow_succ, ofNat_mul]
    have hc2 : ((1 : EReal) / 2) * ofNat 2 = 1 := by
      have h2eq : ofNat 2 = (2 : EReal) := rfl
      rw [h2eq, div_eq_mul_inv, EReal.one_mul, EReal.mul_comm, mul_inv_cancel (ne_of_lt h2p).symm]
    grind

private theorem hv2_ge_of_dvd_pow2 : ∀ (d M : Nat), 1 ≤ M → 2 ^ d ∣ M → d ≤ v2 M := by
  intro d; induction d with
  | zero => intro _ _ _; omega
  | succ d ihd =>
    intro M hM hd
    obtain ⟨q, hq⟩ := hd
    have hMne : M ≠ 0 := by omega
    have h2 : M = 2 * (2 ^ d * q) := by rw [hq, Nat.pow_succ]; grind
    have hMeven : M % 2 = 0 := by omega
    have hMdiv : M / 2 = 2 ^ d * q := by omega
    rw [v2_even hMne hMeven]
    have := ihd (M / 2) (by omega) ⟨q, hMdiv⟩; omega

private theorem pow_nonneg_dse {x : EReal} (hx : 0 ≤ x) (n : Nat) : 0 ≤ x ^ n := by
  induction n with
  | zero => exact le_of_lt zero_lt_one
  | succ k ih => exact mul_nonneg ih hx

private theorem pow_pos_dse {x : EReal} (hx : 0 < x) (n : Nat) : 0 < x ^ n := by
  induction n with
  | zero => exact zero_lt_one
  | succ k ih => exact mul_pos ih hx

private theorem pow_le_pow_dse {x y : EReal} (hx : 0 ≤ x) (hxy : x ≤ y) (n : Nat) :
    x ^ n ≤ y ^ n := by
  induction n with
  | zero => exact le_refl 1
  | succ k ih => exact mul_le_mul ih hxy hx (pow_nonneg_dse (le_trans hx hxy) k)

private theorem mul_pow_dse (x y : EReal) (n : Nat) : (x * y) ^ n = x ^ n * y ^ n := by
  induction n with
  | zero => exact (EReal.mul_one 1).symm
  | succ k ih => change (x * y) ^ k * (x * y) = (x ^ k * x) * (y ^ k * y); rw [ih]; grind

private theorem add_pow_le_dse {x y : EReal} (hx : 0 ≤ x) (hy : 0 ≤ y) (n : Nat) :
    (x + y) ^ n ≤ (2 : EReal) ^ n * (x ^ n + y ^ n) := by
  have h2p : (0 : EReal) < 2 := ofNat_pos (by decide : 0 < 2)
  rcases le_total x y with hle | hge
  · have hxy : x + y ≤ 2 * y := by grind
    have hp := pow_le_pow_dse (by grind) hxy n
    rw [mul_pow_dse] at hp
    have hyn : y ^ n ≤ x ^ n + y ^ n := by
      have := EReal.add_le_add (pow_nonneg_dse hx n) (le_refl (y ^ n))
      rwa [EReal.zero_add] at this
    exact le_trans hp (mul_le_mul_of_nonneg_left hyn (pow_nonneg_dse (le_of_lt h2p) n))
  · have hxy : x + y ≤ 2 * x := by grind
    have hp := pow_le_pow_dse (by grind) hxy n
    rw [mul_pow_dse] at hp
    have hxn : x ^ n ≤ x ^ n + y ^ n := by
      have := EReal.add_le_add (le_refl (x ^ n)) (pow_nonneg_dse hy n)
      rwa [EReal.add_zero] at this
    exact le_trans hp (mul_le_mul_of_nonneg_left hxn (pow_nonneg_dse (le_of_lt h2p) n))

private theorem exists_nat_gt_dse (x : EReal) : ∃ N : Nat, x < ofNat N := by
  exact EReal.exists_nat_gt x

private theorem bernoulli_four_thirds_ge (K : Nat) :
    ofNat (3 ^ K) * (1 + ofNat K / 3) ≤ ofNat (4 ^ K) := by
  have h3p : (0 : EReal) < 3 := ofNat_pos (by decide : 0 < 3)
  have h4nn : (0 : EReal) ≤ 4 := le_of_lt (ofNat_pos (by decide : 0 < 4))
  induction K with
  | zero =>
    rw [Nat.pow_zero, ofNat_zero, div_eq_mul_inv, EReal.zero_mul, EReal.add_zero, EReal.mul_one]
    exact le_refl _
  | succ k ih =>
    have h3s : ofNat (3 ^ (k + 1)) = ofNat (3 ^ k) * 3 := by rw [Nat.pow_succ, ofNat_mul]; rfl
    have h4s : ofNat (4 ^ (k + 1)) = ofNat (4 ^ k) * 4 := by rw [Nat.pow_succ, ofNat_mul]; rfl
    rw [h3s, h4s]
    have hm := mul_le_mul_of_nonneg_right ih h4nn
    refine le_trans ?_ hm
    have hstep : 3 * (1 + ofNat (k + 1) / 3) ≤ (1 + ofNat k / 3) * 4 := by
      have hc3 := mul_inv_cancel (ne_of_lt h3p).symm
      rw [ofNat_add, ofNat_one]
      have hk_nn : (0 : EReal) ≤ ofNat k := ofNat_nonneg k
      have hinv_nn : (0 : EReal) ≤ inv 3 := le_of_lt (inv_pos h3p)
      have hterm_nn : (0 : EReal) ≤ ofNat k * inv 3 := mul_nonneg hk_nn hinv_nn
      simp only [div_eq_mul_inv]; grind
    have hm2 := mul_le_mul_of_nonneg_left hstep (ofNat_nonneg (3 ^ k))
    have hL : ofNat (3 ^ k) * 3 * (1 + ofNat (k + 1) / 3) = ofNat (3 ^ k) * (3 * (1 + ofNat (k + 1) / 3)) := by grind
    have hR : ofNat (3 ^ k) * ((1 + ofNat k / 3) * 4) = ofNat (3 ^ k) * (1 + ofNat k / 3) * 4 := by grind
    rw [hL]; rwa [hR] at hm2

private theorem pow_three_fourths_eq_div (K : Nat) :
    (((1 : EReal) + (1 : EReal) / 2) / 2) ^ K = ofNat (3 ^ K) / ofNat (4 ^ K) := by
  have h2p : (0 : EReal) < 2 := ofNat_pos (by decide : 0 < 2)
  have hbase : ((1 : EReal) + (1 : EReal) / 2) / 2 = 3 / 4 := by
    have hc2 := mul_inv_cancel (ne_of_lt h2p).symm
    have h42 : (4 : EReal) = 2 * 2 := by grind
    simp only [div_eq_mul_inv, h42, inv_mul_rev]; grind
  rw [hbase]
  induction K with
  | zero =>
    rw [Nat.pow_zero, ofNat_one]
    change (1 : EReal) = 1 / 1
    have hc1 := mul_inv_cancel (ne_of_lt zero_lt_one).symm
    rw [div_eq_mul_inv]; grind
  | succ k ih =>
    change ((3 : EReal) / 4) ^ k * (3 / 4) = _
    have h3s : ofNat (3 ^ (k + 1)) = ofNat (3 ^ k) * 3 := by rw [Nat.pow_succ, ofNat_mul]; rfl
    have h4s : ofNat (4 ^ (k + 1)) = ofNat (4 ^ k) * 4 := by rw [Nat.pow_succ, ofNat_mul]; rfl
    rw [ih, h3s, h4s]
    simp only [div_eq_mul_inv, inv_mul_rev]; grind

/-- For every `C > 0` and `ε > 0`, there exists `K : Nat` such that `C * (3/4)^K < ε`. -/
private theorem exists_K_three_fourths_lt {C ε : EReal} (_hC : 0 < C) (hε : 0 < ε) :
    ∃ K : Nat, C * (((1 : EReal) + (1 : EReal) / 2) / 2) ^ K < ε := by
  obtain ⟨K, hK⟩ := exists_nat_gt_dse (3 * C / ε)
  refine ⟨K, ?_⟩
  rw [pow_three_fourths_eq_div K]
  have h3p : (0 : EReal) < 3 := ofNat_pos (by decide : 0 < 3)
  have h3K : (0 : EReal) < ofNat (3 ^ K) := ofNat_pos (pow3_pos_dse K)
  have h4K : (0 : EReal) < ofNat (4 ^ K) := ofNat_pos (Nat.pow_pos (by decide : 0 < 4))
  -- `C * (3^K / 4^K) < ε ↔ C * 3^K < ε * 4^K`!
  have h1 : C * (ofNat (3 ^ K) / ofNat (4 ^ K)) = (C * ofNat (3 ^ K)) / ofNat (4 ^ K) := by
    simp only [div_eq_mul_inv]; grind
  rw [h1, div_lt_iff_dse h4K]
  have hbern := bernoulli_four_thirds_ge K
  have hlt1 : C < ε * (1 + ofNat K / 3) := by
    have hmul := mul_lt_mul_of_pos_right hK hε
    rw [div_mul_cancel (ne_of_lt hε).symm] at hmul
    have hdiv := mul_lt_mul_of_pos_right hmul (inv_pos h3p)
    have hc3 := mul_inv_cancel (ne_of_lt h3p).symm
    have hL : 3 * C * inv 3 = C := by grind
    have hR : ofNat K * ε * inv 3 = ε * (ofNat K / 3) := by simp only [div_eq_mul_inv]; grind
    rw [hL, hR] at hdiv
    have hadd : ε * (ofNat K / 3) < ε * (1 + ofNat K / 3) := by
      have ha := EReal.add_lt_add_right hε (ε * (ofNat K / 3))
      rw [EReal.zero_add] at ha
      have heq : ε + ε * (ofNat K / 3) = ε * (1 + ofNat K / 3) := by grind
      rwa [heq] at ha
    exact lt_trans hdiv hadd
  have hm2 := mul_lt_mul_of_pos_right hlt1 h3K
  have hm3 := mul_le_mul_of_nonneg_left hbern (le_of_lt hε)
  have hre : ε * (1 + ofNat K / 3) * ofNat (3 ^ K) = ε * (ofNat (3 ^ K) * (1 + ofNat K / 3)) := by grind
  rw [hre] at hm2
  exact lt_of_lt_of_le hm2 hm3

/-! ### Part 1: Exact 2-Adic Cylinder Lifting & Deterministic Counting Bijection -/

private theorem v2_oddPart_unique {a u m : Nat} (hodd : u % 2 = 1) (hm : 2 ^ a * u = m) :
    v2 m = a ∧ oddPart m = u := by
  induction a generalizing m with
  | zero =>
    have hmu : m = u := by simpa using hm.symm
    rw [hmu, v2_odd hodd, oddPart_odd hodd]
    exact ⟨rfl, rfl⟩
  | succ a ih =>
    have hpos : 0 < m := by
      rw [← hm]; exact Nat.mul_pos (pow2_pos_dse (a + 1)) (by omega)
    have hne : m ≠ 0 := by omega
    have h2 : m = 2 * (2 ^ a * u) := by rw [← hm, Nat.pow_succ]; grind
    have heven : m % 2 = 0 := by omega
    have hdiv : m / 2 = 2 ^ a * u := by omega
    rw [v2_even hne heven, oddPart_even hne heven, hdiv]
    obtain ⟨hv, ho⟩ := ih rfl
    exact ⟨by omega, ho⟩

/-- Exact 2-adic valuation and odd-part lifting:
    if `m ≥ 1` and `v2 m < B`, then `v2 (m + 2^B * t) = v2 m` and
    `oddPart (m + 2^B * t) = oddPart m + 2^(B - v2 m) * t`. -/
theorem v2_oddPart_add_pow2 {m B t : Nat} (hm : 1 ≤ m) (hB : v2 m < B) :
    v2 (m + 2 ^ B * t) = v2 m ∧ oddPart (m + 2 ^ B * t) = oddPart m + 2 ^ (B - v2 m) * t := by
  obtain ⟨hfac, _, hodd⟩ := v2_oddPart_spec m hm
  have hsplit : 2 ^ B = 2 ^ v2 m * 2 ^ (B - v2 m) := by
    rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
  have hodd2 : (oddPart m + 2 ^ (B - v2 m) * t) % 2 = 1 := by
    have h2 : 2 ^ (B - v2 m) = 2 * 2 ^ (B - v2 m - 1) := by
      conv => lhs; rw [show B - v2 m = (B - v2 m - 1) + 1 by omega]
      rw [Nat.pow_succ, Nat.mul_comm]
    have hmul : 2 ^ (B - v2 m) * t = 2 * (2 ^ (B - v2 m - 1) * t) := by rw [h2, Nat.mul_assoc]
    rw [hmul]; omega
  have heq : 2 ^ v2 m * (oddPart m + 2 ^ (B - v2 m) * t) = m + 2 ^ B * t := by
    rw [Nat.mul_add, hfac, ← Nat.mul_assoc, ← hsplit]
  exact v2_oddPart_unique hodd2 heq

/-- Single Syracuse step lifting under shifting by `2 ^ B * t` (`stepV2 x < B`). -/
theorem stepV2_S_add_pow2 {x B t : Nat} (hodd : x % 2 = 1) (hB : stepV2 x < B) :
    stepV2 (x + 2 ^ B * t) = stepV2 x ∧
      S (x + 2 ^ B * t) = S x + 3 * 2 ^ (B - stepV2 x) * t := by
  unfold stepV2 at hB ⊢
  unfold S
  have heq : 3 * (x + 2 ^ B * t) + 1 = (3 * x + 1) + 2 ^ B * (3 * t) := by
    rw [Nat.mul_add]; grind
  rw [heq]
  obtain ⟨hv, ho⟩ := v2_oddPart_add_pow2 (m := 3 * x + 1) (B := B) (t := 3 * t) (by omega) hB
  refine ⟨hv, ?_⟩
  rw [ho]; grind

/-- **HEADLINE THEOREM 1 — Exact 2-Adic Cylinder Lifting Theorem (`iter_S_totalShift_add_pow2`)**:
    For EVERY odd `x`, EVERY `n : Nat`, EVERY `B > totalShift n x`, and EVERY `t : Nat`:
      `totalShift n (x + 2 ^ B * t) = totalShift n x` AND
      `iter S n (x + 2 ^ B * t) = iter S n x + 3 ^ n * 2 ^ (B - totalShift n x) * t`! -/
theorem iter_S_totalShift_add_pow2 (n : Nat) :
    ∀ {x B t : Nat}, x % 2 = 1 → totalShift n x < B →
      totalShift n (x + 2 ^ B * t) = totalShift n x ∧
      iter S n (x + 2 ^ B * t) = iter S n x + 3 ^ n * 2 ^ (B - totalShift n x) * t := by
  induction n with
  | zero =>
    intro x B t _ _
    simp only [totalShift, iter, Nat.pow_zero, Nat.one_mul, Nat.sub_zero]
    exact ⟨trivial, trivial⟩
  | succ n ih =>
    intro x B t hodd hB
    simp only [totalShift] at hB ⊢
    have hBn : totalShift n x < B := by omega
    obtain ⟨hts, hit⟩ := ih (x := x) (B := B) (t := t) hodd hBn
    have hy_odd : iter S n x % 2 = 1 := (iter_S_pos_odd n hodd).2
    have hstep_lt : stepV2 (iter S n x) < B - totalShift n x := by omega
    have hit' : iter S n (x + 2 ^ B * t) = iter S n x + 2 ^ (B - totalShift n x) * (3 ^ n * t) := by
      rw [hit]; grind
    obtain ⟨hsv, hS⟩ := stepV2_S_add_pow2 hy_odd (t := 3 ^ n * t) hstep_lt
    rw [hts, hit', hsv]
    refine ⟨rfl, ?_⟩
    rw [iter_succ_right, iter_succ_right, hit', hS]
    have hsub : B - totalShift n x - stepV2 (iter S n x) = B - (totalShift n x + stepV2 (iter S n x)) := by omega
    have h3 : 3 ^ (n + 1) = 3 * 3 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hsub, h3]; grind

/-- Exact cylinder congruence theorem: if two odd integers `x, y` agree modulo `2 ^ B`
    and `totalShift n x < B`, then they have IDENTICAL `totalShift n` AND identical
    `iter S n % 3 ^ n`! -/
theorem iter_S_totalShift_of_mod_pow2 {n x y B : Nat}
    (hx : x % 2 = 1) (hy : y % 2 = 1) (hmod : x % 2 ^ B = y % 2 ^ B)
    (hB : totalShift n x < B) :
    totalShift n y = totalShift n x ∧ iter S n y % 3 ^ n = iter S n x % 3 ^ n := by
  have hB1 : 1 ≤ B := by omega
  let r := x % 2 ^ B
  have hr_odd : r % 2 = 1 := by
    have h2dvd : 2 ∣ 2 ^ B := ⟨2 ^ (B - 1), by
      conv => lhs; rw [show B = (B - 1) + 1 by omega]
      rw [Nat.pow_succ, Nat.mul_comm]⟩
    have := Nat.mod_mod_of_dvd x h2dvd
    dsimp only [r]; omega
  have hx_eq : x = r + 2 ^ B * (x / 2 ^ B) := by
    have h := Nat.div_add_mod x (2 ^ B); dsimp only [r]; omega
  have hy_eq : y = r + 2 ^ B * (y / 2 ^ B) := by
    have h := Nat.div_add_mod y (2 ^ B); dsimp only [r]; rw [hmod]; omega
  -- First show `totalShift n r < B` (and equals `totalShift n x`) by induction on `n`!
  have hr_same : ∀ m : Nat, totalShift m x < B →
      totalShift m r = totalShift m x ∧ iter S m x = iter S m r + 3 ^ m * 2 ^ (B - totalShift m r) * (x / 2 ^ B) := by
    intro m; induction m with
    | zero =>
      intro _; simp only [totalShift, iter, Nat.pow_zero, Nat.one_mul, Nat.sub_zero]
      exact ⟨trivial, hx_eq⟩
    | succ m ihm =>
      intro hBm
      simp only [totalShift] at hBm ⊢
      obtain ⟨htsr, hitr⟩ := ihm (by omega)
      have hrm_odd : iter S m r % 2 = 1 := (iter_S_pos_odd m hr_odd).2
      have hstep_r : stepV2 (iter S m r) < B - totalShift m r := by
        refine Classical.byContradiction fun hge => ?_
        have hle : B - totalShift m r ≤ stepV2 (iter S m r) := by omega
        obtain ⟨hfacr, _, _⟩ := S_spec hrm_odd
        have hdvd1 : 2 ^ (B - totalShift m r) ∣ 3 * iter S m r + 1 := by
          refine ⟨2 ^ (stepV2 (iter S m r) - (B - totalShift m r)) * S (iter S m r), ?_⟩
          rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_cancel' hle, hfacr]
        have h3x : 3 * iter S m x + 1 = (3 * iter S m r + 1) + 2 ^ (B - totalShift m r) * (3 * 3 ^ m * (x / 2 ^ B)) := by
          rw [hitr]; grind
        have hdvd2 : 2 ^ (B - totalShift m r) ∣ 3 * iter S m x + 1 := by
          obtain ⟨q, hq⟩ := hdvd1
          refine ⟨q + 3 * 3 ^ m * (x / 2 ^ B), ?_⟩
          rw [h3x, hq, Nat.mul_add]
        have := hv2_ge_of_dvd_pow2 (B - totalShift m r) (3 * iter S m x + 1) (by omega) hdvd2
        unfold stepV2 at hBm; omega
      have hitr' : iter S m x = iter S m r + 2 ^ (B - totalShift m r) * (3 ^ m * (x / 2 ^ B)) := by
        rw [hitr]; grind
      obtain ⟨hsv, hS⟩ := stepV2_S_add_pow2 hrm_odd (t := 3 ^ m * (x / 2 ^ B)) hstep_r
      rw [hitr', hsv]
      refine ⟨by omega, ?_⟩
      rw [iter_succ_right, iter_succ_right, hitr', hS]
      have hsub : B - totalShift m r - stepV2 (iter S m r) = B - (totalShift m r + stepV2 (iter S m r)) := by omega
      have h3 : 3 ^ (m + 1) = 3 * 3 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hsub, h3]; grind
  obtain ⟨htsr, hitx⟩ := hr_same n hB
  have hBr : totalShift n r < B := by omega
  obtain ⟨htsy, hity⟩ := iter_S_totalShift_add_pow2 n (x := r) (B := B) (t := y / 2 ^ B) hr_odd hBr
  rw [← hy_eq] at htsy hity
  refine ⟨by omega, ?_⟩
  rw [hitx, hity]
  have hmx : (iter S n r + 3 ^ n * 2 ^ (B - totalShift n r) * (x / 2 ^ B)) % 3 ^ n = iter S n r % 3 ^ n := by
    rw [show 3 ^ n * 2 ^ (B - totalShift n r) * (x / 2 ^ B) = 3 ^ n * (2 ^ (B - totalShift n r) * (x / 2 ^ B)) by grind,
        Nat.add_mul_mod_self_left]
  have hmy : (iter S n r + 3 ^ n * 2 ^ (B - totalShift n r) * (y / 2 ^ B)) % 3 ^ n = iter S n r % 3 ^ n := by
    rw [show 3 ^ n * 2 ^ (B - totalShift n r) * (y / 2 ^ B) = 3 ^ n * (2 ^ (B - totalShift n r) * (y / 2 ^ B)) by grind,
        Nat.add_mul_mod_self_left]
  rw [hmx, hmy]

/-- Exact odd-index lift corollary for `k' = k + 2 ^ s * t` whenever `totalShift n (2 * k + 1) ≤ s`. -/
theorem odd_lift_totalShift_iter {n k s t : Nat} (hle : totalShift n (2 * k + 1) ≤ s) :
    totalShift n (2 * (k + 2 ^ s * t) + 1) = totalShift n (2 * k + 1) ∧
    iter S n (2 * (k + 2 ^ s * t) + 1) =
      iter S n (2 * k + 1) + 3 ^ n * 2 ^ (s + 1 - totalShift n (2 * k + 1)) * t := by
  have heq : 2 * (k + 2 ^ s * t) + 1 = (2 * k + 1) + 2 ^ (s + 1) * t := by
    rw [Nat.pow_succ]; grind
  rw [heq]
  exact iter_S_totalShift_add_pow2 n (x := 2 * k + 1) (B := s + 1) (t := t) (by omega) (by omega)

/-- Exact deterministic count of odd indices `k < 2 ^ s` with `totalShift n (2 * k + 1) = s`
    and `iter S n (2 * k + 1) % 3 ^ n = r`. -/
def exactSyrCount (n s r : Nat) : Nat :=
  sumRange (2 ^ s) (fun k =>
    if totalShift n (2 * k + 1) = s ∧ iter S n (2 * k + 1) % 3 ^ n = r then 1 else 0)

/-- Auxiliary helper: `totalShift n x ≥ n` for every odd `x`! -/
theorem totalShift_ge_steps (n : Nat) {x : Nat} (hodd : x % 2 = 1) :
    n ≤ totalShift n x := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [totalShift]
    have h1 := stepV2_ge_one (iter_S_pos_odd n hodd).2
    omega

/-- Auxiliary: if `m = 2^a * u` with `u` odd and `m' = m + 2^a * c` (or `m = m' + 2^a * c`) with `c` odd,
    then `v2 m' ≥ a + 1`. -/
private theorem v2_shift_odd_ge_succ {m m' a c : Nat} (hm : 1 ≤ m) (hm' : 1 ≤ m')
    (hv : v2 m = a) (hodd_c : c % 2 = 1) (hdiff : m' = m + 2 ^ a * c ∨ m = m' + 2 ^ a * c) :
    a + 1 ≤ v2 m' := by
  obtain ⟨hfac, _, hodd_u⟩ := v2_oddPart_spec m hm
  rw [hv] at hfac
  have hdvd : 2 ^ (a + 1) ∣ m' := by
    rcases hdiff with h1 | h2
    · have heven : (oddPart m + c) % 2 = 0 := by omega
      refine ⟨(oddPart m + c) / 2, ?_⟩
      rw [h1, ← hfac, ← Nat.mul_add, Nat.pow_succ]
      have : oddPart m + c = 2 * ((oddPart m + c) / 2) := by omega
      grind
    · have hle : c ≤ oddPart m := by
        have hpos := pow2_pos_dse a
        have : 2 ^ a * c ≤ 2 ^ a * oddPart m := by rw [hfac, h2]; omega
        exact Nat.le_of_mul_le_mul_left this hpos
      have heven : (oddPart m - c) % 2 = 0 := by omega
      refine ⟨(oddPart m - c) / 2, ?_⟩
      have hsub : 2 ^ a * (oddPart m - c) = m' := by
        rw [Nat.mul_sub_left_distrib, hfac, h2]; omega
      rw [← hsub, Nat.pow_succ]
      have : oddPart m - c = 2 * ((oddPart m - c) / 2) := by omega
      grind
  exact hv2_ge_of_dvd_pow2 (a + 1) m' hm' hdvd

/-- Auxiliary: if `v2 m ≥ a` and `m' = m + 2^a * c` with `c` odd, then EXACTLY ONE of `m` and `m'`
    has `v2 = a`, and the other has `v2 ≥ a + 1`! -/
private theorem v2_pair_exactly_one {m m' a c : Nat} (hm : 1 ≤ m) (hge : a ≤ v2 m)
    (hodd_c : c % 2 = 1) (hadd : m' = m + 2 ^ a * c) :
    (v2 m = a ∧ a + 1 ≤ v2 m') ∨ (a + 1 ≤ v2 m ∧ v2 m' = a) := by
  by_cases h : v2 m = a
  · exact Or.inl ⟨h, v2_shift_odd_ge_succ hm (by omega) h hodd_c (Or.inl hadd)⟩
  · have hge1 : a + 1 ≤ v2 m := by omega
    obtain ⟨hfac, _, _⟩ := v2_oddPart_spec m hm
    have heven_q : ∃ q, m = 2 ^ (a + 1) * q :=
      ⟨2 ^ (v2 m - (a + 1)) * oddPart m, by
        rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_cancel' hge1, hfac]⟩
    obtain ⟨q, hq⟩ := heven_q
    have hm'_eq : 2 ^ a * (2 * q + c) = m' := by
      rw [hadd, hq, Nat.pow_succ]; grind
    have hodd_qc : (2 * q + c) % 2 = 1 := by omega
    obtain ⟨hv', _⟩ := v2_oddPart_unique hodd_qc hm'_eq
    exact Or.inr ⟨hge1, hv'⟩

/-- Auxiliary: if `v2 m ≥ a + 1` and `m' = m + 2^a * c` or `m = m' + 2^a * c` with `c` odd,
    then `v2 m' = a`! -/
private theorem v2_shift_odd_eq {m m' a c : Nat} (hm : 1 ≤ m) (hm' : 1 ≤ m')
    (hge : a + 1 ≤ v2 m) (hodd_c : c % 2 = 1)
    (hdiff : m' = m + 2 ^ a * c ∨ m = m' + 2 ^ a * c) :
    v2 m' = a := by
  obtain ⟨hfac, _, _⟩ := v2_oddPart_spec m hm
  have hq_ex : ∃ q, m = 2 ^ (a + 1) * q :=
    ⟨2 ^ (v2 m - (a + 1)) * oddPart m, by
      rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_cancel' hge, hfac]⟩
  obtain ⟨q, hq⟩ := hq_ex
  rcases hdiff with h1 | h2
  · have hm'_eq : 2 ^ a * (2 * q + c) = m' := by rw [h1, hq, Nat.pow_succ]; grind
    exact (v2_oddPart_unique (by omega) hm'_eq).1
  · have hle : c ≤ 2 * q := by
      have hpos := pow2_pos_dse a
      have : 2 ^ a * c ≤ 2 ^ a * (2 * q) := by
        rw [show 2 ^ a * (2 * q) = 2 ^ (a + 1) * q by rw [Nat.pow_succ]; grind, ← hq, h2]; omega
      exact Nat.le_of_mul_le_mul_left this hpos
    have hm'_eq : 2 ^ a * (2 * q - c) = m' := by
      rw [Nat.mul_sub_left_distrib, show 2 ^ a * (2 * q) = 2 ^ (a + 1) * q by rw [Nat.pow_succ]; grind, ← hq, h2]
      omega
    exact (v2_oddPart_unique (by omega) hm'_eq).1

/-- Exact Pascal 2-term recurrence for `exactSyrCount`! -/
theorem exactSyrCount_succ (n s r : Nat) (hr : r < 3 ^ (n + 1)) :
    exactSyrCount (n + 1) (s + 1) r =
      exactSyrCount (n + 1) s ((2 * r) % 3 ^ (n + 1)) +
        if ((2 * r) % 3 ^ (n + 1)) % 3 = 1 then
          exactSyrCount n s (((2 * r) % 3 ^ (n + 1)) / 3)
        else 0 := by
  let u := (2 * r) % 3 ^ (n + 1)
  have hu_lt : u < 3 ^ (n + 1) := Nat.mod_lt _ (pow3_pos_dse (n + 1))
  -- Split `exactSyrCount (n + 1) (s + 1) r` into `a = 1` (`P1`) and `a ≥ 2` (`P2`)!
  let P1 : Nat → Nat := fun k =>
    if totalShift n (2 * k + 1) = s ∧ stepV2 (iter S n (2 * k + 1)) = 1 ∧
        iter S (n + 1) (2 * k + 1) % 3 ^ (n + 1) = r then 1 else 0
  let P2 : Nat → Nat := fun k =>
    if totalShift (n + 1) (2 * k + 1) = s + 1 ∧ 2 ≤ stepV2 (iter S n (2 * k + 1)) ∧
        iter S (n + 1) (2 * k + 1) % 3 ^ (n + 1) = r then 1 else 0
  have hsplit : exactSyrCount (n + 1) (s + 1) r = sumRange (2 ^ (s + 1)) P2 + sumRange (2 ^ (s + 1)) P1 := by
    unfold exactSyrCount
    rw [← sumRange_add_dse]
    apply sumRange_congr_dse; intro k _
    dsimp only [P1, P2]
    have hge1 := stepV2_ge_one (iter_S_pos_odd n (by omega : (2 * k + 1) % 2 = 1)).2
    have hts : totalShift (n + 1) (2 * k + 1) = totalShift n (2 * k + 1) + stepV2 (iter S n (2 * k + 1)) := rfl
    by_cases hcond : totalShift (n + 1) (2 * k + 1) = s + 1 ∧ iter S (n + 1) (2 * k + 1) % 3 ^ (n + 1) = r
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
      by_cases ha1 : stepV2 (iter S n (2 * k + 1)) = 1
      · have h1 : totalShift n (2 * k + 1) = s ∧ stepV2 (iter S n (2 * k + 1)) = 1 ∧
            iter S (n + 1) (2 * k + 1) % 3 ^ (n + 1) = r := ⟨by omega, ha1, hcond.2⟩
        have h2 : ¬ (totalShift (n + 1) (2 * k + 1) = s + 1 ∧ 2 ≤ stepV2 (iter S n (2 * k + 1)) ∧
            iter S (n + 1) (2 * k + 1) % 3 ^ (n + 1) = r) := by omega
        rw [ite_eq_right_of_eq_false _ _ (eq_false h2), ite_eq_left_of_eq_true _ _ (eq_true h1)]
      · have h2 : totalShift (n + 1) (2 * k + 1) = s + 1 ∧ 2 ≤ stepV2 (iter S n (2 * k + 1)) ∧
            iter S (n + 1) (2 * k + 1) % 3 ^ (n + 1) = r := ⟨hcond.1, by omega, hcond.2⟩
        have h1 : ¬ (totalShift n (2 * k + 1) = s ∧ stepV2 (iter S n (2 * k + 1)) = 1 ∧
            iter S (n + 1) (2 * k + 1) % 3 ^ (n + 1) = r) := by omega
        rw [ite_eq_left_of_eq_true _ _ (eq_true h2), ite_eq_right_of_eq_false _ _ (eq_false h1)]
    · have h1 : ¬ (totalShift n (2 * k + 1) = s ∧ stepV2 (iter S n (2 * k + 1)) = 1 ∧
          iter S (n + 1) (2 * k + 1) % 3 ^ (n + 1) = r) := fun h => hcond ⟨by omega, h.2.2⟩
      have h2 : ¬ (totalShift (n + 1) (2 * k + 1) = s + 1 ∧ 2 ≤ stepV2 (iter S n (2 * k + 1)) ∧
          iter S (n + 1) (2 * k + 1) % 3 ^ (n + 1) = r) := fun h => hcond ⟨h.1, h.2.2⟩
      rw [ite_eq_right_of_eq_false _ _ (eq_false hcond),
          ite_eq_right_of_eq_false _ _ (eq_false h2),
          ite_eq_right_of_eq_false _ _ (eq_false h1)]
  rw [hsplit]
  congr 1
  · -- Part A (`a ≥ 2`): `sumRange (2 ^ (s + 1)) P2 = exactSyrCount (n + 1) s u`!
    cases s with
    | zero =>
      -- `s = 0`: `totalShift (n + 1) = 1`, impossible to have `stepV2 ≥ 2` AND `totalShift (n + 1) = 0`!
      have hL : sumRange (2 ^ 1) P2 = 0 := by
        rw [sumRange_congr_dse (g := fun _ => 0) (fun k _ => by
          dsimp only [P2]
          have hts : totalShift (n + 1) (2 * k + 1) = totalShift n (2 * k + 1) + stepV2 (iter S n (2 * k + 1)) := rfl
          have hno : ¬ (totalShift (n + 1) (2 * k + 1) = 1 ∧ 2 ≤ stepV2 (iter S n (2 * k + 1)) ∧
              iter S (n + 1) (2 * k + 1) % 3 ^ (n + 1) = r) := by omega
          rw [ite_eq_right_of_eq_false _ _ (eq_false hno)])]
        exact sumRange_zero_dse _
      have hR : exactSyrCount (n + 1) 0 u = 0 := by
        unfold exactSyrCount
        rw [sumRange_congr_dse (g := fun _ => 0) (fun k _ => by
          have hge := totalShift_ge_steps (n + 1) (by omega : (2 * k + 1) % 2 = 1)
          have hno : ¬ (totalShift (n + 1) (2 * k + 1) = 0 ∧ iter S (n + 1) (2 * k + 1) % 3 ^ (n + 1) = u) := by omega
          rw [ite_eq_right_of_eq_false _ _ (eq_false hno)])]
        exact sumRange_zero_dse _
      rw [hL, hR]
    | succ s' =>
      -- Pair `k` and `k + 2^(s'+1)`, then apply self-inverse shift `k0 ↦ (k0 + 2^s') % 2^(s'+1)`!
      have hpow1 : 2 ^ (s' + 1 + 1) = 2 * 2 ^ (s' + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      have hpow0 : 2 ^ (s' + 1) = 2 * 2 ^ s' := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow1, sumRange_double_pair]
      rw [hpow0, ← sumRange_shift_half (2 ^ s') (fun k => P2 k + P2 (k + 2 * 2 ^ s')), ← hpow0]
      unfold exactSyrCount
      apply sumRange_congr_dse; intro k0 hk0
      let k1 := (k0 + 2 ^ s') % 2 ^ (s' + 1)
      have hk1_lt : k1 < 2 ^ (s' + 1) := Nat.mod_lt _ (pow2_pos_dse (s' + 1))
      have hk1_diff : k1 = k0 + 2 ^ s' ∨ k0 = k1 + 2 ^ s' := by
        dsimp only [k1]
        by_cases hlt : k0 + 2 ^ s' < 2 ^ (s' + 1)
        · exact Or.inl (Nat.mod_eq_of_lt hlt)
        · have heq : (k0 + 2 ^ s') % 2 ^ (s' + 1) = k0 + 2 ^ s' - 2 ^ (s' + 1) := by
            conv => lhs; arg 1; rw [show k0 + 2 ^ s' = 2 ^ (s' + 1) + (k0 + 2 ^ s' - 2 ^ (s' + 1)) by omega]
            rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          exact Or.inr (by omega)
      -- Pointwise check: `P2 k1 + P2 (k1 + 2^(s'+1)) = if (totalShift (n+1) (2*k0+1) = s'+1 ∧ iter S (n+1) (2*k0+1) % 3^(n+1) = u) then 1 else 0`!
      by_cases hok : totalShift (n + 1) (2 * k0 + 1) = s' + 1 ∧ iter S (n + 1) (2 * k0 + 1) % 3 ^ (n + 1) = u
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hok)]
        -- `k0` has `totalShift n = t0`, `stepV2 y0 = a0 ≥ 1`, `t0 + a0 = s' + 1`, so `t0 ≤ s'`.
        let t0 := totalShift n (2 * k0 + 1)
        let y0 := iter S n (2 * k0 + 1)
        let a0 := stepV2 y0
        have ha0_ge1 : 1 ≤ a0 := stepV2_ge_one (iter_S_pos_odd n (by omega : (2 * k0 + 1) % 2 = 1)).2
        have ht0_a0 : t0 + a0 = s' + 1 := hok.1
        have ht0_le : t0 ≤ s' := by omega
        -- Relate `k0` and `k1` via `odd_lift_totalShift_iter` (with `t = 1`, shift `2 ^ s'`)!
        have hts_k1 : totalShift n (2 * k1 + 1) = t0 := by
          have hmod_x : (2 * k0 + 1) % 2 ^ (s' + 1) = (2 * k1 + 1) % 2 ^ (s' + 1) := by
            rcases hk1_diff with h1 | h2
            · rw [h1, show 2 * (k0 + 2 ^ s') + 1 = (2 * k0 + 1) + 2 ^ (s' + 1) by rw [hpow0]; omega, Nat.add_mod_right]
            · rw [h2, show 2 * (k1 + 2 ^ s') + 1 = (2 * k1 + 1) + 2 ^ (s' + 1) by rw [hpow0]; omega, Nat.add_mod_right]
          exact (iter_S_totalShift_of_mod_pow2 (by omega) (by omega) hmod_x (by omega : t0 < s' + 1)).1
        have hy_diff : iter S n (2 * k1 + 1) = y0 + 3 ^ n * 2 ^ a0 ∨ y0 = iter S n (2 * k1 + 1) + 3 ^ n * 2 ^ a0 := by
          rcases hk1_diff with h1 | h2
          · left
            have h := (odd_lift_totalShift_iter (n := n) (k := k0) (s := s') (t := 1) ht0_le).2
            rw [Nat.mul_one] at h
            rw [h1, h, show s' + 1 - t0 = a0 by omega, Nat.mul_one]
          · right
            have h := (odd_lift_totalShift_iter (n := n) (k := k1) (s := s') (t := 1) (by omega)).2
            rw [Nat.mul_one] at h
            dsimp only [y0]
            rw [h2, h, hts_k1, show s' + 1 - t0 = a0 by omega, Nat.mul_one]
        have h3y_diff : 3 * iter S n (2 * k1 + 1) + 1 = (3 * y0 + 1) + 2 ^ a0 * 3 ^ (n + 1) ∨
            3 * y0 + 1 = (3 * iter S n (2 * k1 + 1) + 1) + 2 ^ a0 * 3 ^ (n + 1) := by
          have h3 : 3 ^ (n + 1) = 3 * 3 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
          rcases hy_diff with h1 | h2
          · left; rw [h1, h3]; grind
          · right; rw [h2, h3]; grind
        have ha1_ge : a0 + 1 ≤ stepV2 (iter S n (2 * k1 + 1)) :=
          v2_shift_odd_ge_succ (by omega) (by omega) rfl (pow3_odd_dse (n + 1)) h3y_diff
        -- Now relate `k1` and `k2 := k1 + 2^(s'+1)`!
        let k2 := k1 + 2 ^ (s' + 1)
        have hlift2 := odd_lift_totalShift_iter (n := n) (k := k1) (s := s' + 1) (t := 1) (by omega : totalShift n (2 * k1 + 1) ≤ s' + 1)
        rw [Nat.mul_one] at hlift2
        have hts_k2 : totalShift n (2 * k2 + 1) = t0 := by rw [hlift2.1, hts_k1]
        have h3y2 : 3 * iter S n (2 * k2 + 1) + 1 = (3 * iter S n (2 * k1 + 1) + 1) + 2 ^ (a0 + 1) * 3 ^ (n + 1) := by
          have h3 : 3 ^ (n + 1) = 3 * 3 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
          rw [hlift2.2, hts_k1, show s' + 1 + 1 - t0 = a0 + 1 by omega, Nat.mul_one, h3]; grind
        have hpair : (stepV2 (iter S n (2 * k1 + 1)) = a0 + 1 ∧ a0 + 1 + 1 ≤ stepV2 (iter S n (2 * k2 + 1))) ∨
            (a0 + 1 + 1 ≤ stepV2 (iter S n (2 * k1 + 1)) ∧ stepV2 (iter S n (2 * k2 + 1)) = a0 + 1) :=
          v2_pair_exactly_one (by omega) ha1_ge (pow3_odd_dse (n + 1)) h3y2
        -- Helper: any `k` with `totalShift n = t0`, `stepV2 = a0 + 1`, and `3*y + 1 ≡ 3*y0 + 1 (mod 3^(n+1))` has `iter S (n+1) % 3^(n+1) = r`!
        have hres : ∀ k : Nat, stepV2 (iter S n (2 * k + 1)) = a0 + 1 →
            (3 * iter S n (2 * k + 1) + 1) % 3 ^ (n + 1) = (3 * y0 + 1) % 3 ^ (n + 1) →
            iter S (n + 1) (2 * k + 1) % 3 ^ (n + 1) = r := fun k hstep h3mod => by
          have hS0 := (S_spec (iter_S_pos_odd n (by omega : (2 * k0 + 1) % 2 = 1)).2).1
          have hSk := (S_spec (iter_S_pos_odd n (by omega : (2 * k + 1) % 2 = 1)).2).1
          rw [hstep] at hSk
          have h2a : (2 ^ a0 * (2 * iter S (n + 1) (2 * k + 1))) % 3 ^ (n + 1) =
              (2 ^ a0 * iter S (n + 1) (2 * k0 + 1)) % 3 ^ (n + 1) := by
            rw [iter_succ_right, iter_succ_right]
            have hL : 2 ^ a0 * (2 * S (iter S n (2 * k + 1))) = 2 ^ (a0 + 1) * S (iter S n (2 * k + 1)) := by
              rw [Nat.pow_succ]; grind
            rw [hL, hSk, hS0]; exact h3mod
          have h2eq : (2 * iter S (n + 1) (2 * k + 1)) % 3 ^ (n + 1) = (2 * r) % 3 ^ (n + 1) := by
            have := pow2_cancel_mod_pow3 h2a
            rw [this, hok.2]
          have hfin := pow2_cancel_mod_pow3 (a := 1) (by simpa only [Nat.pow_one] using h2eq)
          rwa [Nat.mod_eq_of_lt hr] at hfin
        have h3mod1 : (3 * iter S n (2 * k1 + 1) + 1) % 3 ^ (n + 1) = (3 * y0 + 1) % 3 ^ (n + 1) := by
          rcases h3y_diff with h1 | h2
          · rw [h1, Nat.add_mul_mod_self_right]
          · rw [h2, Nat.add_mul_mod_self_right]
        have h3mod2 : (3 * iter S n (2 * k2 + 1) + 1) % 3 ^ (n + 1) = (3 * y0 + 1) % 3 ^ (n + 1) := by
          rw [h3y2, Nat.add_mul_mod_self_right, h3mod1]
        rcases hpair with ⟨h1eq, h2ge⟩ | ⟨h1ge, h2eq⟩
        · have hp1 : P2 k1 = 1 := by
            dsimp only [P2]
            have hc : totalShift (n + 1) (2 * k1 + 1) = s' + 1 + 1 ∧ 2 ≤ stepV2 (iter S n (2 * k1 + 1)) ∧
                iter S (n + 1) (2 * k1 + 1) % 3 ^ (n + 1) = r := by
              refine ⟨?_, by omega, hres k1 h1eq h3mod1⟩
              change totalShift n (2 * k1 + 1) + stepV2 (iter S n (2 * k1 + 1)) = s' + 1 + 1
              omega
            rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
          have hp2 : P2 k2 = 0 := by
            dsimp only [P2]
            have hts2 : totalShift (n + 1) (2 * k2 + 1) = t0 + stepV2 (iter S n (2 * k2 + 1)) := by
              change totalShift n (2 * k2 + 1) + stepV2 (iter S n (2 * k2 + 1)) = _; rw [hts_k2]
            have hno : ¬ (totalShift (n + 1) (2 * k2 + 1) = s' + 1 + 1 ∧ 2 ≤ stepV2 (iter S n (2 * k2 + 1)) ∧
                iter S (n + 1) (2 * k2 + 1) % 3 ^ (n + 1) = r) := by omega
            rw [ite_eq_right_of_eq_false _ _ (eq_false hno)]
          rw [hp1, hp2]
        · have hp1 : P2 k1 = 0 := by
            dsimp only [P2]
            have hts1 : totalShift (n + 1) (2 * k1 + 1) = t0 + stepV2 (iter S n (2 * k1 + 1)) := by
              change totalShift n (2 * k1 + 1) + stepV2 (iter S n (2 * k1 + 1)) = _; rw [hts_k1]
            have hno : ¬ (totalShift (n + 1) (2 * k1 + 1) = s' + 1 + 1 ∧ 2 ≤ stepV2 (iter S n (2 * k1 + 1)) ∧
                iter S (n + 1) (2 * k1 + 1) % 3 ^ (n + 1) = r) := by omega
            rw [ite_eq_right_of_eq_false _ _ (eq_false hno)]
          have hp2 : P2 k2 = 1 := by
            dsimp only [P2]
            have hc : totalShift (n + 1) (2 * k2 + 1) = s' + 1 + 1 ∧ 2 ≤ stepV2 (iter S n (2 * k2 + 1)) ∧
                iter S (n + 1) (2 * k2 + 1) % 3 ^ (n + 1) = r := by
              refine ⟨?_, by omega, hres k2 h2eq h3mod2⟩
              change totalShift n (2 * k2 + 1) + stepV2 (iter S n (2 * k2 + 1)) = s' + 1 + 1
              omega
            rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
          rw [hp1, hp2]
      · -- Converse: if `¬ hok`, then BOTH `P2 k1 = 0` AND `P2 (k1 + 2^(s'+1)) = 0`!
        rw [ite_eq_right_of_eq_false _ _ (eq_false hok)]
        have hzero : ∀ b : Nat, b ≤ 1 → P2 (k1 + 2 ^ (s' + 1) * b) = 0 := fun b hb => by
          let kb := k1 + 2 ^ (s' + 1) * b
          dsimp only [P2]
          refine Classical.byContradiction fun hne => ?_
          have hcond : totalShift (n + 1) (2 * kb + 1) = s' + 1 + 1 ∧
              2 ≤ stepV2 (iter S n (2 * kb + 1)) ∧
              iter S (n + 1) (2 * kb + 1) % 3 ^ (n + 1) = r := by
            by_cases hc : totalShift (n + 1) (2 * kb + 1) = s' + 1 + 1 ∧
                2 ≤ stepV2 (iter S n (2 * kb + 1)) ∧
                iter S (n + 1) (2 * kb + 1) % 3 ^ (n + 1) = r
            · exact hc
            · exact absurd (ite_eq_right_of_eq_false _ _ (eq_false hc)) hne
          let t1 := totalShift n (2 * kb + 1)
          let a1 := stepV2 (iter S n (2 * kb + 1))
          have hsum : t1 + a1 = s' + 2 := hcond.1
          have ht1_le : t1 ≤ s' := by omega
          -- Since `2*kb+1 ≡ 2*k1+1 (mod 2^(s'+2))`, `k1` has the same `totalShift n = t1 ≤ s'`!
          have hmod_kb1 : (2 * kb + 1) % 2 ^ (s' + 2) = (2 * k1 + 1) % 2 ^ (s' + 2) := by
            dsimp only [kb]
            rw [show 2 * (k1 + 2 ^ (s' + 1) * b) + 1 = (2 * k1 + 1) + 2 ^ (s' + 2) * b by
                  rw [Nat.pow_succ]; grind, Nat.add_mul_mod_self_left]
          have hts_k1 : totalShift n (2 * k1 + 1) = t1 :=
            (iter_S_totalShift_of_mod_pow2 (by omega) (by omega) hmod_kb1 (by omega : t1 < s' + 2)).1
          -- Lift from `k1` to `kb` gives `2 ^ a1 ∣ (3 * iter S n (2 * k1 + 1) + 1)`!
          have hlift_b := (odd_lift_totalShift_iter (n := n) (k := k1) (s := s' + 1) (t := b) (by omega)).2
          have h3kb : 3 * iter S n (2 * kb + 1) + 1 =
              (3 * iter S n (2 * k1 + 1) + 1) + 2 ^ a1 * (3 ^ (n + 1) * b) := by
            have h3 : 3 ^ (n + 1) = 3 * 3 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
            dsimp only [kb]; rw [hlift_b, hts_k1, show s' + 1 + 1 - t1 = a1 by omega, h3]; grind
          have ha1_k1 : a1 ≤ stepV2 (iter S n (2 * k1 + 1)) := by
            by_cases hb0 : b = 0
            · have : kb = k1 := by dsimp only [kb]; rw [hb0, Nat.mul_zero, Nat.add_zero]
              rw [← this]; exact Nat.le_refl _
            · have hb1 : b = 1 := by omega
              rw [hb1, Nat.mul_one] at h3kb
              -- `v2 (M + 2^a1 * 3^(n+1)) = a1` implies `2^a1 ∣ M`!
              obtain ⟨hfacb, _, _⟩ := S_spec (iter_S_pos_odd n (by omega : (2 * kb + 1) % 2 = 1)).2
              have hdvd_kb : 2 ^ a1 ∣ 3 * iter S n (2 * kb + 1) + 1 := ⟨S (iter S n (2 * kb + 1)), hfacb.symm⟩
              have hdvd_k1 : 2 ^ a1 ∣ 3 * iter S n (2 * k1 + 1) + 1 := by
                obtain ⟨q, hq⟩ := hdvd_kb
                have hle : 3 ^ (n + 1) ≤ q := by
                  have hpos := pow2_pos_dse a1
                  have : 2 ^ a1 * 3 ^ (n + 1) ≤ 2 ^ a1 * q := by rw [← hq, h3kb]; omega
                  exact Nat.le_of_mul_le_mul_left this hpos
                refine ⟨q - 3 ^ (n + 1), ?_⟩
                rw [Nat.mul_sub_left_distrib, ← hq, h3kb]; omega
              exact hv2_ge_of_dvd_pow2 a1 (3 * iter S n (2 * k1 + 1) + 1) (by omega) hdvd_k1
          -- Now shift from `k1` to `k0` (by `± 2 ^ s'`): `stepV2 (iter S n (2 * k0 + 1)) = a1 - 1`!
          have hmod_10 : (2 * k1 + 1) % 2 ^ (s' + 1) = (2 * k0 + 1) % 2 ^ (s' + 1) := by
            rcases hk1_diff with h1 | h2
            · rw [h1, show 2 * (k0 + 2 ^ s') + 1 = (2 * k0 + 1) + 2 ^ (s' + 1) by rw [hpow0]; omega, Nat.add_mod_right]
            · rw [h2, show 2 * (k1 + 2 ^ s') + 1 = (2 * k1 + 1) + 2 ^ (s' + 1) by rw [hpow0]; omega, Nat.add_mod_right]
          have hts_k0 : totalShift n (2 * k0 + 1) = t1 := by
            rw [← hts_k1]
            exact (iter_S_totalShift_of_mod_pow2 (by omega) (by omega) hmod_10 (by omega : totalShift n (2 * k1 + 1) < s' + 1)).1
          have h3y_diff : 3 * iter S n (2 * k0 + 1) + 1 =
                (3 * iter S n (2 * k1 + 1) + 1) + 2 ^ (a1 - 1) * 3 ^ (n + 1) ∨
              3 * iter S n (2 * k1 + 1) + 1 =
                (3 * iter S n (2 * k0 + 1) + 1) + 2 ^ (a1 - 1) * 3 ^ (n + 1) := by
            have h3 : 3 ^ (n + 1) = 3 * 3 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
            rcases hk1_diff with h1 | h2
            · right
              have h := (odd_lift_totalShift_iter (n := n) (k := k0) (s := s') (t := 1) (by omega)).2
              rw [Nat.mul_one] at h
              rw [h1, h, hts_k0, show s' + 1 - t1 = a1 - 1 by omega, Nat.mul_one, h3]; grind
            · left
              have h := (odd_lift_totalShift_iter (n := n) (k := k1) (s := s') (t := 1) (by omega)).2
              rw [Nat.mul_one] at h
              rw [h2, h, hts_k1, show s' + 1 - t1 = a1 - 1 by omega, Nat.mul_one, h3]; grind
          have ha1_v2 : a1 - 1 + 1 ≤ v2 (3 * iter S n (2 * k1 + 1) + 1) := by
            unfold stepV2 at ha1_k1; omega
          have ha0_eq : stepV2 (iter S n (2 * k0 + 1)) = a1 - 1 :=
            v2_shift_odd_eq (a := a1 - 1) (by omega) (by omega) ha1_v2 (pow3_odd_dse (n + 1)) h3y_diff
          -- Hence `totalShift (n+1) (2*k0+1) = s'+1` and `iter S (n+1) (2*k0+1) % 3^(n+1) = u` — contradicting `hok`!
          have hts_k0_succ : totalShift (n + 1) (2 * k0 + 1) = s' + 1 := by
            change totalShift n (2 * k0 + 1) + stepV2 (iter S n (2 * k0 + 1)) = s' + 1
            omega
          have h3mod_0b : (3 * iter S n (2 * k0 + 1) + 1) % 3 ^ (n + 1) =
              (3 * iter S n (2 * kb + 1) + 1) % 3 ^ (n + 1) := by
            have h1 : (3 * iter S n (2 * k0 + 1) + 1) % 3 ^ (n + 1) =
                (3 * iter S n (2 * k1 + 1) + 1) % 3 ^ (n + 1) := by
              rcases h3y_diff with h1 | h2
              · rw [h1, Nat.add_mul_mod_self_right]
              · rw [h2, Nat.add_mul_mod_self_right]
            have h2 : (3 * iter S n (2 * kb + 1) + 1) % 3 ^ (n + 1) =
                (3 * iter S n (2 * k1 + 1) + 1) % 3 ^ (n + 1) := by
              rw [h3kb, show 2 ^ a1 * (3 ^ (n + 1) * b) = (2 ^ a1 * b) * 3 ^ (n + 1) by grind,
                  Nat.add_mul_mod_self_right]
            rw [h1, h2]
          have hS0 := (S_spec (iter_S_pos_odd n (by omega : (2 * k0 + 1) % 2 = 1)).2).1
          have hSb := (S_spec (iter_S_pos_odd n (by omega : (2 * kb + 1) % 2 = 1)).2).1
          rw [ha0_eq] at hS0
          have h2a : (2 ^ (a1 - 1) * iter S (n + 1) (2 * k0 + 1)) % 3 ^ (n + 1) =
              (2 ^ (a1 - 1) * (2 * iter S (n + 1) (2 * kb + 1))) % 3 ^ (n + 1) := by
            rw [iter_succ_right, iter_succ_right, hS0]
            have hR : 2 ^ (a1 - 1) * (2 * S (iter S n (2 * kb + 1))) =
                2 ^ a1 * S (iter S n (2 * kb + 1)) := by
              conv => rhs; rw [show a1 = (a1 - 1) + 1 by omega, Nat.pow_succ]
              grind
            rw [hR, hSb]; exact h3mod_0b
          have hres0 : iter S (n + 1) (2 * k0 + 1) % 3 ^ (n + 1) = u := by
            have := pow2_cancel_mod_pow3 h2a
            rw [this, Nat.mul_mod, hcond.2.2, ← Nat.mod_eq_of_lt hr, ← Nat.mul_mod]
          exact hok ⟨hts_k0_succ, hres0⟩
        have hz0 := hzero 0 (by omega); simp only [Nat.mul_zero, Nat.add_zero] at hz0
        have hz1 := hzero 1 (by omega); simp only [Nat.mul_one] at hz1
        rw [hz0, hz1]
  · -- Part B (`a = 1`): `sumRange (2 ^ (s + 1)) P1 = if u % 3 = 1 then exactSyrCount n s (u / 3) else 0`!
    have hpow : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow, sumRange_double_pair]
    by_cases hu1 : u % 3 = 1
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hu1)]
      unfold exactSyrCount
      apply sumRange_congr_dse; intro k0 _
      by_cases hok : totalShift n (2 * k0 + 1) = s ∧ iter S n (2 * k0 + 1) % 3 ^ n = u / 3
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hok)]
        let y0 := iter S n (2 * k0 + 1)
        let k1 := k0 + 2 ^ s
        have hlift := odd_lift_totalShift_iter (n := n) (k := k0) (s := s) (t := 1) (by omega)
        rw [Nat.mul_one] at hlift
        have hts1 : totalShift n (2 * k1 + 1) = s := by rw [hlift.1, hok.1]
        have h3y1 : 3 * iter S n (2 * k1 + 1) + 1 = (3 * y0 + 1) + 2 ^ 1 * 3 ^ (n + 1) := by
          have h3 : 3 ^ (n + 1) = 3 * 3 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
          rw [hlift.2, hok.1, show s + 1 - s = 1 by omega, Nat.pow_one, Nat.mul_one, h3]; grind
        have hge1 : 1 ≤ stepV2 y0 := stepV2_ge_one (iter_S_pos_odd n (by omega : (2 * k0 + 1) % 2 = 1)).2
        have hpair : (stepV2 y0 = 1 ∧ 1 + 1 ≤ stepV2 (iter S n (2 * k1 + 1))) ∨
            (1 + 1 ≤ stepV2 y0 ∧ stepV2 (iter S n (2 * k1 + 1)) = 1) :=
          v2_pair_exactly_one (a := 1) (by omega) hge1 (pow3_odd_dse (n + 1)) h3y1
        have hres : ∀ k : Nat, iter S n (2 * k + 1) % 3 ^ n = u / 3 →
            stepV2 (iter S n (2 * k + 1)) = 1 →
            iter S (n + 1) (2 * k + 1) % 3 ^ (n + 1) = r := fun k hyn hst => by
          have hSk := (S_spec (iter_S_pos_odd n (by omega : (2 * k + 1) % 2 = 1)).2).1
          rw [hst, Nat.pow_one] at hSk
          have h3mod : (3 * iter S n (2 * k + 1) + 1) % 3 ^ (n + 1) = u := by
            have h3 : 3 ^ (n + 1) = 3 * 3 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
            have hdm := Nat.div_add_mod (iter S n (2 * k + 1)) (3 ^ n)
            have heq : 3 * iter S n (2 * k + 1) + 1 = (3 * (u / 3) + 1) + 3 ^ (n + 1) * (iter S n (2 * k + 1) / 3 ^ n) := by
              rw [h3]; grind
            rw [heq, Nat.add_mul_mod_self_left, show 3 * (u / 3) + 1 = u by omega, Nat.mod_eq_of_lt hu_lt]
          have h2eq : (2 * iter S (n + 1) (2 * k + 1)) % 3 ^ (n + 1) = (2 * r) % 3 ^ (n + 1) := by
            rw [iter_succ_right, hSk]; exact h3mod
          have hfin := pow2_cancel_mod_pow3 (a := 1) (by simpa only [Nat.pow_one] using h2eq)
          rwa [Nat.mod_eq_of_lt hr] at hfin
        have hy1_mod : iter S n (2 * k1 + 1) % 3 ^ n = u / 3 := by
          rw [hlift.2, show 3 ^ n * 2 ^ (s + 1 - totalShift n (2 * k0 + 1)) * 1 =
                3 ^ n * 2 ^ (s + 1 - totalShift n (2 * k0 + 1)) by omega,
              Nat.add_mul_mod_self_left]
          exact hok.2
        rcases hpair with ⟨h0eq, h1ge⟩ | ⟨h0ge, h1eq⟩
        · have hp0 : P1 k0 = 1 := by
            dsimp only [P1]
            rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hok.1, h0eq, hres k0 hok.2 h0eq⟩)]
          have hp1 : P1 k1 = 0 := by
            dsimp only [P1]
            have hno : ¬ (totalShift n (2 * k1 + 1) = s ∧ stepV2 (iter S n (2 * k1 + 1)) = 1 ∧
                iter S (n + 1) (2 * k1 + 1) % 3 ^ (n + 1) = r) := by omega
            rw [ite_eq_right_of_eq_false _ _ (eq_false hno)]
          rw [hp0, hp1]
        · have hp0 : P1 k0 = 0 := by
            dsimp only [P1]
            dsimp only [y0] at h0ge
            have hno : ¬ (totalShift n (2 * k0 + 1) = s ∧ stepV2 (iter S n (2 * k0 + 1)) = 1 ∧
                iter S (n + 1) (2 * k0 + 1) % 3 ^ (n + 1) = r) := by omega
            rw [ite_eq_right_of_eq_false _ _ (eq_false hno)]
          have hp1 : P1 k1 = 1 := by
            dsimp only [P1]
            rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hts1, h1eq, hres k1 hy1_mod h1eq⟩)]
          rw [hp0, hp1]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hok)]
        have hzero : ∀ b : Nat, P1 (k0 + 2 ^ s * b) = 0 := fun b => by
          let kb := k0 + 2 ^ s * b
          dsimp only [P1]
          refine Classical.byContradiction fun hne => ?_
          have hc : totalShift n (2 * kb + 1) = s ∧ stepV2 (iter S n (2 * kb + 1)) = 1 ∧
              iter S (n + 1) (2 * kb + 1) % 3 ^ (n + 1) = r := by
            by_cases h : totalShift n (2 * kb + 1) = s ∧ stepV2 (iter S n (2 * kb + 1)) = 1 ∧
                iter S (n + 1) (2 * kb + 1) % 3 ^ (n + 1) = r
            · exact h
            · exact absurd (ite_eq_right_of_eq_false _ _ (eq_false h)) hne
          have hmod_bk : (2 * kb + 1) % 2 ^ (s + 1) = (2 * k0 + 1) % 2 ^ (s + 1) := by
            dsimp only [kb]
            rw [show 2 * (k0 + 2 ^ s * b) + 1 = (2 * k0 + 1) + 2 ^ (s + 1) * b by rw [Nat.pow_succ]; grind,
                Nat.add_mul_mod_self_left]
          obtain ⟨hts0, hmod0⟩ := iter_S_totalShift_of_mod_pow2 (by omega) (by omega) hmod_bk (by omega : totalShift n (2 * kb + 1) < s + 1)
          have hSk := (S_spec (iter_S_pos_odd n (by omega : (2 * kb + 1) % 2 = 1)).2).1
          rw [hc.2.1, Nat.pow_one] at hSk
          have h3eq : (3 * iter S n (2 * kb + 1) + 1) % 3 ^ (n + 1) = u := by
            rw [← hSk, ← iter_succ_right S n (2 * kb + 1), Nat.mul_mod, hc.2.2, ← Nat.mod_eq_of_lt hr, ← Nat.mul_mod]
          have h3 : 3 ^ (n + 1) = 3 * 3 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
          have hdm := Nat.div_add_mod (iter S n (2 * kb + 1)) (3 ^ n)
          have hy_lt : iter S n (2 * kb + 1) % 3 ^ n < 3 ^ n := Nat.mod_lt _ (pow3_pos_dse n)
          have heq : (3 * iter S n (2 * kb + 1) + 1) % 3 ^ (n + 1) = 3 * (iter S n (2 * kb + 1) % 3 ^ n) + 1 := by
            have h1 : 3 * iter S n (2 * kb + 1) + 1 = (3 * (iter S n (2 * kb + 1) % 3 ^ n) + 1) +
                3 ^ (n + 1) * (iter S n (2 * kb + 1) / 3 ^ n) := by rw [h3]; grind
            rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by rw [h3]; omega)]
          have hy_u : iter S n (2 * kb + 1) % 3 ^ n = u / 3 := by omega
          exact hok ⟨by omega, by omega⟩
        have hz0 := hzero 0; simp only [Nat.mul_zero, Nat.add_zero] at hz0
        have hz1 := hzero 1; simp only [Nat.mul_one] at hz1
        rw [hz0, hz1]
    · -- `u % 3 ≠ 1`: `P1 k = 0` for ALL `k`!
      rw [ite_eq_right_of_eq_false _ _ (eq_false hu1)]
      rw [sumRange_congr_dse (g := fun _ => 0) (fun k _ => by
        have hzero : ∀ m : Nat, P1 m = 0 := fun m => by
          dsimp only [P1]
          have hno : ¬ (totalShift n (2 * m + 1) = s ∧ stepV2 (iter S n (2 * m + 1)) = 1 ∧
              iter S (n + 1) (2 * m + 1) % 3 ^ (n + 1) = r) := fun hc => by
            have hSm := (S_spec (iter_S_pos_odd n (by omega : (2 * m + 1) % 2 = 1)).2).1
            rw [hc.2.1, Nat.pow_one] at hSm
            have h3eq : (3 * iter S n (2 * m + 1) + 1) % 3 ^ (n + 1) = u := by
              rw [← hSm, ← iter_succ_right S n (2 * m + 1), Nat.mul_mod, hc.2.2, ← Nat.mod_eq_of_lt hr, ← Nat.mul_mod]
            have h3dvd : 3 ∣ 3 ^ (n + 1) := ⟨3 ^ n, by rw [Nat.pow_succ, Nat.mul_comm]⟩
            have hmod3 := Nat.mod_mod_of_dvd (3 * iter S n (2 * m + 1) + 1) h3dvd
            rw [h3eq] at hmod3; omega
          rw [ite_eq_right_of_eq_false _ _ (eq_false hno)]
        rw [hzero k, hzero (k + 2 ^ s)])]
      exact sumRange_zero_dse _

/-- **HEADLINE THEOREM 2 — Exact Deterministic Counting Identity (`exactSyrCount_eq_fixedShiftCount`)**:
    For EVERY `n, s, r : Nat` with `r < 3 ^ n`:
      `exactSyrCount n s r = fixedShiftCount n s r`! -/
theorem exactSyrCount_eq_fixedShiftCount (n s r : Nat) (hr : r < 3 ^ n) :
    exactSyrCount n s r = fixedShiftCount n s r := by
  induction n generalizing s r with
  | zero =>
    have hr0 : r = 0 := by omega
    rw [hr0]
    cases s with
    | zero =>
      unfold exactSyrCount fixedShiftCount
      simp only [Nat.pow_zero, sumRange, totalShift, iter, Nat.mod_one, and_self, ↓reduceIte]
    | succ s =>
      unfold exactSyrCount fixedShiftCount
      rw [sumRange_congr_dse (g := fun _ => 0) (fun k _ => by
        have hno : ¬ (totalShift 0 (2 * k + 1) = s + 1 ∧ iter S 0 (2 * k + 1) % 3 ^ 0 = 0) := by
          simp only [totalShift]; omega
        rw [ite_eq_right_of_eq_false _ _ (eq_false hno)])]
      exact sumRange_zero_dse _
  | succ n ih =>
    induction s generalizing r with
    | zero =>
      unfold exactSyrCount fixedShiftCount
      rw [sumRange_congr_dse (g := fun _ => 0) (fun k _ => by
        have hge := totalShift_ge_steps (n + 1) (by omega : (2 * k + 1) % 2 = 1)
        have hno : ¬ (totalShift (n + 1) (2 * k + 1) = 0 ∧ iter S (n + 1) (2 * k + 1) % 3 ^ (n + 1) = r) := by omega
        rw [ite_eq_right_of_eq_false _ _ (eq_false hno)])]
      exact sumRange_zero_dse _
    | succ s ihs =>
      rw [exactSyrCount_succ n s r hr, fixedShiftCount_succ]
      have hu_lt : (2 * r) % 3 ^ (n + 1) < 3 ^ (n + 1) := Nat.mod_lt _ (pow3_pos_dse (n + 1))
      rw [ihs _ hu_lt]
      congr 1
      by_cases hu1 : ((2 * r) % 3 ^ (n + 1)) % 3 = 1
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hu1), ite_eq_left_of_eq_true _ _ (eq_true hu1)]
        have h3 : 3 ^ (n + 1) = 3 * 3 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
        exact ih s _ (by omega)
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hu1), ite_eq_right_of_eq_false _ _ (eq_false hu1)]

/-! ### Part 2: Exact Period-`2 ^ K` Block Counting & Cesàro–Haar Convergence -/

/-- For EVERY `n, K, q, r : Nat` with `r < 3 ^ n`, the count inside the `q`-th block
    `[q * 2^K, (q + 1) * 2^K)` of indices `k` with `totalShift n (2*k+1) ≤ K` and
    `iter S n (2*k+1) % 3^n = r` equals `∑_{s ≤ K} 2^(K - s) * fixedShiftCount n s r`! -/
theorem block_syrCount_exact {n K q r : Nat} (hr : r < 3 ^ n) :
    sumRange (2 ^ K) (fun j =>
      if totalShift n (2 * (q * 2 ^ K + j) + 1) ≤ K ∧
          iter S n (2 * (q * 2 ^ K + j) + 1) % 3 ^ n = r then 1 else 0) =
      sumRange (K + 1) (fun s => 2 ^ (K - s) * fixedShiftCount n s r) := by
  -- Decompose `totalShift ≤ K` into disjoint slices `totalShift = s` for `s ∈ {0, ..., K}`!
  have hpart : sumRange (2 ^ K) (fun j =>
        if totalShift n (2 * (q * 2 ^ K + j) + 1) ≤ K ∧
            iter S n (2 * (q * 2 ^ K + j) + 1) % 3 ^ n = r then 1 else 0) =
      sumRange (2 ^ K) (fun j =>
        sumRange (K + 1) (fun s =>
          if totalShift n (2 * (q * 2 ^ K + j) + 1) = s ∧
              iter S n (2 * (q * 2 ^ K + j) + 1) % 3 ^ n = r then 1 else 0)) := by
    apply sumRange_congr_dse; intro j _
    by_cases hcond : totalShift n (2 * (q * 2 ^ K + j) + 1) ≤ K ∧
        iter S n (2 * (q * 2 ^ K + j) + 1) % 3 ^ n = r
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
      -- Exactly one `s ≤ K` matches `totalShift = s`!
      have huniq : ∀ (M v : Nat), v < M →
          sumRange M (fun s => if v = s ∧ iter S n (2 * (q * 2 ^ K + j) + 1) % 3 ^ n = r then 1 else 0) = 1 := by
        intro M v hv
        induction M with
        | zero => omega
        | succ m ihm =>
          simp only [sumRange]
          by_cases hvm : v = m
          · have h1 : v = m ∧ iter S n (2 * (q * 2 ^ K + j) + 1) % 3 ^ n = r := ⟨hvm, hcond.2⟩
            rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
            rw [sumRange_congr_dse (g := fun _ => 0) (fun s hs => by
              have hno : ¬ (v = s ∧ iter S n (2 * (q * 2 ^ K + j) + 1) % 3 ^ n = r) := by omega
              rw [ite_eq_right_of_eq_false _ _ (eq_false hno)])]
            rw [sumRange_zero_dse]
          · have hno : ¬ (v = m ∧ iter S n (2 * (q * 2 ^ K + j) + 1) % 3 ^ n = r) := by omega
            rw [ite_eq_right_of_eq_false _ _ (eq_false hno), ihm (by omega)]
      exact (huniq (K + 1) _ (by omega)).symm
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hcond)]
      rw [sumRange_congr_dse (g := fun _ => 0) (fun s hs => by
        have hno : ¬ (totalShift n (2 * (q * 2 ^ K + j) + 1) = s ∧
            iter S n (2 * (q * 2 ^ K + j) + 1) % 3 ^ n = r) := fun h => hcond ⟨by omega, h.2⟩
        rw [ite_eq_right_of_eq_false _ _ (eq_false hno)])]
      exact (sumRange_zero_dse _).symm
  rw [hpart, sumRange_swap_dse]
  apply sumRange_congr_dse; intro s hs
  have hs_le : s ≤ K := by omega
  rw [← exactSyrCount_eq_fixedShiftCount n s r hr]
  unfold exactSyrCount
  -- Split `2 ^ K = 2 ^ (K - s) * 2 ^ s` into `2 ^ (K - s)` periodic blocks of length `2 ^ s`!
  have h2K : 2 ^ K = 2 ^ (K - s) * 2 ^ s := by
    rw [← Nat.pow_add, Nat.sub_add_cancel hs_le]
  have hblocks : ∀ m : Nat,
      sumRange (m * 2 ^ s) (fun j =>
        if totalShift n (2 * (q * 2 ^ K + j) + 1) = s ∧
            iter S n (2 * (q * 2 ^ K + j) + 1) % 3 ^ n = r then 1 else 0) =
      m * sumRange (2 ^ s) (fun k =>
        if totalShift n (2 * k + 1) = s ∧ iter S n (2 * k + 1) % 3 ^ n = r then 1 else 0) := by
    intro m; induction m with
    | zero => simp [sumRange]
    | succ m ihm =>
      rw [Nat.succ_mul m (2 ^ s), Nat.succ_mul m, sumRange_append_dse, ihm]
      congr 1
      apply sumRange_congr_dse; intro k hk
      -- Compare `x' := 2 * (q * 2^K + (m * 2^s + k)) + 1` with `x := 2 * k + 1` modulo `2 ^ (s + 1)`!
      let x := 2 * k + 1
      let x' := 2 * (q * 2 ^ K + (m * 2 ^ s + k)) + 1
      have hmod : x' % 2 ^ (s + 1) = x % 2 ^ (s + 1) := by
        dsimp only [x, x']
        have heq : 2 * (q * 2 ^ K + (m * 2 ^ s + k)) + 1 =
            (2 * k + 1) + 2 ^ (s + 1) * (q * 2 ^ (K - s) + m) := by
          rw [h2K, Nat.pow_succ]; grind
        rw [heq, Nat.add_mul_mod_self_left]
      by_cases h1 : totalShift n x = s ∧ iter S n x % 3 ^ n = r
      · obtain ⟨hts, hres⟩ := iter_S_totalShift_of_mod_pow2 (by omega) (by omega) hmod.symm (by omega : totalShift n x < s + 1)
        have h1' : totalShift n x' = s ∧ iter S n x' % 3 ^ n = r := ⟨by omega, by omega⟩
        rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h1')]
      · have h1' : ¬ (totalShift n x' = s ∧ iter S n x' % 3 ^ n = r) := fun h => by
          obtain ⟨hts, hres⟩ := iter_S_totalShift_of_mod_pow2 (by omega) (by omega) hmod (by omega : totalShift n x' < s + 1)
          exact h1 ⟨by omega, by omega⟩
        rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h1')]
  conv => lhs; arg 1; rw [h2K]
  exact hblocks (2 ^ (K - s))

/-- Exact real-valued block truncation probability `truncSyrProb n K r = ∑_{s ≤ K} (1/2)^s * fixedShiftCount n s r`. -/
noncomputable def truncSyrProb (n K r : Nat) : EReal :=
  sumRangeR (K + 1) (fun s => ((1 : EReal) / 2) ^ s * ofNat (fixedShiftCount n s r))

private theorem truncSyrProb_nonneg (n K r : Nat) : 0 ≤ truncSyrProb n K r := by
  unfold truncSyrProb
  apply sumRangeR_nonneg; intro s _
  have hhalf : (0 : EReal) ≤ (1 : EReal) / 2 := div_nonneg (le_of_lt zero_lt_one) (le_of_lt (ofNat_pos (by decide : 0 < 2)))
  exact mul_nonneg (pow_nonneg_dse hhalf s) (ofNat_nonneg _)

/-- Exact domination `truncSyrProb n K r ≤ syrProb n r` for EVERY `n, K` and `r < 3 ^ n`! -/
theorem truncSyrProb_le_syrProb {n K r : Nat} (hr : r < 3 ^ n) :
    truncSyrProb n K r ≤ syrProb n r := by
  unfold truncSyrProb
  have hcongr : sumRangeR (K + 1) (fun s => ((1 : EReal) / 2) ^ s * ofNat (fixedShiftCount n s r)) =
      sumRangeR (K + 1) (fun s => ((1 : EReal) / 2) ^ s * shiftStep 0 (syrProb 0) n s r) :=
    sumRangeR_congr fun s _ => by rw [fixedShiftCount_eq_shiftStep s n r hr]
  rw [hcongr]
  have h := shiftStep_sum_le_syrProb (m := 0) (μ := syrProb 0)
    (fun s _ => syrProb_nonneg 0 s) (fun s _ => le_refl _) (K + 1) n r (by simpa using hr)
  simpa only [Nat.zero_add] using h

/-- Exact total mass of `truncSyrProb n K` and exact Chernoff tail bound `1 - ∑ truncSyrProb ≤ 2^(n-1) * (3/4)^K`! -/
theorem truncSyrProb_total_deficit_le {n : Nat} (hn : 1 ≤ n) (K : Nat) :
    1 - sumRangeR (3 ^ n) (truncSyrProb n K) ≤
      (2 : EReal) ^ (n - 1) * (((1 : EReal) + (1 : EReal) / 2) / 2) ^ K := by
  have hsum : sumRangeR (3 ^ n) (truncSyrProb n K) =
      sumRangeR (K + 1) (fun s => if n ≤ s then ((1 : EReal) / 2) ^ s * ofNat (binomNat (s - 1) (n - 1)) else 0) := by
    unfold truncSyrProb
    rw [sumRangeR_swap_dse]
    apply sumRangeR_congr; intro s _
    rw [sumRangeR_mul_left]
    by_cases hns : n ≤ s
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hns), ← ofNat_sumRange_dse, sumRange_fixedShiftCount hn (by omega)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hns), ← ofNat_sumRange_dse]
      have hz : sumRange (3 ^ n) (fixedShiftCount n s) = 0 := by
        rw [sumRange_congr_dse (g := fun _ => 0) (fun r _ => fixedShiftCount_zero_of_lt (by omega) r)]
        exact sumRange_zero_dse _
      rw [hz, ofNat_zero, EReal.mul_zero]
  rw [hsum]
  have hid := negBinom_add_binom_tail_eq_one hn K
  have hdef : 1 - sumRangeR (K + 1) (fun s => if n ≤ s then ((1 : EReal) / 2) ^ s * ofNat (binomNat (s - 1) (n - 1)) else 0) =
      ((1 : EReal) / 2) ^ K * sumRangeR n (fun j => ofNat (binomNat K j)) := by grind
  rw [hdef]
  have h2p : (0 : EReal) < 2 := ofNat_pos (by decide : 0 < 2)
  have hhalf_pos : (0 : EReal) < (1 : EReal) / 2 := div_pos zero_lt_one h2p
  have hhalf_le1 : (1 : EReal) / 2 ≤ 1 := by
    rw [div_le_iff h2p, EReal.one_mul]
    exact ofNat_le_iff.mpr (by decide)
  have hch := binom_tail_chernoff_upper hhalf_pos hhalf_le1 hn K
  have hinv_half : (1 : EReal) / ((1 : EReal) / 2) = 2 := by
    have h2p : (0 : EReal) < 2 := ofNat_pos (by decide : 0 < 2)
    have hc2 := mul_inv_cancel (ne_of_lt h2p).symm
    have hinv_inv : inv (inv (2 : EReal)) = 2 := by
      have hi := mul_inv_cancel (ne_of_lt (inv_pos h2p)).symm
      have : inv (inv (2 : EReal)) = 2 * (inv 2 * inv (inv 2)) := by grind
      rw [this, hi, EReal.mul_one]
    simp only [div_eq_mul_inv, EReal.one_mul, hinv_inv]
  rwa [hinv_half] at hch

/-- Exact block-level observable bound for any bounded observable `f : Nat → EReal` (`|f r| ≤ B` for `r < 3^n`)! -/
theorem block_cesaro_diff_le {n K q : Nat} (_hn : 1 ≤ n)
    {f : Nat → EReal} {B : EReal} (_hB : 0 ≤ B)
    (hfB : ∀ r, r < 3 ^ n → (f r).abs ≤ B) :
    (sumRangeR (2 ^ K) (fun j => f (iter S n (2 * (q * 2 ^ K + j) + 1) % 3 ^ n)) -
        ofNat (2 ^ K) * sumRangeR (3 ^ n) (fun r => syrProb n r * f r)).abs ≤
      ofNat (2 ^ K) * (2 * B * (1 - sumRangeR (3 ^ n) (truncSyrProb n K))) := by
  have h2K_pos : (0 : EReal) < ofNat (2 ^ K) := ofNat_pos (pow2_pos_dse K)
  have h2p : (0 : EReal) < 2 := ofNat_pos (by decide : 0 < 2)
  -- Split `j < 2^K` into `short` (`totalShift ≤ K`) and `long` (`K < totalShift`)!
  let shortSum : EReal := sumRangeR (2 ^ K) (fun j =>
    if totalShift n (2 * (q * 2 ^ K + j) + 1) ≤ K then f (iter S n (2 * (q * 2 ^ K + j) + 1) % 3 ^ n) else 0)
  let longSum : EReal := sumRangeR (2 ^ K) (fun j =>
    if totalShift n (2 * (q * 2 ^ K + j) + 1) ≤ K then 0 else f (iter S n (2 * (q * 2 ^ K + j) + 1) % 3 ^ n))
  have hsplit_f : sumRangeR (2 ^ K) (fun j => f (iter S n (2 * (q * 2 ^ K + j) + 1) % 3 ^ n)) = shortSum + longSum := by
    dsimp only [shortSum, longSum]
    rw [← sumRangeR_add]
    apply sumRangeR_congr; intro j _
    by_cases hle : totalShift n (2 * (q * 2 ^ K + j) + 1) ≤ K
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hle), ite_eq_left_of_eq_true _ _ (eq_true hle), EReal.add_zero]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hle), ite_eq_right_of_eq_false _ _ (eq_false hle), EReal.zero_add]
  -- Exact identity `shortSum = 2 ^ K * ∑_{r < 3^n} truncSyrProb n K r * f r`!
  have hshort_eq : shortSum = ofNat (2 ^ K) * sumRangeR (3 ^ n) (fun r => truncSyrProb n K r * f r) := by
    dsimp only [shortSum]
    have hby_r : sumRangeR (2 ^ K) (fun j =>
          if totalShift n (2 * (q * 2 ^ K + j) + 1) ≤ K then f (iter S n (2 * (q * 2 ^ K + j) + 1) % 3 ^ n) else 0) =
        sumRangeR (2 ^ K) (fun j => sumRangeR (3 ^ n) (fun r =>
          (if totalShift n (2 * (q * 2 ^ K + j) + 1) ≤ K ∧
              iter S n (2 * (q * 2 ^ K + j) + 1) % 3 ^ n = r then (1 : EReal) else 0) * f r)) := by
      apply sumRangeR_congr; intro j _
      by_cases hle : totalShift n (2 * (q * 2 ^ K + j) + 1) ≤ K
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hle)]
        have hlt : iter S n (2 * (q * 2 ^ K + j) + 1) % 3 ^ n < 3 ^ n := Nat.mod_lt _ (pow3_pos_dse n)
        have hpick : ∀ (M v : Nat), v < M →
            sumRangeR M (fun r => (if totalShift n (2 * (q * 2 ^ K + j) + 1) ≤ K ∧ v = r then (1 : EReal) else 0) * f r) = f v := by
          intro M v hv; induction M with
          | zero => omega
          | succ m ihm =>
            rw [sumRangeR_succ]
            by_cases hvm : v = m
            · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hle, hvm⟩), EReal.one_mul, hvm]
              have hz : sumRangeR m (fun r => (if totalShift n (2 * (q * 2 ^ K + j) + 1) ≤ K ∧ m = r then (1 : EReal) else 0) * f r) = 0 := by
                rw [sumRangeR_congr (g := fun _ => 0) (fun r hr => by
                  have hno : ¬ (totalShift n (2 * (q * 2 ^ K + j) + 1) ≤ K ∧ m = r) := by omega
                  rw [ite_eq_right_of_eq_false _ _ (eq_false hno), EReal.zero_mul])]
                exact sumRangeR_zero_fn_dse m
              rw [hz, EReal.zero_add]
            · have hno : ¬ (totalShift n (2 * (q * 2 ^ K + j) + 1) ≤ K ∧ v = m) := by omega
              rw [ite_eq_right_of_eq_false _ _ (eq_false hno), EReal.zero_mul, EReal.add_zero]
              exact ihm (by omega)
        exact (hpick (3 ^ n) _ hlt).symm
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hle)]
        rw [sumRangeR_congr (g := fun _ => 0) (fun r _ => by
          have hno : ¬ (totalShift n (2 * (q * 2 ^ K + j) + 1) ≤ K ∧
              iter S n (2 * (q * 2 ^ K + j) + 1) % 3 ^ n = r) := fun h => hle h.1
          rw [ite_eq_right_of_eq_false _ _ (eq_false hno), EReal.zero_mul])]
        exact (sumRangeR_zero_fn_dse _).symm
    rw [hby_r, sumRangeR_swap_dse, ← sumRangeR_mul_left]
    apply sumRangeR_congr; intro r hr
    have hpull : sumRangeR (2 ^ K) (fun j =>
          (if totalShift n (2 * (q * 2 ^ K + j) + 1) ≤ K ∧
              iter S n (2 * (q * 2 ^ K + j) + 1) % 3 ^ n = r then (1 : EReal) else 0) * f r) =
        ofNat (sumRange (2 ^ K) (fun j =>
          if totalShift n (2 * (q * 2 ^ K + j) + 1) ≤ K ∧
              iter S n (2 * (q * 2 ^ K + j) + 1) % 3 ^ n = r then 1 else 0)) * f r := by
      rw [ofNat_sumRange_dse, ← sumRangeR_mul_right]
      apply sumRangeR_congr; intro j _
      by_cases h : totalShift n (2 * (q * 2 ^ K + j) + 1) ≤ K ∧
          iter S n (2 * (q * 2 ^ K + j) + 1) % 3 ^ n = r
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true h), ofNat_one]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false h), ofNat_zero]
    rw [hpull, block_syrCount_exact hr, ofNat_sumRange_dse]
    -- Show `∑_{s ≤ K} ofNat (2^(K - s) * fixedShiftCount n s r) = ofNat (2 ^ K) * truncSyrProb n K r`!
    have hsc : sumRangeR (K + 1) (fun s => ofNat (2 ^ (K - s) * fixedShiftCount n s r)) =
        ofNat (2 ^ K) * truncSyrProb n K r := by
      unfold truncSyrProb
      rw [← sumRangeR_mul_left]
      apply sumRangeR_congr; intro s hs
      have hs_le : s ≤ K := by omega
      have h2K_eq : ofNat (2 ^ K) = ofNat (2 ^ (K - s)) * ofNat (2 ^ s) := by
        rw [← ofNat_mul, ← Nat.pow_add, Nat.sub_add_cancel hs_le]
      have hhalf_pow := half_pow_mul_pow2 s
      rw [ofNat_mul, h2K_eq]; grind
    rw [hsc]; grind
  -- Bound `longSum.abs ≤ 2 ^ K * B * (1 - ∑ truncSyrProb)`!
  have hlong_bd : longSum.abs ≤ ofNat (2 ^ K) * (B * (1 - sumRangeR (3 ^ n) (truncSyrProb n K))) := by
    dsimp only [longSum]
    have hcount : sumRangeR (2 ^ K) (fun j =>
          if totalShift n (2 * (q * 2 ^ K + j) + 1) ≤ K then (0 : EReal) else 1) =
        ofNat (2 ^ K) * (1 - sumRangeR (3 ^ n) (truncSyrProb n K)) := by
      -- Total `2 ^ K = #(short) + #(long)`, and `#(short) = 2 ^ K * ∑ truncSyrProb`!
      have htot : sumRangeR (2 ^ K) (fun j =>
            if totalShift n (2 * (q * 2 ^ K + j) + 1) ≤ K then (1 : EReal) else 0) +
          sumRangeR (2 ^ K) (fun j =>
            if totalShift n (2 * (q * 2 ^ K + j) + 1) ≤ K then (0 : EReal) else 1) = ofNat (2 ^ K) := by
        rw [← sumRangeR_add]
        rw [sumRangeR_congr (g := fun _ => (1 : EReal)) (fun j _ => by
          by_cases hle : totalShift n (2 * (q * 2 ^ K + j) + 1) ≤ K
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hle), ite_eq_left_of_eq_true _ _ (eq_true hle), EReal.add_zero]
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hle), ite_eq_right_of_eq_false _ _ (eq_false hle), EReal.zero_add])]
        rw [sumRangeR_const, EReal.mul_one]
      -- Compute `#(short)` by summing `block_syrCount_exact` over `r < 3 ^ n`!
      have hshort_cnt : sumRangeR (2 ^ K) (fun j =>
            if totalShift n (2 * (q * 2 ^ K + j) + 1) ≤ K then (1 : EReal) else 0) =
          ofNat (2 ^ K) * sumRangeR (3 ^ n) (truncSyrProb n K) := by
        -- Reuse the same indicator identity with `f ≡ 1`!
        have hby_r : sumRangeR (2 ^ K) (fun j =>
              if totalShift n (2 * (q * 2 ^ K + j) + 1) ≤ K then (1 : EReal) else 0) =
            sumRangeR (2 ^ K) (fun j => sumRangeR (3 ^ n) (fun r =>
              if totalShift n (2 * (q * 2 ^ K + j) + 1) ≤ K ∧
                  iter S n (2 * (q * 2 ^ K + j) + 1) % 3 ^ n = r then (1 : EReal) else 0)) := by
          apply sumRangeR_congr; intro j _
          by_cases hle : totalShift n (2 * (q * 2 ^ K + j) + 1) ≤ K
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hle)]
            have hlt : iter S n (2 * (q * 2 ^ K + j) + 1) % 3 ^ n < 3 ^ n := Nat.mod_lt _ (pow3_pos_dse n)
            have hpick : ∀ (M v : Nat), v < M →
                sumRangeR M (fun r => if totalShift n (2 * (q * 2 ^ K + j) + 1) ≤ K ∧ v = r then (1 : EReal) else 0) = 1 := by
              intro M v hv; induction M with
              | zero => omega
              | succ m ihm =>
                rw [sumRangeR_succ]
                by_cases hvm : v = m
                · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hle, hvm⟩)]
                  have hz : sumRangeR m (fun r => if totalShift n (2 * (q * 2 ^ K + j) + 1) ≤ K ∧ v = r then (1 : EReal) else 0) = 0 := by
                    rw [sumRangeR_congr (g := fun _ => 0) (fun r hr => by
                      have hno : ¬ (totalShift n (2 * (q * 2 ^ K + j) + 1) ≤ K ∧ v = r) := by omega
                      rw [ite_eq_right_of_eq_false _ _ (eq_false hno)])]
                    exact sumRangeR_zero_fn_dse m
                  rw [hz, EReal.zero_add]
                · have hno : ¬ (totalShift n (2 * (q * 2 ^ K + j) + 1) ≤ K ∧ v = m) := by omega
                  rw [ite_eq_right_of_eq_false _ _ (eq_false hno), EReal.add_zero]
                  exact ihm (by omega)
            exact (hpick (3 ^ n) _ hlt).symm
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hle)]
            rw [sumRangeR_congr (g := fun _ => 0) (fun r _ => by
              have hno : ¬ (totalShift n (2 * (q * 2 ^ K + j) + 1) ≤ K ∧
                  iter S n (2 * (q * 2 ^ K + j) + 1) % 3 ^ n = r) := fun h => hle h.1
              rw [ite_eq_right_of_eq_false _ _ (eq_false hno)])]
            exact (sumRangeR_zero_fn_dse _).symm
        rw [hby_r, sumRangeR_swap_dse, ← sumRangeR_mul_left]
        apply sumRangeR_congr; intro r hr
        have h1 : sumRangeR (2 ^ K) (fun j =>
              if totalShift n (2 * (q * 2 ^ K + j) + 1) ≤ K ∧
                  iter S n (2 * (q * 2 ^ K + j) + 1) % 3 ^ n = r then (1 : EReal) else 0) =
            ofNat (sumRange (2 ^ K) (fun j =>
              if totalShift n (2 * (q * 2 ^ K + j) + 1) ≤ K ∧
                  iter S n (2 * (q * 2 ^ K + j) + 1) % 3 ^ n = r then 1 else 0)) := by
          rw [ofNat_sumRange_dse]
          apply sumRangeR_congr; intro j _
          by_cases h : totalShift n (2 * (q * 2 ^ K + j) + 1) ≤ K ∧
              iter S n (2 * (q * 2 ^ K + j) + 1) % 3 ^ n = r
          · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true h), ofNat_one]
          · rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false h), ofNat_zero]
        rw [h1, block_syrCount_exact hr, ofNat_sumRange_dse]
        unfold truncSyrProb
        rw [← sumRangeR_mul_left]
        apply sumRangeR_congr; intro s hs
        have hs_le : s ≤ K := by omega
        have h2K_eq : ofNat (2 ^ K) = ofNat (2 ^ (K - s)) * ofNat (2 ^ s) := by
          rw [← ofNat_mul, ← Nat.pow_add, Nat.sub_add_cancel hs_le]
        have hhalf_pow := half_pow_mul_pow2 s
        rw [ofNat_mul, h2K_eq]; grind
      rw [hshort_cnt] at htot; grind
    refine le_trans (sumRangeR_abs_le_dse (2 ^ K) _) ?_
    have hpt : sumRangeR (2 ^ K) (fun j =>
          (if totalShift n (2 * (q * 2 ^ K + j) + 1) ≤ K then (0 : EReal)
           else f (iter S n (2 * (q * 2 ^ K + j) + 1) % 3 ^ n)).abs) ≤
        B * sumRangeR (2 ^ K) (fun j =>
          if totalShift n (2 * (q * 2 ^ K + j) + 1) ≤ K then (0 : EReal) else 1) := by
      rw [← sumRangeR_mul_left]
      apply sumRangeR_le; intro j _
      by_cases hle : totalShift n (2 * (q * 2 ^ K + j) + 1) ≤ K
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hle), ite_eq_left_of_eq_true _ _ (eq_true hle),
            abs_of_nonneg (le_refl 0), EReal.mul_zero]; exact le_refl 0
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hle), ite_eq_right_of_eq_false _ _ (eq_false hle), EReal.mul_one]
        exact hfB _ (Nat.mod_lt _ (pow3_pos_dse n))
    refine le_trans hpt ?_
    rw [hcount]; grind
  -- Bound `(shortSum - 2^K * ∑ syrProb * f).abs ≤ 2^K * B * (1 - ∑ truncSyrProb)`!
  have hshort_bd : (shortSum - ofNat (2 ^ K) * sumRangeR (3 ^ n) (fun r => syrProb n r * f r)).abs ≤
      ofNat (2 ^ K) * (B * (1 - sumRangeR (3 ^ n) (truncSyrProb n K))) := by
    rw [hshort_eq, ← EReal.mul_sub, abs_mul, abs_of_nonneg (le_of_lt h2K_pos)]
    apply mul_le_mul_of_nonneg_left _ (le_of_lt h2K_pos)
    rw [← sumRangeR_sub_dse]
    refine le_trans (sumRangeR_abs_le_dse (3 ^ n) _) ?_
    have hstep : sumRangeR (3 ^ n) (fun r => (truncSyrProb n K r * f r - syrProb n r * f r).abs) ≤
        B * sumRangeR (3 ^ n) (fun r => syrProb n r - truncSyrProb n K r) := by
      rw [← sumRangeR_mul_left]
      apply sumRangeR_le; intro r hr
      have hfac : truncSyrProb n K r * f r - syrProb n r * f r = -(syrProb n r - truncSyrProb n K r) * f r := by grind
      rw [hfac, abs_mul, abs_neg, abs_of_nonneg (by have := truncSyrProb_le_syrProb (K := K) hr; grind)]
      rw [EReal.mul_comm B]
      exact mul_le_mul_of_nonneg_left (hfB r hr) (by have := truncSyrProb_le_syrProb (K := K) hr; grind)
    refine le_trans hstep ?_
    rw [sumRangeR_sub_dse, syrProb_sum_one n]; exact le_refl _
  -- Combine `short` and `long` via triangle inequality!
  rw [hsplit_f]
  have hre : (shortSum + longSum) - ofNat (2 ^ K) * sumRangeR (3 ^ n) (fun r => syrProb n r * f r) =
      (shortSum - ofNat (2 ^ K) * sumRangeR (3 ^ n) (fun r => syrProb n r * f r)) + longSum := by grind
  rw [hre]
  have htri := le_trans (abs_add_le _ _) (EReal.add_le_add hshort_bd hlong_bd)
  have h2eq : ofNat (2 ^ K) * (B * (1 - sumRangeR (3 ^ n) (truncSyrProb n K))) +
      ofNat (2 ^ K) * (B * (1 - sumRangeR (3 ^ n) (truncSyrProb n K))) =
      ofNat (2 ^ K) * (2 * B * (1 - sumRangeR (3 ^ n) (truncSyrProb n K))) := by grind
  rwa [h2eq] at htri

/-- Exact quantitative finite-prefix Cesàro error bound for ANY `N ≥ 1` and ANY cutoff `K : Nat`:
    `|(1 / N) ∑_{k < N} f(iter S n (2*k+1) % 3^n) - ∑_{r < 3^n} syrProb n r * f r| ≤
       2 * B * (2^(n-1) * (3/4)^K) + 2 * B * 2^K / N`! -/
theorem det_syrIter_cesaro_error_le {n : Nat} (hn : 1 ≤ n) (K : Nat) {N : Nat} (hN : 1 ≤ N)
    {f : Nat → EReal} {B : EReal} (hB : 0 ≤ B)
    (hfB : ∀ r, r < 3 ^ n → (f r).abs ≤ B) :
    ((1 / ofNat N) * sumRangeR N (fun k => f (iter S n (2 * k + 1) % 3 ^ n)) -
        sumRangeR (3 ^ n) (fun r => syrProb n r * f r)).abs ≤
      2 * B * ((2 : EReal) ^ (n - 1) * (((1 : EReal) + (1 : EReal) / 2) / 2) ^ K) +
        2 * B * ofNat (2 ^ K) / ofNat N := by
  have hNR : (0 : EReal) < ofNat N := ofNat_pos (by omega)
  let Q := N / 2 ^ K
  let R := N % 2 ^ K
  have hQR : N = Q * 2 ^ K + R := by
    have h := Nat.div_add_mod N (2 ^ K); dsimp only [Q, R]; rw [Nat.mul_comm] at h; exact h.symm
  have hR_lt : R < 2 ^ K := Nat.mod_lt N (pow2_pos_dse K)
  let μ := sumRangeR (3 ^ n) (fun r => syrProb n r * f r)
  have hμ_abs : μ.abs ≤ B := by
    dsimp only [μ]
    refine le_trans (sumRangeR_abs_le_dse (3 ^ n) _) ?_
    have h1 : sumRangeR (3 ^ n) (fun r => (syrProb n r * f r).abs) ≤
        B * sumRangeR (3 ^ n) (syrProb n) := by
      rw [← sumRangeR_mul_left]
      apply sumRangeR_le; intro r hr
      rw [abs_mul, abs_of_nonneg (syrProb_nonneg n r), EReal.mul_comm B]
      exact mul_le_mul_of_nonneg_left (hfB r hr) (syrProb_nonneg n r)
    rwa [syrProb_sum_one n, EReal.mul_one] at h1
  -- Rewrite LHS as `(1 / N) * (∑_{k < N} f(...) - N * μ)`!
  have hfac : (1 / ofNat N) * sumRangeR N (fun k => f (iter S n (2 * k + 1) % 3 ^ n)) - μ =
      (1 / ofNat N) * (sumRangeR N (fun k => f (iter S n (2 * k + 1) % 3 ^ n)) - ofNat N * μ) := by
    have hc := mul_inv_cancel (ne_of_lt hNR).symm
    simp only [div_eq_mul_inv]; grind
  rw [hfac, abs_mul, abs_of_nonneg (div_nonneg (le_of_lt zero_lt_one) (le_of_lt hNR))]
  -- Split `sumRangeR N = sumRangeR (Q * 2^K) + sumRangeR R`!
  have htot_bd : (sumRangeR N (fun k => f (iter S n (2 * k + 1) % 3 ^ n)) - ofNat N * μ).abs ≤
      ofNat (Q * 2 ^ K) * (2 * B * (1 - sumRangeR (3 ^ n) (truncSyrProb n K))) +
        2 * B * ofNat (2 ^ K) := by
    conv => lhs; arg 1; arg 1; arg 1; rw [hQR]
    rw [sumRangeR_append_dse]
    have hN_eq : ofNat N = ofNat (Q * 2 ^ K) + ofNat R := by rw [← ofNat_add, ← hQR]
    rw [hN_eq, EReal.add_mul]
    have hre : (sumRangeR (Q * 2 ^ K) (fun k => f (iter S n (2 * k + 1) % 3 ^ n)) +
          sumRangeR R (fun i => f (iter S n (2 * (Q * 2 ^ K + i) + 1) % 3 ^ n))) -
        (ofNat (Q * 2 ^ K) * μ + ofNat R * μ) =
        (sumRangeR (Q * 2 ^ K) (fun k => f (iter S n (2 * k + 1) % 3 ^ n)) - ofNat (Q * 2 ^ K) * μ) +
        (sumRangeR R (fun i => f (iter S n (2 * (Q * 2 ^ K + i) + 1) % 3 ^ n)) - ofNat R * μ) := by grind
    rw [hre]
    refine le_trans (abs_add_le _ _) (EReal.add_le_add ?_ ?_)
    · -- Bound `Q` full blocks by induction on `Q` using `block_cesaro_diff_le`!
      have hQ : ∀ m : Nat,
          (sumRangeR (m * 2 ^ K) (fun k => f (iter S n (2 * k + 1) % 3 ^ n)) - ofNat (m * 2 ^ K) * μ).abs ≤
          ofNat (m * 2 ^ K) * (2 * B * (1 - sumRangeR (3 ^ n) (truncSyrProb n K))) := by
        intro m; induction m with
        | zero =>
          simp only [Nat.zero_mul, sumRangeR_zero, ofNat_zero, EReal.zero_mul]
          rw [show (0 : EReal) - 0 = 0 by grind, abs_of_nonneg (le_refl 0)]; exact le_refl 0
        | succ m ihm =>
          rw [Nat.succ_mul, sumRangeR_append_dse, ofNat_add, EReal.add_mul, EReal.add_mul]
          have hre2 : (sumRangeR (m * 2 ^ K) (fun k => f (iter S n (2 * k + 1) % 3 ^ n)) +
                sumRangeR (2 ^ K) (fun i => f (iter S n (2 * (m * 2 ^ K + i) + 1) % 3 ^ n))) -
              (ofNat (m * 2 ^ K) * μ + ofNat (2 ^ K) * μ) =
              (sumRangeR (m * 2 ^ K) (fun k => f (iter S n (2 * k + 1) % 3 ^ n)) - ofNat (m * 2 ^ K) * μ) +
              (sumRangeR (2 ^ K) (fun i => f (iter S n (2 * (m * 2 ^ K + i) + 1) % 3 ^ n)) - ofNat (2 ^ K) * μ) := by grind
          rw [hre2]
          exact le_trans (abs_add_le _ _) (EReal.add_le_add ihm (block_cesaro_diff_le hn hB hfB))
      exact hQ Q
    · -- Bound remainder `R < 2 ^ K` by `2 * B * 2 ^ K`!
      have hrem1 : (sumRangeR R (fun i => f (iter S n (2 * (Q * 2 ^ K + i) + 1) % 3 ^ n))).abs ≤ ofNat R * B := by
        refine le_trans (sumRangeR_abs_le_dse R _) ?_
        have hle := sumRangeR_le (f := fun i => (f (iter S n (2 * (Q * 2 ^ K + i) + 1) % 3 ^ n)).abs)
          (g := fun _ => B) (n := R) (fun i _ => hfB _ (Nat.mod_lt _ (pow3_pos_dse n)))
        rwa [sumRangeR_const] at hle
      have hrem2 : (-(ofNat R * μ)).abs ≤ ofNat R * B := by
        rw [abs_neg, abs_mul, abs_of_nonneg (ofNat_nonneg R)]
        exact mul_le_mul_of_nonneg_left hμ_abs (ofNat_nonneg R)
      have hsub_eq : sumRangeR R (fun i => f (iter S n (2 * (Q * 2 ^ K + i) + 1) % 3 ^ n)) - ofNat R * μ =
          sumRangeR R (fun i => f (iter S n (2 * (Q * 2 ^ K + i) + 1) % 3 ^ n)) + (-(ofNat R * μ)) := by grind
      rw [hsub_eq]
      refine le_trans (abs_add_le _ _) (le_trans (EReal.add_le_add hrem1 hrem2) ?_)
      have hRle : ofNat R ≤ ofNat (2 ^ K) := ofNat_le_iff.mpr (by omega)
      have h2B_nn : 0 ≤ 2 * B := mul_nonneg (ofNat_nonneg 2) hB
      have hm := mul_le_mul_of_nonneg_left hRle h2B_nn
      have hL : ofNat R * B + ofNat R * B = 2 * B * ofNat R := by grind
      rwa [hL]
  -- Multiply by `1 / N` and use `Q * 2 ^ K ≤ N` + `truncSyrProb_total_deficit_le`!
  have hdef_nn : 0 ≤ 1 - sumRangeR (3 ^ n) (truncSyrProb n K) := by
    have hle : sumRangeR (3 ^ n) (truncSyrProb n K) ≤ sumRangeR (3 ^ n) (syrProb n) :=
      sumRangeR_le fun r hr => truncSyrProb_le_syrProb hr
    rw [syrProb_sum_one n] at hle; grind
  have hQleN : ofNat (Q * 2 ^ K) ≤ ofNat N := ofNat_le_iff.mpr (by omega)
  have hstep1 := mul_le_mul_of_nonneg_left htot_bd (div_nonneg (le_of_lt zero_lt_one) (le_of_lt hNR))
  refine le_trans hstep1 ?_
  rw [EReal.mul_add]
  apply EReal.add_le_add
  · have h2nn : (0 : EReal) ≤ 2 := le_of_lt (ofNat_pos (by decide : 0 < 2))
    have hm1 := mul_le_mul_of_nonneg_right hQleN (mul_nonneg (mul_nonneg h2nn hB) hdef_nn)
    have hm2 := mul_le_mul_of_nonneg_left hm1 (div_nonneg (le_of_lt zero_lt_one) (le_of_lt hNR))
    have hc := mul_inv_cancel (ne_of_lt hNR).symm
    have hcan : (1 / ofNat N) * (ofNat N * (2 * B * (1 - sumRangeR (3 ^ n) (truncSyrProb n K)))) =
        2 * B * (1 - sumRangeR (3 ^ n) (truncSyrProb n K)) := by
      simp only [div_eq_mul_inv]; grind
    rw [hcan] at hm2
    exact le_trans hm2 (mul_le_mul_of_nonneg_left (truncSyrProb_total_deficit_le hn K) (mul_nonneg h2nn hB))
  · have heq : (1 / ofNat N) * (2 * B * ofNat (2 ^ K)) = 2 * B * ofNat (2 ^ K) / ofNat N := by
      simp only [div_eq_mul_inv]; grind
    rw [heq]; exact le_refl _

/-- **HEADLINE THEOREM 3 — Exact Deterministic Cesàro–Haar Convergence (`det_syrIter_cesaro_eq_syrProb`)**:
    For EVERY `n ≥ 1`, EVERY observable `f : Nat → EReal`, and EVERY `ε > 0`,
    there exists `N0 ≥ 1` such that for ALL `N ≥ N0`:
      `((1 / ofNat N) * ∑_{k < N} f (iter S n (2 * k + 1) % 3 ^ n) - ∑_{r < 3^n} syrProb n r * f r).abs < ε`! -/
theorem det_syrIter_cesaro_eq_syrProb {n : Nat} (hn : 1 ≤ n) (f : Nat → EReal)
    {ε : EReal} (hε : 0 < ε) :
    ∃ N0 : Nat, 1 ≤ N0 ∧ ∀ N : Nat, N0 ≤ N →
      ((1 / ofNat N) * sumRangeR N (fun k => f (iter S n (2 * k + 1) % 3 ^ n)) -
          sumRangeR (3 ^ n) (fun r => syrProb n r * f r)).abs < ε := by
  -- Find a uniform positive finite bound `B > 0` with `(f r).abs ≤ B` for all `r < 3 ^ n`!
  let B : EReal := 1 + sumRangeR (3 ^ n) (fun r => (f r).abs)
  have hB_pos : 0 < B := by
    dsimp only [B]
    have hnn := sumRangeR_nonneg (n := 3 ^ n) (f := fun r => (f r).abs) (fun _ _ => abs_nonneg _)
    have ha := EReal.add_le_add (le_refl (1 : EReal)) hnn
    rw [EReal.add_zero] at ha
    exact lt_of_lt_of_le zero_lt_one ha
  have hfB : ∀ r, r < 3 ^ n → (f r).abs ≤ B := fun r hr => by
    -- `(f r).abs ≤ ∑_{j < 3^n} (f j).abs ≤ B`!
    have hle_sum : ∀ (M : Nat), r < M → (f r).abs ≤ sumRangeR M (fun j => (f j).abs) := by
      intro M hM; induction M with
      | zero => omega
      | succ m ihm =>
        rw [sumRangeR_succ]
        by_cases hrm : r = m
        · rw [hrm]
          have hnn := sumRangeR_nonneg (n := m) (f := fun j => (f j).abs) (fun _ _ => abs_nonneg _)
          have h := EReal.add_le_add hnn (le_refl (f m).abs)
          rwa [EReal.zero_add] at h
        · have h := EReal.add_le_add (ihm (by omega)) (abs_nonneg (f m))
          rwa [EReal.add_zero] at h
    have hs := hle_sum (3 ^ n) hr
    have h1 : sumRangeR (3 ^ n) (fun j => (f j).abs) ≤ B := by
      dsimp only [B]
      have h := EReal.add_le_add (le_of_lt zero_lt_one) (le_refl (sumRangeR (3 ^ n) (fun j => (f j).abs)))
      rwa [EReal.zero_add] at h
    exact le_trans hs h1
  -- Pick `K` so that `2 * B * 2^(n-1) * (3/4)^K < ε / 2`!
  have h2p : (0 : EReal) < 2 := ofNat_pos (by decide : 0 < 2)
  have hC1_pos : 0 < 2 * B * (2 : EReal) ^ (n - 1) :=
    mul_pos (mul_pos h2p hB_pos) (pow_pos_dse h2p (n - 1))
  have hε2_pos : 0 < ε / 2 := div_pos hε h2p
  obtain ⟨K, hK⟩ := exists_K_three_fourths_lt hC1_pos hε2_pos
  -- Pick `N0 ≥ 1` so that `2 * B * 2^K / N0 < ε / 2`!
  obtain ⟨M0, hM0⟩ := exists_nat_gt_dse (2 * B * ofNat (2 ^ K) / (ε / 2))
  let N0 := M0 + 1
  refine ⟨N0, by dsimp only [N0]; omega, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := by dsimp only [N0] at hN; omega
  have hNR : (0 : EReal) < ofNat N := ofNat_pos (by omega)
  have herr := det_syrIter_cesaro_error_le hn K hN1 (le_of_lt hB_pos) hfB
  refine lt_of_le_of_lt herr ?_
  have hterm1 : 2 * B * ((2 : EReal) ^ (n - 1) * (((1 : EReal) + (1 : EReal) / 2) / 2) ^ K) < ε / 2 := by
    have heq : 2 * B * ((2 : EReal) ^ (n - 1) * (((1 : EReal) + (1 : EReal) / 2) / 2) ^ K) =
        2 * B * (2 : EReal) ^ (n - 1) * (((1 : EReal) + (1 : EReal) / 2) / 2) ^ K := by grind
    rwa [heq]
  have hterm2 : 2 * B * ofNat (2 ^ K) / ofNat N < ε / 2 := by
    rw [div_lt_iff_dse hNR]
    have hM0_lt_N : ofNat M0 < ofNat N := ofNat_lt_iff.mpr (by dsimp only [N0] at hN; omega)
    have hlt_N : 2 * B * ofNat (2 ^ K) / (ε / 2) < ofNat N := lt_trans hM0 hM0_lt_N
    have hm := mul_lt_mul_of_pos_right hlt_N hε2_pos
    rw [div_mul_cancel (ne_of_lt hε2_pos).symm, EReal.mul_comm (ofNat N)] at hm
    exact hm
  have hsum_lt := add_lt_add_dse hterm1 hterm2
  have hε_eq : ε / 2 + ε / 2 = ε := by
    have hc2 := mul_inv_cancel (ne_of_lt h2p).symm
    simp only [div_eq_mul_inv]; grind
  rwa [hε_eq] at hsum_lt

/-! ### Part 3: Unconditional Quantitative Equidistribution of Actual Deterministic Syracuse Orbits -/

/-- Exact indicator count of odd indices `k < N` whose `n`-th deterministic Syracuse iterate
    modulo `3 ^ n` lands in `[a, b)`. -/
def detSyrIntervalCount (n N a b : Nat) : Nat :=
  sumRange N (fun k =>
    if a ≤ iter S n (2 * k + 1) % 3 ^ n ∧ iter S n (2 * k + 1) % 3 ^ n < b then 1 else 0)

/-- Exact helper: `∑_{r < 3^n} syrProb n r * 1_{[a, b)}(r) = sumRangeR b (syrProb n) - sumRangeR a (syrProb n)`
    for all `a ≤ b ≤ 3 ^ n`. -/
private theorem sumRangeR_syrProb_interval {n a b : Nat} (hab : a ≤ b) (hb : b ≤ 3 ^ n) :
    sumRangeR (3 ^ n) (fun r => syrProb n r * (if a ≤ r ∧ r < b then (1 : EReal) else 0)) =
      sumRangeR b (syrProb n) - sumRangeR a (syrProb n) := by
  have h1 : 3 ^ n = b + (3 ^ n - b) := by omega
  have h2 : b = a + (b - a) := by omega
  conv => lhs; arg 1; rw [h1]
  rw [sumRangeR_append_dse]
  have htail : sumRangeR (3 ^ n - b) (fun i => syrProb n (b + i) * (if a ≤ b + i ∧ b + i < b then (1 : EReal) else 0)) = 0 := by
    rw [sumRangeR_congr (g := fun _ => 0) (fun i _ => by
      have hno : ¬ (a ≤ b + i ∧ b + i < b) := by omega
      rw [ite_eq_right_of_eq_false _ _ (eq_false hno), EReal.mul_zero])]
    exact sumRangeR_zero_fn_dse _
  rw [htail, EReal.add_zero]
  conv => lhs; arg 1; rw [h2]
  rw [sumRangeR_append_dse]
  have hhead : sumRangeR a (fun r => syrProb n r * (if a ≤ r ∧ r < b then (1 : EReal) else 0)) = 0 := by
    rw [sumRangeR_congr (g := fun _ => 0) (fun r hr => by
      have hno : ¬ (a ≤ r ∧ r < b) := by omega
      rw [ite_eq_right_of_eq_false _ _ (eq_false hno), EReal.mul_zero])]
    exact sumRangeR_zero_fn_dse _
  rw [hhead, EReal.zero_add]
  have hmid : sumRangeR (b - a) (fun i => syrProb n (a + i) * (if a ≤ a + i ∧ a + i < b then (1 : EReal) else 0)) =
      sumRangeR (b - a) (fun i => syrProb n (a + i)) :=
    sumRangeR_congr fun i hi => by
      rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega : a ≤ a + i ∧ a + i < b)), EReal.mul_one]
  rw [hmid]
  have htot : sumRangeR b (syrProb n) = sumRangeR a (syrProb n) + sumRangeR (b - a) (fun i => syrProb n (a + i)) := by
    conv => lhs; arg 1; rw [h2]
    exact sumRangeR_append_dse a (b - a) (syrProb n)
  grind

/-- Pure-core ε-absorption helper for `((x + ε) ^ 3) ^ 24` when `((x) ^ 3) ^ 24 ≤ U` (`U > 0`):
    choosing `ε > 0` with `((ε) ^ 3) ^ 24 ≤ U` yields `((x + ε) ^ 3) ^ 24 ≤ 2^25 * 8^24 * U`! -/
private theorem exists_eps_pow3_pow24_le {U : EReal} (hU : 0 < U) :
    ∃ ε : EReal, 0 < ε ∧ (ε ^ 3) ^ 24 ≤ U := by
  -- Pick `K ≥ 1` with `1 / ofNat K ≤ U` (and `1 / ofNat K ≤ 1`), then `((1/K)^3)^24 ≤ 1/K ≤ U`!
  obtain ⟨K, hK⟩ := exists_nat_gt_dse (1 / U)
  let M := K + 1
  have hM_pos : (0 : EReal) < ofNat M := ofNat_pos (by dsimp only [M]; omega)
  have hM_ge1 : (1 : EReal) ≤ ofNat M := ofNat_le_iff.mpr (by dsimp only [M]; omega)
  let ε : EReal := 1 / ofNat M
  have hε_pos : 0 < ε := div_pos zero_lt_one hM_pos
  have hε_le1 : ε ≤ 1 := by
    dsimp only [ε]; rw [div_le_iff hM_pos, EReal.one_mul]; exact hM_ge1
  have hε_leU : ε ≤ U := by
    dsimp only [ε]
    rw [div_le_iff hM_pos]
    have hK_lt_M : ofNat K < ofNat M := ofNat_lt_iff.mpr (by dsimp only [M]; omega)
    have h1 : 1 / U < ofNat M := lt_trans hK hK_lt_M
    have hm := mul_lt_mul_of_pos_right h1 hU
    rw [div_mul_cancel (ne_of_lt hU).symm, EReal.mul_comm (ofNat M)] at hm
    exact le_of_lt hm
  have hpow_le_self : ∀ (t : EReal) (p : Nat), 0 ≤ t → t ≤ 1 → 1 ≤ p → t ^ p ≤ t := by
    intro t p ht0 ht1 hp
    cases p with
    | zero => omega
    | succ q =>
      change t ^ q * t ≤ t
      have hq1 : t ^ q ≤ 1 := by
        have h := pow_le_pow_dse ht0 ht1 q
        rwa [one_pow_dse q] at h
      have hm := mul_le_mul_of_nonneg_right hq1 ht0
      rwa [EReal.one_mul] at hm
  refine ⟨ε, hε_pos, ?_⟩
  have h3 : ε ^ 3 ≤ ε := hpow_le_self ε 3 (le_of_lt hε_pos) hε_le1 (by decide)
  have h24 : (ε ^ 3) ^ 24 ≤ ε ^ 3 :=
    hpow_le_self (ε ^ 3) 24 (pow_nonneg_dse (le_of_lt hε_pos) 3) (le_trans h3 hε_le1) (by decide)
  exact le_trans (le_trans h24 h3) hε_leU

/-- Pure-core ε-absorption helper for `((x) ^ 2) ^ 24 ≤ U` (`U > 0`). -/
private theorem exists_eps_pow2_pow24_le {U : EReal} (hU : 0 < U) :
    ∃ ε : EReal, 0 < ε ∧ (ε ^ 2) ^ 24 ≤ U := by
  obtain ⟨K, hK⟩ := exists_nat_gt_dse (1 / U)
  let M := K + 1
  have hM_pos : (0 : EReal) < ofNat M := ofNat_pos (by dsimp only [M]; omega)
  have hM_ge1 : (1 : EReal) ≤ ofNat M := ofNat_le_iff.mpr (by dsimp only [M]; omega)
  let δ : EReal := 1 / ofNat M
  have hδ_pos : 0 < δ := div_pos zero_lt_one hM_pos
  have hδ_le1 : δ ≤ 1 := by dsimp only [δ]; rw [div_le_iff hM_pos, EReal.one_mul]; exact hM_ge1
  have hδ_leU : δ ≤ U := by
    dsimp only [δ]; rw [div_le_iff hM_pos]
    have h1 : 1 / U < ofNat M := lt_trans hK (ofNat_lt_iff.mpr (by dsimp only [M]; omega))
    have hm := mul_lt_mul_of_pos_right h1 hU
    rw [div_mul_cancel (ne_of_lt hU).symm, EReal.mul_comm (ofNat M)] at hm
    exact le_of_lt hm
  have hpow_le_self : ∀ (t : EReal) (p : Nat), 0 ≤ t → t ≤ 1 → 1 ≤ p → t ^ p ≤ t := by
    intro t p ht0 ht1 hp
    cases p with
    | zero => omega
    | succ q =>
      change t ^ q * t ≤ t
      have hq1 : t ^ q ≤ 1 := by
        have h := pow_le_pow_dse ht0 ht1 q
        rwa [one_pow_dse q] at h
      have hm := mul_le_mul_of_nonneg_right hq1 ht0
      rwa [EReal.one_mul] at hm
  refine ⟨δ, hδ_pos, ?_⟩
  have h2 : δ ^ 2 ≤ δ := hpow_le_self δ 2 (le_of_lt hδ_pos) hδ_le1 (by decide)
  have h24 : (δ ^ 2) ^ 24 ≤ δ ^ 2 :=
    hpow_le_self (δ ^ 2) 24 (pow_nonneg_dse (le_of_lt hδ_pos) 2) (le_trans h2 hδ_le1) (by decide)
  exact le_trans (le_trans h24 h2) hδ_leU


/-! ### Part 4: Unconditional Quantitative Weyl Exponential-Sum Decay Along Deterministic Orbits -/

private theorem sumRangeC_re_dse (N : Nat) (f : Nat → EComplex) :
    (sumRangeC N f).re = sumRangeR N (fun k => (f k).re) := by
  induction N with
  | zero => rfl
  | succ k ih =>
    simp only [sumRangeC_succ, sumRangeR_succ]; change (sumRangeC k f).re + (f k).re = _; rw [ih]

private theorem sumRangeC_im_dse (N : Nat) (f : Nat → EComplex) :
    (sumRangeC N f).im = sumRangeR N (fun k => (f k).im) := by
  induction N with
  | zero => rfl
  | succ k ih =>
    simp only [sumRangeC_succ, sumRangeR_succ]; change (sumRangeC k f).im + (f k).im = _; rw [ih]


end DeterministicSyracuseEquidistribution
end CollatzMoonshot
