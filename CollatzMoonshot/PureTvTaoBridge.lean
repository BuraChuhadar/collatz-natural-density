import CollatzMoonshot.Basic
import CollatzMoonshot.BeyondKorecNaturalDensity
import CollatzMoonshot.DensityZero
import CollatzMoonshot.ElemLog
import CollatzMoonshot.ElemReal
import CollatzMoonshot.LogDensityTransport
import CollatzMoonshot.OrbitEnvelopeAndExcursionLLN
import CollatzMoonshot.ParityTransducer
import CollatzMoonshot.SubpolyDensityAndPhaseTransition
import CollatzMoonshot.Syracuse
import CollatzMoonshot.SyracuseEntropyCore
import CollatzMoonshot.SyracuseEntropyVanishing

/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

Module: CollatzMoonshot.PureTvTaoBridge
Pure core Lean 4 (zero Mathlib, zero sorry, zero native_decide, zero custom axioms,
zero set_option overrides).

**ORIGINAL PURE-TV GEOMETRIC-WINDOW CASCADE TO ALMOST-BOUNDED COLLATZ ORBITS**

Proves that Tao's landmark 2019 almost-bounded orbit theorem
  `∀ f : Nat → Nat, (∀ B, ∃ N0, ∀ n ≥ N0, B ≤ f n) →
     HasLogDensityZero (fun n => ∀ k, f n ≤ iter T k n)`
(and its exact standard-Collatz `3n+1 / n/2` counterpart) follows **purely from dyadic
3-adic total-variation summability** of the untilted Syracuse measure `syrProb`:
  `DyadicTvSummable : ∀ ε > 0, ∃ J0, ∀ J ≥ J0, ∑_{j=J0}^{J-1} syrTV (2^j) (2^(j+1)) < ε`
— with **ZERO Fourier analysis, ZERO complex numbers, ZERO renewal theory, and ZERO
first-passage random variables**!

Even **logarithmic dyadic decay** `syrTV m (2 * m) ≤ C / (log₂ m)^2` (exponentially weaker
than the super-polynomial `m^{-A}` oscillation decay required in Tao's 2019 paper!) or
**dyadic KL square-root summability** `∑_j √(syrKL (2^(j+1)) - syrKL (2^j)) < ∞` suffices.

## Architecture
1. **Part 1 (`syrTV`, Multi-Step Pinsker & Dyadic Summability Criteria)**:
   - Multi-step 3-adic total variation `syrTV m n := ∑_{u < 3^n} |syrProb n u - syrProb m (u % 3^m) / 3^(n-m)|`
     with exact marginal consistency `syrProb_marginal_iter`, triangle inequality `syrTV_triangle`,
     coarse-graining monotonicity `syrTV_mono_right`, and multi-step Pinsker
     `(syrTV m n)^2 ≤ 3 * (syrKL n - syrKL m)`.
   - Sufficient criteria: `polylog_tv_implies_dyadicTvSummable` and `dyadicKlSqrt_implies_dyadicTvSummable`.
2. **Part 2 (Exact 1-Step & `K`-Step Syracuse Weighted-Harmonic Pushforward)**:
   - 5-line geometric unfolding of `syrProb_two_term` (`syrProb_geom_sum_le`).
   - Exact 1-step & `K`-step harmonic pushforward `syr_K_pushforward_le`:
     for every `n, K, Ymin ≥ 2` and nonneg `F`, pushing `syrDens n x / x` forward by `iter S K`
     produces `≤ (1 + 1 / Ymin)^K * syrDens (n + K) y / y` directly!
3. **Part 3 (Constructive CRT Block Averaging, `totalShift` ↔ `oddCount`, & Chebyshev Tails)**:
   - Explicit CRT bijection on `[0, 2^L * 3^n)` using `inv2Mod (3^n)` (zero `Nat.gcd`).
   - Exact equivalence `totalShift K x < L ↔ K + 1 ≤ oddCount L x` for odd `x ≥ 1`.
   - Bijection `oddCount` ↔ `popCount` via `ParityTransducer.invertParity`, lifting
     `popCount_chebyshev_lt` / `_ge` to `oddCount` and `totalShift` tails.
   - Universal 5-line dyadic-shell periodic harmonic bound `shell_periodic_harm_le`.
4. **Part 4 (Pure-`Nat` Geometric-Window Cascade & Unweighted Lift)**:
   - Dyadic-window weighted harmonic density `rho B n u w` on `[2^u, 2^(u+w))`.
   - Base-band elimination (`rho_base_band_le`), inductive `K = u / 32` step (`rho_step_le`),
     and `Nat.strongRecOn` uniform cascade (`rho_uniform_bound`) with `127/128` geometric tiers.
   - Unweighted lift via `n = 0` (`syrDens 0 x = 1`) and tiling into `UniformBoundedOrbitMinTail`.
5. **Part 5 (Headline Almost-Bounded Orbit Theorems)**:
   - `dyadic_tv_summable_implies_uniform_tail`
   - `dyadic_tv_summable_implies_tao_almost_bounded`
   - `polylog_tv_decay_implies_tao_almost_bounded`
   - `dyadic_kl_summable_implies_tao_almost_bounded`
   - `dyadic_tv_summable_implies_std_collatz_almost_bounded`
-/


namespace CollatzMoonshot

open EReal

private theorem ptb_if_pos {c : Prop} [Decidable c] {α : Sort u} {a b : α} (h : c) :
    (if c then a else b) = a := by split; rfl; contradiction

private theorem ptb_if_neg {c : Prop} [Decidable c] {α : Sort u} {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by split; contradiction; rfl

private theorem ptb_window_expand (iw w a b r c : EReal) (hcan : w * iw = 1) :
    iw * ((1 + a) * ((w + b) * r) + w * c) =
      r + c + a * r + (b * iw) * r + a * (b * iw) * r := by
  have hiw : iw * w = 1 := by rw [mul_comm, hcan]
  have h1 : (w + b) * r = w * r + b * r := add_mul w b r
  have h2 : (1 + a) * (w * r + b * r) = (w * r + b * r) + a * (w * r + b * r) := by
    rw [add_mul, one_mul]
  have h3 : iw * (w * r) = r := by rw [← mul_assoc, hiw, one_mul]
  have h4 : iw * (b * r) = (b * iw) * r := by rw [← mul_assoc, mul_comm iw b]
  have h5 : iw * (w * c) = c := by rw [← mul_assoc, hiw, one_mul]
  have h6 : iw * (a * (w * r)) = a * r := by rw [← mul_assoc, mul_comm iw a, mul_assoc, h3]
  have h7 : iw * (a * (b * r)) = a * (b * iw) * r := by
    rw [← mul_assoc, mul_comm iw a, mul_assoc, h4, ← mul_assoc]
  rw [h1, h2, mul_add, mul_add, mul_add, mul_add, mul_add, h3, h4, h5, h6, h7]
  -- Goal: `r + b * iw * r + (a * r + a * (b * iw) * r) + c = r + c + a * r + b * iw * r + a * (b * iw) * r`
  have hsum : ∀ x1 x2 x3 x4 x5 : EReal,
      x1 + x2 + (x3 + x4) + x5 = x1 + x5 + x3 + x2 + x4 := fun x1 x2 x3 x4 x5 => by grind
  exact hsum r (b * iw * r) (a * r) (a * (b * iw) * r) c

private theorem ptb_cross_div_le {a b c d : EReal} (hb : 0 < b) (hd : 0 < d) (h : a * d ≤ c * b) :
    a * inv b ≤ c * inv d := by
  have hm := mul_le_mul_of_nonneg_right h (mul_nonneg (le_of_lt (inv_pos hb)) (le_of_lt (inv_pos hd)))
  have hc1 := mul_inv_cancel (ne_of_lt hb).symm
  have hc2 := mul_inv_cancel (ne_of_lt hd).symm
  have hL : a * d * (inv b * inv d) = a * inv b := by
    rw [mul_assoc a d, ← mul_assoc d (inv b) (inv d), mul_comm d (inv b), mul_assoc (inv b), hc2, mul_one]
  have hR : c * b * (inv b * inv d) = c * inv d := by
    rw [mul_assoc c b, ← mul_assoc b (inv b) (inv d), hc1, one_mul]
  rwa [hL, hR] at hm

private theorem ptb_mul2_swap (a b : EReal) : (a * b) * 2 = (a * 2) * b := by
  rw [mul_assoc, mul_comm b 2, ← mul_assoc]

private theorem ptb_mul2_swap4 (a b c d : EReal) : (a * b) * (c * d) * 2 = (a * c * 2) * b * d := by
  calc (a * b) * (c * d) * 2
      = a * (b * (c * d)) * 2 := by rw [mul_assoc a b]
    _ = a * (c * (b * d)) * 2 := by rw [← mul_assoc b c d, mul_comm b c, mul_assoc c b d]
    _ = (a * c) * ((b * d) * 2) := by rw [← mul_assoc a c, mul_assoc (a * c)]
    _ = (a * c) * (2 * (b * d)) := by rw [mul_comm (b * d) 2]
    _ = (a * c * 2) * b * d := by rw [← mul_assoc (a * c) 2, ← mul_assoc (a * c * 2) b d]

private theorem ptb_add_nonneg {a b : EReal} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h := add_le_add ha hb; rwa [zero_add] at h

private theorem ptb_three_quarters_le {ε : EReal} (hε : 0 < ε) :
    ε / 4 + ε / 4 + ε / 4 ≤ ε := by
  have h4c := mul_inv_cancel (by grind : (4 : EReal) ≠ 0)
  have h4p : (0 : EReal) < 4 := by grind
  have hinv_nn : (0 : EReal) ≤ inv 4 := le_of_lt (inv_pos h4p)
  have hsum : ε / 4 + ε / 4 + ε / 4 = ε * (3 * inv 4) := by
    rw [div_eq_mul_inv]; grind
  have hle : (3 : EReal) * inv 4 ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right (by grind : (3 : EReal) ≤ 4) hinv_nn
    rwa [h4c] at h
  rw [hsum]
  have hm := mul_le_mul_of_nonneg_left hle (le_of_lt hε)
  rwa [mul_one] at hm

private theorem ptb_half_quarter_quarter (ε : EReal) :
    (ε / 2 + ε / 4) + ε / 4 = ε := by
  have h2c := mul_inv_cancel (by grind : (2 : EReal) ≠ 0)
  have h4c := mul_inv_cancel (by grind : (4 : EReal) ≠ 0)
  have h42 : (4 : EReal) = 2 * 2 := by grind
  have h2inv : inv (2 : EReal) = 2 * inv 4 := by
    rw [h42, inv_mul_rev, ← mul_assoc, h2c, one_mul]
  rw [div_eq_mul_inv, div_eq_mul_inv, h2inv]
  grind

private theorem ptb_four_times_three_48 (ε : EReal) :
    (2 : EReal) * (2 * (ε / 48 + ε / 48 + ε / 48)) = ε / 4 := by
  have h12c := mul_inv_cancel (by grind : (12 : EReal) ≠ 0)
  have h48 : (48 : EReal) = 12 * 4 := by grind
  rw [div_eq_mul_inv, div_eq_mul_inv, h48, inv_mul_rev]
  have h1 : (2 : EReal) * (2 * (ε * (inv 4 * inv 12) + ε * (inv 4 * inv 12) + ε * (inv 4 * inv 12))) =
      (12 * inv 12) * (ε * inv 4) := by grind
  rw [h1, h12c, one_mul]
open SyracuseEntropy
open Classical

/-! ### Part 1: Multi-Step 3-Adic Total Variation `syrTV` & Multi-Step Pinsker -/

private theorem pow3_pos_ptb (n : Nat) : 0 < 3 ^ n := Nat.pow_pos (by decide)
private theorem pow2_pos_ptb (n : Nat) : 0 < 2 ^ n := Nat.pow_pos (by decide)

private theorem pow3_odd_ptb (n : Nat) : 3 ^ n % 2 = 1 := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ, Nat.mul_mod, ih]

/-- Multi-step marginal consistency: for every `m, d` and `w < 3^m`,
    `∑_{r < 3^d} syrProb (m + d) (w + r * 3^m) = syrProb m w`. -/
theorem syrProb_marginal_iter (m d : Nat) :
    ∀ w, w < 3 ^ m → sumRangeR (3 ^ d) (fun r => syrProb (m + d) (w + r * 3 ^ m)) = syrProb m w := by
  induction d with
  | zero =>
    intro w _
    rw [Nat.add_zero, Nat.pow_zero, sumRangeR_succ, sumRangeR_zero, zero_add, Nat.zero_mul, Nat.add_zero]
  | succ d ih =>
    intro w hw
    have hpow : 3 ^ (d + 1) = 3 * 3 ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow, sumRangeR_mul_decomp 3 (3 ^ d)]
    have hinner : ∀ r, r < 3 ^ d →
        sumRangeR 3 (fun j => syrProb (m + (d + 1)) (w + (r + j * 3 ^ d) * 3 ^ m)) =
        syrProb (m + d) (w + r * 3 ^ m) := by
      intro r hr
      have hidx : ∀ j, w + (r + j * 3 ^ d) * 3 ^ m = (w + r * 3 ^ m) + j * 3 ^ (m + d) := fun j => by
        rw [Nat.add_mul, Nat.mul_assoc, ← Nat.pow_add, Nat.add_comm d m, Nat.add_assoc]
      have hadd : m + (d + 1) = (m + d) + 1 := by omega
      rw [sumRangeR_congr (fun j _ => by rw [hidx j, hadd])]
      have hlt : w + r * 3 ^ m < 3 ^ (m + d) := by
        rw [Nat.pow_add]
        have h1 : (r + 1) * 3 ^ m ≤ 3 ^ d * 3 ^ m := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (3 ^ d)] at h1
        omega
      exact syrProb_marginal (m + d) (w + r * 3 ^ m) hlt
    rw [sumRangeR_congr hinner]
    exact ih w hw

/-- Multi-step 3-adic `L^1` / total-variation distance between `syrProb n` and the uniform lift
    of `syrProb m` (`m ≤ n`), matching `syrShellTV m = syrTV m (m + 1)`. -/
noncomputable def syrTV (m n : Nat) : EReal :=
  sumRangeR (3 ^ n) (fun u =>
    (syrProb n u - syrProb m (u % 3 ^ m) / ofNat (3 ^ (n - m))).abs)

theorem syrTV_nonneg (m n : Nat) : 0 ≤ syrTV m n :=
  sumRangeR_nonneg fun _ _ => abs_nonneg _

theorem syrTV_self (m : Nat) : syrTV m m = 0 := by
  unfold syrTV
  rw [Nat.sub_self, Nat.pow_zero, ofNat_one]
  have h0 : sumRangeR (3 ^ m) (fun u => (syrProb m u - syrProb m (u % 3 ^ m) / 1).abs) =
      sumRangeR (3 ^ m) (fun _ => 0) := by
    apply sumRangeR_congr; intro u hu
    rw [Nat.mod_eq_of_lt hu]
    have hdiv1 : syrProb m u / (1 : EReal) = syrProb m u := by
      have h := mul_inv_cancel (x := (1 : EReal)) (by grind)
      rw [div_eq_mul_inv]; grind
    rw [hdiv1, sub_self, abs_of_nonneg (le_refl 0)]
  rw [h0, sumRangeR_zero_fn]

theorem syrTV_succ_eq_syrShellTV (m : Nat) : syrTV m (m + 1) = syrShellTV m := by
  unfold syrTV syrShellTV
  have hsub : m + 1 - m = 1 := by omega
  rw [hsub, Nat.pow_one]
  rfl

/-- Exact lift identity: for `a ≤ b ≤ c`, the `L^1` distance between the lifts of `syrProb a`
    and `syrProb b` on `ℤ/3^cℤ` equals `syrTV a b`. -/
theorem syrTV_lift_eq {a b c : Nat} (hab : a ≤ b) (hbc : b ≤ c) :
    sumRangeR (3 ^ c) (fun u =>
      (syrProb b (u % 3 ^ b) / ofNat (3 ^ (c - b)) -
       syrProb a (u % 3 ^ a) / ofNat (3 ^ (c - a))).abs) = syrTV a b := by
  have hpow : 3 ^ c = 3 ^ (c - b) * 3 ^ b := by
    rw [← Nat.pow_add, show c - b + b = c by omega]
  have hpow2 : 3 ^ (c - a) = 3 ^ (c - b) * 3 ^ (b - a) := by
    rw [← Nat.pow_add, show c - b + (b - a) = c - a by omega]
  have hdiv_pos : (0 : EReal) < ofNat (3 ^ (c - b)) := ofNat_pos (pow3_pos_ptb (c - b))
  have hdiv_ne : ofNat (3 ^ (c - b)) ≠ 0 := (ne_of_lt hdiv_pos).symm
  have hinv_cb := mul_inv_cancel hdiv_ne
  rw [hpow, sumRangeR_mul_decomp (3 ^ (c - b)) (3 ^ b)]
  unfold syrTV
  apply sumRangeR_congr; intro v hv
  have hconst : ∀ j,
      (syrProb b ((v + j * 3 ^ b) % 3 ^ b) / ofNat (3 ^ (c - b)) -
       syrProb a ((v + j * 3 ^ b) % 3 ^ a) / ofNat (3 ^ (c - a))).abs =
      inv (ofNat (3 ^ (c - b))) * (syrProb b v - syrProb a (v % 3 ^ a) / ofNat (3 ^ (b - a))).abs := by
    intro j
    have hmb : (v + j * 3 ^ b) % 3 ^ b = v := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv]
    have hma : (v + j * 3 ^ b) % 3 ^ a = v % 3 ^ a := by
      have hdvd : 3 ^ a ∣ 3 ^ b := ⟨3 ^ (b - a), by rw [← Nat.pow_add, show a + (b - a) = b by omega]⟩
      have h1 : (v + j * 3 ^ b) % 3 ^ a = ((v + j * 3 ^ b) % 3 ^ b) % 3 ^ a :=
        (Nat.mod_mod_of_dvd _ hdvd).symm
      rw [h1, hmb]
    rw [hmb, hma, hpow2, ofNat_mul]
    have hfac : syrProb b v / ofNat (3 ^ (c - b)) -
        syrProb a (v % 3 ^ a) / (ofNat (3 ^ (c - b)) * ofNat (3 ^ (b - a))) =
        inv (ofNat (3 ^ (c - b))) * (syrProb b v - syrProb a (v % 3 ^ a) / ofNat (3 ^ (b - a))) := by
      simp only [div_eq_mul_inv, inv_mul_rev]; grind
    rw [hfac, abs_mul, abs_of_nonneg (le_of_lt (inv_pos hdiv_pos))]
  rw [sumRangeR_congr (fun j _ => hconst j), sumRangeR_const]
  grind

/-- Triangle inequality for `syrTV`: for `a ≤ b ≤ c`, `syrTV a c ≤ syrTV a b + syrTV b c`. -/
theorem syrTV_triangle {a b c : Nat} (hab : a ≤ b) (hbc : b ≤ c) :
    syrTV a c ≤ syrTV a b + syrTV b c := by
  rw [← syrTV_lift_eq hab hbc]
  unfold syrTV
  rw [← sumRangeR_add]
  apply sumRangeR_le; intro u _
  let x := syrProb c u
  let y := syrProb b (u % 3 ^ b) / ofNat (3 ^ (c - b))
  let z := syrProb a (u % 3 ^ a) / ofNat (3 ^ (c - a))
  have htri : (x - z).abs ≤ (y - z).abs + (x - y).abs := by
    have heq : x - z = (y - z) + (x - y) := by grind
    rw [heq]; exact abs_add_le _ _
  exact htri

/-- Coarse-graining monotonicity: for `a ≤ b ≤ c`, `syrTV a b ≤ syrTV a c`. -/
theorem syrTV_mono_right {a b c : Nat} (hab : a ≤ b) (hbc : b ≤ c) :
    syrTV a b ≤ syrTV a c := by
  have hpow : 3 ^ c = 3 ^ (c - b) * 3 ^ b := by
    rw [← Nat.pow_add, show c - b + b = c by omega]
  have hpow2 : 3 ^ (c - a) = 3 ^ (c - b) * 3 ^ (b - a) := by
    rw [← Nat.pow_add, show c - b + (b - a) = c - a by omega]
  have hdiv_pos : (0 : EReal) < ofNat (3 ^ (c - b)) := ofNat_pos (pow3_pos_ptb (c - b))
  have hinv_cb := mul_inv_cancel (ne_of_lt hdiv_pos).symm
  unfold syrTV
  rw [hpow, sumRangeR_mul_decomp (3 ^ (c - b)) (3 ^ b)]
  apply sumRangeR_le; intro v hv
  have hsum_eq : sumRangeR (3 ^ (c - b)) (fun j =>
      syrProb c (v + j * 3 ^ b) - syrProb a ((v + j * 3 ^ b) % 3 ^ a) / ofNat (3 ^ (c - a))) =
      syrProb b v - syrProb a (v % 3 ^ a) / ofNat (3 ^ (b - a)) := by
    rw [sumRangeR_sub]
    have h1 : sumRangeR (3 ^ (c - b)) (fun j => syrProb c (v + j * 3 ^ b)) = syrProb b v := by
      have hbc_eq : b + (c - b) = c := by omega
      have hm := syrProb_marginal_iter b (c - b) v hv
      rwa [hbc_eq] at hm
    have h2 : sumRangeR (3 ^ (c - b)) (fun j => syrProb a ((v + j * 3 ^ b) % 3 ^ a) / ofNat (3 ^ (c - a))) =
        syrProb a (v % 3 ^ a) / ofNat (3 ^ (b - a)) := by
      have hcongr : ∀ j, syrProb a ((v + j * 3 ^ b) % 3 ^ a) / ofNat (3 ^ (c - a)) =
          syrProb a (v % 3 ^ a) / ofNat (3 ^ (c - a)) := fun j => by
        have hdvd : 3 ^ a ∣ 3 ^ b := ⟨3 ^ (b - a), by rw [← Nat.pow_add, show a + (b - a) = b by omega]⟩
        have hma : (v + j * 3 ^ b) % 3 ^ a = v % 3 ^ a := by
          have h1' : (v + j * 3 ^ b) % 3 ^ a = ((v + j * 3 ^ b) % 3 ^ b) % 3 ^ a :=
            (Nat.mod_mod_of_dvd _ hdvd).symm
          rw [h1', Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv]
        rw [hma]
      rw [sumRangeR_congr (fun j _ => hcongr j), sumRangeR_const, hpow2, ofNat_mul]
      simp only [div_eq_mul_inv, inv_mul_rev]; grind
    rw [h1, h2]
  rw [← hsum_eq]
  -- Triangle inequality for `sumRangeR`: `|∑ f| ≤ ∑ |f|`
  have habs_sum : ∀ N (g : Nat → EReal), (sumRangeR N g).abs ≤ sumRangeR N (fun j => (g j).abs) := by
    intro N g
    induction N with
    | zero => rw [sumRangeR_zero, sumRangeR_zero, abs_of_nonneg (le_refl 0)]; exact le_refl 0
    | succ N ih =>
      rw [sumRangeR_succ, sumRangeR_succ]
      exact le_trans (abs_add_le _ _) (add_le_add_right ih _)
  exact habs_sum _ _

/-- **Sandwich Domination**: for ANY `a ≤ m ≤ n ≤ c`, `syrTV m n ≤ 2 * syrTV a c`! -/
theorem syrTV_le_two_of_bracket {a m n c : Nat} (ham : a ≤ m) (hmn : m ≤ n) (hnc : n ≤ c) :
    syrTV m n ≤ 2 * syrTV a c := by
  have h1 : syrTV m n ≤ syrTV m c := syrTV_mono_right hmn hnc
  have h2 : syrTV m c ≤ syrTV a m + syrTV a c := by
    rw [← syrTV_lift_eq ham (Nat.le_trans hmn hnc)]
    unfold syrTV
    rw [← sumRangeR_add]
    apply sumRangeR_le; intro u _
    let x := syrProb c u
    let y := syrProb m (u % 3 ^ m) / ofNat (3 ^ (c - m))
    let z := syrProb a (u % 3 ^ a) / ofNat (3 ^ (c - a))
    have heq : x - y = (z - y) + (x - z) := by grind
    have hsym : (z - y).abs = (y - z).abs := by
      have : z - y = -(y - z) := by grind
      rw [this, abs_neg]
    rw [heq, ← hsym]
    exact abs_add_le _ _
  have h3 : syrTV a m ≤ syrTV a c := syrTV_mono_right ham (Nat.le_trans hmn hnc)
  grind

/-- **Multi-Step Pinsker Inequality**: for ALL `m ≤ n`,
    `(syrTV m n) ^ 2 ≤ 3 * (syrKL n - syrKL m)`. -/
theorem syrTV_sq_le_three_kl_diff {m n : Nat} (hmn : m ≤ n) :
    (syrTV m n) ^ 2 ≤ 3 * (syrKL n - syrKL m) := by
  let M := 3 ^ m
  let N := 3 ^ n
  let D := 3 ^ (n - m)
  have hM_pos : 0 < M := pow3_pos_ptb m
  have hD_pos : 0 < D := pow3_pos_ptb (n - m)
  have hDR_pos : (0 : EReal) < ofNat D := ofNat_pos hD_pos
  have hDR_ne : ofNat D ≠ 0 := (ne_of_lt hDR_pos).symm
  have hN_eq : N = D * M := by
    dsimp only [N, D, M]; rw [← Nat.pow_add, show n - m + m = n by omega]
  let P : Nat → EReal := syrProb n
  let Q : Nat → EReal := fun u => syrProb m (u % M) / ofNat D
  have hP_nn : ∀ u, 0 ≤ P u := fun u => syrProb_nonneg n u
  have hQ_nn : ∀ u, 0 ≤ Q u := fun u => div_nonneg (syrProb_nonneg m (u % M)) (ofNat_nonneg D)
  have hP_sum : sumRangeR N P = 1 := syrProb_sum_one n
  have hQ_sum : sumRangeR N Q = 1 := by
    dsimp only [Q]
    rw [hN_eq, sumRangeR_mul_decomp D M]
    have hinner : ∀ w, w < M → sumRangeR D (fun j => syrProb m ((w + j * M) % M) / ofNat D) = syrProb m w := by
      intro w hw
      have hcongr : ∀ j, syrProb m ((w + j * M) % M) / ofNat D = syrProb m w / ofNat D := fun j => by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hw]
      rw [sumRangeR_congr (fun j _ => hcongr j), sumRangeR_const, mul_comm, div_mul_cancel hDR_ne]
    rw [sumRangeR_congr hinner]
    exact syrProb_sum_one m
  have hP_le_DQ : ∀ u, u < N → P u ≤ ofNat D * Q u := by
    intro u hu
    dsimp only [P, Q]
    rw [mul_comm, div_mul_cancel hDR_ne]
    have hdm := Nat.div_add_mod u M
    have hq_lt : u / M < D := by
      rw [hN_eq] at hu
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hu)
    have hr_lt : u % M < M := Nat.mod_lt u hM_pos
    have hmarg : sumRangeR D (fun j => syrProb n (u % M + j * M)) = syrProb m (u % M) := by
      have hadd : m + (n - m) = n := by omega
      have hm := syrProb_marginal_iter m (n - m) (u % M) hr_lt
      rwa [hadd] at hm
    have hle := sumRangeR_single_le (f := fun j => syrProb n (u % M + j * M))
      (fun j _ => syrProb_nonneg n _) hq_lt
    rw [hmarg] at hle
    have hu_eq : u % M + u / M * M = u := by rw [Nat.mul_comm, Nat.add_comm]; exact hdm
    rwa [hu_eq] at hle
  -- Cauchy-Schwarz with `a u = sqrt(P u + Q u)` and `b u = |P u - Q u| / sqrt(P u + Q u)`
  let half : EReal := (1 : EReal) / 2
  have hhalf_add : half + half = 1 := by
    have := mul_inv_cancel (x := (2 : EReal)) (by grind)
    dsimp only [half]; rw [div_eq_mul_inv]; grind
  let a : Nat → EReal := fun u => if 0 < P u + Q u then rpow (P u + Q u) half else 0
  let b : Nat → EReal := fun u => if 0 < P u + Q u then (P u - Q u).abs / rpow (P u + Q u) half else 0
  have hab_eq : sumRangeR N (fun u => a u * b u) = syrTV m n := by
    unfold syrTV
    apply sumRangeR_congr; intro u _
    have hP0 := hP_nn u; have hQ0 := hQ_nn u
    by_cases hpos : 0 < P u + Q u
    · dsimp only [a, b]; simp only [hpos, ↓reduceIte]
      have hrp := rpow_pos (P u + Q u) half
      rw [mul_comm, div_mul_cancel (ne_of_lt hrp).symm]
    · dsimp only [a, b]; simp only [hpos, ↓reduceIte, mul_zero]
      have hPu0 : P u = 0 := by grind
      have hQu0 : Q u = 0 := by grind
      change (0 : EReal) = (P u - Q u).abs
      rw [hPu0, hQu0, sub_self, abs_of_nonneg (le_refl 0)]
  have haa_eq : sumRangeR N (fun u => a u * a u) = 2 := by
    have hpt : ∀ u, u < N → a u * a u = P u + Q u := by
      intro u _
      have hP0 := hP_nn u; have hQ0 := hQ_nn u
      by_cases hpos : 0 < P u + Q u
      · dsimp only [a]; simp only [hpos, ↓reduceIte]
        rw [← rpow_add, hhalf_add, rpow_one hpos]
      · dsimp only [a]; simp only [hpos, ↓reduceIte, mul_zero]; grind
    rw [sumRangeR_congr hpt, sumRangeR_add, hP_sum, hQ_sum]; grind
  let klTerm : Nat → EReal := fun u => if 0 < P u then P u * eln (P u / Q u) else 0
  have hbb_le : ((2 : EReal) / 3) * sumRangeR N (fun u => b u * b u) ≤
      sumRangeR N (fun u => klTerm u - (P u - Q u)) := by
    rw [← sumRangeR_mul_left]
    apply sumRangeR_le; intro u hu
    have hP0 := hP_nn u; have hQ0 := hQ_nn u
    by_cases hpos : 0 < P u + Q u
    · dsimp only [b]; simp only [hpos, ↓reduceIte]
      have hrp := rpow_pos (P u + Q u) half
      have hsq_eq : ((P u - Q u).abs / rpow (P u + Q u) half) * ((P u - Q u).abs / rpow (P u + Q u) half) =
          ((P u - Q u) * (P u - Q u)) / (P u + Q u) := by
        have habs_sq : (P u - Q u).abs * (P u - Q u).abs = (P u - Q u) * (P u - Q u) := by
          by_cases hge : 0 ≤ P u - Q u
          · rw [abs_of_nonneg hge]
          · rw [← abs_neg, abs_of_nonneg (by grind : 0 ≤ -(P u - Q u))]; grind
        have hrp_sq : rpow (P u + Q u) half * rpow (P u + Q u) half = P u + Q u := by
          rw [← rpow_add, hhalf_add, rpow_one hpos]
        simp only [div_eq_mul_inv]
        have hinv_eq : inv (rpow (P u + Q u) half) * inv (rpow (P u + Q u) half) = inv (P u + Q u) := by
          rw [← inv_mul_rev, hrp_sq]
        have hre : (P u - Q u).abs * inv (rpow (P u + Q u) half) *
            ((P u - Q u).abs * inv (rpow (P u + Q u) half)) =
            ((P u - Q u).abs * (P u - Q u).abs) *
            (inv (rpow (P u + Q u) half) * inv (rpow (P u + Q u) half)) := by grind
        rw [hre, habs_sq, hinv_eq]
      rw [hsq_eq]
      by_cases hPp : 0 < P u
      · have hQp : 0 < Q u := by
          have hle := hP_le_DQ u hu
          have hm := mul_lt_mul_of_pos_left (lt_of_lt_of_le hPp hle) (inv_pos hDR_pos)
          rw [mul_zero, ← mul_assoc, inv_mul_cancel hDR_ne, one_mul] at hm
          exact hm
        dsimp only [klTerm]; simp only [hPp, ↓reduceIte]
        exact pinsker_scalar hPp hQp
      · have hP0' : P u = 0 := by grind
        have hQp : 0 < Q u := by grind
        dsimp only [klTerm]
        have h0lt : ¬ ((0 : EReal) < 0) := by grind
        simp only [hP0', h0lt, ↓reduceIte, zero_add]
        have hneg : ((0 : EReal) - Q u) * (0 - Q u) / Q u = Q u := by
          have hcan := mul_inv_cancel (ne_of_lt hQp).symm
          rw [div_eq_mul_inv]; grind
        rw [hneg]
        have h23 : (2 : EReal) / 3 ≤ 1 := by
          have := div_mul_cancel (x := (2 : EReal)) (by grind : (3 : EReal) ≠ 0); grind
        have hm := mul_le_mul_of_nonneg_right h23 (le_of_lt hQp)
        grind
    · dsimp only [b, klTerm]; simp only [hpos, ↓reduceIte, mul_zero]
      have hP0' : P u = 0 := by grind
      have hQ0' : Q u = 0 := by grind
      have h0lt : ¬ ((0 : EReal) < 0) := by grind
      simp only [hP0', hQ0', h0lt, ↓reduceIte]; grind
  have hkl_eq : sumRangeR N (fun u => klTerm u - (P u - Q u)) = syrKL n - syrKL m := by
    have hsub : sumRangeR N (fun u => klTerm u - (P u - Q u)) =
        sumRangeR N klTerm - (sumRangeR N P - sumRangeR N Q) := by
      rw [sumRangeR_sub, sumRangeR_sub]
    rw [hsub, hP_sum, hQ_sum]
    have hkl_val : sumRangeR N klTerm = ofNat (n - m) * eln 3 - finEnt N P + finEnt M (syrProb m) := by
      have hlnD : eln (ofNat D) = ofNat (n - m) * eln 3 := by
        dsimp only [D]
        have h3 : ofNat 3 = (3 : EReal) := rfl
        rw [ofNat_pow, h3, eln_pow (by grind : (0 : EReal) < 3)]
      have hsplit : sumRangeR N klTerm =
          sumRangeR N (fun u => (if 0 < P u then P u * eln (P u) else 0) +
            (if 0 < P u then -(P u * eln (syrProb m (u % M))) else 0) +
            P u * eln (ofNat D)) := by
        apply sumRangeR_congr; intro u hu
        by_cases hPp : 0 < P u
        · have hQp : 0 < Q u := by
            have hle := hP_le_DQ u hu
            have hm := mul_lt_mul_of_pos_left (lt_of_lt_of_le hPp hle) (inv_pos hDR_pos)
            rw [mul_zero, ← mul_assoc, inv_mul_cancel hDR_ne, one_mul] at hm
            exact hm
          have hμp : 0 < syrProb m (u % M) := by
            have hm := mul_lt_mul_of_pos_right hQp hDR_pos
            dsimp only [Q] at hm
            rwa [zero_mul, div_mul_cancel hDR_ne] at hm
          dsimp only [klTerm]; simp only [hPp, ↓reduceIte]
          rw [eln_div hPp hQp, eln_div hμp hDR_pos]; grind
        · have hP0' : P u = 0 := by have := hP_nn u; grind
          have h0lt : ¬ ((0 : EReal) < 0) := by grind
          dsimp only [klTerm]; simp only [hP0', h0lt, ↓reduceIte, zero_mul]; grind
      rw [hsplit, sumRangeR_add, sumRangeR_add, sumRangeR_mul_right, hP_sum, one_mul, hlnD]
      have hT1 : sumRangeR N (fun u => if 0 < P u then P u * eln (P u) else 0) = -finEnt N P := by
        unfold finEnt xlogx; grind
      have hT2 : sumRangeR N (fun u => if 0 < P u then -(P u * eln (syrProb m (u % M))) else 0) =
          finEnt M (syrProb m) := by
        rw [hN_eq, sumRangeR_mul_decomp D M]
        unfold finEnt xlogx
        have hneg : -sumRangeR M (fun w => if 0 < syrProb m w then syrProb m w * eln (syrProb m w) else 0) =
            sumRangeR M (fun w => -(if 0 < syrProb m w then syrProb m w * eln (syrProb m w) else 0)) := by
          have h1 : sumRangeR M (fun w => -(if 0 < syrProb m w then syrProb m w * eln (syrProb m w) else 0)) =
              sumRangeR M (fun w => (-1 : EReal) * (if 0 < syrProb m w then syrProb m w * eln (syrProb m w) else 0)) :=
            sumRangeR_congr fun _ _ => by grind
          rw [h1, sumRangeR_mul_left]; grind
        rw [hneg]
        apply sumRangeR_congr; intro w hw
        have hmod : ∀ j, (w + j * M) % M = w := fun j => by
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hw]
        have hmarg : sumRangeR D (fun j => P (w + j * M)) = syrProb m w := by
          dsimp only [P, D, M]
          have hadd : m + (n - m) = n := by omega
          have hm := syrProb_marginal_iter m (n - m) w hw
          rwa [hadd] at hm
        by_cases hμp : 0 < syrProb m w
        · simp only [hμp, ↓reduceIte]
          have hinner : sumRangeR D (fun j =>
              if 0 < P (w + j * M) then -(P (w + j * M) * eln (syrProb m ((w + j * M) % M))) else 0) =
              sumRangeR D (fun j => P (w + j * M) * (-eln (syrProb m w))) := by
            apply sumRangeR_congr; intro j _
            rw [hmod j]
            by_cases hPp : 0 < P (w + j * M)
            · simp only [hPp, ↓reduceIte]; grind
            · have hP0' : P (w + j * M) = 0 := by have := hP_nn (w + j * M); grind
              have h0lt : ¬ ((0 : EReal) < 0) := by grind
              simp only [hP0', h0lt, ↓reduceIte, zero_mul]
          rw [hinner, sumRangeR_mul_right, hmarg]; grind
        · simp only [hμp, ↓reduceIte]
          have hμ0 : syrProb m w = 0 := by have := syrProb_nonneg m w; grind
          have hzero : ∀ j, j < D → P (w + j * M) = 0 := fun j hj => by
            have hle := sumRangeR_single_le (f := fun j => P (w + j * M)) (fun k _ => hP_nn _) hj
            have hnn := hP_nn (w + j * M)
            rw [hmarg, hμ0] at hle; grind
          have hz_sum : sumRangeR D (fun j =>
              if 0 < P (w + j * M) then -(P (w + j * M) * eln (syrProb m ((w + j * M) % M))) else 0) =
              sumRangeR D (fun _ => 0) := by
            apply sumRangeR_congr; intro j hj
            have h0 := hzero j hj; have hnp : ¬ (0 < P (w + j * M)) := by grind
            simp only [hnp, ↓reduceIte]
          rw [hz_sum, sumRangeR_zero_fn]; grind
      rw [hT1, hT2]; grind
    rw [hkl_val]
    unfold syrKL
    have hnm_add : ofNat m + ofNat (n - m) = ofNat n := by
      rw [← ofNat_add]; congr 1; omega
    clear hP_nn hQ_nn hP_sum hQ_sum hP_le_DQ hab_eq haa_eq hbb_le hsub hkl_val hM_pos hD_pos hDR_pos hDR_ne hN_eq hhalf_add
    dsimp only [N, M, P]; grind
  have hcs := sumRangeR_cauchy_schwarz N a b
  rw [hab_eq, haa_eq] at hcs
  rw [hkl_eq] at hbb_le
  have hsq_eq : (syrTV m n) ^ 2 = syrTV m n * syrTV m n := by
    change ((1 : EReal) * syrTV m n) * syrTV m n = _; rw [one_mul]
  rw [hsq_eq]
  have h3can : (3 : EReal) * ((2 : EReal) / 3) = 2 := by
    rw [mul_comm]; exact div_mul_cancel (x := (2 : EReal)) (by grind : (3 : EReal) ≠ 0)
  have hm3 := mul_le_mul_of_nonneg_left hbb_le (by grind : (0 : EReal) ≤ 3)
  rw [← mul_assoc, h3can] at hm3
  exact le_trans hcs hm3

/-- **Canonical Dyadic 3-Adic Total-Variation Summability Hypothesis (`DyadicTvSummable`)**:
    The tail sums `∑_{j=J0}^{J-1} syrTV (2^j) (2^(j+1))` can be made arbitrarily small. -/
def DyadicTvSummable : Prop :=
  ∀ ε : EReal, 0 < ε → ∃ J0 : Nat, ∀ J : Nat, J0 ≤ J →
    sumRangeR (J - J0) (fun d => syrTV (2 ^ (J0 + d)) (2 ^ (J0 + d + 1))) < ε

/-- **Dyadic KL Square-Root Summability (`DyadicKlSqrtSummable`)**:
    Pure Shannon-entropy criterion implying `DyadicTvSummable` via multi-step Pinsker. -/
def DyadicKlSqrtSummable : Prop :=
  ∀ ε : EReal, 0 < ε → ∃ J0 : Nat, ∀ J : Nat, J0 ≤ J →
    sumRangeR (J - J0) (fun d =>
      let klDiff := syrKL (2 ^ (J0 + d + 1)) - syrKL (2 ^ (J0 + d))
      if 0 < klDiff then rpow klDiff ((1 : EReal) / 2) else 0) < ε

theorem dyadicKlSqrt_implies_dyadicTvSummable (h : DyadicKlSqrtSummable) : DyadicTvSummable := by
  intro ε hε
  have hε2 : 0 < ε / 2 := div_pos hε (by grind)
  obtain ⟨J0, hJ0⟩ := h (ε / 2) hε2
  refine ⟨J0, fun J hJ => ?_⟩
  have hpt : ∀ d, d < J - J0 →
      syrTV (2 ^ (J0 + d)) (2 ^ (J0 + d + 1)) ≤
      2 * (let klDiff := syrKL (2 ^ (J0 + d + 1)) - syrKL (2 ^ (J0 + d))
           if 0 < klDiff then rpow klDiff ((1 : EReal) / 2) else 0) := by
    intro d _
    have hle_pow : 2 ^ (J0 + d) ≤ 2 ^ (J0 + d + 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hpin := syrTV_sq_le_three_kl_diff hle_pow
    let klDiff := syrKL (2 ^ (J0 + d + 1)) - syrKL (2 ^ (J0 + d))
    have htv_nn := syrTV_nonneg (2 ^ (J0 + d)) (2 ^ (J0 + d + 1))
    have hsq_eq : (syrTV (2 ^ (J0 + d)) (2 ^ (J0 + d + 1))) ^ 2 =
        syrTV (2 ^ (J0 + d)) (2 ^ (J0 + d + 1)) * syrTV (2 ^ (J0 + d)) (2 ^ (J0 + d + 1)) := by
      change ((1 : EReal) * _) * _ = _; rw [one_mul]
    rw [hsq_eq] at hpin
    change syrTV (2 ^ (J0 + d)) (2 ^ (J0 + d + 1)) ≤
      2 * (if 0 < klDiff then rpow klDiff ((1 : EReal) / 2) else 0)
    by_cases hpos : 0 < klDiff
    · simp only [hpos, ↓reduceIte]
      have hhalf_add : ((1 : EReal) / 2) + ((1 : EReal) / 2) = 1 := by
        have := mul_inv_cancel (x := (2 : EReal)) (by grind)
        rw [div_eq_mul_inv]; grind
      have hrr : (2 * rpow klDiff ((1 : EReal) / 2)) * (2 * rpow klDiff ((1 : EReal) / 2)) =
          4 * klDiff := by
        have hr2 : rpow klDiff ((1 : EReal) / 2) * rpow klDiff ((1 : EReal) / 2) = klDiff := by
          rw [← rpow_add, hhalf_add, rpow_one hpos]
        calc (2 * rpow klDiff ((1 : EReal) / 2)) * (2 * rpow klDiff ((1 : EReal) / 2))
            = 4 * (rpow klDiff ((1 : EReal) / 2) * rpow klDiff ((1 : EReal) / 2)) := by grind
          _ = 4 * klDiff := by rw [hr2]
      have h4ge3 : 3 * klDiff ≤ 4 * klDiff := by grind
      have hsq_le : syrTV (2 ^ (J0 + d)) (2 ^ (J0 + d + 1)) * syrTV (2 ^ (J0 + d)) (2 ^ (J0 + d + 1)) ≤
          (2 * rpow klDiff ((1 : EReal) / 2)) * (2 * rpow klDiff ((1 : EReal) / 2)) := by
        rw [hrr]; exact le_trans hpin h4ge3
      exact Classical.byContradiction fun hgt => by
        have hlt : 2 * rpow klDiff ((1 : EReal) / 2) < syrTV (2 ^ (J0 + d)) (2 ^ (J0 + d + 1)) :=
          not_le.mp hgt
        have hr_nn : 0 ≤ 2 * rpow klDiff ((1 : EReal) / 2) :=
          mul_nonneg (by grind) (le_of_lt (rpow_pos klDiff _))
        have h1 := mul_lt_mul_of_pos_right hlt (lt_of_le_of_lt hr_nn hlt)
        have h2 := mul_le_mul_of_nonneg_left (le_of_lt hlt) hr_nn
        grind
    · simp only [hpos, ↓reduceIte, mul_zero]
      have hkl_nn : 0 ≤ klDiff := by
        have := sq_nonneg (syrTV (2 ^ (J0 + d)) (2 ^ (J0 + d + 1))); grind
      have hkl0 : klDiff = 0 := by grind
      rw [show syrKL (2 ^ (J0 + d + 1)) - syrKL (2 ^ (J0 + d)) = klDiff from rfl, hkl0, mul_zero] at hpin
      exact Classical.byContradiction fun hgt => by
        have hlt : 0 < syrTV (2 ^ (J0 + d)) (2 ^ (J0 + d + 1)) := not_le.mp hgt
        have := mul_pos hlt hlt; grind
  have hsum := sumRangeR_le hpt
  rw [sumRangeR_mul_left] at hsum
  have hlt := mul_lt_mul_of_pos_left (hJ0 J hJ) (by grind : (0 : EReal) < 2)
  have h2can : 2 * (ε / 2) = ε := by
    have := mul_inv_cancel (x := (2 : EReal)) (by grind)
    rw [div_eq_mul_inv]; grind
  rw [h2can] at hlt
  exact lt_of_le_of_lt hsum hlt

/-- **Polylogarithmic Decay Criterion**: even `syrTV (2^j) (2^(j+1)) ≤ C / j^2`
    (i.e. `syrTV m (2 * m) ≤ C / (log₂ m)^2`, exponentially weaker than Tao's `m^{-A}`!)
    implies `DyadicTvSummable` via telescoping `1 / (j * (j + 1))`! -/
theorem polylog_tv_implies_dyadicTvSummable
    (h : ∃ C : EReal, 0 < C ∧ ∀ j : Nat, 1 ≤ j →
      ofNat (j * j) * syrTV (2 ^ j) (2 ^ (j + 1)) ≤ C) :
    DyadicTvSummable := by
  obtain ⟨C, hC, hbd⟩ := h
  intro ε hε
  obtain ⟨N0, hN0⟩ := exists_nat_gt (2 * C / ε)
  let J0 := N0 + 2
  refine ⟨J0, fun J hJ => ?_⟩
  have hpt : ∀ d, d < J - J0 →
      syrTV (2 ^ (J0 + d)) (2 ^ (J0 + d + 1)) ≤
      (2 * C) * (inv (ofNat (J0 + d - 1)) - inv (ofNat (J0 + d))) := by
    intro d _
    let j := J0 + d
    have hj2 : 2 ≤ j := by dsimp only [j, J0]; omega
    have hj_pos : (0 : EReal) < ofNat j := ofNat_pos (by omega)
    have hj1_pos : (0 : EReal) < ofNat (j - 1) := ofNat_pos (by omega)
    have hdiff : inv (ofNat (j - 1)) - inv (ofNat j) = inv (ofNat ((j - 1) * j)) := by
      have hsub : ofNat j - ofNat (j - 1) = 1 := by
        have hnat : j = (j - 1) + 1 := by omega
        conv => lhs; rw [hnat, ofNat_add, ofNat_one]
        grind
      rw [ofNat_mul, inv_mul_rev]
      have hc1 := mul_inv_cancel (ne_of_lt hj_pos).symm
      have hc2 := mul_inv_cancel (ne_of_lt hj1_pos).symm
      grind
    have h1 := hbd j (by omega)
    have h2 : ofNat ((j - 1) * j) ≤ ofNat (j * j) := ofNat_le_iff.mpr (Nat.mul_le_mul_right j (by omega))
    have h3 : ofNat ((j - 1) * j) * syrTV (2 ^ j) (2 ^ (j + 1)) ≤ 2 * C := by
      have hm := mul_le_mul_of_nonneg_right h2 (syrTV_nonneg (2 ^ j) (2 ^ (j + 1)))
      grind
    have hprod_pos : (0 : EReal) < ofNat ((j - 1) * j) := ofNat_pos (Nat.mul_pos (by omega) (by omega))
    have hm := mul_le_mul_of_nonneg_right h3 (le_of_lt (inv_pos hprod_pos))
    have hcan := mul_inv_cancel (ne_of_lt hprod_pos).symm
    rw [hdiff]; grind
  have htel : ∀ k : Nat,
      sumRangeR k (fun d => inv (ofNat (J0 + d - 1)) - inv (ofNat (J0 + d))) =
      inv (ofNat (J0 - 1)) - inv (ofNat (J0 + k - 1)) := by
    intro k
    induction k with
    | zero => rw [sumRangeR_zero, Nat.add_zero]; grind
    | succ k ih =>
      rw [sumRangeR_succ, ih]
      have h1 : J0 + k - 1 + 1 = J0 + k := by dsimp only [J0]; omega
      have h2 : J0 + (k + 1) - 1 = J0 + k := by dsimp only [J0]; omega
      rw [h2]; grind
  have hsum := sumRangeR_le hpt
  rw [sumRangeR_mul_left, htel] at hsum
  have hinv_nn : 0 ≤ inv (ofNat (J0 + (J - J0) - 1)) :=
    le_of_lt (inv_pos (ofNat_pos (by dsimp only [J0]; omega)))
  have hle1 : (2 * C) * (inv (ofNat (J0 - 1)) - inv (ofNat (J0 + (J - J0) - 1))) ≤
      (2 * C) * inv (ofNat (J0 - 1)) :=
    mul_le_mul_of_nonneg_left (by grind) (by grind)
  have hJ0_gt : 2 * C / ε < ofNat (J0 - 1) := by
    have h1 : N0 < J0 - 1 := by dsimp only [J0]; omega
    exact lt_trans hN0 (ofNat_lt_iff.mpr h1)
  have hJ0_pos : (0 : EReal) < ofNat (J0 - 1) := ofNat_pos (by dsimp only [J0]; omega)
  have hmul_lt := mul_lt_mul_of_pos_right hJ0_gt hε
  rw [div_mul_cancel (ne_of_lt hε).symm] at hmul_lt
  have hfinal := mul_lt_mul_of_pos_right hmul_lt (inv_pos hJ0_pos)
  have hcan := mul_inv_cancel (ne_of_lt hJ0_pos).symm
  have hR_eq : ofNat (J0 - 1) * ε * inv (ofNat (J0 - 1)) = ε := by grind
  rw [hR_eq] at hfinal
  exact lt_of_le_of_lt (le_trans hsum hle1) hfinal

/-! ### Part 2: Exact 1-Step & `K`-Step Syracuse Weighted-Harmonic Pushforward -/

/-- Normalized 3-adic Syracuse density `syrDens n x = 3^n * syrProb n (x % 3^n)` (average 1!). -/
noncomputable def syrDens (n x : Nat) : EReal :=
  ofNat (3 ^ n) * syrProb n (x % 3 ^ n)

theorem syrDens_nonneg (n x : Nat) : 0 ≤ syrDens n x :=
  mul_nonneg (ofNat_nonneg _) (syrProb_nonneg n _)

theorem syrDens_zero (x : Nat) : syrDens 0 x = 1 := by
  unfold syrDens
  rw [Nat.pow_zero, Nat.mod_one, ofNat_one, one_mul, syrProb_zero_eq 0]
  simp only [↓reduceIte]

theorem syrDens_mod (n x : Nat) : syrDens n (x % 3 ^ n) = syrDens n x := by
  unfold syrDens; rw [Nat.mod_mod]

theorem syrDens_sum_avg (n : Nat) : sumRangeR (3 ^ n) (syrDens n) = ofNat (3 ^ n) := by
  unfold syrDens
  rw [sumRangeR_mul_left]
  have hcongr : sumRangeR (3 ^ n) (fun x => syrProb n (x % 3 ^ n)) = sumRangeR (3 ^ n) (syrProb n) :=
    sumRangeR_congr fun x hx => by rw [Nat.mod_eq_of_lt hx]
  rw [hcongr, syrProb_sum_one n, mul_one]

/-- **5-Line Geometric Unfolding of `syrProb_two_term`**:
    For EVERY `n, Amax, s : Nat`,
    `∑_{a = 1}^{Amax} 2^(-a) * (if (2^a * s % 3^(n+1)) % 3 = 1 then syrProb n ((2^a * s % 3^(n+1)) / 3) else 0)
     ≤ syrProb (n + 1) (s % 3^(n + 1))`. -/
theorem syrProb_geom_sum_le (n Amax : Nat) :
    ∀ s : Nat,
      sumRangeR Amax (fun i =>
        let a := i + 1
        let z := (2 ^ a * s) % 3 ^ (n + 1)
        inv (ofNat (2 ^ a)) * (if z % 3 = 1 then syrProb n (z / 3) else 0)) ≤
      syrProb (n + 1) (s % 3 ^ (n + 1)) := by
  induction Amax with
  | zero =>
    intro s; rw [sumRangeR_zero]; exact syrProb_nonneg (n + 1) _
  | succ A ih =>
    intro s
    -- Peel off `i = 0` (`a = 1`), shifting remaining `i + 1` to `a' + 1` with `s' = 2 * s`!
    have hsplit : sumRangeR (A + 1) (fun i =>
        let a := i + 1
        let z := (2 ^ a * s) % 3 ^ (n + 1)
        inv (ofNat (2 ^ a)) * (if z % 3 = 1 then syrProb n (z / 3) else 0)) =
        (let z := (2 * s) % 3 ^ (n + 1)
         ((1 : EReal) / 2) * (if z % 3 = 1 then syrProb n (z / 3) else 0)) +
        ((1 : EReal) / 2) * sumRangeR A (fun j =>
          let a := j + 1
          let z := (2 ^ a * (2 * s)) % 3 ^ (n + 1)
          inv (ofNat (2 ^ a)) * (if z % 3 = 1 then syrProb n (z / 3) else 0)) := by
      have h1 : A + 1 = 1 + A := by omega
      rw [h1, sumRangeR_append, sumRangeR_succ, sumRangeR_zero, zero_add]
      congr 1
      · simp only [Nat.zero_add, Nat.pow_one]
        have h2 : ofNat 2 = (2 : EReal) := rfl
        rw [h2, div_eq_mul_inv, one_mul]
      · rw [← sumRangeR_mul_left]
        apply sumRangeR_congr; intro j _
        dsimp only
        have hexp : 1 + j + 1 = (j + 1) + 1 := by omega
        have hpow : 2 ^ (1 + j + 1) = 2 ^ (j + 1) * 2 := by rw [hexp, Nat.pow_succ]
        have hmul : 2 ^ (1 + j + 1) * s = 2 ^ (j + 1) * (2 * s) := by rw [hpow, Nat.mul_assoc]
        rw [hmul, hpow, ofNat_mul, inv_mul_rev]
        have h2 : ofNat 2 = (2 : EReal) := rfl
        rw [h2, div_eq_mul_inv, one_mul]; grind
    rw [hsplit]
    have hih := ih (2 * s)
    have hhalf : (0 : EReal) ≤ (1 : EReal) / 2 := div_nonneg (by grind) (by grind)
    have hm := mul_le_mul_of_nonneg_left hih hhalf
    have hrec := syrProb_two_term n (s % 3 ^ (n + 1))
    have h2mod : (2 * (s % 3 ^ (n + 1))) % 3 ^ (n + 1) = (2 * s) % 3 ^ (n + 1) := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    rw [h2mod] at hrec
    rw [hrec]; grind

private theorem div3_mod_pow3 (z n : Nat) : (z / 3) % 3 ^ n = (z % 3 ^ (n + 1)) / 3 := by
  have h3 : 3 ^ (n + 1) = 3 * 3 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  rw [h3]
  let q := z / (3 * 3 ^ n)
  let r := z % (3 * 3 ^ n)
  have hdm : z = 3 * (3 ^ n * q) + r := by
    have h := Nat.div_add_mod z (3 * 3 ^ n)
    dsimp only [q, r]; rw [Nat.mul_assoc] at h; exact h.symm
  have hrlt : r < 3 * 3 ^ n := Nat.mod_lt z (Nat.mul_pos (by decide : 0 < 3) (pow3_pos_ptb n))
  have hdiv : z / 3 = 3 ^ n * q + r / 3 := by
    conv => lhs; rw [hdm]
    exact Nat.mul_add_div (by decide : 0 < 3) (3 ^ n * q) r
  have hrdiv_lt : r / 3 < 3 ^ n := by omega
  rw [hdiv, Nat.mul_comm (3 ^ n) q, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrdiv_lt]

private theorem le_two_pow_ptb (n : Nat) : n ≤ 2 ^ n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [Nat.pow_succ]
    have hpos : 1 ≤ 2 ^ n := pow2_pos_ptb n
    omega

/-- Exact `S`-preimage characterization: for `x ≥ 1` odd, `y = S x` and `a = stepV2 x ≥ 1`
    satisfy `2^a * y = 3 * x + 1`, `(2^a * y) % 3 = 1`, `x = (2^a * y) / 3`, and `x < 2^a * y`. -/
private theorem S_preimage_props {x : Nat} (hodd : x % 2 = 1) :
    let a := stepV2 x
    let y := S x
    1 ≤ a ∧ 2 ^ a * y = 3 * x + 1 ∧ (2 ^ a * y) % 3 = 1 ∧ x = (2 ^ a * y) / 3 ∧
    x % 3 ^ n = ((2 ^ a * y) % 3 ^ (n + 1)) / 3 := by
  have ha1 : 1 ≤ stepV2 x := stepV2_ge_one hodd
  have hS := S_spec hodd
  have hmod3 : (2 ^ stepV2 x * S x) % 3 = 1 := by rw [hS.1]; omega
  have hdiv3 : x = (2 ^ stepV2 x * S x) / 3 := by rw [hS.1]; omega
  have hmod_pow3 : x % 3 ^ n = ((2 ^ stepV2 x * S x) % 3 ^ (n + 1)) / 3 := by
    conv => lhs; rw [hdiv3]
    exact div3_mod_pow3 (2 ^ stepV2 x * S x) n
  exact ⟨ha1, hS.1, hmod3, hdiv3, hmod_pow3⟩

/-- Scalar harmonic-step bound: for `a ≥ 1` and `y ≥ Ymin ≥ 2`,
    `inv (ofNat ((2^a * y - 1) / 3)) ≤ (1 + inv (ofNat Ymin)) * (3 * inv (ofNat (2^a)) * inv (ofNat y))`
    whenever `(2^a * y) % 3 = 1`. -/
private theorem inv_preimage_le {a y Ymin : Nat} (ha : 1 ≤ a) (hY : 2 ≤ Ymin) (hy : Ymin ≤ y)
    (hmod : (2 ^ a * y) % 3 = 1) :
    inv (ofNat ((2 ^ a * y) / 3)) ≤
      (1 + inv (ofNat Ymin)) * (3 * inv (ofNat (2 ^ a)) * inv (ofNat y)) := by
  have h2a_ge2 : 2 ≤ 2 ^ a := by
    have h1 := Nat.pow_le_pow_right (by decide : 0 < 2) ha
    simpa using h1
  have h2ay_ge4 : 4 ≤ 2 ^ a * y := Nat.mul_le_mul h2a_ge2 (by omega : 2 ≤ y)
  have hx_eq : 3 * ((2 ^ a * y) / 3) = 2 ^ a * y - 1 := by omega
  have hx_pos : 0 < (2 ^ a * y) / 3 := by omega
  have h2a_pos : (0 : EReal) < ofNat (2 ^ a) := ofNat_pos (pow2_pos_ptb a)
  have hy_pos : (0 : EReal) < ofNat y := ofNat_pos (by omega)
  have hY_pos : (0 : EReal) < ofNat Ymin := ofNat_pos (by omega)
  have hxR_pos : (0 : EReal) < ofNat ((2 ^ a * y) / 3) := ofNat_pos hx_pos
  -- Equivalent after clearing positive denominators:
  -- `Ymin * (2^a * y) ≤ (Ymin + 1) * (2^a * y - 1)` ↔ `Ymin + 1 ≤ 2^a * y`!
  have hnat : Ymin * (2 ^ a * y) ≤ (Ymin + 1) * (3 * ((2 ^ a * y) / 3)) := by
    rw [hx_eq]
    have h2ay_ge : Ymin + 1 ≤ 2 ^ a * y := by
      have : 2 * Ymin ≤ 2 ^ a * y := Nat.mul_le_mul h2a_ge2 hy
      omega
    have h1 : (Ymin + 1) * (2 ^ a * y - 1) + (Ymin + 1) = (Ymin + 1) * (2 ^ a * y) := by
      have : 2 ^ a * y = (2 ^ a * y - 1) + 1 := by omega
      conv => rhs; rw [this, Nat.mul_add, Nat.mul_one]
    have h2 : (Ymin + 1) * (2 ^ a * y) = Ymin * (2 ^ a * y) + 2 ^ a * y := by
      rw [Nat.add_mul, Nat.one_mul]
    omega
  have hR := ofNat_le_iff.mpr hnat
  rw [ofNat_mul, ofNat_mul, ofNat_mul, ofNat_mul, ofNat_add, ofNat_one] at hR
  have h3 : ofNat 3 = (3 : EReal) := rfl
  rw [h3] at hR
  have hcY := mul_inv_cancel (ne_of_lt hY_pos).symm
  have hc2 := mul_inv_cancel (ne_of_lt h2a_pos).symm
  have hcy := mul_inv_cancel (ne_of_lt hy_pos).symm
  have hcx := mul_inv_cancel (ne_of_lt hxR_pos).symm
  have hscale_pos : 0 < inv (ofNat Ymin) * inv (ofNat (2 ^ a)) * inv (ofNat y) * inv (ofNat ((2 ^ a * y) / 3)) :=
    mul_pos (mul_pos (mul_pos (inv_pos hY_pos) (inv_pos h2a_pos)) (inv_pos hy_pos)) (inv_pos hxR_pos)
  have hm := mul_le_mul_of_nonneg_right hR (le_of_lt hscale_pos)
  have hL : ofNat Ymin * (ofNat (2 ^ a) * ofNat y) *
      (inv (ofNat Ymin) * inv (ofNat (2 ^ a)) * inv (ofNat y) * inv (ofNat ((2 ^ a * y) / 3))) =
      inv (ofNat ((2 ^ a * y) / 3)) := by grind
  have hR' : (ofNat Ymin + 1) * (3 * ofNat ((2 ^ a * y) / 3)) *
      (inv (ofNat Ymin) * inv (ofNat (2 ^ a)) * inv (ofNat y) * inv (ofNat ((2 ^ a * y) / 3))) =
      (1 + inv (ofNat Ymin)) * (3 * inv (ofNat (2 ^ a)) * inv (ofNat y)) := by grind
  rwa [hL, hR'] at hm

/-- **Exact 1-Step Syracuse Weighted-Harmonic Pushforward**:
    For EVERY `n, Xmax, Ymax, Ymin` (`2 ≤ Ymin`), and nonneg `F : Nat → EReal`:
    summing `syrDens n x / x * F (S x)` over odd `x < Xmax` with `Ymin ≤ S x < Ymax`
    is at most `(1 + 1 / Ymin) * ∑_{y < Ymax, y odd, Ymin ≤ y} (syrDens (n + 1) y / y) * F y`! -/
theorem syr_one_step_pushforward_le (n Xmax Ymin Ymax : Nat) (hYmin : 2 ≤ Ymin)
    (F : Nat → EReal) (hF_nn : ∀ y, 0 ≤ F y) :
    sumRangeR Xmax (fun x =>
      if x % 2 = 1 ∧ Ymin ≤ S x ∧ S x < Ymax then
        syrDens n x * inv (ofNat x) * F (S x)
      else 0) ≤
    (1 + inv (ofNat Ymin)) *
      sumRangeR Ymax (fun y =>
        if y % 2 = 1 ∧ Ymin ≤ y then
          syrDens (n + 1) y * inv (ofNat y) * F y
        else 0) := by
  let Amax := 3 * Xmax + 2
  have ha_lt : ∀ x, x < Xmax → x % 2 = 1 → stepV2 x ≤ Amax := by
    intro x hx hodd
    have hS := S_spec hodd
    have hpow_le : stepV2 x ≤ 2 ^ stepV2 x := le_two_pow_ptb (stepV2 x)
    have hmul : 2 ^ stepV2 x * 1 ≤ 2 ^ stepV2 x * S x := Nat.mul_le_mul_left _ hS.2.1
    rw [Nat.mul_one, hS.1] at hmul
    dsimp only [Amax]; omega
  -- Rewrite LHS as a double sum over `(y, i)` with `a = i + 1` where `x = (2^a * y) / 3`!
  have hreidx :
      sumRangeR Xmax (fun x =>
        if x % 2 = 1 ∧ Ymin ≤ S x ∧ S x < Ymax then
          syrDens n x * inv (ofNat x) * F (S x)
        else 0) ≤
      sumRangeR Ymax (fun y =>
        if y % 2 = 1 ∧ Ymin ≤ y then
          sumRangeR Amax (fun i =>
            let a := i + 1
            if (2 ^ a * y) % 3 = 1 then
              syrDens n ((2 ^ a * y) / 3) * inv (ofNat ((2 ^ a * y) / 3)) * F y
            else 0)
        else 0) := by
    -- Inject each good `x < Xmax` to the unique pair `(S x, stepV2 x - 1)`!
    have hpt : ∀ x, x < Xmax →
        (if x % 2 = 1 ∧ Ymin ≤ S x ∧ S x < Ymax then
          syrDens n x * inv (ofNat x) * F (S x)
        else 0) =
        sumRangeR Ymax (fun y => sumRangeR Amax (fun i =>
          if y = S x ∧ i + 1 = stepV2 x ∧ x % 2 = 1 ∧ Ymin ≤ S x ∧ S x < Ymax then
            syrDens n x * inv (ofNat x) * F (S x)
          else 0)) := by
      intro x hx
      by_cases hc : x % 2 = 1 ∧ Ymin ≤ S x ∧ S x < Ymax
      · simp only [hc, and_true, ↓reduceIte]
        have ha1 : 1 ≤ stepV2 x := stepV2_ge_one hc.1
        have ha_le : stepV2 x ≤ Amax := ha_lt x hx hc.1
        have hinner : ∀ y, y < Ymax →
            sumRangeR Amax (fun i =>
              if y = S x ∧ i + 1 = stepV2 x then syrDens n x * inv (ofNat x) * F (S x) else 0) =
            if y = S x then syrDens n x * inv (ofNat x) * F (S x) else 0 := by
          intro y _
          by_cases hy : y = S x
          · simp only [hy, true_and, ↓reduceIte]
            have hcongr : sumRangeR Amax (fun i => if i + 1 = stepV2 x then syrDens n x * inv (ofNat x) * F (S x) else 0) =
                sumRangeR Amax (fun i => if i = stepV2 x - 1 then syrDens n x * inv (ofNat x) * F (S x) else 0) :=
              sumRangeR_congr fun i _ => by
                have hiff : i + 1 = stepV2 x ↔ i = stepV2 x - 1 := by omega
                simp only [hiff]
            rw [hcongr, sumRangeR_ite_eq Amax (stepV2 x - 1) _ (by omega)]
          · simp only [hy, false_and, ↓reduceIte, sumRangeR_zero_fn]
        rw [sumRangeR_congr hinner, sumRangeR_ite_eq Ymax (S x) _ hc.2.2]
      · simp only [hc, and_false, ↓reduceIte, sumRangeR_zero_fn]
    rw [sumRangeR_congr hpt, sumRangeR_swap]
    apply sumRangeR_le; intro y _
    rw [sumRangeR_swap]
    by_cases hy_ok : y % 2 = 1 ∧ Ymin ≤ y
    · rw [ptb_if_pos hy_ok]
      apply sumRangeR_le; intro i _
      dsimp only
      let a := i + 1
      by_cases hm3 : (2 ^ a * y) % 3 = 1
      · change _ ≤ if (2 ^ a * y) % 3 = 1 then syrDens n ((2 ^ a * y) / 3) * inv (ofNat ((2 ^ a * y) / 3)) * F y else 0
        rw [ptb_if_pos hm3]
        let x0 := (2 ^ a * y) / 3
        have hle_single : sumRangeR Xmax (fun x =>
            if y = S x ∧ i + 1 = stepV2 x ∧ x % 2 = 1 ∧ Ymin ≤ S x ∧ S x < Ymax then
              syrDens n x * inv (ofNat x) * F (S x)
            else 0) ≤
            sumRangeR Xmax (fun x =>
              if x = x0 then syrDens n x0 * inv (ofNat x0) * F y else 0) := by
          apply sumRangeR_le; intro x _
          by_cases hcond : y = S x ∧ i + 1 = stepV2 x ∧ x % 2 = 1 ∧ Ymin ≤ S x ∧ S x < Ymax
          · have hpr := S_preimage_props (n := n) hcond.2.2.1
            have hx_eq : x = x0 := by
              dsimp only [x0, a]; rw [hcond.1, hcond.2.1]; exact hpr.2.2.2.1
            rw [ptb_if_pos hcond, ptb_if_pos hx_eq, ← hcond.1, hx_eq]; exact le_refl _
          · rw [ptb_if_neg hcond]
            split
            · exact mul_nonneg (mul_nonneg (syrDens_nonneg n x0) (le_of_lt (inv_pos (ofNat_pos (by
                have h2a : 2 ≤ 2 ^ a := by have := Nat.pow_le_pow_right (by decide : 0 < 2) (by dsimp only [a]; omega : 1 ≤ a); simpa using this
                have hy2 : 2 ≤ y := by omega
                have : 4 ≤ 2 ^ a * y := Nat.mul_le_mul h2a hy2
                dsimp only [x0]; omega))))) (hF_nn y)
            · exact le_refl 0
        refine le_trans hle_single ?_
        by_cases hx0_lt : x0 < Xmax
        · rw [sumRangeR_ite_eq Xmax x0 _ hx0_lt]; exact le_refl _
        · have hz : sumRangeR Xmax (fun x => if x = x0 then syrDens n x0 * inv (ofNat x0) * F y else 0) = 0 := by
            rw [sumRangeR_congr (g := fun _ => 0) (fun x hx => by
              have hne : x ≠ x0 := by omega
              rw [ptb_if_neg hne]), sumRangeR_zero_fn]
          rw [hz]
          exact mul_nonneg (mul_nonneg (syrDens_nonneg n x0) (le_of_lt (inv_pos (ofNat_pos (by
            have h2a : 2 ≤ 2 ^ a := by have := Nat.pow_le_pow_right (by decide : 0 < 2) (by dsimp only [a]; omega : 1 ≤ a); simpa using this
            have hy2 : 2 ≤ y := by omega
            have : 4 ≤ 2 ^ a * y := Nat.mul_le_mul h2a hy2
            omega))))) (hF_nn y)
      · change _ ≤ if (2 ^ a * y) % 3 = 1 then syrDens n ((2 ^ a * y) / 3) * inv (ofNat ((2 ^ a * y) / 3)) * F y else 0
        rw [ptb_if_neg hm3]
        have hz : sumRangeR Xmax (fun x =>
            if y = S x ∧ i + 1 = stepV2 x ∧ x % 2 = 1 ∧ Ymin ≤ S x ∧ S x < Ymax then
              syrDens n x * inv (ofNat x) * F (S x)
            else 0) = 0 := by
          rw [sumRangeR_congr (g := fun _ => 0) (fun x _ => by
            have hnf : ¬ (y = S x ∧ i + 1 = stepV2 x ∧ x % 2 = 1 ∧ Ymin ≤ S x ∧ S x < Ymax) := by
              intro hc
              have hpr := S_preimage_props (n := n) hc.2.2.1
              have : (2 ^ a * y) % 3 = 1 := by dsimp only [a]; rw [hc.1, hc.2.1]; exact hpr.2.2.1
              exact hm3 this
            rw [ptb_if_neg hnf]), sumRangeR_zero_fn]
        rw [hz]; exact le_refl 0
    · rw [ptb_if_neg hy_ok]
      have hz : sumRangeR Amax (fun i => sumRangeR Xmax (fun x =>
          if y = S x ∧ i + 1 = stepV2 x ∧ x % 2 = 1 ∧ Ymin ≤ S x ∧ S x < Ymax then
            syrDens n x * inv (ofNat x) * F (S x)
          else 0)) = 0 := by
        rw [sumRangeR_congr (g := fun _ => 0) (fun i _ => by
          rw [sumRangeR_congr (g := fun _ => 0) (fun x _ => by
            have hnf : ¬ (y = S x ∧ i + 1 = stepV2 x ∧ x % 2 = 1 ∧ Ymin ≤ S x ∧ S x < Ymax) := by
              intro hc
              have hS := S_spec hc.2.2.1
              exact hy_ok ⟨by rw [hc.1]; exact hS.2.2, by rw [hc.1]; exact hc.2.2.2.1⟩
            rw [ptb_if_neg hnf]), sumRangeR_zero_fn]), sumRangeR_zero_fn]
      rw [hz]; exact le_refl 0
  -- Bound each odd `y ≥ Ymin` using `inv_preimage_le` and `syrProb_geom_sum_le`!
  refine le_trans hreidx ?_
  rw [← sumRangeR_mul_left]
  apply sumRangeR_le; intro y _
  by_cases hy_ok : y % 2 = 1 ∧ Ymin ≤ y
  · rw [ptb_if_pos hy_ok, ptb_if_pos hy_ok]
    have hpt_a : ∀ i, i < Amax →
        (let a := i + 1
         if (2 ^ a * y) % 3 = 1 then
           syrDens n ((2 ^ a * y) / 3) * inv (ofNat ((2 ^ a * y) / 3)) * F y
         else 0) ≤
        ((1 + inv (ofNat Ymin)) * ofNat (3 ^ (n + 1)) * inv (ofNat y) * F y) *
          (let a := i + 1
           let z := (2 ^ a * y) % 3 ^ (n + 1)
           inv (ofNat (2 ^ a)) * (if z % 3 = 1 then syrProb n (z / 3) else 0)) := by
      intro i _
      dsimp only
      have hmod3_eq : ((2 ^ (i + 1) * y) % 3 ^ (n + 1)) % 3 = (2 ^ (i + 1) * y) % 3 := by
        have hdvd : 3 ∣ 3 ^ (n + 1) := ⟨3 ^ n, by rw [Nat.pow_succ, Nat.mul_comm]⟩
        exact Nat.mod_mod_of_dvd _ hdvd
      rw [hmod3_eq]
      by_cases hm3 : (2 ^ (i + 1) * y) % 3 = 1
      · simp only [hm3, ↓reduceIte]
        have hinv := inv_preimage_le (a := i + 1) (y := y) (Ymin := Ymin) (by omega) hYmin hy_ok.2 hm3
        have hdiv_mod : ((2 ^ (i + 1) * y) / 3) % 3 ^ n = ((2 ^ (i + 1) * y) % 3 ^ (n + 1)) / 3 :=
          div3_mod_pow3 (2 ^ (i + 1) * y) n
        unfold syrDens
        rw [hdiv_mod]
        have hpow3 : ofNat (3 ^ (n + 1)) = ofNat (3 ^ n) * 3 := by
          rw [Nat.pow_succ, ofNat_mul]; rfl
        have hnn1 : 0 ≤ ofNat (3 ^ n) * syrProb n (((2 ^ (i + 1) * y) % 3 ^ (n + 1)) / 3) :=
          mul_nonneg (ofNat_nonneg _) (syrProb_nonneg n _)
        have hm1 := mul_le_mul_of_nonneg_left hinv hnn1
        have hm2 := mul_le_mul_of_nonneg_right hm1 (hF_nn y)
        rw [hpow3]; grind
      · simp only [hm3, ↓reduceIte, mul_zero]; exact le_refl 0
    have hsum_a := sumRangeR_le hpt_a
    rw [sumRangeR_mul_left] at hsum_a
    have hgeom := syrProb_geom_sum_le n Amax y
    have hfac_nn : 0 ≤ (1 + inv (ofNat Ymin)) * ofNat (3 ^ (n + 1)) * inv (ofNat y) * F y :=
      mul_nonneg (mul_nonneg (mul_nonneg (by have := inv_pos (ofNat_pos (by omega : 0 < Ymin)); grind)
        (ofNat_nonneg _)) (le_of_lt (inv_pos (ofNat_pos (by omega : 0 < y))))) (hF_nn y)
    have hcomb := le_trans hsum_a (mul_le_mul_of_nonneg_left hgeom hfac_nn)
    unfold syrDens
    have hre : (1 + inv (ofNat Ymin)) * ofNat (3 ^ (n + 1)) * inv (ofNat y) * F y *
        syrProb (n + 1) (y % 3 ^ (n + 1)) =
        (1 + inv (ofNat Ymin)) * (ofNat (3 ^ (n + 1)) * syrProb (n + 1) (y % 3 ^ (n + 1)) * inv (ofNat y) * F y) := by
      clear hreidx hpt_a hsum_a hgeom hfac_nn hcomb
      grind
    rwa [hre] at hcomb
  · rw [ptb_if_neg hy_ok, ptb_if_neg hy_ok, mul_zero]; exact le_refl 0

/-- **Exact `K`-Step Syracuse Weighted-Harmonic Pushforward**:
    Iterating `syr_one_step_pushforward_le` `K` times!
    For EVERY `K, n, Xmax, Ymin` (`2 ≤ Ymin`), and EVERY nonneg `F : Nat → EReal` with support `< Ymax`:
    summing `syrDens n x / x * F (iter S K x)` over odd `x < Xmax` whose ENTIRE `K`-step Syracuse
    trajectory stays `≥ Ymin` (and `< Ymax`) is at most
    `(1 + 1 / Ymin)^K * ∑_{y < Ymax, y odd, Ymin ≤ y} (syrDens (n + K) y / y) * F y`! -/
theorem syr_K_pushforward_le (K : Nat) :
    ∀ (n Xmax Ymin Ymax : Nat), 2 ≤ Ymin →
      ∀ (F : Nat → EReal), (∀ y, 0 ≤ F y) →
        sumRangeR Xmax (fun x =>
          if x % 2 = 1 ∧ (∀ j, j ≤ K → Ymin ≤ iter S j x ∧ iter S j x < Ymax) then
            syrDens n x * inv (ofNat x) * F (iter S K x)
          else 0) ≤
        (1 + inv (ofNat Ymin)) ^ K *
          sumRangeR Ymax (fun y =>
            if y % 2 = 1 ∧ Ymin ≤ y then
              syrDens (n + K) y * inv (ofNat y) * F y
            else 0) := by
  induction K with
  | zero =>
    intro n Xmax Ymin Ymax _ F hF_nn
    have hpow0 : (1 + inv (ofNat Ymin)) ^ 0 = 1 := rfl
    rw [hpow0, one_mul, Nat.add_zero]
    -- Every good `x` has `x < Xmax` and `x < Ymax`, so it embeds in `sumRangeR Ymax`!
    let M := max Xmax Ymax
    have hY_eq : sumRangeR M (fun x =>
        if x % 2 = 1 ∧ Ymin ≤ x ∧ x < Ymax then
          syrDens n x * inv (ofNat x) * F x
        else 0) =
        sumRangeR Ymax (fun y =>
          if y % 2 = 1 ∧ Ymin ≤ y then
            syrDens n y * inv (ofNat y) * F y
          else 0) := by
      have hsp : M = Ymax + (M - Ymax) := by dsimp only [M]; omega
      rw [hsp, sumRangeR_append]
      have htail : sumRangeR (M - Ymax) (fun j =>
          if (Ymax + j) % 2 = 1 ∧ Ymin ≤ Ymax + j ∧ Ymax + j < Ymax then
            syrDens n (Ymax + j) * inv (ofNat (Ymax + j)) * F (Ymax + j)
          else 0) = 0 := by
        rw [sumRangeR_congr (g := fun _ => 0) (fun j _ => by
          have hnf : ¬ ((Ymax + j) % 2 = 1 ∧ Ymin ≤ Ymax + j ∧ Ymax + j < Ymax) := by omega
          rw [ptb_if_neg hnf]), sumRangeR_zero_fn]
      rw [htail, add_zero]
      apply sumRangeR_congr; intro y hy
      by_cases hc : y % 2 = 1 ∧ Ymin ≤ y
      · rw [ptb_if_pos (⟨hc.1, hc.2, hy⟩ : y % 2 = 1 ∧ Ymin ≤ y ∧ y < Ymax), ptb_if_pos hc]
      · have hnf : ¬ (y % 2 = 1 ∧ Ymin ≤ y ∧ y < Ymax) := fun h => hc ⟨h.1, h.2.1⟩
        rw [ptb_if_neg hnf, ptb_if_neg hc]
    rw [← hY_eq]
    have hsp : M = Xmax + (M - Xmax) := by dsimp only [M]; omega
    have hX_le_M : sumRangeR Xmax (fun x =>
        if x % 2 = 1 ∧ Ymin ≤ x ∧ x < Ymax then
          syrDens n x * inv (ofNat x) * F x
        else 0) ≤
        sumRangeR M (fun x =>
          if x % 2 = 1 ∧ Ymin ≤ x ∧ x < Ymax then
            syrDens n x * inv (ofNat x) * F x
          else 0) := by
      rw [hsp, sumRangeR_append]
      have hnn : 0 ≤ sumRangeR (M - Xmax) (fun j =>
          if (Xmax + j) % 2 = 1 ∧ Ymin ≤ Xmax + j ∧ Xmax + j < Ymax then
            syrDens n (Xmax + j) * inv (ofNat (Xmax + j)) * F (Xmax + j)
          else 0) :=
        sumRangeR_nonneg fun j _ => by
          split
          · rename_i hc
            exact mul_nonneg (mul_nonneg (syrDens_nonneg n _) (le_of_lt (inv_pos (ofNat_pos (by omega))))) (hF_nn _)
          · exact le_refl 0
      grind
    refine le_trans ?_ hX_le_M
    apply sumRangeR_le; intro x _
    have hiff : (∀ j, j ≤ 0 → Ymin ≤ iter S j x ∧ iter S j x < Ymax) ↔ (Ymin ≤ x ∧ x < Ymax) :=
      ⟨fun h => h 0 (Nat.le_refl 0), fun h j hj => by
        have hj0 : j = 0 := by omega
        subst hj0; exact h⟩
    by_cases hc : x % 2 = 1 ∧ Ymin ≤ x ∧ x < Ymax
    · have hc' : x % 2 = 1 ∧ (∀ j, j ≤ 0 → Ymin ≤ iter S j x ∧ iter S j x < Ymax) := ⟨hc.1, hiff.mpr hc.2⟩
      rw [ptb_if_pos hc', ptb_if_pos hc]; exact le_refl _
    · have hc' : ¬ (x % 2 = 1 ∧ (∀ j, j ≤ 0 → Ymin ≤ iter S j x ∧ iter S j x < Ymax)) :=
        fun h => hc ⟨h.1, hiff.mp h.2⟩
      rw [ptb_if_neg hc', ptb_if_neg hc]; exact le_refl 0
  | succ K ih =>
    intro n Xmax Ymin Ymax hYmin F hF_nn
    -- Define `G y := if (∀ j ≤ K, Ymin ≤ iter S j y ∧ iter S j y < Ymax) then F (iter S K y) else 0`
    let G : Nat → EReal := fun y =>
      if ∀ j, j ≤ K → Ymin ≤ iter S j y ∧ iter S j y < Ymax then F (iter S K y) else 0
    have hG_nn : ∀ y, 0 ≤ G y := fun y => by
      dsimp only [G]; split
      · exact hF_nn _
      · exact le_refl 0
    have hstep1 :
        sumRangeR Xmax (fun x =>
          if x % 2 = 1 ∧ (∀ j, j ≤ K + 1 → Ymin ≤ iter S j x ∧ iter S j x < Ymax) then
            syrDens n x * inv (ofNat x) * F (iter S (K + 1) x)
          else 0) ≤
        sumRangeR Xmax (fun x =>
          if x % 2 = 1 ∧ Ymin ≤ S x ∧ S x < Ymax then
            syrDens n x * inv (ofNat x) * G (S x)
          else 0) := by
      apply sumRangeR_le; intro x _
      by_cases hall : x % 2 = 1 ∧ (∀ j, j ≤ K + 1 → Ymin ≤ iter S j x ∧ iter S j x < Ymax)
      · have h1 := hall.2 1 (by omega)
        have hS1 : iter S 1 x = S x := rfl
        rw [hS1] at h1
        have hsub : ∀ j, j ≤ K → Ymin ≤ iter S j (S x) ∧ iter S j (S x) < Ymax := fun j hj => by
          have := hall.2 (j + 1) (by omega)
          rwa [iter_succ_left S j x] at this
        have hSK : iter S (K + 1) x = iter S K (S x) := iter_succ_left S K x
        have h1ok : x % 2 = 1 ∧ Ymin ≤ S x ∧ S x < Ymax := ⟨hall.1, h1⟩
        rw [ptb_if_pos hall, ptb_if_pos h1ok]
        dsimp only [G]
        rw [ptb_if_pos hsub, hSK]
        exact le_refl _
      · rw [ptb_if_neg hall]
        split
        · rename_i hc
          have hx_pos : 0 < x := by omega
          exact mul_nonneg (mul_nonneg (syrDens_nonneg n x) (le_of_lt (inv_pos (ofNat_pos hx_pos)))) (hG_nn _)
        · exact le_refl 0
    have hpush1 := syr_one_step_pushforward_le n Xmax Ymin Ymax hYmin G hG_nn
    have hpushK := ih (n + 1) Ymax Ymin Ymax hYmin F hF_nn
    have hG_eq : sumRangeR Ymax (fun y =>
        if y % 2 = 1 ∧ Ymin ≤ y then syrDens (n + 1) y * inv (ofNat y) * G y else 0) =
        sumRangeR Ymax (fun y =>
          if y % 2 = 1 ∧ (∀ j, j ≤ K → Ymin ≤ iter S j y ∧ iter S j y < Ymax) then
            syrDens (n + 1) y * inv (ofNat y) * F (iter S K y)
          else 0) := by
      apply sumRangeR_congr; intro y hy
      dsimp only [G]
      by_cases hy_all : y % 2 = 1 ∧ (∀ j, j ≤ K → Ymin ≤ iter S j y ∧ iter S j y < Ymax)
      · have h0 := hy_all.2 0 (Nat.zero_le K)
        have hS0 : iter S 0 y = y := rfl
        rw [hS0] at h0
        have hy1 : y % 2 = 1 ∧ Ymin ≤ y := ⟨hy_all.1, h0.1⟩
        rw [ptb_if_pos hy1, ptb_if_pos hy_all.2, ptb_if_pos hy_all]
      · rw [ptb_if_neg hy_all]
        by_cases h1 : y % 2 = 1 ∧ Ymin ≤ y
        · have hnotK : ¬ (∀ j, j ≤ K → Ymin ≤ iter S j y ∧ iter S j y < Ymax) :=
            fun h => hy_all ⟨h1.1, h⟩
          rw [ptb_if_pos h1, ptb_if_neg hnotK, mul_zero]
        · rw [ptb_if_neg h1]
    rw [hG_eq] at hpush1
    have h1Y_nn : 0 ≤ 1 + inv (ofNat Ymin) := by
      have := inv_pos (ofNat_pos (by omega : 0 < Ymin)); grind
    have hcomb := le_trans hstep1 (le_trans hpush1 (mul_le_mul_of_nonneg_left hpushK h1Y_nn))
    have hpow_succ : (1 + inv (ofNat Ymin)) ^ (K + 1) = (1 + inv (ofNat Ymin)) * (1 + inv (ofNat Ymin)) ^ K := by
      change (1 + inv (ofNat Ymin)) ^ K * (1 + inv (ofNat Ymin)) = _; rw [mul_comm]
    have hadd_eq : n + 1 + K = n + (K + 1) := by omega
    rw [hadd_eq] at hcomb
    rw [hpow_succ, mul_assoc]; exact hcomb

/-! ### Part 3: Constructive CRT Averaging, `totalShift` ↔ `oddCount`, & Chebyshev Tails -/

/-- Constructive CRT product sum on `[0, 2^L * 3^n)`:
    `∑_{x < 2^L * 3^n} f (x % 2^L) * g (x % 3^n) = (∑_{a < 2^L} f a) * (∑_{b < 3^n} g b)`. -/
theorem crt_sum_mul_pow2_pow3 (L n : Nat) (f g : Nat → EReal) :
    sumRangeR (2 ^ L * 3 ^ n) (fun x => f (x % 2 ^ L) * g (x % 3 ^ n)) =
    sumRangeR (2 ^ L) f * sumRangeR (3 ^ n) g := by
  let M := 2 ^ L
  let N := 3 ^ n
  have hM_pos : 0 < M := pow2_pos_ptb L
  have hN_pos : 0 < N := pow3_pos_ptb n
  have hdecomp : sumRangeR (M * N) (fun x => f (x % M) * g (x % N)) =
      sumRangeR M (fun a => f a * sumRangeR N (fun q => g ((a + q * M) % N))) := by
    rw [Nat.mul_comm M N, sumRangeR_mul_decomp N M]
    apply sumRangeR_congr; intro a ha
    rw [← sumRangeR_mul_left]
    apply sumRangeR_congr; intro q _
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]
  change sumRangeR (M * N) (fun x => f (x % M) * g (x % N)) = sumRangeR M f * sumRangeR N g
  rw [hdecomp, ← sumRangeR_mul_right]
  apply sumRangeR_congr; intro a _
  congr 1
  -- Show `q ↦ (a + q * 2^L) % 3^n` is a bijection on `[0, 3^n)`!
  cases n with
  | zero =>
    dsimp only [N]; rw [Nat.pow_zero, sumRangeR_succ, sumRangeR_zero, zero_add,
      sumRangeR_succ, sumRangeR_zero, zero_add, Nat.mod_one]
  | succ k =>
    have hN_gt1 : 1 < N := by dsimp only [N]; have := pow3_pos_ptb k; rw [Nat.pow_succ]; omega
    have hN_odd : N % 2 = 1 := pow3_odd_ptb (k + 1)
    have hinv2 : (2 * inv2Mod N) % N = 1 := by
      unfold inv2Mod
      have h1 : 2 * ((N + 1) / 2) = N + 1 := by omega
      rw [h1, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hN_gt1]
    have hinv2e : ∀ e, (2 ^ e * inv2Mod N ^ e) % N = 1 := by
      intro e
      induction e with
      | zero => simp only [Nat.pow_zero, Nat.mul_one, Nat.mod_eq_of_lt hN_gt1]
      | succ e' ihe =>
        rw [Nat.pow_succ, Nat.pow_succ]
        have hre : 2 ^ e' * 2 * (inv2Mod N ^ e' * inv2Mod N) = (2 ^ e' * inv2Mod N ^ e') * (2 * inv2Mod N) := by grind
        rw [hre, Nat.mul_mod, ihe, hinv2, Nat.mul_one, Nat.mod_eq_of_lt hN_gt1]
    have hinv2L : (M * inv2Mod N ^ L) % N = 1 := hinv2e L
    let invM := inv2Mod N ^ L
    let fwd : Nat → Nat := fun q => (a + q * M) % N
    let bwd : Nat → Nat := fun b => (invM * (b + N - a % N)) % N
    apply sumRangeR_bij N fwd bwd g
    · intro q _; exact Nat.mod_lt _ hN_pos
    · intro b _; exact Nat.mod_lt _ hN_pos
    · intro q hq
      dsimp only [fwd, bwd, invM]
      have hsub_mod : ((a + q * M) % N + N - a % N) % N = (q * M) % N := by
        have hlt : a % N < N := Nat.mod_lt a hN_pos
        have hadd : ((a + q * M) % N + N - a % N) + a % N = (a + q * M) % N + N := by omega
        have h1 : (((a + q * M) % N + N - a % N) + a % N) % N = (a + q * M) % N := by
          rw [hadd, Nat.add_mod_right, Nat.mod_mod]
        have h2 : ((q * M) % N + a % N) % N = (a + q * M) % N := by
          rw [Nat.add_comm, ← Nat.add_mod]
        have h3 : (a + q * M) % N = (a % N + (q * M) % N) % N := Nat.add_mod a (q * M) N
        have hlt2 : (q * M) % N < N := Nat.mod_lt _ hN_pos
        by_cases hc : a % N + (q * M) % N < N
        · rw [Nat.mod_eq_of_lt hc] at h3
          rw [h3]
          have : a % N + (q * M) % N + N - a % N = (q * M) % N + N := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
        · have hge : N ≤ a % N + (q * M) % N := by omega
          have hlt3 : a % N + (q * M) % N - N < N := by omega
          have hmod_eq : (a % N + (q * M) % N) % N = a % N + (q * M) % N - N := by
            have : a % N + (q * M) % N = (a % N + (q * M) % N - N) + N := by omega
            conv => lhs; rw [this]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt3]
          rw [hmod_eq] at h3
          rw [h3]
          have : a % N + (q * M) % N - N + N - a % N = (q * M) % N := by omega
          rw [this, Nat.mod_eq_of_lt hlt2]
      rw [Nat.mul_mod, hsub_mod, ← Nat.mul_mod]
      have hre : inv2Mod N ^ L * (q * M) = q * (M * inv2Mod N ^ L) := by grind
      rw [hre, Nat.mul_mod, hinv2L, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt hq]
    · intro b hb
      dsimp only [fwd, bwd, invM]
      rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      have hre : inv2Mod N ^ L * (b + N - a % N) * M = (M * inv2Mod N ^ L) * (b + N - a % N) := by grind
      rw [hre, Nat.mul_mod, hinv2L, Nat.one_mul, Nat.mod_mod, ← Nat.add_mod]
      have hlt : a % N < N := Nat.mod_lt a hN_pos
      have hadd : (a + (b + N - a % N)) % N = (a % N + (b + N - a % N)) % N :=
        calc (a + (b + N - a % N)) % N
            = (a % N + (b + N - a % N) % N) % N := Nat.add_mod _ _ _
          _ = (a % N % N + (b + N - a % N) % N) % N := by rw [Nat.mod_mod]
          _ = (a % N + (b + N - a % N)) % N := (Nat.add_mod _ _ _).symm
      have hcancel : a % N + (b + N - a % N) = b + N := by omega
      rw [hadd, hcancel, Nat.add_mod_right, Nat.mod_eq_of_lt hb]

/-- Universal 5-line periodic harmonic shell bound:
    for ANY `P ≥ 1`, ANY nonneg `F : Nat → EReal`, and ANY `m : Nat`,
    `∑_{d < 2^m} F ((2^m + d) % P) / (2^m + d) ≤ (1 + P / 2^m) * (∑_{r < P} F r) / P`. -/
theorem shell_periodic_harm_le (P m : Nat) (hP : 1 ≤ P) (F : Nat → EReal)
    (hF_nn : ∀ r, 0 ≤ F r) :
    sumRangeR (2 ^ m) (fun d => F ((2 ^ m + d) % P) * inv (ofNat (2 ^ m + d))) ≤
    (1 + ofNat P * inv (ofNat (2 ^ m))) * (sumRangeR P F * inv (ofNat P)) := by
  have h2m_pos : (0 : EReal) < ofNat (2 ^ m) := ofNat_pos (pow2_pos_ptb m)
  have hP_pos : (0 : EReal) < ofNat P := ofNat_pos (by omega)
  -- Step 1: `inv (2^m + d) ≤ inv (2^m)`
  have h1 : sumRangeR (2 ^ m) (fun d => F ((2 ^ m + d) % P) * inv (ofNat (2 ^ m + d))) ≤
      inv (ofNat (2 ^ m)) * sumRangeR (2 ^ m) (fun d => F ((2 ^ m + d) % P)) := by
    rw [← sumRangeR_mul_left]
    apply sumRangeR_le; intro d _
    have hle : inv (ofNat (2 ^ m + d)) ≤ inv (ofNat (2 ^ m)) :=
      inv_le_inv h2m_pos (ofNat_le_iff.mpr (by omega))
    have hm := mul_le_mul_of_nonneg_left hle (hF_nn ((2 ^ m + d) % P))
    rw [mul_comm (inv (ofNat (2 ^ m)))]; exact hm
  -- Step 2: cover `2^m` by `Q + 1` complete blocks of length `P` (`Q = 2^m / P`)
  let Q := 2 ^ m / P
  have hQ_cover : 2 ^ m ≤ (Q + 1) * P := by
    dsimp only [Q]
    have hdm := Nat.div_add_mod (2 ^ m) P
    have hlt := Nat.mod_lt (2 ^ m) (by omega : 0 < P)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (2 ^ m / P) P]; omega
  have h2 : sumRangeR (2 ^ m) (fun d => F ((2 ^ m + d) % P)) ≤
      sumRangeR ((Q + 1) * P) (fun d => F ((2 ^ m + d) % P)) := by
    have hsp : (Q + 1) * P = 2 ^ m + ((Q + 1) * P - 2 ^ m) := by omega
    rw [hsp, sumRangeR_append]
    have hnn : 0 ≤ sumRangeR ((Q + 1) * P - 2 ^ m) (fun j => F ((2 ^ m + (2 ^ m + j)) % P)) :=
      sumRangeR_nonneg fun j _ => hF_nn _
    grind
  have hblocks : sumRangeR ((Q + 1) * P) (fun d => F ((2 ^ m + d) % P)) =
      ofNat (Q + 1) * sumRangeR P F := by
    rw [sumRangeR_div_mod (Q + 1) P]
    have hblk : ∀ q, sumRangeR P (fun r => F ((2 ^ m + (q * P + r)) % P)) = sumRangeR P F := by
      intro q
      have hcongr : ∀ r, (2 ^ m + (q * P + r)) % P = (r + 2 ^ m) % P := fun r => by
        have hre : 2 ^ m + (q * P + r) = (r + 2 ^ m) + q * P := by omega
        rw [hre, Nat.add_mul_mod_self_right]
      rw [sumRangeR_congr (fun r _ => congrArg F (hcongr r))]
      exact sumRangeR_add_mod_bij P (2 ^ m) (by omega) F
    rw [sumRangeR_congr (fun q _ => hblk q), sumRangeR_const]
  have hQ_le : ofNat (Q + 1) ≤ (ofNat (2 ^ m) + ofNat P) * inv (ofNat P) := by
    have hnat : (Q + 1) * P ≤ 2 ^ m + P := by
      dsimp only [Q]
      have hdm := Nat.div_add_mod (2 ^ m) P
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (2 ^ m / P) P]; omega
    have hR := ofNat_le_iff.mpr hnat
    rw [ofNat_mul, ofNat_add (2 ^ m) P] at hR
    have hm := mul_le_mul_of_nonneg_right hR (le_of_lt (inv_pos hP_pos))
    have hcan := mul_inv_cancel (ne_of_lt hP_pos).symm
    rw [mul_assoc, hcan, mul_one] at hm
    exact hm
  have hsum_nn : 0 ≤ sumRangeR P F := sumRangeR_nonneg fun r _ => hF_nn r
  have h3 := le_trans h1 (mul_le_mul_of_nonneg_left (le_trans h2 (by rw [hblocks]; exact le_refl _))
    (le_of_lt (inv_pos h2m_pos)))
  have h4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hQ_le hsum_nn)
    (le_of_lt (inv_pos h2m_pos))
  have hcan2 := mul_inv_cancel (ne_of_lt h2m_pos).symm
  have hident : inv (ofNat (2 ^ m)) * ((ofNat (2 ^ m) + ofNat P) * inv (ofNat P) * sumRangeR P F) =
      (1 + ofNat P * inv (ofNat (2 ^ m))) * (sumRangeR P F * inv (ofNat P)) := by grind
  rw [hident] at h4
  exact le_trans h3 h4

/-- In one Syracuse step from odd `x`, `oddCount (stepV2 x) x = 1` and for `t < stepV2 x`,
    `oddCount t x = (if t = 0 then 0 else 1)`. -/
private theorem oddCount_stepV2_props {x : Nat} (hodd : x % 2 = 1) :
    oddCount (stepV2 x) x = 1 ∧ ∀ t, 1 ≤ t → t ≤ stepV2 x → oddCount t x = 1 := by
  have ha1 : 1 ≤ stepV2 x := stepV2_ge_one hodd
  -- All intermediate iterates `iter T j x` for `1 ≤ j < stepV2 x` are EVEN!
  have hmid_even : ∀ j, 1 ≤ j → j < stepV2 x → iter T j x % 2 = 0 := by
    intro j hj1 hjlt
    have hS := S_spec hodd
    have hTx : iter T 1 x = (3 * x + 1) / 2 := by simp [iter, T_odd hodd]
    have hdiv_all : ∀ k, k ≤ stepV2 x - 1 →
        iter T (k + 1) x = 2 ^ (stepV2 x - 1 - k) * S x := by
      intro k hk
      induction k with
      | zero =>
        rw [Nat.zero_add, hTx, Nat.sub_zero]
        have h1 : 2 ^ stepV2 x = 2 * 2 ^ (stepV2 x - 1) := by
          have : stepV2 x = (stepV2 x - 1) + 1 := by omega
          conv => lhs; rw [this, Nat.pow_succ, Nat.mul_comm]
        rw [h1, Nat.mul_assoc] at hS
        omega
      | succ k ihk =>
        rw [iter_succ_right, ihk (by omega)]
        have hpow_split : 2 ^ (stepV2 x - 1 - k) = 2 * 2 ^ (stepV2 x - 1 - (k + 1)) := by
          have : stepV2 x - 1 - k = (stepV2 x - 1 - (k + 1)) + 1 := by omega
          conv => lhs; rw [this, Nat.pow_succ, Nat.mul_comm]
        rw [hpow_split, Nat.mul_assoc]
        have hev : (2 * (2 ^ (stepV2 x - 1 - (k + 1)) * S x)) % 2 = 0 := by omega
        rw [T_even hev]; omega
    have hj_eq := hdiv_all (j - 1) (by omega)
    rw [show j - 1 + 1 = j by omega] at hj_eq
    rw [hj_eq]
    have hpow_ge1 : 1 ≤ stepV2 x - 1 - (j - 1) := by omega
    have h2 : 2 ∣ 2 ^ (stepV2 x - 1 - (j - 1)) := by
      have : stepV2 x - 1 - (j - 1) = (stepV2 x - 1 - (j - 1) - 1) + 1 := by omega
      rw [this, Nat.pow_succ]; exact ⟨_, Nat.mul_comm _ _⟩
    obtain ⟨q, hq⟩ := h2
    rw [hq, Nat.mul_assoc]; omega
  have hall : ∀ t, 1 ≤ t → t ≤ stepV2 x → oddCount t x = 1 := by
    intro t ht1 htle
    induction t with
    | zero => omega
    | succ t iht =>
      cases t with
      | zero =>
        simp only [oddCount, iter, hodd, ↓reduceIte]
      | succ t' =>
        simp only [oddCount]
        have hev := hmid_even (t' + 1) (by omega) (by omega)
        have hne : iter T (t' + 1) x % 2 ≠ 1 := by omega
        simp only [hne, ↓reduceIte, Nat.add_zero]
        exact iht (by omega) (by omega)
  exact ⟨hall (stepV2 x) ha1 (Nat.le_refl _), hall⟩

/-- **Exact `totalShift` ↔ `oddCount` Equivalence**:
    For EVERY `K, L : Nat` and EVERY odd `x`, `totalShift K x < L ↔ K + 1 ≤ oddCount L x`! -/
theorem totalShift_lt_iff_oddCount_ge (K : Nat) :
    ∀ (L x : Nat), x % 2 = 1 → (totalShift K x < L ↔ K + 1 ≤ oddCount L x) := by
  induction K with
  | zero =>
    intro L x hodd
    simp only [totalShift]
    cases L with
    | zero => simp [oddCount]
    | succ L' =>
      have h1 : 1 ≤ oddCount (L' + 1) x := by
        have hsp : L' + 1 = 1 + L' := by omega
        rw [hsp, oddCount_add]
        have ho1 : oddCount 1 x = 1 := by simp [oddCount, iter, hodd]
        omega
      omega
  | succ K ih =>
    intro L x hodd
    have h1 := oddCount_stepV2_props hodd
    have hS := S_spec hodd
    have hts : totalShift (K + 1) x = stepV2 x + totalShift K (S x) := by
      have hgen : ∀ m y, y % 2 = 1 → totalShift (m + 1) y = stepV2 y + totalShift m (S y) := by
        intro m
        induction m with
        | zero => intro y _; simp [totalShift, iter]
        | succ m ihm =>
          intro y hy
          change totalShift (m + 1) y + stepV2 (iter S (m + 1) y) =
            stepV2 y + (totalShift m (S y) + stepV2 (iter S m (S y)))
          rw [ihm y hy, iter_succ_left S m y, Nat.add_assoc]
      exact hgen K x hodd
    rw [hts]
    by_cases hL : stepV2 x ≤ L
    · have hsplit : L = stepV2 x + (L - stepV2 x) := by omega
      have hodd_split : oddCount L x = 1 + oddCount (L - stepV2 x) (S x) := by
        conv => lhs; rw [hsplit]
        rw [oddCount_add, h1.1, S_eq_iter_T hodd]
      rw [hodd_split]
      have hih := ih (L - stepV2 x) (S x) hS.2.2
      omega
    · have hodd_le1 : oddCount L x ≤ 1 := by
        cases L with
        | zero => simp [oddCount]
        | succ L' =>
          have := h1.2 (L' + 1) (by omega) (by omega); omega
      omega

/-- Binary bit-list of length `L` of `v` (LSB first) and its inverse `natOfBits`. -/
private def bitsOfNat : Nat → Nat → List Bool
  | 0, _ => []
  | L + 1, v => decide (v % 2 = 1) :: bitsOfNat L (v / 2)

private def natOfBits : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * natOfBits bs

private theorem bitsOfNat_length (L v : Nat) : (bitsOfNat L v).length = L := by
  induction L generalizing v with
  | zero => rfl
  | succ L ih => simp [bitsOfNat, ih]

private theorem onesCount_bitsOfNat (L v : Nat) :
    onesCount (bitsOfNat L v) = popCount L v := by
  induction L generalizing v with
  | zero => rfl
  | succ L ih =>
    simp only [bitsOfNat, onesCount, popCount, ih]
    by_cases h : v % 2 = 1
    · simp only [h, decide_true, ↓reduceIte]
    · have h0 : v % 2 = 0 := by omega
      rw [h0]; rfl

private theorem natOfBits_lt (bs : List Bool) : natOfBits bs < 2 ^ bs.length := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    simp only [natOfBits, List.length_cons, Nat.pow_succ]
    cases b <;> simp <;> omega

private theorem natOfBits_bitsOfNat (L v : Nat) (hv : v < 2 ^ L) :
    natOfBits (bitsOfNat L v) = v := by
  induction L generalizing v with
  | zero => simp only [Nat.pow_zero] at hv; simp only [bitsOfNat, natOfBits]; omega
  | succ L ih =>
    simp only [bitsOfNat, natOfBits]
    have hdiv : v / 2 < 2 ^ L := by rw [Nat.pow_succ] at hv; omega
    rw [ih (v / 2) hdiv]
    by_cases h : v % 2 = 1
    · simp only [h, decide_true, ↓reduceIte]; omega
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; omega

private theorem bitsOfNat_natOfBits (bs : List Bool) :
    bitsOfNat bs.length (natOfBits bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.length_cons, bitsOfNat, natOfBits]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      have hm : (2 * natOfBits bs) % 2 = 0 := by omega
      have hd : (2 * natOfBits bs) / 2 = natOfBits bs := by omega
      rw [hm, hd, ih]; rfl
    · simp only [↓reduceIte]
      have hm : (1 + 2 * natOfBits bs) % 2 = 1 := by omega
      have hd : (1 + 2 * natOfBits bs) / 2 = natOfBits bs := by omega
      rw [hm, hd, ih]; rfl

/-- Exact `oddCount` ↔ `popCount` bijection on `[0, 2^L)`! -/
theorem sumRangeR_oddCount_eq_popCount (L : Nat) (g : Nat → EReal) :
    sumRangeR (2 ^ L) (fun r => g (oddCount L r)) =
    sumRangeR (2 ^ L) (fun v => g (popCount L v)) := by
  let fwd : Nat → Nat := fun r => natOfBits (parityVec L r)
  let bwd : Nat → Nat := fun v => invertParity (bitsOfNat L v)
  have hbij := sumRangeR_bij (2 ^ L) fwd bwd (fun v => g (popCount L v))
    (fun r _ => by dsimp only [fwd]; have := natOfBits_lt (parityVec L r); rwa [parityVec_length] at this)
    (fun v _ => by dsimp only [bwd]; have := invertParity_lt (bitsOfNat L v); rwa [bitsOfNat_length] at this)
    (fun r hr => by
      dsimp only [fwd, bwd]
      have hlen := parityVec_length L r
      have hbb := bitsOfNat_natOfBits (parityVec L r)
      rw [hlen] at hbb
      rw [hbb, invertParity_parityVec, Nat.mod_eq_of_lt hr])
    (fun v hv => by
      dsimp only [fwd, bwd]
      have hlen := bitsOfNat_length L v
      have hpv := parityVec_invertParity (bitsOfNat L v)
      rw [hlen] at hpv
      rw [hpv, natOfBits_bitsOfNat L v hv])
  rw [← hbij]
  apply sumRangeR_congr; intro r _
  dsimp only [fwd]
  have h1 : popCount L (natOfBits (parityVec L r)) = onesCount (parityVec L r) := by
    rw [← onesCount_bitsOfNat]
    have hlen := parityVec_length L r
    have hbb := bitsOfNat_natOfBits (parityVec L r)
    rw [hlen] at hbb
    rw [hbb]
  rw [h1, oddCount_eq_onesCount]

/-- Chebyshev lower-tail bound for `oddCount L r` on `[0, 2^L)`:
    for `2 * k < L`, `P(oddCount L r < k) ≤ L / (L - 2 * k)^2`. -/
theorem oddCount_chebyshev_lt (L k : Nat) (hkl : 2 * k < L) :
    sumRangeR (2 ^ L) (fun r => if oddCount L r < k then inv (ofNat (2 ^ L)) else 0) ≤
    ofNat L / ofNat ((L - 2 * k) * (L - 2 * k)) := by
  rw [sumRangeR_oddCount_eq_popCount L (fun c => if c < k then inv (ofNat (2 ^ L)) else 0)]
  exact popCount_chebyshev_lt L k hkl

/-- Chebyshev upper-tail bound for `oddCount L r` on `[0, 2^L)`:
    for `L < 2 * k`, `P(k ≤ oddCount L r) ≤ L / (2 * k - L)^2`. -/
theorem oddCount_chebyshev_ge (L k : Nat) (hlk : L < 2 * k) :
    sumRangeR (2 ^ L) (fun r => if k ≤ oddCount L r then inv (ofNat (2 ^ L)) else 0) ≤
    ofNat L / ofNat ((2 * k - L) * (2 * k - L)) := by
  rw [sumRangeR_oddCount_eq_popCount L (fun c => if k ≤ c then inv (ofNat (2 ^ L)) else 0)]
  exact popCount_chebyshev_ge L k hlk

/-- Helper: `oddCount L (x % 2^L) = oddCount L x` (directly from `parityVec_mod`!). -/
theorem oddCount_mod_pow2 (L x : Nat) : oddCount L (x % 2 ^ L) = oddCount L x := by
  rw [oddCount_eq_onesCount, oddCount_eq_onesCount, parityVec_mod]

/-- **Dyadic-Shell `syrDens`-Weighted `oddCount` Tail Bound**:
    for EVERY `m, L, n` with `2^L * 3^n ≤ 2^m` and ANY `2^L`-periodic boolean predicate `Q : Nat → Bool`:
    `∑_{d < 2^m} (if Q (oddCount L (2^m + d)) then syrDens n (2^m + d) / (2^m + d) else 0)
     ≤ 2 * (∑_{r < 2^L} if Q (oddCount L r) then 2^(-L) else 0)`. -/
theorem shell_syrDens_oddCount_le (m L n : Nat) (hper : 2 ^ L * 3 ^ n ≤ 2 ^ m) (Q : Nat → Prop) :
    sumRangeR (2 ^ m) (fun d =>
      if Q (oddCount L (2 ^ m + d)) then syrDens n (2 ^ m + d) * inv (ofNat (2 ^ m + d)) else 0) ≤
    2 * sumRangeR (2 ^ L) (fun r => if Q (oddCount L r) then inv (ofNat (2 ^ L)) else 0) := by
  let P := 2 ^ L * 3 ^ n
  have hP_pos : 1 ≤ P := Nat.mul_pos (pow2_pos_ptb L) (pow3_pos_ptb n)
  let F : Nat → EReal := fun x => (if Q (oddCount L (x % 2 ^ L)) then (1 : EReal) else 0) * syrDens n (x % 3 ^ n)
  have hF_nn : ∀ r, 0 ≤ F r := fun r => by
    dsimp only [F]
    split
    · rw [one_mul]; exact syrDens_nonneg n _
    · rw [zero_mul]; exact le_refl 0
  have hcongr : sumRangeR (2 ^ m) (fun d =>
      if Q (oddCount L (2 ^ m + d)) then syrDens n (2 ^ m + d) * inv (ofNat (2 ^ m + d)) else 0) =
      sumRangeR (2 ^ m) (fun d => F ((2 ^ m + d) % P) * inv (ofNat (2 ^ m + d))) := by
    apply sumRangeR_congr; intro d _
    dsimp only [F]
    have hm2 : ((2 ^ m + d) % P) % 2 ^ L = (2 ^ m + d) % 2 ^ L :=
      Nat.mod_mod_of_dvd _ ⟨3 ^ n, rfl⟩
    have hm3 : ((2 ^ m + d) % P) % 3 ^ n = (2 ^ m + d) % 3 ^ n :=
      Nat.mod_mod_of_dvd _ ⟨2 ^ L, Nat.mul_comm _ _⟩
    rw [hm2, hm3, oddCount_mod_pow2, syrDens_mod]
    by_cases hc : Q (oddCount L (2 ^ m + d)) <;> simp only [hc, ↓reduceIte, one_mul, zero_mul]
  rw [hcongr]
  have hsh := shell_periodic_harm_le P m hP_pos F hF_nn
  have hcrt : sumRangeR P F =
      sumRangeR (2 ^ L) (fun a => if Q (oddCount L a) then (1 : EReal) else 0) * ofNat (3 ^ n) := by
    dsimp only [P, F]
    rw [crt_sum_mul_pow2_pow3 L n (fun a => if Q (oddCount L a) then (1 : EReal) else 0) (syrDens n),
        syrDens_sum_avg n]
  have havg : sumRangeR P F * inv (ofNat P) =
      sumRangeR (2 ^ L) (fun r => if Q (oddCount L r) then inv (ofNat (2 ^ L)) else 0) := by
    rw [hcrt]
    dsimp only [P]
    rw [ofNat_mul, inv_mul_rev]
    have h3can := mul_inv_cancel (ne_of_lt (ofNat_pos (pow3_pos_ptb n))).symm
    have hfactor : sumRangeR (2 ^ L) (fun a => if Q (oddCount L a) then (1 : EReal) else 0) * inv (ofNat (2 ^ L)) =
        sumRangeR (2 ^ L) (fun r => if Q (oddCount L r) then inv (ofNat (2 ^ L)) else 0) := by
      rw [← sumRangeR_mul_right]
      apply sumRangeR_congr; intro r _
      by_cases hc : Q (oddCount L r) <;> simp only [hc, ↓reduceIte, one_mul, zero_mul]
    rw [← hfactor]; grind
  have h1P_le2 : 1 + ofNat P * inv (ofNat (2 ^ m)) ≤ 2 := by
    have h2m_pos : (0 : EReal) < ofNat (2 ^ m) := ofNat_pos (pow2_pos_ptb m)
    have hle := mul_le_mul_of_nonneg_right (ofNat_le_iff.mpr hper) (le_of_lt (inv_pos h2m_pos))
    have hcan := mul_inv_cancel (ne_of_lt h2m_pos).symm
    grind
  have havg_nn : 0 ≤ sumRangeR (2 ^ L) (fun r => if Q (oddCount L r) then inv (ofNat (2 ^ L)) else 0) :=
    sumRangeR_nonneg fun r _ => by
      split
      · exact le_of_lt (inv_pos (ofNat_pos (pow2_pos_ptb L)))
      · exact le_refl 0
  rw [havg] at hsh
  exact le_trans hsh (mul_le_mul_of_nonneg_right h1P_le2 havg_nn)

/-- **Dyadic-Shell `syrDens` Upper Bound**:
    if `3^n ≤ 2^m`, then `∑_{d < 2^m} syrDens n (2^m + d) / (2^m + d) ≤ 2`! -/
theorem shell_syrDens_le_two (m n : Nat) (h3m : 3 ^ n ≤ 2 ^ m) :
    sumRangeR (2 ^ m) (fun d => syrDens n (2 ^ m + d) * inv (ofNat (2 ^ m + d))) ≤ 2 := by
  have hcongr : sumRangeR (2 ^ m) (fun d => syrDens n (2 ^ m + d) * inv (ofNat (2 ^ m + d))) =
      sumRangeR (2 ^ m) (fun d => syrDens n ((2 ^ m + d) % 3 ^ n) * inv (ofNat (2 ^ m + d))) :=
    sumRangeR_congr fun d _ => by rw [syrDens_mod]
  rw [hcongr]
  have hsh := shell_periodic_harm_le (3 ^ n) m (pow3_pos_ptb n) (syrDens n) (syrDens_nonneg n)
  rw [syrDens_sum_avg n, mul_inv_cancel (ne_of_lt (ofNat_pos (pow3_pos_ptb n))).symm, mul_one] at hsh
  have h2m_pos : (0 : EReal) < ofNat (2 ^ m) := ofNat_pos (pow2_pos_ptb m)
  have hle := mul_le_mul_of_nonneg_right (ofNat_le_iff.mpr h3m) (le_of_lt (inv_pos h2m_pos))
  have hcan := mul_inv_cancel (ne_of_lt h2m_pos).symm
  grind

/-- **Dyadic-Shell Modulus-Truncation TV Bound**:
    for `n1 ≤ n2` with `3^n2 ≤ 2^m`,
    `∑_{d < 2^m} |syrDens n2 (2^m + d) - syrDens n1 (2^m + d)| / (2^m + d) ≤ 2 * syrTV n1 n2`! -/
theorem shell_syrDens_diff_le_two_tv (m n1 n2 : Nat) (hle : n1 ≤ n2) (h3m : 3 ^ n2 ≤ 2 ^ m) :
    sumRangeR (2 ^ m) (fun d =>
      (syrDens n2 (2 ^ m + d) - syrDens n1 (2 ^ m + d)).abs * inv (ofNat (2 ^ m + d))) ≤
    2 * syrTV n1 n2 := by
  let F : Nat → EReal := fun r => (syrDens n2 r - syrDens n1 r).abs
  have hcongr : sumRangeR (2 ^ m) (fun d =>
      (syrDens n2 (2 ^ m + d) - syrDens n1 (2 ^ m + d)).abs * inv (ofNat (2 ^ m + d))) =
      sumRangeR (2 ^ m) (fun d => F ((2 ^ m + d) % 3 ^ n2) * inv (ofNat (2 ^ m + d))) := by
    apply sumRangeR_congr; intro d _
    dsimp only [F]
    have hdvd : 3 ^ n1 ∣ 3 ^ n2 := ⟨3 ^ (n2 - n1), by rw [← Nat.pow_add, show n1 + (n2 - n1) = n2 by omega]⟩
    have hm1 : ((2 ^ m + d) % 3 ^ n2) % 3 ^ n1 = (2 ^ m + d) % 3 ^ n1 := Nat.mod_mod_of_dvd _ hdvd
    unfold syrDens
    rw [Nat.mod_mod, hm1]
  rw [hcongr]
  have hsh := shell_periodic_harm_le (3 ^ n2) m (pow3_pos_ptb n2) F (fun _ => abs_nonneg _)
  have hsumF : sumRangeR (3 ^ n2) F * inv (ofNat (3 ^ n2)) = syrTV n1 n2 := by
    dsimp only [F]
    unfold syrTV syrDens
    rw [← sumRangeR_mul_right]
    apply sumRangeR_congr; intro r hr
    have h3n2_pos : (0 : EReal) < ofNat (3 ^ n2) := ofNat_pos (pow3_pos_ptb n2)
    have h3d_pos : (0 : EReal) < ofNat (3 ^ (n2 - n1)) := ofNat_pos (pow3_pos_ptb (n2 - n1))
    have hpow : 3 ^ n2 = 3 ^ n1 * 3 ^ (n2 - n1) := by rw [← Nat.pow_add, show n1 + (n2 - n1) = n2 by omega]
    have hc1 := mul_inv_cancel (ne_of_lt h3n2_pos).symm
    have hc2 := mul_inv_cancel (ne_of_lt h3d_pos).symm
    have hfac : ofNat (3 ^ n2) * syrProb n2 (r % 3 ^ n2) - ofNat (3 ^ n1) * syrProb n1 (r % 3 ^ n1) =
        ofNat (3 ^ n2) * (syrProb n2 r - syrProb n1 (r % 3 ^ n1) / ofNat (3 ^ (n2 - n1))) := by
      rw [Nat.mod_eq_of_lt hr, hpow, ofNat_mul]
      simp only [div_eq_mul_inv]; grind
    rw [hfac, abs_mul, abs_of_nonneg (ofNat_nonneg _)]; grind
  rw [hsumF] at hsh
  have h2m_pos : (0 : EReal) < ofNat (2 ^ m) := ofNat_pos (pow2_pos_ptb m)
  have hle1 := mul_le_mul_of_nonneg_right (ofNat_le_iff.mpr h3m) (le_of_lt (inv_pos h2m_pos))
  have hcan := mul_inv_cancel (ne_of_lt h2m_pos).symm
  have h12 : 1 + ofNat (3 ^ n2) * inv (ofNat (2 ^ m)) ≤ 2 := by grind
  exact le_trans hsh (mul_le_mul_of_nonneg_right h12 (syrTV_nonneg n1 n2))

/-! ### Part 4: Pure-`Nat` Geometric-Window Cascade & Unweighted Lift -/

/-- Integer binary logarithm `⌊log₂ n⌋` (with `log2Nat 0 = 0`). -/
private def log2Nat (n : Nat) : Nat :=
  if _h : n ≤ 1 then 0 else 1 + log2Nat (n / 2)
termination_by n
decreasing_by omega

private theorem log2Nat_spec (n : Nat) (hn : 1 ≤ n) :
    2 ^ log2Nat n ≤ n ∧ n < 2 ^ (log2Nat n + 1) := by
  refine Nat.strongRecOn (motive := fun n => 1 ≤ n → 2 ^ log2Nat n ≤ n ∧ n < 2 ^ (log2Nat n + 1)) n ?_ hn
  intro m ih hm
  unfold log2Nat
  by_cases hle : m ≤ 1
  · simp [hle]; omega
  · simp [hle]
    have hdiv_ge : 1 ≤ m / 2 := by omega
    have hdiv_lt : m / 2 < m := by omega
    obtain ⟨h1, h2⟩ := ih (m / 2) hdiv_lt hdiv_ge
    have hp1 : 2 ^ (1 + log2Nat (m / 2)) = 2 * 2 ^ log2Nat (m / 2) := by
      rw [Nat.add_comm, Nat.pow_succ, Nat.mul_comm]
    have hp2 : 2 ^ (1 + log2Nat (m / 2) + 1) = 2 * 2 ^ (log2Nat (m / 2) + 1) := by
      have : 1 + log2Nat (m / 2) + 1 = (log2Nat (m / 2) + 1) + 1 := by omega
      rw [this, Nat.pow_succ, Nat.mul_comm]
    rw [hp1, hp2]; omega

private theorem log2Nat_mono {a b : Nat} (ha : 1 ≤ a) (hab : a ≤ b) :
    log2Nat a ≤ log2Nat b := by
  have ⟨ha1, _⟩ := log2Nat_spec a ha
  have ⟨_, hb2⟩ := log2Nat_spec b (by omega)
  exact Nat.le_of_not_lt fun hgt => by
    have hpow : 2 ^ (log2Nat b + 1) ≤ 2 ^ log2Nat a :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    omega

private theorem log2Nat_pow2 (k : Nat) : log2Nat (2 ^ k) = k := by
  have ⟨h1, h2⟩ := log2Nat_spec (2 ^ k) (pow2_pos_ptb k)
  have hle : log2Nat (2 ^ k) ≤ k := Nat.le_of_not_lt fun hgt => by
    have hp : 2 ^ (k + 1) ≤ 2 ^ log2Nat (2 ^ k) :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    rw [Nat.pow_succ] at hp
    have := pow2_pos_ptb k; omega
  have hge : k ≤ log2Nat (2 ^ k) := Nat.le_of_not_lt fun hlt => by
    have hp : 2 ^ (log2Nat (2 ^ k) + 1) ≤ 2 ^ k :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    omega
  omega

/-- Constructive integer 6th root `⌊u^(1/6)⌋`. -/
private def root6Aux (u : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => if (k + 1) ^ 6 ≤ u then k + 1 else root6Aux u k

private def root6 (u : Nat) : Nat := root6Aux u u

private theorem root6Aux_spec (u k : Nat) :
    (root6Aux u k) ^ 6 ≤ u ∧ (u < (k + 1) ^ 6 → u < (root6Aux u k + 1) ^ 6) := by
  induction k with
  | zero =>
    simp only [root6Aux]
    exact ⟨Nat.zero_le u, fun h => h⟩
  | succ k ih =>
    simp only [root6Aux]
    by_cases hc : (k + 1) ^ 6 ≤ u
    · rw [ptb_if_pos hc]
      exact ⟨hc, fun h => h⟩
    · rw [ptb_if_neg hc]
      have hlt : u < (k + 1) ^ 6 := Nat.lt_of_not_ge hc
      exact ⟨ih.1, fun _ => ih.2 hlt⟩

private theorem root6_spec (u : Nat) :
    (root6 u) ^ 6 ≤ u ∧ u < (root6 u + 1) ^ 6 := by
  have h := root6Aux_spec u u
  have hlt : u < (u + 1) ^ 6 := by
    have h1 : u + 1 ≤ (u + 1) ^ 6 := by
      have hp : (u + 1) ^ 1 ≤ (u + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by decide : 1 ≤ 6)
      simpa using hp
    omega
  exact ⟨h.1, h.2 hlt⟩

private theorem root6_mono {a b : Nat} (hab : a ≤ b) : root6 a ≤ root6 b := by
  have ⟨ha1, _⟩ := root6_spec a
  have ⟨_, hb2⟩ := root6_spec b
  exact Nat.le_of_not_lt fun hgt => by
    have hpow : (root6 b + 1) ^ 6 ≤ (root6 a) ^ 6 := Nat.pow_le_pow_left (by omega) 6
    omega

private theorem root6_ge_of_pow6_le {r u : Nat} (h : r ^ 6 ≤ u) : r ≤ root6 u := by
  have ⟨_, hu2⟩ := root6_spec u
  exact Nat.le_of_not_lt fun hlt => by
    have hpow : (root6 u + 1) ^ 6 ≤ r ^ 6 := Nat.pow_le_pow_left (by omega) 6
    omega

private theorem pow6_succ_le_two_mul {r : Nat} (hr : 16 ≤ r) : (r + 1) ^ 6 ≤ 2 * r ^ 6 := by
  have h1 : 16 * (r + 1) ≤ 17 * r := by omega
  have h6 : (16 * (r + 1)) ^ 6 ≤ (17 * r) ^ 6 := Nat.pow_le_pow_left h1 6
  rw [Nat.mul_pow, Nat.mul_pow] at h6
  have h17 : 17 ^ 6 ≤ 2 * 16 ^ 6 := by decide
  have h2 : 17 ^ 6 * r ^ 6 ≤ 2 * 16 ^ 6 * r ^ 6 := Nat.mul_le_mul_right _ h17
  have hcomb : 16 ^ 6 * (r + 1) ^ 6 ≤ 16 ^ 6 * (2 * r ^ 6) := by
    have hre : 2 * 16 ^ 6 * r ^ 6 = 16 ^ 6 * (2 * r ^ 6) := by grind
    exact Nat.le_trans h6 (hre ▸ h2)
  exact Nat.le_of_mul_le_mul_left hcomb (by decide : 0 < 16 ^ 6)

private theorem root6_pow2_ge (j : Nat) : 2 ^ (j / 6) ≤ root6 (2 ^ j) := by
  apply root6_ge_of_pow6_le
  rw [← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)

/-- Exact base-2 drift exponent `sDrop K = ⌊log₂ (4^K / 3^K)⌋`. -/
private def sDrop (K : Nat) : Nat := log2Nat (2 ^ (2 * K) / 3 ^ K)

private theorem pow3_le_pow2_double (K : Nat) : 3 ^ K ≤ 2 ^ (2 * K) := by
  have h4 : 2 ^ (2 * K) = 4 ^ K := by rw [Nat.pow_mul]
  rw [h4]; exact Nat.pow_le_pow_left (by decide : 3 ≤ 4) K

private theorem sDrop_spec (K : Nat) :
    2 ^ sDrop K * 3 ^ K ≤ 2 ^ (2 * K) ∧ 2 ^ (2 * K) < 2 ^ (sDrop K + 1) * 3 ^ K := by
  have h3pos : 0 < 3 ^ K := pow3_pos_ptb K
  have hle : 3 ^ K ≤ 2 ^ (2 * K) := pow3_le_pow2_double K
  have hq1 : 1 ≤ 2 ^ (2 * K) / 3 ^ K := Nat.div_pos hle h3pos
  have ⟨h1, h2⟩ := log2Nat_spec (2 ^ (2 * K) / 3 ^ K) hq1
  have hdm := Nat.div_add_mod (2 ^ (2 * K)) (3 ^ K)
  have hlt := Nat.mod_lt (2 ^ (2 * K)) h3pos
  constructor
  · have hm := Nat.mul_le_mul_right (3 ^ K) h1
    rw [Nat.mul_comm (2 ^ (2 * K) / 3 ^ K) (3 ^ K)] at hm
    dsimp only [sDrop]; omega
  · have hge : 2 ^ (2 * K) / 3 ^ K + 1 ≤ 2 ^ (sDrop K + 1) := by
      dsimp only [sDrop]; omega
    have hm := Nat.mul_le_mul_right (3 ^ K) hge
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (2 ^ (2 * K) / 3 ^ K) (3 ^ K)] at hm
    omega

private theorem sDrop_ge (K : Nat) : 2 * (K / 5) ≤ sDrop K := by
  let q := K / 5
  let r := K % 5
  have hK : K = 5 * q + r := by dsimp only [q, r]; omega
  have h35 : 3 ^ 5 ≤ 2 ^ 8 := by decide
  have h3r : 3 ^ r ≤ 2 ^ (2 * r) := pow3_le_pow2_double r
  have hpow : 2 ^ (2 * q) * 3 ^ K ≤ 2 ^ (2 * K) := by
    have h1 : 3 ^ K = (3 ^ 5) ^ q * 3 ^ r := by
      rw [hK, Nat.pow_add, Nat.pow_mul]
    have h2 : (3 ^ 5) ^ q ≤ (2 ^ 8) ^ q := Nat.pow_le_pow_left h35 q
    have h3 : (2 ^ 8) ^ q = 2 ^ (8 * q) := (Nat.pow_mul 2 8 q).symm
    calc 2 ^ (2 * q) * 3 ^ K
        = 2 ^ (2 * q) * ((3 ^ 5) ^ q * 3 ^ r) := by rw [h1]
      _ ≤ 2 ^ (2 * q) * (2 ^ (8 * q) * 2 ^ (2 * r)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul (h3 ▸ h2) h3r)
      _ = 2 ^ (2 * q + (8 * q + 2 * r)) := by rw [← Nat.pow_add, ← Nat.pow_add]
      _ = 2 ^ (2 * K) := by congr 1; omega
  have ⟨_, hup⟩ := sDrop_spec K
  exact Nat.le_of_not_lt fun hlt => by
    have h2 : 2 ^ (sDrop K + 1) ≤ 2 ^ (2 * q) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    have hm := Nat.mul_le_mul_right (3 ^ K) h2
    omega

private theorem sDrop_le (K : Nat) : sDrop K ≤ (K + 1) / 2 := by
  let q := K / 2
  let r := K % 2
  have hK : K = 2 * q + r := by dsimp only [q, r]; omega
  have h23 : 2 ^ 3 ≤ 3 ^ 2 := by decide
  have h2r : 2 ^ r ≤ 3 ^ r := Nat.pow_le_pow_left (by decide : 2 ≤ 3) r
  have hpow : 2 ^ (2 * K) < 2 ^ ((K + 1) / 2 + 1) * 3 ^ K := by
    have h1 : 3 ^ K = (3 ^ 2) ^ q * 3 ^ r := by rw [hK, Nat.pow_add, Nat.pow_mul]
    have h2 : (2 ^ 3) ^ q ≤ (3 ^ 2) ^ q := Nat.pow_le_pow_left h23 q
    have h3 : (2 ^ 3) ^ q = 2 ^ (3 * q) := (Nat.pow_mul 2 3 q).symm
    have hge : 2 ^ (2 * K + 1) ≤ 2 ^ ((K + 1) / 2 + 1) * 3 ^ K := by
      have hexp : 2 * K + 1 ≤ ((K + 1) / 2 + 1) + (3 * q + r) := by dsimp only [q, r]; omega
      calc 2 ^ (2 * K + 1)
          ≤ 2 ^ (((K + 1) / 2 + 1) + (3 * q + r)) := Nat.pow_le_pow_right (by decide : 0 < 2) hexp
        _ = 2 ^ ((K + 1) / 2 + 1) * (2 ^ (3 * q) * 2 ^ r) := by
            rw [Nat.pow_add 2 ((K + 1) / 2 + 1) (3 * q + r), Nat.pow_add 2 (3 * q) r]
        _ ≤ 2 ^ ((K + 1) / 2 + 1) * ((3 ^ 2) ^ q * 3 ^ r) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul (h3 ▸ h2) h2r)
        _ = 2 ^ ((K + 1) / 2 + 1) * 3 ^ K := by rw [h1]
    rw [Nat.pow_succ] at hge
    have := pow2_pos_ptb (2 * K); omega
  have ⟨hlo, _⟩ := sDrop_spec K
  exact Nat.le_of_not_lt fun hgt => by
    have h2 : 2 ^ ((K + 1) / 2 + 1) ≤ 2 ^ sDrop K := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    have hm := Nat.mul_le_mul_right (3 ^ K) h2
    omega

/-- Cascade scale parameters (pure `Nat`, zero `eexp`/`eln`/`rpow`). -/
private def R_MIN : Nat := 2048
private def U_MIN : Nat := R_MIN ^ 6
private def deltaA (u : Nat) : Nat := (root6 u) ^ 4
private def wMin (u : Nat) : Nat := (root6 u) ^ 5
private def nMod (u : Nat) : Nat := u / 16
private def kStep (u : Nat) : Nat := u / 40

/-- Predicate that the shortcut Collatz orbit of `x` stays `≥ B` forever. -/
def BadOrbit (B x : Nat) : Prop := ∀ k, B ≤ iter T k x

private theorem badOrbit_iter_S {B x : Nat} (K : Nat) (hodd : x % 2 = 1) (hB : BadOrbit B x) :
    BadOrbit B (iter S K x) := by
  intro k
  rw [← iter_S_eq_iter_T_totalShift K hodd, ← iter_add]
  exact hB (totalShift K x + k)

private theorem badOrbit_even {B x : Nat} (heven : x % 2 = 0) (hB : BadOrbit B x) :
    BadOrbit B (x / 2) := by
  intro k
  have h1 : iter T k (x / 2) = iter T (k + 1) x := by
    rw [iter_succ_left, T_even heven]
  rw [h1]
  exact hB (k + 1)

open Classical in
/-- `syrDens`-weighted harmonic mass of `BadOrbit B` on the odd integers in dyadic shell `[2^m, 2^(m+1))`. -/
noncomputable def rhoShell (B n m : Nat) : EReal :=
  sumRangeR (2 ^ m) (fun d =>
    let x := 2 ^ m + d
    if x % 2 = 1 ∧ BadOrbit B x then syrDens n x * inv (ofNat x) else 0)

/-- Dyadic-window average of `rhoShell B n` over `w` consecutive shells `[2^u, 2^(u+w))`. -/
noncomputable def rho (B n u w : Nat) : EReal :=
  inv (ofNat w) * sumRangeR w (fun j => rhoShell B n (u + j))

private theorem rhoShell_nonneg (B n m : Nat) : 0 ≤ rhoShell B n m :=
  sumRangeR_nonneg fun d _ => by
    dsimp only; split
    · exact mul_nonneg (syrDens_nonneg n _) (le_of_lt (inv_pos (ofNat_pos (by have := pow2_pos_ptb m; omega))))
    · exact le_refl 0

private theorem rho_nonneg (B n u w : Nat) : 0 ≤ rho B n u w := by
  unfold rho
  by_cases hw : w = 0
  · subst hw; rw [sumRangeR_zero, mul_zero]; exact le_refl 0
  · exact mul_nonneg (le_of_lt (inv_pos (ofNat_pos (by omega))))
      (sumRangeR_nonneg fun j _ => rhoShell_nonneg B n (u + j))

private theorem rhoShell_le_two (B n m : Nat) (h3m : 3 ^ n ≤ 2 ^ m) :
    rhoShell B n m ≤ 2 := by
  refine le_trans ?_ (shell_syrDens_le_two m n h3m)
  unfold rhoShell
  apply sumRangeR_le; intro d _
  dsimp only; split
  · exact le_refl _
  · exact mul_nonneg (syrDens_nonneg n _) (le_of_lt (inv_pos (ofNat_pos (by have := pow2_pos_ptb m; omega))))

private theorem rho_le_two (B n u w : Nat) (hw : 1 ≤ w) (h3u : 3 ^ n ≤ 2 ^ u) :
    rho B n u w ≤ 2 := by
  unfold rho
  have hsum : sumRangeR w (fun j => rhoShell B n (u + j)) ≤ ofNat w * 2 := by
    rw [← sumRangeR_const]
    apply sumRangeR_le; intro j _
    have hpow : 2 ^ u ≤ 2 ^ (u + j) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    exact rhoShell_le_two B n (u + j) (Nat.le_trans h3u hpow)
  have hw_pos : (0 : EReal) < ofNat w := ofNat_pos (by omega)
  have hm := mul_le_mul_of_nonneg_left hsum (le_of_lt (inv_pos hw_pos))
  have hcan := mul_inv_cancel (ne_of_lt hw_pos).symm
  grind

private theorem rhoShell_mod_diff_le (B n1 n2 m : Nat) (hle : n1 ≤ n2) (h3m : 3 ^ n2 ≤ 2 ^ m) :
    rhoShell B n2 m ≤ rhoShell B n1 m + 2 * syrTV n1 n2 ∧
    rhoShell B n1 m ≤ rhoShell B n2 m + 2 * syrTV n1 n2 := by
  have htv := shell_syrDens_diff_le_two_tv m n1 n2 hle h3m
  constructor
  · have hpt : ∀ d, d < 2 ^ m →
        (let x := 2 ^ m + d
         if x % 2 = 1 ∧ BadOrbit B x then syrDens n2 x * inv (ofNat x) else 0) ≤
        (let x := 2 ^ m + d
         if x % 2 = 1 ∧ BadOrbit B x then syrDens n1 x * inv (ofNat x) else 0) +
        (syrDens n2 (2 ^ m + d) - syrDens n1 (2 ^ m + d)).abs * inv (ofNat (2 ^ m + d)) := by
      intro d _
      dsimp only
      have hinv_nn : 0 ≤ inv (ofNat (2 ^ m + d)) :=
        le_of_lt (inv_pos (ofNat_pos (by have := pow2_pos_ptb m; omega)))
      by_cases hc : (2 ^ m + d) % 2 = 1 ∧ BadOrbit B (2 ^ m + d)
      · rw [ptb_if_pos hc, ptb_if_pos hc]
        have habs := le_abs_self (syrDens n2 (2 ^ m + d) - syrDens n1 (2 ^ m + d))
        have hm := mul_le_mul_of_nonneg_right habs hinv_nn
        grind
      · rw [ptb_if_neg hc, ptb_if_neg hc, zero_add]
        exact mul_nonneg (abs_nonneg _) hinv_nn
    have hsum := sumRangeR_le hpt
    rw [sumRangeR_add] at hsum
    exact le_trans hsum (by unfold rhoShell; grind)
  · have hpt : ∀ d, d < 2 ^ m →
        (let x := 2 ^ m + d
         if x % 2 = 1 ∧ BadOrbit B x then syrDens n1 x * inv (ofNat x) else 0) ≤
        (let x := 2 ^ m + d
         if x % 2 = 1 ∧ BadOrbit B x then syrDens n2 x * inv (ofNat x) else 0) +
        (syrDens n2 (2 ^ m + d) - syrDens n1 (2 ^ m + d)).abs * inv (ofNat (2 ^ m + d)) := by
      intro d _
      dsimp only
      have hinv_nn : 0 ≤ inv (ofNat (2 ^ m + d)) :=
        le_of_lt (inv_pos (ofNat_pos (by have := pow2_pos_ptb m; omega)))
      by_cases hc : (2 ^ m + d) % 2 = 1 ∧ BadOrbit B (2 ^ m + d)
      · rw [ptb_if_pos hc, ptb_if_pos hc]
        have habs : syrDens n1 (2 ^ m + d) - syrDens n2 (2 ^ m + d) ≤
            (syrDens n2 (2 ^ m + d) - syrDens n1 (2 ^ m + d)).abs := by
          have := (abs_le_iff.mp (le_refl (syrDens n2 (2 ^ m + d) - syrDens n1 (2 ^ m + d)).abs)).1
          grind
        have hm := mul_le_mul_of_nonneg_right habs hinv_nn
        grind
      · rw [ptb_if_neg hc, ptb_if_neg hc, zero_add]
        exact mul_nonneg (abs_nonneg _) hinv_nn
    have hsum := sumRangeR_le hpt
    rw [sumRangeR_add] at hsum
    exact le_trans hsum (by unfold rhoShell; grind)

private theorem rho_mod_down_le (B n1 n2 u w : Nat) (hle : n1 ≤ n2)
    (h3u : 3 ^ n2 ≤ 2 ^ u) (hw : 1 ≤ w) :
    rho B n2 u w ≤ rho B n1 u w + 2 * syrTV n1 n2 := by
  unfold rho
  have hsum : sumRangeR w (fun j => rhoShell B n2 (u + j)) ≤
      sumRangeR w (fun j => rhoShell B n1 (u + j)) + ofNat w * (2 * syrTV n1 n2) := by
    rw [← sumRangeR_const, ← sumRangeR_add]
    apply sumRangeR_le; intro j _
    have hpow : 2 ^ u ≤ 2 ^ (u + j) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    exact (rhoShell_mod_diff_le B n1 n2 (u + j) hle (Nat.le_trans h3u hpow)).1
  have hw_pos : (0 : EReal) < ofNat w := ofNat_pos (by omega)
  have hm := mul_le_mul_of_nonneg_left hsum (le_of_lt (inv_pos hw_pos))
  have hcan := mul_inv_cancel (ne_of_lt hw_pos).symm
  grind

private theorem rho_mod_up_le (B n1 n2 u w : Nat) (hle : n1 ≤ n2)
    (h3u : 3 ^ n2 ≤ 2 ^ u) (hw : 1 ≤ w) :
    rho B n1 u w ≤ rho B n2 u w + 2 * syrTV n1 n2 := by
  unfold rho
  have hsum : sumRangeR w (fun j => rhoShell B n1 (u + j)) ≤
      sumRangeR w (fun j => rhoShell B n2 (u + j)) + ofNat w * (2 * syrTV n1 n2) := by
    rw [← sumRangeR_const, ← sumRangeR_add]
    apply sumRangeR_le; intro j _
    have hpow : 2 ^ u ≤ 2 ^ (u + j) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    exact (rhoShell_mod_diff_le B n1 n2 (u + j) hle (Nat.le_trans h3u hpow)).2
  have hw_pos : (0 : EReal) < ofNat w := ofNat_pos (by omega)
  have hm := mul_le_mul_of_nonneg_left hsum (le_of_lt (inv_pos hw_pos))
  have hcan := mul_inv_cancel (ne_of_lt hw_pos).symm
  grind

private theorem rho_split_le (B n u w1 w2 : Nat) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2) (M : EReal)
    (h1 : rho B n u w1 ≤ M) (h2 : rho B n (u + w1) w2 ≤ M) :
    rho B n u (w1 + w2) ≤ M := by
  unfold rho at h1 h2 ⊢
  have hw1_pos : (0 : EReal) < ofNat w1 := ofNat_pos (by omega)
  have hw2_pos : (0 : EReal) < ofNat w2 := ofNat_pos (by omega)
  have hw_pos : (0 : EReal) < ofNat (w1 + w2) := ofNat_pos (by omega)
  have hs1 : sumRangeR w1 (fun j => rhoShell B n (u + j)) ≤ ofNat w1 * M := by
    have hm := mul_le_mul_of_nonneg_left h1 (le_of_lt hw1_pos)
    have hcan := mul_inv_cancel (ne_of_lt hw1_pos).symm
    grind
  have hs2 : sumRangeR w2 (fun j => rhoShell B n (u + w1 + j)) ≤ ofNat w2 * M := by
    have hm := mul_le_mul_of_nonneg_left h2 (le_of_lt hw2_pos)
    have hcan := mul_inv_cancel (ne_of_lt hw2_pos).symm
    grind
  rw [sumRangeR_append]
  have heq2 : sumRangeR w2 (fun j => rhoShell B n (u + (w1 + j))) =
      sumRangeR w2 (fun j => rhoShell B n (u + w1 + j)) :=
    sumRangeR_congr fun j _ => by congr 1; omega
  rw [heq2]
  have htot : sumRangeR w1 (fun j => rhoShell B n (u + j)) +
      sumRangeR w2 (fun j => rhoShell B n (u + w1 + j)) ≤ ofNat (w1 + w2) * M := by
    rw [ofNat_add]; grind
  have hm := mul_le_mul_of_nonneg_left htot (le_of_lt (inv_pos hw_pos))
  have hcan := mul_inv_cancel (ne_of_lt hw_pos).symm
  grind

open Classical in
/-- Exact equivalence between summing `rhoShell B n` over `w` shells and summing over `[2^u, 2^(u+w))`. -/
private theorem sumRangeR_rhoShell_eq (B n u w : Nat) :
    sumRangeR w (fun j => rhoShell B n (u + j)) =
      sumRangeR (2 ^ (u + w)) (fun x =>
        if 2 ^ u ≤ x ∧ x % 2 = 1 ∧ BadOrbit B x then syrDens n x * inv (ofNat x) else 0) := by
  induction w with
  | zero =>
    rw [sumRangeR_zero, Nat.add_zero]
    symm
    rw [sumRangeR_congr (g := fun _ => 0) (fun x hx => by
      have hnf : ¬ (2 ^ u ≤ x ∧ x % 2 = 1 ∧ BadOrbit B x) := by omega
      rw [ptb_if_neg hnf]), sumRangeR_zero_fn]
  | succ w ih =>
    rw [sumRangeR_succ, ih]
    have hpow : 2 ^ (u + (w + 1)) = 2 ^ (u + w) + 2 ^ (u + w) := by
      have : u + (w + 1) = (u + w) + 1 := by omega
      rw [this, Nat.pow_succ]; omega
    rw [hpow, sumRangeR_append]
    congr 1
    unfold rhoShell
    apply sumRangeR_congr; intro d _
    dsimp only
    have hge : 2 ^ u ≤ 2 ^ (u + w) + d := by
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : u ≤ u + w); omega
    by_cases hc : (2 ^ (u + w) + d) % 2 = 1 ∧ BadOrbit B (2 ^ (u + w) + d)
    · rw [ptb_if_pos hc, ptb_if_pos (⟨hge, hc.1, hc.2⟩ : 2 ^ u ≤ 2 ^ (u + w) + d ∧ (2 ^ (u + w) + d) % 2 = 1 ∧ BadOrbit B (2 ^ (u + w) + d))]
    · have hnf : ¬ (2 ^ u ≤ 2 ^ (u + w) + d ∧ (2 ^ (u + w) + d) % 2 = 1 ∧ BadOrbit B (2 ^ (u + w) + d)) :=
        fun h => hc ⟨h.2.1, h.2.2⟩
      rw [ptb_if_neg hc, ptb_if_neg hnf]

/-- Monotonicity of `totalShift` in the step index. -/
private theorem totalShift_mono {j K x : Nat} (hj : j ≤ K) :
    totalShift j x ≤ totalShift K x := by
  obtain ⟨d, rfl⟩ : ∃ d, K = j + d := ⟨K - j, by omega⟩
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    have h1 : j + (d + 1) = (j + d) + 1 := by omega
    rw [h1, totalShift]
    omega

/-- Tight universal upper bound on the Syracuse path constant: `syracuseConst j x < 3^j * 2^(totalShift j x)`. -/
private theorem syracuseConst_lt {x : Nat} (hodd : x % 2 = 1) (j : Nat) :
    syracuseConst j x < 3 ^ j * 2 ^ totalShift j x := by
  induction j with
  | zero => simp [syracuseConst, totalShift]
  | succ j ih =>
    simp only [syracuseConst, totalShift]
    have ha1 : 1 ≤ stepV2 (iter S j x) := stepV2_ge_one (iter_S_pos_odd j hodd).2
    have h2ge : 2 * 2 ^ totalShift j x ≤ 2 ^ (totalShift j x + stepV2 (iter S j x)) := by
      rw [Nat.pow_add]
      have h2a : 2 ≤ 2 ^ stepV2 (iter S j x) := by
        have := Nat.pow_le_pow_right (by decide : 0 < 2) ha1; simpa using this
      calc 2 * 2 ^ totalShift j x = 2 ^ totalShift j x * 2 := Nat.mul_comm _ _
        _ ≤ 2 ^ totalShift j x * 2 ^ stepV2 (iter S j x) := Nat.mul_le_mul_left _ h2a
    have h3pos : 1 ≤ 3 ^ (j + 1) := pow3_pos_ptb (j + 1)
    have hpow3 : 3 ^ (j + 1) = 3 * 3 ^ j := by rw [Nat.pow_succ, Nat.mul_comm]
    have h1 : 3 * syracuseConst j x + 2 ^ totalShift j x < 3 ^ (j + 1) * (2 * 2 ^ totalShift j x) := by
      have hlt3 : 3 * syracuseConst j x < 3 ^ (j + 1) * 2 ^ totalShift j x := by
        rw [hpow3, Nat.mul_assoc]; exact Nat.mul_lt_mul_of_pos_left ih (by decide : 0 < 3)
      have h2t : 2 ^ totalShift j x ≤ 3 ^ (j + 1) * 2 ^ totalShift j x := by
        calc 2 ^ totalShift j x = 1 * 2 ^ totalShift j x := (Nat.one_mul _).symm
          _ ≤ 3 ^ (j + 1) * 2 ^ totalShift j x := Nat.mul_le_mul_right _ h3pos
      have hdouble : 3 ^ (j + 1) * (2 * 2 ^ totalShift j x) =
          3 ^ (j + 1) * 2 ^ totalShift j x + 3 ^ (j + 1) * 2 ^ totalShift j x := by grind
      omega
    have hm := Nat.mul_le_mul_left (3 ^ (j + 1)) h2ge
    omega

/-- Exact two-sided Syracuse orbit sandwich whenever `totalShift K x ≤ u` and `2^u ≤ x`:
    for EVERY `j ≤ K`, `3^j * x ≤ 2^(totalShift j x) * iter S j x < 2 * 3^j * x`! -/
private theorem syracuse_orbit_sandwich {x u K j : Nat} (hodd : x % 2 = 1)
    (hx : 2 ^ u ≤ x) (hA : totalShift K x ≤ u) (hj : j ≤ K) :
    3 ^ j * x ≤ 2 ^ totalShift j x * iter S j x ∧
    2 ^ totalShift j x * iter S j x < 2 * 3 ^ j * x := by
  have heq := syracuse_orbit_eq j hodd
  have hC := syracuseConst_lt hodd j
  have hAj : totalShift j x ≤ u := Nat.le_trans (totalShift_mono hj) hA
  have h2le : 2 ^ totalShift j x ≤ x :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) hAj) hx
  have hCle : syracuseConst j x < 3 ^ j * x :=
    Nat.lt_of_lt_of_le hC (Nat.mul_le_mul_left (3 ^ j) h2le)
  rw [heq]
  have : 2 * 3 ^ j * x = 3 ^ j * x + 3 ^ j * x := by grind
  omega

/-- Elementary Bernoulli-type bound: for `Y ≥ 2 * K` (`Y ≥ 1`), `(1 + 1 / Y)^K ≤ 1 + 2 * K / Y`! -/
private theorem one_add_inv_pow_le {Y K : Nat} (hY : 2 * K ≤ Y) (hY1 : 1 ≤ Y) :
    (1 + inv (ofNat Y)) ^ K ≤ 1 + ofNat (2 * K) * inv (ofNat Y) := by
  have hY_pos : (0 : EReal) < ofNat Y := ofNat_pos (by omega)
  have hinv_nn : 0 ≤ inv (ofNat Y) := le_of_lt (inv_pos hY_pos)
  have haux : ∀ k, k ≤ K → (1 + inv (ofNat Y)) ^ k ≤ 1 + ofNat (2 * k) * inv (ofNat Y) := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 : (1 + inv (ofNat Y)) ^ 0 = 1 := rfl
      rw [h0, Nat.mul_zero, ofNat_zero, zero_mul, add_zero]; exact le_refl 1
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have h1Y_nn : 0 ≤ 1 + inv (ofNat Y) := by grind
      have hpow : (1 + inv (ofNat Y)) ^ (k + 1) = (1 + inv (ofNat Y)) ^ k * (1 + inv (ofNat Y)) := rfl
      rw [hpow]
      have hm := mul_le_mul_of_nonneg_right hprev h1Y_nn
      have h2k_le : ofNat (2 * k) * inv (ofNat Y) ≤ 1 := by
        have hle := mul_le_mul_of_nonneg_right (ofNat_le_iff.mpr (by omega : 2 * k ≤ Y)) hinv_nn
        have hcan := mul_inv_cancel (ne_of_lt hY_pos).symm
        grind
      have hsq : ofNat (2 * k) * inv (ofNat Y) * inv (ofNat Y) ≤ inv (ofNat Y) := by
        have := mul_le_mul_of_nonneg_right h2k_le hinv_nn; grind
      have hstep : (1 + ofNat (2 * k) * inv (ofNat Y)) * (1 + inv (ofNat Y)) ≤
          1 + ofNat (2 * (k + 1)) * inv (ofNat Y) := by
        have hnat : ofNat (2 * (k + 1)) = ofNat (2 * k) + 2 := by
          rw [show 2 * (k + 1) = 2 * k + 2 by omega, ofNat_add]; rfl
        rw [hnat]; grind
      exact le_trans hm hstep
  exact haux K (Nat.le_refl K)

/-- **Per-Shell Typical/Atypical Split (`shell_split_atypical`)**:
    Splits `rhoShell B n m` into typical shifts `2*K - Δ ≤ totalShift K x < 2*K + Δ`
    plus a Chebyshev tail error `≤ 36 * K / Δ^2`. -/
private theorem shell_split_atypical {B n m K Δ : Nat}
    (hΔ : 4 ≤ Δ) (hΔK : Δ < 2 * K) (hper : 2 ^ (2 * K + Δ) * 3 ^ n ≤ 2 ^ m) :
    rhoShell B n m ≤
      sumRangeR (2 ^ m) (fun d =>
        let x := 2 ^ m + d
        if x % 2 = 1 ∧ BadOrbit B x ∧ 2 * K - Δ ≤ totalShift K x ∧ totalShift K x < 2 * K + Δ then
          syrDens n x * inv (ofNat x)
        else 0) +
      ofNat (36 * K) / ofNat (Δ * Δ) := by
  let L1 := 2 * K - Δ
  let L2 := 2 * K + Δ
  have hsplit : rhoShell B n m ≤
      sumRangeR (2 ^ m) (fun d =>
        let x := 2 ^ m + d
        if x % 2 = 1 ∧ BadOrbit B x ∧ L1 ≤ totalShift K x ∧ totalShift K x < L2 then
          syrDens n x * inv (ofNat x)
        else 0) +
      sumRangeR (2 ^ m) (fun d =>
        if K + 1 ≤ oddCount L1 (2 ^ m + d) then syrDens n (2 ^ m + d) * inv (ofNat (2 ^ m + d)) else 0) +
      sumRangeR (2 ^ m) (fun d =>
        if oddCount L2 (2 ^ m + d) < K + 1 then syrDens n (2 ^ m + d) * inv (ofNat (2 ^ m + d)) else 0) := by
    unfold rhoShell
    rw [← sumRangeR_add, ← sumRangeR_add]
    apply sumRangeR_le; intro d _
    dsimp only
    have hterm_nn : 0 ≤ syrDens n (2 ^ m + d) * inv (ofNat (2 ^ m + d)) :=
      mul_nonneg (syrDens_nonneg n _) (le_of_lt (inv_pos (ofNat_pos (by have := pow2_pos_ptb m; omega))))
    by_cases hc : (2 ^ m + d) % 2 = 1 ∧ BadOrbit B (2 ^ m + d)
    · rw [ptb_if_pos hc]
      have heq1 := totalShift_lt_iff_oddCount_ge K L1 (2 ^ m + d) hc.1
      have heq2 := totalShift_lt_iff_oddCount_ge K L2 (2 ^ m + d) hc.1
      by_cases htyp : L1 ≤ totalShift K (2 ^ m + d) ∧ totalShift K (2 ^ m + d) < L2
      · have hall : (2 ^ m + d) % 2 = 1 ∧ BadOrbit B (2 ^ m + d) ∧ L1 ≤ totalShift K (2 ^ m + d) ∧ totalShift K (2 ^ m + d) < L2 :=
          ⟨hc.1, hc.2, htyp.1, htyp.2⟩
        rw [ptb_if_pos hall]
        have hnn1 : 0 ≤ if K + 1 ≤ oddCount L1 (2 ^ m + d) then syrDens n (2 ^ m + d) * inv (ofNat (2 ^ m + d)) else 0 := by
          split; exact hterm_nn; exact le_refl 0
        have hnn2 : 0 ≤ if oddCount L2 (2 ^ m + d) < K + 1 then syrDens n (2 ^ m + d) * inv (ofNat (2 ^ m + d)) else 0 := by
          split; exact hterm_nn; exact le_refl 0
        grind
      · have hnf : ¬ ((2 ^ m + d) % 2 = 1 ∧ BadOrbit B (2 ^ m + d) ∧ L1 ≤ totalShift K (2 ^ m + d) ∧ totalShift K (2 ^ m + d) < L2) :=
          fun h => htyp ⟨h.2.2.1, h.2.2.2⟩
        rw [ptb_if_neg hnf, zero_add]
        by_cases hlo : totalShift K (2 ^ m + d) < L1
        · have ho1 : K + 1 ≤ oddCount L1 (2 ^ m + d) := heq1.mp hlo
          rw [ptb_if_pos ho1]
          have hnn2 : 0 ≤ if oddCount L2 (2 ^ m + d) < K + 1 then syrDens n (2 ^ m + d) * inv (ofNat (2 ^ m + d)) else 0 := by
            split; exact hterm_nn; exact le_refl 0
          grind
        · have hhi : ¬ (totalShift K (2 ^ m + d) < L2) := by omega
          have ho2 : oddCount L2 (2 ^ m + d) < K + 1 := by
            have : ¬ (K + 1 ≤ oddCount L2 (2 ^ m + d)) := fun h => hhi (heq2.mpr h)
            omega
          rw [ptb_if_pos ho2]
          have hnn1 : 0 ≤ if K + 1 ≤ oddCount L1 (2 ^ m + d) then syrDens n (2 ^ m + d) * inv (ofNat (2 ^ m + d)) else 0 := by
            split; exact hterm_nn; exact le_refl 0
          grind
    · have hnf : ¬ ((2 ^ m + d) % 2 = 1 ∧ BadOrbit B (2 ^ m + d) ∧ L1 ≤ totalShift K (2 ^ m + d) ∧ totalShift K (2 ^ m + d) < L2) :=
        fun h => hc ⟨h.1, h.2.1⟩
      rw [ptb_if_neg hc, ptb_if_neg hnf, zero_add]
      have hnn1 : 0 ≤ if K + 1 ≤ oddCount L1 (2 ^ m + d) then syrDens n (2 ^ m + d) * inv (ofNat (2 ^ m + d)) else 0 := by
        split; exact hterm_nn; exact le_refl 0
      have hnn2 : 0 ≤ if oddCount L2 (2 ^ m + d) < K + 1 then syrDens n (2 ^ m + d) * inv (ofNat (2 ^ m + d)) else 0 := by
        split; exact hterm_nn; exact le_refl 0
      grind
  have hper1 : 2 ^ L1 * 3 ^ n ≤ 2 ^ m :=
    Nat.le_trans (Nat.mul_le_mul_right (3 ^ n) (Nat.pow_le_pow_right (by decide : 0 < 2) (by dsimp only [L1, L2]; omega))) hper
  have hcheb1_raw := shell_syrDens_oddCount_le m L1 n hper1 (fun c => K + 1 ≤ c)
  have hcheb1_congr :
      (sumRangeR (2 ^ L1) fun r =>
        @ite EReal (K + 1 ≤ oddCount L1 r) (Classical.propDecidable _) (inv (ofNat (2 ^ L1))) 0) =
      (sumRangeR (2 ^ L1) fun r => if K + 1 ≤ oddCount L1 r then inv (ofNat (2 ^ L1)) else 0) :=
    sumRangeR_congr fun r _ => by
      by_cases hc : K + 1 ≤ oddCount L1 r
      · rw [@ptb_if_pos _ (Classical.propDecidable _) _ _ _ hc, ptb_if_pos hc]
      · rw [@ptb_if_neg _ (Classical.propDecidable _) _ _ _ hc, ptb_if_neg hc]
  have hcheb1 := le_trans (by rw [hcheb1_congr] at hcheb1_raw; exact hcheb1_raw)
    (mul_le_mul_of_nonneg_left (oddCount_chebyshev_ge L1 (K + 1) (by dsimp only [L1]; omega)) (by grind))
  have hcheb2_raw := shell_syrDens_oddCount_le m L2 n hper (fun c => c < K + 1)
  have hcheb2_congr :
      (sumRangeR (2 ^ L2) fun r =>
        @ite EReal (oddCount L2 r < K + 1) (Classical.propDecidable _) (inv (ofNat (2 ^ L2))) 0) =
      (sumRangeR (2 ^ L2) fun r => if oddCount L2 r < K + 1 then inv (ofNat (2 ^ L2)) else 0) :=
    sumRangeR_congr fun r _ => by
      by_cases hc : oddCount L2 r < K + 1
      · rw [@ptb_if_pos _ (Classical.propDecidable _) _ _ _ hc, ptb_if_pos hc]
      · rw [@ptb_if_neg _ (Classical.propDecidable _) _ _ _ hc, ptb_if_neg hc]
  have hcheb2 := le_trans (by rw [hcheb2_congr] at hcheb2_raw; exact hcheb2_raw)
    (mul_le_mul_of_nonneg_left (oddCount_chebyshev_lt L2 (K + 1) (by dsimp only [L2]; omega)) (by grind))
  have hbd1 : 2 * (ofNat L1 / ofNat ((2 * (K + 1) - L1) * (2 * (K + 1) - L1))) ≤
      ofNat (4 * K) / ofNat (Δ * Δ) := by
    have hnum : ofNat L1 ≤ ofNat (2 * K) := ofNat_le_iff.mpr (by dsimp only [L1]; omega)
    have hden_pos : (0 : EReal) < ofNat (Δ * Δ) := ofNat_pos (Nat.mul_pos (by omega) (by omega))
    have hden_le : ofNat (Δ * Δ) ≤ ofNat ((2 * (K + 1) - L1) * (2 * (K + 1) - L1)) :=
      ofNat_le_iff.mpr (Nat.mul_le_mul (by dsimp only [L1]; omega) (by dsimp only [L1]; omega))
    have hinv := inv_le_inv hden_pos hden_le
    have h1 : ofNat L1 / ofNat ((2 * (K + 1) - L1) * (2 * (K + 1) - L1)) ≤ ofNat (2 * K) / ofNat (Δ * Δ) := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact le_trans (mul_le_mul_of_nonneg_left hinv (ofNat_nonneg _))
        (mul_le_mul_of_nonneg_right hnum (le_of_lt (inv_pos hden_pos)))
    have hm := mul_le_mul_of_nonneg_left h1 (by grind : (0 : EReal) ≤ 2)
    have h2eq : 2 * (ofNat (2 * K) / ofNat (Δ * Δ)) = ofNat (4 * K) / ofNat (Δ * Δ) := by
      rw [div_eq_mul_inv, div_eq_mul_inv, show 4 * K = 2 * (2 * K) by omega, ofNat_mul 2 (2 * K)]
      have h2 : ofNat 2 = (2 : EReal) := rfl
      rw [h2, mul_assoc]
    rwa [h2eq] at hm
  have hbd2 : 2 * (ofNat L2 / ofNat ((L2 - 2 * (K + 1)) * (L2 - 2 * (K + 1)))) ≤
      ofNat (32 * K) / ofNat (Δ * Δ) := by
    have hnum : ofNat L2 ≤ ofNat (4 * K) := ofNat_le_iff.mpr (by dsimp only [L2]; omega)
    have hdiff_ge : Δ ≤ 2 * (L2 - 2 * (K + 1)) := by dsimp only [L2]; omega
    have hsq_ge : Δ * Δ ≤ 4 * ((L2 - 2 * (K + 1)) * (L2 - 2 * (K + 1))) := by
      have := Nat.mul_le_mul hdiff_ge hdiff_ge
      have hre : 2 * (L2 - 2 * (K + 1)) * (2 * (L2 - 2 * (K + 1))) = 4 * ((L2 - 2 * (K + 1)) * (L2 - 2 * (K + 1))) := by grind
      omega
    have hd2_pos : (0 : EReal) < ofNat (Δ * Δ) := ofNat_pos (Nat.mul_pos (by omega) (by omega))
    have hinv4 : inv (ofNat ((L2 - 2 * (K + 1)) * (L2 - 2 * (K + 1)))) ≤ 4 * inv (ofNat (Δ * Δ)) := by
      have h4 := inv_le_inv hd2_pos (ofNat_le_iff.mpr hsq_ge)
      rw [ofNat_mul, inv_mul_rev] at h4
      have h4eq : ofNat 4 = (4 : EReal) := rfl
      have h4c := mul_inv_cancel (by grind : (4 : EReal) ≠ 0)
      rw [h4eq] at h4
      have hm4 := mul_le_mul_of_nonneg_left h4 (by grind : (0 : EReal) ≤ 4)
      grind
    have h1 : ofNat L2 / ofNat ((L2 - 2 * (K + 1)) * (L2 - 2 * (K + 1))) ≤
        ofNat (4 * K) * (4 * inv (ofNat (Δ * Δ))) := by
      rw [div_eq_mul_inv]
      exact le_trans (mul_le_mul_of_nonneg_left hinv4 (ofNat_nonneg _))
        (mul_le_mul_of_nonneg_right hnum (mul_nonneg (by grind) (le_of_lt (inv_pos hd2_pos))))
    have h2 := mul_le_mul_of_nonneg_left h1 (by grind : (0 : EReal) ≤ 2)
    have h32 : 2 * (ofNat (4 * K) * (4 * inv (ofNat (Δ * Δ)))) = ofNat (32 * K) / ofNat (Δ * Δ) := by
      rw [div_eq_mul_inv, show 32 * K = 8 * (4 * K) by omega, ofNat_mul 8 (4 * K)]
      have h8 : ofNat 8 = (8 : EReal) := rfl
      rw [h8]
      clear hsplit hper1 hcheb1_raw hcheb1_congr hcheb1 hcheb2_raw hcheb2_congr hcheb2 hbd1 hnum hdiff_ge hsq_ge hd2_pos hinv4 h1 h2
      grind
    rwa [h32] at h2
  have hsum36 : ofNat (4 * K) / ofNat (Δ * Δ) + ofNat (32 * K) / ofNat (Δ * Δ) =
      ofNat (36 * K) / ofNat (Δ * Δ) := by
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, ← add_mul, ← ofNat_add,
        show 4 * K + 32 * K = 36 * K by omega]
  have hc1 := le_trans hcheb1 hbd1
  have hc2 := le_trans hcheb2 hbd2
  clear hcheb1 hcheb2 hbd1 hbd2 hper1
  grind

/-- Exact trajectory & endpoint bounds for every typical odd `x ∈ [2^u, 2^(u+w))`. -/
private theorem typical_orbit_bounds {x u w K Δ : Nat}
    (hodd : x % 2 = 1) (hx_lo : 2 ^ u ≤ x) (hx_hi : x < 2 ^ (u + w))
    (hA_lo : 2 * K - Δ ≤ totalShift K x) (hA_hi : totalShift K x < 2 * K + Δ)
    (hΔK : Δ ≤ 2 * K) (hA_half : 2 * K + Δ ≤ u / 2) (hdrop : sDrop K + Δ + 1 ≤ u) :
    (∀ j, j ≤ K → 2 ^ (u / 2) ≤ iter S j x ∧ iter S j x < 2 ^ (u + w + 2 * K + 1)) ∧
    2 ^ (u - sDrop K - Δ - 1) ≤ iter S K x ∧
    iter S K x < 2 ^ (u + w - sDrop K + Δ + 1) := by
  have hA_u : totalShift K x ≤ u := by omega
  have hsand_all : ∀ j, j ≤ K → 2 ^ (u / 2) ≤ iter S j x ∧ iter S j x < 2 ^ (u + w + 2 * K + 1) := by
    intro j hj
    have ⟨hlo, hhi⟩ := syracuse_orbit_sandwich hodd hx_lo hA_u hj
    have hAj_half : totalShift j x ≤ u / 2 := Nat.le_trans (totalShift_mono hj) (by omega)
    constructor
    · have h1 : 2 ^ u ≤ 2 ^ totalShift j x * iter S j x := by
        have h31 : 1 ≤ 3 ^ j := pow3_pos_ptb j
        have h3x : x ≤ 3 ^ j * x := by
          calc x = 1 * x := (Nat.one_mul x).symm
            _ ≤ 3 ^ j * x := Nat.mul_le_mul_right x h31
        exact Nat.le_trans hx_lo (Nat.le_trans h3x hlo)
      have h2 : 2 ^ totalShift j x * iter S j x ≤ 2 ^ (u / 2) * iter S j x :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) hAj_half)
      have hpow : 2 ^ (u / 2) * 2 ^ (u / 2) ≤ 2 ^ u := by
        rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      exact Nat.le_of_mul_le_mul_left (Nat.le_trans hpow (Nat.le_trans h1 h2)) (pow2_pos_ptb (u / 2))
    · have h1 : iter S j x ≤ 2 ^ totalShift j x * iter S j x := by
        have h2p : 1 ≤ 2 ^ totalShift j x := pow2_pos_ptb _
        calc iter S j x = 1 * iter S j x := (Nat.one_mul _).symm
          _ ≤ 2 ^ totalShift j x * iter S j x := Nat.mul_le_mul_right _ h2p
      have h3j : 3 ^ j ≤ 2 ^ (2 * K) :=
        Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 3) hj) (pow3_le_pow2_double K)
      have h2 : 2 * 3 ^ j * x < 2 ^ (u + w + 2 * K + 1) := by
        have hmul : 2 * 3 ^ j * x < 2 * 3 ^ j * 2 ^ (u + w) :=
          Nat.mul_lt_mul_of_pos_left hx_hi (Nat.mul_pos (by decide : 0 < 2) (pow3_pos_ptb j))
        have hle : 2 * 3 ^ j * 2 ^ (u + w) ≤ 2 * 2 ^ (2 * K) * 2 ^ (u + w) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 h3j)
        have hpow : 2 * 2 ^ (2 * K) * 2 ^ (u + w) = 2 ^ (u + w + 2 * K + 1) := by
          have : 2 * 2 ^ (2 * K) = 2 ^ (2 * K + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
          rw [this, ← Nat.pow_add]; congr 1; omega
        omega
      omega
  have ⟨hloK, hhiK⟩ := syracuse_orbit_sandwich hodd hx_lo hA_u (Nat.le_refl K)
  have ⟨hs_lo, hs_hi⟩ := sDrop_spec K
  let s := sDrop K
  refine ⟨hsand_all, ?_, ?_⟩
  · -- Lower bound: `2^(u - s - Δ - 1) ≤ iter S K x`
    have h1 : 3 ^ K * 2 ^ u ≤ 2 ^ (2 * K + Δ) * iter S K x :=
      Nat.le_trans (Nat.mul_le_mul_left (3 ^ K) hx_lo)
        (Nat.le_trans hloK (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))))
    have hm1 := Nat.mul_le_mul_left (2 ^ (s + 1)) h1
    have hlt := Nat.mul_lt_mul_of_pos_right hs_hi (pow2_pos_ptb u)
    have hL : 2 ^ (2 * K) * 2 ^ u = 2 ^ (2 * K + (s + 1 + Δ)) * 2 ^ (u - s - Δ - 1) := by
      rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    have hR : 2 ^ (s + 1) * (2 ^ (2 * K + Δ) * iter S K x) = 2 ^ (2 * K + (s + 1 + Δ)) * iter S K x := by
      rw [← Nat.mul_assoc, ← Nat.pow_add]; congr 1; congr 1; omega
    have hM : 2 ^ (s + 1) * (3 ^ K * 2 ^ u) = 2 ^ (s + 1) * 3 ^ K * 2 ^ u := (Nat.mul_assoc _ _ _).symm
    rw [hM] at hm1
    have hlt2 : 2 ^ (2 * K + (s + 1 + Δ)) * 2 ^ (u - s - Δ - 1) < 2 ^ (2 * K + (s + 1 + Δ)) * iter S K x := by
      rw [← hL, ← hR]; exact Nat.lt_of_lt_of_le hlt hm1
    exact Nat.le_of_lt (Nat.lt_of_mul_lt_mul_left hlt2)
  · -- Upper bound: `iter S K x < 2^(u + w - s + Δ + 1)`
    have h1 : 2 ^ (2 * K - Δ) * iter S K x < 2 * 3 ^ K * 2 ^ (u + w) := by
      have hleA : 2 ^ (2 * K - Δ) * iter S K x ≤ 2 ^ totalShift K x * iter S K x :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) hA_lo)
      have hltX : 2 * 3 ^ K * x < 2 * 3 ^ K * 2 ^ (u + w) :=
        Nat.mul_lt_mul_of_pos_left hx_hi (Nat.mul_pos (by decide : 0 < 2) (pow3_pos_ptb K))
      omega
    have hm1 := Nat.mul_lt_mul_of_pos_left h1 (pow2_pos_ptb s)
    have hL : 2 ^ s * (2 ^ (2 * K - Δ) * iter S K x) = 2 ^ (2 * K - Δ + s) * iter S K x := by
      rw [← Nat.mul_assoc, ← Nat.pow_add]; congr 1; congr 1; omega
    have hR_le : 2 ^ s * (2 * 3 ^ K * 2 ^ (u + w)) ≤ 2 ^ (2 * K - Δ + s) * 2 ^ (u + w - s + Δ + 1) := by
      have hre : 2 ^ s * (2 * 3 ^ K * 2 ^ (u + w)) = 2 * (2 ^ s * 3 ^ K) * 2 ^ (u + w) := by grind
      rw [hre]
      have hle1 : 2 * (2 ^ s * 3 ^ K) * 2 ^ (u + w) ≤ 2 * 2 ^ (2 * K) * 2 ^ (u + w) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hs_lo)
      have hpow : 2 * 2 ^ (2 * K) * 2 ^ (u + w) = 2 ^ (2 * K - Δ + s) * 2 ^ (u + w - s + Δ + 1) := by
        have h21 : 2 * 2 ^ (2 * K) = 2 ^ (2 * K + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [h21, ← Nat.pow_add, ← Nat.pow_add]
        congr 1; dsimp only [s]; omega
      omega
    rw [hL] at hm1
    exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le hm1 hR_le)

/-- **Core Window Pushforward Lemma (`syr_window_push_le`)**:
    Pushes the weighted harmonic density `rho B n u w` forward by `K` Syracuse steps
    with atypical cutoff `Δ`, producing a widened window `(u', w')` at modulus `n + K`
    with purely additive Chebyshev + widening + harmonic-shift errors! -/
private theorem syr_window_push_le {B n u w K Δ : Nat}
    (hw : 1 ≤ w) (hΔ : 4 ≤ Δ) (hΔK : Δ < 2 * K)
    (hper : 2 ^ (2 * K + Δ) * 3 ^ n ≤ 2 ^ u)
    (hA_half : 2 * K + Δ ≤ u / 2)
    (hdrop : sDrop K + Δ + 2 ≤ u)
    (hY_ok : 2 * K ≤ 2 ^ (u / 2))
    (h3tgt : 3 ^ (n + K) ≤ 2 ^ (u - sDrop K - Δ - 1)) :
    let u' := u - sDrop K - Δ - 1
    let w' := w + 2 * Δ + 2
    rho B n u w ≤
      rho B (n + K) u' w' +
      ofNat (36 * K) / ofNat (Δ * Δ) +
      ofNat (4 * K) * inv (ofNat (2 ^ (u / 2))) +
      ofNat (4 * Δ + 4) * inv (ofNat w) +
      ofNat (4 * K * (2 * Δ + 2)) * inv (ofNat (2 ^ (u / 2))) * inv (ofNat w) := by
  let s := sDrop K
  let u' := u - s - Δ - 1
  let w' := w + 2 * Δ + 2
  let L1 := 2 * K - Δ
  let L2 := 2 * K + Δ
  let Ymin := 2 ^ (u / 2)
  let Ymax := 2 ^ (u + w + 2 * K + 1)
  have hYmin2 : 2 ≤ Ymin := by
    have : 1 ≤ u / 2 := by omega
    have := Nat.pow_le_pow_right (by decide : 0 < 2) this
    simpa [Ymin] using this
  -- Step 1: Sum `shell_split_atypical` over `j < w`
  have hsum_split : sumRangeR w (fun j => rhoShell B n (u + j)) ≤
      sumRangeR w (fun j =>
        sumRangeR (2 ^ (u + j)) (fun d =>
          let x := 2 ^ (u + j) + d
          if x % 2 = 1 ∧ BadOrbit B x ∧ L1 ≤ totalShift K x ∧ totalShift K x < L2 then
            syrDens n x * inv (ofNat x)
          else 0)) +
      ofNat w * (ofNat (36 * K) / ofNat (Δ * Δ)) := by
    rw [← sumRangeR_const, ← sumRangeR_add]
    apply sumRangeR_le; intro j _
    have h2m : 2 ^ u ≤ 2 ^ (u + j) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    exact shell_split_atypical hΔ hΔK (Nat.le_trans hper h2m)
  -- Step 2: Re-index typical shell sum to `sumRangeR (2^(u+w))`
  have htyp_eq : ∀ v,
      sumRangeR v (fun j =>
        sumRangeR (2 ^ (u + j)) (fun d =>
          let x := 2 ^ (u + j) + d
          if x % 2 = 1 ∧ BadOrbit B x ∧ L1 ≤ totalShift K x ∧ totalShift K x < L2 then
            syrDens n x * inv (ofNat x)
          else 0)) =
      sumRangeR (2 ^ (u + v)) (fun x =>
        if 2 ^ u ≤ x ∧ x % 2 = 1 ∧ BadOrbit B x ∧ L1 ≤ totalShift K x ∧ totalShift K x < L2 then
          syrDens n x * inv (ofNat x)
        else 0) := by
    intro v
    induction v with
    | zero =>
      rw [sumRangeR_zero, Nat.add_zero]
      symm
      rw [sumRangeR_congr (g := fun _ => 0) (fun x hx => by
        have hnf : ¬ (2 ^ u ≤ x ∧ x % 2 = 1 ∧ BadOrbit B x ∧ L1 ≤ totalShift K x ∧ totalShift K x < L2) := by omega
        rw [ptb_if_neg hnf]), sumRangeR_zero_fn]
    | succ v ih =>
      rw [sumRangeR_succ, ih]
      have hpow : 2 ^ (u + (v + 1)) = 2 ^ (u + v) + 2 ^ (u + v) := by
        have : u + (v + 1) = (u + v) + 1 := by omega
        rw [this, Nat.pow_succ]; omega
      rw [hpow, sumRangeR_append]
      congr 1
      apply sumRangeR_congr; intro d _
      dsimp only
      have hge : 2 ^ u ≤ 2 ^ (u + v) + d := by
        have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : u ≤ u + v); omega
      by_cases hc : (2 ^ (u + v) + d) % 2 = 1 ∧ BadOrbit B (2 ^ (u + v) + d) ∧
          L1 ≤ totalShift K (2 ^ (u + v) + d) ∧ totalShift K (2 ^ (u + v) + d) < L2
      · rw [ptb_if_pos hc, ptb_if_pos (⟨hge, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2⟩ :
            2 ^ u ≤ 2 ^ (u + v) + d ∧ (2 ^ (u + v) + d) % 2 = 1 ∧ BadOrbit B (2 ^ (u + v) + d) ∧
            L1 ≤ totalShift K (2 ^ (u + v) + d) ∧ totalShift K (2 ^ (u + v) + d) < L2)]
      · have hnf : ¬ (2 ^ u ≤ 2 ^ (u + v) + d ∧ (2 ^ (u + v) + d) % 2 = 1 ∧ BadOrbit B (2 ^ (u + v) + d) ∧
            L1 ≤ totalShift K (2 ^ (u + v) + d) ∧ totalShift K (2 ^ (u + v) + d) < L2) :=
          fun h => hc ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
        rw [ptb_if_neg hc, ptb_if_neg hnf]
  -- Step 3: Apply `syr_K_pushforward_le` with indicator `F` on `[2^u', 2^(u'+w')) ∩ BadOrbit B`
  let F : Nat → EReal := fun y =>
    if 2 ^ u' ≤ y ∧ y < 2 ^ (u' + w') ∧ BadOrbit B y then 1 else 0
  have hF_nn : ∀ y, 0 ≤ F y := fun y => by
    dsimp only [F]; split
    · grind
    · exact le_refl 0
  have hu'w' : u' + w' = u + w - s + Δ + 1 := by dsimp only [u', w']; omega
  have htyp_le_push :
      sumRangeR (2 ^ (u + w)) (fun x =>
        if 2 ^ u ≤ x ∧ x % 2 = 1 ∧ BadOrbit B x ∧ L1 ≤ totalShift K x ∧ totalShift K x < L2 then
          syrDens n x * inv (ofNat x)
        else 0) ≤
      sumRangeR (2 ^ (u + w)) (fun x =>
        if x % 2 = 1 ∧ (∀ j, j ≤ K → Ymin ≤ iter S j x ∧ iter S j x < Ymax) then
          syrDens n x * inv (ofNat x) * F (iter S K x)
        else 0) := by
    apply sumRangeR_le; intro x hx
    by_cases hc : 2 ^ u ≤ x ∧ x % 2 = 1 ∧ BadOrbit B x ∧ L1 ≤ totalShift K x ∧ totalShift K x < L2
    · rw [ptb_if_pos hc]
      have ⟨hall, hlo, hhi⟩ := typical_orbit_bounds hc.2.1 hc.1 hx hc.2.2.2.1 hc.2.2.2.2 (by omega) hA_half (by omega)
      have hbadK : BadOrbit B (iter S K x) := badOrbit_iter_S K hc.2.1 hc.2.2.1
      have hcond_K : x % 2 = 1 ∧ (∀ j, j ≤ K → Ymin ≤ iter S j x ∧ iter S j x < Ymax) := ⟨hc.2.1, hall⟩
      rw [ptb_if_pos hcond_K]
      dsimp only [F]
      have hFy : 2 ^ u' ≤ iter S K x ∧ iter S K x < 2 ^ (u' + w') ∧ BadOrbit B (iter S K x) :=
        ⟨hlo, by rwa [hu'w'], hbadK⟩
      rw [ptb_if_pos hFy, mul_one]; exact le_refl _
    · rw [ptb_if_neg hc]
      split
      · rename_i hc2
        have hx_pos : 0 < x := by omega
        exact mul_nonneg (mul_nonneg (syrDens_nonneg n x) (le_of_lt (inv_pos (ofNat_pos hx_pos)))) (hF_nn _)
      · exact le_refl 0
  have hpush := syr_K_pushforward_le K n (2 ^ (u + w)) Ymin Ymax hYmin2 F hF_nn
  -- Step 4: Identify the target sum with `sumRangeR w' (rhoShell B (n + K) (u' + j))`!
  have hY_le_target :
      sumRangeR Ymax (fun y =>
        if y % 2 = 1 ∧ Ymin ≤ y then syrDens (n + K) y * inv (ofNat y) * F y else 0) ≤
      sumRangeR w' (fun j => rhoShell B (n + K) (u' + j)) := by
    rw [sumRangeR_rhoShell_eq]
    have hpow_le : 2 ^ (u' + w') ≤ Ymax :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (by dsimp only [u', w', Ymax]; omega)
    have hsp : Ymax = 2 ^ (u' + w') + (Ymax - 2 ^ (u' + w')) := by omega
    rw [hsp, sumRangeR_append]
    have htail : sumRangeR (Ymax - 2 ^ (u' + w')) (fun j =>
        if (2 ^ (u' + w') + j) % 2 = 1 ∧ Ymin ≤ 2 ^ (u' + w') + j then
          syrDens (n + K) (2 ^ (u' + w') + j) * inv (ofNat (2 ^ (u' + w') + j)) * F (2 ^ (u' + w') + j)
        else 0) = 0 := by
      rw [sumRangeR_congr (g := fun _ => 0) (fun j _ => by
        dsimp only [F]
        have hnf : ¬ (2 ^ u' ≤ 2 ^ (u' + w') + j ∧ 2 ^ (u' + w') + j < 2 ^ (u' + w') ∧ BadOrbit B (2 ^ (u' + w') + j)) := by omega
        rw [ptb_if_neg hnf, mul_zero]
        split <;> rfl), sumRangeR_zero_fn]
    rw [htail, add_zero]
    apply sumRangeR_le; intro y hy
    dsimp only [F]
    by_cases hFy : 2 ^ u' ≤ y ∧ y < 2 ^ (u' + w') ∧ BadOrbit B y
    · rw [ptb_if_pos hFy, mul_one]
      by_cases hy1 : y % 2 = 1 ∧ Ymin ≤ y
      · rw [ptb_if_pos hy1, ptb_if_pos (⟨hFy.1, hy1.1, hFy.2.2⟩ : 2 ^ u' ≤ y ∧ y % 2 = 1 ∧ BadOrbit B y)]
        exact le_refl _
      · rw [ptb_if_neg hy1]
        split
        · exact mul_nonneg (syrDens_nonneg _ _) (le_of_lt (inv_pos (ofNat_pos (by have := pow2_pos_ptb u'; omega))))
        · exact le_refl 0
    · rw [ptb_if_neg hFy, mul_zero]
      have hnf : ¬ (2 ^ u' ≤ y ∧ y % 2 = 1 ∧ BadOrbit B y) := fun h => hFy ⟨h.1, hy, h.2.2⟩
      rw [ptb_if_neg hnf]
      split <;> exact le_refl 0
  -- Step 5: Combine everything and absorb `(1 + 2K/Ymin) * (w'/w) - 1` using `rho B (n+K) u' w' ≤ 2`!
  have h1Y_nn : 0 ≤ (1 + inv (ofNat Ymin)) ^ K := by
    have hbase : 0 ≤ 1 + inv (ofNat Ymin) := by
      have := inv_pos (ofNat_pos (by omega : 0 < Ymin)); grind
    have haux : ∀ (k : Nat), 0 ≤ (1 + inv (ofNat Ymin)) ^ k := fun k => by
      induction k with
      | zero => exact by grind
      | succ k ih => exact mul_nonneg ih hbase
    exact haux K
  have hcomb_sum : sumRangeR w (fun j => rhoShell B n (u + j)) ≤
      (1 + inv (ofNat Ymin)) ^ K * sumRangeR w' (fun j => rhoShell B (n + K) (u' + j)) +
      ofNat w * (ofNat (36 * K) / ofNat (Δ * Δ)) := by
    have h1 := le_trans htyp_le_push hpush
    have h2 := le_trans h1 (mul_le_mul_of_nonneg_left hY_le_target h1Y_nn)
    rw [htyp_eq w] at hsum_split
    exact le_trans hsum_split (by clear htyp_eq htyp_le_push hpush hY_le_target h1; grind)
  have hbern : (1 + inv (ofNat Ymin)) ^ K ≤ 1 + ofNat (2 * K) * inv (ofNat Ymin) :=
    one_add_inv_pow_le hY_ok (by omega)
  have hrho'_le2 : rho B (n + K) u' w' ≤ 2 :=
    rho_le_two B (n + K) u' w' (by dsimp only [w']; omega) h3tgt
  have hrho'_nn : 0 ≤ rho B (n + K) u' w' := rho_nonneg B (n + K) u' w'
  have hw'_pos : (0 : EReal) < ofNat w' := ofNat_pos (by dsimp only [w']; omega)
  have hw_pos : (0 : EReal) < ofNat w := ofNat_pos (by omega)
  have hsum_w'_eq : sumRangeR w' (fun j => rhoShell B (n + K) (u' + j)) =
      ofNat w' * rho B (n + K) u' w' := by
    unfold rho
    have hcan := mul_inv_cancel (ne_of_lt hw'_pos).symm
    clear hsum_split htyp_eq htyp_le_push hpush hY_le_target hcomb_sum hbern hrho'_le2 hrho'_nn
    grind
  rw [hsum_w'_eq] at hcomb_sum
  have hsum_w'_nn : 0 ≤ ofNat w' * rho B (n + K) u' w' := mul_nonneg (ofNat_nonneg _) hrho'_nn
  have hcomb2 : sumRangeR w (fun j => rhoShell B n (u + j)) ≤
      (1 + ofNat (2 * K) * inv (ofNat Ymin)) * (ofNat w' * rho B (n + K) u' w') +
      ofNat w * (ofNat (36 * K) / ofNat (Δ * Δ)) :=
    le_trans hcomb_sum (by have := mul_le_mul_of_nonneg_right hbern hsum_w'_nn; clear hsum_split htyp_eq htyp_le_push hpush hY_le_target hcomb_sum hbern; grind)
  -- Divide by `ofNat w` and expand `w' = w + (2 * Δ + 2)`!
  unfold rho
  have hm := mul_le_mul_of_nonneg_left hcomb2 (le_of_lt (inv_pos hw_pos))
  have hcan_w := mul_inv_cancel (ne_of_lt hw_pos).symm
  have hw'_split : ofNat w' = ofNat w + ofNat (2 * Δ + 2) := by
    dsimp only [w']; rw [show w + 2 * Δ + 2 = w + (2 * Δ + 2) by omega, ofNat_add]
  have hinvY_nn : 0 ≤ inv (ofNat Ymin) := le_of_lt (inv_pos (ofNat_pos (by omega : 0 < Ymin)))
  have hinvw_nn : 0 ≤ inv (ofNat w) := le_of_lt (inv_pos hw_pos)
  have hterm1 : (ofNat (2 * K) * inv (ofNat Ymin)) * rho B (n + K) u' w' ≤
      ofNat (4 * K) * inv (ofNat Ymin) := by
    have h1 := mul_le_mul_of_nonneg_left hrho'_le2 (mul_nonneg (ofNat_nonneg (2 * K)) hinvY_nn)
    have h4K : ofNat (4 * K) = ofNat (2 * K) * 2 := by
      rw [show 4 * K = 2 * K * 2 by omega, ofNat_mul (2 * K) 2]; rfl
    rw [ptb_mul2_swap, ← h4K] at h1
    exact h1
  have hterm2 : (ofNat (2 * Δ + 2) * inv (ofNat w)) * rho B (n + K) u' w' ≤
      ofNat (4 * Δ + 4) * inv (ofNat w) := by
    have h1 := mul_le_mul_of_nonneg_left hrho'_le2 (mul_nonneg (ofNat_nonneg (2 * Δ + 2)) hinvw_nn)
    have h4D : ofNat (4 * Δ + 4) = ofNat (2 * Δ + 2) * 2 := by
      rw [show 4 * Δ + 4 = (2 * Δ + 2) * 2 by omega, ofNat_mul (2 * Δ + 2) 2]; rfl
    rw [ptb_mul2_swap, ← h4D] at h1
    exact h1
  have hterm3 : (ofNat (2 * K) * inv (ofNat Ymin)) * (ofNat (2 * Δ + 2) * inv (ofNat w)) * rho B (n + K) u' w' ≤
      ofNat (4 * K * (2 * Δ + 2)) * inv (ofNat Ymin) * inv (ofNat w) := by
    have h1 := mul_le_mul_of_nonneg_left hrho'_le2
      (mul_nonneg (mul_nonneg (ofNat_nonneg (2 * K)) hinvY_nn) (mul_nonneg (ofNat_nonneg (2 * Δ + 2)) hinvw_nn))
    have h4KD : ofNat (4 * K * (2 * Δ + 2)) = ofNat (2 * K) * ofNat (2 * Δ + 2) * 2 := by
      have hnat : 4 * K * (2 * Δ + 2) = 2 * K * (2 * Δ + 2) * 2 := by
        rw [show 4 * K = 2 * K * 2 by omega, Nat.mul_right_comm]
      rw [hnat, ofNat_mul (2 * K * (2 * Δ + 2)) 2, ofNat_mul (2 * K) (2 * Δ + 2)]; rfl
    rw [ptb_mul2_swap4, ← h4KD] at h1
    exact h1
  rw [hw'_split, ptb_window_expand _ _ _ _ _ _ hcan_w] at hm
  dsimp only [Ymin, u', w', s] at hm hterm1 hterm2 hterm3 ⊢
  exact le_trans hm (add_le_add (add_le_add (add_le_add (le_refl _) hterm1) hterm2) hterm3)

/-- **Base-Band Elimination Lemma (`rho_base_band_le`)**:
    When `u0 ≥ U_MIN`, `u0 ≤ u ≤ u0 + u0 / 50`, and `wMin u ≤ w ≤ u / 256`,
    pushing by `K0 = u0 / 16` sends EVERY typical `x ∈ [2^u, 2^(u+w))` strictly below `2^u0`,
    eliminating it from `BadOrbit (2^u0)`! Thus `rho (2^u0) (nMod u) u w ≤ 5 / (root6 u)^2`! -/
private theorem rho_base_band_le {u0 u w : Nat}
    (hu0 : U_MIN ≤ u0) (hlo : u0 ≤ u) (hhi : u ≤ u0 + u0 / 50)
    (hw1 : 1 ≤ w) (hw_hi : w ≤ u / 256) :
    rho (2 ^ u0) (nMod u) u w ≤ ofNat 5 / ofNat ((root6 u) * (root6 u)) := by
  have hr_ge : 2048 ≤ root6 u := root6_ge_of_pow6_le (Nat.le_trans hu0 hlo)
  have ⟨hr_lo, hr_hi⟩ := root6_spec u
  have hu_lt2r : u < 2 * (root6 u) ^ 6 :=
    Nat.lt_of_lt_of_le hr_hi (pow6_succ_le_two_mul (by omega))
  have hr2_ge : 2048 * 2048 ≤ root6 u * root6 u := Nat.mul_le_mul hr_ge hr_ge
  have hΔ_small : 4000000 * deltaA u ≤ u := by
    have h1 : 4000000 ≤ root6 u * root6 u := by omega
    have h2 : 4000000 * (root6 u) ^ 4 ≤ (root6 u * root6 u) * (root6 u) ^ 4 :=
      Nat.mul_le_mul_right ((root6 u) ^ 4) h1
    have h3 : (root6 u * root6 u) * (root6 u) ^ 4 = (root6 u) ^ 6 := by
      rw [Nat.pow_succ (root6 u) 5, Nat.pow_succ (root6 u) 4]; grind
    dsimp only [deltaA]; omega
  have hΔ4 : 4 ≤ deltaA u := by
    have h4 : 2 ^ 4 ≤ (root6 u) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    dsimp only [deltaA]; omega
  have hu0_big : 1000000 ≤ u0 :=
    Nat.le_trans (by decide : 1000000 ≤ 2048 ^ 6) hu0
  have hu_le51 : 50 * u ≤ 51 * u0 := by
    have : 50 * (u0 / 50) ≤ u0 := Nat.mul_div_le u0 50
    omega
  have hw_le256 : 256 * w ≤ u := by
    have : 256 * (u / 256) ≤ u := Nat.mul_div_le u 256
    omega
  have hK0_mul : u0 ≤ 16 * (u0 / 16) + 15 := by omega
  have hK0_le : 16 * (u0 / 16) ≤ u0 := Nat.mul_div_le u0 16
  have hΔK0 : deltaA u < 2 * (u0 / 16) := by
    clear hhi hw_hi hr_ge hr_lo hr_hi hu_lt2r hr2_ge hΔ4 hu0
    omega
  have hA_half : 2 * (u0 / 16) + deltaA u ≤ u / 2 := by
    clear hhi hw_hi hr_ge hr_lo hr_hi hu_lt2r hr2_ge hΔ4 hu0
    omega
  have hs0_ge : 2 * ((u0 / 16) / 5) ≤ sDrop (u0 / 16) := sDrop_ge (u0 / 16)
  have hs0_le : sDrop (u0 / 16) ≤ (u0 / 16 + 1) / 2 := sDrop_le (u0 / 16)
  have hs0_lo_mul : u0 ≤ 40 * sDrop (u0 / 16) + 80 := by
    have h5 : u0 / 16 ≤ 5 * ((u0 / 16) / 5) + 4 := by omega
    clear hhi hw_hi hr_ge hr_lo hr_hi hu_lt2r hr2_ge hΔ4 hu0 hu_le51 hw_le256 hA_half hΔK0 hΔ_small hs0_le
    omega
  have hs0_hi_mul : 2 * sDrop (u0 / 16) ≤ u0 / 16 + 1 := by
    have : 2 * ((u0 / 16 + 1) / 2) ≤ u0 / 16 + 1 := Nat.mul_div_le (u0 / 16 + 1) 2
    omega
  have hdrop : sDrop (u0 / 16) + deltaA u + 1 ≤ u := by
    clear hhi hw_hi hr_ge hr_lo hr_hi hu_lt2r hr2_ge hΔ4 hu0 hs0_ge hs0_le hs0_lo_mul hA_half
    omega
  have hkill : u + w - sDrop (u0 / 16) + deltaA u + 1 ≤ u0 := by
    clear hhi hw_hi hr_ge hr_lo hr_hi hu_lt2r hr2_ge hΔ4 hu0 hs0_ge hs0_le hs0_hi_mul hA_half hΔK0
    omega
  have hper : 2 ^ (2 * (u0 / 16) + deltaA u) * 3 ^ nMod u ≤ 2 ^ u := by
    have h3 : 3 ^ nMod u ≤ 2 ^ (2 * nMod u) := pow3_le_pow2_double (nMod u)
    have hexp : (2 * (u0 / 16) + deltaA u) + 2 * nMod u ≤ u := by
      have hn16 : 16 * nMod u ≤ u := Nat.mul_div_le u 16
      clear hhi hw_hi hr_ge hr_lo hr_hi hu_lt2r hr2_ge hΔ4 hu0 hs0_ge hs0_le hs0_lo_mul hs0_hi_mul hA_half hΔK0 hkill hdrop
      omega
    calc 2 ^ (2 * (u0 / 16) + deltaA u) * 3 ^ nMod u
        ≤ 2 ^ (2 * (u0 / 16) + deltaA u) * 2 ^ (2 * nMod u) := Nat.mul_le_mul_left _ h3
      _ = 2 ^ ((2 * (u0 / 16) + deltaA u) + 2 * nMod u) := (Nat.pow_add _ _ _).symm
      _ ≤ 2 ^ u := Nat.pow_le_pow_right (by decide : 0 < 2) hexp
  have hshell_bd : ∀ j, j < w → rhoShell (2 ^ u0) (nMod u) (u + j) ≤ ofNat (36 * (u0 / 16)) / ofNat (deltaA u * deltaA u) := by
    intro j hj
    have h2m : 2 ^ u ≤ 2 ^ (u + j) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    have hsp := shell_split_atypical (B := 2 ^ u0) (n := nMod u) (m := u + j) hΔ4 hΔK0 (Nat.le_trans hper h2m)
    have hzero : sumRangeR (2 ^ (u + j)) (fun d =>
        let x := 2 ^ (u + j) + d
        if x % 2 = 1 ∧ BadOrbit (2 ^ u0) x ∧ 2 * (u0 / 16) - deltaA u ≤ totalShift (u0 / 16) x ∧
            totalShift (u0 / 16) x < 2 * (u0 / 16) + deltaA u then
          syrDens (nMod u) x * inv (ofNat x)
        else 0) = 0 := by
      rw [sumRangeR_congr (g := fun _ => 0) (fun d hd => by
        dsimp only
        have hnf : ¬ ((2 ^ (u + j) + d) % 2 = 1 ∧ BadOrbit (2 ^ u0) (2 ^ (u + j) + d) ∧
            2 * (u0 / 16) - deltaA u ≤ totalShift (u0 / 16) (2 ^ (u + j) + d) ∧
            totalShift (u0 / 16) (2 ^ (u + j) + d) < 2 * (u0 / 16) + deltaA u) := by
          intro ⟨hodd, hbad, hAlo, hAhi⟩
          have hx_lo : 2 ^ u ≤ 2 ^ (u + j) + d := by omega
          have hx_hi : 2 ^ (u + j) + d < 2 ^ (u + w) := by
            have h1 : 2 ^ (u + j) + d < 2 ^ (u + j + 1) := by rw [Nat.pow_succ]; omega
            have h2 : 2 ^ (u + j + 1) ≤ 2 ^ (u + w) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
            omega
          have ⟨_, _, hhiS⟩ := typical_orbit_bounds hodd hx_lo hx_hi hAlo hAhi (by omega) hA_half hdrop
          have hlt_B : iter S (u0 / 16) (2 ^ (u + j) + d) < 2 ^ u0 :=
            Nat.lt_of_lt_of_le hhiS (Nat.pow_le_pow_right (by decide : 0 < 2) hkill)
          have hge_B : 2 ^ u0 ≤ iter S (u0 / 16) (2 ^ (u + j) + d) := by
            rw [← iter_S_eq_iter_T_totalShift (u0 / 16) hodd]; exact hbad _
          omega
        rw [ptb_if_neg hnf]), sumRangeR_zero_fn]
    rw [hzero, zero_add] at hsp
    exact hsp
  unfold rho
  have hsum : sumRangeR w (fun j => rhoShell (2 ^ u0) (nMod u) (u + j)) ≤
      ofNat w * (ofNat (36 * (u0 / 16)) / ofNat (deltaA u * deltaA u)) := by
    rw [← sumRangeR_const]
    exact sumRangeR_le hshell_bd
  have hw_pos : (0 : EReal) < ofNat w := ofNat_pos (by omega)
  have hm := mul_le_mul_of_nonneg_left hsum (le_of_lt (inv_pos hw_pos))
  have hcan := mul_inv_cancel (ne_of_lt hw_pos).symm
  rw [← mul_assoc, mul_comm (inv (ofNat w)) (ofNat w), hcan, one_mul] at hm
  refine le_trans hm ?_
  have hΔsq_pos : (0 : EReal) < ofNat (deltaA u * deltaA u) := ofNat_pos (Nat.mul_pos (by omega) (by omega))
  have hr2_pos : (0 : EReal) < ofNat (root6 u * root6 u) := ofNat_pos (Nat.mul_pos (by omega) (by omega))
  have hcross : (36 * (u0 / 16)) * (root6 u * root6 u) ≤ 5 * (deltaA u * deltaA u) := by
    have h36 : 36 * (u0 / 16) ≤ 5 * (root6 u) ^ 6 := by omega
    have hΔ2 : deltaA u * deltaA u = (root6 u) ^ 6 * (root6 u * root6 u) := by
      dsimp only [deltaA]
      rw [← Nat.pow_add (root6 u) 4 4,
          show (root6 u) ^ (4 + 4) = (root6 u) ^ 6 * (root6 u * root6 u) by
            rw [show 4 + 4 = 6 + 2 by decide, Nat.pow_add, Nat.pow_succ (root6 u) 1, Nat.pow_one]]
    rw [hΔ2, ← Nat.mul_assoc 5 ((root6 u) ^ 6) (root6 u * root6 u)]
    exact Nat.mul_le_mul_right (root6 u * root6 u) h36
  rw [div_eq_mul_inv, div_eq_mul_inv]
  have hcrR := ofNat_le_iff.mpr hcross
  rw [ofNat_mul (36 * (u0 / 16)) (root6 u * root6 u), ofNat_mul 5 (deltaA u * deltaA u)] at hcrR
  exact ptb_cross_div_le hΔsq_pos hr2_pos hcrR

private theorem sq_le_pow2_half_aux (m : Nat) (hm : 16 ≤ m) :
    (2 * m + 1) * (2 * m + 1) ≤ 2 ^ m := by
  obtain ⟨d, rfl⟩ : ∃ d, m = 16 + d := ⟨m - 16, by omega⟩
  clear hm
  induction d with
  | zero => decide
  | succ d ih =>
    have h1 : 16 + (d + 1) = (16 + d) + 1 := by omega
    rw [h1, Nat.pow_succ]
    have hsq : (2 * (16 + d + 1) + 1) * (2 * (16 + d + 1) + 1) ≤
        2 * ((2 * (16 + d) + 1) * (2 * (16 + d) + 1)) := by
      let x := 16 + d
      have hx : 16 ≤ x := by dsimp only [x]; omega
      have hL : (2 * (x + 1) + 1) * (2 * (x + 1) + 1) = 4 * (x * x) + 12 * x + 9 := by grind
      have hR : 2 * ((2 * x + 1) * (2 * x + 1)) = 8 * (x * x) + 8 * x + 2 := by grind
      have hxx : 16 * x ≤ x * x := Nat.mul_le_mul_right x hx
      rw [hL, hR]; omega
    omega

private theorem sq_le_pow2_half {u : Nat} (hu : 32 ≤ u) : u * u ≤ 2 ^ (u / 2) := by
  have h1 : u ≤ 2 * (u / 2) + 1 := by omega
  exact Nat.le_trans (Nat.mul_le_mul h1 h1) (sq_le_pow2_half_aux (u / 2) (by omega))

private theorem sumRangeR_inv_pow2_exact (q0 M : Nat) :
    sumRangeR M (fun d => inv (ofNat (2 ^ (q0 + d)))) =
      2 * inv (ofNat (2 ^ q0)) - 2 * inv (ofNat (2 ^ (q0 + M))) := by
  induction M with
  | zero =>
    rw [sumRangeR_zero, Nat.add_zero, sub_self]
  | succ M ih =>
    rw [sumRangeR_succ, ih]
    have hpow : ofNat (2 ^ (q0 + (M + 1))) = ofNat (2 ^ (q0 + M)) * 2 := by
      rw [show q0 + (M + 1) = (q0 + M) + 1 by omega, Nat.pow_succ, ofNat_mul]; rfl
    have hinv : 2 * inv (ofNat (2 ^ (q0 + (M + 1)))) = inv (ofNat (2 ^ (q0 + M))) := by
      rw [hpow, inv_mul_rev]
      have h2c := mul_inv_cancel (by grind : (2 : EReal) ≠ 0)
      rw [← mul_assoc, h2c, one_mul]
    rw [hinv]; grind

private theorem sumRangeR_inv_pow2_le (q0 M : Nat) :
    sumRangeR M (fun d => inv (ofNat (2 ^ (q0 + d)))) ≤ 2 * inv (ofNat (2 ^ q0)) := by
  rw [sumRangeR_inv_pow2_exact]
  have hnn : 0 ≤ 2 * inv (ofNat (2 ^ (q0 + M))) :=
    mul_nonneg (by grind) (le_of_lt (inv_pos (ofNat_pos (pow2_pos_ptb _))))
  grind

private theorem sumRangeR_inv_pow2_div6_le (q0 D : Nat) :
    sumRangeR D (fun d => inv (ofNat (2 ^ ((6 * q0 + d) / 6)))) ≤
      12 * inv (ofNat (2 ^ q0)) := by
  let M := D / 6 + 1
  have hle : D ≤ M * 6 := by dsimp only [M]; omega
  have h1 : sumRangeR D (fun d => inv (ofNat (2 ^ ((6 * q0 + d) / 6)))) ≤
      sumRangeR (M * 6) (fun d => inv (ofNat (2 ^ ((6 * q0 + d) / 6)))) := by
    have hsp : M * 6 = D + (M * 6 - D) := by omega
    rw [hsp, sumRangeR_append]
    have hnn : 0 ≤ sumRangeR (M * 6 - D) (fun j => inv (ofNat (2 ^ ((6 * q0 + (D + j)) / 6)))) :=
      sumRangeR_nonneg fun _ _ => le_of_lt (inv_pos (ofNat_pos (pow2_pos_ptb _)))
    grind
  have h2 : sumRangeR (M * 6) (fun d => inv (ofNat (2 ^ ((6 * q0 + d) / 6)))) =
      6 * sumRangeR M (fun q => inv (ofNat (2 ^ (q0 + q)))) := by
    rw [sumRangeR_div_mod M 6]
    have hblk : ∀ q, sumRangeR 6 (fun r => inv (ofNat (2 ^ ((6 * q0 + (q * 6 + r)) / 6)))) =
        6 * inv (ofNat (2 ^ (q0 + q))) := fun q => by
      have hcongr : sumRangeR 6 (fun r => inv (ofNat (2 ^ ((6 * q0 + (q * 6 + r)) / 6)))) =
          sumRangeR 6 (fun _ => inv (ofNat (2 ^ (q0 + q)))) :=
        sumRangeR_congr fun r hr => by
          congr 1; congr 1; congr 1; omega
      rw [hcongr, sumRangeR_const]; rfl
    rw [sumRangeR_congr (fun q _ => hblk q), sumRangeR_mul_left]
  have h3 := mul_le_mul_of_nonneg_left (sumRangeR_inv_pow2_le q0 M) (by grind : (0 : EReal) ≤ 6)
  have h12 : (6 : EReal) * (2 * inv (ofNat (2 ^ q0))) = 12 * inv (ofNat (2 ^ q0)) := by
    rw [← mul_assoc]; congr 1; grind
  rw [h12] at h3
  exact le_trans h1 (h2 ▸ h3)

/-- **Unified `K = u / 40` Pushforward with Clean `8 / 2^(⌊log₂ u⌋ / 6)` Algebraic Error**:
    Works for ANY modulus `n ≤ u / 16` (covering BOTH the inductive step `n = nMod u`
    AND the unweighted lift `n = 0`!). -/
private theorem syr_step_algebra_le {B n u w : Nat}
    (hu : U_MIN ≤ u) (hn : n ≤ u / 16) (hw_lo : wMin u ≤ w) :
    rho B n u w ≤
      rho B (n + kStep u) (u - sDrop (kStep u) - deltaA u - 1) (w + 2 * deltaA u + 2) +
      ofNat 8 * inv (ofNat (2 ^ (log2Nat u / 6))) := by
  have hr_ge : 2048 ≤ root6 u := root6_ge_of_pow6_le hu
  have ⟨hr_lo, hr_hi⟩ := root6_spec u
  have hu_lt2r : u < 2 * (root6 u) ^ 6 :=
    Nat.lt_of_lt_of_le hr_hi (pow6_succ_le_two_mul (by omega))
  have hr2_ge : 2048 * 2048 ≤ root6 u * root6 u := Nat.mul_le_mul hr_ge hr_ge
  have hΔ_small : 4000000 * deltaA u ≤ u := by
    have h1 : 4000000 ≤ root6 u * root6 u := by omega
    have h2 : 4000000 * (root6 u) ^ 4 ≤ (root6 u * root6 u) * (root6 u) ^ 4 :=
      Nat.mul_le_mul_right ((root6 u) ^ 4) h1
    have h3 : (root6 u * root6 u) * (root6 u) ^ 4 = (root6 u) ^ 6 := by
      rw [Nat.pow_succ (root6 u) 5, Nat.pow_succ (root6 u) 4]; grind
    dsimp only [deltaA]; omega
  have hΔ4 : 4 ≤ deltaA u := by
    have h4 : 2 ^ 4 ≤ (root6 u) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    dsimp only [deltaA]; omega
  have hu_big : 1000000 ≤ u := Nat.le_trans (by decide : 1000000 ≤ 2048 ^ 6) hu
  have hw1 : 1 ≤ w := by
    have : 1 ≤ wMin u := Nat.pow_pos (by omega)
    omega
  have hK_le : 40 * kStep u ≤ u := Nat.mul_div_le u 40
  have hK_ge : u ≤ 40 * kStep u + 39 := by dsimp only [kStep]; omega
  have hn_le : 16 * n ≤ u := by have := Nat.mul_div_le u 16; omega
  have hΔK : deltaA u < 2 * kStep u := by clear hu hr_ge hr_lo hr_hi hu_lt2r hr2_ge hΔ4 hw_lo; omega
  have hA_half : 2 * kStep u + deltaA u ≤ u / 2 := by clear hu hr_ge hr_lo hr_hi hu_lt2r hr2_ge hΔ4 hw_lo; omega
  have hs_le : 2 * sDrop (kStep u) ≤ kStep u + 1 := by
    have h1 := sDrop_le (kStep u)
    have h2 := Nat.mul_div_le (kStep u + 1) 2
    omega
  have hdrop : sDrop (kStep u) + deltaA u + 2 ≤ u := by
    clear hu hr_ge hr_lo hr_hi hu_lt2r hr2_ge hΔ4 hw_lo hA_half; omega
  have hper : 2 ^ (2 * kStep u + deltaA u) * 3 ^ n ≤ 2 ^ u := by
    have h3 : 3 ^ n ≤ 2 ^ (2 * n) := pow3_le_pow2_double n
    have hexp : (2 * kStep u + deltaA u) + 2 * n ≤ u := by
      clear hu hr_ge hr_lo hr_hi hu_lt2r hr2_ge hΔ4 hw_lo hA_half hdrop hs_le; omega
    calc 2 ^ (2 * kStep u + deltaA u) * 3 ^ n
        ≤ 2 ^ (2 * kStep u + deltaA u) * 2 ^ (2 * n) := Nat.mul_le_mul_left _ h3
      _ = 2 ^ ((2 * kStep u + deltaA u) + 2 * n) := (Nat.pow_add _ _ _).symm
      _ ≤ 2 ^ u := Nat.pow_le_pow_right (by decide : 0 < 2) hexp
  have hu2_sq : u * u ≤ 2 ^ (u / 2) := sq_le_pow2_half (by omega)
  have hY_ok : 2 * kStep u ≤ 2 ^ (u / 2) := by
    have : 2 * kStep u ≤ u * u := by
      have : u ≤ u * u := Nat.le_mul_self u; omega
    omega
  have h3tgt : 3 ^ (n + kStep u) ≤ 2 ^ (u - sDrop (kStep u) - deltaA u - 1) := by
    have h3 := pow3_le_pow2_double (n + kStep u)
    have hexp : 2 * (n + kStep u) ≤ u - sDrop (kStep u) - deltaA u - 1 := by
      clear hu hr_ge hr_lo hr_hi hu_lt2r hr2_ge hΔ4 hw_lo hA_half hper hu2_sq hY_ok; omega
    exact Nat.le_trans h3 (Nat.pow_le_pow_right (by decide : 0 < 2) hexp)
  have hpush := syr_window_push_le (B := B) (n := n) (u := u) (w := w) (K := kStep u) (Δ := deltaA u)
    hw1 hΔ4 hΔK hper hA_half hdrop hY_ok h3tgt
  -- Bound each of the 4 error terms by multiples of `inv (ofNat (root6 u))`!
  have hr_pos : (0 : EReal) < ofNat (root6 u) := ofNat_pos (by omega)
  have hΔsq_pos : (0 : EReal) < ofNat (deltaA u * deltaA u) := ofNat_pos (Nat.mul_pos (by omega) (by omega))
  have hY_pos : (0 : EReal) < ofNat (2 ^ (u / 2)) := ofNat_pos (pow2_pos_ptb _)
  have hw_pos : (0 : EReal) < ofNat w := ofNat_pos (by omega)
  have hr_le_u : root6 u ≤ u := by
    have : root6 u ≤ (root6 u) ^ 6 := by
      have := Nat.pow_le_pow_right (by omega : 0 < root6 u) (by decide : 1 ≤ 6); simpa using this
    omega
  -- Term 1: `36 * kStep u / Δ^2 ≤ 1 / root6 u`
  have hT1 : ofNat (36 * kStep u) / ofNat (deltaA u * deltaA u) ≤ inv (ofNat (root6 u)) := by
    have hnat : 36 * kStep u * root6 u ≤ 1 * (deltaA u * deltaA u) := by
      have h1 : 36 * kStep u ≤ 2 * (root6 u) ^ 6 := by omega
      have h2 : 36 * kStep u * root6 u ≤ 2 * (root6 u) ^ 6 * root6 u := Nat.mul_le_mul_right _ h1
      have h3 : 2 * (root6 u) ^ 6 * root6 u ≤ root6 u * (root6 u) ^ 6 * root6 u :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
      have hΔ2 : deltaA u * deltaA u = root6 u * (root6 u) ^ 6 * root6 u := by
        dsimp only [deltaA]
        rw [← Nat.pow_add (root6 u) 4 4,
            show 4 + 4 = 1 + 6 + 1 by decide, Nat.pow_add, Nat.pow_add, Nat.pow_one]
      omega
    rw [div_eq_mul_inv]
    have hcr := ofNat_le_iff.mpr hnat
    rw [ofNat_mul (36 * kStep u) (root6 u), ofNat_mul 1 (deltaA u * deltaA u)] at hcr
    have hle := ptb_cross_div_le hΔsq_pos hr_pos hcr
    rwa [ofNat_one, one_mul] at hle
  -- Term 2: `4 * kStep u / 2^(u/2) ≤ 1 / root6 u`
  have hT2 : ofNat (4 * kStep u) * inv (ofNat (2 ^ (u / 2))) ≤ inv (ofNat (root6 u)) := by
    have hnat : 4 * kStep u * root6 u ≤ 1 * 2 ^ (u / 2) := by
      have h1 : 4 * kStep u ≤ u := by omega
      have h2 : 4 * kStep u * root6 u ≤ u * u := Nat.mul_le_mul h1 hr_le_u
      omega
    have hcr := ofNat_le_iff.mpr hnat
    rw [ofNat_mul (4 * kStep u) (root6 u), ofNat_mul 1 (2 ^ (u / 2))] at hcr
    have hle := ptb_cross_div_le hY_pos hr_pos hcr
    rwa [ofNat_one, one_mul] at hle
  -- Term 3: `(4 * Δ + 4) / w ≤ 5 / root6 u`
  have hT3 : ofNat (4 * deltaA u + 4) * inv (ofNat w) ≤ ofNat 5 * inv (ofNat (root6 u)) := by
    have hnat : (4 * deltaA u + 4) * root6 u ≤ 5 * w := by
      have h1 : 4 * deltaA u + 4 ≤ 5 * (root6 u) ^ 4 := by dsimp only [deltaA] at hΔ4 ⊢; omega
      have h2 : (4 * deltaA u + 4) * root6 u ≤ 5 * (root6 u) ^ 4 * root6 u := Nat.mul_le_mul_right _ h1
      have h3 : 5 * (root6 u) ^ 4 * root6 u = 5 * wMin u := by
        dsimp only [wMin]; rw [Nat.mul_assoc, ← Nat.pow_succ (root6 u) 4]
      omega
    have hcr := ofNat_le_iff.mpr hnat
    rw [ofNat_mul (4 * deltaA u + 4) (root6 u), ofNat_mul 5 w] at hcr
    exact ptb_cross_div_le hw_pos hr_pos hcr
  -- Term 4: `4 * kStep u * (2 * Δ + 2) / (2^(u/2) * w) ≤ 1 / root6 u`
  have hT4 : ofNat (4 * kStep u * (2 * deltaA u + 2)) * inv (ofNat (2 ^ (u / 2))) * inv (ofNat w) ≤
      inv (ofNat (root6 u)) := by
    have hdw_le : 2 * deltaA u + 2 ≤ w := by
      have h1 : 2 * deltaA u + 2 ≤ 3 * (root6 u) ^ 4 := by dsimp only [deltaA] at hΔ4 ⊢; omega
      have h2 : 3 * (root6 u) ^ 4 ≤ root6 u * (root6 u) ^ 4 := Nat.mul_le_mul_right _ (by omega)
      have h3 : root6 u * (root6 u) ^ 4 = wMin u := by
        dsimp only [wMin]; rw [Nat.pow_succ (root6 u) 4, Nat.mul_comm]
      omega
    have hdw_inv : ofNat (2 * deltaA u + 2) * inv (ofNat w) ≤ 1 := by
      have h1 := mul_le_mul_of_nonneg_right (ofNat_le_iff.mpr hdw_le) (le_of_lt (inv_pos hw_pos))
      rwa [mul_inv_cancel (ne_of_lt hw_pos).symm] at h1
    have hprod_eq : ofNat (4 * kStep u * (2 * deltaA u + 2)) * inv (ofNat (2 ^ (u / 2))) * inv (ofNat w) =
        (ofNat (4 * kStep u) * inv (ofNat (2 ^ (u / 2)))) * (ofNat (2 * deltaA u + 2) * inv (ofNat w)) := by
      rw [ofNat_mul (4 * kStep u) (2 * deltaA u + 2)]
      rw [mul_assoc (ofNat (4 * kStep u)) (ofNat (2 * deltaA u + 2)),
          mul_comm (ofNat (2 * deltaA u + 2)) (inv (ofNat (2 ^ (u / 2)))),
          ← mul_assoc (ofNat (4 * kStep u)), mul_assoc (ofNat (4 * kStep u) * inv (ofNat (2 ^ (u / 2))))]
    rw [hprod_eq]
    have h1 := mul_le_mul_of_nonneg_left hdw_inv (mul_nonneg (ofNat_nonneg (4 * kStep u)) (le_of_lt (inv_pos hY_pos)))
    rw [mul_one] at h1
    exact le_trans h1 hT2
  -- Combine T1 + T2 + T3 + T4 ≤ 8 / root6 u ≤ 8 / 2^(log2Nat u / 6)
  have hsum8 :
      ofNat (36 * kStep u) / ofNat (deltaA u * deltaA u) +
      ofNat (4 * kStep u) * inv (ofNat (2 ^ (u / 2))) +
      ofNat (4 * deltaA u + 4) * inv (ofNat w) +
      ofNat (4 * kStep u * (2 * deltaA u + 2)) * inv (ofNat (2 ^ (u / 2))) * inv (ofNat w) ≤
      ofNat 8 * inv (ofNat (root6 u)) := by
    have h4 := add_le_add (add_le_add (add_le_add hT1 hT2) hT3) hT4
    have h8eq : inv (ofNat (root6 u)) + inv (ofNat (root6 u)) +
        ofNat 5 * inv (ofNat (root6 u)) + inv (ofNat (root6 u)) =
        ofNat 8 * inv (ofNat (root6 u)) := by
      have h5 : ofNat 5 = (5 : EReal) := rfl
      have h8 : ofNat 8 = (8 : EReal) := rfl
      rw [h5, h8]
      clear hpush hT1 hT2 hT3 hT4 h4 hu hr_ge hr_lo hr_hi hu_lt2r hr2_ge hΔ_small hΔ4 hu_big hw1 hK_le hK_ge hn_le hΔK hA_half hs_le hdrop hper hu2_sq hY_ok h3tgt hr_pos hΔsq_pos hY_pos hw_pos hr_le_u
      grind
    rwa [h8eq] at h4
  have hlog_le : 2 ^ (log2Nat u / 6) ≤ root6 u :=
    Nat.le_trans (root6_pow2_ge (log2Nat u)) (root6_mono (log2Nat_spec u (by omega)).1)
  have hinv_le : inv (ofNat (root6 u)) ≤ inv (ofNat (2 ^ (log2Nat u / 6))) :=
    inv_le_inv (ofNat_pos (pow2_pos_ptb _)) (ofNat_le_iff.mpr hlog_le)
  have hfinal_err : ofNat 8 * inv (ofNat (root6 u)) ≤ ofNat 8 * inv (ofNat (2 ^ (log2Nat u / 6))) :=
    mul_le_mul_of_nonneg_left hinv_le (ofNat_nonneg 8)
  have hpush_re : rho B n u w ≤
      rho B (n + kStep u) (u - sDrop (kStep u) - deltaA u - 1) (w + 2 * deltaA u + 2) +
      (ofNat (36 * kStep u) / ofNat (deltaA u * deltaA u) +
       ofNat (4 * kStep u) * inv (ofNat (2 ^ (u / 2))) +
       ofNat (4 * deltaA u + 4) * inv (ofNat w) +
       ofNat (4 * kStep u * (2 * deltaA u + 2)) * inv (ofNat (2 ^ (u / 2))) * inv (ofNat w)) := by
    dsimp only at hpush
    rw [add_assoc, add_assoc, add_assoc] at hpush
    rw [← add_assoc (ofNat (36 * kStep u) / ofNat (deltaA u * deltaA u)),
        ← add_assoc (ofNat (36 * kStep u) / ofNat (deltaA u * deltaA u) + _)] at hpush
    exact hpush
  exact le_trans hpush_re (add_le_add (le_refl _) (le_trans hsum8 hfinal_err))

/-- **Target-Window Admissible Split (`window_split_bound`)**:
    After pushing `(u, w)` by `kStep u = u / 40`, the widened target window `(u', w')` is either
    already admissible (`w' ≤ u' / 256`) or splits cleanly into two admissible halves `(u', w1)`
    and `(u' + w1, w2)`, each satisfying `u0 ≤ ui ≤ 255 * u / 256`, `789 * u / 800 ≤ ui`,
    and `wMin ui ≤ wi ≤ ui / 256`! -/
private theorem window_split_bound {B n' u0 u w : Nat} (M : EReal)
    (hu0 : U_MIN ≤ u0) (hgt : u0 + u0 / 50 < u) (hw_lo : wMin u ≤ w) (hw_hi : w ≤ u / 256)
    (hsub : ∀ ui wi, u0 ≤ ui → ui ≤ 255 * u / 256 → 789 * u / 800 ≤ ui →
      wMin ui ≤ wi → wi ≤ ui / 256 → rho B n' ui wi ≤ M) :
    rho B n' (u - sDrop (kStep u) - deltaA u - 1) (w + 2 * deltaA u + 2) ≤ M := by
  let u' := u - sDrop (kStep u) - deltaA u - 1
  let w' := w + 2 * deltaA u + 2
  have hu_ge : U_MIN ≤ u := Nat.le_trans hu0 (by omega)
  have hu_big : 1000000 ≤ u := Nat.le_trans (by decide : 1000000 ≤ 2048 ^ 6) hu_ge
  have hr_ge : 2048 ≤ root6 u := root6_ge_of_pow6_le hu_ge
  have ⟨hr_lo, hr_hi⟩ := root6_spec u
  have hr2_ge : 2048 * 2048 ≤ root6 u * root6 u := Nat.mul_le_mul hr_ge hr_ge
  have hΔ_small : 4000000 * deltaA u ≤ u := by
    have h1 : 4000000 ≤ root6 u * root6 u := by omega
    have h2 : 4000000 * (root6 u) ^ 4 ≤ (root6 u * root6 u) * (root6 u) ^ 4 :=
      Nat.mul_le_mul_right ((root6 u) ^ 4) h1
    have h3 : (root6 u * root6 u) * (root6 u) ^ 4 = (root6 u) ^ 6 := by
      rw [Nat.pow_succ (root6 u) 5, Nat.pow_succ (root6 u) 4]; grind
    dsimp only [deltaA]; omega
  have hwMin_small : 2048 * wMin u ≤ u := by
    have h1 : 2048 * (root6 u) ^ 5 ≤ root6 u * (root6 u) ^ 5 := Nat.mul_le_mul_right _ hr_ge
    have h2 : root6 u * (root6 u) ^ 5 = (root6 u) ^ 6 := by rw [Nat.pow_succ (root6 u) 5, Nat.mul_comm]
    dsimp only [wMin]; omega
  have hu_gt51 : 51 * u0 ≤ 50 * u := by
    have h50 : u0 ≤ 50 * (u0 / 50) + 49 := by omega
    clear hu0 hu_ge hr_ge hr_lo hr_hi hr2_ge hΔ_small hwMin_small hw_lo hw_hi
    omega
  have hw_le256 : 256 * w ≤ u := by have := Nat.mul_div_le u 256; omega
  have hK_le : 40 * kStep u ≤ u := Nat.mul_div_le u 40
  have hK_ge : u ≤ 40 * kStep u + 39 := by dsimp only [kStep]; omega
  have hs_lo_mul : u ≤ 100 * sDrop (kStep u) + 240 := by
    have hs1 := sDrop_ge (kStep u)
    have h5 : kStep u ≤ 5 * (kStep u / 5) + 4 := by omega
    clear hu0 hgt hu_ge hr_ge hr_lo hr_hi hr2_ge hΔ_small hwMin_small hu_gt51 hw_lo hw_hi hw_le256 hK_le
    omega
  have hs_hi_mul : 2 * sDrop (kStep u) ≤ kStep u + 1 := by
    have hs2 := sDrop_le (kStep u)
    have h2 := Nat.mul_div_le (kStep u + 1) 2
    omega
  have hu'_ge789 : 789 * u / 800 ≤ u' := by
    have h800 : 800 * (789 * u / 800) ≤ 789 * u := Nat.mul_div_le (789 * u) 800
    dsimp only [u']
    clear hu0 hgt hu_ge hr_ge hr_lo hr_hi hr2_ge hwMin_small hu_gt51 hw_lo hw_hi hw_le256 hs_lo_mul
    omega
  have hu'_ge_u0 : u0 ≤ u' := by
    dsimp only [u']
    clear hu0 hgt hu_ge hr_ge hr_lo hr_hi hr2_ge hwMin_small hw_lo hw_hi hw_le256 hs_lo_mul hu'_ge789
    omega
  have hu'_le255 : u' ≤ 255 * u / 256 := by
    have h256 : 255 * u ≤ 256 * (255 * u / 256) + 255 := by omega
    dsimp only [u']
    clear hu0 hgt hu_ge hr_ge hr_lo hr_hi hr2_ge hwMin_small hu_gt51 hw_lo hw_hi hw_le256 hs_hi_mul hu'_ge789 hu'_ge_u0
    omega
  have hu'_le_u : u' ≤ u := by dsimp only [u']; omega
  by_cases hfit : w' ≤ u' / 256
  · have hwMin_le : wMin u' ≤ w' := by
      have := Nat.pow_le_pow_left (root6_mono hu'_le_u) 5
      dsimp only [wMin, w'] at this hw_lo ⊢; omega
    exact hsub u' w' hu'_ge_u0 hu'_le255 hu'_ge789 hwMin_le hfit
  · -- Split `(u', w')` into two halves `(u', w1)` and `(u' + w1, w2)`!
    let w1 := w' / 2
    let w2 := w' - w1
    have hw_sum : w1 + w2 = w' := by dsimp only [w1, w2]; omega
    have hw'_gt : u' < 256 * w' := by
      have : u' ≤ 256 * (u' / 256) + 255 := by omega
      omega
    have hw'_le : 255 * w' ≤ u := by
      dsimp only [w']
      clear hu0 hgt hu_ge hr_ge hr_lo hr_hi hr2_ge hwMin_small hu_gt51 hw_lo hw_hi hK_le hK_ge hs_lo_mul hs_hi_mul hu'_ge789 hu'_ge_u0 hu'_le255 hfit hw'_gt
      omega
    have hw1_ge : wMin u ≤ w1 := by
      have h789 : 789 * u ≤ 800 * u' + 799 := by
        have := Nat.mul_div_le (789 * u) 800
        have : 789 * u ≤ 800 * (789 * u / 800) + 799 := by omega
        omega
      dsimp only [w1]
      clear hu0 hgt hu_ge hr_ge hr_lo hr_hi hr2_ge hΔ_small hu_gt51 hw_lo hw_hi hw_le256 hK_le hK_ge hs_lo_mul hs_hi_mul hu'_ge789 hu'_ge_u0 hu'_le255 hu'_le_u hfit hw'_le
      omega
    have hw1_pos : 1 ≤ w1 := by
      have : 1 ≤ wMin u := Nat.pow_pos (by omega)
      omega
    have hw2_ge : wMin u ≤ w2 := by dsimp only [w1, w2]; omega
    have hw2_pos : 1 ≤ w2 := by
      have : 1 ≤ wMin u := Nat.pow_pos (by omega)
      omega
    have hu2_le255 : u' + w1 ≤ 255 * u / 256 := by
      have h256 : 255 * u ≤ 256 * (255 * u / 256) + 255 := by omega
      have h2w1 : 2 * w1 ≤ w' := Nat.mul_div_le w' 2
      dsimp only [u']
      clear hu0 hgt hu_ge hr_ge hr_lo hr_hi hr2_ge hwMin_small hu_gt51 hw_lo hw_hi hw_le256 hs_hi_mul hu'_ge789 hu'_ge_u0 hu'_le255 hu'_le_u hfit hw'_gt hw1_ge hw1_pos hw2_ge hw2_pos
      omega
    have hu2_le_u : u' + w1 ≤ u := by
      have : 255 * u / 256 ≤ u := by omega
      omega
    have hw2_le_u'256 : w2 ≤ u' / 256 := by
      have h789 : 789 * u ≤ 800 * u' + 799 := by
        have : 789 * u ≤ 800 * (789 * u / 800) + 799 := by omega
        omega
      have h256' : u' ≤ 256 * (u' / 256) + 255 := by omega
      have h2w2 : 2 * w2 ≤ w' + 1 := by dsimp only [w1, w2]; omega
      clear hu0 hgt hu_ge hr_ge hr_lo hr_hi hr2_ge hΔ_small hwMin_small hu_gt51 hw_lo hw_hi hw_le256 hK_le hK_ge hs_lo_mul hs_hi_mul hu'_ge789 hu'_ge_u0 hu'_le255 hu'_le_u hfit hw'_gt hw1_ge hw1_pos hw2_ge hw2_pos hu2_le255 hu2_le_u
      omega
    have hw1_le_u'256 : w1 ≤ u' / 256 := by dsimp only [w1, w2] at *; omega
    have hw2_le_u2 : w2 ≤ (u' + w1) / 256 := Nat.le_trans hw2_le_u'256 (Nat.div_le_div_right (by omega))
    have hwMin1 : wMin u' ≤ w1 := Nat.le_trans (Nat.pow_le_pow_left (root6_mono hu'_le_u) 5) hw1_ge
    have hwMin2 : wMin (u' + w1) ≤ w2 := Nat.le_trans (Nat.pow_le_pow_left (root6_mono hu2_le_u) 5) hw2_ge
    change rho B n' u' w' ≤ M
    rw [← hw_sum]
    exact rho_split_le B n' u' w1 w2 hw1_pos hw2_pos M
      (hsub u' w1 hu'_ge_u0 hu'_le255 hu'_ge789 hwMin1 hw1_le_u'256)
      (hsub (u' + w1) w2 (by omega) hu2_le255 (by omega) hwMin2 hw2_le_u2)

/-- Three consecutive dyadic TV increments around scale `2^j` (`2^(j-5) .. 2^(j-2)`). -/
private noncomputable def tvBlock (j : Nat) : EReal :=
  syrTV (2 ^ (j - 5)) (2 ^ (j - 4)) +
  syrTV (2 ^ (j - 4)) (2 ^ (j - 3)) +
  syrTV (2 ^ (j - 3)) (2 ^ (j - 2))

private theorem tvBlock_nonneg (j : Nat) : 0 ≤ tvBlock j :=
  ptb_add_nonneg (ptb_add_nonneg (syrTV_nonneg _ _) (syrTV_nonneg _ _)) (syrTV_nonneg _ _)

/-- Per-step additive cost at dyadic scale `j = ⌊log₂ u⌋`. -/
private noncomputable def stepCost (j : Nat) : EReal :=
  4 * tvBlock j + ofNat 8 * inv (ofNat (2 ^ (j / 6)))

private theorem stepCost_nonneg (j : Nat) : 0 ≤ stepCost j :=
  ptb_add_nonneg (mul_nonneg (by grind) (tvBlock_nonneg j))
    (mul_nonneg (ofNat_nonneg 8) (le_of_lt (inv_pos (ofNat_pos (pow2_pos_ptb _)))))

/-- Number of remaining `2^(j-8)` arithmetic sub-steps inside dyadic block `[2^j, 2^(j+1))` (in `[1, 256]`). -/
private def stepsInBlock (u : Nat) : Nat :=
  let j := log2Nat u
  (u - 2 ^ j) / 2 ^ (j - 8) + 1

private theorem stepsInBlock_bounds {u : Nat} (hu : 2 ^ 8 ≤ u) :
    1 ≤ stepsInBlock u ∧ stepsInBlock u ≤ 256 := by
  have hj8 : 8 ≤ log2Nat u := by
    have := log2Nat_mono (pow2_pos_ptb 8) hu; rwa [log2Nat_pow2] at this
  have ⟨hlo, hhi⟩ := log2Nat_spec u (by omega)
  have hpow : 2 ^ log2Nat u = 256 * 2 ^ (log2Nat u - 8) := by
    have : 256 = 2 ^ 8 := by decide
    rw [this, ← Nat.pow_add]; congr 1; omega
  have hsub_lt : u - 2 ^ log2Nat u < 256 * 2 ^ (log2Nat u - 8) := by
    rw [Nat.pow_succ] at hhi; omega
  have hdiv_lt : (u - 2 ^ log2Nat u) / 2 ^ (log2Nat u - 8) < 256 :=
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hsub_lt)
  change 1 ≤ (u - 2 ^ log2Nat u) / 2 ^ (log2Nat u - 8) + 1 ∧
      (u - 2 ^ log2Nat u) / 2 ^ (log2Nat u - 8) + 1 ≤ 256
  exact ⟨Nat.succ_le_succ (Nat.zero_le _), hdiv_lt⟩

/-- Piecewise-linear dyadic cascade potential `Φ(u)` (zero exponential inequalities needed!). -/
private noncomputable def tierPot (j0 : Nat) (baseErr : EReal) (u : Nat) : EReal :=
  let j := log2Nat u
  baseErr +
  sumRangeR (j - j0) (fun d => ofNat 256 * stepCost (j0 + d)) +
  ofNat (stepsInBlock u) * stepCost j

private theorem tierPot_ge_base (j0 : Nat) (baseErr : EReal) (u : Nat) :
    baseErr ≤ tierPot j0 baseErr u := by
  unfold tierPot
  have h1 : 0 ≤ sumRangeR (log2Nat u - j0) (fun d => ofNat 256 * stepCost (j0 + d)) :=
    sumRangeR_nonneg fun d _ => mul_nonneg (ofNat_nonneg 256) (stepCost_nonneg _)
  have h2 : 0 ≤ ofNat (stepsInBlock u) * stepCost (log2Nat u) :=
    mul_nonneg (ofNat_nonneg _) (stepCost_nonneg _)
  grind

/-- Exact potential drop: whenever `2^j0 ≤ ui ≤ 255 * u / 256` (`j0 ≥ 8`),
    `tierPot j0 baseErr ui + stepCost (log2Nat u) ≤ tierPot j0 baseErr u`! -/
private theorem tierPot_step_le {j0 u ui : Nat} {baseErr : EReal}
    (hj0 : 8 ≤ j0) (hui_lo : 2 ^ j0 ≤ ui) (hui_hi : ui ≤ 255 * u / 256) :
    tierPot j0 baseErr ui + stepCost (log2Nat u) ≤ tierPot j0 baseErr u := by
  have h2j0_pos : 1 ≤ 2 ^ j0 := pow2_pos_ptb j0
  have hu_ge_ui : ui ≤ u := Nat.le_trans hui_hi (by omega)
  have hj_lo : j0 ≤ log2Nat ui := by
    have := log2Nat_mono h2j0_pos hui_lo; rwa [log2Nat_pow2] at this
  have hji_le : log2Nat ui ≤ log2Nat u := log2Nat_mono (by omega) hu_ge_ui
  let j := log2Nat u
  let ji := log2Nat ui
  by_cases hsame : ji = j
  · -- Same dyadic block `j`: `u - ui ≥ 2^(j - 8)`, so `stepsInBlock ui + 1 ≤ stepsInBlock u`!
    have ⟨hlo_u, _⟩ := log2Nat_spec u (by omega)
    have ⟨hlo_i, _⟩ := log2Nat_spec ui (by omega)
    have hpow : 2 ^ j = 256 * 2 ^ (j - 8) := by
      have : 256 = 2 ^ 8 := by decide
      rw [this, ← Nat.pow_add]; congr 1; omega
    have h256i : 256 * ui ≤ 255 * u := by
      have := Nat.mul_div_le (255 * u) 256; omega
    have hgap : 2 ^ (j - 8) ≤ u - ui := by
      change 2 ^ (log2Nat u - 8) ≤ u - ui
      dsimp only [j] at hpow; omega
    have hstep_drop : stepsInBlock ui + 1 ≤ stepsInBlock u := by
      dsimp only [stepsInBlock]
      have hjeq : log2Nat ui = log2Nat u := hsame
      rw [hjeq]
      have hadd : (ui - 2 ^ log2Nat u) + 2 ^ (log2Nat u - 8) ≤ u - 2 ^ log2Nat u := by
        rw [hjeq] at hlo_i
        dsimp only [j] at hgap
        omega
      have hdiv1 := Nat.div_le_div_right (c := 2 ^ (log2Nat u - 8)) hadd
      rw [Nat.add_div_right _ (pow2_pos_ptb _)] at hdiv1
      omega
    unfold tierPot
    have hjeq : log2Nat ui = log2Nat u := hsame
    rw [hjeq]
    have hleR : ofNat (stepsInBlock ui) * stepCost (log2Nat u) + stepCost (log2Nat u) ≤
        ofNat (stepsInBlock u) * stepCost (log2Nat u) := by
      have h1 : ofNat (stepsInBlock ui) * stepCost (log2Nat u) + stepCost (log2Nat u) =
          ofNat (stepsInBlock ui + 1) * stepCost (log2Nat u) := by
        rw [ofNat_add, ofNat_one, add_mul, one_mul]
      rw [h1]
      exact mul_le_mul_of_nonneg_right (ofNat_le_iff.mpr hstep_drop) (stepCost_nonneg _)
    rw [add_assoc]
    exact add_le_add (le_refl _) hleR
  · -- Strictly smaller dyadic block `ji < j`!
    have hlt : ji < j := by omega
    have hui_8 : 2 ^ 8 ≤ ui := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) hj0) hui_lo
    have hu_8 : 2 ^ 8 ≤ u := Nat.le_trans hui_8 hu_ge_ui
    have hsi_le := (stepsInBlock_bounds hui_8).2
    have hsu_ge := (stepsInBlock_bounds hu_8).1
    unfold tierPot
    have h1 : ofNat (stepsInBlock ui) * stepCost ji ≤ ofNat 256 * stepCost ji :=
      mul_le_mul_of_nonneg_right (ofNat_le_iff.mpr hsi_le) (stepCost_nonneg _)
    have h2 : sumRangeR (ji - j0) (fun d => ofNat 256 * stepCost (j0 + d)) +
        ofNat 256 * stepCost ji =
        sumRangeR (ji + 1 - j0) (fun d => ofNat 256 * stepCost (j0 + d)) := by
      have hidx : ji + 1 - j0 = (ji - j0) + 1 := by omega
      have hval : j0 + (ji - j0) = ji := by omega
      rw [hidx, sumRangeR_succ, hval]
    have h3 : sumRangeR (ji + 1 - j0) (fun d => ofNat 256 * stepCost (j0 + d)) ≤
        sumRangeR (j - j0) (fun d => ofNat 256 * stepCost (j0 + d)) := by
      have hsp : j - j0 = (ji + 1 - j0) + (j - (ji + 1)) := by omega
      rw [hsp, sumRangeR_append]
      have hnn : 0 ≤ sumRangeR (j - (ji + 1)) (fun d => ofNat 256 * stepCost (j0 + (ji + 1 - j0 + d))) :=
        sumRangeR_nonneg fun _ _ => mul_nonneg (ofNat_nonneg 256) (stepCost_nonneg _)
      grind
    have h4 : stepCost j ≤ ofNat (stepsInBlock u) * stepCost j := by
      have hm := mul_le_mul_of_nonneg_right (ofNat_le_iff.mpr hsu_ge) (stepCost_nonneg j)
      rwa [ofNat_one, one_mul] at hm
    have hpart1 : baseErr + sumRangeR (ji - j0) (fun d => ofNat 256 * stepCost (j0 + d)) +
        ofNat (stepsInBlock ui) * stepCost ji ≤
        baseErr + sumRangeR (j - j0) (fun d => ofNat 256 * stepCost (j0 + d)) := by
      rw [add_assoc baseErr]
      refine add_le_add (le_refl baseErr) ?_
      have ha := add_le_add (le_refl (sumRangeR (ji - j0) (fun d => ofNat 256 * stepCost (j0 + d)))) h1
      rw [h2] at ha
      exact le_trans ha h3
    exact add_le_add hpart1 h4

/-- Global upper bound on `tierPot (6 * q0) baseErr u` in terms of the dyadic TV tail + `2^(-q0)`. -/
private theorem tierPot_le_global {q0 u : Nat} {baseErr : EReal}
    (hq0 : 11 ≤ q0) (hu : 2 ^ (6 * q0) ≤ u) :
    let j0 := 6 * q0
    let j := log2Nat u
    tierPot j0 baseErr u ≤
      baseErr +
      ofNat 3072 * sumRangeR (j - j0 + 3) (fun d => syrTV (2 ^ (j0 - 5 + d)) (2 ^ (j0 - 5 + d + 1))) +
      ofNat 24576 * inv (ofNat (2 ^ q0)) := by
  let j0 := 6 * q0
  let j := log2Nat u
  have hj_ge : j0 ≤ j := by
    have := log2Nat_mono (pow2_pos_ptb j0) hu; rwa [log2Nat_pow2] at this
  have hu8 : 2 ^ 8 ≤ u := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)) hu
  have hsu_le := (stepsInBlock_bounds hu8).2
  unfold tierPot
  have h1 : sumRangeR (j - j0) (fun d => ofNat 256 * stepCost (j0 + d)) +
      ofNat (stepsInBlock u) * stepCost j ≤
      ofNat 256 * sumRangeR (j - j0 + 1) (fun d => stepCost (j0 + d)) := by
    have ha := add_le_add (le_refl (sumRangeR (j - j0) (fun d => ofNat 256 * stepCost (j0 + d))))
      (mul_le_mul_of_nonneg_right (ofNat_le_iff.mpr hsu_le) (stepCost_nonneg j))
    rw [sumRangeR_succ, mul_add, ← sumRangeR_mul_left, show j0 + (j - j0) = j by omega]
    exact ha
  -- Split `sumRangeR D stepCost = 4 * sumRangeR D tvBlock + 8 * sumRangeR D (2^(-(j0+d)/6))`
  let D := j - j0 + 1
  have hsplit : sumRangeR D (fun d => stepCost (j0 + d)) =
      4 * sumRangeR D (fun d => tvBlock (j0 + d)) +
      ofNat 8 * sumRangeR D (fun d => inv (ofNat (2 ^ ((j0 + d) / 6)))) := by
    unfold stepCost
    rw [sumRangeR_add, sumRangeR_mul_left, sumRangeR_mul_left]
  -- Bound `sumRangeR D tvBlock ≤ 3 * sumRangeR (D + 2) (syrTV ...)`
  have htv_sum : sumRangeR D (fun d => tvBlock (j0 + d)) ≤
      3 * sumRangeR (D + 2) (fun d => syrTV (2 ^ (j0 - 5 + d)) (2 ^ (j0 - 5 + d + 1))) := by
    let f : Nat → EReal := fun k => syrTV (2 ^ (j0 - 5 + k)) (2 ^ (j0 - 5 + k + 1))
    have hf_nn : ∀ k, 0 ≤ f k := fun _ => syrTV_nonneg _ _
    have htv_eq : sumRangeR D (fun d => tvBlock (j0 + d)) =
        sumRangeR D (fun d => f d) + sumRangeR D (fun d => f (d + 1)) + sumRangeR D (fun d => f (d + 2)) := by
      rw [← sumRangeR_add, ← sumRangeR_add]
      apply sumRangeR_congr; intro d _
      unfold tvBlock; dsimp only [f]
      congr 1; congr 1
      · congr 1 <;> congr 1 <;> omega
      · congr 1 <;> congr 1 <;> omega
      · congr 1 <;> congr 1 <;> omega
    have hle0 : sumRangeR D f ≤ sumRangeR (D + 2) f := by
      conv => rhs; rw [sumRangeR_append]
      have hnn := sumRangeR_nonneg (n := 2) (f := fun i => f (D + i)) (fun _ _ => hf_nn _)
      have h := add_le_add (le_refl (sumRangeR D f)) hnn
      rwa [add_zero] at h
    have hle1 : sumRangeR D (fun d => f (d + 1)) ≤ sumRangeR (D + 2) f := by
      have h1 : sumRangeR (D + 1) f = f 0 + sumRangeR D (fun d => f (d + 1)) := by
        rw [show D + 1 = 1 + D by omega, sumRangeR_append, sumRangeR_succ, sumRangeR_zero, zero_add]
        congr 1; apply sumRangeR_congr; intro d _; congr 1; omega
      have h2 : sumRangeR (D + 1) f ≤ sumRangeR (D + 2) f := by
        rw [show D + 2 = (D + 1) + 1 by omega, sumRangeR_succ]
        have h := add_le_add (le_refl (sumRangeR (D + 1) f)) (hf_nn (D + 1))
        rwa [add_zero] at h
      have h0 : sumRangeR D (fun d => f (d + 1)) ≤ f 0 + sumRangeR D (fun d => f (d + 1)) := by
        have h := add_le_add (hf_nn 0) (le_refl (sumRangeR D (fun d => f (d + 1))))
        rwa [zero_add] at h
      exact le_trans (h1 ▸ h0) h2
    have hle2 : sumRangeR D (fun d => f (d + 2)) ≤ sumRangeR (D + 2) f := by
      have h1 : sumRangeR (D + 2) f = sumRangeR 2 f + sumRangeR D (fun d => f (d + 2)) := by
        rw [show D + 2 = 2 + D by omega, sumRangeR_append]
        congr 1; apply sumRangeR_congr; intro d _; congr 1; omega
      have h0 := sumRangeR_nonneg (n := 2) (f := f) (fun _ _ => hf_nn _)
      have h := add_le_add h0 (le_refl (sumRangeR D (fun d => f (d + 2))))
      rw [zero_add, ← h1] at h
      exact h
    rw [htv_eq]
    have h3s : 3 * sumRangeR (D + 2) f = sumRangeR (D + 2) f + sumRangeR (D + 2) f + sumRangeR (D + 2) f := by
      have h3 : (3 : EReal) = 1 + 1 + 1 := by grind
      rw [h3, add_mul, add_mul, one_mul]
    rw [h3s]; exact add_le_add (add_le_add hle0 hle1) hle2
  have hgeom : sumRangeR D (fun d => inv (ofNat (2 ^ ((j0 + d) / 6)))) ≤ 12 * inv (ofNat (2 ^ q0)) :=
    sumRangeR_inv_pow2_div6_le q0 D
  have htot : ofNat 256 * sumRangeR D (fun d => stepCost (j0 + d)) ≤
      ofNat 3072 * sumRangeR (D + 2) (fun d => syrTV (2 ^ (j0 - 5 + d)) (2 ^ (j0 - 5 + d + 1))) +
      ofNat 24576 * inv (ofNat (2 ^ q0)) := by
    rw [hsplit, mul_add]
    have hL : ofNat 256 * (4 * sumRangeR D (fun d => tvBlock (j0 + d))) ≤
        ofNat 3072 * sumRangeR (D + 2) (fun d => syrTV (2 ^ (j0 - 5 + d)) (2 ^ (j0 - 5 + d + 1))) := by
      have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htv_sum (by grind : (0 : EReal) ≤ 4)) (ofNat_nonneg 256)
      have h3072 : ofNat 256 * ((4 : EReal) * (3 * sumRangeR (D + 2) (fun d => syrTV (2 ^ (j0 - 5 + d)) (2 ^ (j0 - 5 + d + 1))))) =
          ofNat 3072 * sumRangeR (D + 2) (fun d => syrTV (2 ^ (j0 - 5 + d)) (2 ^ (j0 - 5 + d + 1))) := by
        have h256 : ofNat 256 = (256 : EReal) := rfl
        have h3072' : ofNat 3072 = (3072 : EReal) := rfl
        rw [h256, h3072', ← mul_assoc, ← mul_assoc]
        congr 1; grind
      rwa [h3072] at hm
    have hR : ofNat 256 * (ofNat 8 * sumRangeR D (fun d => inv (ofNat (2 ^ ((j0 + d) / 6))))) ≤
        ofNat 24576 * inv (ofNat (2 ^ q0)) := by
      have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgeom (ofNat_nonneg 8)) (ofNat_nonneg 256)
      have h24 : ofNat 256 * (ofNat 8 * (12 * inv (ofNat (2 ^ q0)))) = ofNat 24576 * inv (ofNat (2 ^ q0)) := by
        have h256 : ofNat 256 = (256 : EReal) := rfl
        have h8 : ofNat 8 = (8 : EReal) := rfl
        have h24' : ofNat 24576 = (24576 : EReal) := rfl
        rw [h256, h8, h24', ← mul_assoc, ← mul_assoc]
        congr 1; grind
      rwa [h24] at hm
    exact add_le_add hL hR
  have hD2 : D + 2 = j - j0 + 3 := rfl
  rw [hD2] at htot
  dsimp only
  change (baseErr + sumRangeR (j - j0) (fun d => ofNat 256 * stepCost (j0 + d))) +
      ofNat (stepsInBlock u) * stepCost j ≤
      (baseErr + ofNat 3072 * sumRangeR (j - j0 + 3) (fun d => syrTV (2 ^ (j0 - 5 + d)) (2 ^ (j0 - 5 + d + 1)))) +
      ofNat 24576 * inv (ofNat (2 ^ q0))
  rw [add_assoc baseErr, add_assoc baseErr]
  exact add_le_add (le_refl baseErr) (le_trans h1 htot)

/-- **Uniform Geometric-Window Cascade Theorem (`rho_uniform_bound`)**:
    Under `DyadicTvSummable`, for every `ε > 0` there exists `u0 ≥ U_MIN` such that
    `rho (2^u0) (nMod u) u w ≤ ε` uniformly for ALL `u ≥ u0` and ALL `wMin u ≤ w ≤ u / 256`! -/
theorem rho_uniform_bound (htv : DyadicTvSummable) :
    ∀ ε : EReal, 0 < ε → ∃ u0 : Nat, U_MIN ≤ u0 ∧
      ∀ u, u0 ≤ u → ∀ w, wMin u ≤ w → w ≤ u / 256 →
        rho (2 ^ u0) (nMod u) u w ≤ ε := by
  intro ε hε
  -- Choose `J_tv` so tail of dyadic TV sum is `< ε / 12288` (giving `3072 * tail < ε / 4`)
  have hε12k : 0 < ε / 12288 := div_pos hε (by grind)
  obtain ⟨J_tv, hJ_tv⟩ := htv (ε / 12288) hε12k
  -- Choose `q0 ≥ max 11 (J_tv / 6 + 2)` with `2^q0 > 100000 / ε`!
  obtain ⟨N0, hN0⟩ := exists_nat_gt (100000 / ε)
  let q0 := max (max 11 (J_tv / 6 + 2)) (N0 + 1)
  have hq0_11 : 11 ≤ q0 := Nat.le_trans (Nat.le_max_left 11 _) (Nat.le_max_left _ _)
  have hq0_tv : J_tv ≤ 6 * q0 - 5 := by
    have : J_tv / 6 + 2 ≤ q0 := Nat.le_trans (Nat.le_max_right 11 _) (Nat.le_max_left _ _)
    omega
  have hq0_N0 : N0 < 2 ^ q0 := by
    have h1 : N0 + 1 ≤ q0 := Nat.le_max_right _ _
    have h2 : q0 ≤ 2 ^ q0 := le_two_pow_ptb q0
    omega
  let j0 := 6 * q0
  let u0 := 2 ^ j0
  have hu0_min : U_MIN ≤ u0 := by
    have h2q : 2048 ≤ 2 ^ q0 := by
      have : 2 ^ 11 ≤ 2 ^ q0 := Nat.pow_le_pow_right (by decide : 0 < 2) hq0_11
      exact Nat.le_trans (by decide : 2048 ≤ 2 ^ 11) this
    have hpow : (2 ^ q0) ^ 6 = 2 ^ j0 := by rw [← Nat.pow_mul]; congr 1; dsimp only [j0]; omega
    dsimp only [U_MIN, R_MIN, u0]
    rw [← hpow]
    exact Nat.pow_le_pow_left h2q 6
  let baseErr : EReal := ofNat 5 * inv (ofNat (2 ^ q0))
  -- Key strong-induction invariant: `rho (2^u0) (nMod u) u w ≤ tierPot j0 baseErr u` for all `u ≥ u0`!
  have hind : ∀ u, u0 ≤ u → ∀ w, wMin u ≤ w → w ≤ u / 256 →
      rho (2 ^ u0) (nMod u) u w ≤ tierPot j0 baseErr u := by
    intro u
    refine Nat.strongRecOn (motive := fun u => u0 ≤ u → ∀ w, wMin u ≤ w → w ≤ u / 256 →
        rho (2 ^ u0) (nMod u) u w ≤ tierPot j0 baseErr u) u ?_
    intro u ih hu_lo w hw_lo hw_hi
    by_cases hband : u ≤ u0 + u0 / 50
    · -- Base band `[u0, u0 + u0 / 50]`: eliminated in 1 push by `rho_base_band_le`!
      have hw1 : 1 ≤ w := by
        have hr_ge : 2048 ≤ root6 u := root6_ge_of_pow6_le (Nat.le_trans hu0_min hu_lo)
        have : 1 ≤ wMin u := Nat.pow_pos (by omega)
        omega
      have hbb := rho_base_band_le hu0_min hu_lo hband hw1 hw_hi
      have h2q_le_r : 2 ^ q0 ≤ root6 u := by
        have h1 : 2 ^ q0 ≤ root6 u0 := root6_pow2_ge (6 * q0) |> fun h => by
          rw [show 6 * q0 / 6 = q0 by omega] at h; exact h
        exact Nat.le_trans h1 (root6_mono hu_lo)
      have h2q_le_rr : 2 ^ q0 ≤ root6 u * root6 u :=
        Nat.le_trans h2q_le_r (Nat.le_mul_self (root6 u))
      have hinv_le : inv (ofNat (root6 u * root6 u)) ≤ inv (ofNat (2 ^ q0)) :=
        inv_le_inv (ofNat_pos (pow2_pos_ptb q0)) (ofNat_le_iff.mpr h2q_le_rr)
      have hle_base : ofNat 5 / ofNat (root6 u * root6 u) ≤ baseErr := by
        rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hinv_le (ofNat_nonneg 5)
      exact le_trans (le_trans hbb hle_base) (tierPot_ge_base j0 baseErr u)
    · -- Inductive step (`u > u0 + u0 / 50`): push by `kStep u = u / 40`, split, apply IH + `syrTV`!
      have hgt : u0 + u0 / 50 < u := Nat.lt_of_not_ge hband
      have hu_min : U_MIN ≤ u := Nat.le_trans hu0_min hu_lo
      have hpush := syr_step_algebra_le (B := 2 ^ u0) (n := nMod u) hu_min (Nat.le_refl _) hw_lo
      let j := log2Nat u
      have hj_ge : j0 ≤ j := by
        have := log2Nat_mono (pow2_pos_ptb j0) hu_lo; rwa [log2Nat_pow2] at this
      have hj_66 : 66 ≤ j := by dsimp only [j0] at hj_ge; omega
      -- Bound `rho (2^u0) (nMod u + kStep u) u' w'` by `tierPot j0 baseErr u - ofNat 8 * inv (2^(j/6))`
      let M : EReal := tierPot j0 baseErr u - ofNat 8 * inv (ofNat (2 ^ (j / 6)))
      have hsub_bd : rho (2 ^ u0) (nMod u + kStep u) (u - sDrop (kStep u) - deltaA u - 1)
          (w + 2 * deltaA u + 2) ≤ M := by
        apply window_split_bound M hu0_min hgt hw_lo hw_hi
        intro ui wi hui_u0 hui_255 hui_789 hwi_lo hwi_hi
        have hui_lt : ui < u := by
          have : 255 * u / 256 < u := by
            have hu1 : 1 ≤ u := by have := pow2_pos_ptb j0; omega
            omega
          omega
        have hih := ih ui hui_lt hui_u0 wi hwi_lo hwi_hi
        -- Modulus change DOWN from `n2 = nMod u + kStep u` to `n1 = nMod ui`
        have hn1_le_n2 : nMod ui ≤ nMod u + kStep u := by
          have : ui / 16 ≤ u / 16 := Nat.div_le_div_right (by omega)
          dsimp only [nMod]; omega
        have h3n2 : 3 ^ (nMod u + kStep u) ≤ 2 ^ ui := by
          have h3 := pow3_le_pow2_double (nMod u + kStep u)
          have h16 := Nat.mul_div_le u 16
          have h40 := Nat.mul_div_le u 40
          have h789 : 789 * u ≤ 800 * ui + 799 := by
            have : 789 * u ≤ 800 * (789 * u / 800) + 799 := by omega
            omega
          have hu_big : 1000000 ≤ u := Nat.le_trans (by decide : 1000000 ≤ 2048 ^ 6) hu_min
          have hexp : 2 * (nMod u + kStep u) ≤ ui := by
            dsimp only [nMod, kStep]; omega
          exact Nat.le_trans h3 (Nat.pow_le_pow_right (by decide : 0 < 2) hexp)
        have hwi1 : 1 ≤ wi := by
          have hr_ge : 2048 ≤ root6 ui := root6_ge_of_pow6_le (Nat.le_trans hu0_min hui_u0)
          have : 1 ≤ wMin ui := Nat.pow_pos (by omega)
          omega
        have hmod := rho_mod_down_le (2 ^ u0) (nMod ui) (nMod u + kStep u) ui wi hn1_le_n2 h3n2 hwi1
        -- Bracket `2^(j-5) ≤ nMod ui ≤ nMod u + kStep u ≤ 2^(j-2)`!
        have ⟨hu_lo2, hu_hi2⟩ := log2Nat_spec u (by have := pow2_pos_ptb j0; omega)
        have hpow5 : 2 ^ j = 32 * 2 ^ (j - 5) := by
          have : 32 = 2 ^ 5 := by decide
          rw [this, ← Nat.pow_add]; congr 1; omega
        have hpow2 : 2 ^ (j + 1) = 8 * 2 ^ (j - 2) := by
          have : 8 = 2 ^ 3 := by decide
          rw [this, ← Nat.pow_add]; congr 1; omega
        have hbr_lo : 2 ^ (j - 5) ≤ nMod ui := by
          have h789 : 789 * u ≤ 800 * ui + 799 := by
            have : 789 * u ≤ 800 * (789 * u / 800) + 799 := by omega
            omega
          have h16i : ui ≤ 16 * (ui / 16) + 15 := by omega
          have hu_big : 1000000 ≤ u := Nat.le_trans (by decide : 1000000 ≤ 2048 ^ 6) hu_min
          dsimp only [nMod, j] at hpow5 hu_lo2 ⊢
          omega
        have hbr_hi : nMod u + kStep u ≤ 2 ^ (j - 2) := by
          have h16 := Nat.mul_div_le u 16
          have h40 := Nat.mul_div_le u 40
          dsimp only [nMod, kStep, j] at hpow2 hu_hi2 ⊢
          omega
        have htv_br := syrTV_le_two_of_bracket hbr_lo hn1_le_n2 hbr_hi
        have htri1 := syrTV_triangle (a := 2 ^ (j - 5)) (b := 2 ^ (j - 4)) (c := 2 ^ (j - 2))
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
        have htri2 := syrTV_triangle (a := 2 ^ (j - 4)) (b := 2 ^ (j - 3)) (c := 2 ^ (j - 2))
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
        have htv_le_blk : 2 * syrTV (nMod ui) (nMod u + kStep u) ≤ 4 * tvBlock j := by
          have h1 : syrTV (2 ^ (j - 5)) (2 ^ (j - 2)) ≤ tvBlock j := by
            unfold tvBlock
            have hadd := add_le_add (le_refl (syrTV (2 ^ (j - 5)) (2 ^ (j - 4)))) htri2
            rw [← add_assoc] at hadd
            exact le_trans htri1 hadd
          have hm1 := mul_le_mul_of_nonneg_left (le_trans htv_br (mul_le_mul_of_nonneg_left h1 (by grind : (0 : EReal) ≤ 2))) (by grind : (0 : EReal) ≤ 2)
          have h4eq : (2 : EReal) * (2 * tvBlock j) = 4 * tvBlock j := by rw [← mul_assoc]; congr 1; grind
          rwa [h4eq] at hm1
        have hpot_drop := tierPot_step_le (j0 := j0) (baseErr := baseErr) (by dsimp only [j0]; omega) hui_u0 hui_255
        -- `rho ui + 4 * tvBlock j ≤ tierPot ui + (stepCost j - 8 / 2^(j/6)) ≤ tierPot u - 8 / 2^(j/6) = M`!
        have hcomb1 : rho (2 ^ u0) (nMod u + kStep u) ui wi ≤ tierPot j0 baseErr ui + 4 * tvBlock j :=
          le_trans hmod (add_le_add hih htv_le_blk)
        have hsc : stepCost j = 4 * tvBlock j + ofNat 8 * inv (ofNat (2 ^ (j / 6))) := rfl
        dsimp only [M]
        rw [hsc] at hpot_drop
        clear hpush hih hmod htv_br htri1 htri2 htv_le_blk hbr_lo hbr_hi hpow5 hpow2 h3n2 hn1_le_n2 hu_lo2 hu_hi2 hsc
        grind
      have hadd := add_le_add hsub_bd (le_refl (ofNat 8 * inv (ofNat (2 ^ (j / 6)))))
      have hcan : M + ofNat 8 * inv (ofNat (2 ^ (j / 6))) = tierPot j0 baseErr u := by
        dsimp only [M]; grind
      rw [hcan] at hadd
      exact le_trans hpush hadd
  -- Finally bound `tierPot j0 baseErr u ≤ ε` for EVERY `u ≥ u0`!
  refine ⟨u0, hu0_min, fun u hu_lo w hw_lo hw_hi => ?_⟩
  have h1 := hind u hu_lo w hw_lo hw_hi
  have h2 := tierPot_le_global (q0 := q0) (u := u) (baseErr := baseErr) hq0_11 hu_lo
  -- Bound the three pieces by `ε / 4`, `ε / 4`, `ε / 4`!
  have hinv2q : inv (ofNat (2 ^ q0)) < ε / 100000 := by
    have hgt1 : 100000 / ε < ofNat (2 ^ q0) := lt_trans hN0 (ofNat_lt_iff.mpr hq0_N0)
    have h2q_pos : (0 : EReal) < ofNat (2 ^ q0) := ofNat_pos (pow2_pos_ptb q0)
    have h100k_pos : (0 : EReal) < 100000 := by grind
    have hm1 := mul_lt_mul_of_pos_right hgt1 hε
    rw [div_mul_cancel (ne_of_lt hε).symm] at hm1
    have hm2 := mul_lt_mul_of_pos_right hm1 (mul_pos (inv_pos h2q_pos) (inv_pos h100k_pos))
    have hc1 := mul_inv_cancel (ne_of_lt h2q_pos).symm
    have hc2 := mul_inv_cancel (ne_of_lt h100k_pos).symm
    have hL : (100000 : EReal) * (inv (ofNat (2 ^ q0)) * inv 100000) = inv (ofNat (2 ^ q0)) := by
      rw [mul_comm (inv (ofNat (2 ^ q0))), ← mul_assoc, hc2, one_mul]
    have hR : ofNat (2 ^ q0) * ε * (inv (ofNat (2 ^ q0)) * inv 100000) = ε / 100000 := by
      rw [div_eq_mul_inv, mul_assoc (ofNat (2 ^ q0)), ← mul_assoc ε, mul_comm ε (inv (ofNat (2 ^ q0))),
          mul_assoc (inv (ofNat (2 ^ q0))), ← mul_assoc (ofNat (2 ^ q0)), hc1, one_mul]
    rwa [hL, hR] at hm2
  have htv_tail : sumRangeR (log2Nat u - j0 + 3)
      (fun d => syrTV (2 ^ (j0 - 5 + d)) (2 ^ (j0 - 5 + d + 1))) < ε / 12288 := by
    let J := (j0 - 5) + (log2Nat u - j0 + 3)
    have hJ_ge : J_tv ≤ J := by dsimp only [J, j0]; omega
    have hfull := hJ_tv J hJ_ge
    have hsub : sumRangeR (log2Nat u - j0 + 3)
        (fun d => syrTV (2 ^ (j0 - 5 + d)) (2 ^ (j0 - 5 + d + 1))) ≤
        sumRangeR (J - J_tv) (fun d => syrTV (2 ^ (J_tv + d)) (2 ^ (J_tv + d + 1))) := by
      have hsp : J - J_tv = (j0 - 5 - J_tv) + (log2Nat u - j0 + 3) := by dsimp only [J, j0]; omega
      conv => rhs; rw [hsp, sumRangeR_append]
      have hnn := sumRangeR_nonneg (n := j0 - 5 - J_tv)
        (f := fun d => syrTV (2 ^ (J_tv + d)) (2 ^ (J_tv + d + 1))) (fun _ _ => syrTV_nonneg _ _)
      have hcongr : sumRangeR (log2Nat u - j0 + 3)
          (fun d => syrTV (2 ^ (J_tv + (j0 - 5 - J_tv + d))) (2 ^ (J_tv + (j0 - 5 - J_tv + d) + 1))) =
          sumRangeR (log2Nat u - j0 + 3)
          (fun d => syrTV (2 ^ (j0 - 5 + d)) (2 ^ (j0 - 5 + d + 1))) :=
        sumRangeR_congr fun d _ => by
          have : J_tv + (j0 - 5 - J_tv + d) = j0 - 5 + d := by dsimp only [j0]; omega
          rw [this]
      rw [hcongr]
      have h := add_le_add hnn (le_refl (sumRangeR (log2Nat u - j0 + 3)
          (fun d => syrTV (2 ^ (j0 - 5 + d)) (2 ^ (j0 - 5 + d + 1)))))
      rwa [zero_add] at h
    exact lt_of_le_of_lt hsub hfull
  -- Combine `5 * inv(2^q0) + 3072 * tv_tail + 24576 * inv(2^q0) ≤ ε`!
  have hb1 : baseErr ≤ ε / 4 := by
    dsimp only [baseErr]
    have h5 : ofNat 5 = (5 : EReal) := rfl
    have hm := mul_le_mul_of_nonneg_left (le_of_lt hinv2q) (by grind : (0 : EReal) ≤ 5)
    rw [h5]
    simp only [div_eq_mul_inv] at hm ⊢
    have h5le : (5 : EReal) * (ε * inv 100000) ≤ ε * inv 4 := by
      have hpos : (0 : EReal) < 100000 := by grind
      have h4p : (0 : EReal) < 4 := by grind
      have hcr : (5 : EReal) * 4 ≤ 1 * 100000 := by grind
      have hdiv := ptb_cross_div_le hpos h4p hcr
      rw [one_mul] at hdiv
      have hm2 := mul_le_mul_of_nonneg_left hdiv (le_of_lt hε)
      have hL : ε * (5 * inv 100000) = 5 * (ε * inv 100000) := by
        rw [← mul_assoc, mul_comm ε 5, mul_assoc]
      rwa [hL] at hm2
    exact le_trans hm h5le
  have hb2 : ofNat 3072 * sumRangeR (log2Nat u - j0 + 3)
      (fun d => syrTV (2 ^ (j0 - 5 + d)) (2 ^ (j0 - 5 + d + 1))) ≤ ε / 4 := by
    have h3072 : ofNat 3072 = (3072 : EReal) := rfl
    have hm := mul_le_mul_of_nonneg_left (le_of_lt htv_tail) (by grind : (0 : EReal) ≤ 3072)
    rw [h3072]
    have h4eq : (3072 : EReal) * (ε / 12288) = ε / 4 := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      have h12 : (12288 : EReal) = 3072 * 4 := by grind
      rw [h12, inv_mul_rev]
      have hc := mul_inv_cancel (by grind : (3072 : EReal) ≠ 0)
      rw [mul_comm ε, ← mul_assoc, mul_comm (inv 4) (inv 3072), ← mul_assoc (3072 : EReal), hc, one_mul, mul_comm]
    rwa [h4eq] at hm
  have hb3 : ofNat 24576 * inv (ofNat (2 ^ q0)) ≤ ε / 4 := by
    have h24 : ofNat 24576 = (24576 : EReal) := rfl
    have hm := mul_le_mul_of_nonneg_left (le_of_lt hinv2q) (by grind : (0 : EReal) ≤ 24576)
    rw [h24]
    have hle : (24576 : EReal) * (ε / 100000) ≤ ε / 4 := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      have hpos : (0 : EReal) < 100000 := by grind
      have h4p : (0 : EReal) < 4 := by grind
      have hcr : (24576 : EReal) * 4 ≤ 1 * 100000 := by grind
      have hdiv := ptb_cross_div_le hpos h4p hcr
      rw [one_mul] at hdiv
      have hm2 := mul_le_mul_of_nonneg_left hdiv (le_of_lt hε)
      have hL : ε * (24576 * inv 100000) = 24576 * (ε * inv 100000) := by
        rw [← mul_assoc, mul_comm ε 24576, mul_assoc]
      rwa [hL] at hm2
    exact le_trans hm hle
  exact le_trans (le_trans h1 h2) (le_trans (add_le_add (add_le_add hb1 hb2) hb3) (ptb_three_quarters_le hε))

/-- **Unweighted Lift (`rho_unweighted_bound`)**:
    Applying ONE `K = u / 40` pushforward from **`n = 0`** (`syrDens 0 x = 1`!) lifts
    `rho_uniform_bound` directly to the unweighted harmonic density `rho (2^u0) 0 u w ≤ ε`! -/
theorem rho_unweighted_bound (htv : DyadicTvSummable) :
    ∀ ε : EReal, 0 < ε → ∃ u0 u1 : Nat, U_MIN ≤ u0 ∧ u0 ≤ u1 ∧
      ∀ u, u1 ≤ u → ∀ w, wMin u ≤ w → w ≤ u / 256 →
        rho (2 ^ u0) 0 u w ≤ ε := by
  intro ε hε
  have hε2 : 0 < ε / 2 := div_pos hε (by grind)
  obtain ⟨u0, hu0_min, hu0_bd⟩ := rho_uniform_bound htv (ε / 2) hε2
  have hε48 : 0 < ε / 48 := div_pos hε (by grind)
  obtain ⟨J_tv, hJ_tv⟩ := htv (ε / 48) hε48
  obtain ⟨N1, hN1⟩ := exists_nat_gt (32 / ε)
  let q1 := max 11 (N1 + 1)
  let u1 := max (2 * u0) (max (2 ^ (J_tv + 7)) (2 ^ (6 * q1)))
  refine ⟨u0, u1, hu0_min, by dsimp only [u1]; omega, fun u hu1 w hw_lo hw_hi => ?_⟩
  have hu_ge_2u0 : 2 * u0 ≤ u := Nat.le_trans (Nat.le_max_left _ _) hu1
  have hu_ge_tv : 2 ^ (J_tv + 7) ≤ u := Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hu1
  have hu_ge_q1 : 2 ^ (6 * q1) ≤ u := Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hu1
  have hu_min : U_MIN ≤ u := Nat.le_trans hu0_min (by omega)
  have hgt : u0 + u0 / 50 < u := by
    have : 1 ≤ u0 := Nat.le_trans (by decide : 1 ≤ 2048 ^ 6) hu0_min; omega
  -- Push from `n = 0` by `kStep u = u / 40`!
  have hpush := syr_step_algebra_le (B := 2 ^ u0) (n := 0) hu_min (Nat.zero_le _) hw_lo
  rw [Nat.zero_add] at hpush
  let j := log2Nat u
  have hj_tv : J_tv + 7 ≤ j := by
    have := log2Nat_mono (pow2_pos_ptb (J_tv + 7)) hu_ge_tv; rwa [log2Nat_pow2] at this
  have hj_q1 : 6 * q1 ≤ j := by
    have := log2Nat_mono (pow2_pos_ptb (6 * q1)) hu_ge_q1; rwa [log2Nat_pow2] at this
  have hsub_bd : rho (2 ^ u0) (kStep u) (u - sDrop (kStep u) - deltaA u - 1)
      (w + 2 * deltaA u + 2) ≤ ε / 2 + ε / 4 := by
    apply window_split_bound (ε / 2 + ε / 4) hu0_min hgt hw_lo hw_hi
    intro ui wi hui_u0 hui_255 hui_789 hwi_lo hwi_hi
    have hbase := hu0_bd ui hui_u0 wi hwi_lo hwi_hi
    -- Modulus change UP from `n1 = kStep u = u / 40` to `n2 = nMod ui = ui / 16`
    have hu_big : 1000000 ≤ u := Nat.le_trans (by decide : 1000000 ≤ 2048 ^ 6) hu_min
    have h789 : 789 * u ≤ 800 * ui + 799 := by
      have : 789 * u ≤ 800 * (789 * u / 800) + 799 := by omega
      omega
    have h40 : 40 * kStep u ≤ u := Nat.mul_div_le u 40
    have h40' : u ≤ 40 * kStep u + 39 := by dsimp only [kStep]; omega
    have h16i : ui ≤ 16 * nMod ui + 15 := by dsimp only [nMod]; omega
    have h16i' : 16 * nMod ui ≤ ui := Nat.mul_div_le ui 16
    have hn1_le_n2 : kStep u ≤ nMod ui := by omega
    have h3n2 : 3 ^ nMod ui ≤ 2 ^ ui := by
      have h3 := pow3_le_pow2_double (nMod ui)
      exact Nat.le_trans h3 (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
    have hwi1 : 1 ≤ wi := by
      have hr_ge : 2048 ≤ root6 ui := root6_ge_of_pow6_le (Nat.le_trans hu0_min hui_u0)
      have : 1 ≤ wMin ui := Nat.pow_pos (by omega)
      omega
    have hmod := rho_mod_up_le (2 ^ u0) (kStep u) (nMod ui) ui wi hn1_le_n2 h3n2 hwi1
    -- Bracket `2^(j - 6) ≤ kStep u ≤ nMod ui ≤ 2^(j - 3)`!
    have ⟨hu_lo2, hu_hi2⟩ := log2Nat_spec u (by omega)
    have hpow6 : 2 ^ j = 64 * 2 ^ (j - 6) := by
      have : 64 = 2 ^ 6 := by decide
      rw [this, ← Nat.pow_add]; congr 1; omega
    have hpow3 : 2 ^ (j + 1) = 16 * 2 ^ (j - 3) := by
      have : 16 = 2 ^ 4 := by decide
      rw [this, ← Nat.pow_add]; congr 1; omega
    have hbr_lo : 2 ^ (j - 6) ≤ kStep u := by dsimp only [j] at hpow6 hu_lo2 ⊢; omega
    have hbr_hi : nMod ui ≤ 2 ^ (j - 3) := by
      have hui_le_u : ui ≤ u := Nat.le_trans hui_255 (by omega)
      dsimp only [j] at hpow3 hu_hi2 ⊢; omega
    have htv_br := syrTV_le_two_of_bracket hbr_lo hn1_le_n2 hbr_hi
    have htri1 := syrTV_triangle (a := 2 ^ (j - 6)) (b := 2 ^ (j - 5)) (c := 2 ^ (j - 3))
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
    have htri2 := syrTV_triangle (a := 2 ^ (j - 5)) (b := 2 ^ (j - 4)) (c := 2 ^ (j - 3))
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
    -- Each of the 3 dyadic terms at `k ≥ J_tv` is `< ε / 48`!
    have hsingle : ∀ k, J_tv ≤ k → syrTV (2 ^ k) (2 ^ (k + 1)) < ε / 48 := fun k hk => by
      have hfull := hJ_tv (k + 1) (by omega)
      have hle : syrTV (2 ^ k) (2 ^ (k + 1)) ≤
          sumRangeR (k + 1 - J_tv) (fun d => syrTV (2 ^ (J_tv + d)) (2 ^ (J_tv + d + 1))) := by
        have h1 := sumRangeR_single_le (n := k + 1 - J_tv) (k := k - J_tv)
          (f := fun d => syrTV (2 ^ (J_tv + d)) (2 ^ (J_tv + d + 1)))
          (fun _ _ => syrTV_nonneg _ _) (by omega)
        have heq : J_tv + (k - J_tv) = k := by omega
        rwa [heq] at h1
      exact lt_of_le_of_lt hle hfull
    have ht1 : syrTV (2 ^ (j - 6)) (2 ^ (j - 5)) ≤ ε / 48 := by
      have h := le_of_lt (hsingle (j - 6) (by omega))
      rwa [show j - 6 + 1 = j - 5 by omega] at h
    have ht2 : syrTV (2 ^ (j - 5)) (2 ^ (j - 4)) ≤ ε / 48 := by
      have h := le_of_lt (hsingle (j - 5) (by omega))
      rwa [show j - 5 + 1 = j - 4 by omega] at h
    have ht3 : syrTV (2 ^ (j - 4)) (2 ^ (j - 3)) ≤ ε / 48 := by
      have h := le_of_lt (hsingle (j - 4) (by omega))
      rwa [show j - 4 + 1 = j - 3 by omega] at h
    have htv_4 : 2 * syrTV (kStep u) (nMod ui) ≤ ε / 4 := by
      have hsum3 : syrTV (2 ^ (j - 6)) (2 ^ (j - 3)) ≤ ε / 48 + ε / 48 + ε / 48 := by
        have h23 : syrTV (2 ^ (j - 5)) (2 ^ (j - 3)) ≤ ε / 48 + ε / 48 :=
          le_trans htri2 (add_le_add ht2 ht3)
        have h13 : syrTV (2 ^ (j - 6)) (2 ^ (j - 3)) ≤ ε / 48 + (ε / 48 + ε / 48) :=
          le_trans htri1 (add_le_add ht1 h23)
        rw [add_assoc]; exact h13
      have hm := mul_le_mul_of_nonneg_left (le_trans htv_br (mul_le_mul_of_nonneg_left hsum3 (by grind : (0 : EReal) ≤ 2))) (by grind : (0 : EReal) ≤ 2)
      rwa [ptb_four_times_three_48 ε] at hm
    exact le_trans hmod (add_le_add hbase htv_4)
  -- Bound algebraic error `8 * inv (2^(j / 6)) ≤ ε / 4`!
  have halg : ofNat 8 * inv (ofNat (2 ^ (j / 6))) ≤ ε / 4 := by
    have hq1_le : q1 ≤ j / 6 := by omega
    have hN1_lt : N1 < 2 ^ (j / 6) := by
      have h1 : N1 + 1 ≤ q1 := Nat.le_max_right _ _
      have h2 : q1 ≤ 2 ^ q1 := le_two_pow_ptb q1
      have h3 : 2 ^ q1 ≤ 2 ^ (j / 6) := Nat.pow_le_pow_right (by decide : 0 < 2) hq1_le
      omega
    have hgt : 32 / ε < ofNat (2 ^ (j / 6)) := lt_trans hN1 (ofNat_lt_iff.mpr hN1_lt)
    have hp2 : (0 : EReal) < ofNat (2 ^ (j / 6)) := ofNat_pos (pow2_pos_ptb _)
    have h4p : (0 : EReal) < 4 := by grind
    have hm1 := mul_lt_mul_of_pos_right hgt hε
    rw [div_mul_cancel (ne_of_lt hε).symm] at hm1
    have hcr : ofNat 8 * 4 ≤ ε * ofNat (2 ^ (j / 6)) := by
      have h84 : ofNat 8 * (4 : EReal) = 32 := by
        have h8 : ofNat 8 = (8 : EReal) := rfl; rw [h8]; grind
      rw [h84, mul_comm ε]; exact le_of_lt hm1
    rw [div_eq_mul_inv]
    exact ptb_cross_div_le hp2 h4p hcr
  rw [← ptb_half_quarter_quarter ε]
  exact le_trans hpush (add_le_add hsub_bd halg)

/-! ### Part 5: Tiling, Even-Step Recursion, & Headline Almost-Bounded Orbit Theorems -/

/-- Greedy tiling of `[u, u + D)` by windows of width `wMin`:
    any uniform window bound `rho B 0 u w ≤ ε` for `u ≥ u1` yields
    `∑_{d < D} rhoShell B 0 (u + d) ≤ D * ε + 2 * wMin (u + D)`! -/
private theorem tiling_rhoShell_le {B u1 : Nat} {ε : EReal}
    (hu1 : U_MIN ≤ u1) (hε : 0 ≤ ε)
    (hbd : ∀ u, u1 ≤ u → ∀ w, wMin u ≤ w → w ≤ u / 256 → rho B 0 u w ≤ ε) :
    ∀ D u, u1 ≤ u →
      sumRangeR D (fun d => rhoShell B 0 (u + d)) ≤ ofNat D * ε + ofNat (wMin (u + D)) * 2 := by
  intro D
  refine Nat.strongRecOn (motive := fun D => ∀ u, u1 ≤ u →
      sumRangeR D (fun d => rhoShell B 0 (u + d)) ≤ ofNat D * ε + ofNat (wMin (u + D)) * 2) D ?_
  intro D ih u hu
  by_cases hlt : D < wMin u
  · have hsum : sumRangeR D (fun d => rhoShell B 0 (u + d)) ≤ ofNat D * 2 := by
      rw [← sumRangeR_const]
      exact sumRangeR_le fun d _ => rhoShell_le_two B 0 (u + d) (by rw [Nat.pow_zero]; exact pow2_pos_ptb _)
    have hw_le : D ≤ wMin (u + D) :=
      Nat.le_trans (by dsimp only [wMin] at hlt; omega)
        (Nat.pow_le_pow_left (root6_mono (by omega : u ≤ u + D)) 5)
    have h2 : ofNat D * 2 ≤ ofNat (wMin (u + D)) * 2 :=
      mul_le_mul_of_nonneg_right (ofNat_le_iff.mpr hw_le) (by grind)
    have hnn : 0 ≤ ofNat D * ε := mul_nonneg (ofNat_nonneg D) hε
    have hadd := add_le_add hnn (le_trans hsum h2)
    rwa [zero_add] at hadd
  · have hge : wMin u ≤ D := Nat.le_of_not_lt hlt
    let w := wMin u
    have hr_ge : 2048 ≤ root6 u := root6_ge_of_pow6_le (Nat.le_trans hu1 hu)
    have ⟨hr_lo, _⟩ := root6_spec u
    have hw_pos : 1 ≤ w := Nat.pow_pos (by omega)
    have hw_hi : w ≤ u / 256 := by
      have h1 : 2048 * (root6 u) ^ 5 ≤ root6 u * (root6 u) ^ 5 := Nat.mul_le_mul_right _ hr_ge
      have h2 : root6 u * (root6 u) ^ 5 = (root6 u) ^ 6 := by rw [Nat.pow_succ (root6 u) 5, Nat.mul_comm]
      have h256 : u ≤ 256 * (u / 256) + 255 := by omega
      dsimp only [w, wMin]; omega
    have hfirst : sumRangeR w (fun d => rhoShell B 0 (u + d)) ≤ ofNat w * ε := by
      have hrho := hbd u hu w (Nat.le_refl _) hw_hi
      unfold rho at hrho
      have hwR_pos : (0 : EReal) < ofNat w := ofNat_pos (by omega)
      have hm := mul_le_mul_of_nonneg_left hrho (le_of_lt hwR_pos)
      rw [← mul_assoc, mul_inv_cancel (ne_of_lt hwR_pos).symm, one_mul] at hm
      exact hm
    have hsp : D = w + (D - w) := by omega
    have hrest := ih (D - w) (by omega) (u + w) (by omega)
    have hadd_u : u + w + (D - w) = u + D := by omega
    rw [hadd_u] at hrest
    have hcongr : sumRangeR (D - w) (fun d => rhoShell B 0 (u + (w + d))) =
        sumRangeR (D - w) (fun d => rhoShell B 0 (u + w + d)) :=
      sumRangeR_congr fun d _ => by congr 1; omega
    conv => lhs; rw [hsp, sumRangeR_append]
    rw [hcongr]
    have hcomb := add_le_add hfirst hrest
    rw [← add_assoc, ← add_mul, ← ofNat_add, ← hsp] at hcomb
    exact hcomb

private theorem sumRange_two_mul_ptb (n : Nat) (f : Nat → Nat) :
    sumRange (2 * n) f = sumRange n (fun q => f (2 * q) + f (2 * q + 1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h1 : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
    rw [h1]
    simp only [sumRange, ih]
    omega

private theorem sumRange_add_ptb (n : Nat) (f g : Nat → Nat) :
    sumRange n (fun i => f i + g i) = sumRange n f + sumRange n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumRange, ih]; omega

private theorem sumRange_le_ptb (n : Nat) (f g : Nat → Nat) (h : ∀ i, i < n → f i ≤ g i) :
    sumRange n f ≤ sumRange n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [sumRange]
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h n (by omega)
    omega

private theorem sumRange_congr_ptb (n : Nat) (f g : Nat → Nat) (h : ∀ i, i < n → f i = g i) :
    sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumRange, ih (fun i hi => h i (by omega)), h n (by omega)]

private theorem sumRange_append_ptb (a b : Nat) (f : Nat → Nat) :
    sumRange (a + b) f = sumRange a f + sumRange b (fun j => f (a + j)) := by
  induction b with
  | zero => simp [sumRange]
  | succ b ih =>
    have h1 : a + (b + 1) = (a + b) + 1 := by omega
    rw [h1]; simp only [sumRange, ih]; omega

private theorem sumRange_mul_left_ptb (n c : Nat) (f : Nat → Nat) :
    sumRange n (fun i => c * f i) = c * sumRange n f := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih => simp only [sumRange, ih, Nat.mul_add]

private theorem ofNat_sumRange_ptb (n : Nat) (f : Nat → Nat) :
    ofNat (sumRange n f) = sumRangeR n (fun i => ofNat (f i)) := by
  induction n with
  | zero => rw [sumRange, sumRangeR_zero, ofNat_zero]
  | succ n ih => rw [sumRange, sumRangeR_succ, ofNat_add, ih]

/-- Count of odd integers in `[2^m, 2^(m+1))` satisfying `BadOrbit B`. -/
private noncomputable def oddShellCount (B m : Nat) : Nat :=
  sumRange (2 ^ m) (fun d => if (2 ^ m + d) % 2 = 1 ∧ BadOrbit B (2 ^ m + d) then 1 else 0)

/-- Odd-only dyadic-shell logarithmic numerator. -/
private noncomputable def oddLogNum (B J : Nat) : Nat :=
  sumRange J (fun j => oddShellCount B j * 2 ^ (J - j))

/-- **Exact Even-Step Shell Recursion**:
    every `x ∈ [2^(j+1), 2^(j+2))` with `BadOrbit B x` is either odd (counted in `oddShellCount B (j+1)`)
    or even `x = 2 * y` with `y ∈ [2^j, 2^(j+1))` and `BadOrbit B y` (counted in `shellCount (BadOrbit B) j`)! -/
private theorem shellCount_succ_le_odd_add_prev (B j : Nat) :
    shellCount (BadOrbit B) (j + 1) ≤ oddShellCount B (j + 1) + shellCount (BadOrbit B) j := by
  rw [shellCount_eq_sumRange, shellCount_eq_sumRange]
  unfold oddShellCount
  have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ, Nat.mul_comm]
  rw [hpow, sumRange_two_mul_ptb, sumRange_two_mul_ptb, sumRange_add_ptb, sumRange_add_ptb]
  have heven_le : sumRange (2 ^ j) (fun q => if BadOrbit B (2 * 2 ^ j + 2 * q) then 1 else 0) ≤
      sumRange (2 ^ j) (fun q => if BadOrbit B (2 ^ j + q) then 1 else 0) := by
    apply sumRange_le_ptb; intro q _
    by_cases hb : BadOrbit B (2 * 2 ^ j + 2 * q)
    · have hb' : BadOrbit B (2 ^ j + q) := by
        have h := badOrbit_even (B := B) (x := 2 * 2 ^ j + 2 * q) (by omega) hb
        rwa [show (2 * 2 ^ j + 2 * q) / 2 = 2 ^ j + q by omega] at h
      rw [ptb_if_pos hb, ptb_if_pos hb']; exact Nat.le_refl 1
    · rw [ptb_if_neg hb]; exact Nat.zero_le _
  have hodd_eq : sumRange (2 ^ j) (fun q => if BadOrbit B (2 * 2 ^ j + (2 * q + 1)) then 1 else 0) =
      sumRange (2 ^ j) (fun q =>
        if (2 * 2 ^ j + (2 * q + 1)) % 2 = 1 ∧ BadOrbit B (2 * 2 ^ j + (2 * q + 1)) then 1 else 0) := by
    apply sumRange_congr_ptb; intro q _
    have hmod : (2 * 2 ^ j + (2 * q + 1)) % 2 = 1 := by omega
    by_cases hb : BadOrbit B (2 * 2 ^ j + (2 * q + 1))
    · rw [ptb_if_pos hb, ptb_if_pos (⟨hmod, hb⟩ : (2 * 2 ^ j + (2 * q + 1)) % 2 = 1 ∧ BadOrbit B (2 * 2 ^ j + (2 * q + 1)))]
    · have hnf : ¬ ((2 * 2 ^ j + (2 * q + 1)) % 2 = 1 ∧ BadOrbit B (2 * 2 ^ j + (2 * q + 1))) := fun h => hb h.2
      rw [ptb_if_neg hb, ptb_if_neg hnf]
  omega

/-- **Exact Even-Step Telescoping Bound**:
    `logNum (BadOrbit B) J ≤ 2 * oddLogNum B J + 2 * 2^J` for EVERY `B, J`! -/
private theorem logNum_badOrbit_le_two_oddLogNum (B J : Nat) :
    logNum (BadOrbit B) J ≤ 2 * oddLogNum B J + 2 * 2 ^ J := by
  cases J with
  | zero => simp [logNum, oddLogNum, sumRange]
  | succ J' =>
    have hsplit_log : logNum (BadOrbit B) (J' + 1) =
        shellCount (BadOrbit B) 0 * 2 ^ (J' + 1) +
        sumRange J' (fun j => shellCount (BadOrbit B) (j + 1) * 2 ^ (J' - j)) := by
      unfold logNum
      rw [show J' + 1 = 1 + J' by omega, sumRange_append_ptb, sumRange, sumRange, Nat.zero_add, Nat.sub_zero]
      congr 1; apply sumRange_congr_ptb; intro j _
      rw [show 1 + j = j + 1 by omega, show 1 + J' - (j + 1) = J' - j by omega]
    have hsplit_odd : oddLogNum B (J' + 1) =
        oddShellCount B 0 * 2 ^ (J' + 1) +
        sumRange J' (fun j => oddShellCount B (j + 1) * 2 ^ (J' - j)) := by
      unfold oddLogNum
      rw [show J' + 1 = 1 + J' by omega, sumRange_append_ptb, sumRange, sumRange, Nat.zero_add, Nat.sub_zero]
      congr 1; apply sumRange_congr_ptb; intro j _
      rw [show 1 + j = j + 1 by omega, show 1 + J' - (j + 1) = J' - j by omega]
    have htail2 : 2 * sumRange J' (fun j => shellCount (BadOrbit B) (j + 1) * 2 ^ (J' - j)) ≤
        2 * sumRange J' (fun j => oddShellCount B (j + 1) * 2 ^ (J' - j)) +
        sumRange J' (fun j => shellCount (BadOrbit B) j * 2 ^ (J' + 1 - j)) := by
      rw [← sumRange_mul_left_ptb, ← sumRange_mul_left_ptb, ← sumRange_add_ptb]
      apply sumRange_le_ptb; intro j hj
      have hsc := shellCount_succ_le_odd_add_prev B j
      have hm := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right (2 ^ (J' - j)) hsc)
      have hpow : 2 * (shellCount (BadOrbit B) j * 2 ^ (J' - j)) =
          shellCount (BadOrbit B) j * 2 ^ (J' + 1 - j) := by
        have h1 : J' + 1 - j = (J' - j) + 1 := by omega
        rw [h1, Nat.pow_succ, Nat.mul_comm (2 ^ (J' - j)) 2, ← Nat.mul_assoc,
            Nat.mul_comm 2 (shellCount (BadOrbit B) j), Nat.mul_assoc]
      rw [Nat.add_mul, Nat.mul_add, hpow] at hm
      exact hm
    have hprev_le : sumRange J' (fun j => shellCount (BadOrbit B) j * 2 ^ (J' + 1 - j)) ≤
        logNum (BadOrbit B) (J' + 1) := by
      unfold logNum; rw [sumRange]; omega
    have h0_le : shellCount (BadOrbit B) 0 ≤ 1 := shellCount_le_pow2 (BadOrbit B) 0
    have h0_mul : 2 * (shellCount (BadOrbit B) 0 * 2 ^ (J' + 1)) ≤ 2 * 2 ^ (J' + 1) := by
      have := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right (2 ^ (J' + 1)) h0_le)
      rwa [Nat.one_mul] at this
    omega

/-- Linking `oddLogNum B J` to the unweighted harmonic shell sum `sumRangeR J (rhoShell B 0)`! -/
private theorem oddLogNum_le_two_rhoShell (B J : Nat) :
    ofNat (oddLogNum B J) ≤ 2 * ofNat (2 ^ J) * sumRangeR J (fun j => rhoShell B 0 j) := by
  unfold oddLogNum
  rw [ofNat_sumRange_ptb, ← sumRangeR_mul_left]
  apply sumRangeR_le; intro j hj
  -- Show `ofNat (oddShellCount B j * 2^(J - j)) ≤ 2 * ofNat (2^J) * rhoShell B 0 j`!
  have hshell : ofNat (oddShellCount B j) ≤ 2 * ofNat (2 ^ j) * rhoShell B 0 j := by
    unfold oddShellCount rhoShell
    rw [ofNat_sumRange_ptb, ← sumRangeR_mul_left]
    apply sumRangeR_le; intro d hd
    dsimp only
    by_cases hc : (2 ^ j + d) % 2 = 1 ∧ BadOrbit B (2 ^ j + d)
    · rw [ptb_if_pos hc, ptb_if_pos hc, syrDens_zero, one_mul, ofNat_one]
      have hx_pos : (0 : EReal) < ofNat (2 ^ j + d) := ofNat_pos (by have := pow2_pos_ptb j; omega)
      have hle : ofNat (2 ^ j + d) ≤ 2 * ofNat (2 ^ j) := by
        have hnat : 2 ^ j + d ≤ 2 * 2 ^ j := by omega
        have hR := ofNat_le_iff.mpr hnat
        rw [ofNat_mul 2 (2 ^ j)] at hR; exact hR
      have hm := mul_le_mul_of_nonneg_right hle (le_of_lt (inv_pos hx_pos))
      rwa [mul_inv_cancel (ne_of_lt hx_pos).symm] at hm
    · rw [ptb_if_neg hc, ptb_if_neg hc, ofNat_zero, mul_zero]; exact le_refl 0
  have hpow : 2 ^ J = 2 ^ j * 2 ^ (J - j) := by
    rw [← Nat.pow_add]; congr 1; omega
  rw [ofNat_mul (oddShellCount B j) (2 ^ (J - j)), hpow, ofNat_mul (2 ^ j) (2 ^ (J - j))]
  have hm := mul_le_mul_of_nonneg_right hshell (ofNat_nonneg (2 ^ (J - j)))
  have hR : 2 * ofNat (2 ^ j) * rhoShell B 0 j * ofNat (2 ^ (J - j)) =
      2 * (ofNat (2 ^ j) * ofNat (2 ^ (J - j))) * rhoShell B 0 j := by
    rw [mul_assoc (2 * ofNat (2 ^ j)), mul_comm (rhoShell B 0 j) (ofNat (2 ^ (J - j))),
        ← mul_assoc (2 * ofNat (2 ^ j)), mul_assoc 2 (ofNat (2 ^ j))]
  rwa [hR] at hm

/-- **Headline Theorem 1 (`dyadic_tv_summable_implies_uniform_tail`)**:
    Dyadic 3-adic total-variation summability `DyadicTvSummable` of the untilted Syracuse measure
    implies the uniform finite-threshold orbit-minimum tail bound `UniformBoundedOrbitMinTail`! -/
theorem dyadic_tv_summable_implies_uniform_tail (htv : DyadicTvSummable) :
    UniformBoundedOrbitMinTail := by
  intro M hM
  have h24M_pos : (0 : EReal) < ofNat (24 * M) := ofNat_pos (by omega)
  let ε : EReal := inv (ofNat (24 * M))
  have hε_pos : 0 < ε := inv_pos h24M_pos
  obtain ⟨u0, u1, hu0_min, hu0_le_u1, hu1_bd⟩ := rho_unweighted_bound htv ε hε_pos
  have hu1_min : U_MIN ≤ u1 := Nat.le_trans hu0_min hu0_le_u1
  let B := 2 ^ u0
  let J0 := max (max u1 ((48 * M) ^ 6)) (max (48 * M * u1) (4 * M))
  refine ⟨B, J0, fun J hJ => ?_⟩
  have hJ_u1 : u1 ≤ J := Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)) hJ
  have hJ_48 : (48 * M) ^ 6 ≤ J := Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)) hJ
  have hJ_u1M : 48 * M * u1 ≤ J := Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hJ
  have hJ_4M : 4 * M ≤ J := Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hJ
  -- Bound `sumRangeR J (rhoShell B 0) ≤ ofNat J * (3 * ε)` via greedy tiling!
  have hrho_J : sumRangeR J (fun j => rhoShell B 0 j) ≤ ofNat J * (3 * ε) := by
    have hsp : J = u1 + (J - u1) := by omega
    conv => lhs; rw [hsp, sumRangeR_append]
    have hhead : sumRangeR u1 (fun j => rhoShell B 0 j) ≤ ofNat u1 * 2 := by
      rw [← sumRangeR_const]
      exact sumRangeR_le fun j _ => rhoShell_le_two B 0 j (by rw [Nat.pow_zero]; exact pow2_pos_ptb _)
    have htail := tiling_rhoShell_le hu1_min (le_of_lt hε_pos) hu1_bd (J - u1) u1 (Nat.le_refl u1)
    rw [show u1 + (J - u1) = J by omega] at htail
    have htail_le : sumRangeR (J - u1) (fun d => rhoShell B 0 (u1 + d)) ≤
        ofNat J * ε + ofNat (wMin J) * 2 :=
      le_trans htail (add_le_add (mul_le_mul_of_nonneg_right (ofNat_le_iff.mpr (by omega)) (le_of_lt hε_pos)) (le_refl _))
    have hu1_eps : ofNat u1 * 2 ≤ ofNat J * ε := by
      have hnat : u1 * 2 * (24 * M) ≤ J := by
        have hre : u1 * 2 * (24 * M) = 48 * M * u1 := by grind
        omega
      have hR := ofNat_le_iff.mpr hnat
      rw [ofNat_mul (u1 * 2) (24 * M), ofNat_mul u1 2] at hR
      have hm := mul_le_mul_of_nonneg_right hR (le_of_lt hε_pos)
      dsimp only [ε] at hm ⊢
      rw [mul_assoc (ofNat u1 * ofNat 2), mul_inv_cancel (ne_of_lt h24M_pos).symm, mul_one] at hm
      exact hm
    have hwMin_eps : ofNat (wMin J) * 2 ≤ ofNat J * ε := by
      have hr_ge : 48 * M ≤ root6 J := root6_ge_of_pow6_le hJ_48
      have ⟨hr_lo, _⟩ := root6_spec J
      have hnat : wMin J * 2 * (24 * M) ≤ J := by
        have h1 : wMin J * 2 * (24 * M) = (48 * M) * (root6 J) ^ 5 := by
          dsimp only [wMin]; grind
        have h2 : (48 * M) * (root6 J) ^ 5 ≤ root6 J * (root6 J) ^ 5 := Nat.mul_le_mul_right _ hr_ge
        have h3 : root6 J * (root6 J) ^ 5 = (root6 J) ^ 6 := by rw [Nat.pow_succ (root6 J) 5, Nat.mul_comm]
        omega
      have hR := ofNat_le_iff.mpr hnat
      rw [ofNat_mul (wMin J * 2) (24 * M), ofNat_mul (wMin J) 2] at hR
      have hm := mul_le_mul_of_nonneg_right hR (le_of_lt hε_pos)
      dsimp only [ε] at hm ⊢
      rw [mul_assoc (ofNat (wMin J) * ofNat 2), mul_inv_cancel (ne_of_lt h24M_pos).symm, mul_one] at hm
      exact hm
    have hcomb := add_le_add (le_trans hhead hu1_eps) (le_trans htail_le (add_le_add (le_refl _) hwMin_eps))
    have h3 : ofNat J * ε + (ofNat J * ε + ofNat J * ε) = ofNat J * (3 * ε) := by
      have h3e : (3 : EReal) = 1 + (1 + 1) := by grind
      rw [h3e, add_mul, add_mul, one_mul, mul_add, mul_add]
    rwa [h3] at hcomb
  -- Convert `rhoShell` bound → `oddLogNum` → `logNum (BadOrbit B) J` → `M * logNum ≤ J * 2^J`!
  have hlog_nat := logNum_badOrbit_le_two_oddLogNum B J
  have hlog_R : ofNat (logNum (BadOrbit B) J) ≤
      4 * ofNat (2 ^ J) * sumRangeR J (fun j => rhoShell B 0 j) + 2 * ofNat (2 ^ J) := by
    have h1 := ofNat_le_iff.mpr hlog_nat
    rw [ofNat_add, ofNat_mul 2 (oddLogNum B J), ofNat_mul 2 (2 ^ J)] at h1
    have h2 := mul_le_mul_of_nonneg_left (oddLogNum_le_two_rhoShell B J) (by grind : (0 : EReal) ≤ 2)
    have h4 : (2 : EReal) * (2 * ofNat (2 ^ J) * sumRangeR J (fun j => rhoShell B 0 j)) =
        4 * ofNat (2 ^ J) * sumRangeR J (fun j => rhoShell B 0 j) := by
      rw [← mul_assoc, ← mul_assoc]; congr 1; congr 1; grind
    rw [h4] at h2
    exact le_trans h1 (add_le_add h2 (le_refl _))
  have hterm1 : 4 * ofNat (2 ^ J) * sumRangeR J (fun j => rhoShell B 0 j) ≤
      ofNat (J * 2 ^ J) * (12 * ε) := by
    have hm := mul_le_mul_of_nonneg_left hrho_J (mul_nonneg (by grind : (0 : EReal) ≤ 4) (ofNat_nonneg (2 ^ J)))
    have heq : 4 * ofNat (2 ^ J) * (ofNat J * (3 * ε)) = ofNat (J * 2 ^ J) * (12 * ε) := by
      rw [ofNat_mul J (2 ^ J)]
      have hre : ∀ a b c : EReal, 4 * a * (b * (3 * c)) = b * a * (12 * c) := fun a b c => by grind
      exact hre (ofNat (2 ^ J)) (ofNat J) ε
    rwa [heq] at hm
  have hM_mul : ofNat (M * logNum (BadOrbit B) J) ≤ ofNat (J * 2 ^ J) := by
    rw [ofNat_mul M (logNum (BadOrbit B) J)]
    have hm := mul_le_mul_of_nonneg_left (le_trans hlog_R (add_le_add hterm1 (le_refl _))) (ofNat_nonneg M)
    rw [mul_add] at hm
    have hp1 : ofNat M * (ofNat (J * 2 ^ J) * (12 * ε)) = ofNat (J * 2 ^ J) * ((1 : EReal) / 2) := by
      dsimp only [ε]
      have h24 : ofNat (24 * M) = 2 * (12 * ofNat M) := by
        rw [show 24 * M = 2 * (12 * M) by omega, ofNat_mul 2 (12 * M), ofNat_mul 12 M]; rfl
      rw [h24, inv_mul_rev, div_eq_mul_inv, one_mul]
      have h12M_pos : (0 : EReal) < 12 * ofNat M := mul_pos (by grind) (ofNat_pos (by omega))
      have hcan := mul_inv_cancel (ne_of_lt h12M_pos).symm
      calc ofNat M * (ofNat (J * 2 ^ J) * (12 * (inv (12 * ofNat M) * inv 2)))
          = ofNat (J * 2 ^ J) * (((12 * ofNat M) * inv (12 * ofNat M)) * inv 2) := by
            rw [← mul_assoc (ofNat M), mul_comm (ofNat M) (ofNat (J * 2 ^ J)), mul_assoc (ofNat (J * 2 ^ J)),
                ← mul_assoc (ofNat M) 12, mul_comm (ofNat M) 12, ← mul_assoc (12 * ofNat M)]
        _ = ofNat (J * 2 ^ J) * inv 2 := by rw [hcan, one_mul]
    have hp2 : ofNat M * (2 * ofNat (2 ^ J)) ≤ ofNat (J * 2 ^ J) * ((1 : EReal) / 2) := by
      have hnat : 2 * (M * (2 * 2 ^ J)) ≤ J * 2 ^ J := by
        have hre : 2 * (M * (2 * 2 ^ J)) = (4 * M) * 2 ^ J := by grind
        rw [hre]; exact Nat.mul_le_mul_right (2 ^ J) hJ_4M
      have hR := ofNat_le_iff.mpr hnat
      rw [ofNat_mul 2 (M * (2 * 2 ^ J)), ofNat_mul M (2 * 2 ^ J), ofNat_mul 2 (2 ^ J)] at hR
      have hm2 := mul_le_mul_of_nonneg_right hR (le_of_lt (inv_pos (by grind : (0 : EReal) < 2)))
      have h2c := mul_inv_cancel (by grind : (2 : EReal) ≠ 0)
      rw [div_eq_mul_inv, one_mul]
      have h2eq : ofNat 2 = (2 : EReal) := rfl
      rw [h2eq] at hm2
      rw [mul_comm (2 : EReal), mul_assoc, h2c, mul_one] at hm2
      exact hm2
    have hhalf_sum : ofNat (J * 2 ^ J) * ((1 : EReal) / 2) + ofNat (J * 2 ^ J) * ((1 : EReal) / 2) =
        ofNat (J * 2 ^ J) := by
      rw [← mul_add, div_eq_mul_inv, one_mul]
      have h21 : inv (2 : EReal) + inv 2 = 2 * inv 2 := by
        have h2 : (2 : EReal) = 1 + 1 := by grind
        rw [h2, add_mul, one_mul]
      rw [h21, mul_inv_cancel (by grind : (2 : EReal) ≠ 0), mul_one]
    rw [hp1] at hm
    have hfin := add_le_add (le_refl (ofNat (J * 2 ^ J) * ((1 : EReal) / 2))) hp2
    rw [hhalf_sum] at hfin
    exact le_trans hm hfin
  exact ofNat_le_iff.mp hM_mul

/-- **Headline Theorem 2 (`dyadic_tv_summable_implies_tao_almost_bounded`)**:
    Dyadic 3-adic total-variation summability `DyadicTvSummable` of `syrProb` implies
    Tao's full almost-bounded Collatz orbit theorem (for every unbounded `f : Nat → Nat`). -/
theorem dyadic_tv_summable_implies_tao_almost_bounded (htv : DyadicTvSummable) :
    ∀ f : Nat → Nat, (∀ B, ∃ N0, ∀ n ≥ N0, B ≤ f n) →
      HasLogDensityZero (fun n => ∀ k, f n ≤ iter T k n) :=
  tao_arbitrary_growth_iff_uniform_tail.mpr (dyadic_tv_summable_implies_uniform_tail htv)

/-- **Headline Theorem 3 (`polylog_tv_decay_implies_tao_almost_bounded`)**:
    Even **logarithmic dyadic decay** `syrTV (2^j) (2^(j+1)) ≤ C / j^2`
    (i.e. `syrTV m (2 * m) ≤ C / (log₂ m)^2`, exponentially weaker than Tao's `m^{-A}`!)
    implies Tao's full almost-bounded Collatz orbit theorem! -/
theorem polylog_tv_decay_implies_tao_almost_bounded
    (h : ∃ C : EReal, 0 < C ∧ ∀ j : Nat, 1 ≤ j →
      ofNat (j * j) * syrTV (2 ^ j) (2 ^ (j + 1)) ≤ C) :
    ∀ f : Nat → Nat, (∀ B, ∃ N0, ∀ n ≥ N0, B ≤ f n) →
      HasLogDensityZero (fun n => ∀ k, f n ≤ iter T k n) :=
  dyadic_tv_summable_implies_tao_almost_bounded (polylog_tv_implies_dyadicTvSummable h)

/-- **Headline Theorem 4 (`dyadic_kl_summable_implies_tao_almost_bounded`)**:
    Pure Shannon-entropy criterion: `∑_j √(syrKL (2^(j+1)) - syrKL (2^j)) < ∞`
    implies Tao's full almost-bounded Collatz orbit theorem! -/
theorem dyadic_kl_summable_implies_tao_almost_bounded (hkl : DyadicKlSqrtSummable) :
    ∀ f : Nat → Nat, (∀ B, ∃ N0, ∀ n ≥ N0, B ≤ f n) →
      HasLogDensityZero (fun n => ∀ k, f n ≤ iter T k n) :=
  dyadic_tv_summable_implies_tao_almost_bounded (dyadicKlSqrt_implies_dyadicTvSummable hkl)

/-- **Headline Theorem 5 (`dyadic_tv_summable_implies_std_collatz_almost_bounded`)**:
    Exact standard-Collatz (`3n + 1`, `n / 2`) counterpart of Tao's almost-bounded orbit theorem:
    for every unbounded `f → ∞`, `{n : ∀ s, f n ≤ iter collatz s n}` has logarithmic density `0`! -/
theorem dyadic_tv_summable_implies_std_collatz_almost_bounded (htv : DyadicTvSummable) :
    ∀ f : Nat → Nat, (∀ B, ∃ N0, ∀ n ≥ N0, B ≤ f n) →
      HasLogDensityZero (fun n => ∀ s, f n ≤ iter collatz s n) := by
  intro f hf
  apply logDensityZero_mono _ (dyadic_tv_summable_implies_tao_almost_bounded htv f hf)
  intro n _ hstd k
  rw [← iter_collatz_eq_iter_T_exact k n]
  exact hstd (k + oddCount k n)

/-- **Quantitative Weighted-Prefix Shell Bound (`rhoShell_weighted_prefix_quantitative`)**:
    For EVERY `q0 ≥ 11`, with `u0 := 2 ^ (6 * q0)` and `M := 2 ^ (6 * q0 - 4)` (`16 * M = u0`),
    and EVERY `J ≥ u0`, the `syrDens M`-weighted prefix shell sum satisfies the fully explicit bound:
      `∑_{i < J} rhoShell (2 ^ u0) M i ≤ J * (24583 / 2^q0 + 3076 * ∑_{d < J} syrTV (2^(6*q0 - 5 + d)) (2^(6*q0 - 4 + d)))`! -/
theorem rhoShell_weighted_prefix_quantitative {q0 : Nat} (hq0 : 11 ≤ q0) (J : Nat)
    (hJ : 2 ^ (6 * q0) ≤ J) :
    sumRangeR J (fun i => rhoShell (2 ^ (2 ^ (6 * q0))) (2 ^ (6 * q0 - 4)) i) ≤
      ofNat J * (ofNat 24583 * inv (ofNat (2 ^ q0)) +
        ofNat 3076 * sumRangeR J (fun d => syrTV (2 ^ (6 * q0 - 5 + d)) (2 ^ (6 * q0 - 4 + d)))) := by
  let j0 := 6 * q0
  let u0 := 2 ^ j0
  let M := 2 ^ (6 * q0 - 4)
  have hu0_min : U_MIN ≤ u0 := by
    have h2q : 2048 ≤ 2 ^ q0 := Nat.le_trans (by decide : 2048 ≤ 2 ^ 11)
      (Nat.pow_le_pow_right (by decide : 0 < 2) hq0)
    have hpow : (2 ^ q0) ^ 6 = 2 ^ j0 := by rw [← Nat.pow_mul]; congr 1; dsimp only [j0]; omega
    dsimp only [U_MIN, R_MIN, u0]; rw [← hpow]; exact Nat.pow_le_pow_left h2q 6
  let baseErr : EReal := ofNat 5 * inv (ofNat (2 ^ q0))
  -- Step 1: Uniform tier-potential bound on `rho (2 ^ u0) (nMod u) u w` for all `u ≥ u0`!
  have hind : ∀ u, u0 ≤ u → ∀ w, wMin u ≤ w → w ≤ u / 256 →
      rho (2 ^ u0) (nMod u) u w ≤ tierPot j0 baseErr u := by
    intro u
    refine Nat.strongRecOn (motive := fun u => u0 ≤ u → ∀ w, wMin u ≤ w → w ≤ u / 256 →
        rho (2 ^ u0) (nMod u) u w ≤ tierPot j0 baseErr u) u ?_
    intro u ih hu_lo w hw_lo hw_hi
    by_cases hband : u ≤ u0 + u0 / 50
    · have hw1 : 1 ≤ w := by
        have hr_ge : 2048 ≤ root6 u := root6_ge_of_pow6_le (Nat.le_trans hu0_min hu_lo)
        have : 1 ≤ wMin u := Nat.pow_pos (by omega)
        omega
      have hbb := rho_base_band_le hu0_min hu_lo hband hw1 hw_hi
      have h2q_le_r : 2 ^ q0 ≤ root6 u := by
        have h1 := root6_pow2_ge (6 * q0)
        rw [show 6 * q0 / 6 = q0 by omega] at h1
        exact Nat.le_trans h1 (root6_mono hu_lo)
      have h2q_le_rr : 2 ^ q0 ≤ root6 u * root6 u := Nat.le_trans h2q_le_r (Nat.le_mul_self (root6 u))
      have hinv_le : inv (ofNat (root6 u * root6 u)) ≤ inv (ofNat (2 ^ q0)) :=
        inv_le_inv (ofNat_pos (pow2_pos_ptb q0)) (ofNat_le_iff.mpr h2q_le_rr)
      have hle_base : ofNat 5 / ofNat (root6 u * root6 u) ≤ baseErr := by
        rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hinv_le (ofNat_nonneg 5)
      exact le_trans (le_trans hbb hle_base) (tierPot_ge_base j0 baseErr u)
    · have hgt : u0 + u0 / 50 < u := Nat.lt_of_not_ge hband
      have hu_min : U_MIN ≤ u := Nat.le_trans hu0_min hu_lo
      have hpush := syr_step_algebra_le (B := 2 ^ u0) (n := nMod u) hu_min (Nat.le_refl _) hw_lo
      let j := log2Nat u
      have hj_ge : j0 ≤ j := by
        have := log2Nat_mono (pow2_pos_ptb j0) hu_lo; rwa [log2Nat_pow2] at this
      have hj_66 : 66 ≤ j := by dsimp only [j0] at hj_ge; omega
      let Mpot : EReal := tierPot j0 baseErr u - ofNat 8 * inv (ofNat (2 ^ (j / 6)))
      have hsub_bd : rho (2 ^ u0) (nMod u + kStep u) (u - sDrop (kStep u) - deltaA u - 1)
          (w + 2 * deltaA u + 2) ≤ Mpot := by
        apply window_split_bound Mpot hu0_min hgt hw_lo hw_hi
        intro ui wi hui_u0 hui_255 hui_789 hwi_lo hwi_hi
        have hui_lt : ui < u := by
          have hu1 : 1 ≤ u := by have := pow2_pos_ptb j0; omega
          omega
        have hih := ih ui hui_lt hui_u0 wi hwi_lo hwi_hi
        have hn1_le_n2 : nMod ui ≤ nMod u + kStep u := by
          have : ui / 16 ≤ u / 16 := Nat.div_le_div_right (by omega)
          dsimp only [nMod]; omega
        have h3n2 : 3 ^ (nMod u + kStep u) ≤ 2 ^ ui := by
          have h3 := pow3_le_pow2_double (nMod u + kStep u)
          have h16 := Nat.mul_div_le u 16
          have h40 := Nat.mul_div_le u 40
          have h789 : 789 * u ≤ 800 * ui + 799 := by
            have : 789 * u ≤ 800 * (789 * u / 800) + 799 := by omega
            omega
          have hu_big : 1000000 ≤ u := Nat.le_trans (by decide : 1000000 ≤ 2048 ^ 6) hu_min
          have hexp : 2 * (nMod u + kStep u) ≤ ui := by dsimp only [nMod, kStep]; omega
          exact Nat.le_trans h3 (Nat.pow_le_pow_right (by decide : 0 < 2) hexp)
        have hwi1 : 1 ≤ wi := by
          have hr_ge : 2048 ≤ root6 ui := root6_ge_of_pow6_le (Nat.le_trans hu0_min hui_u0)
          have : 1 ≤ wMin ui := Nat.pow_pos (by omega)
          omega
        have hmod := rho_mod_down_le (2 ^ u0) (nMod ui) (nMod u + kStep u) ui wi hn1_le_n2 h3n2 hwi1
        have ⟨hu_lo2, hu_hi2⟩ := log2Nat_spec u (by have := pow2_pos_ptb j0; omega)
        have hpow5 : 2 ^ j = 32 * 2 ^ (j - 5) := by
          have : 32 = 2 ^ 5 := by decide
          rw [this, ← Nat.pow_add]; congr 1; omega
        have hpow2 : 2 ^ (j + 1) = 8 * 2 ^ (j - 2) := by
          have : 8 = 2 ^ 3 := by decide
          rw [this, ← Nat.pow_add]; congr 1; omega
        have hbr_lo : 2 ^ (j - 5) ≤ nMod ui := by
          have h789 : 789 * u ≤ 800 * ui + 799 := by
            have : 789 * u ≤ 800 * (789 * u / 800) + 799 := by omega
            omega
          have h16i : ui ≤ 16 * (ui / 16) + 15 := by omega
          have hu_big : 1000000 ≤ u := Nat.le_trans (by decide : 1000000 ≤ 2048 ^ 6) hu_min
          dsimp only [nMod, j] at hpow5 hu_lo2 ⊢; omega
        have hbr_hi : nMod u + kStep u ≤ 2 ^ (j - 2) := by
          have h16 := Nat.mul_div_le u 16
          have h40 := Nat.mul_div_le u 40
          dsimp only [nMod, kStep, j] at hpow2 hu_hi2 ⊢; omega
        have htv_br := syrTV_le_two_of_bracket hbr_lo hn1_le_n2 hbr_hi
        have htri1 := syrTV_triangle (a := 2 ^ (j - 5)) (b := 2 ^ (j - 4)) (c := 2 ^ (j - 2))
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
        have htri2 := syrTV_triangle (a := 2 ^ (j - 4)) (b := 2 ^ (j - 3)) (c := 2 ^ (j - 2))
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
        have htv_le_blk : 2 * syrTV (nMod ui) (nMod u + kStep u) ≤ 4 * tvBlock j := by
          have h1 : syrTV (2 ^ (j - 5)) (2 ^ (j - 2)) ≤ tvBlock j := by
            unfold tvBlock
            have hadd := add_le_add (le_refl (syrTV (2 ^ (j - 5)) (2 ^ (j - 4)))) htri2
            rw [← add_assoc] at hadd; exact le_trans htri1 hadd
          have hm1 := mul_le_mul_of_nonneg_left (le_trans htv_br (mul_le_mul_of_nonneg_left h1 (by grind : (0 : EReal) ≤ 2))) (by grind : (0 : EReal) ≤ 2)
          have h4eq : (2 : EReal) * (2 * tvBlock j) = 4 * tvBlock j := by rw [← mul_assoc]; congr 1; grind
          rwa [h4eq] at hm1
        have hpot_drop := tierPot_step_le (j0 := j0) (baseErr := baseErr) (by dsimp only [j0]; omega) hui_u0 hui_255
        have hcomb1 : rho (2 ^ u0) (nMod u + kStep u) ui wi ≤ tierPot j0 baseErr ui + 4 * tvBlock j :=
          le_trans hmod (add_le_add hih htv_le_blk)
        have hsc : stepCost j = 4 * tvBlock j + ofNat 8 * inv (ofNat (2 ^ (j / 6))) := rfl
        dsimp only [Mpot]; rw [hsc] at hpot_drop
        clear hpush hih hmod htv_br htri1 htri2 htv_le_blk hbr_lo hbr_hi hpow5 hpow2 h3n2 hn1_le_n2 hu_lo2 hu_hi2 hsc
        grind
      have hadd := add_le_add hsub_bd (le_refl (ofNat 8 * inv (ofNat (2 ^ (j / 6)))))
      have hcan : Mpot + ofNat 8 * inv (ofNat (2 ^ (j / 6))) = tierPot j0 baseErr u := by dsimp only [Mpot]; grind
      rw [hcan] at hadd
      exact le_trans hpush hadd
  -- Step 2: Uniform bound `rho (2 ^ u0) M u w ≤ E_tot` for ALL `u0 ≤ u ≤ J` via `rho_mod_up_le`!
  let tvSum : EReal := sumRangeR J (fun d => syrTV (2 ^ (6 * q0 - 5 + d)) (2 ^ (6 * q0 - 4 + d)))
  let E_tot : EReal := ofNat 24581 * inv (ofNat (2 ^ q0)) + ofNat 3076 * tvSum
  have hEtot_nn : 0 ≤ E_tot :=
    ptb_add_nonneg (mul_nonneg (ofNat_nonneg _) (inv_nonneg (ofNat_nonneg _)))
      (mul_nonneg (ofNat_nonneg _) (sumRangeR_nonneg fun _ _ => syrTV_nonneg _ _))
  have htv_tri_sum : ∀ (a D : Nat),
      syrTV (2 ^ a) (2 ^ (a + D)) ≤ sumRangeR D (fun d => syrTV (2 ^ (a + d)) (2 ^ (a + d + 1))) := by
    intro a D; induction D with
    | zero => rw [Nat.add_zero, syrTV_self, sumRangeR_zero]; exact le_refl 0
    | succ D ihD =>
      rw [sumRangeR_succ]
      have htri := syrTV_triangle (a := 2 ^ a) (b := 2 ^ (a + D)) (c := 2 ^ (a + (D + 1)))
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
      rw [show a + (D + 1) = a + D + 1 by omega] at htri ⊢
      exact le_trans htri (add_le_add ihD (le_refl _))
  have hrho_M : ∀ u, u0 ≤ u → u ≤ J → ∀ w, wMin u ≤ w → w ≤ u / 256 →
      rho (2 ^ u0) M u w ≤ E_tot := by
    intro u hu_lo hu_J w hw_lo hw_hi
    have hM_le_nMod : M ≤ nMod u := by
      have h16M : 16 * M = u0 := by
        dsimp only [M, u0, j0]
        have : (16 : Nat) = 2 ^ 4 := by decide
        rw [this, ← Nat.pow_add]; congr 1; omega
      dsimp only [nMod]; omega
    have h3nMod : 3 ^ nMod u ≤ 2 ^ u := by
      have h3 := pow3_le_pow2_double (nMod u)
      have h16 := Nat.mul_div_le u 16
      exact Nat.le_trans h3 (Nat.pow_le_pow_right (by decide : 0 < 2) (by dsimp only [nMod] at h16 ⊢; omega))
    have hw1 : 1 ≤ w := by
      have hr_ge : 2048 ≤ root6 u := root6_ge_of_pow6_le (Nat.le_trans hu0_min hu_lo)
      have : 1 ≤ wMin u := Nat.pow_pos (by omega)
      omega
    have hmod := rho_mod_up_le (2 ^ u0) M (nMod u) u w hM_le_nMod h3nMod hw1
    have hmain := le_trans (hind u hu_lo w hw_lo hw_hi) (tierPot_le_global (q0 := q0) (u := u) (baseErr := baseErr) hq0 hu_lo)
    -- Bound `log2Nat u - j0 + 3 ≤ J` so the dyadic TV sum is `≤ tvSum`!
    have hlen_le_J : log2Nat u - j0 + 3 ≤ J := by
      have hu_pos : 1 ≤ u := Nat.le_trans (pow2_pos_ptb j0) hu_lo
      have hlt : log2Nat u ≤ u := by
        have h1 := (log2Nat_spec u hu_pos).1
        have h2 := le_two_pow_ptb (log2Nat u)
        omega
      dsimp only [j0]; omega
    have htv_sub : sumRangeR (log2Nat u - j0 + 3) (fun d => syrTV (2 ^ (j0 - 5 + d)) (2 ^ (j0 - 5 + d + 1))) ≤ tvSum := by
      have hcon : sumRangeR (log2Nat u - j0 + 3) (fun d => syrTV (2 ^ (j0 - 5 + d)) (2 ^ (j0 - 5 + d + 1))) =
          sumRangeR (log2Nat u - j0 + 3) (fun d => syrTV (2 ^ (6 * q0 - 5 + d)) (2 ^ (6 * q0 - 4 + d))) :=
        sumRangeR_congr fun d _ => by congr 1 <;> congr 1 <;> dsimp only [j0] <;> omega
      rw [hcon]
      dsimp only [tvSum]
      have hsp : J = (log2Nat u - j0 + 3) + (J - (log2Nat u - j0 + 3)) := by omega
      conv => rhs; rw [hsp, sumRangeR_append]
      have hnn := sumRangeR_nonneg (n := J - (log2Nat u - j0 + 3))
        (f := fun d => syrTV (2 ^ (6 * q0 - 5 + (log2Nat u - j0 + 3 + d))) (2 ^ (6 * q0 - 4 + (log2Nat u - j0 + 3 + d))))
        (fun _ _ => syrTV_nonneg _ _)
      have hadd := add_le_add (le_refl (sumRangeR (log2Nat u - j0 + 3) (fun d => syrTV (2 ^ (6 * q0 - 5 + d)) (2 ^ (6 * q0 - 4 + d))))) hnn
      rwa [add_zero] at hadd
    -- Bound `2 * syrTV M (nMod u) ≤ 4 * tvSum`!
    have htv_M : 2 * syrTV M (nMod u) ≤ 4 * tvSum := by
      have hu_pos : 1 ≤ u := Nat.le_trans (pow2_pos_ptb j0) hu_lo
      have hlu_ge : j0 ≤ log2Nat u := by
        have := log2Nat_mono (pow2_pos_ptb j0) hu_lo; rwa [log2Nat_pow2] at this
      have hbr_lo : 2 ^ (j0 - 5) ≤ M := Nat.pow_le_pow_right (by decide : 0 < 2) (by dsimp only [j0]; omega)
      have hbr_hi : nMod u ≤ 2 ^ (j0 - 5 + (log2Nat u - j0 + 3)) := by
        have hlt := (log2Nat_spec u hu_pos).2
        have hexp : j0 - 5 + (log2Nat u - j0 + 3) = log2Nat u - 2 := by dsimp only [j0] at hlu_ge ⊢; omega
        rw [hexp]
        have hpow : 2 ^ (log2Nat u + 1) = 8 * 2 ^ (log2Nat u - 2) := by
          have : (8 : Nat) = 2 ^ 3 := by decide
          rw [this, ← Nat.pow_add]; congr 1; dsimp only [j0] at hlu_ge; omega
        dsimp only [nMod]; omega
      have hbr := syrTV_le_two_of_bracket hbr_lo hM_le_nMod hbr_hi
      have htri := htv_tri_sum (j0 - 5) (log2Nat u - j0 + 3)
      have h1 := le_trans hbr (mul_le_mul_of_nonneg_left (le_trans htri htv_sub) (by grind : (0 : EReal) ≤ 2))
      have h2 := mul_le_mul_of_nonneg_left h1 (by grind : (0 : EReal) ≤ 2)
      have h4 : (2 : EReal) * (2 * tvSum) = 4 * tvSum := by rw [← mul_assoc]; congr 1; grind
      rwa [h4] at h2
    have hcomb := le_trans hmod (add_le_add hmain htv_M)
    have h3072 := mul_le_mul_of_nonneg_left htv_sub (ofNat_nonneg 3072)
    have h24581 : baseErr + ofNat 24576 * inv (ofNat (2 ^ q0)) = ofNat 24581 * inv (ofNat (2 ^ q0)) := by
      dsimp only [baseErr]; rw [← add_mul, ← ofNat_add]
    have h3076 : ofNat 3072 * tvSum + 4 * tvSum = ofNat 3076 * tvSum := by
      have h4e : (4 : EReal) = ofNat 4 := rfl
      rw [h4e, ← add_mul, ← ofNat_add]
    dsimp only [E_tot]; grind
  -- Step 3: `rhoShell (2 ^ u0) M i = 0` for all `i < u0`, and greedy tiling covers `[u0, J)`!
  have hzero_head : sumRangeR u0 (fun i => rhoShell (2 ^ u0) M i) = 0 := by
    have hz : sumRangeR u0 (fun i => rhoShell (2 ^ u0) M i) = sumRangeR u0 (fun _ => 0) :=
      sumRangeR_congr fun i hi => by
        unfold rhoShell
        have hz2 : sumRangeR (2 ^ i) (fun d =>
              if (2 ^ i + d) % 2 = 1 ∧ BadOrbit (2 ^ u0) (2 ^ i + d) then
                syrDens M (2 ^ i + d) * inv (ofNat (2 ^ i + d)) else 0) =
            sumRangeR (2 ^ i) (fun _ => 0) :=
          sumRangeR_congr fun d hd => by
            have hlt : 2 ^ i + d < 2 ^ u0 := by
              have h1 : 2 ^ i + d < 2 ^ (i + 1) := by rw [Nat.pow_succ]; omega
              exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
            have hnot : ¬ ((2 ^ i + d) % 2 = 1 ∧ BadOrbit (2 ^ u0) (2 ^ i + d)) := fun h => by
              have h0 := h.2 0; simp only [iter] at h0; omega
            exact ptb_if_neg hnot
        rw [hz2, sumRangeR_zero_fn]
    rw [hz, sumRangeR_zero_fn]
  have htile : ∀ D u, u0 ≤ u → u + D ≤ J →
      sumRangeR D (fun d => rhoShell (2 ^ u0) M (u + d)) ≤ ofNat D * E_tot + ofNat (wMin (u + D)) * 2 := by
    intro D
    refine Nat.strongRecOn (motive := fun D => ∀ u, u0 ≤ u → u + D ≤ J →
        sumRangeR D (fun d => rhoShell (2 ^ u0) M (u + d)) ≤ ofNat D * E_tot + ofNat (wMin (u + D)) * 2) D ?_
    intro D ih u hu huDJ
    have h3M_le : ∀ v, u0 ≤ v → 3 ^ M ≤ 2 ^ v := fun v hv => by
      have h3 := pow3_le_pow2_double M
      have h2M : 2 * M ≤ u0 := by
        dsimp only [M, u0, j0]
        have : (2 : Nat) = 2 ^ 1 := rfl
        rw [this, ← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      exact Nat.le_trans h3 (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
    by_cases hlt : D < wMin u
    · have hsum : sumRangeR D (fun d => rhoShell (2 ^ u0) M (u + d)) ≤ ofNat D * 2 := by
        rw [← sumRangeR_const]
        exact sumRangeR_le fun d _ => rhoShell_le_two (2 ^ u0) M (u + d) (h3M_le (u + d) (by omega))
      have hw_le : D ≤ wMin (u + D) :=
        Nat.le_trans (by dsimp only [wMin] at hlt; omega)
          (Nat.pow_le_pow_left (root6_mono (by omega : u ≤ u + D)) 5)
      have h2 : ofNat D * 2 ≤ ofNat (wMin (u + D)) * 2 :=
        mul_le_mul_of_nonneg_right (ofNat_le_iff.mpr hw_le) (by grind)
      have hnn : 0 ≤ ofNat D * E_tot := mul_nonneg (ofNat_nonneg D) hEtot_nn
      have hadd := add_le_add hnn (le_trans hsum h2)
      rwa [zero_add] at hadd
    · have hge : wMin u ≤ D := Nat.le_of_not_lt hlt
      let w := wMin u
      have hr_ge : 2048 ≤ root6 u := root6_ge_of_pow6_le (Nat.le_trans hu0_min hu)
      have ⟨hr_lo, _⟩ := root6_spec u
      have hw_pos : 1 ≤ w := Nat.pow_pos (by omega)
      have hw_hi : w ≤ u / 256 := by
        have h1 : 2048 * (root6 u) ^ 5 ≤ root6 u * (root6 u) ^ 5 := Nat.mul_le_mul_right _ hr_ge
        have h2 : root6 u * (root6 u) ^ 5 = (root6 u) ^ 6 := by rw [Nat.pow_succ (root6 u) 5, Nat.mul_comm]
        have h256 : u ≤ 256 * (u / 256) + 255 := by omega
        dsimp only [w, wMin]; omega
      have hfirst : sumRangeR w (fun d => rhoShell (2 ^ u0) M (u + d)) ≤ ofNat w * E_tot := by
        have hrho := hrho_M u hu (by omega) w (Nat.le_refl _) hw_hi
        unfold rho at hrho
        have hwR_pos : (0 : EReal) < ofNat w := ofNat_pos (by omega)
        have hm := mul_le_mul_of_nonneg_left hrho (le_of_lt hwR_pos)
        rw [← mul_assoc, mul_inv_cancel (ne_of_lt hwR_pos).symm, one_mul] at hm
        exact hm
      have hsp : D = w + (D - w) := by omega
      have hrest := ih (D - w) (by omega) (u + w) (by omega) (by omega)
      rw [show u + w + (D - w) = u + D by omega] at hrest
      have hcongr : sumRangeR (D - w) (fun d => rhoShell (2 ^ u0) M (u + (w + d))) =
          sumRangeR (D - w) (fun d => rhoShell (2 ^ u0) M (u + w + d)) :=
        sumRangeR_congr fun d _ => by congr 1; omega
      conv => lhs; rw [hsp, sumRangeR_append]
      rw [hcongr]
      have hcomb := add_le_add hfirst hrest
      rw [← add_assoc, ← add_mul, ← ofNat_add, ← hsp] at hcomb
      exact hcomb
  -- Combine head (`= 0`) + tiled tail (`≤ (J - u0) * E_tot + 2 * wMin J`) and bound `2 * wMin J ≤ 2 * J / 2^q0`!
  have hsp : J = u0 + (J - u0) := by dsimp only [u0, j0]; omega
  conv => lhs; rw [hsp, sumRangeR_append]
  rw [hzero_head, zero_add]
  have ht := htile (J - u0) u0 (Nat.le_refl u0) (by omega)
  rw [← hsp] at ht
  have hwMin_le : ofNat (wMin J) * 2 ≤ ofNat J * (ofNat 2 * inv (ofNat (2 ^ q0))) := by
    have hr_ge : 2 ^ q0 ≤ root6 J := by
      have h1 := root6_pow2_ge (6 * q0)
      rw [show 6 * q0 / 6 = q0 by omega] at h1
      exact Nat.le_trans h1 (root6_mono hJ)
    have ⟨hr_lo, _⟩ := root6_spec J
    have hnat : wMin J * 2 ^ q0 ≤ J := by
      have h1 : (root6 J) ^ 5 * 2 ^ q0 ≤ (root6 J) ^ 5 * root6 J := Nat.mul_le_mul_left _ hr_ge
      have h2 : (root6 J) ^ 5 * root6 J = (root6 J) ^ 6 := rfl
      dsimp only [wMin]; omega
    have hR := ofNat_le_iff.mpr hnat
    rw [ofNat_mul] at hR
    have h2qp : (0 : EReal) < ofNat (2 ^ q0) := ofNat_pos (pow2_pos_ptb q0)
    have hc := mul_inv_cancel (ne_of_lt h2qp).symm
    have hm := mul_le_mul_of_nonneg_right hR (inv_nonneg (le_of_lt h2qp))
    have hm2 := mul_le_mul_of_nonneg_right hm (by grind : (0 : EReal) ≤ 2)
    have h2e : ofNat 2 = (2 : EReal) := rfl
    rw [h2e]; grind
  have hD_le : ofNat (J - u0) * E_tot ≤ ofNat J * E_tot :=
    mul_le_mul_of_nonneg_right (ofNat_le_iff.mpr (by omega)) hEtot_nn
  have hcomb := le_trans ht (add_le_add hD_le hwMin_le)
  have h24583 : ofNat 24581 * inv (ofNat (2 ^ q0)) + ofNat 2 * inv (ofNat (2 ^ q0)) =
      ofNat 24583 * inv (ofNat (2 ^ q0)) := by rw [← add_mul, ← ofNat_add]
  dsimp only [E_tot, tvSum] at hcomb ⊢
  grind

end CollatzMoonshot

