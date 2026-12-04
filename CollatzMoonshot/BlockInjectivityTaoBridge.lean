import CollatzMoonshot.Basic
import CollatzMoonshot.DensityZero
import CollatzMoonshot.ElemReal
import CollatzMoonshot.ElemTrig
import CollatzMoonshot.FixedShiftSyracuseShell
import CollatzMoonshot.LogDensityTransport
import CollatzMoonshot.PureTvTaoBridge
import CollatzMoonshot.SyracuseEntropyCore
import CollatzMoonshot.SyracuseFourierDecay

/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

Module: CollatzMoonshot.BlockInjectivityTaoBridge
Pure core Lean 4 (zero Mathlib, zero sorry, zero native_decide, zero custom axioms,
zero set_option overrides).

**EXACT 2-ADIC BLOCK POLYNOMIAL INJECTIVITY, MULTI-BLOCK FOURIER FACTORIZATION,
UNCONDITIONAL QUANTITATIVE TV MASTER INEQUALITY, AND BREAKING THE NAIVE `1/3` PARSEVAL
BARRIER INTO TAO'S ALMOST-BOUNDED COLLATZ ORBITS THEOREM**

Introduces a completely original, elementary 2-adic block-conditioning engine that breaks
the naive `3^n` Parseval barrier (`normSq (syrFourier n ξ) ≪ (1/3)^n`) all the way up to
the sharp 2-adic injectivity threshold `(2/3)^(log₂ 3) ≈ 0.52605` (in particular covering
`normSq (syrFourier n ξ) ≤ C * (1/2)^n`, strictly beyond naive Parseval!), directly into
`DyadicTvSummable` and Tao's almost-bounded Collatz orbits theorem.

## Headline Results
1. **Exact 2-Adic Block Polynomial Injectivity (`blockPolysBot_mod_pow2_nodup`)**:
   For every `k, M : Nat`, the `C(M, k)` Collatz block polynomials
     `Y(w) = ∑_{j=0}^{k-1} 3^j * 2^{w_j}` (`0 ≤ w_{k-1} < ... < w_0 < M`)
   are **100% pairwise distinct modulo `2^M`** (proved in pure `Nat` via lowest-bit parity
   splitting), and coincide as multisets with the top-bit Pascal recursion `blockPolysTop`.

2. **Exact Multi-Block 2-Adic Injectivity (`multiBlockPolys_mod_pow2_nodup`)**:
   For any block size `d ≥ 1` and any sequence of block shifts `ds = [Δ₁, ..., Δ_s]` (`1 ≤ Δ_k`)
   with total shift `A = ∑ Δ_k`, the `∏ C(Δ_k - 1, d - 1)` multi-block integers `multiBlockPolys d ds`
   are **pairwise distinct modulo `2^A`** (and hence pairwise distinct in `Nat`), and satisfy the
   exact sharp size bound `w ≤ (3^(s * d) - 2^(s * d)) * 2^(A - s * d)` whenever `∀ Δ ∈ ds, d ≤ Δ`.

3. **Exact Multi-Block Fourier Factorization & Conditional Shell `L²` Bound
   (`dft_syrBlockMeasure_normSq_eq`, `syrBlockMeasure_shellL1_sq_le`)**:
   For the exact `s`-block fixed-shift Syracuse measure `syrBlockMeasure n0 d ds` on `ℤ/3^Nℤ`
   (`N = n0 + s * d`), its DFT factors identically as
     `normSq (dft (3^N) (syrBlockMeasure n0 d ds) ξ) = normSq (syrFourier n0 (inv2^A * ξ)) * normSq (∑_{w ∈ W} eChar (3^N) (2 * inv2^A * ξ * w))`,
   and whenever `∀ w ∈ multiBlockPolys d ds, w < 3^N`, finite Parseval yields the exact zero-collision bound
     `(shellL1 (N - 1) (syrBlockMeasure n0 d ds))^2 ≤ Φ * 3^N * ∏ C(Δ_k - 1, d - 1)`.

4. **Unconditional Quantitative Block-Injectivity TV Master Inequality
   (`blockInjectivity_tv_master`)**:
   Combines the exact multi-block sub-measure decomposition, exact finite negative-binomial/binomial
   tail identity `∑_{r=d}^R C(r-1, d-1) 2^{-r} + 2^{-R} ∑_{j<d} C(R, j) = 1`, pure-rational
   two-sided Chernoff bounds, and Cauchy-Schwarz with `x = 1/2` quarter-power splitting to bound
   `syrTV (N - 1) N` directly from `Φ = max_{3 ∤ η} normSq (syrFourier n0 η)`.

5. **Breaking the Naive `1/3` Parseval Barrier into Tao's Almost-Bounded Orbits Theorem
   (`pointwise_fourier_past_parseval_implies_tao_almost_bounded`,
    `half_pointwise_fourier_implies_tao_almost_bounded`)**:
   For EVERY rational ratio `p / q > log₃ 2` (`2^q < 3^p`) and EVERY `γ ≥ 0` with
   `γ^p * 3^(p + q) < 4^q` (approaching `(2/3)^(log₂ 3) ≈ 0.52605`, strictly breaking naive
   Parseval `γ < 1/3 ≈ 0.3333` and covering `γ = 1/2` at `p = 2, q = 3`), uniform pointwise
   Fourier decay `normSq (syrFourier n ξ) ≤ C * γ^n` unconditionally implies exponential
   `syrTV` decay, `DyadicTvSummable`, and Tao's full almost-bounded Collatz orbits theorem
   (for both `T` and standard `collatz`).
-/


namespace CollatzMoonshot
namespace BlockInjectivityTaoBridge

open EReal
open ElemTrig
open ElemTrig.EComplex
open SyracuseEntropy
open SyracuseFourierDecay
open FixedShiftSyracuseShell

/-! ### Part 0: Elementary `Nat`, `EReal`, `EComplex`, and `List` Helpers -/

private theorem pow2_pos_bi (n : Nat) : 0 < 2 ^ n := Nat.pow_pos (by decide : 0 < 2)
private theorem pow3_pos_bi (n : Nat) : 0 < 3 ^ n := Nat.pow_pos (by decide : 0 < 3)

private theorem pow3_odd_bi (n : Nat) : 3 ^ n % 2 = 1 := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ]; omega

private theorem pow_nonneg_bi {x : EReal} (hx : 0 ≤ x) (n : Nat) : 0 ≤ x ^ n := by
  induction n with
  | zero => exact le_of_lt zero_lt_one
  | succ n ih => exact mul_nonneg ih hx

private theorem pow_pos_bi {x : EReal} (hx : 0 < x) (n : Nat) : 0 < x ^ n := by
  induction n with
  | zero => exact zero_lt_one
  | succ n ih => exact mul_pos ih hx

private theorem pow_le_pow_bi {x y : EReal} (hx : 0 ≤ x) (hxy : x ≤ y) (n : Nat) :
    x ^ n ≤ y ^ n := by
  induction n with
  | zero => exact le_refl 1
  | succ n ih =>
    have hy : 0 ≤ y := le_trans hx hxy
    exact le_trans (mul_le_mul_of_nonneg_right ih hx)
      (mul_le_mul_of_nonneg_left hxy (pow_nonneg_bi hy n))

private theorem pow_add_bi (x : EReal) (a b : Nat) : x ^ (a + b) = x ^ a * x ^ b := by
  induction b with
  | zero => rw [Nat.add_zero]; exact (EReal.mul_one _).symm
  | succ b ih =>
    rw [Nat.add_succ]; change x ^ (a + b) * x = x ^ a * (x ^ b * x)
    rw [ih, EReal.mul_assoc]

private theorem pow_mul_bi (x : EReal) (a b : Nat) : x ^ (a * b) = (x ^ a) ^ b := by
  induction b with
  | zero => rw [Nat.mul_zero]; rfl
  | succ b ih => rw [Nat.mul_succ, pow_add_bi, ih]; rfl

private theorem mul_pow_bi (x y : EReal) (n : Nat) : (x * y) ^ n = x ^ n * y ^ n := by
  induction n with
  | zero => exact (EReal.mul_one 1).symm
  | succ n ih => change (x * y) ^ n * (x * y) = (x ^ n * x) * (y ^ n * y); rw [ih]; grind

private theorem one_pow_bi (n : Nat) : (1 : EReal) ^ n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => change (1 : EReal) ^ n * 1 = 1; rw [ih, EReal.mul_one]

private theorem ofNat_pow_bi (a n : Nat) : ofNat (a ^ n) = (ofNat a) ^ n := by
  induction n with
  | zero => exact ofNat_one
  | succ n ih => rw [Nat.pow_succ, ofNat_mul, ih]; rfl

private theorem div_pow_bi {x y : EReal} (_hy : y ≠ 0) (n : Nat) : (x / y) ^ n = x ^ n / y ^ n := by
  induction n with
  | zero =>
    have h1 : (1 : EReal) / 1 = 1 := by
      have hc := mul_inv_cancel (x := (1 : EReal)) (by grind)
      rw [div_eq_mul_inv]; grind
    exact h1.symm
  | succ n ih =>
    change (x / y) ^ n * (x / y) = (x ^ n * x) / (y ^ n * y)
    rw [ih, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, inv_mul_rev]
    grind

private theorem inv_pow_bi {x : EReal} (hx : x ≠ 0) (n : Nat) : (inv x) ^ n = inv (x ^ n) := by
  have h := div_pow_bi (x := (1 : EReal)) hx n
  rw [one_pow_bi] at h
  simp only [div_eq_mul_inv, EReal.one_mul] at h
  exact h

/-- `List` sum into `EComplex`. -/
noncomputable def sumListC : List Nat → (Nat → EComplex) → EComplex
  | [], _ => 0
  | x :: xs, f => f x + sumListC xs f

theorem sumListC_nil (f : Nat → EComplex) : sumListC [] f = 0 := rfl

theorem sumListC_cons (x : Nat) (xs : List Nat) (f : Nat → EComplex) :
    sumListC (x :: xs) f = f x + sumListC xs f := rfl

theorem sumListC_append (xs ys : List Nat) (f : Nat → EComplex) :
    sumListC (xs ++ ys) f = sumListC xs f + sumListC ys f := by
  induction xs with
  | nil => exact (EComplex.zero_add _).symm
  | cons x xs ih =>
    simp only [List.cons_append, sumListC_cons, ih, EComplex.add_assoc]

theorem sumListC_map (xs : List Nat) (g : Nat → Nat) (f : Nat → EComplex) :
    sumListC (xs.map g) f = sumListC xs (fun x => f (g x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, sumListC_cons, ih]

theorem sumListC_congr {xs : List Nat} {f g : Nat → EComplex} (h : ∀ x ∈ xs, f x = g x) :
    sumListC xs f = sumListC xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumListC_cons]
    rw [h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem sumListC_mul_left (c : EComplex) (xs : List Nat) (f : Nat → EComplex) :
    c * sumListC xs f = sumListC xs (fun x => c * f x) := by
  induction xs with
  | nil => exact EComplex.mul_zero c
  | cons x xs ih => simp only [sumListC_cons, EComplex.mul_add, ih]

theorem sumListC_mul_right (xs : List Nat) (f : Nat → EComplex) (c : EComplex) :
    sumListC xs f * c = sumListC xs (fun x => f x * c) := by
  induction xs with
  | nil => exact EComplex.zero_mul c
  | cons x xs ih => simp only [sumListC_cons, EComplex.add_mul, ih]

theorem sumListC_flatMap (xs : List Nat) (g : Nat → List Nat) (f : Nat → EComplex) :
    sumListC (xs.flatMap g) f = sumListC xs (fun x => sumListC (g x) f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons, sumListC_append, sumListC_cons, ih]

/-- `List` sum into `EReal`. -/
noncomputable def sumListR : List Nat → (Nat → EReal) → EReal
  | [], _ => 0
  | x :: xs, f => f x + sumListR xs f

theorem sumListR_append (xs ys : List Nat) (f : Nat → EReal) :
    sumListR (xs ++ ys) f = sumListR xs f + sumListR ys f := by
  induction xs with
  | nil => exact (EReal.zero_add _).symm
  | cons x xs ih => simp only [List.cons_append, sumListR, ih, EReal.add_assoc]

theorem sumListR_map (xs : List Nat) (g : Nat → Nat) (f : Nat → EReal) :
    sumListR (xs.map g) f = sumListR xs (fun x => f (g x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, sumListR, ih]

theorem sumListR_const (xs : List Nat) (c : EReal) :
    sumListR xs (fun _ => c) = ofNat xs.length * c := by
  induction xs with
  | nil => simp [sumListR, ofNat_zero, EReal.zero_mul]
  | cons _ xs ih =>
    simp only [sumListR, List.length_cons, ih, ofNat_add, ofNat_one, EReal.add_mul, EReal.one_mul, EReal.add_comm]

theorem sumListR_congr {xs : List Nat} {f g : Nat → EReal} (h : ∀ x ∈ xs, f x = g x) :
    sumListR xs f = sumListR xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumListR]
    rw [h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

/-- Pure-`Nat` count of elements in a list matching a predicate. -/
def countPList (xs : List Nat) (p : Nat → Bool) : Nat :=
  (xs.filter p).length

/-- Pairwise distinctness of a `List Nat` (pure core Lean 4, zero Mathlib). -/
def ListNodup : List Nat → Prop
  | [] => True
  | x :: xs => x ∉ xs ∧ ListNodup xs

theorem listNodup_append {xs ys : List Nat}
    (hx : ListNodup xs) (hy : ListNodup ys) (hdisj : ∀ a ∈ xs, a ∉ ys) :
    ListNodup (xs ++ ys) := by
  induction xs with
  | nil => exact hy
  | cons x xs ih =>
    simp only [List.cons_append, ListNodup]
    refine ⟨fun hmem => ?_, ih hx.2 (fun a ha => hdisj a (List.mem_cons_of_mem x ha))⟩
    rcases List.mem_append.mp hmem with h1 | h2
    · exact hx.1 h1
    · exact hdisj x (List.mem_cons_self ..) h2

theorem listNodup_map_inj {xs : List Nat} {g : Nat → Nat}
    (hx : ListNodup xs) (hinj : ∀ a ∈ xs, ∀ b ∈ xs, g a = g b → a = b) :
    ListNodup (xs.map g) := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    simp only [List.map_cons, ListNodup]
    refine ⟨fun hmem => ?_,
      ih hx.2 (fun a ha b hb h => hinj a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb) h)⟩
    rcases List.mem_map.mp hmem with ⟨y, hy, hgy⟩
    have hxy : y = x := hinj y (List.mem_cons_of_mem x hy) x (List.mem_cons_self ..) hgy
    subst hxy
    exact hx.1 hy

theorem countPList_eq_zero_of_not_mem {xs : List Nat} {r : Nat} (h : r ∉ xs) :
    countPList xs (fun y => y == r) = 0 := by
  unfold countPList
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hne : (x == r) = false := by
      cases hbeq : (x == r) with
      | false => rfl
      | true =>
        have heq : x = r := beq_iff_eq.mp hbeq
        subst heq
        exact False.elim (h (List.mem_cons_self ..))
    simp only [List.filter_cons, hne, Bool.false_eq_true, ↓reduceIte]
    exact ih (fun hm => h (List.mem_cons_of_mem x hm))

theorem countPList_le_one_of_nodup {xs : List Nat} (hnd : ListNodup xs) (r : Nat) :
    countPList xs (fun y => y == r) ≤ 1 := by
  induction xs with
  | nil => exact Nat.zero_le 1
  | cons x xs ih =>
    unfold countPList
    cases hbeq : (x == r) with
    | false =>
      simp only [List.filter_cons, hbeq, Bool.false_eq_true, ↓reduceIte]
      exact ih hnd.2
    | true =>
      have heq : x = r := beq_iff_eq.mp hbeq
      subst heq
      simp only [List.filter_cons, hbeq, ↓reduceIte, List.length_cons]
      have h0 : (xs.filter (fun y => y == x)).length = 0 := countPList_eq_zero_of_not_mem hnd.1
      omega

/-- Exact indicator DFT evaluation: for `xs` with `ListNodup (xs.map (· % M))`,
    the indicator function `f r = if (r % M) ∈ xs.map (· % M) then 1 else 0` (defined via
    `ofNat (countPList (xs.map (· % M)) (· == r))`) has `dft M f ξ = sumListC xs (eChar M (ξ * ·))`
    and `∑_{r < M} (f r)^2 = ofNat xs.length`! -/
theorem sumRangeC_countP_eq_sumListC {M : Nat} (hM : 0 < M) (xs : List Nat) (ξ : Nat) :
    sumRangeC M (fun r => scale (ofNat (countPList (xs.map (· % M)) (fun y => y == r))) (eChar M (ξ * r))) =
      sumListC xs (fun x => eChar M (ξ * x)) := by
  induction xs with
  | nil =>
    simp only [List.map_nil, countPList, List.filter_nil, List.length_nil, ofNat_zero, sumListC_nil]
    have h0 : ∀ r, r < M → scale (0 : EReal) (eChar M (ξ * r)) = 0 := fun r _ => by
      exact EComplex.ext (by change 0 * _ = 0; exact EReal.zero_mul _)
                         (by change 0 * _ = 0; exact EReal.zero_mul _)
    rw [sumRangeC_congr h0]
    apply EComplex.ext
    · rw [sumRangeC_re]; exact sumRangeR_zero_fn M
    · rw [sumRangeC_im]; exact sumRangeR_zero_fn M
  | cons x xs ih =>
    simp only [List.map_cons, sumListC_cons]
    have hsplit : ∀ r, r < M →
        scale (ofNat (countPList ((x % M) :: xs.map (· % M)) (fun y => y == r))) (eChar M (ξ * r)) =
        (if r = x % M then eChar M (ξ * r) else 0) +
        scale (ofNat (countPList (xs.map (· % M)) (fun y => y == r))) (eChar M (ξ * r)) := by
      intro r _
      unfold countPList
      by_cases hr : r = x % M
      · subst hr
        have hb : (x % M == x % M) = true := beq_iff_eq.mpr rfl
        simp only [List.filter_cons, hb, ↓reduceIte, List.length_cons, ofNat_add, ofNat_one]
        apply EComplex.ext <;> (change (_ + 1) * _ = _ + _ * _; grind)
      · have hb : (x % M == r) = false := by
          cases h : (x % M == r) with
          | false => rfl
          | true => exact False.elim (hr (beq_iff_eq.mp h).symm)
        simp only [List.filter_cons, hb, hr, Bool.false_eq_true, ↓reduceIte, EComplex.zero_add]
    rw [sumRangeC_congr hsplit, sumRangeC_add, ih]
    congr 1
    have hite : sumRangeC M (fun r => if r = x % M then eChar M (ξ * r) else 0) =
        eChar M (ξ * (x % M)) := by
      have hcon : sumRangeC M (fun r => if r = x % M then eChar M (ξ * r) else 0) =
          sumRangeC M (fun r => if r = x % M then eChar M (ξ * (x % M)) else 0) :=
        sumRangeC_congr fun r _ => by by_cases h : r = x % M <;> simp [h]
      rw [hcon]
      have hlt : x % M < M := Nat.mod_lt x hM
      apply EComplex.ext
      · rw [sumRangeC_re]
        have hre : sumRangeR M (fun r => (if r = x % M then eChar M (ξ * (x % M)) else 0).re) =
            sumRangeR M (fun r => if r = x % M then (eChar M (ξ * (x % M))).re else 0) :=
          sumRangeR_congr fun r _ => by split <;> rfl
        rw [hre, SyracuseEntropy.sumRangeR_ite_eq M (x % M) _ hlt]
      · rw [sumRangeC_im]
        have him : sumRangeR M (fun r => (if r = x % M then eChar M (ξ * (x % M)) else 0).im) =
            sumRangeR M (fun r => if r = x % M then (eChar M (ξ * (x % M))).im else 0) :=
          sumRangeR_congr fun r _ => by split <;> rfl
        rw [him, SyracuseEntropy.sumRangeR_ite_eq M (x % M) _ hlt]
    rw [hite, ← eChar_mod hM (ξ * (x % M)), Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, eChar_mod hM]

theorem sumRange_countP_eq_length {M : Nat} (hM : 0 < M) (xs : List Nat) :
    sumRange M (fun r => countPList (xs.map (· % M)) (fun y => y == r)) = xs.length := by
  have hsum0 : ∀ K : Nat, sumRange K (fun _ => 0) = 0 := by
    intro K; induction K with | zero => rfl | succ k ihk => simp [sumRange, ihk]
  have hsum_add : ∀ (K : Nat) (f g : Nat → Nat),
      sumRange K (fun r => f r + g r) = sumRange K f + sumRange K g := by
    intro K f g; induction K with | zero => rfl | succ k ihk => simp [sumRange, ihk]; omega
  have hsum_ite : ∀ (K k : Nat), k < K → sumRange K (fun r => if r = k then 1 else 0) = 1 := by
    intro K k hk
    induction K with
    | zero => omega
    | succ K ihK =>
      simp only [sumRange]
      by_cases h : K = k
      · subst h
        have hz : sumRange K (fun r => if r = K then 1 else 0) = 0 := by
          have hcon : ∀ (Q : Nat), Q ≤ K → sumRange Q (fun r => if r = K then 1 else 0) = 0 := by
            intro Q hQ; induction Q with
            | zero => rfl
            | succ q ihq =>
              simp only [sumRange, show q ≠ K by omega, ↓reduceIte]
              exact ihq (by omega)
          exact hcon K (Nat.le_refl K)
        rw [hz]; simp
      · simp only [h, ↓reduceIte, Nat.add_zero]
        exact ihK (by omega)
  induction xs with
  | nil =>
    simp only [List.map_nil, countPList, List.filter_nil, List.length_nil]
    exact hsum0 M
  | cons x xs ih =>
    simp only [List.map_cons, List.length_cons]
    have hpt : ∀ r, countPList ((x % M) :: xs.map (· % M)) (fun y => y == r) =
        (if r = x % M then 1 else 0) + countPList (xs.map (· % M)) (fun y => y == r) := by
      intro r; unfold countPList
      by_cases hr : r = x % M
      · subst hr; simp; omega
      · have hb : (x % M == r) = false := by
          cases h : (x % M == r) with
          | false => rfl
          | true => exact False.elim (hr (beq_iff_eq.mp h).symm)
        simp [hb, hr]
    have hadd : sumRange M (fun r => countPList ((x % M) :: xs.map (· % M)) (fun y => y == r)) =
        sumRange M (fun r => if r = x % M then 1 else 0) +
        sumRange M (fun r => countPList (xs.map (· % M)) (fun y => y == r)) := by
      rw [← hsum_add]; congr 1; funext r; exact hpt r
    rw [hadd, hsum_ite M (x % M) (Nat.mod_lt x hM), ih]; omega

/-- **Exact Zero-Collision Parseval Identity for Any Modulo-`M` Distinct List (`parseval_nodup_mod`)**:
    If `ListNodup (xs.map (· % M))` and `0 < M`, then
      `∑_{ξ < M} normSq (sumListC xs (fun x => eChar M (ξ * x))) = ofNat M * ofNat xs.length`! -/
theorem parseval_nodup_mod {M : Nat} (hM : 0 < M) {xs : List Nat}
    (hnd : ListNodup (xs.map (· % M))) :
    sumRangeR M (fun ξ => normSq (sumListC xs (fun x => eChar M (ξ * x)))) =
      ofNat M * ofNat xs.length := by
  let f : Nat → EReal := fun r => ofNat (countPList (xs.map (· % M)) (fun y => y == r))
  have hdft : ∀ ξ, ξ < M → sumListC xs (fun x => eChar M (ξ * x)) = dft M f ξ := fun ξ _ => by
    unfold dft; exact (sumRangeC_countP_eq_sumListC hM xs ξ).symm
  rw [sumRangeR_congr fun ξ hξ => congrArg normSq (hdft ξ hξ)]
  rw [parseval_dft hM f]
  congr 1
  have hsq : ∀ r, r < M → f r * f r = f r := fun r _ => by
    dsimp only [f]
    have hle := countPList_le_one_of_nodup hnd r
    cases hc : countPList (xs.map (· % M)) (fun y => y == r) with
    | zero => rw [ofNat_zero, EReal.zero_mul]
    | succ k =>
      have hk0 : k = 0 := by omega
      subst hk0; rw [ofNat_one, EReal.one_mul]
  rw [sumRangeR_congr hsq]
  dsimp only [f]
  rw [SyracuseEntropy.sumRangeR_ofNat, sumRange_countP_eq_length hM xs]

/-! ### Part 1: Exact 2-Adic Block Polynomial Injectivity (`blockPolysBot` & `blockPolysTop`) -/

/-- Bottom-bit recursive generator of the `C(M, k)` Collatz block polynomials
    `∑_{j=0}^{k-1} 3^j * 2^{w_j}` with `0 ≤ w_{k-1} < ... < w_0 < M`:
    - Even branch (`w_{k-1} ≥ 1`): `2 * z` for `z ∈ blockPolysBot (k + 1) M`.
    - Odd branch (`w_{k-1} = 0`): `3^k + 2 * z` for `z ∈ blockPolysBot k M`. -/
def blockPolysBot : Nat → Nat → List Nat
  | 0, _ => [0]
  | _ + 1, 0 => []
  | k + 1, M + 1 =>
      (blockPolysBot (k + 1) M).map (fun z => 2 * z) ++
      (blockPolysBot k M).map (fun z => 3 ^ k + 2 * z)

/-- Top-bit Pascal recursive generator of the exact same `C(M, k)` Collatz block polynomials
    (matching the 2-term Syracuse/Pascal recurrence `shiftStep` identically!). -/
def blockPolysTop : Nat → Nat → List Nat
  | 0, _ => [0]
  | _ + 1, 0 => []
  | k + 1, M + 1 =>
      blockPolysTop (k + 1) M ++
      (blockPolysTop k M).map (fun z => 2 ^ M + 3 * z)

theorem blockPolysBot_length (k M : Nat) : (blockPolysBot k M).length = binomNat M k := by
  induction M generalizing k with
  | zero => cases k <;> rfl
  | succ M ih =>
    cases k with
    | zero => simp [blockPolysBot, binomNat_zero_right]
    | succ k =>
      simp only [blockPolysBot, List.length_append, List.length_map, ih, binomNat]

theorem blockPolysTop_length (k M : Nat) : (blockPolysTop k M).length = binomNat M k := by
  induction M generalizing k with
  | zero => cases k <;> rfl
  | succ M ih =>
    cases k with
    | zero => simp [blockPolysTop, binomNat_zero_right]
    | succ k =>
      simp only [blockPolysTop, List.length_append, List.length_map, ih, binomNat]

/-- Exact size upper bound: every element of `blockPolysBot k M` satisfies `y < 3^k * 2^M`. -/
theorem blockPolysBot_lt (k M : Nat) : ∀ y ∈ blockPolysBot k M, y < 3 ^ k * 2 ^ M := by
  induction M generalizing k with
  | zero =>
    cases k with
    | zero => intro y hy; simp [blockPolysBot] at hy; subst hy; decide
    | succ k => intro y hy; simp [blockPolysBot] at hy
  | succ M ih =>
    cases k with
    | zero =>
      intro y hy; simp [blockPolysBot] at hy; subst hy
      have := pow2_pos_bi (M + 1); omega
    | succ k =>
      intro y hy
      simp only [blockPolysBot] at hy
      rcases List.mem_append.mp hy with h1 | h2
      · rcases List.mem_map.mp h1 with ⟨z, hz, rfl⟩
        have hz_lt := ih (k + 1) z hz
        rw [Nat.pow_succ 2 M]
        have : 3 ^ (k + 1) * (2 ^ M * 2) = 2 * (3 ^ (k + 1) * 2 ^ M) := by grind
        omega
      · rcases List.mem_map.mp h2 with ⟨z, hz, rfl⟩
        have hz_lt := ih k z hz
        have h2p : 1 ≤ 2 ^ M := pow2_pos_bi M
        have h3p : 1 ≤ 3 ^ k := pow3_pos_bi k
        have hpow : 3 ^ (k + 1) * 2 ^ (M + 1) = 6 * (3 ^ k * 2 ^ M) := by
          rw [Nat.pow_succ 3 k, Nat.pow_succ 2 M]; grind
        have h3k_le : 3 ^ k ≤ 3 ^ k * 2 ^ M := Nat.le_mul_of_pos_right _ h2p
        omega

/-- **HEADLINE THEOREM 1 — Exact 2-Adic Block Polynomial Injectivity
    (`blockPolysBot_mod_pow2_nodup`)**:
    For EVERY `k, M : Nat`, the `C(M, k)` Collatz block polynomials in `blockPolysBot k M`
    are **pairwise distinct modulo `2^M`**! -/
theorem blockPolysBot_mod_pow2_nodup (k M : Nat) :
    ListNodup ((blockPolysBot k M).map (· % 2 ^ M)) := by
  induction M generalizing k with
  | zero =>
    cases k with
    | zero => simp [blockPolysBot, ListNodup]
    | succ k => simp [blockPolysBot, ListNodup]
  | succ M ih =>
    cases k with
    | zero => simp [blockPolysBot, ListNodup]
    | succ k =>
      simp only [blockPolysBot, List.map_append, List.map_map]
      have hpow2 : 2 ^ (M + 1) = 2 * 2 ^ M := by rw [Nat.pow_succ, Nat.mul_comm]
      have h2m_pos : 0 < 2 ^ M := pow2_pos_bi M
      have h2m1_pos : 0 < 2 ^ (M + 1) := pow2_pos_bi (M + 1)
      have h3k_odd : 3 ^ k % 2 = 1 := pow3_odd_bi k
      -- First half: `(2 * z) % (2 * 2^M) = 2 * (z % 2^M)` — injective on `z % 2^M`!
      have hleft : ListNodup ((blockPolysBot (k + 1) M).map (fun z => (2 * z) % 2 ^ (M + 1))) := by
        have hmap : (blockPolysBot (k + 1) M).map (fun z => (2 * z) % 2 ^ (M + 1)) =
            ((blockPolysBot (k + 1) M).map (· % 2 ^ M)).map (fun r => 2 * r) := by
          rw [List.map_map]
          apply List.map_congr_left
          intro z _
          dsimp only [Function.comp_def]
          rw [hpow2, Nat.mul_mod_mul_left]
        rw [hmap]
        exact listNodup_map_inj (ih (k + 1)) (fun a _ b _ h => by omega)
      -- Second half: `(3^k + 2 * z) % (2 * 2^M)` — injective on `z % 2^M`!
      have hright : ListNodup ((blockPolysBot k M).map (fun z => (3 ^ k + 2 * z) % 2 ^ (M + 1))) := by
        have hmap : (blockPolysBot k M).map (fun z => (3 ^ k + 2 * z) % 2 ^ (M + 1)) =
            ((blockPolysBot k M).map (· % 2 ^ M)).map (fun r => (3 ^ k + 2 * r) % 2 ^ (M + 1)) := by
          rw [List.map_map]
          apply List.map_congr_left
          intro z _
          dsimp only [Function.comp_def]
          have h2z : (2 * z) % 2 ^ (M + 1) = 2 * (z % 2 ^ M) := by
            rw [hpow2, Nat.mul_mod_mul_left]
          have hmod_r : (2 * (z % 2 ^ M)) % 2 ^ (M + 1) = 2 * (z % 2 ^ M) :=
            Nat.mod_eq_of_lt (by have := Nat.mod_lt z h2m_pos; omega)
          conv => lhs; rw [Nat.add_mod, h2z, ← hmod_r, ← Nat.add_mod]
        rw [hmap]
        refine listNodup_map_inj (ih k) (fun a ha b hb heq => ?_)
        rcases List.mem_map.mp ha with ⟨za, _, rfl⟩
        rcases List.mem_map.mp hb with ⟨zb, _, rfl⟩
        have ha_lt : za % 2 ^ M < 2 ^ M := Nat.mod_lt za h2m_pos
        have hb_lt : zb % 2 ^ M < 2 ^ M := Nat.mod_lt zb h2m_pos
        -- `(3^k + 2 * a) ≡ (3^k + 2 * b) (mod 2 * 2^M)` with `a, b < 2^M` forces `a = b`!
        let c := 3 ^ k % 2 ^ (M + 1)
        have hc_lt : c < 2 ^ (M + 1) := Nat.mod_lt _ h2m1_pos
        have heq' : (c + 2 * (za % 2 ^ M)) % 2 ^ (M + 1) = (c + 2 * (zb % 2 ^ M)) % 2 ^ (M + 1) := by
          dsimp only [c]
          rw [Nat.add_mod (3 ^ k % 2 ^ (M + 1)), Nat.mod_mod, ← Nat.add_mod,
              Nat.add_mod (3 ^ k % 2 ^ (M + 1)), Nat.mod_mod, ← Nat.add_mod]
          exact heq
        have h1 : c + 2 * (za % 2 ^ M) < 2 * 2 ^ (M + 1) := by omega
        have h2 : c + 2 * (zb % 2 ^ M) < 2 * 2 ^ (M + 1) := by omega
        by_cases ha1 : c + 2 * (za % 2 ^ M) < 2 ^ (M + 1) <;>
        by_cases hb1 : c + 2 * (zb % 2 ^ M) < 2 ^ (M + 1)
        · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt hb1] at heq'; omega
        · have hmb : (c + 2 * (zb % 2 ^ M)) % 2 ^ (M + 1) = c + 2 * (zb % 2 ^ M) - 2 ^ (M + 1) := by
            rw [Nat.mod_eq_sub_mod (by omega : 2 ^ (M + 1) ≤ c + 2 * (zb % 2 ^ M))]
            exact Nat.mod_eq_of_lt (by omega)
          rw [Nat.mod_eq_of_lt ha1, hmb] at heq'; omega
        · have hma : (c + 2 * (za % 2 ^ M)) % 2 ^ (M + 1) = c + 2 * (za % 2 ^ M) - 2 ^ (M + 1) := by
            rw [Nat.mod_eq_sub_mod (by omega : 2 ^ (M + 1) ≤ c + 2 * (za % 2 ^ M))]
            exact Nat.mod_eq_of_lt (by omega)
          rw [hma, Nat.mod_eq_of_lt hb1] at heq'; omega
        · have hma : (c + 2 * (za % 2 ^ M)) % 2 ^ (M + 1) = c + 2 * (za % 2 ^ M) - 2 ^ (M + 1) := by
            rw [Nat.mod_eq_sub_mod (by omega : 2 ^ (M + 1) ≤ c + 2 * (za % 2 ^ M))]
            exact Nat.mod_eq_of_lt (by omega)
          have hmb : (c + 2 * (zb % 2 ^ M)) % 2 ^ (M + 1) = c + 2 * (zb % 2 ^ M) - 2 ^ (M + 1) := by
            rw [Nat.mod_eq_sub_mod (by omega : 2 ^ (M + 1) ≤ c + 2 * (zb % 2 ^ M))]
            exact Nat.mod_eq_of_lt (by omega)
          rw [hma, hmb] at heq'; omega
      -- Disjointness: left half is EVEN (`% 2 = 0`), right half is ODD (`% 2 = 1`)!
      refine listNodup_append hleft hright (fun a ha hb => ?_)
      rcases List.mem_map.mp ha with ⟨z1, _, rfl⟩
      rcases List.mem_map.mp hb with ⟨z2, _, heq⟩
      dsimp only [Function.comp_def] at heq
      have hdvd2 : 2 ∣ 2 ^ (M + 1) := ⟨2 ^ M, hpow2⟩
      have heven : ((2 * z1) % 2 ^ (M + 1)) % 2 = 0 := by
        rw [Nat.mod_mod_of_dvd _ hdvd2]; omega
      have hodd : ((3 ^ k + 2 * z2) % 2 ^ (M + 1)) % 2 = 1 := by
        rw [Nat.mod_mod_of_dvd _ hdvd2]; omega
      rw [heq] at hodd
      omega

/-- **Exact Multiset Equivalence (`sumListC_blockPolysTop_eq_bot`)**:
    For EVERY `k, M : Nat` and EVERY `f : Nat → EComplex`, the top-bit Pascal recursion
    `blockPolysTop k M` and the bottom-bit 2-adic recursion `blockPolysBot k M` have
    IDENTICAL complex sums! -/
theorem sumListC_blockPolysTop_eq_bot (M : Nat) :
    ∀ k : Nat, ∀ f : Nat → EComplex,
      sumListC (blockPolysTop k M) f = sumListC (blockPolysBot k M) f := by
  refine Nat.strongRecOn (motive := fun M => ∀ k f,
      sumListC (blockPolysTop k M) f = sumListC (blockPolysBot k M) f) M ?_
  intro M ih k f
  cases M with
  | zero => cases k <;> rfl
  | succ M1 =>
    cases M1 with
    | zero =>
      cases k with
      | zero => rfl
      | succ k1 =>
        cases k1 with
        | zero =>
          simp only [blockPolysTop, blockPolysBot, List.nil_append, List.map_cons, List.map_nil]
        | succ _ => rfl
    | succ M0 =>
      cases k with
      | zero => rfl
      | succ k1 =>
        -- Expand `blockPolysTop (k1 + 1) (M0 + 2)` and switch `(M0 + 1)` to `Bot` via IH!
        conv => lhs; rw [blockPolysTop]
        simp only [sumListC_append, sumListC_map]
        rw [ih (M0 + 1) (by omega) (k1 + 1) f,
            ih (M0 + 1) (by omega) k1 (fun z => f (2 ^ (M0 + 1) + 3 * z))]
        cases k1 with
        | zero =>
          -- `k1 = 0`: `Bot 1 (M0 + 1) ++ [2^(M0+1)]` vs `(Bot 1 (M0 + 1)).map (2*·) ++ [1]`
          -- Expand `Bot 1 (M0 + 1)` and `Bot 1 (M0 + 2)` ONE step each!
          have h1 : sumListC (blockPolysBot 1 (M0 + 1)) (fun z => f (2 * z)) =
              sumListC (blockPolysBot 1 M0) (fun z => f (2 * z)) + f (2 ^ (M0 + 1)) := by
            rw [← ih (M0 + 1) (by omega) 1 (fun z => f (2 * z))]
            conv => lhs; rw [blockPolysTop]
            simp only [sumListC_append, sumListC_map, blockPolysTop, sumListC_cons, sumListC_nil,
                       EComplex.add_zero]
            rw [ih M0 (by omega) 1 (fun z => f (2 * z))]
            congr 1; congr 1; rw [Nat.pow_succ]; omega
          have hbot0 : ∀ n, blockPolysBot 0 n = [0] := fun n => by cases n <;> rfl
          conv => lhs; arg 1; rw [blockPolysBot]
          conv => rhs; rw [blockPolysBot]
          simp only [sumListC_append, sumListC_map, hbot0, sumListC_cons, sumListC_nil,
                     EComplex.add_zero, Nat.pow_zero, Nat.mul_zero, Nat.add_zero]
          change (sumListC (blockPolysBot 1 M0) (fun x => f (2 * x)) + f 1) + f (2 ^ (M0 + 1)) =
              sumListC (blockPolysBot 1 (M0 + 1)) (fun x => f (2 * x)) + f 1
          rw [h1]
          have hcomm : ∀ a b c : EComplex, (a + b) + c = (a + c) + b := fun a b c => by
            apply EComplex.ext <;> (simp only [add_re, add_im]; grind)
          exact hcomm _ _ _
        | succ j =>
          -- `k1 = j + 1`: 4-piece reassembly! Unfold ONLY the outer `blockPolysBot` layers!
          conv => lhs; arg 1; rw [blockPolysBot]
          conv => lhs; arg 2; rw [blockPolysBot]
          conv => rhs; rw [blockPolysBot]
          simp only [sumListC_append, sumListC_map]
          have h3eq : ∀ z, 2 ^ (M0 + 1) + 3 * (2 * z) = 2 * (2 ^ M0 + 3 * z) := fun z => by
            rw [Nat.pow_succ]; omega
          have h4eq : ∀ z, 2 ^ (M0 + 1) + 3 * (3 ^ j + 2 * z) = 3 ^ (j + 1) + 2 * (2 ^ M0 + 3 * z) := fun z => by
            rw [Nat.pow_succ 2 M0, Nat.pow_succ 3 j]; omega
          rw [sumListC_congr (fun z _ => congrArg f (h3eq z)),
              sumListC_congr (fun z _ => congrArg f (h4eq z))]
          -- Regroup `(P1 + P2) + (P3 + P4) = (P1 + P3) + (P2 + P4)`!
          have hreg : ∀ a b c d : EComplex, (a + b) + (c + d) = (a + c) + (b + d) := fun a b c d => by
            apply EComplex.ext <;> (simp only [add_re, add_im]; grind)
          rw [hreg]
          congr 1
          · -- `P1 + P3 = sumListC (Bot (j + 2) (M0 + 1)) (f ∘ (2 * ·))`
            rw [← ih M0 (by omega) (j + 2) (fun z => f (2 * z)),
                ← ih M0 (by omega) (j + 1) (fun z => f (2 * (2 ^ M0 + 3 * z)))]
            have htop : sumListC (blockPolysTop (j + 2) M0) (fun z => f (2 * z)) +
                sumListC (blockPolysTop (j + 1) M0) (fun z => f (2 * (2 ^ M0 + 3 * z))) =
                sumListC (blockPolysTop (j + 2) (M0 + 1)) (fun z => f (2 * z)) := by
              simp only [blockPolysTop, sumListC_append, sumListC_map]
            rw [htop, ih (M0 + 1) (by omega) (j + 2) (fun z => f (2 * z))]
          · -- `P2 + P4 = sumListC (Bot (j + 1) (M0 + 1)) (f ∘ (3^(j+1) + 2 * ·))`
            rw [← ih M0 (by omega) (j + 1) (fun z => f (3 ^ (j + 1) + 2 * z)),
                ← ih M0 (by omega) j (fun z => f (3 ^ (j + 1) + 2 * (2 ^ M0 + 3 * z)))]
            have htop : sumListC (blockPolysTop (j + 1) M0) (fun z => f (3 ^ (j + 1) + 2 * z)) +
                sumListC (blockPolysTop j M0) (fun z => f (3 ^ (j + 1) + 2 * (2 ^ M0 + 3 * z))) =
                sumListC (blockPolysTop (j + 1) (M0 + 1)) (fun z => f (3 ^ (j + 1) + 2 * z)) := by
              simp only [blockPolysTop, sumListC_append, sumListC_map]
            rw [htop, ih (M0 + 1) (by omega) (j + 1) (fun z => f (3 ^ (j + 1) + 2 * z))]

/-! ### Part 2: Exact Multi-Block Polynomials & Multi-Block 2-Adic Injectivity -/

/-- Total shift `A = ∑ Δ_k` of a list of block shifts. -/
def shiftSum : List Nat → Nat
  | [] => 0
  | Δ :: rest => Δ + shiftSum rest

/-- Product of binomial block sizes `∏ C(Δ_k - 1, d - 1)`. -/
def prodBinom (d : Nat) : List Nat → Nat
  | [] => 1
  | Δ :: rest => binomNat (Δ - 1) (d - 1) * prodBinom d rest

/-- Exact multi-block polynomial list:
    - `multiBlockPolys d [] = [0]`
    - `multiBlockPolys d (Δ :: rest)`:
      all `3^d * w + 2^(shiftSum rest) * y` for `w ∈ multiBlockPolys d rest` and
      `y ∈ blockPolysBot (d - 1) (Δ - 1)`! -/
def multiBlockPolys (d : Nat) : List Nat → List Nat
  | [] => [0]
  | Δ :: rest =>
      (multiBlockPolys d rest).flatMap (fun w =>
        (blockPolysBot (d - 1) (Δ - 1)).map (fun y => 3 ^ d * w + 2 ^ shiftSum rest * y))

theorem multiBlockPolys_length (d : Nat) (ds : List Nat) :
    (multiBlockPolys d ds).length = prodBinom d ds := by
  induction ds with
  | nil => rfl
  | cons Δ rest ih =>
    simp only [multiBlockPolys, prodBinom]
    have hfl : ∀ (xs : List Nat) (g : Nat → List Nat) (c : Nat),
        (∀ x ∈ xs, (g x).length = c) → (xs.flatMap g).length = xs.length * c := by
      intro xs g c hc
      induction xs with
      | nil => simp
      | cons x xs ihx =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons,
                   hc x (List.mem_cons_self ..), ihx (fun y hy => hc y (List.mem_cons_of_mem x hy))]
        grind
    rw [hfl _ _ (binomNat (Δ - 1) (d - 1)) (fun _ _ => by rw [List.length_map, blockPolysBot_length]),
        ih, Nat.mul_comm]

/-- Helper: odd multiplier `3^d` cancels modulo `2^e`. -/
private theorem cancel_pow3_mod_pow2 (d e a b : Nat)
    (h : (3 ^ d * a) % 2 ^ e = (3 ^ d * b) % 2 ^ e) :
    a % 2 ^ e = b % 2 ^ e := by
  induction e with
  | zero => simp [Nat.mod_one]
  | succ e ih =>
    have hdvd : 2 ^ e ∣ 2 ^ (e + 1) := ⟨2, Nat.pow_succ 2 e⟩
    have hlo : (3 ^ d * a) % 2 ^ e = (3 ^ d * b) % 2 ^ e := by
      have h1 := congrArg (· % 2 ^ e) h
      rwa [Nat.mod_mod_of_dvd _ hdvd, Nat.mod_mod_of_dvd _ hdvd] at h1
    have hprev := ih hlo
    -- Write `a = 2^e * qa + r`, `b = 2^e * qb + r` with `r = a % 2^e = b % 2^e`!
    let r := a % 2 ^ e
    have ha_eq : a = 2 ^ e * (a / 2 ^ e) + r := (Nat.div_add_mod a (2 ^ e)).symm
    have hb_eq : b = 2 ^ e * (b / 2 ^ e) + r := by
      dsimp only [r]; rw [hprev]; exact (Nat.div_add_mod b (2 ^ e)).symm
    have h3odd : 3 ^ d % 2 = 1 := pow3_odd_bi d
    have hpow : 2 ^ (e + 1) = 2 ^ e * 2 := Nat.pow_succ 2 e
    -- `((3^d * a) / 2^e) % 2 = ((3^d * b) / 2^e) % 2`, so `(a / 2^e) % 2 = (b / 2^e) % 2`!
    have hdiv : ((3 ^ d * a) % 2 ^ (e + 1)) / 2 ^ e = ((3 ^ d * b) % 2 ^ (e + 1)) / 2 ^ e :=
      congrArg (· / 2 ^ e) h
    have hdiv_eval : ∀ x, x = 2 ^ e * (x / 2 ^ e) + r →
        ((3 ^ d * x) % (2 ^ e * 2)) / 2 ^ e = (3 ^ d * (x / 2 ^ e) + (3 ^ d * r) / 2 ^ e) % 2 := by
      intro x hx
      have h2ep : 0 < 2 ^ e := pow2_pos_bi e
      have hmul : 3 ^ d * x = 2 ^ e * (3 ^ d * (x / 2 ^ e) + (3 ^ d * r) / 2 ^ e) + (3 ^ d * r) % 2 ^ e := by
        conv => lhs; rw [hx]
        rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (3 ^ d) (2 ^ e), Nat.mul_assoc]
        have hdm := Nat.div_add_mod (3 ^ d * r) (2 ^ e)
        rw [Nat.mul_add, Nat.add_assoc, hdm]
      let Q := 3 ^ d * (x / 2 ^ e) + (3 ^ d * r) / 2 ^ e
      let R := (3 ^ d * r) % 2 ^ e
      have hR_lt : R < 2 ^ e := Nat.mod_lt _ h2ep
      have hmod_step : (2 ^ e * Q + R) % (2 ^ e * 2) = 2 ^ e * (Q % 2) + R := by
        have hQ : Q = 2 * (Q / 2) + Q % 2 := (Nat.div_add_mod Q 2).symm
        conv => lhs; rw [hQ]
        have hre : 2 ^ e * (2 * (Q / 2) + Q % 2) + R = (2 ^ e * 2) * (Q / 2) + (2 ^ e * (Q % 2) + R) := by grind
        rw [hre, Nat.mul_add_mod]
        exact Nat.mod_eq_of_lt (by
          have hq1 : Q % 2 ≤ 1 := by omega
          have hle : 2 ^ e * (Q % 2) ≤ 2 ^ e := by
            simpa [Nat.mul_one] using Nat.mul_le_mul_left (2 ^ e) hq1
          omega)
      rw [hmul, hmod_step]
      have hdiv_fin : (2 ^ e * (Q % 2) + R) / 2 ^ e = Q % 2 := by
        rw [Nat.mul_add_div h2ep, Nat.div_eq_of_lt hR_lt, Nat.add_zero]
      exact hdiv_fin
    rw [hpow, hdiv_eval a ha_eq, hdiv_eval b hb_eq] at hdiv
    have hq_mod2 : (a / 2 ^ e) % 2 = (b / 2 ^ e) % 2 := by
      have hodd_mod2 : ∀ q t : Nat, (3 ^ d * q + t) % 2 = (q + t) % 2 := fun q t => by
        rw [Nat.add_mod, Nat.mul_mod, h3odd, Nat.one_mul, Nat.mod_mod, ← Nat.add_mod]
      rw [hodd_mod2, hodd_mod2] at hdiv
      omega
    have h2ep : 0 < 2 ^ e := pow2_pos_bi e
    have hmod_step2 : ∀ x, x = 2 ^ e * (x / 2 ^ e) + r →
        x % (2 ^ e * 2) = 2 ^ e * ((x / 2 ^ e) % 2) + r := by
      intro x hx
      have hr_lt : r < 2 ^ e := Nat.mod_lt a h2ep
      have hQ : x / 2 ^ e = 2 * ((x / 2 ^ e) / 2) + (x / 2 ^ e) % 2 := (Nat.div_add_mod _ 2).symm
      conv => lhs; rw [hx, hQ]
      have hre : 2 ^ e * (2 * ((x / 2 ^ e) / 2) + (x / 2 ^ e) % 2) + r =
          (2 ^ e * 2) * ((x / 2 ^ e) / 2) + (2 ^ e * ((x / 2 ^ e) % 2) + r) := by grind
      rw [hre, Nat.mul_add_mod]
      exact Nat.mod_eq_of_lt (by
        have hq1 : (x / 2 ^ e) % 2 ≤ 1 := by omega
        have hle : 2 ^ e * ((x / 2 ^ e) % 2) ≤ 2 ^ e := by
          simpa [Nat.mul_one] using Nat.mul_le_mul_left (2 ^ e) hq1
        omega)
    rw [hpow, hmod_step2 a ha_eq, hmod_step2 b hb_eq, hq_mod2]

/-- **HEADLINE THEOREM 2 — Exact Multi-Block 2-Adic Injectivity
    (`multiBlockPolys_mod_pow2_nodup`)**:
    For EVERY `d ≥ 1` and EVERY `ds : List Nat` with `∀ Δ ∈ ds, 1 ≤ Δ`,
    the multi-block integers `multiBlockPolys d ds` are **pairwise distinct modulo `2^(shiftSum ds)`**
    (wait: even sharper — modulo `2^(shiftSum ds - 1)` when `ds ≠ []`, and modulo `2^(shiftSum ds)` always!)
    Here we prove `ListNodup ((multiBlockPolys d ds).map (· % 2 ^ shiftSum ds))` (in fact
    `ListNodup ((multiBlockPolys d ds).map (· % 2 ^ (shiftSum ds - 1)))` is NOT needed for `ds = []`,
    and `mod 2^(shiftSum ds)` already implies `ListNodup (multiBlockPolys d ds)` in `Nat`!). -/
theorem multiBlockPolys_mod_pow2_nodup (d : Nat) (ds : List Nat)
    (hds : ∀ Δ ∈ ds, 1 ≤ Δ) :
    ListNodup ((multiBlockPolys d ds).map (· % 2 ^ shiftSum ds)) := by
  induction ds with
  | nil => simp [multiBlockPolys, shiftSum, ListNodup]
  | cons Δ rest ih =>
    have hΔ : 1 ≤ Δ := hds Δ (List.mem_cons_self ..)
    have hrest : ∀ Δ' ∈ rest, 1 ≤ Δ' := fun Δ' h' => hds Δ' (List.mem_cons_of_mem Δ h')
    have ih_rest := ih hrest
    let A := shiftSum rest
    have hsum : shiftSum (Δ :: rest) = Δ + A := rfl
    rw [hsum]
    simp only [multiBlockPolys]
    -- Flatten `ListNodup` over `w ∈ multiBlockPolys d rest` and `y ∈ blockPolysBot (d - 1) (Δ - 1)`!
    -- Show by induction on ANY sublist `ws` of `multiBlockPolys d rest` with `ListNodup (ws.map (· % 2^A))`!
    have hys_nd : ListNodup ((blockPolysBot (d - 1) (Δ - 1)).map (· % 2 ^ (Δ - 1))) :=
      blockPolysBot_mod_pow2_nodup (d - 1) (Δ - 1)
    have hys_ndΔ : ListNodup ((blockPolysBot (d - 1) (Δ - 1)).map (· % 2 ^ Δ)) := by
      -- Since `2^(Δ - 1) ∣ 2^Δ`, distinct mod `2^(Δ - 1)` implies distinct mod `2^Δ`!
      have hdvd : 2 ^ (Δ - 1) ∣ 2 ^ Δ := ⟨2, by
        have hΔ1 : Δ = (Δ - 1) + 1 := by omega
        conv => lhs; rw [hΔ1, Nat.pow_succ]⟩
      have hgen : ∀ (ys : List Nat), ListNodup (ys.map (· % 2 ^ (Δ - 1))) →
          ListNodup (ys.map (· % 2 ^ Δ)) := by
        intro ys hnd; induction ys with
        | nil => trivial
        | cons y ys ihy =>
          simp only [List.map_cons, ListNodup] at hnd ⊢
          refine ⟨fun hmem => ?_, ihy hnd.2⟩
          rcases List.mem_map.mp hmem with ⟨y', hy', heq⟩
          apply hnd.1
          apply List.mem_map.mpr
          refine ⟨y', hy', ?_⟩
          have h1 := congrArg (· % 2 ^ (Δ - 1)) heq
          rwa [Nat.mod_mod_of_dvd _ hdvd, Nat.mod_mod_of_dvd _ hdvd] at h1
      exact hgen _ hys_nd
    have hflat_nodup : ∀ (ws : List Nat), ListNodup (ws.map (· % 2 ^ A)) →
        ListNodup ((ws.flatMap (fun w => (blockPolysBot (d - 1) (Δ - 1)).map
          (fun y => 3 ^ d * w + 2 ^ A * y))).map (· % 2 ^ (Δ + A))) := by
      intro ws hws
      induction ws with
      | nil => trivial
      | cons w ws ihw =>
        simp only [List.map_cons, ListNodup] at hws
        simp only [List.flatMap_cons, List.map_append, List.map_map]
        have hpow_add : 2 ^ (Δ + A) = 2 ^ A * 2 ^ Δ := by rw [Nat.pow_add, Nat.mul_comm]
        have h2A_pos : 0 < 2 ^ A := pow2_pos_bi A
        have h2Δ_pos : 0 < 2 ^ Δ := pow2_pos_bi Δ
        -- First piece (fixed `w`, varying `y`): distinct mod `2^(Δ + A)` because `y % 2^Δ` is distinct!
        have hhead : ListNodup ((blockPolysBot (d - 1) (Δ - 1)).map
            (fun y => (3 ^ d * w + 2 ^ A * y) % 2 ^ (Δ + A))) := by
          have hmap : (blockPolysBot (d - 1) (Δ - 1)).map (fun y => (3 ^ d * w + 2 ^ A * y) % 2 ^ (Δ + A)) =
              ((blockPolysBot (d - 1) (Δ - 1)).map (· % 2 ^ Δ)).map
                (fun r => (3 ^ d * w + 2 ^ A * r) % 2 ^ (Δ + A)) := by
            rw [List.map_map]; apply List.map_congr_left; intro y _
            dsimp only [Function.comp_def]
            have h2y : (2 ^ A * y) % 2 ^ (Δ + A) = 2 ^ A * (y % 2 ^ Δ) := by
              rw [hpow_add, Nat.mul_mod_mul_left]
            have hmod_r : (2 ^ A * (y % 2 ^ Δ)) % 2 ^ (Δ + A) = 2 ^ A * (y % 2 ^ Δ) :=
              Nat.mod_eq_of_lt (by rw [hpow_add]; exact Nat.mul_lt_mul_of_pos_left (Nat.mod_lt y h2Δ_pos) h2A_pos)
            conv => lhs; rw [Nat.add_mod, h2y, ← hmod_r, ← Nat.add_mod]
          rw [hmap]
          refine listNodup_map_inj hys_ndΔ (fun r1 hr1 r2 hr2 heq => ?_)
          rcases List.mem_map.mp hr1 with ⟨y1, _, rfl⟩
          rcases List.mem_map.mp hr2 with ⟨y2, _, rfl⟩
          have hr1_lt : y1 % 2 ^ Δ < 2 ^ Δ := Nat.mod_lt y1 h2Δ_pos
          have hr2_lt : y2 % 2 ^ Δ < 2 ^ Δ := Nat.mod_lt y2 h2Δ_pos
          -- `(c + 2^A * r1) ≡ (c + 2^A * r2) (mod 2^A * 2^Δ)` with `r1, r2 < 2^Δ` implies `r1 = r2`!
          let c := (3 ^ d * w) % 2 ^ (Δ + A)
          have hc_lt : c < 2 ^ (Δ + A) := Nat.mod_lt _ (pow2_pos_bi _)
          have heq' : (c + 2 ^ A * (y1 % 2 ^ Δ)) % 2 ^ (Δ + A) =
              (c + 2 ^ A * (y2 % 2 ^ Δ)) % 2 ^ (Δ + A) := by
            dsimp only [c]
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            rw [Nat.add_mod ((3 ^ d * w) % 2 ^ (Δ + A)), Nat.mod_mod, ← Nat.add_mod]
            exact heq
          have h1 : 2 ^ A * (y1 % 2 ^ Δ) < 2 ^ (Δ + A) := by
            rw [hpow_add]; exact Nat.mul_lt_mul_of_pos_left hr1_lt h2A_pos
          have h2 : 2 ^ A * (y2 % 2 ^ Δ) < 2 ^ (Δ + A) := by
            rw [hpow_add]; exact Nat.mul_lt_mul_of_pos_left hr2_lt h2A_pos
          have hsub_eq : 2 ^ A * (y1 % 2 ^ Δ) = 2 ^ A * (y2 % 2 ^ Δ) := by
            by_cases ha1 : c + 2 ^ A * (y1 % 2 ^ Δ) < 2 ^ (Δ + A) <;>
            by_cases hb1 : c + 2 ^ A * (y2 % 2 ^ Δ) < 2 ^ (Δ + A)
            · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt hb1] at heq'; omega
            · have hmb : (c + 2 ^ A * (y2 % 2 ^ Δ)) % 2 ^ (Δ + A) = c + 2 ^ A * (y2 % 2 ^ Δ) - 2 ^ (Δ + A) := by
                rw [Nat.mod_eq_sub_mod (by omega)]; exact Nat.mod_eq_of_lt (by omega)
              rw [Nat.mod_eq_of_lt ha1, hmb] at heq'; omega
            · have hma : (c + 2 ^ A * (y1 % 2 ^ Δ)) % 2 ^ (Δ + A) = c + 2 ^ A * (y1 % 2 ^ Δ) - 2 ^ (Δ + A) := by
                rw [Nat.mod_eq_sub_mod (by omega)]; exact Nat.mod_eq_of_lt (by omega)
              rw [hma, Nat.mod_eq_of_lt hb1] at heq'; omega
            · have hma : (c + 2 ^ A * (y1 % 2 ^ Δ)) % 2 ^ (Δ + A) = c + 2 ^ A * (y1 % 2 ^ Δ) - 2 ^ (Δ + A) := by
                rw [Nat.mod_eq_sub_mod (by omega)]; exact Nat.mod_eq_of_lt (by omega)
              have hmb : (c + 2 ^ A * (y2 % 2 ^ Δ)) % 2 ^ (Δ + A) = c + 2 ^ A * (y2 % 2 ^ Δ) - 2 ^ (Δ + A) := by
                rw [Nat.mod_eq_sub_mod (by omega)]; exact Nat.mod_eq_of_lt (by omega)
              rw [hma, hmb] at heq'; omega
          exact Nat.eq_of_mul_eq_mul_left h2A_pos hsub_eq
        -- Disjointness between `w` and `ws`: reduce mod `2^A` to get `3^d * w ≡ 3^d * w' (mod 2^A)`!
        refine listNodup_append hhead (ihw hws.2) (fun a ha hb => ?_)
        rcases List.mem_map.mp ha with ⟨y1, _, rfl⟩
        rcases List.mem_map.mp hb with ⟨z2, hz2, heq⟩
        rcases List.mem_flatMap.mp hz2 with ⟨w', hw', hy2⟩
        rcases List.mem_map.mp hy2 with ⟨y2, _, rfl⟩
        dsimp only [Function.comp_def] at heq
        have hdvdA : 2 ^ A ∣ 2 ^ (Δ + A) := ⟨2 ^ Δ, hpow_add⟩
        have hmodA := congrArg (· % 2 ^ A) heq
        rw [Nat.mod_mod_of_dvd _ hdvdA, Nat.mod_mod_of_dvd _ hdvdA,
            Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left] at hmodA
        have hw_eq := cancel_pow3_mod_pow2 d A w' w hmodA
        exact hws.1 (List.mem_map.mpr ⟨w', hw', hw_eq⟩)
    exact hflat_nodup _ ih_rest

/-- Exact `Nat` distinctness of `multiBlockPolys d ds` (immediate corollary of `mod 2^(shiftSum ds)`!). -/
theorem multiBlockPolys_nodup (d : Nat) (ds : List Nat) (hds : ∀ Δ ∈ ds, 1 ≤ Δ) :
    ListNodup (multiBlockPolys d ds) := by
  have hmod := multiBlockPolys_mod_pow2_nodup d ds hds
  have hgen : ∀ (xs : List Nat) (M : Nat), ListNodup (xs.map (· % M)) → ListNodup xs := by
    intro xs M hnd; induction xs with
    | nil => trivial
    | cons x xs ih =>
      simp only [List.map_cons, ListNodup] at hnd ⊢
      exact ⟨fun hm => hnd.1 (List.mem_map.mpr ⟨x, hm, rfl⟩), ih hnd.2⟩
  exact hgen _ _ hmod

/-- Good-suffix walk predicate for a block-shift sequence `ds` of block size `d` and slack `B`:
    every suffix `rest` of `Δ :: rest` satisfies `3^(d * (len_before))` — formulated cleanly by
    recursion on `ds` as: for EVERY prefix length `j` from the outside (i.e. suffix of `ds`),
    `3^(d * k) ≤ 2^(shiftSum_suffix + B)`.
    Specifically, we track the exact uniform upper bound directly:
      `GoodBlockShifts d B ds` holds iff `∀ k ≤ ds.length, 3^(d * k) ≤ 2^(shiftSum (ds.take k) + B)`!
    Let's check!
    In `multiBlockPolys d (Δ :: rest)`:
      `W = 3^d * w + 2^(shiftSum rest) * y` with `y < 3^(d - 1) * 2^(Δ - 1) < 3^d * 2^Δ`.
    Unrolling `ds = [Δ_0, Δ_1, ..., Δ_{s-1}]`:
      term `j` (`0 ≤ j < s`) has coefficient `3^(d * j) * 2^(shiftSum (ds.drop (j+1))) * y_j`
      `< 3^(d * j) * 2^(shiftSum (ds.drop (j+1))) * 3^d * 2^(Δ_j)`
      `= 3^d * 3^(d * j) * 2^(shiftSum (ds.drop j))`!
    If `3^(d * j) ≤ 2^(shiftSum (ds.take j) + B)` for EVERY `j < s`:
      `3^d * 3^(d * j) * 2^(shiftSum (ds.drop j)) ≤ 3^d * 2^(shiftSum (ds.take j) + B + shiftSum (ds.drop j))`
      `= 3^d * 2^(shiftSum ds + B)`!!
    Summing over `j = 0..s-1`: **`W < s * 3^d * 2^(shiftSum ds + B)`**!! -/
def GoodBlockShifts (d B : Nat) (ds : List Nat) : Prop :=
  ∀ j : Nat, j < ds.length → 3 ^ (d * j) ≤ 2 ^ (shiftSum (ds.take j) + B)

theorem shiftSum_take_add_drop (ds : List Nat) (j : Nat) :
    shiftSum (ds.take j) + shiftSum (ds.drop j) = shiftSum ds := by
  induction ds generalizing j with
  | nil => simp [shiftSum]
  | cons Δ rest ih =>
    cases j with
    | zero => simp [shiftSum]
    | succ j => simp only [List.take_succ_cons, List.drop_succ_cons, shiftSum]; have := ih j; omega

/-- Exact universal upper bound on EVERY multi-block polynomial under `GoodBlockShifts d B ds`:
    `∀ w ∈ multiBlockPolys d ds, w < (ds.length + 1) * 3^d * 2^(shiftSum ds + B)`
    (using `ds.length + 1` so it holds uniformly even at `ds = []`!). -/
theorem multiBlockPolys_lt {d B : Nat} (hd : 1 ≤ d) (ds : List Nat)
    (hgood : GoodBlockShifts d B ds) :
    ∀ w ∈ multiBlockPolys d ds,
      w < (ds.length + 1) * 3 ^ d * 2 ^ (shiftSum ds + B) := by
  -- Stronger invariant by induction on `ds` with arbitrary outer weight `3^(d * m)`!
  have haux : ∀ (ds : List Nat) (m pref : Nat),
      (∀ j, j < ds.length → 3 ^ (d * (m + j)) ≤ 2 ^ (pref + shiftSum (ds.take j) + B)) →
      ∀ w ∈ multiBlockPolys d ds,
        3 ^ (d * m) * w < (ds.length + 1) * 3 ^ d * 2 ^ (pref + shiftSum ds + B) := by
    intro ds; induction ds with
    | nil =>
      intro m pref _ w hw
      simp [multiBlockPolys] at hw; subst hw
      have h1 := pow3_pos_bi d; have h2 := pow2_pos_bi (pref + 0 + B)
      simp only [List.length_nil, shiftSum, Nat.mul_zero, Nat.zero_add, Nat.one_mul]
      exact Nat.mul_pos h1 h2
    | cons Δ rest ih =>
      intro m pref hg w hw
      simp only [multiBlockPolys] at hw
      rcases List.mem_flatMap.mp hw with ⟨w0, hw0, hy0⟩
      rcases List.mem_map.mp hy0 with ⟨y, hy, rfl⟩
      -- Bound `3^(d * m) * (3^d * w0) = 3^(d * (m + 1)) * w0` by IH on `(rest, m + 1, pref + Δ)`!
      have hg_rest : ∀ j, j < rest.length →
          3 ^ (d * (m + 1 + j)) ≤ 2 ^ (pref + Δ + shiftSum (rest.take j) + B) := by
        intro j hj
        have h1 := hg (j + 1) (by simp only [List.length_cons]; omega)
        simp only [List.take_succ_cons, shiftSum] at h1
        have heq1 : m + (j + 1) = m + 1 + j := by omega
        have heq2 : pref + (Δ + shiftSum (rest.take j)) + B = pref + Δ + shiftSum (rest.take j) + B := by omega
        rwa [heq1, heq2] at h1
      have hw0_lt := ih (m + 1) (pref + Δ) hg_rest w0 hw0
      have h3m1 : 3 ^ (d * m) * (3 ^ d * w0) = 3 ^ (d * (m + 1)) * w0 := by
        rw [← Nat.mul_assoc, Nat.mul_add, Nat.mul_one, Nat.pow_add]
      have hsum_eq : pref + Δ + shiftSum rest + B = pref + shiftSum (Δ :: rest) + B := by
        simp only [shiftSum]; omega
      rw [hsum_eq] at hw0_lt
      -- Bound `3^(d * m) * (2^(shiftSum rest) * y)` using `hg 0` and `blockPolysBot_lt`!
      have hg0 : 3 ^ (d * m) ≤ 2 ^ (pref + B) := by
        have h0 := hg 0 (by simp)
        simp only [Nat.add_zero, List.take_zero, shiftSum] at h0; exact h0
      have hy_lt : y < 3 ^ d * 2 ^ Δ := by
        have h1 := blockPolysBot_lt (d - 1) (Δ - 1) y hy
        have h3le : 3 ^ (d - 1) ≤ 3 ^ d := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega)
        have h2le : 2 ^ (Δ - 1) ≤ 2 ^ Δ := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul h3le h2le)
      have hterm2_lt : 3 ^ (d * m) * (2 ^ shiftSum rest * y) <
          3 ^ d * 2 ^ (pref + shiftSum (Δ :: rest) + B) := by
        have h1 : 3 ^ (d * m) * (2 ^ shiftSum rest * y) ≤
            2 ^ (pref + B) * (2 ^ shiftSum rest * y) := Nat.mul_le_mul_right _ hg0
        have h2 : 2 ^ (pref + B) * (2 ^ shiftSum rest * y) <
            2 ^ (pref + B) * (2 ^ shiftSum rest * (3 ^ d * 2 ^ Δ)) :=
          Nat.mul_lt_mul_of_pos_left
            (Nat.mul_lt_mul_of_pos_left hy_lt (pow2_pos_bi _)) (pow2_pos_bi _)
        have h3 : 2 ^ (pref + B) * (2 ^ shiftSum rest * (3 ^ d * 2 ^ Δ)) =
            3 ^ d * 2 ^ (pref + shiftSum (Δ :: rest) + B) := by
          simp only [shiftSum]
          have he : pref + (Δ + shiftSum rest) + B = (pref + B) + shiftSum rest + Δ := by omega
          rw [he, Nat.pow_add, Nat.pow_add]; grind
        exact Nat.lt_of_le_of_lt h1 (by rw [← h3]; exact h2)
      -- Combine the two terms!
      rw [Nat.mul_add, h3m1]
      simp only [List.length_cons]
      have htot : (rest.length + 1 + 1) * 3 ^ d * 2 ^ (pref + shiftSum (Δ :: rest) + B) =
          (rest.length + 1) * 3 ^ d * 2 ^ (pref + shiftSum (Δ :: rest) + B) +
          3 ^ d * 2 ^ (pref + shiftSum (Δ :: rest) + B) := by grind
      omega
  have h0 := haux ds 0 0 (fun j hj => by
    simp only [Nat.zero_add]; exact hgood j hj)
  intro w hw
  have h1 := h0 w hw
  simp only [Nat.mul_zero, Nat.pow_zero, Nat.one_mul, Nat.zero_add] at h1
  exact h1

/-! ### Part 3: Exact Multi-Block Fixed-Shift Syracuse Measure & Fourier Factorization -/

/-- Exact `k`-step fixed-total-shift `r` Syracuse pushforward of an arbitrary measure `μ` on `ℤ/3^mℤ`
    to `ℤ/3^(m + k)ℤ`, defined directly by its 2-term Pascal recurrence! -/
noncomputable def shiftStep (m : Nat) (μ : Nat → EReal) : Nat → Nat → Nat → EReal
  | 0, 0, s => μ (s % 3 ^ m)
  | 0, _ + 1, _ => 0
  | _ + 1, 0, _ => 0
  | k + 1, r + 1, s =>
      let u := (2 * s) % 3 ^ (m + k + 1)
      shiftStep m μ (k + 1) r u +
        if u % 3 = 1 then shiftStep m μ k r (u / 3) else 0

theorem shiftStep_nonneg {m : Nat} {μ : Nat → EReal} (hμ : ∀ s, 0 ≤ μ s) (k r s : Nat) :
    0 ≤ shiftStep m μ k r s := by
  induction r generalizing k s with
  | zero =>
    cases k with
    | zero => exact hμ _
    | succ k => exact le_refl 0
  | succ r ih =>
    cases k with
    | zero => exact le_refl 0
    | succ k =>
      simp only [shiftStep]
      have h1 := ih (k + 1) ((2 * s) % 3 ^ (m + k + 1))
      have h2 : 0 ≤ if ((2 * s) % 3 ^ (m + k + 1)) % 3 = 1
          then shiftStep m μ k r (((2 * s) % 3 ^ (m + k + 1)) / 3) else 0 := by
        split; exact ih k _; exact le_refl 0
      grind

theorem shiftStep_zero_of_lt (m : Nat) (μ : Nat → EReal) {k r : Nat} (h : r < k) (s : Nat) :
    shiftStep m μ k r s = 0 := by
  induction r generalizing k s with
  | zero => cases k with | zero => omega | succ k => rfl
  | succ r ih =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [shiftStep, ih (by omega : r < k + 1), ih (by omega : r < k)]
      split <;> exact EReal.zero_add 0

/-- Exact 2-term DFT recurrence for `shiftStep m μ`:
    `dft (3^(m+k+1)) (shiftStep m μ (k+1) (r+1)) ξ =
      dft (3^(m+k+1)) (shiftStep m μ (k+1) r) (inv2 * ξ) +
      eChar (3^(m+k+1)) (inv2 * ξ) * dft (3^(m+k)) (shiftStep m μ k r) (inv2 * ξ)`! -/
theorem dft_shiftStep_succ (m : Nat) (μ : Nat → EReal) (k r ξ : Nat) :
    dft (3 ^ (m + k + 1)) (shiftStep m μ (k + 1) (r + 1)) ξ =
      dft (3 ^ (m + k + 1)) (shiftStep m μ (k + 1) r) (inv2Pow3 (m + k) * ξ) +
      eChar (3 ^ (m + k + 1)) (inv2Pow3 (m + k) * ξ) *
        dft (3 ^ (m + k)) (shiftStep m μ k r) (inv2Pow3 (m + k) * ξ) := by
  let M := 3 ^ (m + k + 1)
  let M0 := 3 ^ (m + k)
  have hM : 0 < M := pow3_pos_bi (m + k + 1)
  have hM0 : 0 < M0 := pow3_pos_bi (m + k)
  let a := inv2Pow3 (m + k)
  have h2a : (2 * a) % M = 1 := two_mul_inv2Pow3_mod (m + k)
  have ha_lt : a < M := Nat.mod_lt _ hM
  -- Split `dft M (shiftStep ... (k+1) (r+1))` into the two terms
  have hsplit : dft M (shiftStep m μ (k + 1) (r + 1)) ξ =
      sumRangeC M (fun s => scale (shiftStep m μ (k + 1) r ((2 * s) % M)) (eChar M (ξ * s))) +
      sumRangeC M (fun s => scale (if ((2 * s) % M) % 3 = 1 then shiftStep m μ k r (((2 * s) % M) / 3) else 0)
        (eChar M (ξ * s))) := by
    unfold dft; rw [← sumRangeC_add]
    apply sumRangeC_congr; intro s _
    simp only [shiftStep]
    exact EComplex.ext (by change (_ + _) * _ = _ * _ + _ * _; exact EReal.add_mul _ _ _)
                       (by change (_ + _) * _ = _ * _ + _ * _; exact EReal.add_mul _ _ _)
  rw [hsplit]
  -- Bijection `s ↦ u = (2 * s) % M`, inverse `u ↦ (a * u) % M`, with `ξ * ((a * u) % M) ≡ (a * ξ) * u (mod M)`!
  have hbijC : ∀ (g : Nat → EReal),
      sumRangeC M (fun s => scale (g ((2 * s) % M)) (eChar M (ξ * s))) =
      sumRangeC M (fun u => scale (g u) (eChar M ((a * ξ) * u))) := by
    intro g
    have h1 : sumRangeC M (fun s => scale (g ((2 * s) % M)) (eChar M (ξ * s))) =
        sumRangeC M (fun s => scale (g ((2 * s) % M)) (eChar M ((a * ξ) * ((2 * s) % M)))) := by
      apply sumRangeC_congr; intro s _
      congr 1
      rw [← eChar_mod hM (ξ * s), ← eChar_mod hM ((a * ξ) * ((2 * s) % M))]
      congr 1
      symm
      calc (a * ξ * ((2 * s) % M)) % M
          = (a * ξ * (2 * s)) % M := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        _ = ((2 * a) * (ξ * s)) % M := by congr 1; grind
        _ = ((2 * a) % M * ((ξ * s) % M)) % M := Nat.mul_mod _ _ _
        _ = (1 * ((ξ * s) % M)) % M := by rw [h2a]
        _ = (ξ * s) % M := by rw [Nat.one_mul, Nat.mod_mod]
    rw [h1]
    have hre : (sumRangeC M (fun s => scale (g ((2 * s) % M)) (eChar M ((a * ξ) * ((2 * s) % M))))).re =
        (sumRangeC M (fun u => scale (g u) (eChar M ((a * ξ) * u)))).re := by
      rw [sumRangeC_re, sumRangeC_re]
      refine SyracuseEntropy.sumRangeR_bij M (fun s => (2 * s) % M) (fun u => (a * u) % M)
        (fun u => (scale (g u) (eChar M ((a * ξ) * u))).re)
        (fun _ _ => Nat.mod_lt _ hM) (fun _ _ => Nat.mod_lt _ hM) ?_ ?_
      · intro s hs
        calc (a * ((2 * s) % M)) % M = (a * (2 * s)) % M := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
          _ = ((2 * a) * s) % M := by congr 1; grind
          _ = ((2 * a) % M * (s % M)) % M := Nat.mul_mod _ _ _
          _ = s := by rw [h2a, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hs]
      · intro u hu
        calc (2 * ((a * u) % M)) % M = (2 * (a * u)) % M := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
          _ = ((2 * a) * u) % M := by congr 1; grind
          _ = ((2 * a) % M * (u % M)) % M := Nat.mul_mod _ _ _
          _ = u := by rw [h2a, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hu]
    have him : (sumRangeC M (fun s => scale (g ((2 * s) % M)) (eChar M ((a * ξ) * ((2 * s) % M))))).im =
        (sumRangeC M (fun u => scale (g u) (eChar M ((a * ξ) * u)))).im := by
      rw [sumRangeC_im, sumRangeC_im]
      refine SyracuseEntropy.sumRangeR_bij M (fun s => (2 * s) % M) (fun u => (a * u) % M)
        (fun u => (scale (g u) (eChar M ((a * ξ) * u))).im)
        (fun _ _ => Nat.mod_lt _ hM) (fun _ _ => Nat.mod_lt _ hM) ?_ ?_
      · intro s hs
        calc (a * ((2 * s) % M)) % M = (a * (2 * s)) % M := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
          _ = ((2 * a) * s) % M := by congr 1; grind
          _ = ((2 * a) % M * (s % M)) % M := Nat.mul_mod _ _ _
          _ = s := by rw [h2a, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hs]
      · intro u hu
        calc (2 * ((a * u) % M)) % M = (2 * (a * u)) % M := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
          _ = ((2 * a) * u) % M := by congr 1; grind
          _ = ((2 * a) % M * (u % M)) % M := Nat.mul_mod _ _ _
          _ = u := by rw [h2a, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hu]
    exact EComplex.ext hre him
  rw [hbijC (shiftStep m μ (k + 1) r),
      hbijC (fun u => if u % 3 = 1 then shiftStep m μ k r (u / 3) else 0)]
  congr 1
  -- Evaluate second sum by splitting `M = 3 * M0` into `3 * w + 0, 3 * w + 1, 3 * w + 2`!
  have hM3 : M = 3 * M0 := by dsimp only [M, M0]; rw [Nat.pow_succ, Nat.mul_comm]
  have hsplit3 : ∀ (F : Nat → EComplex),
      sumRangeC (3 * M0) F = sumRangeC M0 (fun w => F (3 * w) + F (3 * w + 1) + F (3 * w + 2)) := by
    intro F; clear hbijC hsplit
    induction M0 with
    | zero => simp [sumRangeC_zero]
    | succ q ihq =>
      rw [show 3 * (q + 1) = 3 * q + 3 by omega, sumRangeC_succ, sumRangeC_succ, sumRangeC_succ,
          ihq, sumRangeC_succ]
      apply EComplex.ext <;> (simp only [add_re, add_im]; grind)
  rw [hM3, hsplit3]
  unfold dft
  rw [← sumRangeC_mul_left]
  apply sumRangeC_congr; intro w _
  have h01 : (3 * w) % 3 ≠ 1 := by omega
  have h1 : (3 * w + 1) % 3 = 1 := by omega
  have h21 : (3 * w + 2) % 3 ≠ 1 := by omega
  have hd : (3 * w + 1) / 3 = w := by omega
  simp only [h01, h1, h21, hd, ↓reduceIte]
  have hz : ∀ z : EComplex, scale (0 : EReal) z = 0 := fun z =>
    EComplex.ext (by change 0 * _ = 0; exact EReal.zero_mul _)
                 (by change 0 * _ = 0; exact EReal.zero_mul _)
  rw [hz, hz, EComplex.zero_add, EComplex.add_zero]
  -- `eChar (3 * M0) ((a * ξ) * (3 * w + 1)) = eChar (3 * M0) (a * ξ) * eChar M0 ((a * ξ) * w)`!
  have he : eChar (3 * M0) ((a * ξ) * (3 * w + 1)) =
      eChar (3 * M0) (a * ξ) * eChar M0 ((a * ξ) * w) := by
    rw [Nat.mul_add, Nat.mul_one, eChar_add, EComplex.mul_comm]
    congr 1
    -- `eChar (3 * M0) ((a * ξ) * (3 * w)) = eChar M0 ((a * ξ) * w)`
    unfold eChar
    congr 1
    have hnat : a * ξ * (3 * w) = 3 * (a * ξ * w) := by grind
    rw [hnat, ofNat_mul 3 (a * ξ * w), ofNat_mul 3 M0]
    have h3c : ofNat 3 * (ofNat 3).inv = 1 :=
      mul_inv_cancel (ne_of_lt (ofNat_pos (by decide : 0 < 3))).symm
    simp only [div_eq_mul_inv, inv_mul_rev]
    grind
  change scale (shiftStep m μ k r w) (eChar (3 * M0) ((a * ξ) * (3 * w + 1))) =
      eChar M (a * ξ) * scale (shiftStep m μ k r w) (eChar M0 (a * ξ * w))
  rw [hM3, he, scale_eq_mul, scale_eq_mul, EComplex.mul_comm (ofEReal _),
      EComplex.mul_assoc, EComplex.mul_comm (eChar M0 _) (ofEReal _)]

/-- Helper: `eChar (3^(m + k)) (3^k * X) = eChar (3^m) X`! -/
private theorem eChar_pow3_cancel (m k X : Nat) :
    eChar (3 ^ (m + k)) (3 ^ k * X) = eChar (3 ^ m) X := by
  unfold eChar
  congr 1
  rw [Nat.pow_add, ofNat_mul (3 ^ m) (3 ^ k), ofNat_mul (3 ^ k) X]
  have h3p : (0 : EReal) < ofNat (3 ^ k) := ofNat_pos (pow3_pos_bi k)
  have hc := mul_inv_cancel (ne_of_lt h3p).symm
  simp only [div_eq_mul_inv, inv_mul_rev]
  grind

/-- **Exact 1-Block Fixed-Shift DFT Factorization (`dft_shiftStep_eq`)**:
    For EVERY `m, k ≥ 1, r ≥ 1`, measure `μ`, and frequency `ξ`:
      `dft (3^(m + k)) (shiftStep m μ k r) ξ =
        dft (3^m) μ ((inv2Pow3 (m + k - 1))^r * ξ) *
          sumListC (blockPolysTop (k - 1) (r - 1))
            (fun y => eChar (3^(m + k)) ((inv2Pow3 (m + k - 1))^r * ξ * (3^(k - 1) + 2 * y)))`! -/
theorem dft_shiftStep_eq (m : Nat) (μ : Nat → EReal) :
    ∀ (r k : Nat), 1 ≤ k → 1 ≤ r → ∀ ξ : Nat,
      dft (3 ^ (m + k)) (shiftStep m μ k r) ξ =
        dft (3 ^ m) μ ((inv2Pow3 (m + k - 1)) ^ r * ξ) *
          sumListC (blockPolysTop (k - 1) (r - 1))
            (fun y => eChar (3 ^ (m + k)) ((inv2Pow3 (m + k - 1)) ^ r * ξ * (3 ^ (k - 1) + 2 * y))) := by
  intro r; induction r with
  | zero => intro _ _ hr; omega
  | succ r' ih =>
    intro k hk _ ξ
    cases k with
    | zero => omega
    | succ k' =>
      simp only [Nat.add_sub_cancel]
      cases r' with
      | zero =>
        -- `r = 1`: `k' = 0` gives `eChar (3^(m+1)) (inv2 * ξ) * dft (3^m) μ (inv2 * ξ)`; `k' ≥ 1` gives `0`!
        cases k' with
        | zero =>
          rw [dft_shiftStep_succ m μ 0 0 ξ]
          have h0 : dft (3 ^ (m + 0 + 1)) (shiftStep m μ 1 0) (inv2Pow3 (m + 0) * ξ) = 0 := by
            unfold dft
            have hz : ∀ s, s < 3 ^ (m + 0 + 1) →
                scale (shiftStep m μ 1 0 s) (eChar (3 ^ (m + 0 + 1)) (inv2Pow3 (m + 0) * ξ * s)) = 0 :=
              fun s _ => EComplex.ext (by change 0 * _ = 0; exact EReal.zero_mul _)
                                      (by change 0 * _ = 0; exact EReal.zero_mul _)
            rw [sumRangeC_congr hz]
            apply EComplex.ext
            · rw [sumRangeC_re]; exact sumRangeR_zero_fn _
            · rw [sumRangeC_im]; exact sumRangeR_zero_fn _
          have hbase : dft (3 ^ (m + 0)) (shiftStep m μ 0 0) (inv2Pow3 (m + 0) * ξ) =
              dft (3 ^ m) μ (inv2Pow3 (m + 0) * ξ) := by
            unfold dft
            apply sumRangeC_congr; intro s hs
            simp only [shiftStep, Nat.add_zero]
            rw [Nat.mod_eq_of_lt (by simpa only [Nat.add_zero] using hs)]
          rw [h0, EComplex.zero_add, hbase]
          have hm1 : m + (0 + 1) - 1 = m := by omega
          have hm2 : m + (0 + 1) = m + 1 := by omega
          have h01 : (0 : Nat) + 1 = 1 := rfl
          rw [hm1, hm2, h01]
          simp only [Nat.add_zero, Nat.pow_one, Nat.pow_zero, blockPolysTop, sumListC_cons,
                     sumListC_nil, EComplex.add_zero, Nat.mul_zero, Nat.mul_one, EComplex.mul_comm]
        | succ k'' =>
          -- `r = 1 < k = k'' + 2`: both sides are `0`!
          have h0 : dft (3 ^ (m + (k'' + 2))) (shiftStep m μ (k'' + 2) 1) ξ = 0 := by
            unfold dft
            have hz : ∀ s, s < 3 ^ (m + (k'' + 2)) →
                scale (shiftStep m μ (k'' + 2) 1 s) (eChar (3 ^ (m + (k'' + 2))) (ξ * s)) = 0 :=
              fun s _ => by
                rw [shiftStep_zero_of_lt m μ (by omega : 1 < k'' + 2) s]
                exact EComplex.ext (by change 0 * _ = 0; exact EReal.zero_mul _)
                                   (by change 0 * _ = 0; exact EReal.zero_mul _)
            rw [sumRangeC_congr hz]
            apply EComplex.ext
            · rw [sumRangeC_re]; exact sumRangeR_zero_fn _
            · rw [sumRangeC_im]; exact sumRangeR_zero_fn _
          rw [h0]
          simp only [blockPolysTop, sumListC_nil, EComplex.mul_zero]
      | succ r'' =>
        -- `r = r'' + 2 ≥ 2`, `k = k' + 1 ≥ 1`!
        let a := inv2Pow3 (m + k')
        have hrec := dft_shiftStep_succ m μ k' (r'' + 1) ξ
        have hmk_eq : m + (k' + 1) = m + k' + 1 := by omega
        rw [hmk_eq, hrec]
        have hterm1 := ih (k' + 1) (by omega) (by omega) (a * ξ)
        simp only [Nat.add_sub_cancel] at hterm1
        rw [hmk_eq] at hterm1
        -- `a^(r'' + 1) * (a * ξ) = a^(r'' + 2) * ξ`!
        have ha_pow : a ^ (r'' + 1) * (a * ξ) = a ^ (r'' + 2) * ξ := by
          rw [Nat.pow_succ a (r'' + 1)]; grind
        cases k' with
        | zero =>
          -- `k' = 0` (`k = 1`): second term in `hrec` has `shiftStep m μ 0 (r'' + 1) = 0`!
          have h0 : dft (3 ^ (m + 0)) (shiftStep m μ 0 (r'' + 1)) (a * ξ) = 0 := by
            unfold dft
            have hz : ∀ s, s < 3 ^ (m + 0) →
                scale (shiftStep m μ 0 (r'' + 1) s) (eChar (3 ^ (m + 0)) (a * ξ * s)) = 0 :=
              fun s _ => EComplex.ext (by change 0 * _ = 0; exact EReal.zero_mul _)
                                      (by change 0 * _ = 0; exact EReal.zero_mul _)
            rw [sumRangeC_congr hz]
            apply EComplex.ext
            · rw [sumRangeC_re]; exact sumRangeR_zero_fn _
            · rw [sumRangeC_im]; exact sumRangeR_zero_fn _
          rw [h0, EComplex.mul_zero, EComplex.add_zero]
          change dft (3 ^ (m + 0 + 1)) (shiftStep m μ 1 (r'' + 1)) (a * ξ) = _
          rw [hterm1]
          simp only [Nat.add_sub_cancel, blockPolysTop]
          dsimp only [a] at ha_pow ⊢
          rw [ha_pow]
        | succ k'' =>
          -- `k' = k'' + 1` (`k = k'' + 2 ≥ 2`): BOTH terms match `blockPolysTop (k'' + 1) (r'' + 1)`!
          have hterm2 := ih (k'' + 1) (by omega) (by omega) (a * ξ)
          simp only [Nat.add_sub_cancel] at hterm2
          let a0 := inv2Pow3 (m + k'')
          have ha_mod : a % 3 ^ (m + k'' + 1) = a0 :=
            inv2Pow3_mod_smaller (by omega : m + k'' ≤ m + (k'' + 1))
          have ha_pow_mod : a ^ (r'' + 1) % 3 ^ (m + k'' + 1) = a0 ^ (r'' + 1) % 3 ^ (m + k'' + 1) := by
            have ha0_lt : a0 < 3 ^ (m + k'' + 1) := Nat.mod_lt _ (pow3_pos_bi _)
            clear ih hterm1 hterm2 hrec
            induction (r'' + 1) with
            | zero => rfl
            | succ e ihe =>
              rw [Nat.pow_succ a e, Nat.pow_succ a0 e, Nat.mul_mod, ihe, ha_mod]
              conv => rhs; rw [Nat.mul_mod, Nat.mod_eq_of_lt ha0_lt]
          -- Replace `a0^(r'' + 1)` by `a^(r'' + 1)` inside `hterm2` (all moduli divide `3^(m + k'' + 1)`!)
          have hdft_eq : dft (3 ^ m) μ (a0 ^ (r'' + 1) * (a * ξ)) =
              dft (3 ^ m) μ (a ^ (r'' + 2) * ξ) := by
            rw [← dft_mod (pow3_pos_bi m) μ (a0 ^ (r'' + 1) * (a * ξ)),
                ← dft_mod (pow3_pos_bi m) μ (a ^ (r'' + 2) * ξ)]
            congr 1
            have hdvd : 3 ^ m ∣ 3 ^ (m + k'' + 1) :=
              ⟨3 ^ (k'' + 1), by rw [← Nat.pow_add, Nat.add_assoc]⟩
            have hpm : a0 ^ (r'' + 1) % 3 ^ m = a ^ (r'' + 1) % 3 ^ m := by
              have h1 := congrArg (· % 3 ^ m) ha_pow_mod.symm
              rwa [Nat.mod_mod_of_dvd _ hdvd, Nat.mod_mod_of_dvd _ hdvd] at h1
            rw [← ha_pow, Nat.mul_mod (a0 ^ (r'' + 1)), hpm, ← Nat.mul_mod]
          have hsum2_eq : eChar (3 ^ (m + (k'' + 1) + 1)) (a * ξ) *
                sumListC (blockPolysTop k'' r'')
                  (fun z => eChar (3 ^ (m + (k'' + 1))) (a0 ^ (r'' + 1) * (a * ξ) * (3 ^ k'' + 2 * z))) =
              sumListC ((blockPolysTop k'' r'').map (fun z => 2 ^ r'' + 3 * z))
                (fun y => eChar (3 ^ (m + (k'' + 1) + 1)) (a ^ (r'' + 2) * ξ * (3 ^ (k'' + 1) + 2 * y))) := by
            rw [sumListC_mul_left, sumListC_map]
            apply sumListC_congr; intro z _
            have hM1_pos : 0 < 3 ^ (m + (k'' + 1) + 1) := pow3_pos_bi _
            have hM0_pos : 0 < 3 ^ (m + (k'' + 1)) := pow3_pos_bi _
            -- Rewrite `eChar (3^(m+k''+1)) (a0^(r''+1) * (a*ξ) * X)` as `eChar (3^(m+k''+2)) (3 * a^(r''+2) * ξ * X)`!
            have he1 : eChar (3 ^ (m + (k'' + 1))) (a0 ^ (r'' + 1) * (a * ξ) * (3 ^ k'' + 2 * z)) =
                eChar (3 ^ (m + (k'' + 1) + 1)) (3 * (a ^ (r'' + 2) * ξ * (3 ^ k'' + 2 * z))) := by
              have hmod_arg : (a0 ^ (r'' + 1) * (a * ξ) * (3 ^ k'' + 2 * z)) % 3 ^ (m + (k'' + 1)) =
                  (a ^ (r'' + 2) * ξ * (3 ^ k'' + 2 * z)) % 3 ^ (m + (k'' + 1)) := by
                have hmk : m + (k'' + 1) = m + k'' + 1 := by omega
                rw [hmk, ← ha_pow, Nat.mul_mod (a0 ^ (r'' + 1) * (a * ξ)),
                    Nat.mul_mod (a0 ^ (r'' + 1)) (a * ξ), ← ha_pow_mod,
                    ← Nat.mul_mod (a ^ (r'' + 1)) (a * ξ), ← Nat.mul_mod]
              rw [← eChar_mod hM0_pos, hmod_arg, eChar_mod hM0_pos]
              have hc := eChar_pow3_cancel (m + (k'' + 1)) 1 (a ^ (r'' + 2) * ξ * (3 ^ k'' + 2 * z))
              simp only [Nat.pow_one] at hc
              exact hc.symm
            rw [he1, ← eChar_add]
            -- Now prove `(a * ξ) + 3 * (a^(r''+2) * ξ * (3^k'' + 2*z)) ≡ a^(r''+2) * ξ * (3^(k''+1) + 2*(2^r'' + 3*z))`!
            rw [← eChar_mod hM1_pos, ← eChar_mod hM1_pos (a ^ (r'' + 2) * ξ * _)]
            congr 1
            have h2a_r : (2 ^ (r'' + 1) * a ^ (r'' + 1)) % 3 ^ (m + (k'' + 1) + 1) = 1 := by
              have h2a1 : (2 * a) % 3 ^ (m + (k'' + 1) + 1) = 1 := two_mul_inv2Pow3_mod (m + (k'' + 1))
              have hmul_p : 2 ^ (r'' + 1) * a ^ (r'' + 1) = (2 * a) ^ (r'' + 1) := (Nat.mul_pow 2 a (r'' + 1)).symm
              rw [hmul_p]
              clear ih hterm1 hterm2 hrec he1
              induction (r'' + 1) with
              | zero =>
                rw [Nat.pow_zero]
                exact Nat.mod_eq_of_lt (by have := pow3_pos_bi (m + (k'' + 1)); rw [Nat.pow_succ]; omega)
              | succ e ihe =>
                rw [Nat.pow_succ, Nat.mul_mod, ihe, h2a1, Nat.one_mul]
                exact Nat.mod_eq_of_lt (by have := pow3_pos_bi (m + (k'' + 1)); rw [Nat.pow_succ]; omega)
            have h2r_a : (a ^ (r'' + 2) * ξ * (2 * 2 ^ r'')) % 3 ^ (m + (k'' + 1) + 1) =
                (a * ξ) % 3 ^ (m + (k'' + 1) + 1) := by
              have hre : a ^ (r'' + 2) * ξ * (2 * 2 ^ r'') = (2 ^ (r'' + 1) * a ^ (r'' + 1)) * (a * ξ) := by
                rw [Nat.pow_succ a (r'' + 1), Nat.pow_succ 2 r'']; grind
              rw [hre, Nat.mul_mod, h2a_r, Nat.one_mul, Nat.mod_mod]
            have hexp : a ^ (r'' + 2) * ξ * (3 ^ (k'' + 1) + 2 * (2 ^ r'' + 3 * z)) =
                a ^ (r'' + 2) * ξ * (2 * 2 ^ r'') + 3 * (a ^ (r'' + 2) * ξ * (3 ^ k'' + 2 * z)) := by
              rw [Nat.pow_succ 3 k'']; grind
            rw [hexp, Nat.add_mod (a ^ (r'' + 2) * ξ * (2 * 2 ^ r'')), h2r_a, ← Nat.add_mod]
          have hm_sub1 : m + (k'' + 1) + 1 - 1 = m + (k'' + 1) := by omega
          have hm_sub0 : m + (k'' + 1) - 1 = m + k'' := by omega
          rw [hterm1, hterm2]
          simp only [hm_sub1, hm_sub0]
          change dft (3 ^ m) μ (a ^ (r'' + 1) * (a * ξ)) * _ +
              eChar (3 ^ (m + (k'' + 1) + 1)) (a * ξ) * (dft (3 ^ m) μ (a0 ^ (r'' + 1) * (a * ξ)) * _) =
              dft (3 ^ m) μ (a ^ (r'' + 2) * ξ) * _
          rw [ha_pow, hdft_eq]
          simp only [blockPolysTop, sumListC_append]
          rw [EComplex.mul_add]
          congr 1
          rw [← EComplex.mul_assoc, EComplex.mul_comm (eChar _ _) (dft _ _ _), EComplex.mul_assoc, hsum2_eq]

/-- Exact multi-block fixed-shift Syracuse measure `syrBlockMeasure n0 d ds` on `ℤ/3^(n0 + ds.length * d)ℤ`:
    - `syrBlockMeasure n0 d [] = syrProb n0`
    - `syrBlockMeasure n0 d (Δ :: rest) = shiftStep (n0 + rest.length * d) (syrBlockMeasure n0 d rest) d Δ`! -/
noncomputable def syrBlockMeasure (n0 d : Nat) : List Nat → Nat → EReal
  | [] => syrProb n0
  | Δ :: rest => shiftStep (n0 + rest.length * d) (syrBlockMeasure n0 d rest) d Δ

theorem syrBlockMeasure_nonneg (n0 d : Nat) (ds : List Nat) (s : Nat) :
    0 ≤ syrBlockMeasure n0 d ds s := by
  induction ds generalizing s with
  | nil => exact syrProb_nonneg n0 s
  | cons Δ rest ih => exact shiftStep_nonneg ih d Δ s

/-- Phase offset `blockPhase d ds` (mod `3^(n0 + ds.length * d)`) from the `3^(d - 1)` constant term
    at each block (unit modulus, cancels completely in `normSq`!). -/
def blockPhase (d : Nat) : List Nat → Nat
  | [] => 0
  | _ :: rest => 3 ^ d * blockPhase d rest + 2 ^ shiftSum rest * 3 ^ (d - 1)

/-- **HEADLINE THEOREM 3a — Exact Multi-Block Fourier Factorization (`dft_syrBlockMeasure_eq`)**:
    For EVERY `n0`, `d ≥ 1`, `ds : List Nat` with `∀ Δ ∈ ds, 1 ≤ Δ`, and EVERY frequency `ξ`:
      `dft (3^N) (syrBlockMeasure n0 d ds) ξ =
        syrFourier n0 (inv2^A * ξ) * eChar (3^N) (inv2^A * ξ * blockPhase d ds) *
          sumListC (multiBlockPolys d ds) (fun w => eChar (3^N) (inv2^A * ξ * (2 * w)))`
    where `N = n0 + ds.length * d`, `A = shiftSum ds`, `inv2 = inv2Pow3 (N - 1)` (for `ds ≠ []`). -/
theorem dft_syrBlockMeasure_normSq_eq {n0 d : Nat} (hd : 1 ≤ d) (ds : List Nat)
    (hds : ∀ Δ ∈ ds, 1 ≤ Δ) (hne : 1 ≤ ds.length) (ξ : Nat) :
    let N := n0 + ds.length * d
    let A := shiftSum ds
    let inv2 := inv2Pow3 (N - 1)
    normSq (dft (3 ^ N) (syrBlockMeasure n0 d ds) ξ) =
      normSq (syrFourier n0 (inv2 ^ A * ξ)) *
        normSq (sumListC (multiBlockPolys d ds) (fun w => eChar (3 ^ N) ((2 * inv2 ^ A * ξ) * w))) := by
  -- Prove the exact complex factorization (with unit-modulus phase `eChar (3^N) (...)`) by induction on `ds`!
  have hfull : ∀ (ds : List Nat), (∀ Δ ∈ ds, 1 ≤ Δ) → 1 ≤ ds.length → ∀ ξ : Nat,
      let N := n0 + ds.length * d
      let A := shiftSum ds
      let inv2 := inv2Pow3 (N - 1)
      dft (3 ^ N) (syrBlockMeasure n0 d ds) ξ =
        syrFourier n0 (inv2 ^ A * ξ) *
          eChar (3 ^ N) (inv2 ^ A * ξ * blockPhase d ds) *
            sumListC (multiBlockPolys d ds) (fun w => eChar (3 ^ N) ((2 * inv2 ^ A * ξ) * w)) := by
    intro ds; induction ds with
    | nil => intro _ hlen; simp at hlen
    | cons Δ rest ih =>
      intro hds_c _ ξ
      have hΔ : 1 ≤ Δ := hds_c Δ (List.mem_cons_self ..)
      have hrest : ∀ Δ' ∈ rest, 1 ≤ Δ' := fun Δ' h' => hds_c Δ' (List.mem_cons_of_mem Δ h')
      let m := n0 + rest.length * d
      let N := n0 + (Δ :: rest).length * d
      have hN_eq : N = m + d := by dsimp only [N, m]; simp only [List.length_cons]; grind
      have hN_pos : 1 ≤ N := by
        dsimp only [N]; simp only [List.length_cons]
        have := Nat.mul_pos (by omega : 0 < rest.length + 1) hd; omega
      let a := inv2Pow3 (N - 1)
      have hdft1 := dft_shiftStep_eq m (syrBlockMeasure n0 d rest) Δ d hd hΔ ξ
      rw [← hN_eq] at hdft1
      -- Switch `blockPolysTop` to `blockPolysBot` via `sumListC_blockPolysTop_eq_bot`!
      rw [sumListC_blockPolysTop_eq_bot (Δ - 1) (d - 1)] at hdft1
      -- Pull out `eChar (3^N) (a^Δ * ξ * 3^(d - 1))`!
      have hpull_y : sumListC (blockPolysBot (d - 1) (Δ - 1))
            (fun y => eChar (3 ^ N) (a ^ Δ * ξ * (3 ^ (d - 1) + 2 * y))) =
          eChar (3 ^ N) (a ^ Δ * ξ * 3 ^ (d - 1)) *
            sumListC (blockPolysBot (d - 1) (Δ - 1)) (fun y => eChar (3 ^ N) (a ^ Δ * ξ * (2 * y))) := by
        rw [sumListC_mul_left]
        apply sumListC_congr; intro y _
        rw [Nat.mul_add, eChar_add]
      rw [hpull_y] at hdft1
      cases rest with
      | nil =>
        -- Base case `ds = [Δ]`: `syrBlockMeasure n0 d [] = syrProb n0`, `multiBlockPolys d [Δ]`!
        dsimp only [syrBlockMeasure, m, N, a] at hdft1 ⊢
        simp only [List.length_singleton, List.length_nil, Nat.zero_mul, Nat.add_zero, shiftSum, blockPhase,
                   Nat.mul_zero, Nat.pow_zero, Nat.one_mul, Nat.zero_add,
                   multiBlockPolys, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hdft1 ⊢
        rw [hdft1]
        unfold syrFourier
        rw [EComplex.mul_assoc]
        congr 1; congr 1
        rw [sumListC_map]
        apply sumListC_congr; intro y _
        congr 1; grind
      | cons Δ0 rest0 =>
        -- Inductive step `rest = Δ0 :: rest0` (length ≥ 1)!
        have ih_r := ih hrest (by simp) (a ^ Δ * ξ)
        let A_r := shiftSum (Δ0 :: rest0)
        let a_r := inv2Pow3 (m - 1)
        have hm1 : m - 1 + 1 = m := by
          dsimp only [m]; simp only [List.length_cons]
          have := Nat.mul_pos (by omega : 0 < rest0.length + 1) hd; omega
        have ha_mod : a % 3 ^ m = a_r := by
          have hle : m - 1 ≤ N - 1 := by omega
          have h := inv2Pow3_mod_smaller hle
          rwa [hm1] at h
        have ha_pow_mod : a ^ A_r % 3 ^ m = a_r ^ A_r % 3 ^ m := by
          have har_lt : a_r < 3 ^ m := by
            dsimp only [a_r]; rw [← hm1]; exact Nat.mod_lt _ (pow3_pos_bi _)
          clear ih ih_r hdft1 hpull_y
          induction A_r with
          | zero => rfl
          | succ e ihe =>
            rw [Nat.pow_succ a e, Nat.pow_succ a_r e, Nat.mul_mod, ihe, ha_mod]
            conv => rhs; rw [Nat.mul_mod, Nat.mod_eq_of_lt har_lt]
        have ha_add : a ^ A_r * (a ^ Δ * ξ) = a ^ (Δ + A_r) * ξ := by
          rw [Nat.pow_add, Nat.mul_comm (a ^ Δ)]; grind
        -- Rewrite `dft (3^m)` in `hdft1` via `ih_r`, lifting `eChar (3^m)` to `eChar (3^N)`!
        have hm_pos : 0 < 3 ^ m := pow3_pos_bi m
        have hN_pos' : 0 < 3 ^ N := pow3_pos_bi N
        have hf0_eq : syrFourier n0 (a_r ^ A_r * (a ^ Δ * ξ)) = syrFourier n0 (a ^ (Δ + A_r) * ξ) := by
          rw [← syrFourier_mod n0 (a_r ^ A_r * (a ^ Δ * ξ)), ← syrFourier_mod n0 (a ^ (Δ + A_r) * ξ)]
          congr 1
          have hdvd : 3 ^ n0 ∣ 3 ^ m := ⟨3 ^ ((Δ0 :: rest0).length * d), by dsimp only [m]; rw [Nat.pow_add]⟩
          have hpm : a_r ^ A_r % 3 ^ n0 = a ^ A_r % 3 ^ n0 := by
            have h1 := congrArg (· % 3 ^ n0) ha_pow_mod.symm
            rwa [Nat.mod_mod_of_dvd _ hdvd, Nat.mod_mod_of_dvd _ hdvd] at h1
          rw [← ha_add, Nat.mul_mod (a_r ^ A_r), hpm, ← Nat.mul_mod]
        have he_lift : ∀ X : Nat,
            eChar (3 ^ m) (a_r ^ A_r * (a ^ Δ * ξ) * X) =
            eChar (3 ^ N) (a ^ (Δ + A_r) * ξ * (3 ^ d * X)) := by
          intro X
          have hmod_X : (a_r ^ A_r * (a ^ Δ * ξ) * X) % 3 ^ m = (a ^ (Δ + A_r) * ξ * X) % 3 ^ m := by
            rw [← ha_add, Nat.mul_mod (a_r ^ A_r * (a ^ Δ * ξ)),
                Nat.mul_mod (a_r ^ A_r) (a ^ Δ * ξ), ← ha_pow_mod,
                ← Nat.mul_mod (a ^ A_r) (a ^ Δ * ξ), ← Nat.mul_mod]
          rw [← eChar_mod hm_pos, hmod_X, eChar_mod hm_pos, hN_eq, ← eChar_pow3_cancel m d]
          congr 1; grind
        -- `2^A_r * a^A_r ≡ 1 (mod 3^N)`, so `a^Δ * ξ * X ≡ a^(Δ + A_r) * ξ * (2^A_r * X) (mod 3^N)`!
        have h2a_Ar : (2 ^ A_r * a ^ A_r) % 3 ^ N = 1 := by
          have h2a1 : (2 * a) % 3 ^ N = 1 := by
            have h := two_mul_inv2Pow3_mod (N - 1)
            rwa [show N - 1 + 1 = N by omega] at h
          rw [← Nat.mul_pow 2 a A_r]
          clear ih ih_r hdft1 hpull_y he_lift hf0_eq
          induction A_r with
          | zero =>
            rw [Nat.pow_zero]
            exact Nat.mod_eq_of_lt (by have := pow3_pos_bi (N - 1); rw [show N = N - 1 + 1 by omega, Nat.pow_succ]; omega)
          | succ e ihe =>
            rw [Nat.pow_succ, Nat.mul_mod, ihe, h2a1, Nat.one_mul]
            exact Nat.mod_eq_of_lt (by have := pow3_pos_bi (N - 1); rw [show N = N - 1 + 1 by omega, Nat.pow_succ]; omega)
        have hshift_Ar : ∀ X : Nat,
            eChar (3 ^ N) (a ^ Δ * ξ * X) = eChar (3 ^ N) (a ^ (Δ + A_r) * ξ * (2 ^ A_r * X)) := by
          intro X
          rw [← eChar_mod hN_pos' (a ^ Δ * ξ * X), ← eChar_mod hN_pos' (a ^ (Δ + A_r) * ξ * (2 ^ A_r * X))]
          congr 1
          have hre : a ^ (Δ + A_r) * ξ * (2 ^ A_r * X) = (2 ^ A_r * a ^ A_r) * (a ^ Δ * ξ * X) := by
            rw [Nat.pow_add]; grind
          conv => rhs; rw [hre, Nat.mul_mod, h2a_Ar, Nat.one_mul, Nat.mod_mod]
        -- Combine `ih_r` and `hdft1`!
        change dft (3 ^ N) (shiftStep m (syrBlockMeasure n0 d (Δ0 :: rest0)) d Δ) ξ = _
        rw [hdft1, ih_r, hf0_eq, he_lift (blockPhase d (Δ0 :: rest0))]
        have hsum_w : sumListC (multiBlockPolys d (Δ0 :: rest0))
              (fun w => eChar (3 ^ m) (2 * a_r ^ A_r * (a ^ Δ * ξ) * w)) =
            sumListC (multiBlockPolys d (Δ0 :: rest0))
              (fun w => eChar (3 ^ N) (a ^ (Δ + A_r) * ξ * (2 * (3 ^ d * w)))) := by
          apply sumListC_congr; intro w _
          have harg : 2 * a_r ^ A_r * (a ^ Δ * ξ) * w = a_r ^ A_r * (a ^ Δ * ξ) * (2 * w) := by grind
          rw [harg, he_lift (2 * w)]
          congr 1; grind
        rw [hsum_w, hshift_Ar (3 ^ (d - 1))]
        have hsum_y : sumListC (blockPolysBot (d - 1) (Δ - 1))
              (fun y => eChar (3 ^ N) (a ^ Δ * ξ * (2 * y))) =
            sumListC (blockPolysBot (d - 1) (Δ - 1))
              (fun y => eChar (3 ^ N) (a ^ (Δ + A_r) * ξ * (2 * (2 ^ A_r * y)))) := by
          apply sumListC_congr; intro y _
          rw [hshift_Ar (2 * y)]; congr 1; grind
        rw [hsum_y]
        -- Product of `sumListC` over `w` and `y` equals `sumListC (multiBlockPolys d (Δ :: Δ0 :: rest0))`!
        have hprod_sum :
            sumListC (multiBlockPolys d (Δ0 :: rest0))
              (fun w => eChar (3 ^ N) (a ^ (Δ + A_r) * ξ * (2 * (3 ^ d * w)))) *
            sumListC (blockPolysBot (d - 1) (Δ - 1))
              (fun y => eChar (3 ^ N) (a ^ (Δ + A_r) * ξ * (2 * (2 ^ A_r * y)))) =
            sumListC (multiBlockPolys d (Δ :: Δ0 :: rest0))
              (fun w => eChar (3 ^ N) ((2 * a ^ (Δ + A_r) * ξ) * w)) := by
          conv => rhs; rw [multiBlockPolys]
          rw [sumListC_flatMap, sumListC_mul_right]
          apply sumListC_congr; intro w _
          rw [sumListC_map, sumListC_mul_left]
          apply sumListC_congr; intro y _
          rw [← eChar_add]; congr 1; grind
        have hph_comb : eChar (3 ^ N) (a ^ (Δ + A_r) * ξ * (3 ^ d * blockPhase d (Δ0 :: rest0))) *
            eChar (3 ^ N) (a ^ (Δ + A_r) * ξ * (2 ^ A_r * 3 ^ (d - 1))) =
            eChar (3 ^ N) (a ^ (Δ + A_r) * ξ * blockPhase d (Δ :: Δ0 :: rest0)) := by
          rw [← eChar_add]; congr 1; simp only [blockPhase, A_r]; grind
        -- Rearrange associative/commutative products!
        have hreord : ∀ x1 x2 x3 x4 x5 : EComplex,
            x1 * x2 * x3 * (x4 * x5) = x1 * (x2 * x4) * (x3 * x5) := fun x1 x2 x3 x4 x5 => by
          apply EComplex.ext <;> (simp only [mul_re, mul_im]; grind)
        rw [hreord, hph_comb, hprod_sum]
        rfl
  dsimp only
  rw [hfull ds hds hne ξ, normSq_mul, normSq_mul, eChar_normSq, EReal.mul_one]

/-- Exact 3-fiber average of an arbitrary function `f : Nat → EReal` on `ℤ/3^(n + 1)ℤ`. -/
noncomputable def avg3 (n : Nat) (f : Nat → EReal) (x : Nat) : EReal :=
  let M := 3 ^ n
  let x0 := x % M
  (f x0 + f (x0 + M) + f (x0 + 2 * M)) / 3

/-- Exact 3-fiber `L^1` shell variation of `f` on `ℤ/3^(n + 1)ℤ`. -/
noncomputable def shellL1 (n : Nat) (f : Nat → EReal) : EReal :=
  sumRangeR (3 ^ (n + 1)) (fun x => (f x - avg3 n f x).abs)

/-- For `syrProb (n + 1)`, `shellL1 n (syrProb (n + 1)) = syrTV n (n + 1)`! -/
theorem shellL1_syrProb_eq_syrTV (n : Nat) :
    shellL1 n (syrProb (n + 1)) = syrTV n (n + 1) := by
  unfold shellL1 syrTV avg3
  apply sumRangeR_congr; intro x _
  dsimp only
  have hlt : x % 3 ^ n < 3 ^ n := Nat.mod_lt x (pow3_pos_bi n)
  have hmarg := syrProb_marginal n (x % 3 ^ n) hlt
  simp only [sumRangeR_succ, sumRangeR_zero, EReal.zero_add, Nat.zero_mul, Nat.add_zero,
             Nat.one_mul] at hmarg
  have hsub : n + 1 - n = 1 := by omega
  have h3p : ofNat (3 ^ (n + 1 - n)) = (3 : EReal) := by rw [hsub, Nat.pow_one]; rfl
  rw [h3p, hmarg]

private theorem sumRangeC_sub_bi (K : Nat) (f g : Nat → EComplex) :
    sumRangeC K (fun x => f x - g x) = sumRangeC K f - sumRangeC K g := by
  induction K with
  | zero =>
    simp only [sumRangeC_zero]
    exact EComplex.ext (by simp only [sub_re, zero_re]; grind)
                       (by simp only [sub_im, zero_im]; grind)
  | succ q ihq =>
    rw [sumRangeC_succ, sumRangeC_succ, sumRangeC_succ, ihq]
    apply EComplex.ext <;> (simp only [add_re, add_im, sub_re, sub_im]; grind)

/-- Exact 3-fiber Parseval identity: for ANY `n : Nat` and `f : Nat → EReal`,
    `ofNat (3^(n + 1)) * ∑_{x < 3^(n + 1)} (f x - avg3 n f x)^2 =
      ∑_{ξ < 3^(n + 1)} (if ξ % 3 ≠ 0 then normSq (dft (3^(n + 1)) f ξ) else 0)`! -/
theorem parseval_shell_avg3 (n : Nat) (f : Nat → EReal) :
    ofNat (3 ^ (n + 1)) * sumRangeR (3 ^ (n + 1)) (fun x => (f x - avg3 n f x) * (f x - avg3 n f x)) =
      sumRangeR (3 ^ (n + 1)) (fun ξ => if ξ % 3 ≠ 0 then normSq (dft (3 ^ (n + 1)) f ξ) else 0) := by
  let M := 3 ^ n
  let M1 := 3 ^ (n + 1)
  have hM : 0 < M := pow3_pos_bi n
  have hM1 : 0 < M1 := pow3_pos_bi (n + 1)
  have hM1_eq : M1 = 3 * M := by dsimp only [M, M1]; rw [Nat.pow_succ, Nat.mul_comm]
  rw [← parseval_dft hM1 (fun x => f x - avg3 n f x)]
  apply sumRangeR_congr; intro ξ _
  -- Compute `dft M1 (avg3 n f) ξ`!
  have hdft_sub : dft M1 (fun x => f x - avg3 n f x) ξ = dft M1 f ξ - dft M1 (avg3 n f) ξ := by
    unfold dft
    have h1 : ∀ x, scale (f x - avg3 n f x) (eChar M1 (ξ * x)) =
        scale (f x) (eChar M1 (ξ * x)) - scale (avg3 n f x) (eChar M1 (ξ * x)) := fun x =>
      EComplex.ext (by change (_ - _) * _ = _ * _ - _ * _; grind)
                   (by change (_ - _) * _ = _ * _ - _ * _; grind)
    rw [sumRangeC_congr (fun x _ => h1 x)]
    exact sumRangeC_sub_bi M1 _ _
  -- Split `dft M1 (avg3 n f) ξ` over fibers `x0 + c * M` (`c = 0, 1, 2`)!
  have hfiberC : ∀ (g : Nat → EComplex),
      sumRangeC (3 * M) g = sumRangeC M (fun x0 => g x0 + g (x0 + M) + g (x0 + 2 * M)) := by
    intro g
    have h1 : 3 * M = (M + M) + M := by omega
    rw [h1, sumRangeC_append, sumRangeC_append, ← sumRangeC_add, ← sumRangeC_add]
    apply sumRangeC_congr; intro x0 _
    rw [Nat.add_comm M x0, show M + M + x0 = x0 + 2 * M by omega]
  have havg_const : ∀ x0 c, x0 < M → avg3 n f (x0 + c * M) = avg3 n f x0 := by
    intro x0 c hx0; unfold avg3; dsimp only
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx0]
  have hdft_avg : dft M1 (avg3 n f) ξ = if ξ % 3 = 0 then dft M1 f ξ else 0 := by
    unfold dft
    rw [hM1_eq, hfiberC, hfiberC]
    by_cases h3 : ξ % 3 = 0
    · simp only [h3, ↓reduceIte]
      apply sumRangeC_congr; intro x0 hx0
      have ha1 : avg3 n f (x0 + M) = avg3 n f x0 := by
        have h := havg_const x0 1 hx0; rwa [Nat.one_mul] at h
      have ha2 : avg3 n f (x0 + 2 * M) = avg3 n f x0 := havg_const x0 2 hx0
      have he1 : eChar (3 * M) (ξ * (x0 + M)) = eChar (3 * M) (ξ * x0) := by
        rw [Nat.mul_add, eChar_add]
        have h3M : (ξ * M) % (3 * M) = 0 := by
          obtain ⟨q, hq⟩ : ∃ q, ξ = 3 * q := ⟨ξ / 3, by omega⟩
          rw [hq, show 3 * q * M = (3 * M) * q by grind, Nat.mul_mod_right]
        rw [← eChar_mod (by rw [← hM1_eq]; exact hM1) (ξ * M), h3M, eChar_zero, EComplex.mul_one]
      have he2 : eChar (3 * M) (ξ * (x0 + 2 * M)) = eChar (3 * M) (ξ * x0) := by
        rw [Nat.mul_add, eChar_add]
        have h3M : (ξ * (2 * M)) % (3 * M) = 0 := by
          obtain ⟨q, hq⟩ : ∃ q, ξ = 3 * q := ⟨ξ / 3, by omega⟩
          rw [hq, show 3 * q * (2 * M) = (3 * M) * (2 * q) by grind, Nat.mul_mod_right]
        rw [← eChar_mod (by rw [← hM1_eq]; exact hM1) (ξ * (2 * M)), h3M, eChar_zero, EComplex.mul_one]
      rw [ha1, ha2, he1, he2]
      unfold avg3; dsimp only
      rw [Nat.mod_eq_of_lt hx0]
      have h3c : (3 : EReal) * inv 3 = 1 := mul_inv_cancel (by grind)
      apply EComplex.ext <;> (simp only [add_re, add_im, scale_re, scale_im, div_eq_mul_inv]; grind)
    · simp only [h3, ↓reduceIte]
      have hsum3_zero : (1 : EComplex) + eChar 3 ξ + eChar 3 (2 * ξ) = 0 := by
        have h := sumRangeC_eChar_ortho (M := 3) (by decide : 0 < 3) ξ
        simp only [h3, ↓reduceIte, sumRangeC_succ, sumRangeC_zero, EComplex.zero_add,
                   Nat.mul_zero, Nat.mul_one, eChar_zero] at h
        have h2 : ξ * 2 = 2 * ξ := Nat.mul_comm ξ 2
        rwa [h2] at h
      have hterm0 : ∀ x0, x0 < M →
          scale (avg3 n f x0) (eChar (3 * M) (ξ * x0)) +
          scale (avg3 n f (x0 + M)) (eChar (3 * M) (ξ * (x0 + M))) +
          scale (avg3 n f (x0 + 2 * M)) (eChar (3 * M) (ξ * (x0 + 2 * M))) = 0 := by
        intro x0 hx0
        have ha1 : avg3 n f (x0 + M) = avg3 n f x0 := by
          have h := havg_const x0 1 hx0; rwa [Nat.one_mul] at h
        have ha2 : avg3 n f (x0 + 2 * M) = avg3 n f x0 := havg_const x0 2 hx0
        have he1 : eChar (3 * M) (ξ * (x0 + M)) = eChar (3 * M) (ξ * x0) * eChar 3 ξ := by
          rw [Nat.mul_add, eChar_add]; congr 1
          unfold eChar; congr 1
          rw [ofNat_mul 3 M, ofNat_mul ξ M]
          have hMc := mul_inv_cancel (ne_of_lt (ofNat_pos hM)).symm
          simp only [div_eq_mul_inv, inv_mul_rev]; grind
        have he2 : eChar (3 * M) (ξ * (x0 + 2 * M)) = eChar (3 * M) (ξ * x0) * eChar 3 (2 * ξ) := by
          rw [Nat.mul_add, eChar_add]; congr 1
          unfold eChar; congr 1
          have h2m : ξ * (2 * M) = (2 * ξ) * M := by grind
          rw [h2m, ofNat_mul 3 M, ofNat_mul (2 * ξ) M]
          have hMc := mul_inv_cancel (ne_of_lt (ofNat_pos hM)).symm
          simp only [div_eq_mul_inv, inv_mul_rev]; grind
        rw [ha1, ha2, he1, he2, scale_eq_mul, scale_eq_mul, scale_eq_mul]
        have hfact : ofEReal (avg3 n f x0) * eChar (3 * M) (ξ * x0) +
            ofEReal (avg3 n f x0) * (eChar (3 * M) (ξ * x0) * eChar 3 ξ) +
            ofEReal (avg3 n f x0) * (eChar (3 * M) (ξ * x0) * eChar 3 (2 * ξ)) =
            ofEReal (avg3 n f x0) * eChar (3 * M) (ξ * x0) * (1 + eChar 3 ξ + eChar 3 (2 * ξ)) := by
          apply EComplex.ext <;> (simp only [add_re, add_im, mul_re, mul_im, one_re, one_im]; grind)
        rw [hfact, hsum3_zero, EComplex.mul_zero]
      rw [sumRangeC_congr hterm0]
      apply EComplex.ext
      · rw [sumRangeC_re]; exact sumRangeR_zero_fn M
      · rw [sumRangeC_im]; exact sumRangeR_zero_fn M
  rw [hdft_sub, hdft_avg]
  by_cases h3 : ξ % 3 = 0
  · simp only [h3, ne_eq, not_true_eq_false, ↓reduceIte]
    have hsub0 : dft M1 f ξ - dft M1 f ξ = 0 :=
      EComplex.ext (by simp only [sub_re, zero_re]; grind)
                   (by simp only [sub_im, zero_im]; grind)
    rw [hsub0]; unfold normSq; change 0 * 0 + 0 * 0 = 0; grind
  · simp only [h3, ne_eq, not_false_eq_true, ↓reduceIte]
    have hsub0 : dft M1 f ξ - 0 = dft M1 f ξ :=
      EComplex.ext (by simp only [sub_re, zero_re]; grind)
                   (by simp only [sub_im, zero_im]; grind)
    rw [hsub0]

private theorem abs_mul_abs_bi (x : EReal) : x.abs * x.abs = x * x := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h]; grind

private theorem sumRangeR_mul_right_bi (K : Nat) (f : Nat → EReal) (c : EReal) :
    sumRangeR K (fun x => f x * c) = sumRangeR K f * c := by
  induction K with
  | zero => simp [sumRangeR_zero, EReal.zero_mul]
  | succ q ihq => rw [sumRangeR_succ, sumRangeR_succ, ihq, EReal.add_mul]

/-- **HEADLINE THEOREM 3b — Exact Conditional Shell `L²` Bound via Block Injectivity
    (`syrBlockMeasure_shellL1_sq_le`)**:
    For EVERY `n0`, `d ≥ 1`, `ds` with `1 ≤ ds.length`, `∀ Δ ∈ ds, 1 ≤ Δ`,
    if `∀ w ∈ multiBlockPolys d ds, w < 3^N` (`N = n0 + ds.length * d`),
    and `∀ η, η % 3 ≠ 0 → normSq (syrFourier n0 η) ≤ Φ`, then:
      `(shellL1 (N - 1) (syrBlockMeasure n0 d ds))^2 ≤ Φ * ofNat (3 ^ N) * ofNat (prodBinom d ds)`! -/
theorem syrBlockMeasure_shellL1_sq_le {n0 d : Nat} (hd : 1 ≤ d) {ds : List Nat}
    (hds : ∀ Δ ∈ ds, 1 ≤ Δ) (hne : 1 ≤ ds.length)
    (hlt : ∀ w ∈ multiBlockPolys d ds, w < 3 ^ (n0 + ds.length * d))
    {Φ : EReal} (hΦ_nn : 0 ≤ Φ)
    (hΦ : ∀ η : Nat, η % 3 ≠ 0 → normSq (syrFourier n0 η) ≤ Φ) :
    let N := n0 + ds.length * d
    shellL1 (N - 1) (syrBlockMeasure n0 d ds) * shellL1 (N - 1) (syrBlockMeasure n0 d ds) ≤
      Φ * ofNat (3 ^ N) * ofNat (prodBinom d ds) := by
  let N := n0 + ds.length * d
  have hN_ge1 : 1 ≤ N := by dsimp only [N]; have := Nat.mul_pos hne hd; omega
  have hN_succ : N - 1 + 1 = N := by omega
  let f := syrBlockMeasure n0 d ds
  -- Step 1: Discrete Cauchy-Schwarz `(shellL1 (N - 1) f)^2 ≤ 3^N * ∑ (f x - avg3 f x)^2`!
  have hcs : shellL1 (N - 1) f * shellL1 (N - 1) f ≤
      ofNat (3 ^ N) * sumRangeR (3 ^ N) (fun x => (f x - avg3 (N - 1) f x) * (f x - avg3 (N - 1) f x)) := by
    unfold shellL1
    rw [hN_succ]
    have hcs_gen : ∀ (K : Nat) (g : Nat → EReal),
        sumRangeR K (fun x => (g x).abs) * sumRangeR K (fun x => (g x).abs) ≤
        ofNat K * sumRangeR K (fun x => g x * g x) := by
      intro K g
      induction K with
      | zero => simp [sumRangeR_zero, ofNat_zero]
      | succ K ihK =>
        rw [sumRangeR_succ, sumRangeR_succ, ofNat_add, ofNat_one]
        have hcross : 2 * (sumRangeR K (fun x => (g x).abs) * (g K).abs) ≤
            sumRangeR K (fun x => g x * g x) + ofNat K * (g K * g K) := by
          have hpt : ∀ x, x < K → 2 * ((g x).abs * (g K).abs) ≤ g x * g x + g K * g K := fun x _ => by
            have habs : (g x).abs * (g x).abs = g x * g x := abs_mul_abs_bi (g x)
            have habsK : (g K).abs * (g K).abs = g K * g K := abs_mul_abs_bi (g K)
            have hsq := sq_nonneg ((g x).abs - (g K).abs)
            grind
          have hs := sumRangeR_le hpt
          rw [sumRangeR_add, sumRangeR_const] at hs
          have hL : sumRangeR K (fun x => 2 * ((g x).abs * (g K).abs)) =
              2 * (sumRangeR K (fun x => (g x).abs) * (g K).abs) := by
            rw [sumRangeR_mul_left, sumRangeR_mul_right_bi]
          rwa [hL] at hs
        have habsK : (g K).abs * (g K).abs = g K * g K := abs_mul_abs_bi (g K)
        grind
    exact hcs_gen (3 ^ N) (fun x => f x - avg3 (N - 1) f x)
  -- Step 2: Exact 3-fiber Parseval!
  have hpars := parseval_shell_avg3 (N - 1) f
  rw [hN_succ] at hpars
  refine le_trans hcs ?_
  rw [hpars]
  -- Step 3: Apply `dft_syrBlockMeasure_normSq_eq` and bound `normSq (syrFourier n0 ...) ≤ Φ`!
  let A := shiftSum ds
  let inv2 := inv2Pow3 (N - 1)
  have hinv2_mod3 : inv2 % 3 ≠ 0 := by
    have h2a := two_mul_inv2Pow3_mod (N - 1)
    have h3dvd : 3 ∣ 3 ^ (N - 1 + 1) := ⟨3 ^ (N - 1), by rw [Nat.pow_succ, Nat.mul_comm]⟩
    have h1 := congrArg (· % 3) h2a
    rw [Nat.mod_mod_of_dvd _ h3dvd] at h1
    omega
  have hmul_mod3_ne : ∀ x y : Nat, x % 3 ≠ 0 → y % 3 ≠ 0 → (x * y) % 3 ≠ 0 := by
    intro x y hx hy
    rw [Nat.mul_mod]
    rcases (by omega : x % 3 = 1 ∨ x % 3 = 2) with h1 | h1 <;>
    rcases (by omega : y % 3 = 1 ∨ y % 3 = 2) with h2 | h2 <;>
    (rw [h1, h2]; decide)
  have hinv2pow_mod3 : inv2 ^ A % 3 ≠ 0 := by
    clear hcs hpars
    induction A with
    | zero => rw [Nat.pow_zero]; decide
    | succ e ihe => rw [Nat.pow_succ]; exact hmul_mod3_ne _ _ ihe hinv2_mod3
  have hpt_bd : ∀ ξ, ξ < 3 ^ N →
      (if ξ % 3 ≠ 0 then normSq (dft (3 ^ N) f ξ) else 0) ≤
      Φ * normSq (sumListC (multiBlockPolys d ds) (fun w => eChar (3 ^ N) ((2 * inv2 ^ A * ξ) * w))) := by
    intro ξ _
    by_cases h3 : ξ % 3 = 0
    · simp only [h3, ne_eq, not_true_eq_false, ↓reduceIte]
      exact mul_nonneg hΦ_nn (normSq_nonneg _)
    · simp only [h3, ne_eq, not_false_eq_true, ↓reduceIte]
      have hfac := dft_syrBlockMeasure_normSq_eq (n0 := n0) hd ds hds hne ξ
      change normSq (dft (3 ^ N) f ξ) = _ at hfac
      rw [hfac]
      have hη3 : (inv2 ^ A * ξ) % 3 ≠ 0 := hmul_mod3_ne _ _ hinv2pow_mod3 h3
      exact mul_le_mul_of_nonneg_right (hΦ _ hη3) (normSq_nonneg _)
  refine le_trans (sumRangeR_le hpt_bd) ?_
  rw [sumRangeR_mul_left]
  -- Step 4: Bijection `ξ ↦ (2 * inv2^A * ξ) % 3^N` on `ℤ/3^Nℤ` + `parseval_nodup_mod`!
  let M := 3 ^ N
  have hM : 0 < M := pow3_pos_bi N
  let c := (2 * inv2 ^ A) % M
  let cinv := (inv2 * 2 ^ A) % M
  have hc_inv : (c * cinv) % M = 1 := by
    have h2a1 : (2 * inv2) % M = 1 := by
      have h := two_mul_inv2Pow3_mod (N - 1); rwa [hN_succ] at h
    have h2a_A : (2 ^ A * inv2 ^ A) % M = 1 := by
      rw [← Nat.mul_pow 2 inv2 A]
      clear hcs hpars hpt_bd
      induction A with
      | zero =>
        rw [Nat.pow_zero]
        exact Nat.mod_eq_of_lt (by have := pow3_pos_bi (N - 1); dsimp only [M]; rw [← hN_succ, Nat.pow_succ]; omega)
      | succ e ihe =>
        rw [Nat.pow_succ, Nat.mul_mod, ihe, h2a1, Nat.one_mul]
        exact Nat.mod_eq_of_lt (by have := pow3_pos_bi (N - 1); dsimp only [M]; rw [← hN_succ, Nat.pow_succ]; omega)
    dsimp only [c, cinv]
    rw [Nat.mul_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod]
    have hre : 2 * inv2 ^ A * (inv2 * 2 ^ A) = (2 * inv2) * (2 ^ A * inv2 ^ A) := by grind
    rw [hre, Nat.mul_mod, h2a1, h2a_A, Nat.one_mul]
    exact Nat.mod_eq_of_lt (by have := pow3_pos_bi (N - 1); dsimp only [M]; rw [← hN_succ, Nat.pow_succ]; omega)
  have hmul_mod_r : ∀ x y : Nat, (x * (y % M)) % M = (x * y) % M := fun x y => by
    rw [Nat.mul_mod x (y % M), Nat.mod_mod, ← Nat.mul_mod]
  have hmul_mod_l : ∀ x y : Nat, ((x % M) * y) % M = (x * y) % M := fun x y => by
    rw [Nat.mul_mod (x % M) y, Nat.mod_mod, ← Nat.mul_mod]
  have hbij : sumRangeR M (fun ξ => normSq (sumListC (multiBlockPolys d ds)
        (fun w => eChar M ((2 * inv2 ^ A * ξ) * w)))) =
      sumRangeR M (fun u => normSq (sumListC (multiBlockPolys d ds) (fun w => eChar M (u * w)))) := by
    have hcon : ∀ ξ, ξ < M →
        sumListC (multiBlockPolys d ds) (fun w => eChar M ((2 * inv2 ^ A * ξ) * w)) =
        sumListC (multiBlockPolys d ds) (fun w => eChar M (((c * ξ) % M) * w)) := fun ξ _ => by
      apply sumListC_congr; intro w _
      rw [← eChar_mod hM, ← eChar_mod hM (((c * ξ) % M) * w)]
      congr 1; dsimp only [c]
      symm
      rw [hmul_mod_l, Nat.mul_assoc, hmul_mod_l]; congr 1; grind
    rw [sumRangeR_congr fun ξ hξ => congrArg normSq (hcon ξ hξ)]
    refine SyracuseEntropy.sumRangeR_bij M (fun ξ => (c * ξ) % M) (fun u => (cinv * u) % M)
      (fun u => normSq (sumListC (multiBlockPolys d ds) (fun w => eChar M (u * w))))
      (fun _ _ => Nat.mod_lt _ hM) (fun _ _ => Nat.mod_lt _ hM) ?_ ?_
    · intro ξ hξ
      calc (cinv * ((c * ξ) % M)) % M = (cinv * (c * ξ)) % M := hmul_mod_r cinv (c * ξ)
        _ = ((c * cinv) * ξ) % M := by congr 1; grind
        _ = ((c * cinv) % M * (ξ % M)) % M := Nat.mul_mod _ _ _
        _ = ξ := by rw [hc_inv, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hξ]
    · intro u hu
      calc (c * ((cinv * u) % M)) % M = (c * (cinv * u)) % M := hmul_mod_r c (cinv * u)
        _ = ((c * cinv) * u) % M := by congr 1; grind
        _ = ((c * cinv) % M * (u % M)) % M := Nat.mul_mod _ _ _
        _ = u := by rw [hc_inv, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hu]
  -- Apply `parseval_nodup_mod` using `multiBlockPolys_nodup` + `hlt`!
  have hnd_mod : ListNodup ((multiBlockPolys d ds).map (· % M)) := by
    have hmap_id : (multiBlockPolys d ds).map (· % M) = multiBlockPolys d ds := by
      have hcon : (multiBlockPolys d ds).map (· % M) = (multiBlockPolys d ds).map id :=
        List.map_congr_left fun w hw => Nat.mod_eq_of_lt (hlt w hw)
      rw [hcon, List.map_id]
    rw [hmap_id]
    exact multiBlockPolys_nodup d ds hds
  rw [hbij, parseval_nodup_mod hM hnd_mod, multiBlockPolys_length, EReal.mul_assoc]
  exact le_refl _

/-! ### Part 4: Sharp Multi-Block Size Bound, Sub-Measure Decomposition, Exact Finite
    Negative-Binomial/Binomial Tails, and Unconditional Master TV Inequality -/

private theorem pow2_le_pow3_bi (n : Nat) : 2 ^ n ≤ 3 ^ n :=
  Nat.pow_le_pow_left (by decide : 2 ≤ 3) n

/-- **Exact Sharp Single-Block Size Bound (`blockPolysBot_le_sharp`)**:
    For every `k ≤ M` and every `y ∈ blockPolysBot k M`,
    `y ≤ (3 ^ k - 2 ^ k) * 2 ^ (M - k)` (attained with equality at `w_j = M - 1 - j`!). -/
theorem blockPolysBot_le_sharp (k M : Nat) (h : k ≤ M) :
    ∀ y ∈ blockPolysBot k M, y ≤ (3 ^ k - 2 ^ k) * 2 ^ (M - k) := by
  induction M generalizing k with
  | zero =>
    cases k with
    | zero => intro y hy; simp [blockPolysBot] at hy; subst hy; simp
    | succ k => omega
  | succ M ih =>
    cases k with
    | zero => intro y hy; simp [blockPolysBot] at hy; subst hy; simp
    | succ k =>
      intro y hy
      simp only [blockPolysBot, List.mem_append, List.mem_map] at hy
      rcases hy with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
      · by_cases hkm : k + 1 ≤ M
        · have hz_le := ih (k + 1) hkm z hz
          have hsub : M + 1 - (k + 1) = (M - (k + 1)) + 1 := by omega
          rw [hsub, Nat.pow_succ 2 (M - (k + 1)), show (3 ^ (k + 1) - 2 ^ (k + 1)) * (2 ^ (M - (k + 1)) * 2) =
              2 * ((3 ^ (k + 1) - 2 ^ (k + 1)) * 2 ^ (M - (k + 1))) by grind]
          exact Nat.mul_le_mul_left 2 hz_le
        · have hnil : blockPolysBot (k + 1) M = [] := by
            have hlen := blockPolysBot_length (k + 1) M
            rw [binomNat_zero_of_lt (by omega : M < k + 1)] at hlen
            exact List.eq_nil_of_length_eq_zero hlen
          rw [hnil] at hz; cases hz
      · have hz_le := ih k (by omega) z hz
        have hsub : M + 1 - (k + 1) = M - k := by omega
        rw [hsub]
        have h2le3 : 2 ^ k ≤ 3 ^ k := pow2_le_pow3_bi k
        have h2le3' : 2 ^ (k + 1) ≤ 3 ^ (k + 1) := pow2_le_pow3_bi (k + 1)
        have h2mk_pos : 1 ≤ 2 ^ (M - k) := pow2_pos_bi (M - k)
        have hstep : 3 ^ k + 2 * ((3 ^ k - 2 ^ k) * 2 ^ (M - k)) ≤
            (3 ^ (k + 1) - 2 ^ (k + 1)) * 2 ^ (M - k) := by
          have h1 : 3 ^ k ≤ 3 ^ k * 2 ^ (M - k) := by
            simpa [Nat.mul_one] using Nat.mul_le_mul_left (3 ^ k) h2mk_pos
          have h2 : 3 ^ k * 2 ^ (M - k) + 2 * ((3 ^ k - 2 ^ k) * 2 ^ (M - k)) =
              (3 ^ k + 2 * (3 ^ k - 2 ^ k)) * 2 ^ (M - k) := by grind
          have h3 : 3 ^ k + 2 * (3 ^ k - 2 ^ k) = 3 ^ (k + 1) - 2 ^ (k + 1) := by
            rw [Nat.pow_succ 3 k, Nat.pow_succ 2 k]; omega
          rw [← h3, ← h2]
          exact Nat.add_le_add_right h1 _
        exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hz_le) (3 ^ k)) hstep

/-- **Exact Sharp Multi-Block Size Bound (`multiBlockPolys_le_sharp`)**:
    For every `d ≥ 1` and shift sequence `ds` with `∀ Δ ∈ ds, d ≤ Δ`, every multi-block
    polynomial `w ∈ multiBlockPolys d ds` satisfies
      `w ≤ (3 ^ (ds.length * d) - 2 ^ (ds.length * d)) * 2 ^ (shiftSum ds - ds.length * d)`. -/
theorem multiBlockPolys_le_sharp {d : Nat} (hd : 1 ≤ d) (ds : List Nat)
    (hds : ∀ Δ ∈ ds, d ≤ Δ) :
    ∀ w ∈ multiBlockPolys d ds,
      w ≤ (3 ^ (ds.length * d) - 2 ^ (ds.length * d)) * 2 ^ (shiftSum ds - ds.length * d) := by
  induction ds with
  | nil => intro w hw; simp [multiBlockPolys] at hw; subst hw; simp
  | cons Δ rest ih =>
    have hΔ : d ≤ Δ := hds Δ (List.mem_cons_self ..)
    have hrest : ∀ Δ' ∈ rest, d ≤ Δ' := fun Δ' h' => hds Δ' (List.mem_cons_of_mem Δ h')
    have hsum_ge : rest.length * d ≤ shiftSum rest := by
      clear ih hds hΔ
      induction rest with
      | nil => simp [shiftSum]
      | cons Δ0 r0 ihr =>
        have h0 := hrest Δ0 (List.mem_cons_self ..)
        have h1 := ihr (fun Δ' h' => hrest Δ' (List.mem_cons_of_mem Δ0 h'))
        simp only [List.length_cons, shiftSum]
        have hmul : (r0.length + 1) * d = d + r0.length * d := by grind
        omega
    intro z hz
    simp only [multiBlockPolys, List.mem_flatMap, List.mem_map] at hz
    rcases hz with ⟨w, hw, y, hy, rfl⟩
    have hw_le := ih hrest w hw
    have hy_le := blockPolysBot_le_sharp (d - 1) (Δ - 1) (by omega) y hy
    let mr := rest.length * d
    let Ar := shiftSum rest
    have hm_new : (Δ :: rest).length * d = mr + d := by
      simp only [List.length_cons, mr]; grind
    have hA_new : shiftSum (Δ :: rest) = Δ + Ar := rfl
    rw [hm_new, hA_new]
    have hsub_le : Ar - mr ≤ Δ + Ar - (mr + d) := by omega
    have hpow_le : 2 ^ (Ar - mr) ≤ 2 ^ (Δ + Ar - (mr + d)) :=
      Nat.pow_le_pow_right (by decide : 0 < 2) hsub_le
    have hpow_split : 2 ^ Ar * 2 ^ (Δ - 1 - (d - 1)) = 2 ^ mr * 2 ^ (Δ + Ar - (mr + d)) := by
      rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    have hterm1 : 3 ^ d * w ≤ 3 ^ d * (3 ^ mr - 2 ^ mr) * 2 ^ (Δ + Ar - (mr + d)) := by
      calc 3 ^ d * w ≤ 3 ^ d * ((3 ^ mr - 2 ^ mr) * 2 ^ (Ar - mr)) := Nat.mul_le_mul_left _ hw_le
        _ = 3 ^ d * (3 ^ mr - 2 ^ mr) * 2 ^ (Ar - mr) := (Nat.mul_assoc _ _ _).symm
        _ ≤ 3 ^ d * (3 ^ mr - 2 ^ mr) * 2 ^ (Δ + Ar - (mr + d)) := Nat.mul_le_mul_left _ hpow_le
    have hterm2 : 2 ^ Ar * y ≤ (3 ^ (d - 1) - 2 ^ (d - 1)) * 2 ^ mr * 2 ^ (Δ + Ar - (mr + d)) := by
      calc 2 ^ Ar * y ≤ 2 ^ Ar * ((3 ^ (d - 1) - 2 ^ (d - 1)) * 2 ^ (Δ - 1 - (d - 1))) :=
            Nat.mul_le_mul_left _ hy_le
        _ = (3 ^ (d - 1) - 2 ^ (d - 1)) * (2 ^ Ar * 2 ^ (Δ - 1 - (d - 1))) := by grind
        _ = (3 ^ (d - 1) - 2 ^ (d - 1)) * (2 ^ mr * 2 ^ (Δ + Ar - (mr + d))) := by rw [hpow_split]
        _ = (3 ^ (d - 1) - 2 ^ (d - 1)) * 2 ^ mr * 2 ^ (Δ + Ar - (mr + d)) := (Nat.mul_assoc _ _ _).symm
    have hcoef : 3 ^ d * (3 ^ mr - 2 ^ mr) + (3 ^ (d - 1) - 2 ^ (d - 1)) * 2 ^ mr ≤
        3 ^ (mr + d) - 2 ^ (mr + d) := by
      have h2mr : 2 ^ mr ≤ 3 ^ mr := pow2_le_pow3_bi mr
      have h2d1 : 2 ^ (d - 1) ≤ 3 ^ (d - 1) := pow2_le_pow3_bi (d - 1)
      have h3d : 3 ^ d = 3 * 3 ^ (d - 1) := by
        have hd1 : d = (d - 1) + 1 := by omega
        conv => lhs; rw [hd1, Nat.pow_succ, Nat.mul_comm]
      have h2d : 2 ^ d = 2 * 2 ^ (d - 1) := by
        have hd1 : d = (d - 1) + 1 := by omega
        conv => lhs; rw [hd1, Nat.pow_succ, Nat.mul_comm]
      have h3add : 3 ^ (mr + d) = 3 ^ d * 3 ^ mr := by rw [Nat.pow_add, Nat.mul_comm]
      have h2add : 2 ^ (mr + d) = 2 ^ d * 2 ^ mr := by rw [Nat.pow_add, Nat.mul_comm]
      have hsub_mul1 : 3 ^ d * (3 ^ mr - 2 ^ mr) = 3 ^ d * 3 ^ mr - 3 ^ d * 2 ^ mr :=
        Nat.mul_sub_left_distrib _ _ _
      have hsub_mul2 : (3 ^ (d - 1) - 2 ^ (d - 1)) * 2 ^ mr =
          3 ^ (d - 1) * 2 ^ mr - 2 ^ (d - 1) * 2 ^ mr :=
        Nat.mul_sub_right_distrib _ _ _
      have hle_a : 3 ^ d * 2 ^ mr ≤ 3 ^ d * 3 ^ mr := Nat.mul_le_mul_left _ h2mr
      have hle_b : 2 ^ (d - 1) * 2 ^ mr ≤ 3 ^ (d - 1) * 2 ^ mr := Nat.mul_le_mul_right _ h2d1
      have hle_c : 2 ^ d * 2 ^ mr + 3 ^ (d - 1) * 2 ^ mr ≤ 3 ^ d * 2 ^ mr + 2 ^ (d - 1) * 2 ^ mr := by
        rw [h3d, h2d]
        have hstep : 2 * 2 ^ (d - 1) + 3 ^ (d - 1) ≤ 3 * 3 ^ (d - 1) + 2 ^ (d - 1) := by omega
        have := Nat.mul_le_mul_right (2 ^ mr) hstep
        grind
      rw [h3add, h2add, hsub_mul1, hsub_mul2]
      omega
    calc 3 ^ d * w + 2 ^ Ar * y
        ≤ 3 ^ d * (3 ^ mr - 2 ^ mr) * 2 ^ (Δ + Ar - (mr + d)) +
          (3 ^ (d - 1) - 2 ^ (d - 1)) * 2 ^ mr * 2 ^ (Δ + Ar - (mr + d)) := Nat.add_le_add hterm1 hterm2
      _ = (3 ^ d * (3 ^ mr - 2 ^ mr) + (3 ^ (d - 1) - 2 ^ (d - 1)) * 2 ^ mr) * 2 ^ (Δ + Ar - (mr + d)) := by grind
      _ ≤ (3 ^ (mr + d) - 2 ^ (mr + d)) * 2 ^ (Δ + Ar - (mr + d)) := Nat.mul_le_mul_right _ hcoef

/-- Zero-collision sufficiency criterion: if `2 ^ (shiftSum ds - ds.length * d) ≤ 3 ^ n0`,
    then EVERY `w ∈ multiBlockPolys d ds` satisfies `w < 3 ^ (n0 + ds.length * d)`! -/
theorem multiBlockPolys_lt_pow3 {n0 d : Nat} (hd : 1 ≤ d) {ds : List Nat}
    (hds : ∀ Δ ∈ ds, d ≤ Δ) (hcap : 2 ^ (shiftSum ds - ds.length * d) ≤ 3 ^ n0) :
    ∀ w ∈ multiBlockPolys d ds, w < 3 ^ (n0 + ds.length * d) := by
  intro w hw
  have hle := multiBlockPolys_le_sharp hd ds hds w hw
  have h2pos : 0 < 2 ^ (ds.length * d) := pow2_pos_bi _
  have h3sub : 3 ^ (ds.length * d) - 2 ^ (ds.length * d) < 3 ^ (ds.length * d) := by
    have := pow2_le_pow3_bi (ds.length * d); omega
  have hpow2p : 0 < 2 ^ (shiftSum ds - ds.length * d) := pow2_pos_bi _
  have hlt1 : (3 ^ (ds.length * d) - 2 ^ (ds.length * d)) * 2 ^ (shiftSum ds - ds.length * d) <
      3 ^ (ds.length * d) * 2 ^ (shiftSum ds - ds.length * d) :=
    Nat.mul_lt_mul_of_pos_right h3sub hpow2p
  have hle2 : 3 ^ (ds.length * d) * 2 ^ (shiftSum ds - ds.length * d) ≤ 3 ^ (n0 + ds.length * d) := by
    rw [Nat.pow_add, Nat.mul_comm (3 ^ n0)]
    exact Nat.mul_le_mul_left _ hcap
  omega

/-- Linearity of `shiftStep` in its input measure `μ`. -/
theorem shiftStep_add (m : Nat) (μ₁ μ₂ : Nat → EReal) (k r s : Nat) :
    shiftStep m (fun x => μ₁ x + μ₂ x) k r s = shiftStep m μ₁ k r s + shiftStep m μ₂ k r s := by
  induction r generalizing k s with
  | zero =>
    cases k with
    | zero => rfl
    | succ k => simp [shiftStep, EReal.zero_add]
  | succ r ih =>
    cases k with
    | zero => simp [shiftStep, EReal.zero_add]
    | succ k =>
      simp only [shiftStep, ih]
      split <;> grind

theorem shiftStep_mul_left (m : Nat) (c : EReal) (μ : Nat → EReal) (k r s : Nat) :
    shiftStep m (fun x => c * μ x) k r s = c * shiftStep m μ k r s := by
  induction r generalizing k s with
  | zero =>
    cases k with
    | zero => rfl
    | succ k => simp [shiftStep, EReal.mul_zero]
  | succ r ih =>
    cases k with
    | zero => simp [shiftStep, EReal.mul_zero]
    | succ k =>
      simp only [shiftStep, ih]
      split
      · rw [EReal.mul_add]
      · rw [EReal.add_zero, EReal.add_zero]

theorem shiftStep_zero_measure (m k r s : Nat) :
    shiftStep m (fun _ => 0) k r s = 0 := by
  induction r generalizing k s with
  | zero => cases k <;> rfl
  | succ r ih =>
    cases k with
    | zero => rfl
    | succ k => simp only [shiftStep, ih]; split <;> exact EReal.zero_add 0

/-- **Exact Sub-Measure Inequality (`shiftStep_sum_le_syrProb`)**:
    If `0 ≤ μ s ≤ syrProb m s` for all `s < 3 ^ m`, then for EVERY `k, R : Nat` and `s < 3 ^ (m + k)`:
      `∑_{r < R} (1/2)^r * shiftStep m μ k r s ≤ syrProb (m + k) s`! -/
theorem shiftStep_sum_le_syrProb {m : Nat} {μ : Nat → EReal}
    (_hμ_nn : ∀ s, s < 3 ^ m → 0 ≤ μ s)
    (hμ_le : ∀ s, s < 3 ^ m → μ s ≤ syrProb m s) :
    ∀ (R k s : Nat), s < 3 ^ (m + k) →
      sumRangeR R (fun r => ((1 : EReal) / 2) ^ r * shiftStep m μ k r s) ≤ syrProb (m + k) s := by
  intro R; induction R with
  | zero => intro k s _; rw [sumRangeR_zero]; exact syrProb_nonneg (m + k) s
  | succ R ih =>
    intro k s hs
    have hshift : ∀ f : Nat → EReal, sumRangeR (R + 1) f = f 0 + sumRangeR R (fun r => f (r + 1)) := by
      intro f; clear ih
      induction R with
      | zero => simp [sumRangeR_succ, sumRangeR_zero, EReal.zero_add, EReal.add_zero]
      | succ q ihq =>
        rw [sumRangeR_succ (q + 1), ihq, sumRangeR_succ q, EReal.add_assoc]
    rw [hshift]
    cases k with
    | zero =>
      have hs' : s < 3 ^ m := by simpa using hs
      have h0 : ((1 : EReal) / 2) ^ 0 * shiftStep m μ 0 0 s = μ s := by
        simp only [shiftStep, Nat.mod_eq_of_lt hs']
        change 1 * μ s = μ s; rw [EReal.one_mul]
      have hrest : sumRangeR R (fun r => ((1 : EReal) / 2) ^ (r + 1) * shiftStep m μ 0 (r + 1) s) = 0 := by
        rw [sumRangeR_congr (g := fun _ => 0) (fun r _ => by simp only [shiftStep, EReal.mul_zero])]
        exact sumRangeR_zero_fn R
      rw [h0, hrest, EReal.add_zero]
      simpa only [Nat.add_zero] using hμ_le s hs'
    | succ k =>
      have h0 : ((1 : EReal) / 2) ^ 0 * shiftStep m μ (k + 1) 0 s = 0 := by
        simp only [shiftStep, EReal.mul_zero]
      rw [h0, EReal.zero_add]
      have hmk : m + (k + 1) = m + k + 1 := by omega
      rw [hmk] at hs ⊢
      let u := (2 * s) % 3 ^ (m + k + 1)
      have hu_lt : u < 3 ^ (m + k + 1) := Nat.mod_lt _ (pow3_pos_bi _)
      have hu_div_lt : u / 3 < 3 ^ (m + k) := by
        have h3 : 3 ^ (m + k + 1) = 3 * 3 ^ (m + k) := by rw [Nat.pow_succ, Nat.mul_comm]
        omega
      have hhalf_nn : (0 : EReal) ≤ (1 : EReal) / 2 := div_nonneg (by grind) (by grind)
      have hsplit : sumRangeR R (fun r => ((1 : EReal) / 2) ^ (r + 1) * shiftStep m μ (k + 1) (r + 1) s) =
          ((1 : EReal) / 2) * sumRangeR R (fun r => ((1 : EReal) / 2) ^ r * shiftStep m μ (k + 1) r u) +
          ((1 : EReal) / 2) * (if u % 3 = 1 then
            sumRangeR R (fun r => ((1 : EReal) / 2) ^ r * shiftStep m μ k r (u / 3)) else 0) := by
        rw [← sumRangeR_mul_left]
        have hite_pull : ((1 : EReal) / 2) * (if u % 3 = 1 then
              sumRangeR R (fun r => ((1 : EReal) / 2) ^ r * shiftStep m μ k r (u / 3)) else 0) =
            sumRangeR R (fun r => ((1 : EReal) / 2) * (((1 : EReal) / 2) ^ r *
              if u % 3 = 1 then shiftStep m μ k r (u / 3) else 0)) := by
          by_cases hu1 : u % 3 = 1
          · simp only [hu1, ↓reduceIte, ← sumRangeR_mul_left]
          · simp only [hu1, ↓reduceIte, EReal.mul_zero, sumRangeR_zero_fn]
        rw [hite_pull, ← sumRangeR_add]
        apply sumRangeR_congr; intro r _
        simp only [shiftStep]
        change ((1 : EReal) / 2) ^ r * ((1 : EReal) / 2) * _ = _
        grind
      rw [hsplit, syrProb_two_term (m + k) s]
      have h1 := ih (k + 1) u (by rwa [hmk])
      rw [hmk] at h1
      have h2 : (if u % 3 = 1 then sumRangeR R (fun r => ((1 : EReal) / 2) ^ r * shiftStep m μ k r (u / 3)) else 0) ≤
          (if u % 3 = 1 then syrProb (m + k) (u / 3) else 0) := by
        split
        · exact ih k (u / 3) hu_div_lt
        · exact le_refl 0
      exact EReal.add_le_add (mul_le_mul_of_nonneg_left h1 hhalf_nn)
                             (mul_le_mul_of_nonneg_left h2 hhalf_nn)

/-- **Exact Total Mass of `shiftStep` (`sumRangeR_shiftStep_mass`)**:
    For every `m`, `k ≥ 1`, `r ≥ 1`, and measure `μ`:
      `sumRangeR (3 ^ (m + k)) (shiftStep m μ k r) = ofNat (binomNat (r - 1) (k - 1)) * sumRangeR (3 ^ m) μ`. -/
theorem sumRangeR_shiftStep_mass (m : Nat) (μ : Nat → EReal) :
    ∀ (r k : Nat), 1 ≤ k → 1 ≤ r →
      sumRangeR (3 ^ (m + k)) (shiftStep m μ k r) =
        ofNat (binomNat (r - 1) (k - 1)) * sumRangeR (3 ^ m) μ := by
  intro r; induction r with
  | zero => intro _ _ hr; omega
  | succ r' ih =>
    intro k hk _
    cases k with
    | zero => omega
    | succ k' =>
      simp only [Nat.add_sub_cancel]
      have hmk : m + (k' + 1) = m + k' + 1 := by omega
      rw [hmk]
      -- Apply `sumRangeR_mul_two_pow_bij (m + k') 1` to collapse `(2 * s) % 3^(m+k'+1)` to `u`!
      have hstep : sumRangeR (3 ^ (m + k' + 1)) (shiftStep m μ (k' + 1) (r' + 1)) =
          sumRangeR (3 ^ (m + k' + 1)) (shiftStep m μ (k' + 1) r') +
          sumRangeR (3 ^ (m + k')) (shiftStep m μ k' r') := by
        have h1 : sumRangeR (3 ^ (m + k' + 1)) (shiftStep m μ (k' + 1) (r' + 1)) =
            sumRangeR (3 ^ (m + k' + 1)) (fun s =>
              shiftStep m μ (k' + 1) r' ((2 * s) % 3 ^ (m + k' + 1)) +
              (if ((2 * s) % 3 ^ (m + k' + 1)) % 3 = 1 then
                shiftStep m μ k' r' (((2 * s) % 3 ^ (m + k' + 1)) / 3) else 0)) := rfl
        rw [h1, sumRangeR_add]
        have hbij1 := SyracuseEntropy.sumRangeR_mul_two_pow_bij (m + k') 1 (shiftStep m μ (k' + 1) r')
        have hbij2 := SyracuseEntropy.sumRangeR_mul_two_pow_bij (m + k') 1
          (fun u => if u % 3 = 1 then shiftStep m μ k' r' (u / 3) else 0)
        simp only [Nat.pow_one] at hbij1 hbij2
        rw [hbij1, hbij2]
        congr 1
        have h3 : 3 ^ (m + k' + 1) = 3 * 3 ^ (m + k') := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [h3, SyracuseEntropy.sumRangeR_mul3_split]
        apply sumRangeR_congr; intro t _
        have hm0 : (3 * t) % 3 ≠ 1 := by omega
        have hm1 : (3 * t + 1) % 3 = 1 := by omega
        have hm2 : (3 * t + 2) % 3 ≠ 1 := by omega
        have hd1 : (3 * t + 1) / 3 = t := by omega
        simp only [hm0, hm1, hm2, hd1, ↓reduceIte, EReal.zero_add, EReal.add_zero]
      rw [hstep]
      cases r' with
      | zero =>
        have hz1 : sumRangeR (3 ^ (m + k' + 1)) (shiftStep m μ (k' + 1) 0) = 0 := by
          have h : sumRangeR (3 ^ (m + k' + 1)) (shiftStep m μ (k' + 1) 0) =
              sumRangeR (3 ^ (m + k' + 1)) (fun _ => 0) := sumRangeR_congr (fun _ _ => rfl)
          rw [h, sumRangeR_zero_fn]
        rw [hz1, EReal.zero_add]
        cases k' with
        | zero =>
          simp only [Nat.add_zero, binomNat_self, ofNat_one, EReal.one_mul]
          apply sumRangeR_congr; intro s hs
          simp only [shiftStep, Nat.mod_eq_of_lt hs]
        | succ k'' =>
          have hz2 : sumRangeR (3 ^ (m + (k'' + 1))) (shiftStep m μ (k'' + 1) 0) = 0 := by
            have h : sumRangeR (3 ^ (m + (k'' + 1))) (shiftStep m μ (k'' + 1) 0) =
                sumRangeR (3 ^ (m + (k'' + 1))) (fun _ => 0) := sumRangeR_congr (fun _ _ => rfl)
            rw [h, sumRangeR_zero_fn]
          rw [hz2, binomNat_zero_of_lt (by omega : 0 < k'' + 1), ofNat_zero, EReal.zero_mul]
      | succ r'' =>
        have h1 := ih (k' + 1) (by omega) (by omega)
        simp only [Nat.add_sub_cancel] at h1
        rw [hmk] at h1
        rw [h1]
        cases k' with
        | zero =>
          have hz2 : sumRangeR (3 ^ (m + 0)) (shiftStep m μ 0 (r'' + 1)) = 0 := by
            have h : sumRangeR (3 ^ (m + 0)) (shiftStep m μ 0 (r'' + 1)) =
                sumRangeR (3 ^ (m + 0)) (fun _ => 0) := sumRangeR_congr (fun _ _ => rfl)
            rw [h, sumRangeR_zero_fn]
          rw [hz2, EReal.add_zero, binomNat_zero_right, binomNat_zero_right]
        | succ k'' =>
          have h2 := ih (k'' + 1) (by omega) (by omega)
          simp only [Nat.add_sub_cancel] at h2
          rw [h2, ← EReal.add_mul, ← ofNat_add]
          rfl

/-- Exact total mass of `syrBlockMeasure n0 d ds`: equals `ofNat (prodBinom d ds)`! -/
theorem sumRangeR_syrBlockMeasure_mass {n0 d : Nat} (hd : 1 ≤ d) (ds : List Nat)
    (hds : ∀ Δ ∈ ds, 1 ≤ Δ) :
    sumRangeR (3 ^ (n0 + ds.length * d)) (syrBlockMeasure n0 d ds) = ofNat (prodBinom d ds) := by
  induction ds with
  | nil => simp [syrBlockMeasure, prodBinom, ofNat_one, syrProb_sum_one]
  | cons Δ rest ih =>
    have hΔ : 1 ≤ Δ := hds Δ (List.mem_cons_self ..)
    have hrest : ∀ Δ' ∈ rest, 1 ≤ Δ' := fun Δ' h' => hds Δ' (List.mem_cons_of_mem Δ h')
    have hN : n0 + (Δ :: rest).length * d = (n0 + rest.length * d) + d := by
      simp only [List.length_cons]; grind
    rw [hN]
    change sumRangeR (3 ^ ((n0 + rest.length * d) + d))
        (shiftStep (n0 + rest.length * d) (syrBlockMeasure n0 d rest) d Δ) = _
    rw [sumRangeR_shiftStep_mass (n0 + rest.length * d) (syrBlockMeasure n0 d rest) Δ d hd hΔ,
        ih hrest, prodBinom, ofNat_mul]

/-- List sum over `List (List Nat)` into `EReal`. -/
noncomputable def sumListSeqR : List (List Nat) → (List Nat → EReal) → EReal
  | [], _ => 0
  | x :: xs, f => f x + sumListSeqR xs f

private theorem sumListSeqR_nil (f : List Nat → EReal) : sumListSeqR [] f = 0 := rfl
private theorem sumListSeqR_cons (x : List Nat) (xs : List (List Nat)) (f : List Nat → EReal) :
    sumListSeqR (x :: xs) f = f x + sumListSeqR xs f := rfl

private theorem sumListSeqR_append (xs ys : List (List Nat)) (f : List Nat → EReal) :
    sumListSeqR (xs ++ ys) f = sumListSeqR xs f + sumListSeqR ys f := by
  induction xs with
  | nil => simp [sumListSeqR, EReal.zero_add]
  | cons x xs ih => simp only [List.cons_append, sumListSeqR, ih, EReal.add_assoc]

private theorem sumListSeqR_congr {xs : List (List Nat)} {f g : List Nat → EReal}
    (h : ∀ x ∈ xs, f x = g x) : sumListSeqR xs f = sumListSeqR xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumListSeqR, h x (List.mem_cons_self ..),
               ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

private theorem sumListSeqR_le {xs : List (List Nat)} {f g : List Nat → EReal}
    (h : ∀ x ∈ xs, f x ≤ g x) : sumListSeqR xs f ≤ sumListSeqR xs g := by
  induction xs with
  | nil => exact le_refl 0
  | cons x xs ih =>
    simp only [sumListSeqR]
    exact EReal.add_le_add (h x (List.mem_cons_self ..))
      (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))

private theorem sumListSeqR_nonneg {xs : List (List Nat)} {f : List Nat → EReal}
    (h : ∀ x ∈ xs, 0 ≤ f x) : 0 ≤ sumListSeqR xs f := by
  induction xs with
  | nil => exact le_refl 0
  | cons x xs ih =>
    simp only [sumListSeqR]
    have h1 := h x (List.mem_cons_self ..)
    have h2 := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    grind

private theorem sumListSeqR_mul_left (c : EReal) (xs : List (List Nat)) (f : List Nat → EReal) :
    c * sumListSeqR xs f = sumListSeqR xs (fun x => c * f x) := by
  induction xs with
  | nil => exact EReal.mul_zero c
  | cons x xs ih => simp only [sumListSeqR, EReal.mul_add, ih]

private theorem sumListSeqR_mul_right (c : EReal) (xs : List (List Nat)) (f : List Nat → EReal) :
    sumListSeqR xs f * c = sumListSeqR xs (fun x => f x * c) := by
  induction xs with
  | nil => exact EReal.zero_mul c
  | cons x xs ih => simp only [sumListSeqR, EReal.add_mul, ih]

private theorem sumListSeqR_add (xs : List (List Nat)) (f g : List Nat → EReal) :
    sumListSeqR xs (fun x => f x + g x) = sumListSeqR xs f + sumListSeqR xs g := by
  induction xs with
  | nil => exact (EReal.zero_add 0).symm
  | cons x xs ih => simp only [sumListSeqR, ih]; grind

private theorem sumListSeqR_map (xs : List (List Nat)) (g : List Nat → List Nat) (f : List Nat → EReal) :
    sumListSeqR (xs.map g) f = sumListSeqR xs (fun x => f (g x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, sumListSeqR, ih]

private theorem sumListSeqR_const (xs : List (List Nat)) (c : EReal) :
    sumListSeqR xs (fun _ => c) = ofNat xs.length * c := by
  induction xs with
  | nil => simp [sumListSeqR, ofNat_zero, EReal.zero_mul]
  | cons x xs ih =>
    simp only [sumListSeqR, List.length_cons, ofNat_add, ofNat_one, ih]; grind

/-- Swap `sumRangeR K` and `sumListSeqR xs`. -/
private theorem sumRangeR_sumListSeqR_swap (K : Nat) (xs : List (List Nat))
    (f : Nat → List Nat → EReal) :
    sumRangeR K (fun x => sumListSeqR xs (fun ds => f x ds)) =
      sumListSeqR xs (fun ds => sumRangeR K (fun x => f x ds)) := by
  induction xs with
  | nil => simp only [sumListSeqR]; exact sumRangeR_zero_fn K
  | cons ds rest ih =>
    simp only [sumListSeqR]
    rw [sumRangeR_add, ih]

/-- Linearity of `shiftStep` over `sumListSeqR`. -/
private theorem shiftStep_sumListSeqR (m : Nat) (xs : List (List Nat))
    (g : List Nat → Nat → EReal) (k r s : Nat) :
    shiftStep m (fun y => sumListSeqR xs (fun ds => g ds y)) k r s =
      sumListSeqR xs (fun ds => shiftStep m (g ds) k r s) := by
  induction xs with
  | nil => exact shiftStep_zero_measure m k r s
  | cons ds rest ih =>
    simp only [sumListSeqR]
    rw [shiftStep_add, ih]

/-- Discrete Cauchy-Schwarz over `List (List Nat)`:
    `(∑_{x ∈ xs} f x)^2 ≤ xs.length * ∑_{x ∈ xs} (f x)^2`! -/
private theorem sumListSeqR_cs_sq (xs : List (List Nat)) (f : List Nat → EReal) :
    sumListSeqR xs f * sumListSeqR xs f ≤ ofNat xs.length * sumListSeqR xs (fun x => f x * f x) := by
  induction xs with
  | nil => simp [sumListSeqR, ofNat_zero]
  | cons x xs ih =>
    simp only [sumListSeqR, List.length_cons, ofNat_add, ofNat_one]
    have hcross : 2 * (f x * sumListSeqR xs f) ≤
        ofNat xs.length * (f x * f x) + sumListSeqR xs (fun y => f y * f y) := by
      have hpt : ∀ y ∈ xs, 2 * (f x * f y) ≤ f x * f x + f y * f y := fun y _ => by
        have := sq_nonneg (f x - f y); grind
      have hs := sumListSeqR_le hpt
      rw [sumListSeqR_add, sumListSeqR_const, ← sumListSeqR_mul_left, ← sumListSeqR_mul_left] at hs
      exact hs
    grind

/-- All `s`-block shift sequences `ds = [Δ₁, ..., Δ_s]` with `L ≤ Δ_k ≤ U`. -/
def blockShiftSeqs (L U : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | s + 1 =>
      (List.range (U - L + 1)).flatMap (fun t =>
        (blockShiftSeqs L U s).map (fun rest => (L + t) :: rest))

/-- Helper: sum over `(List.range n).flatMap g` equals `sumRangeR n (fun t => sumListSeqR (g t) f)`! -/
private theorem sumListSeqR_flatMap_range (n : Nat) (g : Nat → List (List Nat))
    (f : List Nat → EReal) :
    sumListSeqR ((List.range n).flatMap g) f =
      sumRangeR n (fun t => sumListSeqR (g t) f) := by
  induction n with
  | zero => simp [sumListSeqR, sumRangeR_zero]
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, sumListSeqR_append, ih, sumRangeR_succ]

theorem blockShiftSeqs_length (L U s : Nat) :
    (blockShiftSeqs L U s).length = (U - L + 1) ^ s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    simp only [blockShiftSeqs]
    have hfl : ∀ (xs : List Nat) (g : Nat → List (List Nat)) (c : Nat),
        (∀ x ∈ xs, (g x).length = c) → (xs.flatMap g).length = xs.length * c := by
      intro xs g c hc
      induction xs with
      | nil => simp
      | cons x xs ihx =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons,
                   hc x (List.mem_cons_self ..), ihx (fun y hy => hc y (List.mem_cons_of_mem x hy))]
        grind
    rw [hfl _ _ (blockShiftSeqs L U s).length (fun _ _ => List.length_map ..),
        List.length_range, ih, Nat.pow_succ, Nat.mul_comm]

theorem blockShiftSeqs_mem {L U : Nat} (hLU : L ≤ U) :
    ∀ (s : Nat) (ds : List Nat), ds ∈ blockShiftSeqs L U s →
      ds.length = s ∧
      (∀ Δ ∈ ds, L ≤ Δ ∧ Δ ≤ U) ∧
      s * L ≤ shiftSum ds ∧
      shiftSum ds ≤ s * U := by
  intro s; induction s with
  | zero =>
    intro ds hds
    simp [blockShiftSeqs] at hds; subst hds
    refine ⟨rfl, (fun _ h => by cases h), (by change 0 * L ≤ 0; omega), (by change 0 ≤ 0 * U; omega)⟩
  | succ s ih =>
    intro ds hds
    simp only [blockShiftSeqs, List.mem_flatMap, List.mem_range, List.mem_map] at hds
    rcases hds with ⟨t, ht, rest, hrest, rfl⟩
    obtain ⟨hlen, hmem, hlo, hhi⟩ := ih rest hrest
    refine ⟨by simp [hlen], ?_, ?_, ?_⟩
    · intro Δ hΔ
      rcases List.mem_cons.mp hΔ with rfl | hΔ'
      · omega
      · exact hmem Δ hΔ'
    · simp only [shiftSum]
      have hmul : (s + 1) * L = L + s * L := by grind
      omega
    · simp only [shiftSum]
      have hmul : (s + 1) * U = U + s * U := by grind
      omega

/-- **Multi-Block Sub-Measure Inequality (`blockShiftSeqs_sub_measure_le`)**:
    For every `n0`, `d ≥ 1`, `d ≤ L ≤ U`, `s : Nat`, and `x < 3 ^ (n0 + s * d)`:
      `∑_{ds ∈ blockShiftSeqs L U s} (1/2)^(shiftSum ds) * syrBlockMeasure n0 d ds x ≤ syrProb (n0 + s * d) x`! -/
theorem blockShiftSeqs_sub_measure_le {n0 d L U : Nat} (_hd : 1 ≤ d) (_hL : d ≤ L) (hLU : L ≤ U) :
    ∀ (s x : Nat), x < 3 ^ (n0 + s * d) →
      sumListSeqR (blockShiftSeqs L U s)
        (fun ds => ((1 : EReal) / 2) ^ (shiftSum ds) * syrBlockMeasure n0 d ds x) ≤
      syrProb (n0 + s * d) x := by
  intro s; induction s with
  | zero =>
    intro x _
    simp only [blockShiftSeqs, sumListSeqR_cons, sumListSeqR_nil, EReal.add_zero,
               shiftSum, syrBlockMeasure, Nat.zero_mul, Nat.add_zero]
    change 1 * syrProb n0 x ≤ syrProb n0 x
    rw [EReal.one_mul]; exact le_refl _
  | succ s ih =>
    intro x hx
    let m := n0 + s * d
    let μ_sub : Nat → EReal := fun y =>
      sumListSeqR (blockShiftSeqs L U s)
        (fun rest => ((1 : EReal) / 2) ^ (shiftSum rest) * syrBlockMeasure n0 d rest y)
    have hμ_nn : ∀ y, y < 3 ^ m → 0 ≤ μ_sub y := fun y _ =>
      sumListSeqR_nonneg fun rest _ =>
        mul_nonneg (pow_nonneg_bi (div_nonneg (by grind) (by grind)) _) (syrBlockMeasure_nonneg n0 d rest y)
    have hμ_le : ∀ y, y < 3 ^ m → μ_sub y ≤ syrProb m y := fun y hy => ih y hy
    have hN : n0 + (s + 1) * d = m + d := by dsimp only [m]; grind
    have hrew : sumListSeqR (blockShiftSeqs L U (s + 1))
          (fun ds => ((1 : EReal) / 2) ^ (shiftSum ds) * syrBlockMeasure n0 d ds x) =
        sumRangeR (U - L + 1) (fun t => ((1 : EReal) / 2) ^ (L + t) * shiftStep m μ_sub d (L + t) x) := by
      simp only [blockShiftSeqs]
      rw [sumListSeqR_flatMap_range]
      apply sumRangeR_congr; intro t _
      rw [sumListSeqR_map]
      have hterm : ∀ rest ∈ blockShiftSeqs L U s,
          ((1 : EReal) / 2) ^ (shiftSum ((L + t) :: rest)) * syrBlockMeasure n0 d ((L + t) :: rest) x =
          ((1 : EReal) / 2) ^ (L + t) *
            shiftStep m (fun y => ((1 : EReal) / 2) ^ (shiftSum rest) * syrBlockMeasure n0 d rest y) d (L + t) x := by
        intro rest hrest
        obtain ⟨hlen, _, _, _⟩ := blockShiftSeqs_mem hLU s rest hrest
        simp only [shiftSum, syrBlockMeasure, hlen]
        rw [pow_add_bi, shiftStep_mul_left, EReal.mul_assoc]
      rw [sumListSeqR_congr hterm, ← sumListSeqR_mul_left, ← shiftStep_sumListSeqR]
    rw [hrew, hN]
    have hle_full : sumRangeR (U - L + 1) (fun t => ((1 : EReal) / 2) ^ (L + t) * shiftStep m μ_sub d (L + t) x) ≤
        sumRangeR (U + 1) (fun r => ((1 : EReal) / 2) ^ r * shiftStep m μ_sub d r x) := by
      have hUeq : U + 1 = L + (U - L + 1) := by omega
      conv => rhs; rw [hUeq, sumRangeR_append]
      have hhead_nn : 0 ≤ sumRangeR L (fun r => ((1 : EReal) / 2) ^ r * shiftStep m μ_sub d r x) :=
        sumRangeR_nonneg fun r _ =>
          mul_nonneg (pow_nonneg_bi (div_nonneg (by grind) (by grind)) _)
            (shiftStep_nonneg (fun y => sumListSeqR_nonneg fun rest _ =>
              mul_nonneg (pow_nonneg_bi (div_nonneg (by grind) (by grind)) _)
                (syrBlockMeasure_nonneg n0 d rest y)) d r x)
      grind
    exact le_trans hle_full (shiftStep_sum_le_syrProb hμ_nn hμ_le (U + 1) d x (by rwa [← hN]))

/-- **Exact Product Total Mass of `blockShiftSeqs` (`blockShiftSeqs_total_mass`)**:
    `∑_{x < 3^(n0 + s*d)} ∑_{ds ∈ blockShiftSeqs L U s} (1/2)^(shiftSum ds) * syrBlockMeasure n0 d ds x
      = (∑_{t ≤ U - L} (1/2)^(L + t) * C(L + t - 1, d - 1))^s`. -/
theorem blockShiftSeqs_total_mass {n0 d L U : Nat} (hd : 1 ≤ d) (hL : d ≤ L) (hLU : L ≤ U) (s : Nat) :
    sumRangeR (3 ^ (n0 + s * d)) (fun x =>
      sumListSeqR (blockShiftSeqs L U s)
        (fun ds => ((1 : EReal) / 2) ^ (shiftSum ds) * syrBlockMeasure n0 d ds x)) =
      (sumRangeR (U - L + 1) (fun t => ((1 : EReal) / 2) ^ (L + t) * ofNat (binomNat (L + t - 1) (d - 1)))) ^ s := by
  rw [sumRangeR_sumListSeqR_swap]
  have heval : ∀ ds ∈ blockShiftSeqs L U s,
      sumRangeR (3 ^ (n0 + s * d)) (fun x => ((1 : EReal) / 2) ^ (shiftSum ds) * syrBlockMeasure n0 d ds x) =
      ((1 : EReal) / 2) ^ (shiftSum ds) * ofNat (prodBinom d ds) := by
    intro ds hds
    obtain ⟨hlen, hmem, _, _⟩ := blockShiftSeqs_mem hLU s ds hds
    rw [sumRangeR_mul_left, ← hlen,
        sumRangeR_syrBlockMeasure_mass hd ds (fun Δ hΔ => by have := (hmem Δ hΔ).1; omega)]
  rw [sumListSeqR_congr heval]
  -- Prove product formula by induction on `s`!
  clear heval
  induction s with
  | zero => simp [blockShiftSeqs, sumListSeqR, shiftSum, prodBinom, ofNat_one]; change 1 * 1 + 0 = 1; grind
  | succ s ih =>
    simp only [blockShiftSeqs]
    rw [sumListSeqR_flatMap_range]
    have hstep : ∀ t, t < U - L + 1 →
        sumListSeqR ((blockShiftSeqs L U s).map (fun rest => (L + t) :: rest))
          (fun ds => ((1 : EReal) / 2) ^ (shiftSum ds) * ofNat (prodBinom d ds)) =
        (((1 : EReal) / 2) ^ (L + t) * ofNat (binomNat (L + t - 1) (d - 1))) *
          sumListSeqR (blockShiftSeqs L U s)
            (fun rest => ((1 : EReal) / 2) ^ (shiftSum rest) * ofNat (prodBinom d rest)) := by
      intro t _
      rw [sumListSeqR_map, sumListSeqR_mul_left]
      apply sumListSeqR_congr; intro rest _
      simp only [shiftSum, prodBinom, pow_add_bi, ofNat_mul]; grind
    rw [sumRangeR_congr hstep, sumRangeR_mul_right_bi, ih]
    let B := sumRangeR (U - L + 1) (fun t => ((1 : EReal) / 2) ^ (L + t) * ofNat (binomNat (L + t - 1) (d - 1)))
    exact EReal.mul_comm B (B ^ s)

/-- Properties of `shellL1`: nonnegativity, subadditivity, scaling, and `≤ 2 * ∑ f`. -/
theorem shellL1_nonneg (n : Nat) (f : Nat → EReal) : 0 ≤ shellL1 n f :=
  sumRangeR_nonneg fun _ _ => abs_nonneg _

theorem shellL1_add_le (n : Nat) (f g : Nat → EReal) :
    shellL1 n (fun x => f x + g x) ≤ shellL1 n f + shellL1 n g := by
  unfold shellL1
  rw [← sumRangeR_add]
  apply sumRangeR_le; intro x _
  have havg : avg3 n (fun y => f y + g y) x = avg3 n f x + avg3 n g x := by
    unfold avg3; dsimp only; simp only [div_eq_mul_inv]; grind
  rw [havg]
  have hre : (f x + g x) - (avg3 n f x + avg3 n g x) = (f x - avg3 n f x) + (g x - avg3 n g x) := by grind
  rw [hre]
  exact abs_add_le _ _

theorem shellL1_scale_nonneg (n : Nat) {c : EReal} (hc : 0 ≤ c) (f : Nat → EReal) :
    shellL1 n (fun x => c * f x) = c * shellL1 n f := by
  unfold shellL1
  rw [← sumRangeR_mul_left]
  apply sumRangeR_congr; intro x _
  have havg : avg3 n (fun y => c * f y) x = c * avg3 n f x := by
    unfold avg3; dsimp only; simp only [div_eq_mul_inv]; grind
  rw [havg, show c * f x - c * avg3 n f x = c * (f x - avg3 n f x) by grind, abs_mul, abs_of_nonneg hc]

theorem shellL1_sumListSeqR_le (n : Nat) (xs : List (List Nat)) (g : List Nat → Nat → EReal) :
    shellL1 n (fun x => sumListSeqR xs (fun ds => g ds x)) ≤
      sumListSeqR xs (fun ds => shellL1 n (g ds)) := by
  induction xs with
  | nil =>
    simp only [sumListSeqR_nil]
    have hz : shellL1 n (fun _ => 0) = 0 := by
      unfold shellL1 avg3
      rw [sumRangeR_congr (g := fun _ => 0) (fun _ _ => by
        dsimp only; simp only [EReal.zero_add, div_eq_mul_inv, EReal.zero_mul]
        rw [show (0 : EReal) - 0 = 0 by grind, abs_of_nonneg (le_refl 0)])]
      exact sumRangeR_zero_fn _
    rw [hz]; exact le_refl 0
  | cons ds rest ih =>
    simp only [sumListSeqR_cons]
    exact le_trans (shellL1_add_le n (g ds) (fun x => sumListSeqR rest (fun ds' => g ds' x)))
      (EReal.add_le_add (le_refl _) ih)

theorem shellL1_le_two_sum (n : Nat) {f : Nat → EReal}
    (hf : ∀ x, x < 3 ^ (n + 1) → 0 ≤ f x) :
    shellL1 n f ≤ 2 * sumRangeR (3 ^ (n + 1)) f := by
  let M := 3 ^ n
  have hM : 0 < M := pow3_pos_bi n
  have h3M : 3 ^ (n + 1) = 3 * M := by dsimp only [M]; rw [Nat.pow_succ, Nat.mul_comm]
  have havg_nn : ∀ x, x < 3 ^ (n + 1) → 0 ≤ avg3 n f x := fun x _ => by
    unfold avg3; dsimp only
    have hx0 : x % M < M := Nat.mod_lt x hM
    have h0 := hf (x % M) (by omega)
    have h1 := hf (x % M + M) (by omega)
    have h2 := hf (x % M + 2 * M) (by omega)
    exact div_nonneg (by grind) (by grind)
  have hsum_avg : sumRangeR (3 ^ (n + 1)) (avg3 n f) = sumRangeR (3 ^ (n + 1)) f := by
    rw [h3M, SyracuseEntropy.sumRangeR_mul_decomp 3 M, SyracuseEntropy.sumRangeR_mul_decomp 3 M]
    apply sumRangeR_congr; intro x0 hx0
    simp only [sumRangeR_succ, sumRangeR_zero, EReal.zero_add, Nat.zero_mul, Nat.add_zero, Nat.one_mul]
    have hconst : ∀ c : Nat, avg3 n f (x0 + c * M) = (f x0 + f (x0 + M) + f (x0 + 2 * M)) / 3 := fun c => by
      unfold avg3; dsimp only
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx0]
    have h0 := hconst 0; simp only [Nat.zero_mul, Nat.add_zero] at h0
    have h1 := hconst 1; simp only [Nat.one_mul] at h1
    have h2 := hconst 2
    rw [h0, h1, h2]
    have h3c : (3 : EReal) * inv 3 = 1 := mul_inv_cancel (by grind)
    simp only [div_eq_mul_inv]; grind
  have hpt : ∀ x, x < 3 ^ (n + 1) → (f x - avg3 n f x).abs ≤ f x + avg3 n f x := fun x hx => by
    have h1 : f x - avg3 n f x = f x + (-(avg3 n f x)) := by grind
    rw [h1]
    have h2 := abs_add_le (f x) (-(avg3 n f x))
    rw [abs_neg, abs_of_nonneg (hf x hx), abs_of_nonneg (havg_nn x hx)] at h2
    exact h2
  unfold shellL1
  refine le_trans (sumRangeR_le hpt) ?_
  rw [sumRangeR_add, hsum_avg]
  grind

/-- **Exact Finite Negative-Binomial / Binomial Tail Identity (`negBinom_add_binom_tail_eq_one`)**:
    For EVERY `d ≥ 1` and `R : Nat`, with ZERO infinite series:
      `∑_{r ≤ R, d ≤ r} (1/2)^r * C(r - 1, d - 1) + (1/2)^R * ∑_{j < d} C(R, j) = 1`! -/
theorem negBinom_add_binom_tail_eq_one {d : Nat} (hd : 1 ≤ d) (R : Nat) :
    sumRangeR (R + 1) (fun r => if d ≤ r then ((1 : EReal) / 2) ^ r * ofNat (binomNat (r - 1) (d - 1)) else 0) +
      ((1 : EReal) / 2) ^ R * sumRangeR d (fun j => ofNat (binomNat R j)) = 1 := by
  induction R with
  | zero =>
    rw [sumRangeR_succ, sumRangeR_zero, EReal.zero_add]
    have hd0 : ¬ (d ≤ 0) := by omega
    simp only [hd0, ↓reduceIte, EReal.zero_add]
    change 1 * sumRangeR d (fun j => ofNat (binomNat 0 j)) = 1
    rw [EReal.one_mul]
    have hd1 : d = (d - 1) + 1 := by omega
    rw [hd1]
    have hshift : ∀ K (f : Nat → EReal), sumRangeR (K + 1) f = f 0 + sumRangeR K (fun j => f (j + 1)) := by
      intro K f; induction K with
      | zero => simp [sumRangeR_succ, sumRangeR_zero, EReal.zero_add, EReal.add_zero]
      | succ q ihq => rw [sumRangeR_succ (q + 1), ihq, sumRangeR_succ q, EReal.add_assoc]
    rw [hshift]
    have hz : sumRangeR (d - 1) (fun j => ofNat (binomNat 0 (j + 1))) = 0 := by
      rw [sumRangeR_congr (g := fun _ => 0) (fun _ _ => by simp [binomNat, ofNat_zero])]
      exact sumRangeR_zero_fn _
    rw [hz, EReal.add_zero]; exact ofNat_one
  | succ R ih =>
    -- Exact Pascal telescoping identity on `∑_{j < d} C(R + 1, j)`!
    have hpascal : sumRangeR d (fun j => ofNat (binomNat (R + 1) j)) + ofNat (binomNat R (d - 1)) =
        2 * sumRangeR d (fun j => ofNat (binomNat R j)) := by
      clear ih
      have hgen : ∀ k : Nat, 1 ≤ k →
          sumRangeR k (fun j => ofNat (binomNat (R + 1) j)) + ofNat (binomNat R (k - 1)) =
          2 * sumRangeR k (fun j => ofNat (binomNat R j)) := by
        intro k hk; induction k with
        | zero => omega
        | succ k ihk =>
          cases k with
          | zero =>
            simp only [Nat.sub_self, sumRangeR_succ, sumRangeR_zero, EReal.zero_add,
                       binomNat_zero_right, ofNat_one]; grind
          | succ k' =>
            rw [sumRangeR_succ (k' + 1), sumRangeR_succ (k' + 1)]
            have hprev := ihk (by omega)
            simp only [Nat.add_sub_cancel] at hprev ⊢
            have hrec : ofNat (binomNat (R + 1) (k' + 1)) =
                ofNat (binomNat R (k' + 1)) + ofNat (binomNat R k') := by
              rw [← ofNat_add]; rfl
            rw [hrec]; grind
      exact hgen d hd
    rw [sumRangeR_succ (R + 1)]
    have hterm : (if d ≤ R + 1 then ((1 : EReal) / 2) ^ (R + 1) * ofNat (binomNat (R + 1 - 1) (d - 1)) else 0) =
        ((1 : EReal) / 2) ^ (R + 1) * ofNat (binomNat R (d - 1)) := by
      by_cases h : d ≤ R + 1
      · simp only [h, ↓reduceIte, Nat.add_sub_cancel]
      · simp only [h, ↓reduceIte]
        rw [binomNat_zero_of_lt (by omega : R < d - 1), ofNat_zero, EReal.mul_zero]
    rw [hterm]
    have h2c : (2 : EReal) * ((1 : EReal) / 2) = 1 := by
      have hc := mul_inv_cancel (x := (2 : EReal)) (by grind)
      rw [div_eq_mul_inv, EReal.one_mul]; exact hc
    have hcomb : ((1 : EReal) / 2) ^ (R + 1) * ofNat (binomNat R (d - 1)) +
        ((1 : EReal) / 2) ^ (R + 1) * sumRangeR d (fun j => ofNat (binomNat (R + 1) j)) =
        ((1 : EReal) / 2) ^ R * sumRangeR d (fun j => ofNat (binomNat R j)) := by
      rw [← EReal.mul_add, EReal.add_comm (ofNat (binomNat R (d - 1))), hpascal]
      change ((1 : EReal) / 2) ^ R * ((1 : EReal) / 2) * (2 * _) = _
      grind
    rw [EReal.add_assoc, hcomb]
    exact ih

/-- Exact finite Binomial Theorem `∑_{j ≤ R} C(R, j) * t^j = (1 + t)^R`. -/
theorem binom_sum_pow (t : EReal) (R : Nat) :
    sumRangeR (R + 1) (fun j => ofNat (binomNat R j) * t ^ j) = (1 + t) ^ R := by
  induction R with
  | zero =>
    rw [sumRangeR_succ, sumRangeR_zero, EReal.zero_add, binomNat_self, ofNat_one]
    change 1 * 1 = 1; rw [EReal.one_mul]
  | succ R ih =>
    have hshift : ∀ K (f : Nat → EReal), sumRangeR (K + 1) f = f 0 + sumRangeR K (fun j => f (j + 1)) := by
      intro K f; induction K with
      | zero => simp [sumRangeR_succ, sumRangeR_zero, EReal.zero_add, EReal.add_zero]
      | succ q ihq => rw [sumRangeR_succ (q + 1), ihq, sumRangeR_succ q, EReal.add_assoc]
    rw [sumRangeR_succ (R + 1), hshift R (fun j => ofNat (binomNat (R + 1) j) * t ^ j)]
    have hbody : sumRangeR R (fun j => ofNat (binomNat (R + 1) (j + 1)) * t ^ (j + 1)) =
        sumRangeR R (fun j => ofNat (binomNat R (j + 1)) * t ^ (j + 1)) +
        t * sumRangeR R (fun j => ofNat (binomNat R j) * t ^ j) := by
      rw [← sumRangeR_mul_left, ← sumRangeR_add]
      apply sumRangeR_congr; intro j _
      have hrec : ofNat (binomNat (R + 1) (j + 1)) =
          ofNat (binomNat R (j + 1)) + ofNat (binomNat R j) := by
        rw [← ofNat_add]; rfl
      rw [hrec]
      change (_ + _) * (t ^ j * t) = _ * (t ^ j * t) + t * (_ * t ^ j)
      grind
    rw [hbody]
    have hhead : ofNat (binomNat (R + 1) 0) * t ^ 0 +
        sumRangeR R (fun j => ofNat (binomNat R (j + 1)) * t ^ (j + 1)) =
        sumRangeR (R + 1) (fun j => ofNat (binomNat R j) * t ^ j) := by
      rw [hshift R (fun j => ofNat (binomNat R j) * t ^ j), binomNat_zero_right, binomNat_zero_right]
    have htail : t * sumRangeR R (fun j => ofNat (binomNat R j) * t ^ j) +
        ofNat (binomNat (R + 1) (R + 1)) * t ^ (R + 1) =
        t * sumRangeR (R + 1) (fun j => ofNat (binomNat R j) * t ^ j) := by
      rw [sumRangeR_succ R, EReal.mul_add, binomNat_self, binomNat_self, ofNat_one]
      change _ + 1 * (t ^ R * t) = _ + t * (1 * t ^ R)
      grind
    have hre : ∀ a b c d : EReal, (a + (b + c)) + d = (a + b) + (c + d) := fun a b c d => by grind
    rw [hre, hhead, htail, ih]
    change (1 + t) ^ R + t * (1 + t) ^ R = (1 + t) ^ R * (1 + t)
    grind

/-- **Pure-Rational Upper Chernoff Tail (`binom_tail_chernoff_upper`)**:
    For EVERY `0 < t ≤ 1`, `d ≥ 1`, and `R : Nat`:
      `(1/2)^R * ∑_{j < d} C(R, j) ≤ (1 / t)^(d - 1) * ((1 + t) / 2)^R`! -/
theorem binom_tail_chernoff_upper {t : EReal} (ht0 : 0 < t) (ht1 : t ≤ 1)
    {d : Nat} (hd : 1 ≤ d) (R : Nat) :
    ((1 : EReal) / 2) ^ R * sumRangeR d (fun j => ofNat (binomNat R j)) ≤
      (1 / t) ^ (d - 1) * ((1 + t) / 2) ^ R := by
  have ht_ne : t ≠ 0 := (ne_of_lt ht0).symm
  have h1t_nn : 0 ≤ (1 : EReal) / t := div_nonneg (by grind) (le_of_lt ht0)
  have hhalf_nn : (0 : EReal) ≤ (1 : EReal) / 2 := div_nonneg (by grind) (by grind)
  have hstep : sumRangeR d (fun j => ofNat (binomNat R j)) ≤
      (1 / t) ^ (d - 1) * (1 + t) ^ R := by
    -- Bound each term `j < d` by `(1/t)^(d-1) * C(R, j) * t^j`!
    have hpt : ∀ j, j < d →
        ofNat (binomNat R j) ≤ (1 / t) ^ (d - 1) * (ofNat (binomNat R j) * t ^ j) := by
      intro j hj
      have hj_le : j ≤ d - 1 := by omega
      have hpow_le : t ^ (d - 1) ≤ t ^ j := by
        have hdiff : d - 1 = j + (d - 1 - j) := by omega
        rw [hdiff, pow_add_bi]
        have hle1 : t ^ (d - 1 - j) ≤ 1 := by
          have := pow_le_pow_bi (le_of_lt ht0) ht1 (d - 1 - j)
          rwa [one_pow_bi] at this
        have h := mul_le_mul_of_nonneg_left hle1 (pow_nonneg_bi (le_of_lt ht0) j)
        rwa [EReal.mul_one] at h
      have h1_le : 1 ≤ (1 / t) ^ (d - 1) * t ^ j := by
        have hm := mul_le_mul_of_nonneg_left hpow_le (pow_nonneg_bi h1t_nn (d - 1))
        have hc : (1 / t) ^ (d - 1) * t ^ (d - 1) = 1 := by
          rw [← mul_pow_bi, div_eq_mul_inv, EReal.one_mul, EReal.mul_comm, mul_inv_cancel ht_ne, one_pow_bi]
        rwa [hc] at hm
      have hm2 := mul_le_mul_of_nonneg_left h1_le (ofNat_nonneg (binomNat R j))
      rw [EReal.mul_one] at hm2
      grind
    refine le_trans (sumRangeR_le hpt) ?_
    rw [sumRangeR_mul_left, ← binom_sum_pow t R]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg_bi h1t_nn (d - 1))
    -- Compare `sumRangeR d` with `sumRangeR (R + 1)` (if `d > R + 1`, extra `C(R, j)` are `0`!)
    by_cases hdR : d ≤ R + 1
    · have hsp : R + 1 = d + (R + 1 - d) := by omega
      rw [hsp, sumRangeR_append]
      have hnn : 0 ≤ sumRangeR (R + 1 - d) (fun i => ofNat (binomNat R (d + i)) * t ^ (d + i)) :=
        sumRangeR_nonneg fun _ _ => mul_nonneg (ofNat_nonneg _) (pow_nonneg_bi (le_of_lt ht0) _)
      grind
    · have hsp : d = (R + 1) + (d - (R + 1)) := by omega
      rw [hsp, sumRangeR_append]
      have hz : sumRangeR (d - (R + 1)) (fun i => ofNat (binomNat R (R + 1 + i)) * t ^ (R + 1 + i)) = 0 := by
        rw [sumRangeR_congr (g := fun _ => 0) (fun i _ => by
          rw [binomNat_zero_of_lt (by omega : R < R + 1 + i), ofNat_zero, EReal.zero_mul])]
        exact sumRangeR_zero_fn _
      rw [hz, EReal.add_zero]; exact le_refl _
  have hm := mul_le_mul_of_nonneg_left hstep (pow_nonneg_bi hhalf_nn R)
  have hpow_comb : ((1 : EReal) / 2) ^ R * ((1 / t) ^ (d - 1) * (1 + t) ^ R) =
      (1 / t) ^ (d - 1) * ((1 + t) / 2) ^ R := by
    have h2 : ((1 : EReal) / 2) ^ R * (1 + t) ^ R = ((1 + t) / 2) ^ R := by
      rw [← mul_pow_bi]; congr 1; simp only [div_eq_mul_inv]; grind
    rw [← EReal.mul_assoc, EReal.mul_comm (((1 : EReal) / 2) ^ R), EReal.mul_assoc, h2]
  rwa [hpow_comb] at hm

/-- **Pure-Rational Lower Chernoff Tail (`negBinom_lower_tail_chernoff`)**:
    For EVERY `1 ≤ t`, `d ≥ 1`, and `R : Nat`:
      `∑_{r ≤ R, d ≤ r} (1/2)^r * C(r - 1, d - 1) ≤ (1 / t)^d * ((1 + t) / 2)^R`! -/
theorem negBinom_lower_tail_chernoff {t : EReal} (ht1 : 1 ≤ t)
    {d : Nat} (hd : 1 ≤ d) (R : Nat) :
    sumRangeR (R + 1) (fun r => if d ≤ r then ((1 : EReal) / 2) ^ r * ofNat (binomNat (r - 1) (d - 1)) else 0) ≤
      (1 / t) ^ d * ((1 + t) / 2) ^ R := by
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  have ht_ne : t ≠ 0 := (ne_of_lt ht0).symm
  have h1t_nn : 0 ≤ (1 : EReal) / t := div_nonneg (by grind) (le_of_lt ht0)
  have hhalf_nn : (0 : EReal) ≤ (1 : EReal) / 2 := div_nonneg (by grind) (by grind)
  by_cases hdR : R < d
  · have hz : sumRangeR (R + 1) (fun r => if d ≤ r then ((1 : EReal) / 2) ^ r * ofNat (binomNat (r - 1) (d - 1)) else 0) = 0 := by
      rw [sumRangeR_congr (g := fun _ => 0) (fun r hr => by simp only [show ¬(d ≤ r) by omega, ↓reduceIte])]
      exact sumRangeR_zero_fn _
    rw [hz]
    exact mul_nonneg (pow_nonneg_bi h1t_nn d) (pow_nonneg_bi (div_nonneg (by grind) (by grind)) R)
  · -- `d ≤ R`: by `negBinom_add_binom_tail_eq_one` and `binom_sum_pow 1 R`, LHS = `(1/2)^R * ∑_{j=d}^R C(R, j)`!
    have hid := negBinom_add_binom_tail_eq_one hd R
    have hbin1 := binom_sum_pow (1 : EReal) R
    have h1pow : ((1 : EReal) + 1) ^ R = (2 : EReal) ^ R := by congr 1; grind
    rw [h1pow] at hbin1
    have h2can : ((1 : EReal) / 2) ^ R * (2 : EReal) ^ R = 1 := by
      rw [← mul_pow_bi, div_eq_mul_inv, EReal.one_mul, EReal.mul_comm,
          mul_inv_cancel (by grind : (2 : EReal) ≠ 0), one_pow_bi]
    have hsum_all : sumRangeR (R + 1) (fun j => ofNat (binomNat R j)) = (2 : EReal) ^ R := by
      rw [← hbin1]
      exact sumRangeR_congr fun j _ => by rw [one_pow_bi, EReal.mul_one]
    have hsp : R + 1 = d + (R + 1 - d) := by omega
    rw [hsp, sumRangeR_append] at hsum_all
    have hlhs_eq : sumRangeR (R + 1) (fun r => if d ≤ r then ((1 : EReal) / 2) ^ r * ofNat (binomNat (r - 1) (d - 1)) else 0) =
        ((1 : EReal) / 2) ^ R * sumRangeR (R + 1 - d) (fun i => ofNat (binomNat R (d + i))) := by
      have h1 : ((1 : EReal) / 2) ^ R * sumRangeR d (fun j => ofNat (binomNat R j)) +
          ((1 : EReal) / 2) ^ R * sumRangeR (R + 1 - d) (fun i => ofNat (binomNat R (d + i))) = 1 := by
        rw [← EReal.mul_add, hsum_all, h2can]
      grind
    rw [hlhs_eq]
    have htail_le : sumRangeR (R + 1 - d) (fun i => ofNat (binomNat R (d + i))) ≤
        (1 / t) ^ d * (1 + t) ^ R := by
      have hpt : ∀ i, i < R + 1 - d →
          ofNat (binomNat R (d + i)) ≤ (1 / t) ^ d * (ofNat (binomNat R (d + i)) * t ^ (d + i)) := by
        intro i _
        have h1_le : 1 ≤ (1 / t) ^ d * t ^ (d + i) := by
          rw [pow_add_bi, ← EReal.mul_assoc]
          have hc : (1 / t) ^ d * t ^ d = 1 := by
            rw [← mul_pow_bi, div_eq_mul_inv, EReal.one_mul, EReal.mul_comm, mul_inv_cancel ht_ne, one_pow_bi]
          rw [hc, EReal.one_mul]
          have h := pow_le_pow_bi (le_of_lt zero_lt_one) ht1 i
          rwa [one_pow_bi] at h
        have hm := mul_le_mul_of_nonneg_left h1_le (ofNat_nonneg (binomNat R (d + i)))
        rw [EReal.mul_one] at hm; grind
      refine le_trans (sumRangeR_le hpt) ?_
      rw [sumRangeR_mul_left, ← binom_sum_pow t R]
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg_bi h1t_nn d)
      rw [hsp, sumRangeR_append]
      have hhead_nn : 0 ≤ sumRangeR d (fun j => ofNat (binomNat R j) * t ^ j) :=
        sumRangeR_nonneg fun _ _ => mul_nonneg (ofNat_nonneg _) (pow_nonneg_bi (le_of_lt ht0) _)
      grind
    have hm := mul_le_mul_of_nonneg_left htail_le (pow_nonneg_bi hhalf_nn R)
    have hpow_comb : ((1 : EReal) / 2) ^ R * ((1 / t) ^ d * (1 + t) ^ R) =
        (1 / t) ^ d * ((1 + t) / 2) ^ R := by
      have h2 : ((1 : EReal) / 2) ^ R * (1 + t) ^ R = ((1 + t) / 2) ^ R := by
        rw [← mul_pow_bi]; congr 1; simp only [div_eq_mul_inv]; grind
      rw [← EReal.mul_assoc, EReal.mul_comm (((1 : EReal) / 2) ^ R), EReal.mul_assoc, h2]
    rwa [hpow_comb] at hm

/-- **Quarter-Power Negative-Binomial Tail Bound (`negBinom_quarter_tail_le`)**:
    For every `1 ≤ d ≤ L ≤ U`:
      `∑_{t ≤ U - L} ((1/2)^2)^(L + t) * C(L + t - 1, d - 1) ≤ (1/2)^L`! -/
theorem negBinom_quarter_tail_le {d L U : Nat} (hd : 1 ≤ d) (hL : d ≤ L) (hLU : L ≤ U) :
    sumRangeR (U - L + 1) (fun t =>
      (((1 : EReal) / 2) ^ (L + t) * ((1 : EReal) / 2) ^ (L + t)) * ofNat (binomNat (L + t - 1) (d - 1))) ≤
      ((1 : EReal) / 2) ^ L := by
  have hhalf_nn : (0 : EReal) ≤ (1 : EReal) / 2 := div_nonneg (by grind) (by grind)
  have hhalf_le1 : ((1 : EReal) / 2) ≤ 1 := by
    have h2 : (2 : EReal) * ((1 : EReal) / 2) = 1 := by
      rw [div_eq_mul_inv, EReal.one_mul]; exact mul_inv_cancel (by grind)
    grind
  have hpt : ∀ t, t < U - L + 1 →
      (((1 : EReal) / 2) ^ (L + t) * ((1 : EReal) / 2) ^ (L + t)) * ofNat (binomNat (L + t - 1) (d - 1)) ≤
      ((1 : EReal) / 2) ^ L * (((1 : EReal) / 2) ^ (L + t) * ofNat (binomNat (L + t - 1) (d - 1))) := by
    intro t _
    have hpow : ((1 : EReal) / 2) ^ (L + t) ≤ ((1 : EReal) / 2) ^ L := by
      rw [pow_add_bi]
      have ht_le1 : ((1 : EReal) / 2) ^ t ≤ 1 := by
        have := pow_le_pow_bi hhalf_nn hhalf_le1 t; rwa [one_pow_bi] at this
      have hm := mul_le_mul_of_nonneg_left ht_le1 (pow_nonneg_bi hhalf_nn L)
      rwa [EReal.mul_one] at hm
    have hnn := mul_nonneg (pow_nonneg_bi hhalf_nn (L + t)) (ofNat_nonneg (binomNat (L + t - 1) (d - 1)))
    have hm := mul_le_mul_of_nonneg_right hpow hnn
    rw [EReal.mul_assoc]
    exact hm
  refine le_trans (sumRangeR_le hpt) ?_
  rw [sumRangeR_mul_left]
  have hsum_le1 : sumRangeR (U - L + 1) (fun t =>
        ((1 : EReal) / 2) ^ (L + t) * ofNat (binomNat (L + t - 1) (d - 1))) ≤ 1 := by
    have hid := negBinom_add_binom_tail_eq_one hd U
    have htail_nn : 0 ≤ ((1 : EReal) / 2) ^ U * sumRangeR d (fun j => ofNat (binomNat U j)) :=
      mul_nonneg (pow_nonneg_bi hhalf_nn U) (sumRangeR_nonneg fun _ _ => ofNat_nonneg _)
    have hUeq : U + 1 = L + (U - L + 1) := by omega
    rw [hUeq, sumRangeR_append] at hid
    have hhead_nn : 0 ≤ sumRangeR L (fun r => if d ≤ r then ((1 : EReal) / 2) ^ r * ofNat (binomNat (r - 1) (d - 1)) else 0) :=
      sumRangeR_nonneg fun r _ => by
        split
        · exact mul_nonneg (pow_nonneg_bi hhalf_nn r) (ofNat_nonneg _)
        · exact le_refl 0
    have hcongr : sumRangeR (U - L + 1) (fun t =>
          if d ≤ L + t then ((1 : EReal) / 2) ^ (L + t) * ofNat (binomNat (L + t - 1) (d - 1)) else 0) =
        sumRangeR (U - L + 1) (fun t =>
          ((1 : EReal) / 2) ^ (L + t) * ofNat (binomNat (L + t - 1) (d - 1))) :=
      sumRangeR_congr fun t _ => by simp only [show d ≤ L + t by omega, ↓reduceIte]
    rw [hcongr] at hid
    grind
  have hm := mul_le_mul_of_nonneg_left hsum_le1 (pow_nonneg_bi hhalf_nn L)
  rwa [EReal.mul_one] at hm

/-- Elementary Bernoulli inequality for subtraction: `1 - ofNat s * p ≤ (1 - p)^s` for `0 ≤ p ≤ 1`. -/
private theorem bernoulli_sub_bi {p : EReal} (_hp0 : 0 ≤ p) (hp1 : p ≤ 1) (s : Nat) :
    1 - ofNat s * p ≤ (1 - p) ^ s := by
  induction s with
  | zero => rw [ofNat_zero, EReal.zero_mul]; change 1 - 0 ≤ 1; grind
  | succ s ih =>
    have h1p : 0 ≤ 1 - p := by grind
    have hm := mul_le_mul_of_nonneg_right ih h1p
    have hsq : 0 ≤ ofNat s * (p * p) := mul_nonneg (ofNat_nonneg s) (sq_nonneg p)
    rw [ofNat_add, ofNat_one]
    change _ ≤ (1 - p) ^ s * (1 - p)
    grind

/-- **HEADLINE THEOREM 4 — Unconditional Quantitative Block-Injectivity TV Master Inequality
    (`blockInjectivity_tv_master`)**:
    For EVERY `n0`, `d ≥ 1`, `s ≥ 1`, `d ≤ L ≤ U` satisfying the zero-collision capacity
    condition `2 ^ (s * (U - d)) ≤ 3 ^ n0`, EVERY `Φ ≥ 0` bounding
    `∀ η, η % 3 ≠ 0 → normSq (syrFourier n0 η) ≤ Φ`, and EVERY rational tilts `0 < t_up ≤ 1`
    and `1 ≤ t_lo`:
    Let `N := n0 + s * d` and
      `G := shellL1 (N - 1) (fun x => sumListSeqR (blockShiftSeqs L U s) (fun ds => ((1 : EReal) / 2) ^ (shiftSum ds) * syrBlockMeasure n0 d ds x))`.
    Then:
      1. `0 ≤ G`,
      2. `G * G ≤ Φ * ofNat (3 ^ N) * ofNat ((U - L + 1) ^ s) * ((1 : EReal) / 2) ^ (s * L)`,
      3. `syrTV (N - 1) N ≤ G + 2 * ofNat s * ((1 / t_up) ^ (d - 1) * ((1 + t_up) / 2) ^ U + (1 / t_lo) ^ d * ((1 + t_lo) / 2) ^ (L - 1))`! -/
theorem blockInjectivity_tv_master {n0 d s L U : Nat}
    (hd : 1 ≤ d) (hs : 1 ≤ s) (hL : d ≤ L) (hLU : L ≤ U)
    (hcap : 2 ^ (s * (U - d)) ≤ 3 ^ n0)
    {Φ : EReal} (hΦ_nn : 0 ≤ Φ)
    (hΦ : ∀ η : Nat, η % 3 ≠ 0 → normSq (syrFourier n0 η) ≤ Φ)
    {t_up t_lo : EReal} (ht_up0 : 0 < t_up) (ht_up1 : t_up ≤ 1) (ht_lo1 : 1 ≤ t_lo) :
    let N := n0 + s * d
    let μ_good : Nat → EReal := fun x =>
      sumListSeqR (blockShiftSeqs L U s)
        (fun ds => ((1 : EReal) / 2) ^ (shiftSum ds) * syrBlockMeasure n0 d ds x)
    let G := shellL1 (N - 1) μ_good
    0 ≤ G ∧
    G * G ≤ Φ * ofNat (3 ^ N) * ofNat ((U - L + 1) ^ s) * ((1 : EReal) / 2) ^ (s * L) ∧
    syrTV (N - 1) N ≤ G +
      2 * ofNat s * ((1 / t_up) ^ (d - 1) * ((1 + t_up) / 2) ^ U +
                     (1 / t_lo) ^ d * ((1 + t_lo) / 2) ^ (L - 1)) := by
  intro N μ_good G
  have hN_ge1 : 1 ≤ N := by dsimp only [N]; have := Nat.mul_pos hs hd; omega
  have hN_succ : N - 1 + 1 = N := by omega
  have hhalf_nn : (0 : EReal) ≤ (1 : EReal) / 2 := div_nonneg (by grind) (by grind)
  refine ⟨shellL1_nonneg (N - 1) μ_good, ?_, ?_⟩
  · -- Part (2): `G * G ≤ Φ * ofNat (3^N) * ofNat ((U - L + 1)^s) * (1/2)^(s * L)`!
    have hG_le : G ≤ sumListSeqR (blockShiftSeqs L U s)
        (fun ds => ((1 : EReal) / 2) ^ (shiftSum ds) * shellL1 (N - 1) (syrBlockMeasure n0 d ds)) := by
      refine le_trans (shellL1_sumListSeqR_le (N - 1) (blockShiftSeqs L U s)
        (fun ds x => ((1 : EReal) / 2) ^ (shiftSum ds) * syrBlockMeasure n0 d ds x)) ?_
      exact sumListSeqR_le fun ds _ => by
        rw [shellL1_scale_nonneg (N - 1) (pow_nonneg_bi hhalf_nn (shiftSum ds)) (syrBlockMeasure n0 d ds)]
        exact le_refl _
    have hG_nn : 0 ≤ G := shellL1_nonneg (N - 1) μ_good
    have hsum_nn : 0 ≤ sumListSeqR (blockShiftSeqs L U s)
        (fun ds => ((1 : EReal) / 2) ^ (shiftSum ds) * shellL1 (N - 1) (syrBlockMeasure n0 d ds)) :=
      le_trans hG_nn hG_le
    have hsq1 : G * G ≤
        sumListSeqR (blockShiftSeqs L U s)
          (fun ds => ((1 : EReal) / 2) ^ (shiftSum ds) * shellL1 (N - 1) (syrBlockMeasure n0 d ds)) *
        sumListSeqR (blockShiftSeqs L U s)
          (fun ds => ((1 : EReal) / 2) ^ (shiftSum ds) * shellL1 (N - 1) (syrBlockMeasure n0 d ds)) :=
      le_trans (mul_le_mul_of_nonneg_right hG_le hG_nn) (mul_le_mul_of_nonneg_left hG_le hsum_nn)
    refine le_trans hsq1 ?_
    refine le_trans (sumListSeqR_cs_sq (blockShiftSeqs L U s) _) ?_
    rw [blockShiftSeqs_length L U s]
    -- Bound each squared term via `syrBlockMeasure_shellL1_sq_le` + `multiBlockPolys_lt_pow3`!
    have hterm_sq : ∀ ds ∈ blockShiftSeqs L U s,
        (((1 : EReal) / 2) ^ (shiftSum ds) * shellL1 (N - 1) (syrBlockMeasure n0 d ds)) *
        (((1 : EReal) / 2) ^ (shiftSum ds) * shellL1 (N - 1) (syrBlockMeasure n0 d ds)) ≤
        (Φ * ofNat (3 ^ N)) *
          ((((1 : EReal) / 2) ^ (shiftSum ds) * ((1 : EReal) / 2) ^ (shiftSum ds)) * ofNat (prodBinom d ds)) := by
      intro ds hds
      obtain ⟨hlen, hmem, _, hhi⟩ := blockShiftSeqs_mem hLU s ds hds
      have hds_d : ∀ Δ ∈ ds, d ≤ Δ := fun Δ hΔ => Nat.le_trans hL (hmem Δ hΔ).1
      have hds_1 : ∀ Δ ∈ ds, 1 ≤ Δ := fun Δ hΔ => Nat.le_trans hd (hds_d Δ hΔ)
      have hcap_ds : 2 ^ (shiftSum ds - ds.length * d) ≤ 3 ^ n0 := by
        refine Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) ?_) hcap
        rw [hlen]
        have hmul : s * (U - d) = s * U - s * d := Nat.mul_sub_left_distrib s U d
        omega
      have hlt := multiBlockPolys_lt_pow3 (n0 := n0) hd hds_d hcap_ds
      have hbd := syrBlockMeasure_shellL1_sq_le (n0 := n0) hd hds_1 (by rw [hlen]; exact hs) hlt hΦ_nn hΦ
      rw [hlen] at hbd
      have hre : (((1 : EReal) / 2) ^ (shiftSum ds) * shellL1 (N - 1) (syrBlockMeasure n0 d ds)) *
          (((1 : EReal) / 2) ^ (shiftSum ds) * shellL1 (N - 1) (syrBlockMeasure n0 d ds)) =
          (((1 : EReal) / 2) ^ (shiftSum ds) * ((1 : EReal) / 2) ^ (shiftSum ds)) *
            (shellL1 (N - 1) (syrBlockMeasure n0 d ds) * shellL1 (N - 1) (syrBlockMeasure n0 d ds)) := by grind
      rw [hre]
      have hm := mul_le_mul_of_nonneg_left hbd
        (mul_nonneg (pow_nonneg_bi hhalf_nn (shiftSum ds)) (pow_nonneg_bi hhalf_nn (shiftSum ds)))
      have hre2 : (((1 : EReal) / 2) ^ (shiftSum ds) * ((1 : EReal) / 2) ^ (shiftSum ds)) *
          (Φ * ofNat (3 ^ N) * ofNat (prodBinom d ds)) =
          (Φ * ofNat (3 ^ N)) *
          ((((1 : EReal) / 2) ^ (shiftSum ds) * ((1 : EReal) / 2) ^ (shiftSum ds)) * ofNat (prodBinom d ds)) := by grind
      rwa [hre2] at hm
    have hsum_sq := sumListSeqR_le hterm_sq
    rw [← sumListSeqR_mul_left] at hsum_sq
    -- Factor `sumListSeqR (blockShiftSeqs L U s) ((1/2)^A * (1/2)^A * prodBinom d ds)` as an `s`-th power!
    have hprod_q : sumListSeqR (blockShiftSeqs L U s)
          (fun ds => (((1 : EReal) / 2) ^ (shiftSum ds) * ((1 : EReal) / 2) ^ (shiftSum ds)) * ofNat (prodBinom d ds)) =
        (sumRangeR (U - L + 1) (fun t =>
          (((1 : EReal) / 2) ^ (L + t) * ((1 : EReal) / 2) ^ (L + t)) * ofNat (binomNat (L + t - 1) (d - 1)))) ^ s := by
      clear hsum_sq hterm_sq hsq1 hG_le hG_nn hsum_nn hcap hN_ge1 hN_succ hs
      induction s with
      | zero => simp [blockShiftSeqs, sumListSeqR, shiftSum, prodBinom, ofNat_one]; grind
      | succ s ihs =>
        simp only [blockShiftSeqs]
        rw [sumListSeqR_flatMap_range]
        have hstep : ∀ t, t < U - L + 1 →
            sumListSeqR ((blockShiftSeqs L U s).map (fun rest => (L + t) :: rest))
              (fun ds => (((1 : EReal) / 2) ^ (shiftSum ds) * ((1 : EReal) / 2) ^ (shiftSum ds)) * ofNat (prodBinom d ds)) =
            ((((1 : EReal) / 2) ^ (L + t) * ((1 : EReal) / 2) ^ (L + t)) * ofNat (binomNat (L + t - 1) (d - 1))) *
              sumListSeqR (blockShiftSeqs L U s)
                (fun rest => (((1 : EReal) / 2) ^ (shiftSum rest) * ((1 : EReal) / 2) ^ (shiftSum rest)) * ofNat (prodBinom d rest)) := by
          intro t _
          rw [sumListSeqR_map, sumListSeqR_mul_left]
          apply sumListSeqR_congr; intro rest _
          simp only [shiftSum, prodBinom, pow_add_bi, ofNat_mul]; grind
        rw [sumRangeR_congr hstep, sumRangeR_mul_right_bi, ihs]
        let B := sumRangeR (U - L + 1) (fun t =>
          (((1 : EReal) / 2) ^ (L + t) * ((1 : EReal) / 2) ^ (L + t)) * ofNat (binomNat (L + t - 1) (d - 1)))
        exact EReal.mul_comm B (B ^ s)
    have hq_le := negBinom_quarter_tail_le hd hL hLU
    have hq_nn : 0 ≤ sumRangeR (U - L + 1) (fun t =>
        (((1 : EReal) / 2) ^ (L + t) * ((1 : EReal) / 2) ^ (L + t)) * ofNat (binomNat (L + t - 1) (d - 1))) :=
      sumRangeR_nonneg fun t _ =>
        mul_nonneg (mul_nonneg (pow_nonneg_bi hhalf_nn _) (pow_nonneg_bi hhalf_nn _)) (ofNat_nonneg _)
    have hq_pow : (sumRangeR (U - L + 1) (fun t =>
        (((1 : EReal) / 2) ^ (L + t) * ((1 : EReal) / 2) ^ (L + t)) * ofNat (binomNat (L + t - 1) (d - 1)))) ^ s ≤
        ((1 : EReal) / 2) ^ (s * L) := by
      rw [Nat.mul_comm s L, pow_mul_bi]
      exact pow_le_pow_bi hq_nn hq_le s
    rw [hprod_q] at hsum_sq
    have hfinal := mul_le_mul_of_nonneg_left
      (le_trans hsum_sq (mul_le_mul_of_nonneg_left hq_pow (mul_nonneg hΦ_nn (ofNat_nonneg _))))
      (ofNat_nonneg ((U - L + 1) ^ s))
    have hre_fin : ofNat ((U - L + 1) ^ s) * (Φ * ofNat (3 ^ N) * ((1 : EReal) / 2) ^ (s * L)) =
        Φ * ofNat (3 ^ N) * ofNat ((U - L + 1) ^ s) * ((1 : EReal) / 2) ^ (s * L) := by grind
    rwa [hre_fin] at hfinal
  · -- Part (3): `syrTV (N - 1) N ≤ G + 2 * s * (upper_tail + lower_tail)`!
    let μ_rem : Nat → EReal := fun x => syrProb N x - μ_good x
    have hrem_nn : ∀ x, x < 3 ^ N → 0 ≤ μ_rem x := fun x hx => by
      have hle := blockShiftSeqs_sub_measure_le (n0 := n0) hd hL hLU s x hx
      dsimp only [μ_rem, μ_good]; grind
    have hsplit_fn : syrProb N = fun x => μ_good x + μ_rem x := by
      funext x; dsimp only [μ_rem]; grind
    have htv_eq : syrTV (N - 1) N = shellL1 (N - 1) (syrProb N) := by
      have h := shellL1_syrProb_eq_syrTV (N - 1)
      rw [hN_succ] at h; exact h.symm
    rw [htv_eq, hsplit_fn]
    refine le_trans (shellL1_add_le (N - 1) μ_good μ_rem) ?_
    apply EReal.add_le_add (le_refl G)
    have hrem_shell := shellL1_le_two_sum (N - 1) (f := μ_rem) (by rwa [hN_succ])
    rw [hN_succ] at hrem_shell
    refine le_trans hrem_shell ?_
    -- Compute `sumRangeR (3^N) μ_rem = 1 - mass(μ_good) = 1 - (1 - p_tail)^s ≤ s * p_tail`!
    have hsum_rem : sumRangeR (3 ^ N) μ_rem =
        1 - (sumRangeR (U - L + 1) (fun t => ((1 : EReal) / 2) ^ (L + t) * ofNat (binomNat (L + t - 1) (d - 1)))) ^ s := by
      have hsub : sumRangeR (3 ^ N) μ_rem = sumRangeR (3 ^ N) (syrProb N) - sumRangeR (3 ^ N) μ_good := by
        dsimp only [μ_rem]
        have h1 : sumRangeR (3 ^ N) (syrProb N) = sumRangeR (3 ^ N) (fun x => μ_good x + (syrProb N x - μ_good x)) :=
          sumRangeR_congr fun x _ => by grind
        rw [h1, sumRangeR_add]; grind
      rw [hsub, syrProb_sum_one N, blockShiftSeqs_total_mass hd hL hLU s]
    rw [hsum_rem]
    -- Identify `1 - single_block_mass = upper_tail + lower_tail`!
    let p_up := ((1 : EReal) / 2) ^ U * sumRangeR d (fun j => ofNat (binomNat U j))
    let p_lo := sumRangeR L (fun r => if d ≤ r then ((1 : EReal) / 2) ^ r * ofNat (binomNat (r - 1) (d - 1)) else 0)
    have hmass_eq : sumRangeR (U - L + 1) (fun t => ((1 : EReal) / 2) ^ (L + t) * ofNat (binomNat (L + t - 1) (d - 1))) =
        1 - (p_up + p_lo) := by
      have hid := negBinom_add_binom_tail_eq_one hd U
      have hUeq : U + 1 = L + (U - L + 1) := by omega
      rw [hUeq, sumRangeR_append] at hid
      have hcongr : sumRangeR (U - L + 1) (fun t =>
            if d ≤ L + t then ((1 : EReal) / 2) ^ (L + t) * ofNat (binomNat (L + t - 1) (d - 1)) else 0) =
          sumRangeR (U - L + 1) (fun t => ((1 : EReal) / 2) ^ (L + t) * ofNat (binomNat (L + t - 1) (d - 1))) :=
        sumRangeR_congr fun t _ => by simp only [show d ≤ L + t by omega, ↓reduceIte]
      rw [hcongr] at hid
      dsimp only [p_up, p_lo]; grind
    have hp_nn : 0 ≤ p_up + p_lo := by
      have h1 : 0 ≤ p_up := mul_nonneg (pow_nonneg_bi hhalf_nn U) (sumRangeR_nonneg fun _ _ => ofNat_nonneg _)
      have h2 : 0 ≤ p_lo := sumRangeR_nonneg fun r _ => by
        split
        · exact mul_nonneg (pow_nonneg_bi hhalf_nn r) (ofNat_nonneg _)
        · exact le_refl 0
      grind
    have hp_le1 : p_up + p_lo ≤ 1 := by
      have hmass_nn : 0 ≤ sumRangeR (U - L + 1) (fun t => ((1 : EReal) / 2) ^ (L + t) * ofNat (binomNat (L + t - 1) (d - 1))) :=
        sumRangeR_nonneg fun t _ => mul_nonneg (pow_nonneg_bi hhalf_nn _) (ofNat_nonneg _)
      rw [hmass_eq] at hmass_nn; grind
    rw [hmass_eq]
    have hbern := bernoulli_sub_bi hp_nn hp_le1 s
    have h1_sub : 1 - (1 - (p_up + p_lo)) ^ s ≤ ofNat s * (p_up + p_lo) := by grind
    have hup_bd : p_up ≤ (1 / t_up) ^ (d - 1) * ((1 + t_up) / 2) ^ U :=
      binom_tail_chernoff_upper ht_up0 ht_up1 hd U
    have hlo_bd : p_lo ≤ (1 / t_lo) ^ d * ((1 + t_lo) / 2) ^ (L - 1) := by
      have hL1 : L = (L - 1) + 1 := by omega
      dsimp only [p_lo]; rw [hL1]
      exact negBinom_lower_tail_chernoff ht_lo1 hd (L - 1)
    have hcomb := le_trans h1_sub (mul_le_mul_of_nonneg_left (EReal.add_le_add hup_bd hlo_bd) (ofNat_nonneg s))
    have hfin := mul_le_mul_of_nonneg_left hcomb (by grind : (0 : EReal) ≤ 2)
    rwa [← EReal.mul_assoc] at hfin

/-! ### Part 5: Breaking the Naive `1/3` Parseval Barrier → Exponential `syrTV` Decay →
    `DyadicTvSummable` → Tao's Almost-Bounded Collatz Orbits Theorem -/

private theorem exists_nat_ge_bi (x : EReal) : ∃ n : Nat, x ≤ ofNat n := by
  have hlt : x < x + 1 := by grind
  obtain ⟨q, hxq, _⟩ := exists_rat_between hlt
  obtain ⟨n, hqn⟩ := rat_exists_nat_ge q
  refine ⟨n, le_trans (le_of_lt hxq) ?_⟩
  have hqR := ofRat_le_iff.mpr hqn
  exact hqR

private theorem bernoulli_add_bi {x : EReal} (hx : 0 ≤ x) (n : Nat) :
    1 + ofNat n * x ≤ (1 + x) ^ n := by
  induction n with
  | zero => rw [ofNat_zero, EReal.zero_mul, EReal.add_zero]; exact le_refl 1
  | succ n ih =>
    have h1x : 0 ≤ 1 + x := by grind
    have hm := mul_le_mul_of_nonneg_right ih h1x
    have hsq : 0 ≤ ofNat n * (x * x) := mul_nonneg (ofNat_nonneg n) (sq_nonneg x)
    rw [ofNat_add, ofNat_one]
    change _ ≤ (1 + x) ^ n * (1 + x)
    grind

private theorem pow_le_of_lt_one_bi {ρ ε : EReal} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hε : 0 < ε) :
    ∃ K : Nat, 1 ≤ K ∧ ρ ^ K ≤ ε := by
  by_cases hρz : ρ = 0
  · refine ⟨1, Nat.le_refl 1, ?_⟩
    rw [hρz]; change 1 * 0 ≤ ε; rw [EReal.mul_zero]; exact le_of_lt hε
  · have hρp : 0 < ρ := ⟨hρ0, fun h => hρz h.symm⟩
    let δ : EReal := (1 - ρ) / ρ
    have hδp : 0 < δ := div_pos (by grind) hρp
    have h1d : 1 + δ = 1 / ρ := by
      dsimp only [δ]; have hc := mul_inv_cancel (ne_of_lt hρp).symm
      simp only [div_eq_mul_inv]; grind
    obtain ⟨n, hn⟩ := exists_nat_ge_bi (1 / (ε * δ))
    refine ⟨n + 1, by omega, ?_⟩
    have hbern := bernoulli_add_bi (le_of_lt hδp) (n + 1)
    rw [h1d] at hbern
    have hge : 1 / ε ≤ (1 / ρ) ^ (n + 1) := by
      have h1 : 1 / ε ≤ ofNat (n + 1) * δ := by
        have hεd : 0 < ε * δ := mul_pos hε hδp
        have hm := mul_le_mul_of_nonneg_right hn (le_of_lt hδp)
        have hc := mul_inv_cancel (ne_of_lt hδp).symm
        have hL : 1 / (ε * δ) * δ = 1 / ε := by
          simp only [div_eq_mul_inv, inv_mul_rev]; grind
        rw [hL] at hm
        have hn_le : ofNat n ≤ ofNat (n + 1) := ofNat_le_iff.mpr (by omega)
        exact le_trans hm (mul_le_mul_of_nonneg_right hn_le (le_of_lt hδp))
      grind
    have hpow_pos : 0 < ρ ^ (n + 1) := pow_pos_bi hρp (n + 1)
    have hcan_ρ : (1 / ρ) ^ (n + 1) * ρ ^ (n + 1) = 1 := by
      rw [← mul_pow_bi, div_eq_mul_inv, EReal.one_mul, EReal.mul_comm,
          mul_inv_cancel (ne_of_lt hρp).symm, one_pow_bi]
    have h1 := mul_le_mul_of_nonneg_right hge (le_of_lt hpow_pos)
    rw [hcan_ρ] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hε)
    have hcan_ε : ε * (1 / ε) = 1 := by
      rw [div_eq_mul_inv, EReal.one_mul]; exact mul_inv_cancel (ne_of_lt hε).symm
    rw [← EReal.mul_assoc, hcan_ε, EReal.one_mul, EReal.mul_one] at h2
    exact h2

private theorem sq_le_sq_of_nonneg_bi {x y : EReal} (_hx : 0 ≤ x) (hy : 0 ≤ y) (h : x * x ≤ y * y) :
    x ≤ y :=
  Classical.byContradiction fun hlt => by
    have hyx : y < x := by grind
    have h1 : y * y < x * x := by
      have hpos : 0 < x + y := by grind
      have hdiff : 0 < (x - y) * (x + y) := mul_pos (by grind) hpos
      grind
    grind

/-- Pure `Nat` Bernoulli inequality: `a ^ k + k * a ^ (k - 1) ≤ (a + 1) ^ k` for `1 ≤ k`. -/
private theorem nat_pow_succ_ge (a : Nat) : ∀ k : Nat, 1 ≤ k → a ^ k + k * a ^ (k - 1) ≤ (a + 1) ^ k := by
  intro k; induction k with
  | zero => intro h; omega
  | succ k ih =>
    intro _
    cases k with
    | zero => simp
    | succ k' =>
      have hprev := ih (by omega)
      simp only [Nat.add_sub_cancel] at hprev ⊢
      have hstep : (a + 1) ^ (k' + 2) = (a + 1) ^ (k' + 1) * (a + 1) := Nat.pow_succ _ _
      rw [hstep]
      have h1 := Nat.mul_le_mul_right (a + 1) hprev
      have h2 : a ^ (k' + 2) + (k' + 2) * a ^ (k' + 1) ≤ (a ^ (k' + 1) + (k' + 1) * a ^ k') * (a + 1) := by
        rw [Nat.pow_succ a (k' + 1), Nat.pow_succ a k']; grind
      exact Nat.le_trans h2 h1

/-- Pure-algebraic upper Chernoff base `< 1` for EVERY `M ≥ 1` (zero logs, zero calculus!):
    at `t = 4M / (4M + 1)`, `(1/t)^M * ((1 + t)/2)^(2M + 1) < 1`! -/
private theorem chernoff_upper_base_lt_one (M : Nat) (hM : 1 ≤ M) :
    let t := ofNat (4 * M) / ofNat (4 * M + 1)
    0 < t ∧ t ≤ 1 ∧ (1 / t) ^ M * ((1 + t) / 2) ^ (2 * M + 1) < 1 := by
  intro t
  have h4M_pos : (0 : EReal) < ofNat (4 * M) := ofNat_pos (by omega)
  have h4M1_pos : (0 : EReal) < ofNat (4 * M + 1) := ofNat_pos (by omega)
  have h8M1_pos : (0 : EReal) < ofNat (8 * M + 1) := ofNat_pos (by omega)
  have h8M2_pos : (0 : EReal) < ofNat (8 * M + 2) := ofNat_pos (by omega)
  have ht_pos : 0 < t := div_pos h4M_pos h4M1_pos
  have ht_le1 : t ≤ 1 := by
    dsimp only [t]
    have hle : ofNat (4 * M) ≤ ofNat (4 * M + 1) := ofNat_le_iff.mpr (by omega)
    have hm := mul_le_mul_of_nonneg_right hle (le_of_lt (inv_pos h4M1_pos))
    rwa [← div_eq_mul_inv, mul_inv_cancel (ne_of_lt h4M1_pos).symm] at hm
  refine ⟨ht_pos, ht_le1, ?_⟩
  have h1t_eq : 1 / t = ofNat (4 * M + 1) / ofNat (4 * M) := by
    dsimp only [t]
    have hc1 := mul_inv_cancel (ne_of_lt h4M_pos).symm
    have hc2 := mul_inv_cancel (ne_of_lt h4M1_pos).symm
    simp only [div_eq_mul_inv, inv_mul_rev, inv_inv (ne_of_lt h4M1_pos).symm]; grind
  have h1pt_eq : (1 + t) / 2 = ofNat (8 * M + 1) / ofNat (8 * M + 2) := by
    dsimp only [t]
    have h81 : ofNat (8 * M + 1) = ofNat (4 * M + 1) + ofNat (4 * M) := by
      rw [← ofNat_add]; congr 1; omega
    have h82 : ofNat (8 * M + 2) = 2 * ofNat (4 * M + 1) := by
      rw [show 8 * M + 2 = 2 * (4 * M + 1) by omega, ofNat_mul]; rfl
    have hc2 := mul_inv_cancel (ne_of_lt h4M1_pos).symm
    have h2c := mul_inv_cancel (x := (2 : EReal)) (by grind)
    rw [h81, h82]; simp only [div_eq_mul_inv, inv_mul_rev]; grind
  rw [h1t_eq, h1pt_eq]
  -- Show reciprocal `R = t^M * ((8M + 2)/(8M + 1))^(2M + 1) > 1`!
  let u := ofNat (8 * M + 2) / ofNat (8 * M + 1)
  have hu_pos : 0 < u := div_pos h8M2_pos h8M1_pos
  let B := t * (u * u)
  have h64M2_ge1 : 1 ≤ 64 * M * M := Nat.mul_pos (Nat.mul_pos (by decide : 0 < 64) hM) hM
  have hB_ge : 1 - 1 / ofNat (64 * M * M) ≤ B := by
    have h64_pos : (0 : EReal) < ofNat (64 * M * M) := ofNat_pos h64M2_ge1
    have hD_pos : (0 : EReal) < ofNat ((4 * M + 1) * (8 * M + 1) * (8 * M + 1)) :=
      ofNat_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
    have hB_eq : B = ofNat (4 * M * (8 * M + 2) * (8 * M + 2)) /
        ofNat ((4 * M + 1) * (8 * M + 1) * (8 * M + 1)) := by
      dsimp only [B, t, u]
      rw [ofNat_mul (4 * M * (8 * M + 2)), ofNat_mul (4 * M),
          ofNat_mul ((4 * M + 1) * (8 * M + 1)), ofNat_mul (4 * M + 1)]
      simp only [div_eq_mul_inv, inv_mul_rev]; grind
    rw [hB_eq]
    -- Cross-multiply: `(64 M^2 - 1) * (4M + 1) * (8M + 1)^2 ≤ 64 M^2 * 4M * (8M + 2)^2`!
    have hnat : (64 * M * M - 1) * ((4 * M + 1) * (8 * M + 1) * (8 * M + 1)) ≤
        (64 * M * M) * (4 * M * (8 * M + 2) * (8 * M + 2)) := by
      have hexp1 : (64 * M * M - 1) * ((4 * M + 1) * (8 * M + 1) * (8 * M + 1)) +
          ((4 * M + 1) * (8 * M + 1) * (8 * M + 1)) =
          (64 * M * M) * ((4 * M + 1) * (8 * M + 1) * (8 * M + 1)) := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel h64M2_ge1]
      have hdiff : (64 * M * M) * ((4 * M + 1) * (8 * M + 1) * (8 * M + 1)) =
          (64 * M * M) * (4 * M * (8 * M + 2) * (8 * M + 2)) + (64 * M * M) * (4 * M + 1) := by grind
      have hcmp : (64 * M * M) * (4 * M + 1) ≤ (4 * M + 1) * (8 * M + 1) * (8 * M + 1) := by
        have h1 : 64 * M * M ≤ (8 * M + 1) * (8 * M + 1) := by grind
        have h2 := Nat.mul_le_mul_left (4 * M + 1) h1
        grind
      omega
    have hR := ofNat_le_iff.mpr hnat
    have h64sub : ofNat (64 * M * M - 1) = ofNat (64 * M * M) - 1 := by
      have hadd := ofNat_add (64 * M * M - 1) 1
      rw [Nat.sub_add_cancel h64M2_ge1, ofNat_one] at hadd; grind
    rw [ofNat_mul (64 * M * M - 1), ofNat_mul (64 * M * M), h64sub] at hR
    have hm := mul_le_mul_of_nonneg_right hR (le_of_lt (mul_pos (inv_pos h64_pos) (inv_pos hD_pos)))
    have hc1 := mul_inv_cancel (ne_of_lt h64_pos).symm
    have hc2 := mul_inv_cancel (ne_of_lt hD_pos).symm
    simp only [div_eq_mul_inv] at hm ⊢
    grind
  have h64_pos : (0 : EReal) < ofNat (64 * M * M) := ofNat_pos h64M2_ge1
  have h64M_pos : (0 : EReal) < ofNat (64 * M) := ofNat_pos (by omega)
  have hp0 : 0 ≤ 1 / ofNat (64 * M * M) := div_nonneg (by grind) (le_of_lt h64_pos)
  have hp1 : 1 / ofNat (64 * M * M) ≤ 1 := by
    have h1 : (1 : EReal) ≤ ofNat (64 * M * M) := by
      rw [← ofNat_one]; exact ofNat_le_iff.mpr h64M2_ge1
    have hm := mul_le_mul_of_nonneg_right h1 (le_of_lt (inv_pos h64_pos))
    rwa [EReal.one_mul, mul_inv_cancel (ne_of_lt h64_pos).symm, ← EReal.one_mul (inv _), ← div_eq_mul_inv] at hm
  have hBM_ge : 1 - 1 / ofNat (64 * M) ≤ B ^ M := by
    have hbern := bernoulli_sub_bi hp0 hp1 M
    have h1sub_nn : 0 ≤ 1 - 1 / ofNat (64 * M * M) := by grind
    have hpow := pow_le_pow_bi h1sub_nn hB_ge M
    have hsimp : ofNat M * (1 / ofNat (64 * M * M)) = 1 / ofNat (64 * M) := by
      have hsplit : ofNat (64 * M * M) = ofNat (64 * M) * ofNat M := ofNat_mul (64 * M) M
      have hM_ne : ofNat M ≠ 0 := (ne_of_lt (ofNat_pos hM)).symm
      have hcM := mul_inv_cancel hM_ne
      rw [hsplit]; simp only [div_eq_mul_inv, inv_mul_rev]; grind
    rw [hsimp] at hbern
    exact le_trans hbern hpow
  have hR_gt1 : 1 < u * B ^ M := by
    have h1 : (1 - 1 / ofNat (64 * M)) * u ≤ u * B ^ M := by
      rw [EReal.mul_comm (1 - 1 / ofNat (64 * M)) u]
      exact mul_le_mul_of_nonneg_left hBM_ge (le_of_lt hu_pos)
    have h2 : 1 < (1 - 1 / ofNat (64 * M)) * u := by
      dsimp only [u]
      have hnat : 64 * M * (8 * M + 1) < (64 * M - 1) * (8 * M + 2) := by
        have h64ge : 1 ≤ 64 * M := by omega
        have h1' : (64 * M - 1) * (8 * M + 2) + (8 * M + 2) = 64 * M * (8 * M + 2) := by
          rw [← Nat.add_one_mul, Nat.sub_add_cancel h64ge]
        have h2' : 64 * M * (8 * M + 2) = 64 * M * (8 * M + 1) + 64 * M := by grind
        omega
      have hR := ofNat_lt_iff.mpr hnat
      have h64sub : ofNat (64 * M - 1) = ofNat (64 * M) - 1 := by
        have hadd := ofNat_add (64 * M - 1) 1
        rw [Nat.sub_add_cancel (by omega : 1 ≤ 64 * M), ofNat_one] at hadd; grind
      rw [ofNat_mul (64 * M), ofNat_mul (64 * M - 1), h64sub] at hR
      have hm := mul_lt_mul_of_pos_right hR (mul_pos (inv_pos h64M_pos) (inv_pos h8M1_pos))
      have hc1 := mul_inv_cancel (ne_of_lt h64M_pos).symm
      have hc2 := mul_inv_cancel (ne_of_lt h8M1_pos).symm
      simp only [div_eq_mul_inv] at hm ⊢
      grind
    exact lt_of_lt_of_le h2 h1
  -- `L * (u * B^M) = 1` with `0 < L` and `1 < u * B^M` implies `L < 1`!
  let Lval := (ofNat (4 * M + 1) / ofNat (4 * M)) ^ M * (ofNat (8 * M + 1) / ofNat (8 * M + 2)) ^ (2 * M + 1)
  have hL_pos : 0 < Lval :=
    mul_pos (pow_pos_bi (div_pos h4M1_pos h4M_pos) M) (pow_pos_bi (div_pos h8M1_pos h8M2_pos) (2 * M + 1))
  have hLR : Lval * (u * B ^ M) = 1 := by
    dsimp only [Lval, B]
    rw [mul_pow_bi t (u * u) M, mul_pow_bi u u M, ← pow_add_bi u M M]
    have h2M : M + M = 2 * M := by omega
    rw [h2M]
    have hu_pow : u * u ^ (2 * M) = u ^ (2 * M + 1) := by
      change u * u ^ (2 * M) = u ^ (2 * M) * u; exact EReal.mul_comm _ _
    have hre : ((ofNat (4 * M + 1) / ofNat (4 * M)) ^ M * (ofNat (8 * M + 1) / ofNat (8 * M + 2)) ^ (2 * M + 1)) *
        (u * (t ^ M * u ^ (2 * M))) =
        ((ofNat (4 * M + 1) / ofNat (4 * M)) ^ M * t ^ M) *
        ((ofNat (8 * M + 1) / ofNat (8 * M + 2)) ^ (2 * M + 1) * (u * u ^ (2 * M))) := by grind
    rw [hre, hu_pow, ← mul_pow_bi, ← mul_pow_bi]
    have hc1 : (ofNat (4 * M + 1) / ofNat (4 * M)) * t = 1 := by
      dsimp only [t]
      have c1 := mul_inv_cancel (ne_of_lt h4M_pos).symm
      have c2 := mul_inv_cancel (ne_of_lt h4M1_pos).symm
      simp only [div_eq_mul_inv]; grind
    have hc2 : (ofNat (8 * M + 1) / ofNat (8 * M + 2)) * u = 1 := by
      dsimp only [u]
      have c1 := mul_inv_cancel (ne_of_lt h8M1_pos).symm
      have c2 := mul_inv_cancel (ne_of_lt h8M2_pos).symm
      simp only [div_eq_mul_inv]; grind
    rw [hc1, hc2, one_pow_bi, one_pow_bi, EReal.mul_one]
  have hm := mul_lt_mul_of_pos_left hR_gt1 hL_pos
  rw [EReal.mul_one, hLR] at hm
  exact hm

/-- Pure-algebraic lower Chernoff base `< 1` for EVERY `M ≥ 1` (zero logs, zero calculus!):
    at `t = 4M / (4M - 1)`, `(1/t)^M * ((1 + t)/2)^(2M - 1) < 1`! -/
private theorem chernoff_lower_base_lt_one (M : Nat) (hM : 1 ≤ M) :
    let t := ofNat (4 * M) / ofNat (4 * M - 1)
    1 ≤ t ∧ (1 / t) ^ M * ((1 + t) / 2) ^ (2 * M - 1) < 1 := by
  intro t
  cases M with
  | zero => omega
  | succ M' =>
    have h4M_eq : 4 * (M' + 1) = 4 * M' + 4 := by omega
    have h4M1_eq : 4 * (M' + 1) - 1 = 4 * M' + 3 := by omega
    have h8M1_eq : 8 * (M' + 1) - 1 = 8 * M' + 7 := by omega
    have h8M2_eq : 8 * (M' + 1) - 2 = 8 * M' + 6 := by omega
    have h2M1_eq : 2 * (M' + 1) - 1 = 2 * M' + 1 := by omega
    have h4M_pos : (0 : EReal) < ofNat (4 * (M' + 1)) := ofNat_pos (by omega)
    have h4M1_pos : (0 : EReal) < ofNat (4 * (M' + 1) - 1) := ofNat_pos (by omega)
    have h8M1_pos : (0 : EReal) < ofNat (8 * M' + 7) := ofNat_pos (by omega)
    have h8M2_pos : (0 : EReal) < ofNat (8 * M' + 6) := ofNat_pos (by omega)
    have ht_ge1 : 1 ≤ t := by
      dsimp only [t]
      have hle : ofNat (4 * (M' + 1) - 1) ≤ ofNat (4 * (M' + 1)) := ofNat_le_iff.mpr (by omega)
      have hm := mul_le_mul_of_nonneg_right hle (le_of_lt (inv_pos h4M1_pos))
      rwa [mul_inv_cancel (ne_of_lt h4M1_pos).symm, ← div_eq_mul_inv] at hm
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht_ge1
    refine ⟨ht_ge1, ?_⟩
    have h1t_eq : 1 / t = ofNat (4 * M' + 3) / ofNat (4 * M' + 4) := by
      dsimp only [t]; rw [h4M1_eq, h4M_eq]
      have c1 := mul_inv_cancel (ne_of_lt (ofNat_pos (n := 4 * M' + 4) (by omega))).symm
      have c2 := mul_inv_cancel (ne_of_lt (ofNat_pos (n := 4 * M' + 3) (by omega))).symm
      simp only [div_eq_mul_inv, inv_mul_rev, inv_inv (ne_of_lt (ofNat_pos (n := 4 * M' + 3) (by omega))).symm]
      grind
    have h1pt_eq : (1 + t) / 2 = ofNat (8 * M' + 7) / ofNat (8 * M' + 6) := by
      dsimp only [t]; rw [h4M1_eq, h4M_eq]
      have h87 : ofNat (8 * M' + 7) = ofNat (4 * M' + 3) + ofNat (4 * M' + 4) := by
        rw [← ofNat_add]; congr 1; omega
      have h86 : ofNat (8 * M' + 6) = 2 * ofNat (4 * M' + 3) := by
        rw [show 8 * M' + 6 = 2 * (4 * M' + 3) by omega, ofNat_mul]; rfl
      have c2 := mul_inv_cancel (ne_of_lt (ofNat_pos (n := 4 * M' + 3) (by omega))).symm
      have h2c := mul_inv_cancel (x := (2 : EReal)) (by grind)
      rw [h87, h86]; simp only [div_eq_mul_inv, inv_mul_rev]; grind
    rw [h1t_eq, h1pt_eq, h2M1_eq]
    -- Reciprocal `R = (8M'+7)/(8M'+6) * (t * ((8M'+6)/(8M'+7))^2)^(M'+1) > 1`!
    let v := ofNat (8 * M' + 6) / ofNat (8 * M' + 7)
    let w := ofNat (8 * M' + 7) / ofNat (8 * M' + 6)
    have hv_pos : 0 < v := div_pos h8M2_pos h8M1_pos
    have hw_pos : 0 < w := div_pos h8M1_pos h8M2_pos
    let B := t * (v * v)
    let M0 := M' + 1
    have h32M2_ge1 : 1 ≤ 32 * M0 * M0 :=
      Nat.mul_pos (Nat.mul_pos (by decide : 0 < 32) (by dsimp only [M0]; omega)) (by dsimp only [M0]; omega)
    have h32_pos : (0 : EReal) < ofNat (32 * M0 * M0) := ofNat_pos h32M2_ge1
    have h32M_pos : (0 : EReal) < ofNat (32 * M0) := ofNat_pos (by dsimp only [M0]; omega)
    have hB_ge : 1 - 1 / ofNat (32 * M0 * M0) ≤ B := by
      have hD_pos : (0 : EReal) < ofNat ((4 * M' + 3) * (8 * M' + 7) * (8 * M' + 7)) :=
        ofNat_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
      have hB_eq : B = ofNat ((4 * M' + 4) * (8 * M' + 6) * (8 * M' + 6)) /
          ofNat ((4 * M' + 3) * (8 * M' + 7) * (8 * M' + 7)) := by
        dsimp only [B, t, v]; rw [h4M1_eq, h4M_eq]
        rw [ofNat_mul ((4 * M' + 4) * (8 * M' + 6)), ofNat_mul (4 * M' + 4),
            ofNat_mul ((4 * M' + 3) * (8 * M' + 7)), ofNat_mul (4 * M' + 3)]
        simp only [div_eq_mul_inv, inv_mul_rev]; grind
      rw [hB_eq]
      have hnat : (32 * M0 * M0 - 1) * ((4 * M' + 3) * (8 * M' + 7) * (8 * M' + 7)) ≤
          (32 * M0 * M0) * ((4 * M' + 4) * (8 * M' + 6) * (8 * M' + 6)) := by
        have hexp1 : (32 * M0 * M0 - 1) * ((4 * M' + 3) * (8 * M' + 7) * (8 * M' + 7)) +
            ((4 * M' + 3) * (8 * M' + 7) * (8 * M' + 7)) =
            (32 * M0 * M0) * ((4 * M' + 3) * (8 * M' + 7) * (8 * M' + 7)) := by
          rw [← Nat.add_one_mul, Nat.sub_add_cancel h32M2_ge1]
        have hdiff : (32 * M0 * M0) * ((4 * M' + 3) * (8 * M' + 7) * (8 * M' + 7)) =
            (32 * M0 * M0) * ((4 * M' + 4) * (8 * M' + 6) * (8 * M' + 6)) + (32 * M0 * M0) * (4 * M' + 3) := by
          dsimp only [M0]; grind
        have hcmp : (32 * M0 * M0) * (4 * M' + 3) ≤ (4 * M' + 3) * (8 * M' + 7) * (8 * M' + 7) := by
          have h1 : 32 * M0 * M0 ≤ (8 * M' + 7) * (8 * M' + 7) := by dsimp only [M0]; grind
          have h2 := Nat.mul_le_mul_left (4 * M' + 3) h1
          grind
        omega
      have hR := ofNat_le_iff.mpr hnat
      have h32sub : ofNat (32 * M0 * M0 - 1) = ofNat (32 * M0 * M0) - 1 := by
        have hadd := ofNat_add (32 * M0 * M0 - 1) 1
        rw [Nat.sub_add_cancel h32M2_ge1, ofNat_one] at hadd; grind
      rw [ofNat_mul (32 * M0 * M0 - 1), ofNat_mul (32 * M0 * M0), h32sub] at hR
      have hm := mul_le_mul_of_nonneg_right hR (le_of_lt (mul_pos (inv_pos h32_pos) (inv_pos hD_pos)))
      have hc1 := mul_inv_cancel (ne_of_lt h32_pos).symm
      have hc2 := mul_inv_cancel (ne_of_lt hD_pos).symm
      simp only [div_eq_mul_inv] at hm ⊢
      grind
    have hp0 : 0 ≤ 1 / ofNat (32 * M0 * M0) := div_nonneg (by grind) (le_of_lt h32_pos)
    have hp1 : 1 / ofNat (32 * M0 * M0) ≤ 1 := by
      have h1 : (1 : EReal) ≤ ofNat (32 * M0 * M0) := by
        rw [← ofNat_one]; exact ofNat_le_iff.mpr h32M2_ge1
      have hm := mul_le_mul_of_nonneg_right h1 (le_of_lt (inv_pos h32_pos))
      rwa [EReal.one_mul, mul_inv_cancel (ne_of_lt h32_pos).symm, ← EReal.one_mul (inv _), ← div_eq_mul_inv] at hm
    have hBM_ge : 1 - 1 / ofNat (32 * M0) ≤ B ^ M0 := by
      have hbern := bernoulli_sub_bi hp0 hp1 M0
      have h1sub_nn : 0 ≤ 1 - 1 / ofNat (32 * M0 * M0) := by grind
      have hpow := pow_le_pow_bi h1sub_nn hB_ge M0
      have hsimp : ofNat M0 * (1 / ofNat (32 * M0 * M0)) = 1 / ofNat (32 * M0) := by
        have hsplit : ofNat (32 * M0 * M0) = ofNat (32 * M0) * ofNat M0 := ofNat_mul (32 * M0) M0
        have hM_ne : ofNat M0 ≠ 0 := (ne_of_lt (ofNat_pos (by dsimp only [M0]; omega))).symm
        have hcM := mul_inv_cancel hM_ne
        rw [hsplit]; simp only [div_eq_mul_inv, inv_mul_rev]; grind
      rw [hsimp] at hbern
      exact le_trans hbern hpow
    have hR_gt1 : 1 < w * B ^ M0 := by
      have h1 : (1 - 1 / ofNat (32 * M0)) * w ≤ w * B ^ M0 := by
        rw [EReal.mul_comm (1 - 1 / ofNat (32 * M0)) w]
        exact mul_le_mul_of_nonneg_left hBM_ge (le_of_lt hw_pos)
      have h2 : 1 < (1 - 1 / ofNat (32 * M0)) * w := by
        dsimp only [w]
        have hnat : 32 * M0 * (8 * M' + 6) < (32 * M0 - 1) * (8 * M' + 7) := by
          have h32ge : 1 ≤ 32 * M0 := by dsimp only [M0]; omega
          have h1' : (32 * M0 - 1) * (8 * M' + 7) + (8 * M' + 7) = 32 * M0 * (8 * M' + 7) := by
            rw [← Nat.add_one_mul, Nat.sub_add_cancel h32ge]
          have h2' : 32 * M0 * (8 * M' + 7) = 32 * M0 * (8 * M' + 6) + 32 * M0 := by grind
          dsimp only [M0] at h1' h2' ⊢; omega
        have hR := ofNat_lt_iff.mpr hnat
        have h32sub : ofNat (32 * M0 - 1) = ofNat (32 * M0) - 1 := by
          have hadd := ofNat_add (32 * M0 - 1) 1
          rw [Nat.sub_add_cancel (by dsimp only [M0]; omega : 1 ≤ 32 * M0), ofNat_one] at hadd; grind
        rw [ofNat_mul (32 * M0), ofNat_mul (32 * M0 - 1), h32sub] at hR
        have hm := mul_lt_mul_of_pos_right hR (mul_pos (inv_pos h32M_pos) (inv_pos h8M2_pos))
        have hc1 := mul_inv_cancel (ne_of_lt h32M_pos).symm
        have hc2 := mul_inv_cancel (ne_of_lt h8M2_pos).symm
        simp only [div_eq_mul_inv] at hm ⊢
        grind
      exact lt_of_lt_of_le h2 h1
    let Lval := (ofNat (4 * M' + 3) / ofNat (4 * M' + 4)) ^ M0 * w ^ (2 * M' + 1)
    have hL_pos : 0 < Lval :=
      mul_pos (pow_pos_bi (div_pos (ofNat_pos (by omega)) (ofNat_pos (by omega))) M0)
              (pow_pos_bi hw_pos (2 * M' + 1))
    have hLR : Lval * (w * B ^ M0) = 1 := by
      dsimp only [Lval, B]
      rw [mul_pow_bi t (v * v) M0, mul_pow_bi v v M0, ← pow_add_bi v M0 M0]
      have h2M0 : M0 + M0 = 2 * M' + 2 := by dsimp only [M0]; omega
      rw [h2M0]
      have hw_pow : w ^ (2 * M' + 1) * w = w ^ (2 * M' + 2) := rfl
      have hre : ((ofNat (4 * M' + 3) / ofNat (4 * M' + 4)) ^ M0 * w ^ (2 * M' + 1)) *
          (w * (t ^ M0 * v ^ (2 * M' + 2))) =
          ((ofNat (4 * M' + 3) / ofNat (4 * M' + 4)) ^ M0 * t ^ M0) *
          ((w ^ (2 * M' + 1) * w) * v ^ (2 * M' + 2)) := by grind
      rw [hre, hw_pow, ← mul_pow_bi, ← mul_pow_bi]
      have hc1 : (ofNat (4 * M' + 3) / ofNat (4 * M' + 4)) * t = 1 := by
        dsimp only [t]; rw [h4M1_eq, h4M_eq]
        have c1 := mul_inv_cancel (ne_of_lt (ofNat_pos (n := 4 * M' + 3) (by omega))).symm
        have c2 := mul_inv_cancel (ne_of_lt (ofNat_pos (n := 4 * M' + 4) (by omega))).symm
        simp only [div_eq_mul_inv]; grind
      have hc2 : w * v = 1 := by
        dsimp only [w, v]
        have c1 := mul_inv_cancel (ne_of_lt h8M1_pos).symm
        have c2 := mul_inv_cancel (ne_of_lt h8M2_pos).symm
        simp only [div_eq_mul_inv]; grind
      rw [hc1, hc2, one_pow_bi, one_pow_bi, EReal.mul_one]
    have hm := mul_lt_mul_of_pos_left hR_gt1 hL_pos
    rw [EReal.mul_one, hLR] at hm
    exact hm

/-- Elementary cubic-times-exponential bound: for EVERY `0 < β < 1`,
    there exists `C > 0` such that `k^3 * β^k ≤ C` for ALL `k : Nat`! -/
private theorem poly3_mul_pow_le_bi {β : EReal} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ C : EReal, 0 < C ∧ ∀ k : Nat, ofNat k * ofNat k * ofNat k * β ^ k ≤ C := by
  let δ : EReal := (1 - β) / β
  have hδp : 0 < δ := div_pos (by grind) hβ0
  have h1d : 1 + δ = 1 / β := by
    dsimp only [δ]; have hc := mul_inv_cancel (ne_of_lt hβ0).symm
    simp only [div_eq_mul_inv]; grind
  let C : EReal := 8 + 36 / (δ * δ * δ)
  have hδ3p : 0 < δ * δ * δ := mul_pos (mul_pos hδp hδp) hδp
  have hC_pos : 0 < C := by dsimp only [C]; have := div_pos (by grind : (0 : EReal) < 36) hδ3p; grind
  refine ⟨C, hC_pos, fun k => ?_⟩
  by_cases hk3 : k < 3
  · have hk2 : k * k * k ≤ 8 := by
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;> decide
    have hpow_le1 : β ^ k ≤ 1 := by
      have := pow_le_pow_bi (le_of_lt hβ0) (le_of_lt hβ1) k; rwa [one_pow_bi] at this
    have hkR : ofNat k * ofNat k * ofNat k ≤ 8 := by
      have := ofNat_le_iff.mpr hk2; rw [ofNat_mul, ofNat_mul] at this; exact this
    have h1 := le_trans (mul_le_mul_of_nonneg_left hpow_le1 (mul_nonneg (mul_nonneg (ofNat_nonneg k) (ofNat_nonneg k)) (ofNat_nonneg k)))
      (by rw [EReal.mul_one]; exact hkR)
    dsimp only [C]; have := div_pos (by grind : (0 : EReal) < 36) hδ3p; grind
  · -- `3 ≤ k`: `binom_sum_pow δ k` gives `binomNat k 3 * δ^3 ≤ (1 + δ)^k = (1/β)^k`,
    -- and `k^3 ≤ 36 * binomNat k 3`!
    have h6bin : 6 * binomNat k 3 = k * (k - 1) * (k - 2) := by
      have h1 := binomNat_mul_succ (k - 1) 2
      have h2 := binomNat_mul_succ (k - 2) 1
      have h3 := binomNat_mul_succ (k - 3) 0
      rw [show k - 1 + 1 = k by omega] at h1
      rw [show k - 2 + 1 = k - 1 by omega] at h2
      rw [show k - 3 + 1 = k - 2 by omega, binomNat_zero_right] at h3
      have : 6 * binomNat k 3 = 2 * (3 * binomNat k 3) := by omega
      rw [this, h1, show 2 * (k * binomNat (k - 1) 2) = k * (2 * binomNat (k - 1) 2) by grind, h2]
      have hmul : k * ((k - 1) * binomNat (k - 2) 1) = k * (k - 1) * (1 * binomNat (k - 2) 1) := by grind
      rw [hmul, h3, Nat.mul_one]
    have hk3_le : k * k * k ≤ 36 * binomNat k 3 := by
      have ha : k ≤ 2 * (k - 1) := by omega
      have hb : k ≤ 3 * (k - 2) := by omega
      have hc : k * k * k ≤ k * (2 * (k - 1)) * (3 * (k - 2)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left k ha) hb
      have hd : k * (2 * (k - 1)) * (3 * (k - 2)) = 6 * (k * (k - 1) * (k - 2)) := by grind
      omega
    have hterm_le : ofNat (binomNat k 3) * (δ * δ * δ) ≤ (1 / β) ^ k := by
      rw [← h1d, ← binom_sum_pow δ k]
      have hδ3 : δ * δ * δ = δ ^ 3 := by
        change δ * δ * δ = ((1 * δ) * δ) * δ; rw [EReal.one_mul]
      rw [hδ3]
      exact sumRangeR_single_le (fun j _ => mul_nonneg (ofNat_nonneg _) (pow_nonneg_bi (le_of_lt hδp) j)) (by omega : 3 < k + 1)
    have hcan : (1 / β) ^ k * β ^ k = 1 := by
      rw [← mul_pow_bi, div_eq_mul_inv, EReal.one_mul, EReal.mul_comm,
          mul_inv_cancel (ne_of_lt hβ0).symm, one_pow_bi]
    have h1 := mul_le_mul_of_nonneg_right hterm_le (pow_nonneg_bi (le_of_lt hβ0) k)
    rw [hcan] at h1
    have h2 : ofNat (binomNat k 3) * β ^ k ≤ 1 / (δ * δ * δ) := by
      have hm := mul_le_mul_of_nonneg_right h1 (le_of_lt (inv_pos hδ3p))
      have hc := mul_inv_cancel (ne_of_lt hδ3p).symm
      rw [div_eq_mul_inv, EReal.one_mul]; grind
    have hkR : ofNat k * ofNat k * ofNat k ≤ 36 * ofNat (binomNat k 3) := by
      have := ofNat_le_iff.mpr hk3_le; rw [ofNat_mul, ofNat_mul, ofNat_mul] at this; exact this
    have h3 := le_trans (mul_le_mul_of_nonneg_right hkR (pow_nonneg_bi (le_of_lt hβ0) k))
      (by rw [EReal.mul_assoc]; exact mul_le_mul_of_nonneg_left h2 (by grind : (0 : EReal) ≤ 36))
    have h36eq : (36 : EReal) * (1 / (δ * δ * δ)) = 36 / (δ * δ * δ) := by
      simp only [div_eq_mul_inv]; grind
    rw [h36eq] at h3
    dsimp only [C]; grind

/-- **HEADLINE THEOREM 5a — Exponential 1-Step `syrTV` Decay Implies `DyadicTvSummable`
    (`exp_syrTV_implies_dyadicTvSummable`)**:
    Any exponential decay `syrTV (N - 1) N ≤ A * β^N` (`0 < β < 1`) immediately implies
    `PureTvTaoBridge.DyadicTvSummable`! -/
theorem exp_syrTV_implies_dyadicTvSummable
    (h : ∃ A β : EReal, 0 < A ∧ 0 < β ∧ β < 1 ∧ ∀ N : Nat, 1 ≤ N → syrTV (N - 1) N ≤ A * β ^ N) :
    DyadicTvSummable := by
  obtain ⟨A, β, hA_pos, hβ0, hβ1, hbd⟩ := h
  obtain ⟨C3, hC3_pos, hC3⟩ := poly3_mul_pow_le_bi hβ0 hβ1
  apply polylog_tv_implies_dyadicTvSummable
  refine ⟨A * C3, mul_pos hA_pos hC3_pos, fun j hj => ?_⟩
  -- Triangle inequality: `syrTV a (a + k) ≤ ∑_{i < k} syrTV (a + i) (a + i + 1)`!
  have htri : ∀ a k : Nat, syrTV a (a + k) ≤ sumRangeR k (fun i => syrTV (a + i) (a + i + 1)) := by
    intro a k; induction k with
    | zero => rw [Nat.add_zero, syrTV_self, sumRangeR_zero]; exact le_refl 0
    | succ k ih =>
      rw [show a + (k + 1) = (a + k) + 1 by omega, sumRangeR_succ]
      exact le_trans (syrTV_triangle (by omega : a ≤ a + k) (by omega : a + k ≤ a + k + 1))
        (EReal.add_le_add ih (le_refl _))
  have h2j : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [Nat.pow_succ]; omega
  have htv_le : syrTV (2 ^ j) (2 ^ (j + 1)) ≤ ofNat (2 ^ j) * (A * β ^ (2 ^ j)) := by
    rw [h2j]
    refine le_trans (htri (2 ^ j) (2 ^ j)) ?_
    rw [← sumRangeR_const]
    apply sumRangeR_le; intro i _
    have hi := hbd (2 ^ j + i + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hi
    refine le_trans hi ?_
    apply mul_le_mul_of_nonneg_left _ (le_of_lt hA_pos)
    rw [Nat.add_assoc, pow_add_bi β (2 ^ j) (i + 1)]
    have hle1 : β ^ (i + 1) ≤ 1 := by
      have := pow_le_pow_bi (le_of_lt hβ0) (le_of_lt hβ1) (i + 1); rwa [one_pow_bi] at this
    have hm := mul_le_mul_of_nonneg_left hle1 (pow_nonneg_bi (le_of_lt hβ0) (2 ^ j))
    rwa [EReal.mul_one] at hm
  -- `j ≤ 2^j`, so `j * j * 2^j ≤ (2^j)^3`!
  have hj_le_pow : j ≤ 2 ^ j := by
    clear htv_le htri hbd hC3 hj
    induction j with
    | zero => decide
    | succ k ih => rw [Nat.pow_succ]; have := pow2_pos_bi k; omega
  have hprod_le : ofNat (j * j) * ofNat (2 ^ j) ≤ ofNat (2 ^ j) * ofNat (2 ^ j) * ofNat (2 ^ j) := by
    have hnat : j * j * 2 ^ j ≤ 2 ^ j * 2 ^ j * 2 ^ j :=
      Nat.mul_le_mul_right (2 ^ j) (Nat.mul_le_mul hj_le_pow hj_le_pow)
    have hR := ofNat_le_iff.mpr hnat
    rw [ofNat_mul (j * j), ofNat_mul (2 ^ j * 2 ^ j), ofNat_mul (2 ^ j)] at hR; exact hR
  have h1 := mul_le_mul_of_nonneg_left htv_le (ofNat_nonneg (j * j))
  have h2 := mul_le_mul_of_nonneg_right hprod_le (mul_nonneg (le_of_lt hA_pos) (pow_nonneg_bi (le_of_lt hβ0) (2 ^ j)))
  have h3 := mul_le_mul_of_nonneg_left (hC3 (2 ^ j)) (le_of_lt hA_pos)
  grind

private noncomputable def maxR (a b : EReal) : EReal :=
  @ite EReal (a ≤ b) (Classical.propDecidable _) b a

private theorem le_maxR_left (a b : EReal) : a ≤ maxR a b := by
  unfold maxR; split
  · next h => exact h
  · exact le_refl a

private theorem le_maxR_right (a b : EReal) : b ≤ maxR a b := by
  unfold maxR; split
  · exact le_refl b
  · next h =>
    rcases le_total a b with hab | hba
    · exact absurd hab h
    · exact hba

private theorem maxR_lt_of_lt {a b c : EReal} (ha : a < c) (hb : b < c) : maxR a b < c := by
  unfold maxR; split
  · exact hb
  · exact ha

private theorem x_le_avg_sq_bi (x : EReal) : x ≤ ((1 + x) / 2) * ((1 + x) / 2) := by
  have h2p : (0 : EReal) < 2 := ofNat_pos (by decide : 0 < 2)
  have hsq : 0 ≤ (1 - x) * (1 - x) := sq_nonneg (1 - x)
  have h4 : 4 * x ≤ (1 + x) * (1 + x) := by grind
  have hm := mul_le_mul_of_nonneg_right h4 (le_of_lt (mul_pos (inv_pos h2p) (inv_pos h2p)))
  have c2 : (2 : EReal) * inv 2 = 1 := mul_inv_cancel (ne_of_lt h2p).symm
  have hL : 4 * x * (inv 2 * inv 2) = x := by
    have h42 : (4 : EReal) = 2 * 2 := by grind
    rw [h42]; grind
  have hR : (1 + x) * (1 + x) * (inv 2 * inv 2) = ((1 + x) / 2) * ((1 + x) / 2) := by
    simp only [div_eq_mul_inv]; grind
  rwa [hL, hR] at hm

private theorem x_le_avg_bi {x : EReal} (hx : x < 1) : x ≤ (1 + x) / 2 := by
  have h2p : (0 : EReal) < 2 := ofNat_pos (by decide : 0 < 2)
  have h1 : 2 * x ≤ 1 + x := by grind
  have hm := mul_le_mul_of_nonneg_right h1 (le_of_lt (inv_pos h2p))
  have c2 : (2 : EReal) * inv 2 = 1 := mul_inv_cancel (ne_of_lt h2p).symm
  have hL : 2 * x * inv 2 = x := by grind
  rwa [hL, ← div_eq_mul_inv] at hm

/-- **HEADLINE THEOREM 5b — Breaking the Naive `1/3` Parseval Barrier (`pointwise_fourier_past_parseval_implies_exp_syrTV`)**:
    For EVERY rational ratio `p / q > log₃ 2` (i.e., `1 ≤ p, 1 ≤ q, 2 ^ q < 3 ^ p`) and EVERY
    decay rate `0 ≤ γ` satisfying
      `γ ^ p * ofNat (3 ^ (p + q)) < ofNat (4 ^ q)`
    (approaching `(2/3)^(log₂ 3) ≈ 0.52605`, strictly breaking naive Parseval `γ < 1/3 ≈ 0.3333`!),
    uniform pointwise Fourier decay `normSq (syrFourier n ξ) ≤ C * γ ^ n` unconditionally implies
    EXPONENTIAL 1-step total variation decay `syrTV (N - 1) N ≤ A * β ^ N` (`0 < β < 1`)! -/
theorem pointwise_fourier_past_parseval_implies_exp_syrTV
    {p q : Nat} (hp : 1 ≤ p) (hq : 1 ≤ q) (hcap_pq : 2 ^ q < 3 ^ p)
    {γ : EReal} (hγ0 : 0 ≤ γ) (hγ_lt : γ ^ p * ofNat (3 ^ (p + q)) < ofNat (4 ^ q))
    (hF : ∃ C : EReal, 0 < C ∧ ∀ n : Nat, 1 ≤ n → ∀ ξ : Nat, ξ % 3 ≠ 0 →
      normSq (syrFourier n ξ) ≤ C * γ ^ n) :
    ∃ A β : EReal, 0 < A ∧ 0 < β ∧ β < 1 ∧ ∀ N : Nat, 1 ≤ N → syrTV (N - 1) N ≤ A * β ^ N := by
  obtain ⟨C, hC_pos, hC_bd⟩ := hF
  -- Step 1: `γ < 1` (since `4^q < 3^(p + q)`!)
  have h4q_lt : 4 ^ q < 3 ^ (p + q) := by
    have h4 : 4 ^ q = 2 ^ q * 2 ^ q := by rw [← Nat.mul_pow]
    have h3 : 3 ^ (p + q) = 3 ^ p * 3 ^ q := Nat.pow_add 3 p q
    have h2le3 : 2 ^ q ≤ 3 ^ q := pow2_le_pow3_bi q
    have h2pos : 0 < 2 ^ q := pow2_pos_bi q
    rw [h4, h3]
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hcap_pq h2pos) (Nat.mul_le_mul_left (3 ^ p) h2le3)
  have hγ_lt1 : γ < 1 := Classical.byContradiction fun hge => by
    have h1le : 1 ≤ γ := by grind
    have hpow1 : 1 ≤ γ ^ p := by
      have := pow_le_pow_bi (le_of_lt zero_lt_one) h1le p; rwa [one_pow_bi] at this
    have h3pos : (0 : EReal) < ofNat (3 ^ (p + q)) := ofNat_pos (pow3_pos_bi _)
    have h1 := mul_le_mul_of_nonneg_right hpow1 (le_of_lt h3pos)
    rw [EReal.one_mul] at h1
    have h4R : ofNat (4 ^ q) < ofNat (3 ^ (p + q)) := ofNat_lt_iff.mpr h4q_lt
    grind
  -- Step 2: Choose scaling integer `K ≥ 2^q` with `ρ ^ K ≤ 1 / 4`, where `ρ = γ^p * 3^(p+q) / 4^q < 1`!
  have h4q_pos : (0 : EReal) < ofNat (4 ^ q) := ofNat_pos (Nat.pow_pos (by decide : 0 < 4))
  let ρ : EReal := γ ^ p * ofNat (3 ^ (p + q)) / ofNat (4 ^ q)
  have hρ0 : 0 ≤ ρ := div_nonneg (mul_nonneg (pow_nonneg_bi hγ0 p) (ofNat_nonneg _)) (le_of_lt h4q_pos)
  have hρ1 : ρ < 1 := by
    dsimp only [ρ]
    have hm := mul_lt_mul_of_pos_right hγ_lt (inv_pos h4q_pos)
    rwa [← div_eq_mul_inv, mul_inv_cancel (ne_of_lt h4q_pos).symm] at hm
  obtain ⟨K0, hK0_ge1, hρK0⟩ := pow_le_of_lt_one_bi hρ0 hρ1 (div_pos zero_lt_one (by grind : (0 : EReal) < 4))
  let K : Nat := max K0 (2 ^ q)
  have hK_ge1 : 1 ≤ K := Nat.le_trans hK0_ge1 (Nat.le_max_left _ _)
  have hK_ge2q : 2 ^ q ≤ K := Nat.le_max_right _ _
  have hρK : ρ ^ K ≤ (1 : EReal) / 4 := by
    have hK_split : K = K0 + (K - K0) := by dsimp only [K]; have := Nat.le_max_left K0 (2 ^ q); omega
    rw [hK_split, pow_add_bi]
    have hle1 : ρ ^ (K - K0) ≤ 1 := by
      have := pow_le_pow_bi hρ0 (le_of_lt hρ1) (K - K0); rwa [one_pow_bi] at this
    have h1 := mul_le_mul_of_nonneg_right hρK0 (pow_nonneg_bi hρ0 (K - K0))
    have h2 := mul_le_mul_of_nonneg_left hle1 (div_nonneg (le_of_lt zero_lt_one) (ofNat_nonneg 4))
    rw [EReal.mul_one] at h2
    exact le_trans h1 h2
  -- Capacity condition: `2 ^ (q * K + 1) ≤ 3 ^ (p * K)`!
  have hcap_K : 2 ^ (q * K + 1) ≤ 3 ^ (p * K) := by
    have h1 : 2 ^ q + 1 ≤ 3 ^ p := by omega
    have h2 : (2 ^ q + 1) ^ K ≤ (3 ^ p) ^ K := Nat.pow_le_pow_left h1 K
    have h3 := nat_pow_succ_ge (2 ^ q) K hK_ge1
    have h4 : 2 ^ q * (2 ^ q) ^ (K - 1) ≤ K * (2 ^ q) ^ (K - 1) := Nat.mul_le_mul_right _ hK_ge2q
    have h5 : 2 ^ q * (2 ^ q) ^ (K - 1) = (2 ^ q) ^ K := by
      have hK1 : K = (K - 1) + 1 := by omega
      conv => rhs; rw [hK1, Nat.pow_succ, Nat.mul_comm]
    have h6 : 2 ^ (q * K + 1) = (2 ^ q) ^ K + (2 ^ q) ^ K := by
      rw [Nat.pow_succ, Nat.pow_mul]; omega
    have h7 : 3 ^ (p * K) = (3 ^ p) ^ K := Nat.pow_mul 3 p K
    rw [h6, h7]; omega
  -- Step 3: Set `M = q * K ≥ 1`, `S = (p + q) * K ≥ 2`, rational tilts `t_up, t_lo`!
  let M : Nat := q * K
  let S : Nat := (p + q) * K
  have hM_ge1 : 1 ≤ M := Nat.mul_pos hq hK_ge1
  have hS_ge2 : 2 ≤ S := by
    dsimp only [S]
    have h1 : 2 ≤ p + q := by omega
    have h2 := Nat.mul_le_mul h1 hK_ge1; omega
  let t_up : EReal := ofNat (4 * M) / ofNat (4 * M + 1)
  let t_lo : EReal := ofNat (4 * M) / ofNat (4 * M - 1)
  obtain ⟨ht_up0, ht_up1, hα_up_lt1⟩ := chernoff_upper_base_lt_one M hM_ge1
  obtain ⟨ht_lo1, hα_lo_lt1⟩ := chernoff_lower_base_lt_one M hM_ge1
  let α_up : EReal := (1 / t_up) ^ M * ((1 + t_up) / 2) ^ (2 * M + 1)
  let α_lo : EReal := (1 / t_lo) ^ M * ((1 + t_lo) / 2) ^ (2 * M - 1)
  have hα_up_pos : 0 < α_up := mul_pos (pow_pos_bi (div_pos zero_lt_one ht_up0) M)
    (pow_pos_bi (div_pos (lt_trans zero_lt_one (EReal.add_lt_add_left ht_up0 1 |> fun h => by rwa [EReal.add_zero] at h))
      (ofNat_pos (by decide : 0 < 2))) (2 * M + 1))
  have hα_lo_pos : 0 < α_lo := mul_pos (pow_pos_bi (div_pos zero_lt_one (lt_of_lt_of_le zero_lt_one ht_lo1)) M)
    (pow_pos_bi (div_pos (lt_trans zero_lt_one (EReal.add_lt_add_left (lt_of_lt_of_le zero_lt_one ht_lo1) 1 |> fun h => by rwa [EReal.add_zero] at h))
      (ofNat_pos (by decide : 0 < 2))) (2 * M - 1))
  have h2pos_c : (0 : EReal) < 2 := ofNat_pos (by decide : 0 < 2)
  have h3pos_c : (0 : EReal) < 3 := ofNat_pos (by decide : 0 < 3)
  have h4pos_c : (0 : EReal) < 4 := ofNat_pos (by decide : 0 < 4)
  have h2nn_c : (0 : EReal) ≤ 2 := le_of_lt h2pos_c
  have h3nn_c : (0 : EReal) ≤ 3 := le_of_lt h3pos_c
  have h4nn_c : (0 : EReal) ≤ 4 := le_of_lt h4pos_c
  -- Step 4: Bound `(2 * r + 1) * (1 / 2)^r ≤ 3 * C_lin * (3 / 4)^r` via `poly3_mul_pow_le_bi` at `2 / 3`!
  obtain ⟨C_lin, hClin_pos, hClin_bd⟩ := poly3_mul_pow_le_bi (β := (2 : EReal) / 3)
    (div_pos h2pos_c h3pos_c) (by
      have h23 : (2 : EReal) < 3 := ofNat_lt_iff.mpr (by decide : 2 < 3)
      have hm := mul_lt_mul_of_pos_right h23 (inv_pos h3pos_c)
      rwa [← div_eq_mul_inv, mul_inv_cancel (ne_of_lt h3pos_c).symm] at hm)
  have hlin_bd : ∀ r : Nat, 1 ≤ r → ofNat (2 * r + 1) * ((1 : EReal) / 2) ^ r ≤
      3 * C_lin * ((3 : EReal) / 4) ^ r := by
    intro r hr
    have h2r1 : ofNat (2 * r + 1) ≤ 3 * (ofNat r * ofNat r * ofNat r) := by
      have hnat : 2 * r + 1 ≤ 3 * (r * r * r) := by
        have hr1 : r ≤ r * r := by simpa [Nat.mul_one] using Nat.mul_le_mul_left r hr
        have hr2 : r ≤ r * r * r := Nat.le_trans hr1 (by simpa [Nat.mul_one] using Nat.mul_le_mul_left (r * r) hr)
        omega
      have hR := ofNat_le_iff.mpr hnat
      rw [ofNat_mul 3, ofNat_mul, ofNat_mul] at hR; exact hR
    have hhalf_eq : ((1 : EReal) / 2) = ((2 : EReal) / 3) * ((3 : EReal) / 4) := by
      clear hC_bd hClin_bd
      have c2 := mul_inv_cancel (x := (2 : EReal)) (by grind)
      have c3 := mul_inv_cancel (x := (3 : EReal)) (by grind)
      have c4 := mul_inv_cancel (x := (4 : EReal)) (by grind)
      have h42 : (4 : EReal) = 2 * 2 := by grind
      simp only [div_eq_mul_inv, h42, inv_mul_rev]; grind
    rw [hhalf_eq, mul_pow_bi]
    have h34_nn : (0 : EReal) ≤ ((3 : EReal) / 4) ^ r := pow_nonneg_bi (div_nonneg h3nn_c h4nn_c) r
    have h23_nn : (0 : EReal) ≤ ((2 : EReal) / 3) ^ r := pow_nonneg_bi (div_nonneg h2nn_c h3nn_c) r
    have h1 := mul_le_mul_of_nonneg_right h2r1 (mul_nonneg h23_nn h34_nn)
    have h2 := mul_le_mul_of_nonneg_left (hClin_bd r) h3nn_c
    have h3 := mul_le_mul_of_nonneg_right h2 h34_nn
    clear hC_bd hClin_bd; grind
  -- Step 5: Pick common base `β_sq < 1`, zero-sqrt `β_r = (1 + β_sq)/2 < 1`, and `S`-th root `β = 1 - (1 - β_r)/S`!
  let β_sq : EReal := maxR ((3 : EReal) / 4) (maxR α_up α_lo)
  have hβsq_pos : 0 < β_sq := lt_of_lt_of_le (div_pos h3pos_c h4pos_c) (le_maxR_left _ _)
  have hβsq_lt1 : β_sq < 1 := by
    have h34 : ((3 : EReal) / 4) < 1 := by
      have hlt : (3 : EReal) < 4 := ofNat_lt_iff.mpr (by decide : 3 < 4)
      have hm := mul_lt_mul_of_pos_right hlt (inv_pos h4pos_c)
      rwa [← div_eq_mul_inv, mul_inv_cancel (ne_of_lt h4pos_c).symm] at hm
    exact maxR_lt_of_lt h34 (maxR_lt_of_lt hα_up_lt1 hα_lo_lt1)
  let β_r : EReal := (1 + β_sq) / 2
  have hβr_pos : 0 < β_r := div_pos (lt_trans zero_lt_one (EReal.add_lt_add_left hβsq_pos 1 |> fun h => by rwa [EReal.add_zero] at h)) h2pos_c
  have hβr_lt1 : β_r < 1 := by
    have h1 : 1 + β_sq < 2 := by
      have h := EReal.add_lt_add_left hβsq_lt1 1
      have h2 : (1 : EReal) + 1 = 2 := by rw [← ofNat_one, ← ofNat_add]; rfl
      rwa [h2] at h
    have hm := mul_lt_mul_of_pos_right h1 (inv_pos h2pos_c)
    rwa [← div_eq_mul_inv, mul_inv_cancel (ne_of_lt h2pos_c).symm] at hm
  have hβsq_le_sq : β_sq ≤ β_r * β_r := x_le_avg_sq_bi β_sq
  have hβsq_le_βr : β_sq ≤ β_r := x_le_avg_bi hβsq_lt1
  have hS_pos : (0 : EReal) < ofNat S := ofNat_pos (by omega)
  let δ_S : EReal := (1 - β_r) / ofNat S
  have h1mβr_pos : 0 < 1 - β_r := by
    have h := EReal.add_lt_add_right hβr_lt1 (-β_r)
    rwa [EReal.add_neg_cancel, ← sub_eq_add_neg] at h
  have hδS_pos : 0 < δ_S := div_pos h1mβr_pos hS_pos
  have hδS_lt1 : δ_S < 1 := by
    dsimp only [δ_S]
    have h1 : 1 - β_r < ofNat S := by
      have hS1 : (1 : EReal) ≤ ofNat S := by rw [← ofNat_one]; exact ofNat_le_iff.mpr (by omega)
      have h2 : 1 - β_r < 1 := by
        have h := EReal.add_lt_add_right hβr_pos (1 - β_r)
        rw [EReal.zero_add, sub_eq_add_neg, EReal.add_comm 1 (-β_r), ← EReal.add_assoc, EReal.add_neg_cancel, EReal.zero_add] at h
        rwa [EReal.add_comm, ← sub_eq_add_neg] at h
      exact lt_of_lt_of_le h2 hS1
    have hm := mul_lt_mul_of_pos_right h1 (inv_pos hS_pos)
    rwa [← div_eq_mul_inv, mul_inv_cancel (ne_of_lt hS_pos).symm] at hm
  let β : EReal := 1 - δ_S
  have hβ_pos : 0 < β := by
    dsimp only [β]
    have h := EReal.add_lt_add_right hδS_lt1 (-δ_S)
    rwa [EReal.add_neg_cancel, ← sub_eq_add_neg] at h
  have hβ_lt1 : β < 1 := by
    dsimp only [β]
    have h := EReal.add_lt_add_right hδS_pos (1 - δ_S)
    rw [EReal.zero_add, sub_eq_add_neg, EReal.add_comm 1 (-δ_S), ← EReal.add_assoc, EReal.add_neg_cancel, EReal.zero_add] at h
    rwa [EReal.add_comm, ← sub_eq_add_neg] at h
  have hβr_le_βS : β_r ≤ β ^ S := by
    have hbern := bernoulli_sub_bi (le_of_lt hδS_pos) (le_of_lt hδS_lt1) S
    have hcan : ofNat S * δ_S = 1 - β_r := by
      dsimp only [δ_S]; rw [div_eq_mul_inv, EReal.mul_comm (1 - β_r), ← EReal.mul_assoc,
        mul_inv_cancel (ne_of_lt hS_pos).symm, EReal.one_mul]
    rw [hcan] at hbern
    have hsimp : 1 - (1 - β_r) = β_r := by
      clear hC_bd hClin_bd hlin_bd; grind
    rwa [hsimp] at hbern
  -- Step 6: Assemble constant `A` and prove `syrTV (N - 1) N ≤ A * β ^ N` for EVERY `N ≥ 1`!
  let CG : EReal := C * ofNat (3 ^ S) * (3 * C_lin) + 1
  have hCG_pos : 0 < CG := by
    have hnn := mul_nonneg (mul_nonneg (le_of_lt hC_pos) (ofNat_nonneg (3 ^ S))) (mul_nonneg (ofNat_nonneg 3) (le_of_lt hClin_pos))
    have h := EReal.add_le_add hnn (le_refl (1 : EReal))
    rw [EReal.zero_add] at h
    exact lt_of_lt_of_le zero_lt_one h
  let A_r : EReal := CG + 2 * (1 / t_up + 1)
  have hAr_pos : 0 < A_r := by
    have h2nn : (0 : EReal) ≤ 2 * (1 / t_up + 1) :=
      mul_nonneg (ofNat_nonneg 2) (le_of_lt (lt_trans zero_lt_one (EReal.add_lt_add_right (div_pos zero_lt_one ht_up0) 1 |> fun h => by rwa [EReal.zero_add] at h)))
    have h := EReal.add_le_add (le_refl CG) h2nn
    rw [EReal.add_zero] at h
    exact lt_of_lt_of_le hCG_pos h
  have hβS_pos : 0 < β ^ S := pow_pos_bi hβ_pos S
  let A : EReal := (A_r + 2) / β ^ S
  have hAr2_pos : 0 < A_r + 2 := by
    have h := EReal.add_le_add (le_refl A_r) (ofNat_nonneg 2)
    rw [EReal.add_zero] at h
    exact lt_of_lt_of_le hAr_pos h
  have hA_pos : 0 < A := div_pos hAr2_pos hβS_pos
  refine ⟨A, β, hA_pos, hβ_pos, hβ_lt1, fun N hN => ?_⟩
  by_cases hNS : N < S
  · -- Small `N < S`: `syrTV (N - 1) N ≤ 2 ≤ A * β ^ N`!
    have htv2 : syrTV (N - 1) N ≤ 2 := by
      have hN1 : N - 1 + 1 = N := by omega
      have heq := shellL1_syrProb_eq_syrTV (N - 1)
      rw [hN1] at heq
      rw [← heq]
      have hle := shellL1_le_two_sum (N - 1) (f := syrProb N) (fun x _ => syrProb_nonneg N x)
      rw [hN1, syrProb_sum_one N, EReal.mul_one] at hle
      exact hle
    refine le_trans htv2 ?_
    have hβSN : β ^ S ≤ β ^ N := by
      have hsp : S = N + (S - N) := by omega
      rw [hsp, pow_add_bi]
      have hle1 : β ^ (S - N) ≤ 1 := by
        have := pow_le_pow_bi (le_of_lt hβ_pos) (le_of_lt hβ_lt1) (S - N); rwa [one_pow_bi] at this
      have hm := mul_le_mul_of_nonneg_left hle1 (pow_nonneg_bi (le_of_lt hβ_pos) N)
      rwa [EReal.mul_one] at hm
    have h1 : 1 ≤ β ^ N / β ^ S := by
      have hm := mul_le_mul_of_nonneg_right hβSN (le_of_lt (inv_pos hβS_pos))
      rwa [mul_inv_cancel (ne_of_lt hβS_pos).symm, ← div_eq_mul_inv] at hm
    have h2 : (2 : EReal) ≤ A_r + 2 := by
      have h := EReal.add_le_add (le_of_lt hAr_pos) (le_refl (2 : EReal))
      rwa [EReal.zero_add] at h
    have h3 := le_trans (by rw [EReal.mul_one]; exact h2)
      (mul_le_mul_of_nonneg_left h1 (le_of_lt hAr2_pos))
    dsimp only [A]; rw [div_eq_mul_inv] at h3; rw [div_eq_mul_inv]
    rw [EReal.mul_assoc, EReal.mul_comm (inv (β ^ S)) (β ^ N), ← EReal.mul_assoc]
    rwa [← EReal.mul_assoc] at h3
  · -- Large `N ≥ S`: apply `blockInjectivity_tv_master` with `s = 1`, `d = M * r`, `n0 = N - d`!
    let r : Nat := N / S
    have hr_ge1 : 1 ≤ r := Nat.div_pos (by omega) (by omega)
    let d : Nat := M * r
    let n0 : Nat := N - d
    have hSr_le_N : S * r ≤ N := Nat.mul_div_le N S
    have hN_lt_Sr1 : N < S * (r + 1) := by
      have hdm : S * r + N % S = N := Nat.div_add_mod N S
      have hml : N % S < S := Nat.mod_lt N (by omega)
      rw [Nat.mul_add, Nat.mul_one]; omega
    have hpKr_le_n0 : p * K * r ≤ n0 := by
      have hS_split : S * r = p * K * r + M * r := by
        dsimp only [S, M]; rw [Nat.add_mul, Nat.add_mul]
      omega
    have hn0_ge1 : 1 ≤ n0 := by
      have := Nat.mul_pos (Nat.mul_pos hp hK_ge1) hr_ge1; omega
    have hd_ge1 : 1 ≤ d := Nat.mul_pos hM_ge1 hr_ge1
    have hN_eq : n0 + 1 * d = N := by
      have hS_split : S * r = p * K * r + M * r := by
        dsimp only [S, M]; rw [Nat.add_mul, Nat.add_mul]
      dsimp only [n0, d]; omega
    let L : Nat := 2 * d - r
    let U : Nat := 2 * d + r
    have hL_ge_d : d ≤ L := by dsimp only [L, d]; have := Nat.mul_le_mul_right r hM_ge1; omega
    have hLU : L ≤ U := by dsimp only [L, U]; omega
    have hcap_r : 2 ^ (1 * (U - d)) ≤ 3 ^ n0 := by
      have hUd : 1 * (U - d) = (q * K + 1) * r := by
        dsimp only [U, d, M]
        have h1 : 2 * (q * K * r) + r - q * K * r = q * K * r + r := by omega
        rw [Nat.one_mul, h1, Nat.add_mul, Nat.one_mul]
      rw [hUd, Nat.pow_mul]
      calc (2 ^ (q * K + 1)) ^ r ≤ (3 ^ (p * K)) ^ r := Nat.pow_le_pow_left hcap_K r
        _ = 3 ^ (p * K * r) := (Nat.pow_mul 3 (p * K) r).symm
        _ ≤ 3 ^ n0 := Nat.pow_le_pow_right (by decide : 0 < 3) hpKr_le_n0
    have hΦ_nn : 0 ≤ C * γ ^ n0 := mul_nonneg (le_of_lt hC_pos) (pow_nonneg_bi hγ0 n0)
    have hΦ : ∀ η : Nat, η % 3 ≠ 0 → normSq (syrFourier n0 η) ≤ C * γ ^ n0 := hC_bd n0 hn0_ge1
    have hmaster := blockInjectivity_tv_master (n0 := n0) (d := d) (s := 1) (L := L) (U := U)
      hd_ge1 (Nat.le_refl 1) hL_ge_d hLU hcap_r hΦ_nn hΦ ht_up0 ht_up1 ht_lo1
    dsimp only at hmaster
    obtain ⟨hG_nn, hG_sq, htv_m⟩ := hmaster
    rw [hN_eq] at hG_nn hG_sq htv_m
    -- Bound `G ≤ CG * β_r ^ r` without square roots!
    have hG_le : shellL1 (N - 1) (fun x => sumListSeqR (blockShiftSeqs L U 1)
          (fun ds => ((1 : EReal) / 2) ^ (shiftSum ds) * syrBlockMeasure n0 d ds x)) ≤ CG * β_r ^ r := by
      apply sq_le_sq_of_nonneg_bi hG_nn (mul_nonneg (le_of_lt hCG_pos) (pow_nonneg_bi (le_of_lt hβr_pos) r))
      refine le_trans hG_sq ?_
      -- Simplify `γ^n0 * 3^N * (2r + 1) * (1/2)^L`!
      have hγ_n0 : γ ^ n0 ≤ γ ^ (p * K * r) := by
        have hsp : n0 = p * K * r + (n0 - p * K * r) := by omega
        rw [hsp, pow_add_bi]
        have hle1 : γ ^ (n0 - p * K * r) ≤ 1 := by
          have := pow_le_pow_bi hγ0 (le_of_lt hγ_lt1) (n0 - p * K * r); rwa [one_pow_bi] at this
        have hm := mul_le_mul_of_nonneg_left hle1 (pow_nonneg_bi hγ0 (p * K * r))
        rwa [EReal.mul_one] at hm
      have h3N_le : ofNat (3 ^ N) ≤ ofNat (3 ^ S) * ofNat (3 ^ (S * r)) := by
        rw [← ofNat_mul, ← Nat.pow_add]
        exact ofNat_le_iff.mpr (Nat.pow_le_pow_right (by decide : 0 < 3) (by
          have : S + S * r = S * (r + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
          omega))
      have hUL : (U - L + 1) ^ 1 = 2 * r + 1 := by
        rw [Nat.pow_one]; dsimp only [U, L, d]
        have := Nat.mul_le_mul_right r hM_ge1; omega
      have h1L : 1 * L = (2 * M - 1) * r := by
        rw [Nat.one_mul]; dsimp only [L, d]
        have hsub : (2 * M - 1) * r = 2 * M * r - r := by
          rw [Nat.mul_sub_right_distrib, Nat.one_mul]
        have hmul : 2 * (M * r) = 2 * M * r := (Nat.mul_assoc 2 M r).symm
        omega
      rw [hUL, h1L]
      -- Compute `γ^(pKr) * 3^(Sr) * (1/2)^((2M - 1) r) = (2 * ρ^K)^r ≤ (1/2)^r`!
      have hbase_r : γ ^ (p * K * r) * ofNat (3 ^ (S * r)) * ((1 : EReal) / 2) ^ ((2 * M - 1) * r) ≤
          ((1 : EReal) / 2) ^ r := by
        have hsplit_pow : γ ^ (p * K * r) * ofNat (3 ^ (S * r)) * ((1 : EReal) / 2) ^ ((2 * M - 1) * r) =
            (2 * ρ ^ K) ^ r := by
          rw [pow_mul_bi γ (p * K) r, ofNat_pow_bi 3 (S * r), pow_mul_bi (ofNat 3) S r,
              pow_mul_bi ((1 : EReal) / 2) (2 * M - 1) r, ← mul_pow_bi, ← mul_pow_bi]
          congr 1
          dsimp only [ρ, S, M]
          rw [pow_mul_bi γ p K, ← ofNat_pow_bi 3 ((p + q) * K), Nat.pow_mul 3 (p + q) K,
              ofNat_pow_bi (3 ^ (p + q)) K, div_pow_bi (ne_of_lt h4q_pos).symm K, mul_pow_bi]
          -- Show `((1/2)^(2*q*K - 1)) = 2 / (ofNat (4^q))^K`!
          have h2M_eq : ((1 : EReal) / 2) ^ (2 * (q * K) - 1) = 2 / (ofNat (4 ^ q)) ^ K := by
            have h4K : (ofNat (4 ^ q)) ^ K = (2 : EReal) ^ (2 * (q * K)) := by
              rw [← ofNat_pow_bi (4 ^ q) K, ← Nat.pow_mul, show 4 = 2 ^ 2 by decide,
                  ← Nat.pow_mul, ofNat_pow_bi 2]
              rfl
            have h2M1 : 2 * (q * K) = (2 * (q * K) - 1) + 1 := by
              have := Nat.mul_pos hq hK_ge1; omega
            rw [h4K, h2M1, pow_add_bi (2 : EReal) (2 * (q * K) - 1) 1]
            change ((1 : EReal) / 2) ^ (2 * (q * K) - 1) = 2 / ((2 : EReal) ^ (2 * (q * K) - 1) * (1 * 2))
            rw [EReal.one_mul, div_pow_bi (ne_of_lt h2pos_c).symm, one_pow_bi]
            have h2can : (2 : EReal) * inv 2 = 1 := mul_inv_cancel (ne_of_lt h2pos_c).symm
            rw [div_eq_mul_inv, div_eq_mul_inv, EReal.one_mul, inv_mul_rev, EReal.mul_comm (inv 2),
                ← EReal.mul_assoc, EReal.mul_comm (2 : EReal), EReal.mul_assoc, h2can, EReal.mul_one]
          rw [h2M_eq]
          clear hC_bd hClin_bd hlin_bd hΦ
          simp only [div_eq_mul_inv]; grind
        rw [hsplit_pow]
        have h2ρK_le : 2 * ρ ^ K ≤ (1 : EReal) / 2 := by
          have h1 := mul_le_mul_of_nonneg_left hρK h2nn_c
          have h24 : (2 : EReal) * ((1 : EReal) / 4) = (1 : EReal) / 2 := by
            clear hC_bd hClin_bd hlin_bd hΦ
            have c2 := mul_inv_cancel (x := (2 : EReal)) (by grind)
            have h42 : (4 : EReal) = 2 * 2 := by grind
            simp only [div_eq_mul_inv, h42, inv_mul_rev]; grind
          rwa [h24] at h1
        exact pow_le_pow_bi (mul_nonneg h2nn_c (pow_nonneg_bi hρ0 K)) h2ρK_le r
      -- Combine `hγ_n0`, `h3N_le`, `hbase_r`, and `hlin_bd`!
      have hstep1 : C * γ ^ n0 * ofNat (3 ^ N) * ofNat (2 * r + 1) * ((1 : EReal) / 2) ^ ((2 * M - 1) * r) ≤
          C * ofNat (3 ^ S) * (ofNat (2 * r + 1) * ((1 : EReal) / 2) ^ r) := by
        have ha : C * γ ^ n0 ≤ C * γ ^ (p * K * r) := mul_le_mul_of_nonneg_left hγ_n0 (le_of_lt hC_pos)
        have hb := mul_le_mul_of_nonneg_right ha (ofNat_nonneg (3 ^ N))
        have hc := mul_le_mul_of_nonneg_left h3N_le (mul_nonneg (le_of_lt hC_pos) (pow_nonneg_bi hγ0 (p * K * r)))
        have hd' := le_trans hb hc
        have he := mul_le_mul_of_nonneg_right hd'
          (mul_nonneg (ofNat_nonneg (2 * r + 1)) (pow_nonneg_bi (div_nonneg (le_of_lt zero_lt_one) h2nn_c) ((2 * M - 1) * r)))
        have hf := mul_le_mul_of_nonneg_left hbase_r
          (mul_nonneg (mul_nonneg (le_of_lt hC_pos) (ofNat_nonneg (3 ^ S))) (ofNat_nonneg (2 * r + 1)))
        clear hC_bd hClin_bd hlin_bd hΦ; grind
      have hstep2 : C * ofNat (3 ^ S) * (ofNat (2 * r + 1) * ((1 : EReal) / 2) ^ r) ≤
          (C * ofNat (3 ^ S) * (3 * C_lin)) * ((3 : EReal) / 4) ^ r := by
        have h := mul_le_mul_of_nonneg_left (hlin_bd r hr_ge1) (mul_nonneg (le_of_lt hC_pos) (ofNat_nonneg (3 ^ S)))
        clear hC_bd hClin_bd hlin_bd hΦ; grind
      have h34_le : ((3 : EReal) / 4) ^ r ≤ β_r ^ r * β_r ^ r := by
        rw [← mul_pow_bi]
        exact pow_le_pow_bi (div_nonneg h3nn_c h4nn_c) (le_trans (le_maxR_left _ _) hβsq_le_sq) r
      have hCG_sq : C * ofNat (3 ^ S) * (3 * C_lin) ≤ CG * CG := by
        dsimp only [CG]
        have hx : 0 ≤ C * ofNat (3 ^ S) * (3 * C_lin) :=
          mul_nonneg (mul_nonneg (le_of_lt hC_pos) (ofNat_nonneg (3 ^ S))) (mul_nonneg h3nn_c (le_of_lt hClin_pos))
        have hsq := sq_nonneg (C * ofNat (3 ^ S) * (3 * C_lin))
        clear hC_bd hClin_bd hlin_bd hΦ; grind
      have hfin := le_trans (le_trans hstep1 hstep2)
        (le_trans (mul_le_mul_of_nonneg_right hCG_sq (pow_nonneg_bi (div_nonneg h3nn_c h4nn_c) r))
                  (mul_le_mul_of_nonneg_left h34_le (sq_nonneg CG)))
      clear hC_bd hClin_bd hlin_bd hΦ; grind
    -- Bound upper tail `≤ (1 / t_up) * β_r ^ r` and lower tail `≤ β_r ^ r`!
    have hup_le : (1 / t_up) ^ (d - 1) * ((1 + t_up) / 2) ^ U ≤ (1 / t_up) * β_r ^ r := by
      have hd1 : (1 / t_up) ^ (d - 1) ≤ (1 / t_up) * (1 / t_up) ^ d := by
        have h1t_ge1 : 1 ≤ 1 / t_up := by
          have hm := mul_le_mul_of_nonneg_right ht_up1 (le_of_lt (inv_pos ht_up0))
          rwa [mul_inv_cancel (ne_of_lt ht_up0).symm, ← div_eq_mul_inv] at hm
        have h1 : (1 / t_up) ^ (d - 1) ≤ (1 / t_up) ^ d := by
          have hd_eq : d = (d - 1) + 1 := by omega
          conv => rhs; rw [hd_eq, pow_add_bi]
          have hm := mul_le_mul_of_nonneg_left h1t_ge1 (pow_nonneg_bi (le_of_lt (div_pos zero_lt_one ht_up0)) (d - 1))
          rw [EReal.mul_one] at hm
          change (1 / t_up) ^ (d - 1) ≤ (1 / t_up) ^ (d - 1) * (1 * (1 / t_up))
          rwa [EReal.one_mul]
        have h2 := mul_le_mul_of_nonneg_right h1t_ge1 (pow_nonneg_bi (le_of_lt (div_pos zero_lt_one ht_up0)) d)
        rw [EReal.one_mul] at h2
        exact le_trans h1 h2
      have hU_eq : U = (2 * M + 1) * r := by
        dsimp only [U, d]; rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc 2 M r]
      have hd_eq : d = M * r := rfl
      have hpow : (1 / t_up) ^ d * ((1 + t_up) / 2) ^ U = α_up ^ r := by
        rw [hd_eq, hU_eq, pow_mul_bi (1 / t_up) M r, pow_mul_bi ((1 + t_up) / 2) (2 * M + 1) r, ← mul_pow_bi]
      have hα_le : α_up ^ r ≤ β_r ^ r :=
        pow_le_pow_bi (le_of_lt hα_up_pos) (le_trans (le_trans (le_maxR_left _ _) (le_maxR_right _ _)) hβsq_le_βr) r
      have h1 := mul_le_mul_of_nonneg_right hd1 (pow_nonneg_bi (div_nonneg
        (le_of_lt (lt_trans zero_lt_one (EReal.add_lt_add_left ht_up0 1 |> fun h => by rwa [EReal.add_zero] at h)))
        h2nn_c) U)
      rw [EReal.mul_assoc, hpow] at h1
      exact le_trans h1 (mul_le_mul_of_nonneg_left hα_le (le_of_lt (div_pos zero_lt_one ht_up0)))
    have hlo_le : (1 / t_lo) ^ d * ((1 + t_lo) / 2) ^ (L - 1) ≤ β_r ^ r := by
      have h1pt_ge1 : 1 ≤ (1 + t_lo) / 2 := by
        have h1 : (2 : EReal) ≤ 1 + t_lo := by
          have h := EReal.add_le_add (le_refl (1 : EReal)) ht_lo1
          have h2 : (1 : EReal) + 1 = 2 := by rw [← ofNat_one, ← ofNat_add]; rfl
          rwa [h2] at h
        have hm := mul_le_mul_of_nonneg_right h1 (le_of_lt (inv_pos h2pos_c))
        rwa [mul_inv_cancel (ne_of_lt h2pos_c).symm, ← div_eq_mul_inv] at hm
      have hL_ge1 : 1 ≤ L := by omega
      have hpowL : ((1 + t_lo) / 2) ^ (L - 1) ≤ ((1 + t_lo) / 2) ^ L := by
        have hL1 : L = (L - 1) + 1 := by omega
        conv => rhs; rw [hL1, pow_add_bi]
        have hm := mul_le_mul_of_nonneg_left h1pt_ge1 (pow_nonneg_bi (le_trans (le_of_lt zero_lt_one) h1pt_ge1) (L - 1))
        rw [EReal.mul_one] at hm
        have hpow1 : ((1 + t_lo) / 2) ^ 1 = (1 + t_lo) / 2 := EReal.one_mul _
        rwa [hpow1]
      have hL_eq : L = (2 * M - 1) * r := by
        dsimp only [L, d]; rw [Nat.mul_sub_right_distrib, Nat.one_mul, Nat.mul_assoc 2 M r]
      have hpow : (1 / t_lo) ^ d * ((1 + t_lo) / 2) ^ L = α_lo ^ r := by
        dsimp only [d]; rw [hL_eq, pow_mul_bi (1 / t_lo) M r, pow_mul_bi ((1 + t_lo) / 2) (2 * M - 1) r, ← mul_pow_bi]
      have hα_le : α_lo ^ r ≤ β_r ^ r :=
        pow_le_pow_bi (le_of_lt hα_lo_pos) (le_trans (le_trans (le_maxR_right _ _) (le_maxR_right _ _)) hβsq_le_βr) r
      have h1 := mul_le_mul_of_nonneg_left hpowL (pow_nonneg_bi (div_nonneg (le_of_lt zero_lt_one) (le_of_lt (lt_of_lt_of_le zero_lt_one ht_lo1))) d)
      rw [hpow] at h1
      exact le_trans h1 hα_le
    -- Combine `hG_le`, `hup_le`, `hlo_le` to get `syrTV (N - 1) N ≤ A_r * β_r ^ r ≤ A * β ^ N`!
    have htv_r : syrTV (N - 1) N ≤ A_r * β_r ^ r := by
      rw [ofNat_one, EReal.mul_one] at htv_m
      have hsum := EReal.add_le_add hG_le (mul_le_mul_of_nonneg_left (EReal.add_le_add hup_le hlo_le) h2nn_c)
      have hcomb := le_trans htv_m hsum
      dsimp only [A_r]
      clear hC_bd hClin_bd hlin_bd hΦ; grind
    have hβr_βN : β_r ^ r ≤ (1 / β ^ S) * β ^ N := by
      have h1 : β_r ^ r ≤ β ^ (S * r) := by
        rw [pow_mul_bi]; exact pow_le_pow_bi (le_of_lt hβr_pos) hβr_le_βS r
      have h2 : β ^ (S * (r + 1)) ≤ β ^ N := by
        have hsp : S * (r + 1) = N + (S * (r + 1) - N) := by omega
        rw [hsp, pow_add_bi]
        have hle1 : β ^ (S * (r + 1) - N) ≤ 1 := by
          have := pow_le_pow_bi (le_of_lt hβ_pos) (le_of_lt hβ_lt1) (S * (r + 1) - N); rwa [one_pow_bi] at this
        have hm := mul_le_mul_of_nonneg_left hle1 (pow_nonneg_bi (le_of_lt hβ_pos) N)
        rwa [EReal.mul_one] at hm
      have h3 : β ^ (S * (r + 1)) = β ^ S * β ^ (S * r) := by
        rw [show S * (r + 1) = S + S * r by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm], pow_add_bi]
      rw [h3] at h2
      have h4 := mul_le_mul_of_nonneg_left h2 (le_of_lt (inv_pos hβS_pos))
      have hcan := mul_inv_cancel (ne_of_lt hβS_pos).symm
      rw [← EReal.mul_assoc, EReal.mul_comm (inv (β ^ S)) (β ^ S), hcan, EReal.one_mul] at h4
      rw [div_eq_mul_inv, EReal.one_mul]
      exact le_trans h1 h4
    have hfin := le_trans htv_r (mul_le_mul_of_nonneg_left hβr_βN (le_of_lt hAr_pos))
    have hA_ge : A_r * (1 / β ^ S) ≤ A := by
      dsimp only [A]
      have hAr_le : A_r ≤ A_r + 2 := by
        have h := EReal.add_le_add (le_refl A_r) h2nn_c
        rwa [EReal.add_zero] at h
      have h := mul_le_mul_of_nonneg_right hAr_le (le_of_lt (inv_pos hβS_pos))
      simp only [div_eq_mul_inv, EReal.one_mul]; exact h
    rw [← EReal.mul_assoc] at hfin
    exact le_trans hfin (mul_le_mul_of_nonneg_right hA_ge (pow_nonneg_bi (le_of_lt hβ_pos) N))

/-- **HEADLINE THEOREM 5c — Breaking the Naive `1/3` Parseval Barrier Implies Tao's Full
    Almost-Bounded Collatz Orbits Theorem (`pointwise_fourier_past_parseval_implies_tao_almost_bounded`)**:
    For EVERY `p, q ≥ 1` with `2^q < 3^p` and EVERY `0 ≤ γ` with `γ^p * 3^(p + q) < 4^q`
    (approaching `(2/3)^(log₂ 3) ≈ 0.52605`, strictly breaking naive Parseval `1/3 ≈ 0.3333`!),
    uniform pointwise Fourier decay `normSq (syrFourier n ξ) ≤ C * γ^n` unconditionally implies
    `DyadicTvSummable` and Tao's almost-bounded Collatz orbits theorem for BOTH `T` and `collatz`! -/
theorem pointwise_fourier_past_parseval_implies_tao_almost_bounded
    {p q : Nat} (hp : 1 ≤ p) (hq : 1 ≤ q) (hcap_pq : 2 ^ q < 3 ^ p)
    {γ : EReal} (hγ0 : 0 ≤ γ) (hγ_lt : γ ^ p * ofNat (3 ^ (p + q)) < ofNat (4 ^ q))
    (hF : ∃ C : EReal, 0 < C ∧ ∀ n : Nat, 1 ≤ n → ∀ ξ : Nat, ξ % 3 ≠ 0 →
      normSq (syrFourier n ξ) ≤ C * γ ^ n) :
    DyadicTvSummable ∧
    (∀ f : Nat → Nat, (∀ B, ∃ N0, ∀ n ≥ N0, B ≤ f n) →
      HasLogDensityZero (fun n => ∀ k, f n ≤ iter T k n)) ∧
    (∀ f : Nat → Nat, (∀ B, ∃ N0, ∀ n ≥ N0, B ≤ f n) →
      HasLogDensityZero (fun n => ∀ s, f n ≤ iter collatz s n)) := by
  have htv := exp_syrTV_implies_dyadicTvSummable
    (pointwise_fourier_past_parseval_implies_exp_syrTV hp hq hcap_pq hγ0 hγ_lt hF)
  exact ⟨htv, dyadic_tv_summable_implies_tao_almost_bounded htv,
              dyadic_tv_summable_implies_std_collatz_almost_bounded htv⟩

/-- **Concrete Corollary (`half_pointwise_fourier_implies_tao_almost_bounded`)**:
    Instantiating `p = 2, q = 3` (`2^3 = 8 < 9 = 3^2`, `(1/2)^2 * 3^5 = 243/4 < 64 = 4^3`),
    uniform pointwise decay `normSq (syrFourier n ξ) ≤ C * (1 / 2)^n` — strictly past the naive
    `(1 / 3)^n` Parseval barrier — unconditionally implies `DyadicTvSummable` and Tao's full
    almost-bounded Collatz orbits theorem for BOTH `T` and standard `collatz`! -/
theorem half_pointwise_fourier_implies_tao_almost_bounded
    (hF : ∃ C : EReal, 0 < C ∧ ∀ n : Nat, 1 ≤ n → ∀ ξ : Nat, ξ % 3 ≠ 0 →
      normSq (syrFourier n ξ) ≤ C * ((1 : EReal) / 2) ^ n) :
    DyadicTvSummable ∧
    (∀ f : Nat → Nat, (∀ B, ∃ N0, ∀ n ≥ N0, B ≤ f n) →
      HasLogDensityZero (fun n => ∀ k, f n ≤ iter T k n)) ∧
    (∀ f : Nat → Nat, (∀ B, ∃ N0, ∀ n ≥ N0, B ≤ f n) →
      HasLogDensityZero (fun n => ∀ s, f n ≤ iter collatz s n)) := by
  refine pointwise_fourier_past_parseval_implies_tao_almost_bounded
    (p := 2) (q := 3) (by decide) (by decide) (by decide)
    (div_nonneg (by grind) (by grind)) ?_ hF
  have h2c : (2 : EReal) * inv 2 = 1 := mul_inv_cancel (by grind)
  change ((1 * ((1 : EReal) / 2)) * ((1 : EReal) / 2)) * ofNat 243 < ofNat 64
  have h243 : ofNat 243 = (243 : EReal) := rfl
  have h64 : ofNat 64 = (64 : EReal) := rfl
  rw [h243, h64]
  have hinv2p : (0 : EReal) < inv 2 := inv_pos (by grind : (0 : EReal) < 2)
  have hm := mul_lt_mul_of_pos_right (by grind : (243 : EReal) < 256) (mul_pos hinv2p hinv2p)
  simp only [div_eq_mul_inv] at hm ⊢
  grind

end BlockInjectivityTaoBridge
end CollatzMoonshot
