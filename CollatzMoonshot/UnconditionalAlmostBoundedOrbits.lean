import CollatzMoonshot.AdelicSyracuseMixingAndL32Bridge
import CollatzMoonshot.Basic
import CollatzMoonshot.ElemLog
import CollatzMoonshot.ElemReal
import CollatzMoonshot.ElemTrig
import CollatzMoonshot.FixedShiftSyracuseShell
import CollatzMoonshot.LiftedTiltedSyracuseAndCLTTaoBridge
import CollatzMoonshot.LogDensityTransport
import CollatzMoonshot.PureTvTaoBridge
import CollatzMoonshot.SuperpolySyracuseFourier
import CollatzMoonshot.SyracuseEntropyCore
import CollatzMoonshot.SyracuseFourierDecay

/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

Module: CollatzMoonshot.UnconditionalAlmostBoundedOrbits
Pure core Lean 4 (zero Mathlib, zero sorry, zero native_decide, zero custom axioms,
zero set_option overrides).

**UNCONDITIONAL QUASI-POLYNOMIAL & SUPER-POLYNOMIAL 3-ADIC TOTAL-VARIATION MIXING
OF THE SYRACUSE MEASURE AND UNCONDITIONAL ALMOST-BOUNDED COLLATZ ORBITS THEOREM**

Provides a 100% original, completely elementary, zero-renewal-theory, zero-tilt,
zero-stopping-time, zero-Stirling proof of:
1. **Unconditional Quasi-Polynomial 3-Adic Total-Variation Mixing** (`syrTV_quasipoly_decay_unconditional`):
     `∃ C c > 0, ∀ m ≥ 2, syrTV m (2 * m) ≤ C * exp(-c * (ln m)^2)`.
2. **Unconditional Super-Polynomial 3-Adic Total-Variation Mixing** (`syrTV_superpoly_decay_unconditional`):
     `∀ K : Nat, ∃ C > 0, ∀ m ≥ 1, m^K * syrTV m (2 * m) ≤ C`.
3. **Unconditional Dyadic 3-Adic TV Summability** (`dyadicTvSummable_unconditional : DyadicTvSummable`).
4. **Unconditional Almost-Bounded Collatz Orbits** (both accelerated `T` and standard `collatz`):
   - `collatz_uniform_bounded_orbit_min_tail_unconditional : UniformBoundedOrbitMinTail`
   - `collatz_almost_bounded_unconditional`:
       `∀ f : Nat → Nat, (∀ B, ∃ N0, ∀ n ≥ N0, B ≤ f n) → HasLogDensityZero (fun n => ∀ k, f n ≤ iter T k n)`
   - `std_collatz_almost_bounded_unconditional`:
       `∀ f : Nat → Nat, (∀ B, ∃ N0, ∀ n ≥ N0, B ≤ f n) → HasLogDensityZero (fun n => ∀ s, f n ≤ iter collatz s n)`

## Original Proof Architecture (Height-Truncated 2-Adic Injectivity Pigeonhole)
- **Part 1**: Exact general-`k` composition bijection `liftCount_eq_filter_length`,
  height-truncated fiber count `goodLiftCount k m r L u` (`syrNum l.reverse ≤ L * 2^r`),
  exact fiber partition `sumRangeR_goodLiftCount_add_badCount`, and the 1-line 2-adic
  injectivity pigeonhole bound `goodLiftCount_le_pigeonhole`:
    `goodLiftCount k m r L u ≤ L * 2^r / 3^(m + k) + 1`.
- **Part 2**: Exact 3-line finite-sum height expectation `heightExpSum_le_div_three`:
    `∑_{r = 0}^R 4^(-r) * ∑_{l ∈ revComps m r} syrNum l.reverse ≤ m / 3`
  and finite-band Markov height tail `badCount_band_sum_le`:
    `∑_{r = Rlo + 1}^{Rhi} 2^(-r) * badCount m r L ≤ m / (3 * L)`.
- **Part 3**: Direct unnormalized sub-probability Parseval (requiring ZERO lower bounds on
  binomial coefficients!): for `30 * k ≤ m` and `5 * m / 3 < r`, `3^(m + k) ≤ 2^r` (from `3^31 ≤ 2^50`),
  yielding `∑_ξ |dft (goodWeight k m r L) ξ|^2 ≤ (L + 1) * negBinWeight m r` and the
  closed-form 3-term master inequality `syrTV_le_height_trunc_quasipoly` powered by
  `SuperpolySyracuseFourier.syrFourier_quasipoly_decay_unconditional`.
- **Part 4**: Pure-`Nat` height choice `L = 2 ^ (b * b / 16000000)` (`b = bitLenNat d`),
  step telescoping into `syrTV_quasipoly_decay_unconditional`, completion-of-the-square into
  `syrTV_superpoly_decay_unconditional`, `syrTV_dyadic_inv_sq_unconditional`, and
  `dyadicTvSummable_unconditional`.
- **Part 5**: Direct unconditional closure of `PureTvTaoBridge` giving almost-bounded orbits
  for EVERY unbounded function `f : Nat → Nat` (both accelerated `T` and standard `collatz`).
-/


namespace CollatzMoonshot
namespace UnconditionalAlmostBoundedOrbits

open EReal
open ElemTrig
open ElemTrig.EComplex
open SyracuseEntropy
open SyracuseFourierDecay
open FixedShiftSyracuseShell
open SuperpolySyracuseFourier
open AdelicSyracuseMixing
open LiftedTiltedCLT
open Classical

/-! ### Part 0: Elementary `Nat`, `List`, and `EReal` Helpers -/

private theorem add_pos_uab {x y : EReal} (hx : 0 < x) (hy : 0 < y) : 0 < x + y := by grind

private theorem rpow_half_mul_self_uab {x : EReal} (hx : 0 < x) :
    rpow x ((1 : EReal) / 2) * rpow x ((1 : EReal) / 2) = x := by
  unfold rpow
  rw [← eexp_add, ← EReal.add_mul]
  have h1 : (1 : EReal) / 2 + (1 : EReal) / 2 = 1 := by
    have h2p : (0 : EReal) < 2 := ofNat_pos (by decide : 0 < 2)
    have hc2 := mul_inv_cancel (ne_of_lt h2p).symm
    rw [div_eq_mul_inv]; grind
  rw [h1, EReal.one_mul, eexp_eln hx]

private theorem pow2_pos_uab (n : Nat) : 0 < 2 ^ n := Nat.pow_pos (by decide : 0 < 2)
private theorem pow3_pos_uab (n : Nat) : 0 < 3 ^ n := Nat.pow_pos (by decide : 0 < 3)
private theorem pow4_pos_uab (n : Nat) : 0 < 4 ^ n := Nat.pow_pos (by decide : 0 < 4)

private theorem half_nonneg_uab : (0 : EReal) ≤ (1 : EReal) / 2 :=
  div_nonneg (le_of_lt zero_lt_one) (ofNat_nonneg 2)

private theorem add_nonneg_uab {x y : EReal} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x + y := by grind

private theorem ofNat_pow_uab (a n : Nat) : ofNat (a ^ n) = (ofNat a) ^ n := by
  induction n with
  | zero => rw [Nat.pow_zero, ofNat_one]; rfl
  | succ n ih => rw [Nat.pow_succ, ofNat_mul, ih]; rfl

private theorem pow_nonneg_uab {x : EReal} (hx : 0 ≤ x) (n : Nat) : 0 ≤ x ^ n := by
  induction n with
  | zero => exact le_of_lt zero_lt_one
  | succ n ih => exact mul_nonneg ih hx

private theorem pow_mono_uab {x y : EReal} (hx : 0 ≤ x) (hxy : x ≤ y) (n : Nat) : x ^ n ≤ y ^ n := by
  induction n with
  | zero => exact le_refl 1
  | succ n ih => exact mul_le_mul ih hxy hx (pow_nonneg_uab (le_trans hx hxy) n)

private theorem sq_le_imp_le_uab {x y : EReal} (hy : 0 < y) (h : x * x ≤ y * y) : x ≤ y := by
  apply Classical.byContradiction; intro hnot
  have hlt : y < x := by grind
  have h1 := mul_lt_mul_of_pos_left hlt hy
  have h2 := mul_lt_mul_of_pos_right hlt (lt_trans hy hlt)
  exact lt_irrefl _ (lt_of_le_of_lt h (lt_trans h1 h2))

private theorem sumRangeR_append_uab (a b : Nat) (f : Nat → EReal) :
    sumRangeR (a + b) f = sumRangeR a f + sumRangeR b (fun i => f (a + i)) := by
  induction b with
  | zero => rw [Nat.add_zero, sumRangeR_zero, EReal.add_zero]
  | succ b ih =>
    rw [← Nat.add_assoc, sumRangeR_succ, sumRangeR_succ, ih, EReal.add_assoc]

private theorem eln2_ge_half_uab : (1 : EReal) / 2 ≤ eln 2 := by
  have h2p : (0 : EReal) < 2 := ofNat_pos (by decide : 0 < 2)
  have hinv := eln_le_sub_one (inv_pos h2p)
  have hc2 := mul_inv_cancel (ne_of_lt h2p).symm
  have hadd : eln 2 + eln (inv 2) = 0 := by
    rw [← eln_mul h2p (inv_pos h2p), hc2, eln_one]
  rw [div_eq_mul_inv]; grind

private theorem eln2_le_one_uab : eln (2 : EReal) ≤ 1 := by
  have h2p : (0 : EReal) < 2 := ofNat_pos (by decide : 0 < 2)
  have h := eln_le_sub_one h2p
  grind

private theorem ofNat_pow2_le_eexp_uab (k : Nat) :
    (ofNat (2 ^ k) : EReal) ≤ eexp (ofNat k) := by
  have h2p : (0 : EReal) < 2 := ofNat_pos (by decide : 0 < 2)
  have hpow : (ofNat (2 ^ k) : EReal) = (2 : EReal) ^ k := ofNat_pow_uab 2 k
  have hln : eln (ofNat (2 ^ k)) = ofNat k * eln 2 := by rw [hpow, eln_pow h2p k]
  have hle : eln (ofNat (2 ^ k)) ≤ ofNat k := by
    rw [hln]
    have hm := mul_le_mul_of_nonneg_left eln2_le_one_uab (ofNat_nonneg k)
    rwa [EReal.mul_one] at hm
  have he := eexp_mono hle
  rwa [eexp_eln (ofNat_pos (pow2_pos_uab k))] at he

private theorem eexp_half_le_ofNat_pow2_uab (k : Nat) :
    eexp (ofNat k / ofNat 2) ≤ (ofNat (2 ^ k) : EReal) := by
  have h2p : (0 : EReal) < 2 := ofNat_pos (by decide : 0 < 2)
  have hpow : (ofNat (2 ^ k) : EReal) = (2 : EReal) ^ k := ofNat_pow_uab 2 k
  have hln : eln (ofNat (2 ^ k)) = ofNat k * eln 2 := by rw [hpow, eln_pow h2p k]
  have hle : ofNat k / ofNat 2 ≤ eln (ofNat (2 ^ k)) := by
    rw [hln]
    have hm := mul_le_mul_of_nonneg_left eln2_ge_half_uab (ofNat_nonneg k)
    have h2e : (ofNat 2 : EReal) = 2 := rfl
    rw [h2e]; simp only [div_eq_mul_inv] at hm ⊢; grind
  have he := eexp_mono hle
  rwa [eexp_eln (ofNat_pos (pow2_pos_uab k))] at he

private theorem eexp_pow_nat_uab (x : EReal) (n : Nat) : (eexp x) ^ n = eexp (ofNat n * x) := by
  induction n with
  | zero =>
    rw [ofNat_zero, EReal.zero_mul, eexp_zero]; rfl
  | succ n ih =>
    change (eexp x) ^ n * eexp x = _
    rw [ih, ← eexp_add, ofNat_add, ofNat_one, EReal.add_mul, EReal.one_mul]

private theorem syrNum_append_singleton_uab (a : Nat) :
    ∀ (rest : List Nat), rest ≠ [] →
      syrNum (rest ++ [a]) = 3 * syrNum rest + 2 ^ syrShift rest
  | [], h => absurd rfl h
  | [b], _ => by
    simp only [List.cons_append, List.nil_append, syrNum, syrShift, List.length_singleton,
               Nat.pow_one, Nat.add_zero, Nat.mul_one]
  | b :: c :: tl, _ => by
    have hne : c :: tl ≠ [] := by simp
    have ih := syrNum_append_singleton_uab a (c :: tl) hne
    have hne' : (c :: tl) ++ [a] ≠ [] := by simp
    change syrNum (b :: ((c :: tl) ++ [a])) = _
    rw [syrNum_cons_nonempty b ((c :: tl) ++ [a]) hne',
        syrNum_cons_nonempty b (c :: tl) hne, ih]
    simp only [List.length_append, List.length_singleton, syrShift]
    rw [Nat.pow_succ, Nat.pow_add]
    grind

private theorem syrShift_append_uab (l₁ l₂ : List Nat) :
    syrShift (l₁ ++ l₂) = syrShift l₁ + syrShift l₂ := by
  induction l₁ with
  | nil => simp [syrShift]
  | cons a tl ih => simp [syrShift, ih, Nat.add_assoc]

private theorem syrShift_reverse_uab (l : List Nat) :
    syrShift l.reverse = syrShift l := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.reverse_cons, syrShift_append_uab, syrShift, Nat.add_zero, ih]
    omega

private theorem nodup_filter_uab {α : Type} (p : α → Bool) :
    ∀ {L : List α}, L.Nodup → (L.filter p).Nodup
  | [], _ => by simp
  | a :: tl, hnd => by
    rw [List.nodup_cons] at hnd
    cases hp : p a
    · simp only [List.filter_cons, hp]; exact nodup_filter_uab p hnd.2
    · simp only [List.filter_cons, hp, ↓reduceIte, List.nodup_cons]
      refine ⟨fun hm => hnd.1 (List.mem_filter.mp hm).1, nodup_filter_uab p hnd.2⟩

private theorem nodup_map_of_inj_uab {α β : Type} {f : α → β} {L : List α}
    (hnd : L.Nodup) (hinj : ∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y) :
    (L.map f).Nodup := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd.2 (fun x hx y hy => hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))⟩
    intro hmem
    rw [List.mem_map] at hmem
    obtain ⟨b, hb, hfb⟩ := hmem
    have hab : a = b := hinj a (List.mem_cons_self ..) b (List.mem_cons_of_mem a hb) hfb.symm
    exact hnd.1 (hab ▸ hb)

private theorem nodup_append_of_disj_uab {α : Type} {A B : List α}
    (hA : A.Nodup) (hB : B.Nodup) (hdisj : ∀ x ∈ A, x ∉ B) :
    (A ++ B).Nodup := by
  induction A with
  | nil => simpa using hB
  | cons a tl ih =>
    rw [List.nodup_cons] at hA
    rw [List.cons_append, List.nodup_cons]
    refine ⟨?_, ih hA.2 (fun x hx => hdisj x (List.mem_cons_of_mem a hx))⟩
    rw [List.mem_append]
    rintro (h1 | h2)
    · exact hA.1 h1
    · exact hdisj a (List.mem_cons_self ..) h2

private theorem nodup_nat_lt_length_le_uab :
    ∀ (N : Nat) (L : List Nat), L.Nodup → (∀ x ∈ L, x < N) → L.length ≤ N
  | 0, [], _, _ => Nat.le_refl 0
  | 0, a :: _, _, hlt => by have := hlt a (List.mem_cons_self ..); omega
  | N + 1, L, hnd, hlt => by
    let L' := L.filter (fun x => x != N)
    have hnd' : L'.Nodup := nodup_filter_uab _ hnd
    have hlt' : ∀ x ∈ L', x < N := by
      intro x hx
      rw [List.mem_filter] at hx
      have h1 := hlt x hx.1
      have h2 : x ≠ N := by simpa using hx.2
      omega
    have hih := nodup_nat_lt_length_le_uab N L' hnd' hlt'
    have hdrop : ∀ (M : List Nat), M.Nodup → M.length ≤ (M.filter (fun x => x != N)).length + 1 := by
      intro M hM
      induction M with
      | nil => simp
      | cons a tl ih =>
        rw [List.nodup_cons] at hM
        by_cases ha : a = N
        · subst ha
          have htl_eq : ∀ (L0 : List Nat), a ∉ L0 → L0.filter (fun x => x != a) = L0 := by
            intro L0
            induction L0 with
            | nil => intro _; rfl
            | cons b tl2 ih2 =>
              intro hnot
              have hne : b ≠ a := fun h => hnot (h ▸ List.mem_cons_self ..)
              have hmem_tl2 : a ∉ tl2 := fun h => hnot (List.mem_cons_of_mem b h)
              simp only [List.filter_cons, show (b != a) = true by simp [hne], ↓reduceIte]
              exact congrArg (b :: ·) (ih2 hmem_tl2)
          simp [htl_eq tl hM.1]
        · have hab : (a != N) = true := by simp [ha]
          have h1 := ih hM.2
          simp only [List.filter_cons, hab, ↓reduceIte, List.length_cons]
          omega
    have := hdrop L hnd
    dsimp only [L'] at hih
    omega

private theorem filter_length_append_uab {α : Type} (p : α → Bool) (A B : List α) :
    ((A ++ B).filter p).length = (A.filter p).length + (B.filter p).length := by
  rw [List.filter_append, List.length_append]

private theorem filter_length_map_uab {α β : Type} (p : β → Bool) (f : α → β) (L : List α) :
    ((L.map f).filter p).length = (L.filter (fun x => p (f x))).length := by
  rw [List.filter_map, List.length_map]; rfl

private theorem filter_congr_mem_uab {α : Type} {p q : α → Bool} {L : List α}
    (h : ∀ x ∈ L, p x = q x) : L.filter p = L.filter q := by
  induction L with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.filter_cons, h a (List.mem_cons_self ..)]
    rw [ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

private theorem filter_length_le_of_imp {α : Type} {p q : α → Bool} (L : List α)
    (h : ∀ x ∈ L, p x = true → q x = true) :
    (L.filter p).length ≤ (L.filter q).length := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    have htl := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    cases hp : p a
    · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte]
      cases hq : q a
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact htl
      · simp only [↓reduceIte, List.length_cons]; omega
    · have hq : q a = true := h a (List.mem_cons_self ..) hp
      simp only [List.filter_cons, hp, hq, ↓reduceIte, List.length_cons]; omega

private theorem filter_length_add_not {α : Type} (p : α → Bool) (L : List α) :
    (L.filter p).length + (L.filter (fun x => !p x)).length = L.length := by
  induction L with
  | nil => rfl
  | cons a tl ih =>
    cases hp : p a
    · simp only [List.filter_cons, hp, Bool.false_eq_true, Bool.not_false, ↓reduceIte, List.length_cons]; omega
    · simp only [List.filter_cons, hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega

/-! ### Part 1: Exact General-`k` Composition Bijection & Height-Truncated Injectivity Pigeonhole -/

/-- Increment the head of a reversed Syracuse shift list. -/
def incHead : List Nat → List Nat
  | [] => []
  | a :: tl => (a + 1) :: tl

/-- Complete duplicate-free list of reversed positive compositions of `r` into `m` parts. -/
def revComps : Nat → Nat → List (List Nat)
  | 0, 0 => [[]]
  | 0, _ + 1 => []
  | _ + 1, 0 => []
  | m + 1, r + 1 =>
      (revComps (m + 1) r).map incHead ++ (revComps m r).map (fun l => 1 :: l)

theorem revComps_spec : ∀ m r l, l ∈ revComps m r →
    l.length = m ∧ (∀ a ∈ l, 1 ≤ a) ∧ syrShift l = r
  | 0, 0, l, hl => by
    simp only [revComps, List.mem_singleton] at hl
    subst hl; exact ⟨rfl, fun _ h => by simp at h, rfl⟩
  | 0, _ + 1, _, hl => by simp [revComps] at hl
  | _ + 1, 0, _, hl => by simp [revComps] at hl
  | m + 1, r + 1, l, hl => by
    simp only [revComps, List.mem_append, List.mem_map] at hl
    rcases hl with ⟨l0, hl0, rfl⟩ | ⟨l0, hl0, rfl⟩
    · obtain ⟨hlen, hpos, hsh⟩ := revComps_spec (m + 1) r l0 hl0
      cases l0 with
      | nil => simp at hlen
      | cons a tl =>
        simp only [incHead, List.length_cons, List.mem_cons, syrShift] at hlen hpos hsh ⊢
        refine ⟨hlen, ?_, by omega⟩
        intro x hx
        rcases hx with rfl | hx
        · omega
        · exact hpos x (Or.inr hx)
    · obtain ⟨hlen, hpos, hsh⟩ := revComps_spec m r l0 hl0
      simp only [List.length_cons, List.mem_cons, syrShift]
      refine ⟨by omega, ?_, by omega⟩
      intro x hx
      rcases hx with rfl | hx
      · decide
      · exact hpos x hx

theorem revComps_nodup : ∀ m r, (revComps m r).Nodup
  | 0, 0 => by simp [revComps]
  | 0, _ + 1 => by simp [revComps]
  | _ + 1, 0 => by simp [revComps]
  | m + 1, r + 1 => by
    unfold revComps
    apply nodup_append_of_disj_uab
    · apply nodup_map_of_inj_uab (revComps_nodup (m + 1) r)
      intro l₁ hl₁ l₂ hl₂ heq
      obtain ⟨h1, _, _⟩ := revComps_spec (m + 1) r l₁ hl₁
      obtain ⟨h2, _, _⟩ := revComps_spec (m + 1) r l₂ hl₂
      cases l₁ with
      | nil => simp at h1
      | cons a₁ tl₁ =>
        cases l₂ with
        | nil => simp at h2
        | cons a₂ tl₂ =>
          simp only [incHead, List.cons.injEq] at heq
          have : a₁ = a₂ := by omega
          rw [this, heq.2]
    · apply nodup_map_of_inj_uab (revComps_nodup m r)
      intro l₁ _ l₂ _ heq
      simp only [List.cons.injEq] at heq
      exact heq.2
    · intro x hxA hxB
      rw [List.mem_map] at hxA hxB
      obtain ⟨l₁, hl₁, rfl⟩ := hxA
      obtain ⟨l₂, _, heq⟩ := hxB
      obtain ⟨h1, hp1, _⟩ := revComps_spec (m + 1) r l₁ hl₁
      cases l₁ with
      | nil => simp at h1
      | cons a₁ tl₁ =>
        have ha1 : 1 ≤ a₁ := hp1 a₁ (List.mem_cons_self ..)
        simp only [incHead, List.cons.injEq] at heq
        omega

/-- Exact general-`k` composition bijection for `liftCount k m r u`! -/
theorem liftCount_eq_filter_length (k : Nat) :
    ∀ m r u,
      liftCount k m r u =
        ((revComps m r).filter (fun l => (2 ^ r * u) % 3 ^ (m + k) == syrNum l.reverse % 3 ^ (m + k))).length
  | 0, 0, u => by
    simp only [liftCount, revComps, Nat.zero_add, Nat.pow_zero, Nat.one_mul, List.reverse_nil, syrNum,
               List.filter_cons, List.filter_nil, Nat.zero_mod]
    by_cases h0 : u % 3 ^ k = 0
    · simp [h0]
    · have hb : (u % 3 ^ k == 0) = false := by
        cases h : (u % 3 ^ k == 0)
        · rfl
        · exact absurd (beq_iff_eq.mp h) h0
      simp [h0, hb]
  | 0, _ + 1, _ => by simp [liftCount, revComps]
  | _ + 1, 0, _ => by simp [liftCount, revComps]
  | m + 1, r + 1, u => by
    let M1 := 3 ^ (m + 1 + k)
    let M0 := 3 ^ (m + k)
    let z := (2 * u) % M1
    have hlc : liftCount k (m + 1) (r + 1) u =
        liftCount k (m + 1) r z + (if z % 3 = 1 then liftCount k m r (z / 3) else 0) := by
      simp only [liftCount, z, M1]
    rw [hlc]
    unfold revComps
    rw [filter_length_append_uab, filter_length_map_uab, filter_length_map_uab]
    have hlhs_eq : (2 ^ (r + 1) * u) % M1 = (2 ^ r * z) % M1 := by
      dsimp only [z, M1]
      rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_mod (2 ^ r) (2 * u),
          Nat.mul_mod (2 ^ r) ((2 * u) % 3 ^ (m + 1 + k)), Nat.mod_mod]
    have hA : ((revComps (m + 1) r).filter (fun l =>
          (2 ^ (r + 1) * u) % M1 == syrNum (incHead l).reverse % M1)).length =
        liftCount k (m + 1) r z := by
      rw [liftCount_eq_filter_length k (m + 1) r z]
      congr 1
      apply filter_congr_mem_uab
      intro l hl
      obtain ⟨hlen, _, _⟩ := revComps_spec (m + 1) r l hl
      have hnum_eq : syrNum (incHead l).reverse = syrNum l.reverse := by
        cases l with
        | nil => simp at hlen
        | cons a tl =>
          simp only [incHead, List.reverse_cons]
          cases hrev : tl.reverse with
          | nil => rfl
          | cons b rest =>
            rw [syrNum_append_singleton_uab (a + 1) (b :: rest) (by simp),
                syrNum_append_singleton_uab a (b :: rest) (by simp)]
      rw [hnum_eq, hlhs_eq]
    have hB : ((revComps m r).filter (fun l =>
          (2 ^ (r + 1) * u) % M1 == syrNum (1 :: l).reverse % M1)).length =
        if z % 3 = 1 then liftCount k m r (z / 3) else 0 := by
      cases m with
      | zero =>
        cases r with
        | zero =>
          simp only [revComps, List.filter_cons, List.filter_nil, List.reverse_cons, List.reverse_nil,
                     List.nil_append, syrNum, Nat.pow_zero, Nat.one_mul, hlhs_eq, liftCount, Nat.zero_add]
          have hz_lt : z < 3 ^ (1 + k) := Nat.mod_lt (2 * u) (pow3_pos_uab (1 + k))
          have hM1_eq : 3 ^ (1 + k) = 3 * 3 ^ k := by rw [Nat.add_comm 1 k, Nat.pow_succ, Nat.mul_comm]
          have h1lt : 1 < 3 ^ (1 + k) := by
            have := pow3_pos_uab k; rw [hM1_eq]; omega
          have hmod_z : z % 3 ^ (1 + k) = z := Nat.mod_eq_of_lt hz_lt
          have hmod_1 : 1 % 3 ^ (1 + k) = 1 := Nat.mod_eq_of_lt h1lt
          change ((if (z % 3 ^ (1 + k) == 1 % 3 ^ (1 + k)) = true then [[]] else []).length) =
            if z % 3 = 1 then if (z / 3) % 3 ^ k = 0 then 1 else 0 else 0
          rw [hmod_z, hmod_1]
          have hdiv_lt : z / 3 < 3 ^ k := by rw [hM1_eq] at hz_lt; omega
          rw [Nat.mod_eq_of_lt hdiv_lt]
          by_cases hz1 : z = 1
          · rw [hz1]; decide
          · have hb : (z == 1) = false := by
              cases h : (z == 1)
              · rfl
              · exact absurd (beq_iff_eq.mp h) hz1
            rw [hb]; simp only [Bool.false_eq_true, ↓reduceIte, List.length_nil]
            by_cases hm3 : z % 3 = 1
            · simp only [hm3, ↓reduceIte]
              have hne0 : z / 3 ≠ 0 := by omega
              simp [hne0]
            · simp [hm3]
        | succ r' => simp [revComps, liftCount]
      | succ m' =>
        have hM1_3 : 3 ^ (m' + 1 + 1 + k) = 3 * 3 ^ (m' + 1 + k) := by
          rw [show m' + 1 + 1 + k = (m' + 1 + k) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
        by_cases hz1 : z % 3 = 1
        · simp only [hz1, ↓reduceIte]
          rw [liftCount_eq_filter_length k (m' + 1) r (z / 3)]
          congr 1
          apply filter_congr_mem_uab
          intro l hl
          obtain ⟨hlen, _, hsh⟩ := revComps_spec (m' + 1) r l hl
          have hrev_ne : l.reverse ≠ [] := by
            intro hnil; have := congrArg List.length hnil; simp [hlen] at this
          have hnum : syrNum (1 :: l).reverse = 3 * syrNum l.reverse + 2 ^ r := by
            rw [List.reverse_cons, syrNum_append_singleton_uab 1 l.reverse hrev_ne, syrShift_reverse_uab, hsh]
          rw [hlhs_eq, hnum]
          have hz_eq : z = 3 * (z / 3) + 1 := by omega
          have h2z : 2 ^ r * z = 3 * (2 ^ r * (z / 3)) + 2 ^ r := by rw [hz_eq]; grind
          rw [h2z]
          have hiff : (3 * (2 ^ r * (z / 3)) + 2 ^ r) % 3 ^ (m' + 1 + 1 + k) =
                (3 * syrNum l.reverse + 2 ^ r) % 3 ^ (m' + 1 + 1 + k) ↔
              (2 ^ r * (z / 3)) % 3 ^ (m' + 1 + k) = syrNum l.reverse % 3 ^ (m' + 1 + k) := by
            have h3Mpos : 0 < 3 ^ (m' + 1 + 1 + k) := pow3_pos_uab _
            constructor
            · intro h
              have hsub : ∀ X Y C M : Nat, 0 < M → (X + C) % M = (Y + C) % M → X % M = Y % M := by
                intro X Y C M hMp hXY
                have hX := Nat.mod_lt X hMp; have hY := Nat.mod_lt Y hMp; have hC := Nat.mod_lt C hMp
                rw [Nat.add_mod X C, Nat.add_mod Y C] at hXY
                have hwrap : ∀ a b : Nat, a < M → b < M → M ≤ a + b → (a + b) % M = a + b - M := fun a b ha hb hge => by
                  have h1 : a + b = (a + b - M) + M := by omega
                  conv => lhs; rw [h1]
                  rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                by_cases hXC : X % M + C % M < M
                · by_cases hYC : Y % M + C % M < M
                  · rw [Nat.mod_eq_of_lt hXC, Nat.mod_eq_of_lt hYC] at hXY; omega
                  · rw [Nat.mod_eq_of_lt hXC, hwrap _ _ hY hC (by omega)] at hXY; omega
                · by_cases hYC : Y % M + C % M < M
                  · rw [Nat.mod_eq_of_lt hYC, hwrap _ _ hX hC (by omega)] at hXY; omega
                  · rw [hwrap _ _ hX hC (by omega), hwrap _ _ hY hC (by omega)] at hXY; omega
              have h3eq := hsub _ _ (2 ^ r) (3 ^ (m' + 1 + 1 + k)) h3Mpos h
              rw [hM1_3, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at h3eq
              omega
            · intro h
              rw [Nat.add_mod (3 * _), Nat.add_mod (3 * syrNum l.reverse), hM1_3,
                  Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, h]
          by_cases h : (2 ^ r * (z / 3)) % 3 ^ (m' + 1 + k) = syrNum l.reverse % 3 ^ (m' + 1 + k)
          · simp [M1, h, hiff.mpr h]
          · have h2 : (3 * (2 ^ r * (z / 3)) + 2 ^ r) % 3 ^ (m' + 1 + 1 + k) ≠
                (3 * syrNum l.reverse + 2 ^ r) % 3 ^ (m' + 1 + 1 + k) := fun hc => h (hiff.mp hc)
            have hb1 : ((2 ^ r * (z / 3)) % 3 ^ (m' + 1 + k) == syrNum l.reverse % 3 ^ (m' + 1 + k)) = false := by
              cases hb : ((2 ^ r * (z / 3)) % 3 ^ (m' + 1 + k) == syrNum l.reverse % 3 ^ (m' + 1 + k))
              · rfl
              · exact absurd (beq_iff_eq.mp hb) h
            have hb2 : ((3 * (2 ^ r * (z / 3)) + 2 ^ r) % 3 ^ (m' + 1 + 1 + k) ==
                (3 * syrNum l.reverse + 2 ^ r) % 3 ^ (m' + 1 + 1 + k)) = false := by
              cases hb : ((3 * (2 ^ r * (z / 3)) + 2 ^ r) % 3 ^ (m' + 1 + 1 + k) ==
                  (3 * syrNum l.reverse + 2 ^ r) % 3 ^ (m' + 1 + 1 + k))
              · rfl
              · exact absurd (beq_iff_eq.mp hb) h2
            dsimp only [M1]; rw [hb1, hb2]
        · simp only [hz1, ↓reduceIte]
          have hnil : (revComps (m' + 1) r).filter (fun l =>
              (2 ^ (r + 1) * u) % M1 == syrNum (1 :: l).reverse % M1) = [] := by
            have hfalse : ∀ l ∈ revComps (m' + 1) r,
                ((2 ^ (r + 1) * u) % M1 == syrNum (1 :: l).reverse % M1) = false := by
              intro l hl
              obtain ⟨hlen, _, hsh⟩ := revComps_spec (m' + 1) r l hl
              have hrev_ne : l.reverse ≠ [] := by
                intro hnil; have := congrArg List.length hnil; simp [hlen] at this
              have hnum : syrNum (1 :: l).reverse = 3 * syrNum l.reverse + 2 ^ r := by
                rw [List.reverse_cons, syrNum_append_singleton_uab 1 l.reverse hrev_ne, syrShift_reverse_uab, hsh]
              rw [hlhs_eq, hnum]
              have hne : (2 ^ r * z) % M1 ≠ (3 * syrNum l.reverse + 2 ^ r) % M1 := by
                intro heq
                have hdvd : 3 ∣ M1 := ⟨3 ^ (m' + 1 + k), hM1_3⟩
                have hm3 := congrArg (· % 3) heq
                rw [Nat.mod_mod_of_dvd _ hdvd, Nat.mod_mod_of_dvd _ hdvd,
                    Nat.mul_mod (2 ^ r), Nat.add_mod] at hm3
                have h2mod : ∀ t, 2 ^ t % 3 = 1 ∨ 2 ^ t % 3 = 2 := by
                  intro t; induction t with
                  | zero => exact Or.inl rfl
                  | succ t iht =>
                    rw [Nat.pow_succ, Nat.mul_mod]
                    rcases iht with ht | ht <;> (rw [ht]; decide)
                rcases h2mod r with h2m | h2m <;> (rw [h2m] at hm3; omega)
              cases h : ((2 ^ r * z) % M1 == (3 * syrNum l.reverse + 2 ^ r) % M1)
              · rfl
              · exact absurd (beq_iff_eq.mp h) hne
            rw [filter_congr_mem_uab hfalse]
            clear hfalse
            induction revComps (m' + 1) r with
            | nil => rfl
            | cons _ _ ih => simp [ih]
          rw [hnil]; rfl
    rw [hA, hB]

/-- Height-truncated lifted fiber count: counts compositions `l ∈ revComps m r` matching residue
    `u (mod 3^(m + k))` AND satisfying the rational height cutoff `syrNum l.reverse ≤ L * 2^r`. -/
def goodLiftCount (k m r L u : Nat) : Nat :=
  ((revComps m r).filter (fun l =>
    ((2 ^ r * u) % 3 ^ (m + k) == syrNum l.reverse % 3 ^ (m + k)) &&
    decide (syrNum l.reverse ≤ L * 2 ^ r))).length

/-- Bad-height composition count: compositions `l ∈ revComps m r` exceeding height `L * 2^r`. -/
def badCount (m r L : Nat) : Nat :=
  ((revComps m r).filter (fun l => decide (L * 2 ^ r < syrNum l.reverse))).length

theorem goodLiftCount_le_liftCount (k m r L u : Nat) :
    goodLiftCount k m r L u ≤ liftCount k m r u := by
  rw [liftCount_eq_filter_length k m r u]
  unfold goodLiftCount
  apply filter_length_le_of_imp
  intro l _ h
  simp only [Bool.and_eq_true] at h
  exact h.1

/-- Exact fiber sum of `goodLiftCount` plus `badCount` equals `(revComps m r).length`! -/
theorem sumRangeR_goodLiftCount_add_badCount (k m r L : Nat) :
    sumRangeR (3 ^ (m + k)) (fun u => ofNat (goodLiftCount k m r L u)) + ofNat (badCount m r L) =
      ofNat ((revComps m r).length) := by
  let N := 3 ^ (m + k)
  have hN_pos : 0 < N := pow3_pos_uab (m + k)
  -- For any list `A` and fixed modulus `N = 3^(m+k)`, summing fiber counts over `u < N` equals `A.length`!
  have hsum_list : ∀ (A : List (List Nat)),
      sumRangeR N (fun u => ofNat ((A.filter (fun l => (2 ^ r * u) % N == syrNum l.reverse % N)).length)) =
        ofNat A.length := by
    intro A
    induction A with
    | nil =>
      simp only [List.filter_nil, List.length_nil, ofNat_zero]
      exact sumRangeR_zero_fn N
    | cons a tl ih =>
      have hsplit : sumRangeR N (fun u => ofNat (((a :: tl).filter (fun l => (2 ^ r * u) % N == syrNum l.reverse % N)).length)) =
          sumRangeR N (fun u => if (2 ^ r * u) % N = syrNum a.reverse % N then (1 : EReal) else 0) +
          sumRangeR N (fun u => ofNat ((tl.filter (fun l => (2 ^ r * u) % N == syrNum l.reverse % N)).length)) := by
        rw [← sumRangeR_add]
        apply sumRangeR_congr; intro u _
        simp only [List.filter_cons]
        by_cases he : (2 ^ r * u) % N = syrNum a.reverse % N
        · simp only [he, beq_self_eq_true, ↓reduceIte, List.length_cons, ofNat_add, ofNat_one]; grind
        · have hb : ((2 ^ r * u) % N == syrNum a.reverse % N) = false := by
            cases h : ((2 ^ r * u) % N == syrNum a.reverse % N)
            · rfl
            · exact absurd (beq_iff_eq.mp h) he
          simp only [hb, he, Bool.false_eq_true, ↓reduceIte, EReal.zero_add]
      rw [hsplit, ih]
      let u0 := ((inv2ModPow3 (m + k)) ^ r * syrNum a.reverse) % N
      have hu0_lt : u0 < N := Nat.mod_lt _ hN_pos
      have huniq : ∀ u, u < N → ((2 ^ r * u) % N = syrNum a.reverse % N ↔ u = u0) := by
        intro u hu
        constructor
        · intro he
          have h1 : ((inv2ModPow3 (m + k)) ^ r * (2 ^ r * u)) % N = u0 := by
            dsimp only [u0]
            rw [Nat.mul_mod ((inv2ModPow3 (m + k)) ^ r), he, ← Nat.mul_mod]
          rw [← Nat.mul_assoc, Nat.mul_comm ((inv2ModPow3 (m + k)) ^ r) (2 ^ r),
              Nat.mul_mod (2 ^ r * (inv2ModPow3 (m + k)) ^ r) u] at h1
          dsimp only [N] at h1
          rw [pow2_mul_pow_inv2ModPow3_mod (m + k) r, ← Nat.mul_mod, Nat.one_mul, Nat.mod_eq_of_lt hu] at h1
          exact h1
        · intro he; subst he; dsimp only [u0]
          rw [Nat.mul_mod (2 ^ r), Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc,
              Nat.mul_mod (2 ^ r * (inv2ModPow3 (m + k)) ^ r)]
          dsimp only [N]
          rw [pow2_mul_pow_inv2ModPow3_mod (m + k) r, ← Nat.mul_mod, Nat.one_mul]
      have hcongr : sumRangeR N (fun u => if (2 ^ r * u) % N = syrNum a.reverse % N then (1 : EReal) else 0) =
          sumRangeR N (fun u => if u = u0 then (1 : EReal) else 0) := by
        apply sumRangeR_congr; intro u hu
        by_cases h : u = u0
        · have h2 := (huniq u hu).mpr h
          rw [ite_eq_left_iff.mpr (fun hn => absurd h2 hn), ite_eq_left_iff.mpr (fun hn => absurd h hn)]
        · have h2 : (2 ^ r * u) % N ≠ syrNum a.reverse % N := fun hc => h ((huniq u hu).mp hc)
          rw [ite_eq_right_iff.mpr (fun hc => absurd hc h2), ite_eq_right_iff.mpr (fun hc => absurd hc h)]
      rw [hcongr, ElemTrig.sumRangeR_ite_eq N u0 (fun _ => (1 : EReal)) hu0_lt, List.length_cons, ofNat_add, ofNat_one]
      grind
  -- Apply `hsum_list` to `A := (revComps m r).filter (fun l => decide (syrNum l.reverse ≤ L * 2 ^ r))`!
  let A := (revComps m r).filter (fun l => decide (syrNum l.reverse ≤ L * 2 ^ r))
  have hgood_eq : ∀ u, goodLiftCount k m r L u =
      (A.filter (fun l => (2 ^ r * u) % N == syrNum l.reverse % N)).length := fun u => by
    unfold goodLiftCount; dsimp only [A, N]
    congr 1
    rw [List.filter_filter]
  rw [sumRangeR_congr (fun u _ => by rw [hgood_eq u]), hsum_list A, ← ofNat_add]
  congr 1
  have hbad_eq : badCount m r L = ((revComps m r).filter (fun l => !decide (syrNum l.reverse ≤ L * 2 ^ r))).length := by
    unfold badCount; congr 1
    apply filter_congr_mem_uab; intro l _
    by_cases hle : syrNum l.reverse ≤ L * 2 ^ r
    · have hgt : ¬ (L * 2 ^ r < syrNum l.reverse) := by omega
      simp [hle, hgt]
    · have hgt : L * 2 ^ r < syrNum l.reverse := by omega
      simp [hle, hgt]
  rw [hbad_eq]
  exact filter_length_add_not (fun l => decide (syrNum l.reverse ≤ L * 2 ^ r)) (revComps m r)

/-- Exact length of `revComps m r` equals `binomNat (r - 1) (m - 1)` for `1 ≤ m`, `1 ≤ r`! -/
theorem revComps_length_eq_binom {m r : Nat} (hm : 1 ≤ m) (hr : 1 ≤ r) :
    (revComps m r).length = binomNat (r - 1) (m - 1) := by
  induction r generalizing m with
  | zero => omega
  | succ r' ih =>
    cases m with
    | zero => omega
    | succ m' =>
      cases r' with
      | zero =>
        cases m' with
        | zero => rfl
        | succ m'' => rfl
      | succ r'' =>
        change ((revComps (m' + 1) (r'' + 1)).map incHead ++ (revComps m' (r'' + 1)).map (fun l => 1 :: l)).length = _
        rw [List.length_append, List.length_map, List.length_map]
        rw [ih (by omega : 1 ≤ m' + 1) (by omega : 1 ≤ r'' + 1)]
        cases m' with
        | zero =>
          have h0 : (revComps 0 (r'' + 1)).length = 0 := rfl
          rw [h0, Nat.add_zero]
          simp only [Nat.add_sub_cancel, Nat.sub_self, binomNat]
        | succ m'' =>
          rw [ih (by omega : 1 ≤ m'' + 1) (by omega : 1 ≤ r'' + 1)]
          simp only [Nat.add_sub_cancel]; rfl

/-- **HEADLINE LEMMA 1 (`goodLiftCount_le_pigeonhole`)**:
    1-line height-truncated 2-adic injectivity pigeonhole bound!
    For EVERY `k, m, r, L, u : Nat` with `1 ≤ m`:
      `goodLiftCount k m r L u ≤ L * 2 ^ r / 3 ^ (m + k) + 1`. -/
theorem goodLiftCount_le_pigeonhole {k m r L u : Nat} (_hm : 1 ≤ m) :
    goodLiftCount k m r L u ≤ L * 2 ^ r / 3 ^ (m + k) + 1 := by
  unfold goodLiftCount
  let N := 3 ^ (m + k)
  let F := (revComps m r).filter (fun l =>
    ((2 ^ r * u) % N == syrNum l.reverse % N) && decide (syrNum l.reverse ≤ L * 2 ^ r))
  let f : List Nat → Nat := fun l => syrNum l.reverse / N
  have hF_nd : F.Nodup := nodup_filter_uab _ (revComps_nodup m r)
  have hf_inj : ∀ l₁ ∈ F, ∀ l₂ ∈ F, f l₁ = f l₂ → l₁ = l₂ := by
    intro l₁ hl₁ l₂ hl₂ hfeq
    rw [List.mem_filter] at hl₁ hl₂
    obtain ⟨hlen₁, hp₁, hsh₁⟩ := revComps_spec m r l₁ hl₁.1
    obtain ⟨hlen₂, hp₂, hsh₂⟩ := revComps_spec m r l₂ hl₂.1
    have h1 := Bool.and_eq_true _ _ |>.mp hl₁.2
    have h2 := Bool.and_eq_true _ _ |>.mp hl₂.2
    have hmod₁ : (2 ^ r * u) % N = syrNum l₁.reverse % N := beq_iff_eq.mp h1.1
    have hmod₂ : (2 ^ r * u) % N = syrNum l₂.reverse % N := beq_iff_eq.mp h2.1
    have hnum_eq : syrNum l₁.reverse = syrNum l₂.reverse := by
      have d1 := Nat.div_add_mod (syrNum l₁.reverse) N
      have d2 := Nat.div_add_mod (syrNum l₂.reverse) N
      dsimp only [f] at hfeq
      rw [← d1, ← d2, hfeq, ← hmod₁, hmod₂]
    have hrat := syrRational_injective l₁.reverse l₂.reverse
      (by simp [hlen₁, hlen₂])
      (fun a ha => hp₁ a (List.mem_reverse.mp ha))
      (fun a ha => hp₂ a (List.mem_reverse.mp ha))
      (by rw [syrShift_reverse_uab, syrShift_reverse_uab, hsh₁, hsh₂, hnum_eq])
    have := congrArg List.reverse hrat
    simpa using this
  have hmap_nd : (F.map f).Nodup := nodup_map_of_inj_uab hF_nd hf_inj
  have hmap_lt : ∀ x ∈ F.map f, x < L * 2 ^ r / N + 1 := by
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨l, hl, rfl⟩ := hx
    rw [List.mem_filter] at hl
    have h1 := Bool.and_eq_true _ _ |>.mp hl.2
    have hle : syrNum l.reverse ≤ L * 2 ^ r := of_decide_eq_true h1.2
    have hdiv : syrNum l.reverse / N ≤ L * 2 ^ r / N := Nat.div_le_div_right hle
    dsimp only [f]; omega
  have hle := nodup_nat_lt_length_le_uab (L * 2 ^ r / N + 1) (F.map f) hmap_nd hmap_lt
  simpa only [List.length_map] using hle

/-! ### Part 2: Exact 3-Line Finite-Sum Height Expectation (`E[Q_m] ≤ m / 3`) & Markov Tail -/

/-- Sum of a list of natural numbers. -/
def listSumNat : List Nat → Nat
  | [] => 0
  | a :: tl => a + listSumNat tl

private theorem listSumNat_append (A B : List Nat) :
    listSumNat (A ++ B) = listSumNat A + listSumNat B := by
  induction A with
  | nil => simp [listSumNat]
  | cons a tl ih => simp [listSumNat, ih, Nat.add_assoc]

private theorem listSumNat_map_congr {α : Type} {f g : α → Nat} {L : List α}
    (h : ∀ x ∈ L, f x = g x) : listSumNat (L.map f) = listSumNat (L.map g) := by
  induction L with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.map_cons, listSumNat, h a (List.mem_cons_self ..),
               ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

private theorem listSumNat_map_const {α : Type} (c : Nat) (L : List α) :
    listSumNat (L.map (fun _ => c)) = c * L.length := by
  induction L with
  | nil => simp [listSumNat]
  | cons _ tl ih =>
    simp only [List.map_cons, listSumNat, ih, List.length_cons, Nat.mul_add, Nat.mul_one]
    omega

private theorem listSumNat_map_add {α : Type} (f g : α → Nat) (L : List α) :
    listSumNat (L.map (fun x => f x + g x)) = listSumNat (L.map f) + listSumNat (L.map g) := by
  induction L with
  | nil => rfl
  | cons a tl ih => simp only [List.map_cons, listSumNat, ih]; omega

private theorem listSumNat_map_mul_left {α : Type} (c : Nat) (f : α → Nat) (L : List α) :
    listSumNat (L.map (fun x => c * f x)) = c * listSumNat (L.map f) := by
  induction L with
  | nil => simp [listSumNat]
  | cons a tl ih => simp only [List.map_cons, listSumNat, ih, Nat.mul_add]

/-- Total Syracuse numerator sum `∑_{l ∈ revComps m r} syrNum l.reverse`. -/
def syrNumSum (m r : Nat) : Nat :=
  listSumNat ((revComps m r).map (fun l => syrNum l.reverse))

theorem syrNumSum_zero_m (r : Nat) : syrNumSum 0 r = 0 := by
  cases r <;> rfl

theorem syrNumSum_zero_r (m : Nat) : syrNumSum m 0 = 0 := by
  cases m <;> rfl

/-- Exact 3-term recurrence for `syrNumSum (m + 1) (r + 1)`! -/
theorem syrNumSum_succ (m r : Nat) :
    syrNumSum (m + 1) (r + 1) =
      syrNumSum (m + 1) r + 3 * syrNumSum m r + 2 ^ r * (revComps m r).length := by
  unfold syrNumSum
  simp only [revComps, List.map_append, listSumNat_append, List.map_map]
  have hA : listSumNat ((revComps (m + 1) r).map ((fun l => syrNum l.reverse) ∘ incHead)) =
      listSumNat ((revComps (m + 1) r).map (fun l => syrNum l.reverse)) := by
    apply listSumNat_map_congr; intro l hl
    obtain ⟨hlen, _, _⟩ := revComps_spec (m + 1) r l hl
    cases l with
    | nil => simp at hlen
    | cons a tl =>
      simp only [Function.comp, incHead, List.reverse_cons]
      cases hrev : tl.reverse with
      | nil => rfl
      | cons b rest =>
        rw [syrNum_append_singleton_uab (a + 1) (b :: rest) (by simp),
            syrNum_append_singleton_uab a (b :: rest) (by simp)]
  have hB : listSumNat ((revComps m r).map ((fun l => syrNum l.reverse) ∘ (fun l => 1 :: l))) =
      3 * listSumNat ((revComps m r).map (fun l => syrNum l.reverse)) + 2 ^ r * (revComps m r).length := by
    have hcon : listSumNat ((revComps m r).map ((fun l => syrNum l.reverse) ∘ (fun l => 1 :: l))) =
        listSumNat ((revComps m r).map (fun l => 3 * syrNum l.reverse + 2 ^ r)) := by
      apply listSumNat_map_congr; intro l hl
      obtain ⟨hlen, _, hsh⟩ := revComps_spec m r l hl
      cases m with
      | zero =>
        cases r with
        | zero =>
          simp only [revComps, List.mem_singleton] at hl
          subst hl; simp [Function.comp, syrNum]
        | succ r' => simp [revComps] at hl
      | succ m' =>
        have hrev_ne : l.reverse ≠ [] := by
          intro hnil; have := congrArg List.length hnil; simp [hlen] at this
        simp only [Function.comp, List.reverse_cons]
        rw [syrNum_append_singleton_uab 1 l.reverse hrev_ne, syrShift_reverse_uab, hsh]
    rw [hcon, listSumNat_map_add, listSumNat_map_mul_left, listSumNat_map_const]
  rw [hA, hB, Nat.add_assoc]

/-- Exact finite probability prefix sum `∑_{r = 0}^R 2^(-r) * (revComps m r).length ≤ 1`. -/
theorem revComps_prob_sum_le_one : ∀ m R : Nat,
    sumRangeR (R + 1) (fun r => ofNat ((revComps m r).length) * inv (ofNat (2 ^ r))) ≤ 1
  | 0, R => by
    rw [show R + 1 = 1 + R by omega, sumRangeR_append_uab 1 R]
    rw [sumRangeR_succ, sumRangeR_zero, EReal.zero_add]
    have h0 : ofNat ((revComps 0 0).length) * inv (ofNat (2 ^ 0)) = 1 := by
      simp only [revComps, List.length_singleton, Nat.pow_zero, ofNat_one]
      have hc := mul_inv_cancel (ne_of_lt zero_lt_one).symm; grind
    have hrest : sumRangeR R (fun i => ofNat ((revComps 0 (1 + i)).length) * inv (ofNat (2 ^ (1 + i)))) = 0 := by
      have hc : ∀ i, i < R → ofNat ((revComps 0 (1 + i)).length) * inv (ofNat (2 ^ (1 + i))) = 0 := fun i _ => by
        rw [show 1 + i = i + 1 by omega]; simp [revComps, ofNat_zero, EReal.zero_mul]
      rw [sumRangeR_congr hc, sumRangeR_zero_fn]
    rw [h0, hrest, EReal.add_zero]; exact le_refl 1
  | m + 1, 0 => by
    rw [sumRangeR_succ, sumRangeR_zero, EReal.zero_add]
    simp only [revComps, List.length_nil, ofNat_zero, EReal.zero_mul]; exact le_of_lt zero_lt_one
  | m + 1, R + 1 => by
    rw [show R + 1 + 1 = 1 + (R + 1) by omega, sumRangeR_append_uab 1 (R + 1)]
    rw [sumRangeR_succ, sumRangeR_zero, EReal.zero_add]
    simp only [revComps, List.length_nil, ofNat_zero, EReal.zero_mul, EReal.zero_add]
    have hcongr : sumRangeR (R + 1) (fun i => ofNat ((revComps (m + 1) (1 + i)).length) * inv (ofNat (2 ^ (1 + i)))) =
        ((1 : EReal) / 2) * sumRangeR (R + 1) (fun i => ofNat ((revComps (m + 1) i).length) * inv (ofNat (2 ^ i))) +
        ((1 : EReal) / 2) * sumRangeR (R + 1) (fun i => ofNat ((revComps m i).length) * inv (ofNat (2 ^ i))) := by
      rw [← sumRangeR_mul_left, ← sumRangeR_mul_left, ← sumRangeR_add]
      apply sumRangeR_congr; intro i _
      rw [show 1 + i = i + 1 by omega]
      simp only [revComps, List.length_append, List.length_map, ofNat_add, Nat.pow_succ, ofNat_mul, inv_mul_rev]
      have h2e : (ofNat 2 : EReal) = 2 := rfl
      rw [h2e, div_eq_mul_inv]; grind
    rw [hcongr]
    have ih1 := revComps_prob_sum_le_one (m + 1) R
    have ih2 := revComps_prob_sum_le_one m R
    have h2p : (0 : EReal) < 2 := ofNat_pos (by decide : 0 < 2)
    have hc2 := mul_inv_cancel (ne_of_lt h2p).symm
    have h1 := mul_le_mul_of_nonneg_left ih1 half_nonneg_uab
    have h2 := mul_le_mul_of_nonneg_left ih2 half_nonneg_uab
    have hcomb := EReal.add_le_add h1 h2
    refine le_trans hcomb ?_
    simp only [div_eq_mul_inv]; clear hcongr ih1 ih2 h1 h2 hcomb; grind

/-- Exact finite-sum Syracuse rational height expectation:
    `heightExpSum m R = ∑_{r = 0}^R 4^(-r) * ∑_{l ∈ revComps m r} syrNum l.reverse`. -/
noncomputable def heightExpSum (m R : Nat) : EReal :=
  sumRangeR (R + 1) (fun r => ofNat (syrNumSum m r) * inv (ofNat (4 ^ r)))

/-- **HEADLINE LEMMA 2 (`heightExpSum_le_div_three`)**:
    Exact 3-line induction proving `E[Q_m] ≤ m / 3` (with ZERO infinite series!):
    for ALL `m, R : Nat`, `heightExpSum m R ≤ ofNat m / ofNat 3`. -/
theorem heightExpSum_le_div_three : ∀ m R : Nat,
    heightExpSum m R ≤ ofNat m / ofNat 3
  | 0, R => by
    unfold heightExpSum
    have hz : sumRangeR (R + 1) (fun r => ofNat (syrNumSum 0 r) * inv (ofNat (4 ^ r))) = 0 := by
      have hc : ∀ r, r < R + 1 → ofNat (syrNumSum 0 r) * inv (ofNat (4 ^ r)) = 0 := fun r _ => by
        rw [syrNumSum_zero_m, ofNat_zero, EReal.zero_mul]
      rw [sumRangeR_congr hc, sumRangeR_zero_fn]
    rw [hz, ofNat_zero, div_eq_mul_inv, EReal.zero_mul]; exact le_refl 0
  | m + 1, 0 => by
    unfold heightExpSum
    rw [sumRangeR_succ, sumRangeR_zero, EReal.zero_add, syrNumSum_zero_r, ofNat_zero, EReal.zero_mul]
    exact div_nonneg (ofNat_nonneg _) (ofNat_nonneg _)
  | m + 1, R + 1 => by
    unfold heightExpSum
    rw [show R + 1 + 1 = 1 + (R + 1) by omega, sumRangeR_append_uab 1 (R + 1)]
    rw [sumRangeR_succ, sumRangeR_zero, EReal.zero_add, syrNumSum_zero_r, ofNat_zero, EReal.zero_mul, EReal.zero_add]
    have h4_eq : ∀ i, ofNat (4 ^ (i + 1)) = ofNat 4 * ofNat (4 ^ i) := fun i => by
      rw [Nat.pow_succ, ofNat_mul, EReal.mul_comm]
    have h24 : ∀ i, ofNat (2 ^ i) * inv (ofNat (4 ^ i)) = inv (ofNat (2 ^ i)) := fun i => by
      have h42 : 4 ^ i = 2 ^ i * 2 ^ i := by
        rw [show (4 : Nat) = 2 * 2 by decide, Nat.mul_pow]
      rw [h42, ofNat_mul, inv_mul_rev]
      have hp := ofNat_pos (pow2_pos_uab i)
      have hc := mul_inv_cancel (ne_of_lt hp).symm
      grind
    have hsplit : sumRangeR (R + 1) (fun i => ofNat (syrNumSum (m + 1) (1 + i)) * inv (ofNat (4 ^ (1 + i)))) =
        inv (ofNat 4) * heightExpSum (m + 1) R +
        (ofNat 3 * inv (ofNat 4)) * heightExpSum m R +
        inv (ofNat 4) * sumRangeR (R + 1) (fun i => ofNat ((revComps m i).length) * inv (ofNat (2 ^ i))) := by
      unfold heightExpSum
      rw [← sumRangeR_mul_left, ← sumRangeR_mul_left, ← sumRangeR_mul_left, ← sumRangeR_add, ← sumRangeR_add]
      apply sumRangeR_congr; intro i _
      rw [show 1 + i = i + 1 by omega, syrNumSum_succ m i, h4_eq i, inv_mul_rev]
      rw [ofNat_add, ofNat_add, ofNat_mul 3, ofNat_mul (2 ^ i)]
      have h2 := h24 i
      grind
    rw [hsplit]
    have ih1 := heightExpSum_le_div_three (m + 1) R
    have ih2 := heightExpSum_le_div_three m R
    have hp := revComps_prob_sum_le_one m R
    have h4nn : (0 : EReal) ≤ inv (ofNat 4) := inv_nonneg (ofNat_nonneg 4)
    have h34nn : (0 : EReal) ≤ ofNat 3 * inv (ofNat 4) := mul_nonneg (ofNat_nonneg 3) h4nn
    have h1 := mul_le_mul_of_nonneg_left ih1 h4nn
    have h2 := mul_le_mul_of_nonneg_left ih2 h34nn
    have h3 := mul_le_mul_of_nonneg_left hp h4nn
    have hcomb := EReal.add_le_add (EReal.add_le_add h1 h2) h3
    refine le_trans hcomb ?_
    have hp3 : (0 : EReal) < ofNat 3 := ofNat_pos (by decide)
    have hp4 : (0 : EReal) < ofNat 4 := ofNat_pos (by decide)
    have hc3 := mul_inv_cancel (ne_of_lt hp3).symm
    have hc4 := mul_inv_cancel (ne_of_lt hp4).symm
    have h4e : (ofNat 4 : EReal) = 1 + ofNat 3 := by rw [← ofNat_one, ← ofNat_add]
    rw [ofNat_add m 1, ofNat_one]
    simp only [div_eq_mul_inv]
    have heq : inv (ofNat 4) * ((ofNat m + 1) * inv (ofNat 3)) +
        ofNat 3 * inv (ofNat 4) * (ofNat m * inv (ofNat 3)) + inv (ofNat 4) * 1 =
        (ofNat m + 1) * inv (ofNat 3) := by
      clear h4_eq h24 hsplit ih1 ih2 hp h1 h2 h3 hcomb; grind
    rw [heq]; exact le_refl _

/-- **HEADLINE LEMMA 3 (`badCount_band_sum_le`)**:
    Exact 2-line finite-sum Markov height tail:
    for ALL `m, L, Rlo, Rhi : Nat` with `1 ≤ L`, `Rlo ≤ Rhi`:
      `∑_{i < Rhi - Rlo} 2^(-(Rlo + 1 + i)) * badCount m (Rlo + 1 + i) L ≤ m / (3 * L)`. -/
theorem badCount_band_sum_le {m L Rlo Rhi : Nat} (hL : 1 ≤ L) (hR : Rlo ≤ Rhi) :
    sumRangeR (Rhi - Rlo) (fun i => inv (ofNat (2 ^ (Rlo + 1 + i))) * ofNat (badCount m (Rlo + 1 + i) L)) ≤
      ofNat m / (ofNat 3 * ofNat L) := by
  have hmarkov_nat : ∀ r, L * 2 ^ r * badCount m r L ≤ syrNumSum m r := by
    intro r
    unfold badCount syrNumSum
    have hgen : ∀ (A : List (List Nat)),
        L * 2 ^ r * (A.filter (fun l => decide (L * 2 ^ r < syrNum l.reverse))).length ≤
          listSumNat (A.map (fun l => syrNum l.reverse)) := by
      intro A
      induction A with
      | nil => simp [listSumNat]
      | cons a tl ih =>
        simp only [List.filter_cons, List.map_cons, listSumNat]
        by_cases hgt : L * 2 ^ r < syrNum a.reverse
        · simp only [hgt, decide_true, ↓reduceIte, List.length_cons, Nat.mul_add, Nat.mul_one]
          omega
        · simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
    exact hgen (revComps m r)
  have hpt : ∀ r, inv (ofNat (2 ^ r)) * ofNat (badCount m r L) ≤
      inv (ofNat L) * (ofNat (syrNumSum m r) * inv (ofNat (4 ^ r))) := by
    intro r
    have hR := ofNat_le_iff.mpr (hmarkov_nat r)
    rw [ofNat_mul, ofNat_mul] at hR
    have h42 : ofNat (4 ^ r) = ofNat (2 ^ r) * ofNat (2 ^ r) := by
      rw [show 4 ^ r = 2 ^ r * 2 ^ r by rw [show (4 : Nat) = 2 * 2 by decide, Nat.mul_pow], ofNat_mul]
    have hLp : (0 : EReal) < ofNat L := ofNat_pos hL
    have h2p : (0 : EReal) < ofNat (2 ^ r) := ofNat_pos (pow2_pos_uab r)
    have hcL := mul_inv_cancel (ne_of_lt hLp).symm
    have hc2 := mul_inv_cancel (ne_of_lt h2p).symm
    have hm := mul_le_mul_of_nonneg_right hR (mul_nonneg (inv_nonneg (ofNat_nonneg L)) (inv_nonneg (ofNat_nonneg (4 ^ r))))
    rw [h42, inv_mul_rev] at hm ⊢
    grind
  have h1 : sumRangeR (Rhi - Rlo) (fun i => inv (ofNat (2 ^ (Rlo + 1 + i))) * ofNat (badCount m (Rlo + 1 + i) L)) ≤
      inv (ofNat L) * sumRangeR (Rhi - Rlo) (fun i => ofNat (syrNumSum m (Rlo + 1 + i)) * inv (ofNat (4 ^ (Rlo + 1 + i)))) := by
    rw [← sumRangeR_mul_left]
    exact sumRangeR_le fun i _ => hpt (Rlo + 1 + i)
  have hsub : sumRangeR (Rhi - Rlo) (fun i => ofNat (syrNumSum m (Rlo + 1 + i)) * inv (ofNat (4 ^ (Rlo + 1 + i)))) ≤
      heightExpSum m Rhi := by
    unfold heightExpSum
    rw [show Rhi + 1 = (Rlo + 1) + (Rhi - Rlo) by omega, sumRangeR_append_uab (Rlo + 1) (Rhi - Rlo)]
    have hnn : 0 ≤ sumRangeR (Rlo + 1) (fun r => ofNat (syrNumSum m r) * inv (ofNat (4 ^ r))) :=
      sumRangeR_nonneg fun r _ => mul_nonneg (ofNat_nonneg _) (inv_nonneg (ofNat_nonneg _))
    grind
  have h2 := le_trans h1 (mul_le_mul_of_nonneg_left (le_trans hsub (heightExpSum_le_div_three m Rhi)) (inv_nonneg (ofNat_nonneg L)))
  refine le_trans h2 ?_
  rw [div_eq_mul_inv, div_eq_mul_inv, inv_mul_rev]; grind

/-! ### Part 3: Unnormalized Height-Truncated Convolution–Parseval Master Inequality -/

/-- Exact `Nat` power comparison: `30 * k ≤ m → 5 * m / 3 < r → 3 ^ (m + k) ≤ 2 ^ r`
    (from `3 ^ 31 ≤ 2 ^ 50`, ZERO logs!). -/
theorem pow3_le_pow2_of_30k_le {k m r : Nat} (hk : 30 * k ≤ m) (hr : 5 * m / 3 < r) :
    3 ^ (m + k) ≤ 2 ^ r := by
  have h31 : 3 ^ 31 ≤ 2 ^ 50 := by decide
  have h30 : (3 ^ (m + k)) ^ 30 ≤ (2 ^ r) ^ 30 := by
    rw [← Nat.pow_mul, ← Nat.pow_mul]
    have hexp1 : (m + k) * 30 ≤ 31 * m := by omega
    have hexp2 : 50 * m ≤ r * 30 := by omega
    have h1 : 3 ^ ((m + k) * 30) ≤ 3 ^ (31 * m) := Nat.pow_le_pow_right (by decide : 1 ≤ 3) hexp1
    have h2 : 3 ^ (31 * m) = (3 ^ 31) ^ m := by rw [Nat.pow_mul]
    have h3 : (3 ^ 31) ^ m ≤ (2 ^ 50) ^ m := Nat.pow_le_pow_left h31 m
    have h4 : (2 ^ 50) ^ m = 2 ^ (50 * m) := by rw [← Nat.pow_mul]
    have h5 : 2 ^ (50 * m) ≤ 2 ^ (r * 30) := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hexp2
    exact Nat.le_trans h1 (by rw [h2]; exact Nat.le_trans h3 (by rw [h4]; exact h5))
  by_cases hle : 3 ^ (m + k) ≤ 2 ^ r
  · exact hle
  · exfalso
    have hlt : 2 ^ r < 3 ^ (m + k) := by omega
    have hpow_lt : ∀ a b n : Nat, 1 ≤ n → a < b → a ^ n < b ^ n := by
      intro a b n hn hab
      induction n with
      | zero => omega
      | succ n' ih =>
        cases n' with
        | zero => simpa using hab
        | succ n'' =>
          have h1 := ih (by omega)
          rw [Nat.pow_succ, Nat.pow_succ]
          have hA := Nat.mul_lt_mul_of_pos_right h1 (by omega : 0 < a + 1)
          -- Direct `Nat.mul_lt_mul_of_lt_of_lt`!
          exact Nat.mul_lt_mul_of_lt_of_lt h1 hab
    have := hpow_lt (2 ^ r) (3 ^ (m + k)) 30 (by decide) hlt
    omega

/-- Unnormalized height-truncated sub-probability weight on `ℤ/3^(m + k)ℤ`. -/
noncomputable def goodWeight (k m r L v : Nat) : EReal :=
  inv (ofNat (2 ^ r)) * ofNat (goodLiftCount k m r L v)

theorem goodWeight_nonneg (k m r L v : Nat) : 0 ≤ goodWeight k m r L v :=
  mul_nonneg (inv_nonneg (ofNat_nonneg _)) (ofNat_nonneg _)

/-- Exact unnormalized Parseval bound on `goodWeight k m r L` (ZERO binomial lower bounds!):
    for `1 ≤ m`, `30 * k ≤ m`, `5 * m / 3 < r`:
      `∑_{ξ < 3^(m+k)} |dft (3^(m+k)) (goodWeight k m r L) ξ|^2 ≤ (L + 1) * negBinWeight m r`. -/
theorem parseval_goodWeight_le {k m r L : Nat} (hm : 1 ≤ m) (hk : 30 * k ≤ m) (hr : 5 * m / 3 < r) :
    sumRangeR (3 ^ (m + k)) (fun ξ => normSq (dft (3 ^ (m + k)) (goodWeight k m r L) ξ)) ≤
      ofNat (L + 1) * negBinWeight m r := by
  let N := 3 ^ (m + k)
  have hN_pos : 0 < N := pow3_pos_uab (m + k)
  have hmr : m ≤ r := by omega
  have h3le2 : N ≤ 2 ^ r := pow3_le_pow2_of_30k_le hk hr
  rw [parseval_dft hN_pos (goodWeight k m r L)]
  -- Pointwise max bound: `N * goodWeight k m r L v ≤ ofNat (L + 1)`!
  have hpt : ∀ v, ofNat N * goodWeight k m r L v ≤ ofNat (L + 1) := by
    intro v
    unfold goodWeight
    have hpig := goodLiftCount_le_pigeonhole (k := k) (m := m) (r := r) (L := L) (u := v) hm
    have hnat : N * goodLiftCount k m r L v ≤ (L + 1) * 2 ^ r := by
      have h1 : N * goodLiftCount k m r L v ≤ N * (L * 2 ^ r / N + 1) := Nat.mul_le_mul_left N hpig
      have h2 : N * (L * 2 ^ r / N) ≤ L * 2 ^ r := Nat.mul_div_le (L * 2 ^ r) N
      rw [Nat.mul_add, Nat.mul_one] at h1
      rw [Nat.add_mul, Nat.one_mul]
      omega
    have hR := ofNat_le_iff.mpr hnat
    rw [ofNat_mul, ofNat_mul] at hR
    have h2p : (0 : EReal) < ofNat (2 ^ r) := ofNat_pos (pow2_pos_uab r)
    have hc2 := mul_inv_cancel (ne_of_lt h2p).symm
    have hm' := mul_le_mul_of_nonneg_right hR (inv_nonneg (ofNat_nonneg (2 ^ r)))
    grind
  -- Bound `N * ∑ g(v)^2 ≤ (L + 1) * ∑ g(v) ≤ (L + 1) * negBinWeight m r`!
  have h1 : ofNat N * sumRangeR N (fun v => goodWeight k m r L v * goodWeight k m r L v) ≤
      ofNat (L + 1) * sumRangeR N (goodWeight k m r L) := by
    rw [← sumRangeR_mul_left, ← sumRangeR_mul_left]
    apply sumRangeR_le; intro v _
    have hre : ofNat N * (goodWeight k m r L v * goodWeight k m r L v) =
        (ofNat N * goodWeight k m r L v) * goodWeight k m r L v := by grind
    rw [hre]
    exact mul_le_mul_of_nonneg_right (hpt v) (goodWeight_nonneg k m r L v)
  have hsum_le : sumRangeR N (goodWeight k m r L) ≤ negBinWeight m r := by
    unfold goodWeight negBinWeight
    simp only [hmr, ↓reduceIte]
    rw [sumRangeR_mul_left]
    have hle : sumRangeR N (fun v => ofNat (goodLiftCount k m r L v)) ≤ ofNat (binomNat (r - 1) (m - 1)) := by
      have hsum := sumRangeR_goodLiftCount_add_badCount k m r L
      rw [revComps_length_eq_binom hm (by omega : 1 ≤ r)] at hsum
      have hbn : (0 : EReal) ≤ ofNat (badCount m r L) := ofNat_nonneg _
      dsimp only [N]; grind
    have hm' := mul_le_mul_of_nonneg_left hle (inv_nonneg (ofNat_nonneg (2 ^ r)))
    rw [EReal.mul_comm (inv (ofNat (2 ^ r))) (ofNat (binomNat (r - 1) (m - 1)))] at hm'
    exact hm'
  exact le_trans h1 (mul_le_mul_of_nonneg_left hsum_le (ofNat_nonneg (L + 1)))

/-- Unnormalized height-truncated convolution `goodWeight k m r L * shiftedSyrProb k m r` on `ℤ/3^(m + k)ℤ`. -/
noncomputable def goodConv (k m r L u : Nat) : EReal :=
  sumRangeR (3 ^ (m + k)) (fun v =>
    sumRangeR (3 ^ (m + k)) (fun y =>
      if (v + y) % 3 ^ (m + k) = u % 3 ^ (m + k) then
        goodWeight k m r L v * shiftedSyrProb k m r y
      else 0))

theorem goodConv_nonneg (k m r L u : Nat) : 0 ≤ goodConv k m r L u :=
  sumRangeR_nonneg fun _ _ => sumRangeR_nonneg fun _ _ => by
    split
    · exact mul_nonneg (goodWeight_nonneg _ _ _ _ _) (shiftedSyrProb_nonneg _ _ _ _)
    · exact le_refl 0

theorem goodConv_le_liftUnnormConv (k m r L u : Nat) :
    goodConv k m r L u ≤ inv (ofNat (2 ^ r)) * liftUnnormConv k m r u := by
  unfold goodConv liftUnnormConv goodWeight
  rw [← sumRangeR_mul_left]
  apply sumRangeR_le; intro v _
  rw [← sumRangeR_mul_left]
  apply sumRangeR_le; intro y _
  split
  · have hle := ofNat_le_iff.mpr (goodLiftCount_le_liftCount k m r L v)
    have h1 := mul_le_mul_of_nonneg_left hle (inv_nonneg (ofNat_nonneg (2 ^ r)))
    have h2 := mul_le_mul_of_nonneg_right h1 (shiftedSyrProb_nonneg k m r y)
    rw [← EReal.mul_assoc]; exact h2
  · rw [EReal.mul_zero]; exact le_refl 0

theorem goodConv_sum_eq (k m r L : Nat) :
    sumRangeR (3 ^ (m + k)) (goodConv k m r L) =
      sumRangeR (3 ^ (m + k)) (goodWeight k m r L) := by
  let N := 3 ^ (m + k)
  unfold goodConv
  rw [sumRangeR_swap]
  apply sumRangeR_congr; intro v _
  rw [sumRangeR_swap]
  have h1 : sumRangeR N (fun y => sumRangeR N (fun u =>
        if (v + y) % N = u % N then goodWeight k m r L v * shiftedSyrProb k m r y else 0)) =
      sumRangeR N (fun y => goodWeight k m r L v * shiftedSyrProb k m r y) := by
    apply sumRangeR_congr; intro y _
    have hc : sumRangeR N (fun u => if (v + y) % N = u % N then goodWeight k m r L v * shiftedSyrProb k m r y else 0) =
        sumRangeR N (fun u => if u = (v + y) % N then goodWeight k m r L v * shiftedSyrProb k m r y else 0) := by
      apply sumRangeR_congr; intro u hu
      rw [Nat.mod_eq_of_lt hu]
      by_cases he : u = (v + y) % N
      · rw [ite_eq_left_iff.mpr (fun h => absurd he.symm h), ite_eq_left_iff.mpr (fun h => absurd he h)]
      · rw [ite_eq_right_iff.mpr (fun h => absurd h.symm he), ite_eq_right_iff.mpr (fun h => absurd h he)]
    rw [hc, ElemTrig.sumRangeR_ite_eq N _ _ (Nat.mod_lt _ (pow3_pos_uab (m + k)))]
  rw [h1, sumRangeR_mul_left, shiftedSyrProb_sum_one k m r, EReal.mul_one]

theorem dft_goodConv_eq {k m r L : Nat} (hk : 1 ≤ k) (ξ : Nat) :
    dft (3 ^ (m + k)) (goodConv k m r L) ξ =
      dft (3 ^ (m + k)) (goodWeight k m r L) ξ *
        syrFourier k (((inv2ModPow3 k) ^ r * ξ) % 3 ^ k) := by
  let N := 3 ^ (m + k)
  have hN_pos : 0 < N := pow3_pos_uab (m + k)
  have hcongr : dft N (goodConv k m r L) ξ =
      dft N (fun u => sumRangeR N (fun v => sumRangeR N (fun y =>
        if (v + y) % N = u then goodWeight k m r L v * shiftedSyrProb k m r y else 0))) ξ := by
    unfold dft goodConv
    apply sumRangeC_congr; intro u hu
    congr 1
    apply sumRangeR_congr; intro v _
    apply sumRangeR_congr; intro y _
    rw [Nat.mod_eq_of_lt hu]
  rw [hcongr, dft_conv hN_pos, dft_shiftedSyrProb_eq hk]

/-- Exact `v3` preservation under multiplication by `(inv2ModPow3 k) ^ r` modulo `3 ^ k` when `v3 ξ < k`. -/
private theorem v3_pow_inv2ModPow3_mul_mod_eq_uab {k r ξ : Nat} (hk : 1 ≤ k) (hξ1 : 1 ≤ ξ) (hv : v3 ξ < k) :
    let η := ((inv2ModPow3 k) ^ r * ξ) % 3 ^ k
    1 ≤ η ∧ v3 η = v3 ξ := by
  let a := (inv2ModPow3 k) ^ r
  change 1 ≤ (a * ξ) % 3 ^ k ∧ v3 ((a * ξ) % 3 ^ k) = v3 ξ
  have ha3 : a % 3 ≠ 0 := by
    dsimp only [a]
    induction r with
    | zero => simp only [Nat.pow_zero]; decide
    | succ r' ih =>
      rw [Nat.pow_succ, Nat.mul_mod]
      have h1 := inv2ModPow3_not_dvd3 hk
      have hc1 : inv2ModPow3 k ^ r' % 3 = 1 ∨ inv2ModPow3 k ^ r' % 3 = 2 := by
        have := Nat.mod_lt (inv2ModPow3 k ^ r') (by decide : 0 < 3); omega
      have hc2 : inv2ModPow3 k % 3 = 1 ∨ inv2ModPow3 k % 3 = 2 := by
        have := Nat.mod_lt (inv2ModPow3 k) (by decide : 0 < 3); omega
      rcases hc1 with hc1 | hc1 <;> rcases hc2 with hc2 | hc2 <;> rw [hc1, hc2] <;> decide
  have hdvd_pow3_mul : ∀ j x, 3 ^ j ∣ a * x ↔ 3 ^ j ∣ x := by
    intro j
    induction j with
    | zero => intro x; simp only [Nat.pow_zero, Nat.one_dvd]
    | succ j' ih =>
      intro x; constructor
      · intro h
        have h3dvd : 3 ∣ a * x := Nat.dvd_trans ⟨3 ^ j', by rw [Nat.pow_succ, Nat.mul_comm]⟩ h
        have hx3 : x % 3 = 0 := by
          have hm : (a * x) % 3 = 0 := Nat.mod_eq_zero_of_dvd h3dvd
          rw [Nat.mul_mod] at hm
          have hc1 : a % 3 = 1 ∨ a % 3 = 2 := by have := Nat.mod_lt a (by decide : 0 < 3); omega
          have hc2 : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by have := Nat.mod_lt x (by decide : 0 < 3); omega
          rcases hc1 with hc1 | hc1 <;> rcases hc2 with hc2 | hc2 | hc2
          all_goals rw [hc1, hc2] at hm
          all_goals try exact hc2
          all_goals exact absurd hm (by decide)
        have hx_eq : x = 3 * (x / 3) := by omega
        have h1 : 3 * 3 ^ j' ∣ 3 * (a * (x / 3)) := by
          rw [show 3 * 3 ^ j' = 3 ^ (j' + 1) by rw [Nat.pow_succ, Nat.mul_comm],
              show 3 * (a * (x / 3)) = a * (3 * (x / 3)) by ac_rfl, ← hx_eq]; exact h
        rcases (ih (x / 3)).mp (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3) h1) with ⟨t, ht⟩
        exact ⟨t, by rw [hx_eq, ht, Nat.pow_succ]; ac_rfl⟩
      · intro h; exact Nat.dvd_trans h ⟨a, by rw [Nat.mul_comm]⟩
  have hdvd_mod : ∀ j, j ≤ k → (3 ^ j ∣ (a * ξ) % 3 ^ k ↔ 3 ^ j ∣ ξ) := by
    intro j hj
    have h3j : 3 ^ j ∣ 3 ^ k := ⟨3 ^ (k - j), by rw [← Nat.pow_add, show j + (k - j) = k by omega]⟩
    have hiff1 : 3 ^ j ∣ (a * ξ) % 3 ^ k ↔ 3 ^ j ∣ a * ξ := by
      rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, Nat.mod_mod_of_dvd _ h3j]
    exact hiff1.trans (hdvd_pow3_mul j ξ)
  obtain ⟨hfact, hfree3⟩ := mul_pow3_v3_free3 hξ1
  have hη_pos : 1 ≤ (a * ξ) % 3 ^ k := by
    apply Classical.byContradiction; intro h0
    have hd2 : 3 ^ k ∣ ξ := (hdvd_mod k (Nat.le_refl _)).mp (Nat.dvd_of_mod_eq_zero (by rw [Nat.mod_mod]; omega))
    have hd3 : 3 ^ (v3 ξ + 1) ∣ ξ := Nat.dvd_trans
      ⟨3 ^ (k - (v3 ξ + 1)), by rw [← Nat.pow_add, show v3 ξ + 1 + (k - (v3 ξ + 1)) = k by omega]⟩ hd2
    have hd4 : 3 ^ v3 ξ * 3 ∣ 3 ^ v3 ξ * free3 ξ := by rw [← Nat.pow_succ, hfact]; exact hd3
    rcases Nat.dvd_of_mul_dvd_mul_left (pow3_pos_uab _) hd4 with ⟨s, hs⟩; rw [hs] at hfree3; omega
  refine ⟨hη_pos, ?_⟩
  obtain ⟨hfact', hfree3'⟩ := mul_pow3_v3_free3 hη_pos
  have hv'_lt : v3 ((a * ξ) % 3 ^ k) < k := by
    have hfp : 1 ≤ free3 ((a * ξ) % 3 ^ k) := by
      by_cases h0 : free3 ((a * ξ) % 3 ^ k) = 0
      · rw [h0, Nat.mul_zero] at hfact'; omega
      · omega
    have hle : 3 ^ v3 ((a * ξ) % 3 ^ k) ≤ (a * ξ) % 3 ^ k :=
      calc 3 ^ v3 ((a * ξ) % 3 ^ k) ≤ 3 ^ v3 ((a * ξ) % 3 ^ k) * free3 ((a * ξ) % 3 ^ k) := Nat.le_mul_of_pos_right _ hfp
        _ = (a * ξ) % 3 ^ k := hfact'
    have hlt : (a * ξ) % 3 ^ k < 3 ^ k := Nat.mod_lt _ (pow3_pos_uab k)
    by_cases hge : k ≤ v3 ((a * ξ) % 3 ^ k)
    · have := Nat.pow_le_pow_right (by decide : 1 ≤ 3) hge; omega
    · omega
  apply Classical.byContradiction; intro hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hd1 : 3 ^ (v3 ((a * ξ) % 3 ^ k) + 1) ∣ ξ :=
      Nat.dvd_trans ⟨3 ^ (v3 ξ - (v3 ((a * ξ) % 3 ^ k) + 1)), by
        rw [← Nat.pow_add, show v3 ((a * ξ) % 3 ^ k) + 1 + (v3 ξ - (v3 ((a * ξ) % 3 ^ k) + 1)) = v3 ξ by omega]⟩
        ⟨free3 ξ, hfact.symm⟩
    have hd2 := (hdvd_mod (v3 ((a * ξ) % 3 ^ k) + 1) (by omega)).mpr hd1
    have hd3 : 3 ^ v3 ((a * ξ) % 3 ^ k) * 3 ∣ 3 ^ v3 ((a * ξ) % 3 ^ k) * free3 ((a * ξ) % 3 ^ k) := by
      rw [← Nat.pow_succ, hfact']; exact hd2
    rcases Nat.dvd_of_mul_dvd_mul_left (pow3_pos_uab _) hd3 with ⟨s, hs⟩; rw [hs] at hfree3'; omega
  · have hd1 : 3 ^ (v3 ξ + 1) ∣ (a * ξ) % 3 ^ k :=
      Nat.dvd_trans ⟨3 ^ (v3 ((a * ξ) % 3 ^ k) - (v3 ξ + 1)), by
        rw [← Nat.pow_add, show v3 ξ + 1 + (v3 ((a * ξ) % 3 ^ k) - (v3 ξ + 1)) = v3 ((a * ξ) % 3 ^ k) by omega]⟩
        ⟨free3 ((a * ξ) % 3 ^ k), hfact'.symm⟩
    have hd2 := (hdvd_mod (v3 ξ + 1) (by omega)).mp hd1
    have hd3 : 3 ^ v3 ξ * 3 ∣ 3 ^ v3 ξ * free3 ξ := by rw [← Nat.pow_succ, hfact]; exact hd2
    rcases Nat.dvd_of_mul_dvd_mul_left (pow3_pos_uab _) hd3 with ⟨s, hs⟩; rw [hs] at hfree3; omega

/-- **HEADLINE LEMMA 4 (`syrTV_le_height_trunc_quasipoly`)**:
    Closed-form 3-term master inequality for `syrTV (m + d) (m + 2 * d)` powered by
    height-truncated 2-adic injectivity pigeonhole + `syrFourier_quasipoly_decay_unconditional`! -/
theorem syrTV_le_height_trunc_quasipoly :
    ∃ C_f : EReal, 0 < C_f ∧
      ∀ m d L : Nat, 1 ≤ d → 60 * d ≤ m → 1 ≤ L →
        syrTV (m + d) (m + 2 * d) ≤
          ofNat 18 * (ofNat 3125 / ofNat 3456) ^ (m / 3) +
          ofNat 2 * (ofNat m / (ofNat 3 * ofNat L)) +
          rpow (C_f * eexp (-((1 : EReal) / ofNat 1000000 * eln (ofNat d) * eln (ofNat d))) *
                ofNat m * ofNat (L + 1)) ((1 : EReal) / 2) := by
  obtain ⟨C_f, hCf_pos, hprim⟩ := syrFourier_quasipoly_decay_unconditional
  refine ⟨C_f, hCf_pos, fun m d L hd h60d hL => ?_⟩
  let k := 2 * d
  let N := 3 ^ (m + k)
  let M := 3 ^ (m + d)
  let D3 := 3 ^ d
  let Rlo := 5 * m / 3
  let Rhi := 5 * m / 2
  have hm1 : 1 ≤ m := by omega
  have hk1 : 1 ≤ k := by dsimp only [k]; omega
  have h30k : 30 * k ≤ m := by dsimp only [k]; omega
  have hN_pos : 0 < N := pow3_pos_uab (m + k)
  have hN_eq : N = D3 * M := by dsimp only [N, D3, M, k]; rw [← Nat.pow_add, show d + (m + d) = m + 2 * d by omega]
  have hRlo_le : Rlo ≤ Rhi := by dsimp only [Rlo, Rhi]; omega
  let c0 : EReal := 1 / ofNat 1000000
  let E_d : EReal := eexp (-(c0 * eln (ofNat d) * eln (ofNat d)))
  have hc0_pos : 0 < c0 := div_pos zero_lt_one (ofNat_pos (by decide))
  have hEd_pos : 0 < E_d := eexp_pos _
  -- Step 1: Per-`r` squared projection-TV bound using `tv_proj_sq_le_sum_high_dft` + `parseval_goodWeight_le`!
  have hsingle_sq : ∀ i, i < Rhi - Rlo →
      let r := Rlo + 1 + i
      let tv_r := sumRangeR N (fun u => (goodConv k m r L u - projProb m d (goodConv k m r L) u).abs)
      tv_r * tv_r ≤ C_f * E_d * ofNat (L + 1) * negBinWeight m r := by
    intro i _
    dsimp only
    let r := Rlo + 1 + i
    have hr_gt : 5 * m / 3 < r := by dsimp only [r, Rlo]; omega
    have htv_sq := tv_proj_sq_le_sum_high_dft m d (goodConv k m r L)
    have hsum_le : sumRangeR N (fun ξ => if 3 ^ d ∣ ξ then 0 else normSq (dft N (goodConv k m r L) ξ)) ≤
        (C_f * E_d) * sumRangeR N (fun ξ => normSq (dft N (goodWeight k m r L) ξ)) := by
      rw [← sumRangeR_mul_left]
      apply sumRangeR_le; intro ξ _
      by_cases hdvd : 3 ^ d ∣ ξ
      · simp only [hdvd, ↓reduceIte]
        exact mul_nonneg (mul_nonneg (le_of_lt hCf_pos) (le_of_lt hEd_pos)) (normSq_nonneg _)
      · simp only [hdvd, ↓reduceIte]
        have hξ1 : 1 ≤ ξ := by
          by_cases h0 : ξ = 0
          · subst h0; exact absurd (Nat.dvd_zero _) hdvd
          · omega
        have hv_lt_d : v3 ξ < d := by
          obtain ⟨hfact, _⟩ := mul_pow3_v3_free3 hξ1
          by_cases hge : d ≤ v3 ξ
          · exfalso
            exact hdvd (Nat.dvd_trans ⟨3 ^ (v3 ξ - d), by rw [← Nat.pow_add, show d + (v3 ξ - d) = v3 ξ by omega]⟩
              ⟨free3 ξ, hfact.symm⟩)
          · omega
        obtain ⟨hη1, hvη⟩ := v3_pow_inv2ModPow3_mul_mod_eq_uab (r := r) hk1 hξ1 (by dsimp only [k]; omega)
        let η := ((inv2ModPow3 k) ^ r * ξ) % 3 ^ k
        obtain ⟨hfactη, hfreeη⟩ := mul_pow3_v3_free3 hη1
        have hkv_ge_d : d ≤ k - v3 η := by rw [hvη]; dsimp only [k]; omega
        have hsyr_eq : syrFourier k η = syrFourier (k - v3 η) (free3 η) := by
          have hk_eq : (k - v3 η) + v3 η = k := by rw [hvη]; dsimp only [k]; omega
          have hfactη' : 3 ^ v3 η * free3 η = η := hfactη
          have h1 := syrFourier_mul_pow3 (k - v3 η) (v3 η) (free3 η)
          rw [hk_eq, hfactη'] at h1
          exact h1
        have hsyr_bd : normSq (syrFourier k η) ≤ C_f * E_d := by
          rw [hsyr_eq]
          have h1 := hprim (k - v3 η) (by omega) (free3 η) hfreeη
          refine le_trans h1 ?_
          apply mul_le_mul_of_nonneg_left _ (le_of_lt hCf_pos)
          apply eexp_mono
          have hln_le : eln (ofNat d) ≤ eln (ofNat (k - v3 η)) :=
            eln_mono (ofNat_pos hd) (ofNat_le_iff.mpr hkv_ge_d)
          have hln_nn : 0 ≤ eln (ofNat d) := by
            have h1 := eln_mono zero_lt_one (ofNat_le_iff.mpr hd)
            rwa [eln_one] at h1
          have hsq : eln (ofNat d) * eln (ofNat d) ≤ eln (ofNat (k - v3 η)) * eln (ofNat (k - v3 η)) :=
            mul_le_mul hln_le hln_le hln_nn (le_trans hln_nn hln_le)
          have hm := mul_le_mul_of_nonneg_left hsq (le_of_lt hc0_pos)
          dsimp only [c0] at hm ⊢; grind
        rw [dft_goodConv_eq hk1 ξ, normSq_mul]
        have hm1 := mul_le_mul_of_nonneg_right hsyr_bd (normSq_nonneg (dft N (goodWeight k m r L) ξ))
        rwa [EReal.mul_comm (normSq (syrFourier k η))] at hm1
    have hparse := parseval_goodWeight_le (L := L) hm1 h30k hr_gt
    have hcomb := le_trans (le_trans htv_sq hsum_le)
      (mul_le_mul_of_nonneg_left hparse (mul_nonneg (le_of_lt hCf_pos) (le_of_lt hEd_pos)))
    grind
  -- Step 2: Build `q_good u := ∑_{i < Rhi - Rlo} goodConv k m (Rlo + 1 + i) L u` and dominate `syrProb (m + k)`!
  let q_good : Nat → EReal := fun u => sumRangeR (Rhi - Rlo) (fun i => goodConv k m (Rlo + 1 + i) L u)
  have hq_le_p : ∀ u, u < N → q_good u ≤ syrProb (m + k) u := by
    intro u hu
    have h1 : q_good u ≤ sumRangeR (Rhi - Rlo) (fun i => inv (ofNat (2 ^ (Rlo + 1 + i))) * liftUnnormConv k m (Rlo + 1 + i) u) :=
      sumRangeR_le fun i _ => goodConv_le_liftUnnormConv k m (Rlo + 1 + i) L u
    have h2 : sumRangeR (Rhi - Rlo) (fun i => inv (ofNat (2 ^ (Rlo + 1 + i))) * liftUnnormConv k m (Rlo + 1 + i) u) ≤
        liftConvSum k m Rhi u := by
      unfold liftConvSum
      rw [show Rhi + 1 = (Rlo + 1) + (Rhi - Rlo) by omega, sumRangeR_append_uab (Rlo + 1) (Rhi - Rlo)]
      have hnn : 0 ≤ sumRangeR (Rlo + 1) (fun r => inv (ofNat (2 ^ r)) * liftUnnormConv k m r u) :=
        sumRangeR_nonneg fun r _ => mul_nonneg (inv_nonneg (ofNat_nonneg _)) (liftUnnormConv_nonneg k m r u)
      grind
    have hdom := liftConvSum_le_syrProb k m Rhi u
    rw [Nat.mod_eq_of_lt hu] at hdom
    exact le_trans (le_trans h1 h2) hdom
  -- Step 3: Exact mass of `q_good`: `1 - ∑ q_good ≤ (1 - negBinBandMass m Rlo Rhi) + m / (3 * L)`!
  have hq_sum_ge : negBinBandMass m Rlo Rhi - ofNat m / (ofNat 3 * ofNat L) ≤ sumRangeR N q_good := by
    dsimp only [q_good]
    rw [sumRangeR_swap]
    have hsum_i : ∀ i, i < Rhi - Rlo →
        sumRangeR N (goodConv k m (Rlo + 1 + i) L) +
          inv (ofNat (2 ^ (Rlo + 1 + i))) * ofNat (badCount m (Rlo + 1 + i) L) =
        negBinWeight m (Rlo + 1 + i) := by
      intro i _
      let r := Rlo + 1 + i
      have hmr : m ≤ r := by dsimp only [r, Rlo]; omega
      rw [goodConv_sum_eq k m r L]
      unfold goodWeight negBinWeight
      have hite : (if m ≤ r then ofNat (binomNat (r - 1) (m - 1)) * inv (ofNat (2 ^ r)) else 0) =
          ofNat (binomNat (r - 1) (m - 1)) * inv (ofNat (2 ^ r)) :=
        ite_eq_left_iff.mpr (fun hn => absurd hmr hn)
      rw [hite, sumRangeR_mul_left, ← EReal.mul_add, sumRangeR_goodLiftCount_add_badCount k m r L,
          revComps_length_eq_binom hm1 (by omega : 1 ≤ r), EReal.mul_comm]
    have htot_eq : sumRangeR (Rhi - Rlo) (fun i => sumRangeR N (goodConv k m (Rlo + 1 + i) L)) +
        sumRangeR (Rhi - Rlo) (fun i => inv (ofNat (2 ^ (Rlo + 1 + i))) * ofNat (badCount m (Rlo + 1 + i) L)) =
        negBinBandMass m Rlo Rhi := by
      rw [← sumRangeR_add]
      exact sumRangeR_congr hsum_i
    have hbad := badCount_band_sum_le (m := m) (L := L) (Rlo := Rlo) (Rhi := Rhi) hL hRlo_le
    grind
  -- Step 4: Projection mass preservation and pointwise triangle inequality!
  have hproj_p : ∀ u, u < N → projProb m d (syrProb (m + k)) u = syrProb (m + d) (u % M) / ofNat D3 := by
    intro u _
    unfold projProb
    have hm_eq : m + k = (m + d) + d := by dsimp only [k]; omega
    have hmarg := syrProb_marginal_iter (m + d) d (u % M) (Nat.mod_lt u (pow3_pos_uab (m + d)))
    rw [← hm_eq] at hmarg; rw [hmarg]
  have hp_proj_ge_q : ∀ u, u < N → projProb m d q_good u ≤ projProb m d (syrProb (m + k)) u := by
    intro u _
    unfold projProb
    apply div_le_div_of_nonneg_right _ (ofNat_nonneg D3)
    apply sumRangeR_le; intro j hj
    apply hq_le_p
    have h1 : u % M < M := Nat.mod_lt u (pow3_pos_uab (m + d))
    have h2 : (j + 1) * M ≤ D3 * M := Nat.mul_le_mul_right M (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h2
    dsimp only [N, D3, M, k] at h1 h2 hN_eq ⊢; rw [hN_eq]; omega
  have hsum_proj : ∀ f : Nat → EReal, sumRangeR N (projProb m d f) = sumRangeR N f := by
    intro f
    have hpD : (0 : EReal) < ofNat D3 := ofNat_pos (pow3_pos_uab d)
    have hcD := mul_inv_cancel (ne_of_lt hpD).symm
    rw [hN_eq, sumRangeR_mul_decomp D3 M, sumRangeR_mul_decomp D3 M]
    apply sumRangeR_congr; intro a ha
    have hconst : ∀ j, projProb m d f (a + j * M) = sumRangeR D3 (fun i => f (a + i * M)) / ofNat D3 := fun j => by
      unfold projProb; dsimp only [M, D3] at ha ⊢; simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]
    rw [sumRangeR_congr (fun j _ => hconst j), sumRangeR_const, div_eq_mul_inv]
    clear hprim hsingle_sq hq_le_p hq_sum_ge hproj_p hp_proj_ge_q; grind
  have htv_eq : syrTV (m + d) (m + 2 * d) = sumRangeR N (fun u => (syrProb (m + k) u - projProb m d (syrProb (m + k)) u).abs) := by
    unfold syrTV
    apply sumRangeR_congr; intro u hu
    rw [hproj_p u hu, show m + 2 * d - (m + d) = d by omega]
  have htri_pt : ∀ u, u < N →
      (syrProb (m + k) u - projProb m d (syrProb (m + k)) u).abs ≤
        (q_good u - projProb m d q_good u).abs + (syrProb (m + k) u - q_good u) +
        (projProb m d (syrProb (m + k)) u - projProb m d q_good u) := by
    intro u hu
    have h1 := hq_le_p u hu; have h2 := hp_proj_ge_q u hu
    let p_u := syrProb (m + k) u; let pp_u := projProb m d (syrProb (m + k)) u
    let q_u := q_good u; let pq_u := projProb m d q_good u
    have hdecomp : p_u - pp_u = (q_u - pq_u) + ((p_u - q_u) + (-(pp_u - pq_u))) := by
      clear hprim hsingle_sq hq_le_p hq_sum_ge hproj_p hp_proj_ge_q hsum_proj; grind
    have ht1 : (p_u - pp_u).abs ≤ (q_u - pq_u).abs + ((p_u - q_u).abs + (-(pp_u - pq_u)).abs) := by
      rw [hdecomp]; exact le_trans (abs_add_le _ _) (EReal.add_le_add (le_refl _) (abs_add_le _ _))
    rw [abs_neg, abs_of_nonneg (by clear hprim hsingle_sq hq_le_p hq_sum_ge hproj_p hp_proj_ge_q hsum_proj; grind : 0 ≤ p_u - q_u),
        abs_of_nonneg (by clear hprim hsingle_sq hq_le_p hq_sum_ge hproj_p hp_proj_ge_q hsum_proj; grind : 0 ≤ pp_u - pq_u)] at ht1
    clear hprim hsingle_sq hq_le_p hq_sum_ge hproj_p hp_proj_ge_q hsum_proj; grind
  have hsum_tri := sumRangeR_le htri_pt
  rw [← htv_eq, sumRangeR_add, sumRangeR_add, sumRangeR_sub, sumRangeR_sub,
      hsum_proj (syrProb (m + k)), hsum_proj q_good, syrProb_sum_one (m + k)] at hsum_tri
  -- Step 5: Bound `∑_u |q_good u - projProb q_good u| ≤ √(C_f * E_d * m * (L + 1))` via 1 Cauchy-Schwarz over `r`!
  have hq_tv_le : sumRangeR N (fun u => (q_good u - projProb m d q_good u).abs) ≤
      rpow (C_f * E_d * ofNat m * ofNat (L + 1)) ((1 : EReal) / 2) := by
    have hlin_proj : ∀ u, projProb m d q_good u =
        sumRangeR (Rhi - Rlo) (fun i => projProb m d (goodConv k m (Rlo + 1 + i) L) u) := by
      intro u; unfold projProb; dsimp only [q_good]
      rw [sumRangeR_swap]; simp only [div_eq_mul_inv]; rw [sumRangeR_mul_right]
    have habs_sum : ∀ n (g : Nat → EReal), (sumRangeR n g).abs ≤ sumRangeR n (fun j => (g j).abs) := by
      intro n g; induction n with
      | zero => rw [sumRangeR_zero, sumRangeR_zero, abs_of_nonneg (le_refl 0)]; exact le_refl 0
      | succ n ih => rw [sumRangeR_succ, sumRangeR_succ]; exact le_trans (abs_add_le _ _) (EReal.add_le_add ih (le_refl _))
    have hsubadd : sumRangeR N (fun u => (q_good u - projProb m d q_good u).abs) ≤
        sumRangeR (Rhi - Rlo) (fun i =>
          sumRangeR N (fun u => (goodConv k m (Rlo + 1 + i) L u - projProb m d (goodConv k m (Rlo + 1 + i) L) u).abs)) := by
      refine le_trans (sumRangeR_le fun u _ => ?_) (by rw [sumRangeR_swap]; exact le_refl _)
      rw [hlin_proj u]; dsimp only [q_good]; rw [← sumRangeR_sub]; exact habs_sum _ _
    let S_good := sumRangeR (Rhi - Rlo) (fun i =>
      sumRangeR N (fun u => (goodConv k m (Rlo + 1 + i) L u - projProb m d (goodConv k m (Rlo + 1 + i) L) u).abs))
    have hcs := sumRangeR_cauchy_schwarz (Rhi - Rlo) (fun _ => (1 : EReal)) (fun i =>
      sumRangeR N (fun u => (goodConv k m (Rlo + 1 + i) L u - projProb m d (goodConv k m (Rlo + 1 + i) L) u).abs))
    rw [sumRangeR_congr (fun _ _ => EReal.one_mul _),
        sumRangeR_congr (fun _ _ => EReal.mul_one 1), sumRangeR_const, EReal.mul_one] at hcs
    have hsum_sq : sumRangeR (Rhi - Rlo) (fun i =>
          let tv_r := sumRangeR N (fun u => (goodConv k m (Rlo + 1 + i) L u - projProb m d (goodConv k m (Rlo + 1 + i) L) u).abs)
          tv_r * tv_r) ≤ C_f * E_d * ofNat (L + 1) * negBinBandMass m Rlo Rhi := by
      unfold negBinBandMass
      rw [← sumRangeR_mul_left]
      exact sumRangeR_le hsingle_sq
    have hband_le1 : negBinBandMass m Rlo Rhi ≤ 1 := by
      unfold negBinBandMass
      have h1 : sumRangeR (Rhi - Rlo) (fun i => negBinWeight m (Rlo + 1 + i)) ≤
          sumRangeR (Rhi + 1) (fun r => ofNat ((revComps m r).length) * inv (ofNat (2 ^ r))) := by
        rw [show Rhi + 1 = (Rlo + 1) + (Rhi - Rlo) by omega, sumRangeR_append_uab (Rlo + 1) (Rhi - Rlo)]
        have hnn : 0 ≤ sumRangeR (Rlo + 1) (fun r => ofNat ((revComps m r).length) * inv (ofNat (2 ^ r))) :=
          sumRangeR_nonneg fun r _ => mul_nonneg (ofNat_nonneg _) (inv_nonneg (ofNat_nonneg _))
        have hcon : sumRangeR (Rhi - Rlo) (fun i => negBinWeight m (Rlo + 1 + i)) =
            sumRangeR (Rhi - Rlo) (fun i => ofNat ((revComps m (Rlo + 1 + i)).length) * inv (ofNat (2 ^ (Rlo + 1 + i)))) := by
          apply sumRangeR_congr; intro i _
          unfold negBinWeight
          have hmr : m ≤ Rlo + 1 + i := by dsimp only [Rlo]; omega
          simp only [hmr, ↓reduceIte]
          rw [revComps_length_eq_binom hm1 (by omega : 1 ≤ Rlo + 1 + i)]
        rw [hcon]; grind
      exact le_trans h1 (revComps_prob_sum_le_one m Rhi)
    have hwidth_le : Rhi - Rlo ≤ m := by dsimp only [Rhi, Rlo]; omega
    have hSsq : S_good * S_good ≤ C_f * E_d * ofNat m * ofNat (L + 1) := by
      refine le_trans hcs ?_
      have h1 := mul_le_mul_of_nonneg_left hsum_sq (ofNat_nonneg (Rhi - Rlo))
      have h2 := mul_le_mul_of_nonneg_left hband_le1 (mul_nonneg (mul_nonneg (le_of_lt hCf_pos) (le_of_lt hEd_pos)) (ofNat_nonneg (L + 1)))
      rw [EReal.mul_one] at h2
      have h3 := mul_le_mul (ofNat_le_iff.mpr hwidth_le) h2
        (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hCf_pos) (le_of_lt hEd_pos)) (ofNat_nonneg (L + 1)))
          (sumRangeR_nonneg fun i _ => negBinWeight_nonneg m _))
        (ofNat_nonneg m)
      have hre : ofNat m * (C_f * E_d * ofNat (L + 1)) = C_f * E_d * ofNat m * ofNat (L + 1) := by
        clear hprim hsingle_sq hq_le_p hq_sum_ge hproj_p hp_proj_ge_q hsum_proj hsum_tri hcs hsum_sq h1 h2 h3; grind
      exact le_trans h1 (by rw [← hre]; exact h3)
    have harg_pos : 0 < C_f * E_d * ofNat m * ofNat (L + 1) :=
      mul_pos (mul_pos (mul_pos hCf_pos hEd_pos) (ofNat_pos hm1)) (ofNat_pos (by omega))
    have hrp_pos := rpow_pos (C_f * E_d * ofNat m * ofNat (L + 1)) ((1 : EReal) / 2)
    have hrp_sq := rpow_half_mul_self_uab harg_pos
    exact le_trans hsubadd (sq_le_imp_le_uab hrp_pos (by rw [hrp_sq]; exact hSsq))
  -- Step 6: Combine all three terms using `one_sub_negBinBandMass_le`!
  have hnb := one_sub_negBinBandMass_le hm1
  have h2e : (ofNat 2 : EReal) = 1 + 1 := by rw [← ofNat_one, ← ofNat_add]
  have h18e : (ofNat 18 : EReal) = ofNat 2 * ofNat 9 := by rw [← ofNat_mul]
  rw [h18e]
  have htail_bd : (1 - sumRangeR N q_good) + (1 - sumRangeR N q_good) ≤
      ofNat 2 * ofNat 9 * (ofNat 3125 / ofNat 3456) ^ (m / 3) +
      ofNat 2 * (ofNat m / (ofNat 3 * ofNat L)) := by
    have h1 : 1 - sumRangeR N q_good ≤ (1 - negBinBandMass m Rlo Rhi) + ofNat m / (ofNat 3 * ofNat L) := by
      clear hprim hsingle_sq hq_le_p hproj_p hp_proj_ge_q hsum_proj hsum_tri hq_tv_le hnb; grind
    have h2 : 1 - sumRangeR N q_good ≤ ofNat 9 * (ofNat 3125 / ofNat 3456) ^ (m / 3) + ofNat m / (ofNat 3 * ofNat L) :=
      le_trans h1 (EReal.add_le_add hnb (le_refl _))
    have h3 := EReal.add_le_add h2 h2
    rw [h2e]; clear hprim hsingle_sq hq_le_p hq_sum_ge hproj_p hp_proj_ge_q hsum_proj hsum_tri hq_tv_le hnb h1 h2; grind
  refine le_trans hsum_tri ?_
  have hcomb := EReal.add_le_add htail_bd hq_tv_le
  clear hprim hsingle_sq hq_le_p hq_sum_ge hproj_p hp_proj_ge_q hsum_proj hsum_tri hq_tv_le hnb htail_bd
  grind

/-! ### Part 4: Unconditional Quasi-Polynomial & Super-Polynomial 3-Adic TV Mixing & `DyadicTvSummable` -/

/-- Elementary exponential upper bound on `(3125 / 3456)^k`: `(3125 / 3456)^k ≤ eexp (-(ofNat k / ofNat 11))`! -/
private theorem rho_pow_le_eexp_uab (k : Nat) :
    (ofNat 3125 / ofNat 3456 : EReal) ^ k ≤ eexp (-(ofNat k / ofNat 11)) := by
  have hbase : (ofNat 3125 / ofNat 3456 : EReal) ≤ eexp (-(1 / ofNat 11)) := by
    -- `3125 / 3456 ≤ 10 / 11` and `eexp (1 / 11) ≤ 11 / 10` (from `eln (11 / 10) ≤ 1 / 10`? Wait:
    -- `eln (3456 / 3125) ≥ 1 - 3125 / 3456 = 331 / 3456 ≥ 1 / 11` directly from `eln (3125/3456) ≤ 3125/3456 - 1`!!)
    have hp1 : (0 : EReal) < ofNat 3125 := ofNat_pos (by decide)
    have hp2 : (0 : EReal) < ofNat 3456 := ofNat_pos (by decide)
    have hp11 : (0 : EReal) < ofNat 11 := ofNat_pos (by decide)
    have hr_pos : (0 : EReal) < ofNat 3125 / ofNat 3456 := div_pos hp1 hp2
    have hln := eln_le_sub_one hr_pos
    have hsub : ofNat 3125 / ofNat 3456 - 1 ≤ -(1 / ofNat 11) := by
      have hc2 := mul_inv_cancel (ne_of_lt hp2).symm
      have hc11 := mul_inv_cancel (ne_of_lt hp11).symm
      have hnat : ofNat 3125 * ofNat 11 + ofNat 3456 ≤ ofNat 3456 * ofNat 11 := by
        rw [← ofNat_mul, ← ofNat_add, ← ofNat_mul]; exact ofNat_le_iff.mpr (by decide)
      have hm := mul_le_mul_of_nonneg_right hnat (mul_nonneg (inv_nonneg (ofNat_nonneg 3456)) (inv_nonneg (ofNat_nonneg 11)))
      have hL : (ofNat 3125 * ofNat 11 + ofNat 3456) * (inv (ofNat 3456) * inv (ofNat 11)) =
          ofNat 3125 * inv (ofNat 3456) + inv (ofNat 11) := by
        clear hln hnat hm; grind
      have hR : (ofNat 3456 * ofNat 11) * (inv (ofNat 3456) * inv (ofNat 11)) = 1 := by
        clear hln hnat hm hL; grind
      rw [hL, hR] at hm
      simp only [div_eq_mul_inv]; clear hln hnat hL hR; grind
    have he := eexp_mono (le_trans hln hsub)
    rwa [eexp_eln hr_pos] at he
  have h1 := pow_mono_uab (div_nonneg (ofNat_nonneg _) (ofNat_nonneg _)) hbase k
  rw [eexp_pow_nat_uab] at h1
  have heq : ofNat k * -(1 / ofNat 11) = -(ofNat k / ofNat 11) := by simp only [div_eq_mul_inv]; grind
  rwa [heq] at h1

/-- Elementary `Nat` exponential-vs-quadratic domination: `20 ≤ b → 66 * (b * b) ≤ 2 ^ b`! -/
private theorem sixtySix_sq_le_pow2 : ∀ b, 20 ≤ b → 66 * (b * b) ≤ 2 ^ b := by
  intro b
  induction b with
  | zero => intro h; omega
  | succ b ih =>
    intro hb
    by_cases h20 : b < 20
    · have hb20 : b = 19 := by omega
      subst hb20; decide
    · have hih := ih (by omega)
      rw [Nat.pow_succ]
      have hsq : (b + 1) * (b + 1) ≤ 2 * (b * b) := by
        have h1 : (b + 1) * (b + 1) = b * b + 2 * b + 1 := by grind
        have h2 : 2 * b + 1 ≤ b * b := by
          have : 3 * b ≤ b * b := Nat.mul_le_mul_right b (by omega : 3 ≤ b)
          omega
        omega
      omega

/-- Helper: trivial bound `syrTV a b ≤ 2` for ALL `a ≤ b`! -/
private theorem syrTV_le_two_uab {a b : Nat} (hab : a ≤ b) : syrTV a b ≤ 2 := by
  unfold syrTV
  have htri : ∀ u, u < 3 ^ b →
      (syrProb b u - syrProb a (u % 3 ^ a) / ofNat (3 ^ (b - a))).abs ≤
        syrProb b u + syrProb a (u % 3 ^ a) / ofNat (3 ^ (b - a)) := by
    intro u _
    have h1 := syrProb_nonneg b u
    have h2 := div_nonneg (syrProb_nonneg a (u % 3 ^ a)) (ofNat_nonneg (3 ^ (b - a)))
    exact le_trans (abs_add_le _ _) (by
      change (syrProb b u).abs + (-(syrProb a (u % 3 ^ a) / ofNat (3 ^ (b - a)))).abs ≤ _
      rw [abs_neg, abs_of_nonneg h1, abs_of_nonneg h2]; exact le_refl _)
  refine le_trans (sumRangeR_le htri) ?_
  rw [sumRangeR_add, syrProb_sum_one b]
  have hsum2 : sumRangeR (3 ^ b) (fun u => syrProb a (u % 3 ^ a) / ofNat (3 ^ (b - a))) = 1 := by
    have hpow : 3 ^ b = 3 ^ (b - a) * 3 ^ a := by rw [← Nat.pow_add, show b - a + a = b by omega]
    rw [hpow, sumRangeR_mul_decomp (3 ^ (b - a)) (3 ^ a)]
    have hinner : ∀ x, x < 3 ^ a →
        sumRangeR (3 ^ (b - a)) (fun t => syrProb a ((x + t * 3 ^ a) % 3 ^ a) / ofNat (3 ^ (b - a))) =
          syrProb a x := by
      intro x hx
      have hcongr : sumRangeR (3 ^ (b - a)) (fun t => syrProb a ((x + t * 3 ^ a) % 3 ^ a) / ofNat (3 ^ (b - a))) =
          sumRangeR (3 ^ (b - a)) (fun _ => syrProb a x / ofNat (3 ^ (b - a))) :=
        sumRangeR_congr fun t _ => by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx]
      rw [hcongr, sumRangeR_const]
      have hp : (0 : EReal) < ofNat (3 ^ (b - a)) := ofNat_pos (pow3_pos_uab (b - a))
      have hc := mul_inv_cancel (ne_of_lt hp).symm
      rw [div_eq_mul_inv]; grind
    rw [sumRangeR_congr hinner, syrProb_sum_one a]
  rw [hsum2]; grind

/-- **HEADLINE THEOREM 1 (`syrTV_quasipoly_decay_unconditional`)**:
    UNCONDITIONAL QUASI-POLYNOMIAL 3-ADIC TOTAL-VARIATION MIXING OF THE SYRACUSE MEASURE!
    There exist explicit constants `C > 0` and `c = 1 / 256000000 > 0` such that for ALL `m ≥ 2`:
      `syrTV m (2 * m) ≤ C * exp(-(c * (ln m)^2))`. -/
theorem syrTV_quasipoly_decay_unconditional :
    ∃ C c : EReal, 0 < C ∧ 0 < c ∧
      ∀ m : Nat, 2 ≤ m →
        syrTV m (2 * m) ≤ C * eexp (-(c * eln (ofNat m) * eln (ofNat m))) := by
  obtain ⟨C_f, hCf_pos, hmaster⟩ := syrTV_le_height_trunc_quasipoly
  let c_tv : EReal := 1 / ofNat 256000000
  have hctv_pos : 0 < c_tv := div_pos zero_lt_one (ofNat_pos (by decide))
  let B0 : Nat := 100000000
  let C_step : EReal := ofNat 18 + 1 + rpow C_f ((1 : EReal) / 2)
  have hCstep_pos : 0 < C_step := by
    have hr := rpow_pos C_f ((1 : EReal) / 2)
    have h18 : (0 : EReal) ≤ ofNat 18 := ofNat_nonneg 18
    dsimp only [C_step]; grind
  let C_small : EReal := ofNat 2 * eexp (c_tv * ofNat (B0 + 16) * ofNat (B0 + 16))
  have hCsmall_pos : 0 < C_small := mul_pos (ofNat_pos (by decide)) (eexp_pos _)
  let C_tot : EReal := C_small + ofNat 242 * C_step
  have hCtot_pos : 0 < C_tot := add_pos_uab hCsmall_pos (mul_pos (ofNat_pos (by decide)) hCstep_pos)
  refine ⟨C_tot, c_tv, hCtot_pos, hctv_pos, fun m hm2 => ?_⟩
  let d := m / 240
  let b := bitLenNat d
  by_cases hsmall : b < B0
  · -- Small regime `b < B0`: `m < 2^(B0 + 9)`, so `syrTV m (2 * m) ≤ 2 ≤ C_small * eexp(...)`!
    have hm_lt : m < 2 ^ (B0 + 9) := by
      have hd_lt : d < 2 ^ b := lt_pow2_bitLenNat d
      have h2b_le : 2 ^ b ≤ 2 ^ B0 := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
      have h256 : 2 ^ (B0 + 9) = 2 ^ B0 * 512 := by rw [Nat.pow_add]
      have hdm := Nat.div_add_mod m 240
      have hrem : m % 240 < 240 := Nat.mod_lt m (by decide)
      have hm_le : m ≤ 240 * d + 239 := by dsimp only [d]; omega
      have h1 : 240 * d + 239 < 512 * 2 ^ B0 := by omega
      rw [h256, Nat.mul_comm (2 ^ B0) 512]; exact Nat.lt_of_le_of_lt hm_le h1
    have hln_le : eln (ofNat m) ≤ ofNat (B0 + 16) := by
      have h1 := eln_mono (ofNat_pos (by omega : 0 < m)) (ofNat_le_iff.mpr (Nat.le_of_lt hm_lt))
      have h2 : eln (ofNat (2 ^ (B0 + 9))) ≤ ofNat (B0 + 9) := by
        have hp := ofNat_pow2_le_eexp_uab (B0 + 9)
        have hl := eln_mono (ofNat_pos (pow2_pos_uab (B0 + 9))) hp
        rwa [eln_eexp] at hl
      have h3 : ofNat (B0 + 9) ≤ ofNat (B0 + 16) := ofNat_le_iff.mpr (by omega)
      exact le_trans (le_trans h1 h2) h3
    have hln_nn : 0 ≤ eln (ofNat m) := by
      have h1 := eln_mono zero_lt_one (ofNat_le_iff.mpr (by omega : 1 ≤ m))
      rwa [eln_one] at h1
    have hsq : eln (ofNat m) * eln (ofNat m) ≤ ofNat (B0 + 16) * ofNat (B0 + 16) :=
      mul_le_mul hln_le hln_le hln_nn (le_trans hln_nn hln_le)
    have hmul_le : c_tv * eln (ofNat m) * eln (ofNat m) ≤ c_tv * ofNat (B0 + 16) * ofNat (B0 + 16) := by
      have hm := mul_le_mul_of_nonneg_left hsq (le_of_lt hctv_pos); grind
    have h1 : ofNat 2 ≤ C_small * eexp (-(c_tv * eln (ofNat m) * eln (ofNat m))) := by
      dsimp only [C_small]
      rw [EReal.mul_assoc, ← eexp_add]
      have hexp_nn : 0 ≤ c_tv * ofNat (B0 + 16) * ofNat (B0 + 16) + -(c_tv * eln (ofNat m) * eln (ofNat m)) := by grind
      have he1 : (1 : EReal) ≤ eexp (c_tv * ofNat (B0 + 16) * ofNat (B0 + 16) + -(c_tv * eln (ofNat m) * eln (ofNat m))) := by
        rw [← eexp_zero]; exact eexp_mono hexp_nn
      have hm := mul_le_mul_of_nonneg_left he1 (ofNat_nonneg 2)
      rwa [EReal.mul_one] at hm
    have h2 : C_small * eexp (-(c_tv * eln (ofNat m) * eln (ofNat m))) ≤
        C_tot * eexp (-(c_tv * eln (ofNat m) * eln (ofNat m))) :=
      mul_le_mul_of_nonneg_right (by
        have hnn : 0 ≤ ofNat 242 * C_step := mul_nonneg (ofNat_nonneg 242) (le_of_lt hCstep_pos)
        dsimp only [C_tot]; grind) (le_of_lt (eexp_pos _))
    exact le_trans (syrTV_le_two_uab (by omega : m ≤ 2 * m)) (le_trans h1 h2)
  · -- Large regime `b ≥ B0 = 100000000`!
    have hb_ge : B0 ≤ b := by omega
    have hd_ge1 : 1 ≤ d := by
      by_cases hd0 : d = 0
      · have hb0 : b = 0 := by dsimp only [b]; rw [hd0]; exact bitLenNat_zero
        dsimp only [B0] at hb_ge; omega
      · omega
    have h2b_le_d : 2 ^ (b - 1) ≤ d := pow2_bitLenNat_sub_one_le hd_ge1
    have hd_lt_2b : d < 2 ^ b := lt_pow2_bitLenNat d
    -- Pure-`Nat` height cutoff `L = 2 ^ (b * b / 16000000)`!
    let pL : Nat := b * b / 16000000
    let L : Nat := 2 ^ pL
    have hL1 : 1 ≤ L := pow2_pos_uab pL
    -- Bound `(b - 1)^2` and `pL` once and for all!
    have hln_d_ge : ofNat (b - 1) / ofNat 2 ≤ eln (ofNat d) := by
      have h1 := eln_mono (ofNat_pos (pow2_pos_uab (b - 1))) (ofNat_le_iff.mpr h2b_le_d)
      have h2 : ofNat (b - 1) / ofNat 2 ≤ eln (ofNat (2 ^ (b - 1))) := by
        have he := eln_mono (eexp_pos _) (eexp_half_le_ofNat_pow2_uab (b - 1))
        rwa [eln_eexp] at he
      exact le_trans h2 h1
    have hln_m_le_2b : eln (ofNat m) ≤ ofNat (2 * b) := by
      have hm_lt : m < 2 ^ (b + 9) := by
        have h256 : 2 ^ (b + 9) = 2 ^ b * 512 := by rw [Nat.pow_add]
        have hdm := Nat.div_add_mod m 240
        have hrem : m % 240 < 240 := Nat.mod_lt m (by decide)
        have hm_le : m ≤ 240 * d + 239 := by dsimp only [d]; omega
        rw [h256, Nat.mul_comm (2 ^ b) 512]; omega
      have h1 := eln_mono (ofNat_pos (by omega : 0 < m)) (ofNat_le_iff.mpr (Nat.le_of_lt hm_lt))
      have h2 : eln (ofNat (2 ^ (b + 9))) ≤ ofNat (b + 9) := by
        have hl := eln_mono (ofNat_pos (pow2_pos_uab (b + 9))) (ofNat_pow2_le_eexp_uab (b + 9))
        rwa [eln_eexp] at hl
      have h3 : ofNat (b + 9) ≤ ofNat (2 * b) := ofNat_le_iff.mpr (by dsimp only [B0] at hb_ge; omega)
      exact le_trans (le_trans h1 h2) h3
    have hE_target : eexp (-(ofNat (b * b) / ofNat 64000000)) ≤ eexp (-(c_tv * eln (ofNat m) * eln (ofNat m))) := by
      apply eexp_mono
      have hln_nn : 0 ≤ eln (ofNat m) := by
        have h1 := eln_mono zero_lt_one (ofNat_le_iff.mpr (by omega : 1 ≤ m))
        rwa [eln_one] at h1
      have hsq : eln (ofNat m) * eln (ofNat m) ≤ ofNat (2 * b) * ofNat (2 * b) :=
        mul_le_mul hln_m_le_2b hln_m_le_2b hln_nn (le_trans hln_nn hln_m_le_2b)
      have h4b : ofNat (2 * b) * ofNat (2 * b) = ofNat 4 * ofNat (b * b) := by
        rw [← ofNat_mul, ← ofNat_mul]; congr 1; ac_rfl
      rw [h4b] at hsq
      have hle := mul_le_mul_of_nonneg_left hsq (le_of_lt hctv_pos)
      have h256 : (ofNat 256000000 : EReal) = ofNat 4 * ofNat 64000000 := by rw [← ofNat_mul]
      have hp4 : (0 : EReal) < ofNat 4 := ofNat_pos (by decide)
      have hc4 := mul_inv_cancel (ne_of_lt hp4).symm
      have hR_eq : c_tv * (ofNat 4 * ofNat (b * b)) = ofNat (b * b) / ofNat 64000000 := by
        dsimp only [c_tv]; simp only [div_eq_mul_inv]; rw [h256, inv_mul_rev]
        clear hmaster hln_d_ge hln_m_le_2b hln_nn hsq hle; grind
      rw [hR_eq] at hle
      clear hmaster hln_d_ge hln_m_le_2b hln_nn hsq hR_eq; grind
    -- Step bound for ANY `x ∈ [m, 2 * m]`: `syrTV x (x + d) ≤ C_step * eexp (-(b^2 / 64000000))`!
    have hstep_bd : ∀ x, m ≤ x → x ≤ 2 * m →
        syrTV x (x + d) ≤ C_step * eexp (-(ofNat (b * b) / ofNat 64000000)) := by
      intro x hx_lo hx_hi
      let m' := x - d
      have hm'_ge : m / 2 ≤ m' := by
        have : d ≤ m / 2 := by dsimp only [d]; omega
        dsimp only [m']; omega
      have h60d_m' : 60 * d ≤ m' := by
        have h1 : 240 * d ≤ m := Nat.mul_div_le m 240
        dsimp only [m']; omega
      have hmd : m' + d = x := by dsimp only [m']; omega
      have hm2d : m' + 2 * d = x + d := by dsimp only [m']; omega
      have hm'_lt : m' < 2 ^ (b + 10) := by
        have h256 : 2 ^ (b + 9) = 2 ^ b * 512 := by rw [Nat.pow_add]
        have hdm := Nat.div_add_mod m 240
        have hrem : m % 240 < 240 := Nat.mod_lt m (by decide)
        have hm_le : m ≤ 240 * d + 239 := by dsimp only [d]; omega
        have hm_lt : m < 2 ^ (b + 9) := by rw [h256, Nat.mul_comm (2 ^ b) 512]; omega
        rw [show b + 10 = (b + 9) + 1 by omega, Nat.pow_succ]; dsimp only [m']; omega
      have hm'_eexp : (ofNat m' : EReal) ≤ eexp (ofNat (b + 10)) :=
        le_trans (ofNat_le_iff.mpr (Nat.le_of_lt hm'_lt)) (ofNat_pow2_le_eexp_uab (b + 10))
      have hmst := hmaster m' d L hd_ge1 h60d_m' hL1
      rw [hmd, hm2d] at hmst
      refine le_trans hmst ?_
      -- Term 1: `18 * (3125/3456)^(m'/3) ≤ 18 * eexp (-(b^2 / 64000000))`!
      have hT1 : ofNat 18 * (ofNat 3125 / ofNat 3456) ^ (m' / 3) ≤
          ofNat 18 * eexp (-(ofNat (b * b) / ofNat 64000000)) := by
        apply mul_le_mul_of_nonneg_left _ (ofNat_nonneg 18)
        refine le_trans (rho_pow_le_eexp_uab (m' / 3)) (eexp_mono ?_)
        have hm'_ge_2b : 2 ^ b ≤ m' := by
          have h1 : 60 * 2 ^ (b - 1) ≤ m' := Nat.le_trans (Nat.mul_le_mul_left 60 h2b_le_d) h60d_m'
          have h2 : 2 ^ b = 2 * 2 ^ (b - 1) := by
            conv => lhs; rw [show b = (b - 1) + 1 by dsimp only [B0] at hb_ge; omega, Nat.pow_succ, Nat.mul_comm]
          omega
        have h66 := sixtySix_sq_le_pow2 b (by dsimp only [B0] at hb_ge; omega)
        have hnat2 : b * b * 11 ≤ (m' / 3) * 64000000 := by
          have h33 : 33 * (b * b) ≤ m' := by omega
          have h1 : 11 * (b * b) ≤ m' / 3 := by omega
          have h2 : b * b * 11 ≤ m' / 3 := by rw [Nat.mul_comm]; exact h1
          exact Nat.le_trans h2 (Nat.le_mul_of_pos_right _ (by decide))
        have hR := ofNat_le_iff.mpr hnat2
        rw [ofNat_mul (b * b) 11, ofNat_mul (m' / 3) 64000000] at hR
        have hp11 : (0 : EReal) < ofNat 11 := ofNat_pos (by decide)
        have hp64 : (0 : EReal) < ofNat 64000000 := ofNat_pos (by decide)
        have hc11 := mul_inv_cancel (ne_of_lt hp11).symm
        have hc64 := mul_inv_cancel (ne_of_lt hp64).symm
        have hm := mul_le_mul_of_nonneg_right hR (mul_nonneg (inv_nonneg (ofNat_nonneg 11)) (inv_nonneg (ofNat_nonneg 64000000)))
        have hL_eq : (ofNat (b * b) * ofNat 11) * (inv (ofNat 11) * inv (ofNat 64000000)) =
            ofNat (b * b) / ofNat 64000000 := by
          simp only [div_eq_mul_inv]; clear hmaster hln_d_ge hln_m_le_2b hE_target hmst hR hm; grind
        have hR_eq : (ofNat (m' / 3) * ofNat 64000000) * (inv (ofNat 11) * inv (ofNat 64000000)) =
            ofNat (m' / 3) / ofNat 11 := by
          simp only [div_eq_mul_inv]; clear hmaster hln_d_ge hln_m_le_2b hE_target hmst hR hm hL_eq; grind
        rw [hL_eq, hR_eq] at hm
        clear hmaster hln_d_ge hln_m_le_2b hE_target hmst hR hL_eq hR_eq; grind
      -- Term 2: `2 * (m' / (3 * L)) ≤ 1 * eexp (-(b^2 / 64000000))`!
      have hT2 : ofNat 2 * (ofNat m' / (ofNat 3 * ofNat L)) ≤
          1 * eexp (-(ofNat (b * b) / ofNat 64000000)) := by
        rw [EReal.one_mul]
        have h23 : ofNat 2 * (ofNat m' / (ofNat 3 * ofNat L)) ≤ ofNat m' * inv (ofNat L) := by
          have hp3 : (0 : EReal) < ofNat 3 := ofNat_pos (by decide)
          have hc3 := mul_inv_cancel (ne_of_lt hp3).symm
          have hle23 : (ofNat 2 : EReal) * inv (ofNat 3) ≤ 1 := by
            have h := mul_le_mul_of_nonneg_right (ofNat_le_iff.mpr (by decide : 2 ≤ 3)) (inv_nonneg (ofNat_nonneg 3))
            rwa [hc3] at h
          have hre : ofNat 2 * (ofNat m' / (ofNat 3 * ofNat L)) =
              (ofNat 2 * inv (ofNat 3)) * (ofNat m' * inv (ofNat L)) := by
            simp only [div_eq_mul_inv, inv_mul_rev]; grind
          rw [hre]
          have hm := mul_le_mul_of_nonneg_right hle23 (mul_nonneg (ofNat_nonneg m') (inv_nonneg (ofNat_nonneg L)))
          rwa [EReal.one_mul] at hm
        refine le_trans h23 ?_
        have hL_ge : eexp (ofNat pL / ofNat 2) ≤ ofNat L := eexp_half_le_ofNat_pow2_uab pL
        have hinvL : inv (ofNat L) ≤ eexp (-(ofNat pL / ofNat 2)) := by
          have hcan : eexp (ofNat pL / ofNat 2) * eexp (-(ofNat pL / ofNat 2)) = 1 := by
            rw [← eexp_add, show ofNat pL / ofNat 2 + -(ofNat pL / ofNat 2) = 0 by grind, eexp_zero]
          have hLp : (0 : EReal) < ofNat L := ofNat_pos hL1
          have hcL := mul_inv_cancel (ne_of_lt hLp).symm
          have hm := mul_le_mul_of_nonneg_right hL_ge (mul_nonneg (inv_nonneg (ofNat_nonneg L)) (le_of_lt (eexp_pos (-(ofNat pL / ofNat 2)))))
          grind
        have hprod := mul_le_mul hm'_eexp hinvL (inv_nonneg (ofNat_nonneg L)) (le_of_lt (eexp_pos _))
        rw [← eexp_add] at hprod
        refine le_trans hprod (eexp_mono ?_)
        -- Need `b + 10 - pL / 2 ≤ -(b^2 / 64000000)`!
        have hpL_ge : b * b ≤ 16000000 * pL + 16000000 := by
          have := Nat.div_add_mod (b * b) 16000000
          have := Nat.mod_lt (b * b) (by decide : 0 < 16000000)
          dsimp only [pL]; omega
        have hnat : 64000000 * (b + 10) + b * b ≤ 32000000 * pL := by
          have h64b : 64000000 * (b + 10) + 32000000 ≤ b * b := by
            have h1 : b * (64000000 + 36000000) ≤ b * b := Nat.mul_le_mul_left b (by dsimp only [B0] at hb_ge; omega)
            have h2 : 64000000 * 10 + 32000000 ≤ 36000000 * b := by dsimp only [B0] at hb_ge; omega
            grind
          omega
        have hR := ofNat_le_iff.mpr hnat
        rw [ofNat_add, ofNat_mul 64000000 (b + 10), ofNat_mul 32000000 pL] at hR
        have hp64 : (0 : EReal) < ofNat 64000000 := ofNat_pos (by decide)
        have hp32 : (0 : EReal) < ofNat 32000000 := ofNat_pos (by decide)
        have hc64 := mul_inv_cancel (ne_of_lt hp64).symm
        have hc32 := mul_inv_cancel (ne_of_lt hp32).symm
        have h64_32 : (ofNat 64000000 : EReal) = ofNat 2 * ofNat 32000000 := by rw [← ofNat_mul]
        have hm := mul_le_mul_of_nonneg_right hR (inv_nonneg (ofNat_nonneg 64000000))
        have hL_eq : (ofNat 64000000 * ofNat (b + 10) + ofNat (b * b)) * inv (ofNat 64000000) =
            ofNat (b + 10) + ofNat (b * b) / ofNat 64000000 := by
          simp only [div_eq_mul_inv]; clear hmaster hln_d_ge hln_m_le_2b hE_target hmst hT1 hR hm; grind
        have hR_eq : (ofNat 32000000 * ofNat pL) * inv (ofNat 64000000) = ofNat pL / ofNat 2 := by
          simp only [div_eq_mul_inv]; rw [h64_32, inv_mul_rev]
          clear hmaster hln_d_ge hln_m_le_2b hE_target hmst hT1 hR hm hL_eq; grind
        rw [hL_eq, hR_eq] at hm
        clear hmaster hln_d_ge hln_m_le_2b hE_target hmst hT1 hR hL_eq hR_eq; grind
      -- Term 3: `rpow (C_f * E_d * m' * (L + 1)) (1/2) ≤ rpow C_f (1/2) * eexp (-(b^2 / 64000000))`!
      have hT3 : rpow (C_f * eexp (-((1 : EReal) / ofNat 1000000 * eln (ofNat d) * eln (ofNat d))) *
            ofNat m' * ofNat (L + 1)) ((1 : EReal) / 2) ≤
          rpow C_f ((1 : EReal) / 2) * eexp (-(ofNat (b * b) / ofNat 64000000)) := by
        have harg_le : C_f * eexp (-((1 : EReal) / ofNat 1000000 * eln (ofNat d) * eln (ofNat d))) *
              ofNat m' * ofNat (L + 1) ≤
            C_f * eexp (-(ofNat (b * b) / ofNat 32000000)) := by
          have hL1_le : (ofNat (L + 1) : EReal) ≤ eexp (ofNat (pL + 1)) := by
            have hnat : L + 1 ≤ 2 ^ (pL + 1) := by dsimp only [L]; rw [Nat.pow_succ]; omega
            exact le_trans (ofNat_le_iff.mpr hnat) (ofNat_pow2_le_eexp_uab (pL + 1))
          have hEd_le : eexp (-((1 : EReal) / ofNat 1000000 * eln (ofNat d) * eln (ofNat d))) ≤
              eexp (-(ofNat ((b - 1) * (b - 1)) / ofNat 4000000)) := by
            apply eexp_mono
            have hnn : 0 ≤ ofNat (b - 1) / ofNat 2 := div_nonneg (ofNat_nonneg _) (ofNat_nonneg _)
            have hsq := mul_le_mul hln_d_ge hln_d_ge hnn (le_trans hnn hln_d_ge)
            have h4 : (ofNat (b - 1) / ofNat 2) * (ofNat (b - 1) / ofNat 2) = ofNat ((b - 1) * (b - 1)) / ofNat 4 := by
              rw [ofNat_mul, show (ofNat 4 : EReal) = ofNat 2 * ofNat 2 by rw [← ofNat_mul]]
              simp only [div_eq_mul_inv, inv_mul_rev]
              clear hmaster hln_d_ge hln_m_le_2b hE_target hmst hT1 hT2 hsq; grind
            rw [h4] at hsq
            have hm := mul_le_mul_of_nonneg_left hsq (div_nonneg (le_of_lt zero_lt_one) (ofNat_nonneg 1000000))
            have h4M : (ofNat 4000000 : EReal) = ofNat 1000000 * ofNat 4 := by rw [← ofNat_mul]
            simp only [div_eq_mul_inv] at hm ⊢; rw [h4M, inv_mul_rev]
            clear hmaster hln_d_ge hln_m_le_2b hE_target hmst hT1 hT2 hsq; grind
          have hprod1 : eexp (-((1 : EReal) / ofNat 1000000 * eln (ofNat d) * eln (ofNat d))) *
                ofNat m' * ofNat (L + 1) ≤
              eexp (-(ofNat ((b - 1) * (b - 1)) / ofNat 4000000)) *
                eexp (ofNat (b + 10)) * eexp (ofNat (pL + 1)) := by
            have h1 := mul_le_mul hEd_le hm'_eexp (ofNat_nonneg m') (le_of_lt (eexp_pos _))
            exact mul_le_mul h1 hL1_le (ofNat_nonneg (L + 1)) (mul_nonneg (le_of_lt (eexp_pos _)) (le_of_lt (eexp_pos _)))
          rw [← eexp_add, ← eexp_add] at hprod1
          have hexp_le : -(ofNat ((b - 1) * (b - 1)) / ofNat 4000000) + ofNat (b + 10) + ofNat (pL + 1) ≤
              -(ofNat (b * b) / ofNat 32000000) := by
            have hpL_le : 16000000 * pL ≤ b * b := Nat.mul_div_le (b * b) 16000000
            have hnat : 32000000 * (b + 10) + 32000000 * (pL + 1) + b * b ≤ 8 * ((b - 1) * (b - 1)) := by
              have h1 : 32000000 * (pL + 1) ≤ 2 * (b * b) + 32000000 := by
                rw [Nat.mul_add, Nat.mul_one]; omega
              have h2 : (b - 1) * (b - 1) + 2 * b = b * b + 1 := by
                have hb1 : 1 ≤ b := by dsimp only [B0] at hb_ge; omega
                have hbm : (b - 1) + 1 = b := Nat.sub_add_cancel hb1
                calc (b - 1) * (b - 1) + 2 * b
                    = (b - 1) * (b - 1) + 2 * ((b - 1) + 1) := by rw [hbm]
                  _ = ((b - 1) + 1) * ((b - 1) + 1) + 1 := by
                      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
                  _ = b * b + 1 := by rw [hbm]
              have h4 : 500000000 * b ≤ 5 * (b * b) := by
                have hstep : 100000000 * b ≤ b * b := Nat.mul_le_mul_right b (by dsimp only [B0] at hb_ge; omega)
                have h5 := Nat.mul_le_mul_left 5 hstep
                have h500 : 5 * (100000000 * b) = 500000000 * b := by rw [← Nat.mul_assoc]
                rwa [h500] at h5
              have h5 : 32000000 * (b + 10) + 32000000 + 16 * b ≤ 500000000 * b := by
                dsimp only [B0] at hb_ge; omega
              have hA := Nat.add_le_add_right (Nat.le_trans h5 h4) (3 * (b * b))
              have hB : 32000000 * (b + 10) + 32000000 * (pL + 1) + b * b + 16 * b ≤
                  (32000000 * (b + 10) + 32000000 + 16 * b) + 3 * (b * b) := by
                clear h2 h4 h5 hA hpL_le; omega
              have hC : 5 * (b * b) + 3 * (b * b) = 8 * (b * b) := by
                rw [← Nat.add_mul]
              have hD : 8 * ((b - 1) * (b - 1)) + 16 * b = 8 * (b * b) + 8 := by
                have hmul := congrArg (8 * ·) h2
                rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc 8 2 b] at hmul
                exact hmul
              have hE : 32000000 * (b + 10) + 32000000 * (pL + 1) + b * b + 16 * b ≤ 8 * ((b - 1) * (b - 1)) + 16 * b := by
                have hle := Nat.le_trans hB hA
                rw [hC] at hle
                exact Nat.le_trans hle (Nat.le_trans (Nat.le_add_right _ 8) (Nat.le_of_eq hD.symm))
              exact Nat.le_of_add_le_add_right hE
            have hR := ofNat_le_iff.mpr hnat
            rw [ofNat_add, ofNat_add, ofNat_mul 32000000 (b + 10), ofNat_mul 32000000 (pL + 1),
                ofNat_mul 8 ((b - 1) * (b - 1))] at hR
            have hp32 : (0 : EReal) < ofNat 32000000 := ofNat_pos (by decide)
            have hp8 : (0 : EReal) < ofNat 8 := ofNat_pos (by decide)
            have hc32 := mul_inv_cancel (ne_of_lt hp32).symm
            have hc8 := mul_inv_cancel (ne_of_lt hp8).symm
            have h32_8 : (ofNat 32000000 : EReal) = ofNat 8 * ofNat 4000000 := by rw [← ofNat_mul]
            have hm := mul_le_mul_of_nonneg_right hR (inv_nonneg (ofNat_nonneg 32000000))
            have hL_eq : (ofNat 32000000 * ofNat (b + 10) + ofNat 32000000 * ofNat (pL + 1) + ofNat (b * b)) * inv (ofNat 32000000) =
                ofNat (b + 10) + ofNat (pL + 1) + ofNat (b * b) / ofNat 32000000 := by
              simp only [div_eq_mul_inv]; clear hmaster hln_d_ge hln_m_le_2b hE_target hmst hT1 hT2 hprod1 hR hm; grind
            have hR_eq : (ofNat 8 * ofNat ((b - 1) * (b - 1))) * inv (ofNat 32000000) =
                ofNat ((b - 1) * (b - 1)) / ofNat 4000000 := by
              simp only [div_eq_mul_inv]; rw [h32_8, inv_mul_rev]
              clear hmaster hln_d_ge hln_m_le_2b hE_target hmst hT1 hT2 hprod1 hR hm hL_eq; grind
            rw [hL_eq, hR_eq] at hm
            clear hmaster hln_d_ge hln_m_le_2b hE_target hmst hT1 hT2 hprod1 hR hL_eq hR_eq; grind
          have hfin := le_trans hprod1 (eexp_mono hexp_le)
          have hre : C_f * eexp (-((1 : EReal) / ofNat 1000000 * eln (ofNat d) * eln (ofNat d))) *
                ofNat m' * ofNat (L + 1) =
              C_f * (eexp (-((1 : EReal) / ofNat 1000000 * eln (ofNat d) * eln (ofNat d))) *
                ofNat m' * ofNat (L + 1)) := by
            clear hmaster hln_d_ge hln_m_le_2b hE_target hmst hT1 hT2 hprod1 hexp_le hfin; grind
          rw [hre]; exact mul_le_mul_of_nonneg_left hfin (le_of_lt hCf_pos)
        have harg_pos : 0 < C_f * eexp (-((1 : EReal) / ofNat 1000000 * eln (ofNat d) * eln (ofNat d))) *
            ofNat m' * ofNat (L + 1) :=
          mul_pos (mul_pos (mul_pos hCf_pos (eexp_pos _)) (ofNat_pos (by omega))) (ofNat_pos (by omega))
        have hrp_m := rpow_mono_base harg_pos harg_le half_nonneg_uab
        refine le_trans hrp_m ?_
        let R_rhs := rpow C_f ((1 : EReal) / 2) * eexp (-(ofNat (b * b) / ofNat 64000000))
        have hR_pos : 0 < R_rhs := mul_pos (rpow_pos C_f _) (eexp_pos _)
        have hR_sq : R_rhs * R_rhs = C_f * eexp (-(ofNat (b * b) / ofNat 32000000)) := by
          dsimp only [R_rhs]
          have hre : (rpow C_f ((1 : EReal) / 2) * eexp (-(ofNat (b * b) / ofNat 64000000))) *
              (rpow C_f ((1 : EReal) / 2) * eexp (-(ofNat (b * b) / ofNat 64000000))) =
              (rpow C_f ((1 : EReal) / 2) * rpow C_f ((1 : EReal) / 2)) *
              (eexp (-(ofNat (b * b) / ofNat 64000000)) * eexp (-(ofNat (b * b) / ofNat 64000000))) := by
            clear hmaster hln_d_ge hln_m_le_2b hE_target hmst hT1 hT2 harg_le hrp_m; grind
          rw [hre, rpow_half_mul_self_uab hCf_pos, ← eexp_add]
          congr 2
          have h64_2 : (ofNat 64000000 : EReal) = ofNat 2 * ofNat 32000000 := by rw [← ofNat_mul]
          have hc2 := mul_inv_cancel (ne_of_lt (ofNat_pos (by decide : 0 < 2))).symm
          have h2e : (ofNat 2 : EReal) = 1 + 1 := by rw [← ofNat_one, ← ofNat_add]
          simp only [div_eq_mul_inv]; rw [h64_2, inv_mul_rev]
          clear hmaster hln_d_ge hln_m_le_2b hE_target hmst hT1 hT2 harg_le hrp_m hre; grind
        have hL_sq := rpow_half_mul_self_uab (mul_pos hCf_pos (eexp_pos (-(ofNat (b * b) / ofNat 32000000))))
        exact sq_le_imp_le_uab hR_pos (by rw [hL_sq, hR_sq]; exact le_refl _)
      have hcomb := EReal.add_le_add (EReal.add_le_add hT1 hT2) hT3
      refine le_trans hcomb ?_
      dsimp only [C_step]; clear hmaster hln_d_ge hln_m_le_2b hE_target hmst hT1 hT2 hT3 hcomb; grind
    -- Telescope `syrTV m (2 * m)` in `≤ 242` steps of width `d = m / 240`!
    have hK_cov : 2 * m ≤ m + 242 * d := by
      have hdm := Nat.div_add_mod m 240
      have hrem : m % 240 < 240 := Nat.mod_lt m (by decide)
      have hd_ge240 : 240 ≤ d := by
        have h240 : 240 ≤ 2 ^ (b - 1) :=
          Nat.le_trans (by decide : 240 ≤ 2 ^ 8)
            (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by dsimp only [B0] at hb_ge; omega))
        omega
      dsimp only [d] at hdm hd_ge240 ⊢; omega
    let E_step : EReal := C_step * eexp (-(ofNat (b * b) / ofNat 64000000))
    have hEstep_nn : 0 ≤ E_step := mul_nonneg (le_of_lt hCstep_pos) (le_of_lt (eexp_pos _))
    have htel : ∀ t, t ≤ 242 → syrTV m (min (2 * m) (m + t * d)) ≤ ofNat t * E_step := by
      intro t
      induction t with
      | zero =>
        intro _
        rw [Nat.zero_mul, Nat.add_zero, Nat.min_eq_right (by omega : m ≤ 2 * m), syrTV_self, ofNat_zero, EReal.zero_mul]
        exact le_refl 0
      | succ t ih =>
        intro ht
        have hih := ih (by omega)
        have hsucc_mul : ofNat (t + 1) * E_step = ofNat t * E_step + E_step := by
          rw [ofNat_add, ofNat_one, EReal.add_mul, EReal.one_mul]
        by_cases hdone : 2 * m ≤ m + t * d
        · have hm1 : min (2 * m) (m + t * d) = 2 * m := Nat.min_eq_left hdone
          have hm2 : min (2 * m) (m + (t + 1) * d) = 2 * m := Nat.min_eq_left (by rw [Nat.add_mul, Nat.one_mul]; omega)
          rw [hm1] at hih; rw [hm2, hsucc_mul]
          refine le_trans hih ?_
          clear hmaster hstep_bd ih hih hsucc_mul; grind
        · have hlt : m + t * d < 2 * m := by omega
          have hm1 : min (2 * m) (m + t * d) = m + t * d := Nat.min_eq_right (by omega)
          rw [hm1] at hih
          have htri := syrTV_triangle (a := m) (b := m + t * d) (c := min (2 * m) (m + (t + 1) * d))
            (by omega) (by rw [Nat.add_mul, Nat.one_mul]; omega)
          have hmono := syrTV_mono_right (a := m + t * d) (b := min (2 * m) (m + (t + 1) * d)) (c := m + t * d + d)
            (by rw [Nat.add_mul, Nat.one_mul]; omega) (by rw [Nat.add_mul, Nat.one_mul]; omega)
          have hst : syrTV (m + t * d) (m + t * d + d) ≤ E_step := hstep_bd (m + t * d) (by omega) (by omega)
          rw [hsucc_mul]
          exact le_trans (le_trans htri (EReal.add_le_add (le_refl _) hmono)) (EReal.add_le_add hih hst)
    have hfin := htel 242 (Nat.le_refl _)
    rw [Nat.min_eq_left hK_cov] at hfin
    dsimp only [E_step] at hfin
    rw [← EReal.mul_assoc] at hfin
    have h1 := mul_le_mul_of_nonneg_left hE_target (mul_nonneg (ofNat_nonneg 242) (le_of_lt hCstep_pos))
    have h2 : ofNat 242 * C_step * eexp (-(c_tv * eln (ofNat m) * eln (ofNat m))) ≤
        C_tot * eexp (-(c_tv * eln (ofNat m) * eln (ofNat m))) :=
      mul_le_mul_of_nonneg_right (by dsimp only [C_tot]; clear hmaster hstep_bd htel hfin h1; grind) (le_of_lt (eexp_pos _))
    exact le_trans hfin (le_trans h1 h2)

/-- **HEADLINE THEOREM 2 (`syrTV_superpoly_decay_unconditional`)**:
    UNCONDITIONAL SUPER-POLYNOMIAL 3-ADIC TOTAL-VARIATION MIXING (`O(m^{-K})` FOR EVERY `K : Nat`)! -/
theorem syrTV_superpoly_decay_unconditional (K : Nat) :
    ∃ C : EReal, 0 < C ∧ ∀ m : Nat, 1 ≤ m → (ofNat m) ^ K * syrTV m (2 * m) ≤ C := by
  obtain ⟨C0, c0, hC0_pos, hc0_pos, hqp⟩ := syrTV_quasipoly_decay_unconditional
  let B : EReal := eexp (ofNat K * ofNat K / (ofNat 4 * c0))
  let C : EReal := C0 * B + ofNat 2
  have hB_pos : 0 < B := eexp_pos _
  have hC_pos : 0 < C := add_pos_uab (mul_pos hC0_pos hB_pos) (ofNat_pos (by decide))
  refine ⟨C, hC_pos, fun m hm1 => ?_⟩
  by_cases hm2 : 2 ≤ m
  · have h1 := hqp m hm2
    have hmp : (0 : EReal) < ofNat m := ofNat_pos hm1
    have hpow_pos : ∀ n : Nat, 0 < (ofNat m) ^ n := by
      intro n; induction n with
      | zero => exact zero_lt_one
      | succ n ih => exact mul_pos ih hmp
    have hpow_eq : (ofNat m) ^ K = eexp (ofNat K * eln (ofNat m)) := by
      rw [← eln_pow hmp K, eexp_eln (hpow_pos K)]
    have hmul := mul_le_mul_of_nonneg_left h1 (pow_nonneg_uab (ofNat_nonneg m) K)
    rw [hpow_eq] at hmul ⊢
    refine le_trans hmul ?_
    have hre : eexp (ofNat K * eln (ofNat m)) * (C0 * eexp (-(c0 * eln (ofNat m) * eln (ofNat m)))) =
        C0 * eexp (ofNat K * eln (ofNat m) + -(c0 * eln (ofNat m) * eln (ofNat m))) := by
      rw [eexp_add]; clear hqp h1 hmul; grind
    rw [hre]
    -- Complete the square: `K * x - c0 * x^2 ≤ K^2 / (4 * c0)`!
    have hsq_le : ofNat K * eln (ofNat m) + -(c0 * eln (ofNat m) * eln (ofNat m)) ≤
        ofNat K * ofNat K / (ofNat 4 * c0) := by
      let x := eln (ofNat m)
      have h4_eq : (ofNat 4 : EReal) = ofNat 2 * ofNat 2 := by rw [← ofNat_mul]
      have hnn := mul_nonneg (le_of_lt hc0_pos) (sq_nonneg (x - ofNat K / (ofNat 2 * c0)))
      have h2e : (ofNat 2 : EReal) = 1 + 1 := by rw [← ofNat_one, ← ofNat_add]
      have hdiff : ofNat K * ofNat K / (ofNat 4 * c0) - (ofNat K * x + -(c0 * x * x)) =
          c0 * ((x - ofNat K / (ofNat 2 * c0)) * (x - ofNat K / (ofNat 2 * c0))) := by
        have hc2 := mul_inv_cancel (ne_of_lt (ofNat_pos (by decide : 0 < 2))).symm
        have hcc := mul_inv_cancel (ne_of_lt hc0_pos).symm
        simp only [div_eq_mul_inv, h4_eq, inv_mul_rev]
        clear hqp h1 hmul hre hnn hpow_pos hpow_eq; grind
      clear hqp h1 hmul hre hpow_pos hpow_eq; grind
    have he := eexp_mono hsq_le
    have hC0B := mul_le_mul_of_nonneg_left he (le_of_lt hC0_pos)
    have h2nn : (0 : EReal) ≤ ofNat 2 := ofNat_nonneg 2
    dsimp only [C, B]; clear hqp h1 hmul hre hsq_le he hpow_pos hpow_eq; grind
  · have hm_eq1 : m = 1 := by omega
    subst hm_eq1
    have h1pow : ∀ n : Nat, (ofNat 1 : EReal) ^ n = 1 := by
      intro n; rw [ofNat_one]; induction n with
      | zero => rfl
      | succ n ih => change (1 : EReal) ^ n * 1 = 1; rw [ih, EReal.mul_one]
    rw [h1pow K, EReal.one_mul]
    have htv2 : syrTV 1 (2 * 1) ≤ ofNat 2 := syrTV_le_two_uab (by decide : 1 ≤ 2 * 1)
    have hnn : 0 ≤ C0 * B := mul_nonneg (le_of_lt hC0_pos) (le_of_lt hB_pos)
    dsimp only [C]; clear hqp h1pow; grind

/-- **HEADLINE THEOREM 3 (`syrTV_dyadic_inv_sq_unconditional`)**:
    UNCONDITIONAL DYADIC `O(1 / j^2)` 3-ADIC TV DECAY (in fact `O(4^{-j})`)! -/
theorem syrTV_dyadic_inv_sq_unconditional :
    ∃ C : EReal, 0 < C ∧ ∀ j : Nat, 1 ≤ j →
      ofNat (j * j) * syrTV (2 ^ j) (2 ^ (j + 1)) ≤ C := by
  obtain ⟨C2, hC2_pos, hsp⟩ := syrTV_superpoly_decay_unconditional 2
  refine ⟨C2, hC2_pos, fun j _ => ?_⟩
  have hj_le : j ≤ 2 ^ j := by
    induction j with
    | zero => decide
    | succ k ih => rw [Nat.pow_succ]; have := pow2_pos_uab k; omega
  have hsq : j * j ≤ 2 ^ j * 2 ^ j := Nat.mul_le_mul hj_le hj_le
  have h1 := hsp (2 ^ j) (pow2_pos_uab j)
  rw [show 2 * 2 ^ j = 2 ^ (j + 1) by rw [Nat.pow_succ, Nat.mul_comm]] at h1
  have hpow2 : (ofNat (2 ^ j) : EReal) ^ 2 = ofNat (2 ^ j * 2 ^ j) := by
    change (1 * ofNat (2 ^ j)) * ofNat (2 ^ j) = _; rw [EReal.one_mul, ofNat_mul]
  rw [hpow2] at h1
  exact le_trans (mul_le_mul_of_nonneg_right (ofNat_le_iff.mpr hsq) (syrTV_nonneg _ _)) h1

/-- **HEADLINE THEOREM 4 (`dyadicTvSummable_unconditional`)**:
    UNCONDITIONAL DYADIC 3-ADIC TOTAL-VARIATION SUMMABILITY OF THE SYRACUSE MEASURE! -/
theorem dyadicTvSummable_unconditional : DyadicTvSummable :=
  polylog_tv_implies_dyadicTvSummable syrTV_dyadic_inv_sq_unconditional

/-! ### Part 5: Unconditional Almost-Bounded Collatz Orbits (Accelerated `T` & Standard `collatz`) -/

/-- **HEADLINE THEOREM 5 (`collatz_uniform_bounded_orbit_min_tail_unconditional`)**:
    For EVERY `M ≥ 1` and EVERY `ε > 0`, the logarithmic density of `{n : ∀ k, B ≤ iter T k n}`
    drops below `1 / M` for sufficiently large `B`! -/
theorem collatz_uniform_bounded_orbit_min_tail_unconditional : UniformBoundedOrbitMinTail :=
  dyadic_tv_summable_implies_uniform_tail dyadicTvSummable_unconditional

/-- **HEADLINE THEOREM 6 (`collatz_almost_bounded_unconditional`)**:
    **UNCONDITIONAL ALMOST-BOUNDED COLLATZ ORBITS THEOREM (ACCELERATED COLLATZ MAP `T`)**!
    For EVERY unbounded function `f : Nat → Nat` (`∀ B, ∃ N0, ∀ n ≥ N0, B ≤ f n`),
    almost all positive integers `n` (with logarithmic density `1`) satisfy
      `∃ k, iter T k n < f n`! -/
theorem collatz_almost_bounded_unconditional :
    ∀ f : Nat → Nat, (∀ B, ∃ N0, ∀ n ≥ N0, B ≤ f n) →
      HasLogDensityZero (fun n => ∀ k, f n ≤ iter T k n) :=
  dyadic_tv_summable_implies_tao_almost_bounded dyadicTvSummable_unconditional

/-- **HEADLINE THEOREM 7 (`std_collatz_almost_bounded_unconditional`)**:
    **UNCONDITIONAL ALMOST-BOUNDED COLLATZ ORBITS THEOREM (STANDARD `3n + 1 / n / 2` MAP `collatz`)**!
    For EVERY unbounded function `f : Nat → Nat` (`∀ B, ∃ N0, ∀ n ≥ N0, B ≤ f n`),
    almost all positive integers `n` (with logarithmic density `1`) satisfy
      `∃ s, iter collatz s n < f n`! -/
theorem std_collatz_almost_bounded_unconditional :
    ∀ f : Nat → Nat, (∀ B, ∃ N0, ∀ n ≥ N0, B ≤ f n) →
      HasLogDensityZero (fun n => ∀ s, f n ≤ iter collatz s n) :=
  dyadic_tv_summable_implies_std_collatz_almost_bounded dyadicTvSummable_unconditional

/-- Concrete corollary: almost all standard Collatz orbits drop below `bitLenNat n` (`⌈log₂(n+1)⌉`)! -/
theorem std_collatz_below_bitLen_unconditional :
    HasLogDensityZero (fun n => ∀ s, bitLenNat n ≤ iter collatz s n) := by
  apply std_collatz_almost_bounded_unconditional bitLenNat
  intro B
  refine ⟨2 ^ B, fun n hn => ?_⟩
  have h1 : bitLenNat (2 ^ B) ≤ bitLenNat n := bitLenNat_mono hn
  rw [bitLenNat_pow2 B] at h1; omega

/-- Concrete corollary: almost all standard Collatz orbits drop below `bitLenNat (bitLenNat n)` (`log₂ log₂ n`)! -/
theorem std_collatz_below_iterated_bitLen_unconditional :
    HasLogDensityZero (fun n => ∀ s, bitLenNat (bitLenNat n) ≤ iter collatz s n) := by
  apply std_collatz_almost_bounded_unconditional (fun n => bitLenNat (bitLenNat n))
  intro B
  refine ⟨2 ^ (2 ^ B), fun n hn => ?_⟩
  have h1 : bitLenNat (2 ^ (2 ^ B)) ≤ bitLenNat n := bitLenNat_mono hn
  rw [bitLenNat_pow2 (2 ^ B)] at h1
  have h2 : bitLenNat (2 ^ B) ≤ bitLenNat (bitLenNat n) := bitLenNat_mono (by omega)
  rw [bitLenNat_pow2 B] at h2; omega

end UnconditionalAlmostBoundedOrbits
end CollatzMoonshot
