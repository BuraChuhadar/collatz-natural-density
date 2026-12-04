import CollatzMoonshot.ElemReal

/-!
# CollatzMoonshot.ElemLog

Self-contained, zero-Mathlib, zero-custom-axiom exponential (`eexp`), natural logarithm (`eln`),
real powers (`rpow`), and elementary Pinsker / Shannon-entropy scalar inequalities on `EReal`:
- `eexp x := lim_{N → ∞} ∑_{k < N} x^k / k!` with `eexp_zero`, `eexp_add`, `eexp_pos`,
  `one_add_le_eexp`, `eexp_le_quad`, `eexp_strictMono`
- `eln y` via exact bisection inverse of `eexp` with `eexp_eln`, `eln_eexp`, `eln_mul`,
  `eln_div`, `eln_pow`, `eln_le_sub_one`
- Power-series Pinsker inequality (`pinsker_scalar`):
  `0 < u → 0 < v → (2 / 3) * ((u - v)^2 / (u + v)) ≤ u * eln (u / v) - (u - v)`
- Elementary entropy-square bound (`neg_mul_eln_sq_le`):
  `0 < q → q ≤ 1 → (-(q * eln q))^2 ≤ 4 * q`
-/

namespace CollatzMoonshot
namespace EReal

/-! ### Part 1: Combinatorial & Geometric Helpers -/

def natFact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * natFact n

theorem natFact_pos (n : Nat) : 0 < natFact n := by
  induction n with
  | zero => decide
  | succ n ih => unfold natFact; exact Nat.mul_pos (by omega) ih

def natChoose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => natChoose n k + natChoose n (k + 1)

theorem natChoose_eq_zero_of_lt {n k : Nat} (h : n < k) : natChoose n k = 0 := by
  induction n generalizing k with
  | zero => cases k with | zero => omega | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => unfold natChoose; rw [ih (by omega), ih (by omega)]

theorem natChoose_self (n : Nat) : natChoose n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold natChoose
    rw [ih, natChoose_eq_zero_of_lt (by omega)]

theorem natChoose_mul_fact {n k : Nat} (hk : k ≤ n) :
    natChoose n k * natFact k * natFact (n - k) = natFact n := by
  induction n generalizing k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; decide
  | succ n ih =>
    cases k with
    | zero =>
      simp only [natChoose, natFact, Nat.sub_zero, Nat.one_mul, Nat.mul_one]
    | succ k =>
      by_cases hkn : k + 1 = n + 1
      · have hkeq : k = n := by omega
        subst hkeq
        rw [natChoose_self, Nat.sub_self]
        simp only [natFact, Nat.one_mul, Nat.mul_one]
      · have hk1 : k ≤ n := by omega
        have hk2 : k + 1 ≤ n := by omega
        have hsub1 : n + 1 - (k + 1) = n - k := by omega
        have hsub2 : n - k = (n - (k + 1)) + 1 := by omega
        rw [hsub1]
        unfold natChoose
        rw [Nat.add_mul, Nat.add_mul]
        have hA : natChoose n k * natFact (k + 1) * natFact (n - k) = (k + 1) * natFact n := by
          have h1 : natFact (k + 1) = (k + 1) * natFact k := rfl
          rw [h1]
          calc natChoose n k * ((k + 1) * natFact k) * natFact (n - k)
              = (k + 1) * (natChoose n k * natFact k * natFact (n - k)) := by
                rw [← Nat.mul_assoc, Nat.mul_comm (natChoose n k) (k + 1), Nat.mul_assoc (k + 1),
                    Nat.mul_assoc (k + 1)]
            _ = (k + 1) * natFact n := by rw [ih hk1]
        have hB : natChoose n (k + 1) * natFact (k + 1) * natFact (n - k) = (n - k) * natFact n := by
          have h1 : natFact (n - k) = (n - k) * natFact (n - (k + 1)) := by
            have hstep : natFact ((n - (k + 1)) + 1) = ((n - (k + 1)) + 1) * natFact (n - (k + 1)) := rfl
            rwa [← hsub2] at hstep
          rw [h1]
          calc natChoose n (k + 1) * natFact (k + 1) * ((n - k) * natFact (n - (k + 1)))
              = (n - k) * (natChoose n (k + 1) * natFact (k + 1) * natFact (n - (k + 1))) := by
                rw [← Nat.mul_assoc, Nat.mul_comm (natChoose n (k + 1) * natFact (k + 1)) (n - k),
                    Nat.mul_assoc (n - k)]
            _ = (n - k) * natFact n := by rw [ih hk2]
        rw [hA, hB, ← Nat.add_mul]
        have hsum : k + 1 + (n - k) = n + 1 := by omega
        rw [hsum]; rfl

theorem sumRangeR_shift1 (n : Nat) (f : Nat → EReal) :
    sumRangeR (n + 1) f = f 0 + sumRangeR n (fun j => f (j + 1)) := by
  have h := sumRangeR_append 1 n f
  have h1 : 1 + n = n + 1 := by omega
  have hbase : sumRangeR 1 f = f 0 := by rw [sumRangeR_succ, sumRangeR_zero, zero_add]
  rw [h1, hbase] at h
  rw [h]; congr 1
  exact sumRangeR_congr fun j _ => congrArg f (by omega)

theorem binomial_ereal (x y : EReal) (n : Nat) :
    (x + y) ^ n = sumRangeR (n + 1) (fun k => ofNat (natChoose n k) * x ^ k * y ^ (n - k)) := by
  induction n with
  | zero =>
    rw [sumRangeR_succ, sumRangeR_zero]; unfold natChoose
    change (1 : EReal) = 0 + ofNat 1 * 1 * 1
    rw [ofNat_one]; grind
  | succ n ih =>
    change (x + y) ^ n * (x + y) = _
    rw [ih, mul_add, ← sumRangeR_mul_right, ← sumRangeR_mul_right]
    have hS1 : sumRangeR (n + 1) (fun k => ofNat (natChoose n k) * x ^ k * y ^ (n - k) * x) =
        sumRangeR (n + 1) (fun k => ofNat (natChoose n k) * x ^ (k + 1) * y ^ (n - k)) :=
      sumRangeR_congr fun k _ => by
        change ofNat (natChoose n k) * x ^ k * y ^ (n - k) * x =
          ofNat (natChoose n k) * (x ^ k * x) * y ^ (n - k); grind
    have hS2 : sumRangeR (n + 1) (fun k => ofNat (natChoose n k) * x ^ k * y ^ (n - k) * y) =
        sumRangeR (n + 1) (fun k => ofNat (natChoose n k) * x ^ k * y ^ (n + 1 - k)) :=
      sumRangeR_congr fun k hk => by
        have hsub : n + 1 - k = (n - k) + 1 := by omega
        rw [hsub]; change ofNat (natChoose n k) * x ^ k * y ^ (n - k) * y =
          ofNat (natChoose n k) * x ^ k * (y ^ (n - k) * y); grind
    have hL1 := sumRangeR_succ n (fun k => ofNat (natChoose n k) * x ^ (k + 1) * y ^ (n - k))
    have hL2 := sumRangeR_shift1 n (fun k => ofNat (natChoose n k) * x ^ k * y ^ (n + 1 - k))
    have hR1 := sumRangeR_shift1 (n + 1) (fun k => ofNat (natChoose (n + 1) k) * x ^ k * y ^ (n + 1 - k))
    have hR2 := sumRangeR_succ n (fun k => ofNat (natChoose (n + 1) (k + 1)) * x ^ (k + 1) * y ^ (n + 1 - (k + 1)))
    rw [hS1, hS2, hL1, hL2, hR1, hR2]
    have hfirst : ofNat (natChoose (n + 1) 0) * x ^ 0 * y ^ (n + 1 - 0) =
        ofNat (natChoose n 0) * x ^ 0 * y ^ (n + 1 - 0) := by
      unfold natChoose; rfl
    have hlast : ofNat (natChoose (n + 1) (n + 1)) * x ^ (n + 1) * y ^ (n + 1 - (n + 1)) =
        ofNat (natChoose n n) * x ^ (n + 1) * y ^ (n - n) := by
      rw [natChoose_self, natChoose_self, Nat.sub_self, Nat.sub_self]
    have hmid : sumRangeR n (fun k => ofNat (natChoose (n + 1) (k + 1)) * x ^ (k + 1) * y ^ (n + 1 - (k + 1))) =
        sumRangeR n (fun k => ofNat (natChoose n k) * x ^ (k + 1) * y ^ (n - k)) +
        sumRangeR n (fun k => ofNat (natChoose n (k + 1)) * x ^ (k + 1) * y ^ (n + 1 - (k + 1))) := by
      rw [← sumRangeR_add]
      exact sumRangeR_congr fun k _ => by
        have hsub : n + 1 - (k + 1) = n - k := by omega
        have hch : natChoose (n + 1) (k + 1) = natChoose n k + natChoose n (k + 1) := rfl
        rw [hsub, hch, ofNat_add]; grind
    rw [hfirst, hlast, hmid]; grind

theorem half_add_half (x : EReal) : x / 2 + x / 2 = x := by
  have h2ne : (2 : EReal) ≠ 0 := by grind
  have h := div_mul_cancel (x := x) h2ne
  grind

theorem half_pow_sum (k : Nat) :
    sumRangeR k (fun j => ((1 : EReal) / 2) ^ j) + ((1 : EReal) / 2) ^ k * 2 = 2 := by
  have h2ne : (2 : EReal) ≠ 0 := by grind
  have hhalf : (1 : EReal) / 2 * 2 = 1 := div_mul_cancel h2ne
  induction k with
  | zero => rw [sumRangeR_zero]; grind
  | succ k ih =>
    rw [sumRangeR_succ]
    have hstep : ((1 : EReal) / 2) ^ k + ((1 : EReal) / 2) ^ (k + 1) * 2 = ((1 : EReal) / 2) ^ k * 2 := by
      change ((1 : EReal) / 2) ^ k + ((1 : EReal) / 2) ^ k * ((1 : EReal) / 2) * 2 = ((1 : EReal) / 2) ^ k * 2
      grind
    grind

theorem half_pow_le_inv_nat (k : Nat) : ((1 : EReal) / 2) ^ k ≤ ofRat (invNatQ (k + 1)) := by
  have h2pow : k + 1 ≤ 2 ^ k := by
    induction k with
    | zero => decide
    | succ k ih => rw [Nat.pow_succ]; omega
  have hhalf_pow : ∀ m : Nat, ((1 : EReal) / 2) ^ m = inv (ofNat (2 ^ m)) := by
    intro m
    rw [ofNat_pow]
    induction m with
    | zero =>
      change (1 : EReal) = inv 1
      have := mul_inv_cancel (x := (1 : EReal)) (by grind)
      grind
    | succ m ihm =>
      change ((1 : EReal) / 2) ^ m * ((1 : EReal) / 2) = inv (ofNat 2 ^ m * ofNat 2)
      rw [ihm, inv_mul_rev, div_eq_mul_inv]
      change inv (ofNat 2 ^ m) * (1 * inv (ofNat 2)) = inv (ofNat 2) * inv (ofNat 2 ^ m)
      grind
  rw [hhalf_pow k]
  have hinv_eq : ofRat (invNatQ (k + 1)) = inv (ofNat (k + 1)) := by
    unfold invNatQ ofNat; rw [ofRat_div, div_eq_mul_inv]
    change (1 : EReal) * inv (ofNat (k + 1)) = inv (ofNat (k + 1))
    exact one_mul _
  rw [hinv_eq]
  exact inv_le_inv (ofNat_pos (by omega)) (ofNat_le_iff.mpr h2pow)

/-! ### Part 2: Exponential Series `eexp` -/

noncomputable def expTerm (x : EReal) (k : Nat) : EReal := x ^ k / ofNat (natFact k)

noncomputable def expSum (N : Nat) (x : EReal) : EReal := sumRangeR N (expTerm x)

theorem pow_abs (x : EReal) (k : Nat) : (x ^ k).abs = x.abs ^ k := by
  induction k with
  | zero => exact abs_of_nonneg (by grind)
  | succ k ih => change (x ^ k * x).abs = x.abs ^ k * x.abs; rw [abs_mul, ih]

theorem expTerm_abs (x : EReal) (k : Nat) :
    (expTerm x k).abs = x.abs ^ k / ofNat (natFact k) := by
  unfold expTerm
  have hfp : (0 : EReal) < ofNat (natFact k) := ofNat_pos (natFact_pos k)
  rw [div_eq_mul_inv, div_eq_mul_inv, abs_mul, abs_of_nonneg (le_of_lt (inv_pos hfp)), pow_abs]

theorem expTerm_abs_step {x : EReal} {B k : Nat} (hx : x.abs ≤ ofNat B) (hk : 2 * B ≤ k) :
    (expTerm x (k + 1)).abs ≤ ((1 : EReal) / 2) * (expTerm x k).abs := by
  rw [expTerm_abs, expTerm_abs]
  change x.abs ^ k * x.abs / ofNat ((k + 1) * natFact k) ≤
    ((1 : EReal) / 2) * (x.abs ^ k / ofNat (natFact k))
  rw [ofNat_mul, div_eq_mul_inv, inv_mul_rev, div_eq_mul_inv]
  have hfk_pos : (0 : EReal) < ofNat (natFact k) := ofNat_pos (natFact_pos k)
  have h1 : x.abs / ofNat (k + 1) ≤ (1 : EReal) / 2 := by
    have hle : ofNat (2 * B) ≤ ofNat (k + 1) := ofNat_le_iff.mpr (by omega)
    have h2 : x.abs * 2 ≤ ofNat (k + 1) := by
      have hm := mul_le_mul_of_nonneg_right hx (by grind : (0 : EReal) ≤ 2)
      have h2B : ofNat B * 2 = ofNat (2 * B) := by rw [ofNat_mul]; change ofNat B * ofNat 2 = ofNat 2 * ofNat B; grind
      grind
    rw [div_le_iff (ofNat_pos (by omega))]
    have h3 : ((1 : EReal) / 2) * ofNat (k + 1) = ofNat (k + 1) / 2 := by
      rw [div_eq_mul_inv, div_eq_mul_inv]; grind
    rw [h3, le_div_iff (by grind : (0 : EReal) < 2)]
    exact h2
  have hrewL : x.abs ^ k * x.abs * (inv (ofNat (natFact k)) * inv (ofNat (k + 1))) =
      (x.abs / ofNat (k + 1)) * (x.abs ^ k * inv (ofNat (natFact k))) := by
    rw [div_eq_mul_inv]; grind
  rw [hrewL]
  exact mul_le_mul_of_nonneg_right h1 (mul_nonneg (pow_nonneg (abs_nonneg x) k) (le_of_lt (inv_pos hfk_pos)))

theorem expTerm_abs_geom {x : EReal} {B : Nat} (hx : x.abs ≤ ofNat B) (j : Nat) :
    (expTerm x (2 * B + j)).abs ≤ ((1 : EReal) / 2) ^ j * (expTerm x (2 * B)).abs := by
  induction j with
  | zero => rw [Nat.add_zero]; change _ ≤ 1 * _; grind
  | succ j ih =>
    rw [Nat.add_succ]
    have hstep := expTerm_abs_step hx (k := 2 * B + j) (by omega)
    have hhalf_nn : (0 : EReal) ≤ (1 : EReal) / 2 := div_nonneg (by grind) (by grind)
    have h1 := le_trans hstep (mul_le_mul_of_nonneg_left ih hhalf_nn)
    change _ ≤ ((1 : EReal) / 2) ^ j * ((1 : EReal) / 2) * (expTerm x (2 * B)).abs
    grind

theorem expSum_tail_bound {x : EReal} {B m n : Nat} (hx : x.abs ≤ ofNat B)
    (hB : 2 * B ≤ m) (hmn : m ≤ n) :
    (expSum n x - expSum m x).abs ≤
      ((1 : EReal) / 2) ^ (m - 2 * B) * (2 * (expTerm x (2 * B)).abs) := by
  have hn_eq : n = m + (n - m) := by omega
  unfold expSum
  rw [hn_eq, sumRangeR_append]
  have hcancel : sumRangeR m (expTerm x) + sumRangeR (n - m) (fun j => expTerm x (m + j)) - sumRangeR m (expTerm x) =
      sumRangeR (n - m) (fun j => expTerm x (m + j)) := by grind
  rw [hcancel]
  have h1 := sumRangeR_abs_le (n - m) (fun j => expTerm x (m + j))
  have h2 : sumRangeR (n - m) (fun j => (expTerm x (m + j)).abs) ≤
      sumRangeR (n - m) (fun j => (((1 : EReal) / 2) ^ (m - 2 * B) * (expTerm x (2 * B)).abs) *
        ((1 : EReal) / 2) ^ j) := by
    apply sumRangeR_le; intro j _
    have hmj : m + j = 2 * B + ((m - 2 * B) + j) := by omega
    rw [hmj]
    have hg := expTerm_abs_geom hx ((m - 2 * B) + j)
    rw [pow_add] at hg; grind
  rw [sumRangeR_mul_left] at h2
  have hsum2 : sumRangeR (n - m) (fun j => ((1 : EReal) / 2) ^ j) ≤ 2 := by
    have h := half_pow_sum (n - m)
    have hnn : (0 : EReal) ≤ ((1 : EReal) / 2) ^ (n - m) * 2 :=
      mul_nonneg (pow_nonneg (div_nonneg (by grind) (by grind)) _) (by grind)
    grind
  have hcoef_nn : 0 ≤ ((1 : EReal) / 2) ^ (m - 2 * B) * (expTerm x (2 * B)).abs :=
    mul_nonneg (pow_nonneg (div_nonneg (by grind) (by grind)) _) (abs_nonneg _)
  have h3 := mul_le_mul_of_nonneg_left hsum2 hcoef_nn
  grind

theorem expSum_cauchy (x : EReal) :
    ∀ ε : EReal, 0 < ε → ∃ N : Nat, ∀ m n, N ≤ m → N ≤ n → (expSum m x - expSum n x).abs ≤ ε := by
  intro ε hε
  obtain ⟨B, hBgt⟩ := exists_nat_gt x.abs
  have hx : x.abs ≤ ofNat B := le_of_lt hBgt
  let C := 2 * (expTerm x (2 * B)).abs + 1
  have hCpos : 0 < C := by
    have := abs_nonneg (expTerm x (2 * B)); grind
  obtain ⟨k, hk, hklt⟩ := exists_invNat_lt (div_pos hε hCpos)
  refine ⟨2 * B + k, fun m n hm hn => ?_⟩
  have hbound : ∀ a b, 2 * B + k ≤ a → a ≤ b → (expSum b x - expSum a x).abs ≤ ε := by
    intro a b ha hab
    have ht := expSum_tail_bound hx (by omega) hab
    have hpow : ((1 : EReal) / 2) ^ (a - 2 * B) ≤ ofRat (invNatQ k) :=
      le_trans (half_pow_le_inv_nat (a - 2 * B)) (ofRat_le_iff.mpr (rat_invNatQ_anti hk (by omega)))
    have hCle : 2 * (expTerm x (2 * B)).abs ≤ C := by dsimp only [C]; grind
    have hmul : ((1 : EReal) / 2) ^ (a - 2 * B) * (2 * (expTerm x (2 * B)).abs) ≤
        ofRat (invNatQ k) * C :=
      mul_le_mul hpow hCle (mul_nonneg (by grind) (abs_nonneg _))
        (ofRat_le_iff.mpr (rat_invNatQ_nonneg k))
    have hle_eps : ofRat (invNatQ k) * C ≤ ε := (le_div_iff hCpos).mp (le_of_lt hklt)
    grind
  rcases Nat.le_total m n with hmn | hnm
  · rw [abs_sub_comm]; exact hbound m n hm hmn
  · exact hbound n m hn hnm

noncomputable def eexp (x : EReal) : EReal :=
  Classical.choose (cauchy_complete (fun N => expSum N x) (expSum_cauchy x))

theorem eexp_lim (x : EReal) :
    ∀ ε : EReal, 0 < ε → ∃ N : Nat, ∀ n, N ≤ n → (expSum n x - eexp x).abs ≤ ε :=
  Classical.choose_spec (cauchy_complete (fun N => expSum N x) (expSum_cauchy x))

theorem lim_unique {f : Nat → EReal} {L1 L2 : EReal}
    (h1 : ∀ ε : EReal, 0 < ε → ∃ N : Nat, ∀ n, N ≤ n → (f n - L1).abs ≤ ε)
    (h2 : ∀ ε : EReal, 0 < ε → ∃ N : Nat, ∀ n, N ≤ n → (f n - L2).abs ≤ ε) :
    L1 = L2 := by
  suffices h0 : (L1 - L2).abs ≤ 0 by
    have hsub := abs_eq_zero.mp (le_antisymm h0 (abs_nonneg _)); grind
  apply le_of_forall_pos_le_add; intro ε hε
  obtain ⟨N1, hN1⟩ := h1 (ε / 2) (div_pos hε (by grind))
  obtain ⟨N2, hN2⟩ := h2 (ε / 2) (div_pos hε (by grind))
  let n := max N1 N2
  have ht := abs_sub_le L1 (f n) L2
  rw [abs_sub_comm L1 (f n)] at ht
  have := hN1 n (Nat.le_max_left _ _)
  have := hN2 n (Nat.le_max_right _ _)
  have := half_add_half ε
  grind

theorem lim_le_of_eventually_le {f : Nat → EReal} {L B : EReal}
    (hlim : ∀ ε : EReal, 0 < ε → ∃ N : Nat, ∀ n, N ≤ n → (f n - L).abs ≤ ε)
    (hle : ∀ N0 : Nat, ∃ n ≥ N0, f n ≤ B) : L ≤ B := by
  apply le_of_forall_pos_le_add; intro ε hε
  obtain ⟨N, hN⟩ := hlim ε hε
  obtain ⟨n, hn, hfn⟩ := hle N
  have hab := abs_le_iff.mp (hN n hn)
  grind

theorem ge_of_eventually_ge {f : Nat → EReal} {L A : EReal}
    (hlim : ∀ ε : EReal, 0 < ε → ∃ N : Nat, ∀ n, N ≤ n → (f n - L).abs ≤ ε)
    (hge : ∀ N0 : Nat, ∃ n ≥ N0, A ≤ f n) : A ≤ L := by
  apply le_of_forall_pos_le_add; intro ε hε
  obtain ⟨N, hN⟩ := hlim ε hε
  obtain ⟨n, hn, hfn⟩ := hge N
  have hab := abs_le_iff.mp (hN n hn)
  grind

theorem lim_add {f g : Nat → EReal} {L1 L2 : EReal}
    (h1 : ∀ ε : EReal, 0 < ε → ∃ N : Nat, ∀ n, N ≤ n → (f n - L1).abs ≤ ε)
    (h2 : ∀ ε : EReal, 0 < ε → ∃ N : Nat, ∀ n, N ≤ n → (g n - L2).abs ≤ ε) :
    ∀ ε : EReal, 0 < ε → ∃ N : Nat, ∀ n, N ≤ n → ((f n + g n) - (L1 + L2)).abs ≤ ε := by
  intro ε hε
  obtain ⟨N1, hN1⟩ := h1 (ε / 2) (div_pos hε (by grind))
  obtain ⟨N2, hN2⟩ := h2 (ε / 2) (div_pos hε (by grind))
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have heq : (f n + g n) - (L1 + L2) = (f n - L1) + (g n - L2) := by grind
  rw [heq]
  have ht := abs_add_le (f n - L1) (g n - L2)
  have := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have := half_add_half ε
  grind

theorem lim_mul_const {f : Nat → EReal} {c L : EReal}
    (h1 : ∀ ε : EReal, 0 < ε → ∃ N : Nat, ∀ n, N ≤ n → (f n - L).abs ≤ ε) :
    ∀ ε : EReal, 0 < ε → ∃ N : Nat, ∀ n, N ≤ n → (c * f n - c * L).abs ≤ ε := by
  intro ε hε
  let M := c.abs + 1
  have hMpos : 0 < M := by have := abs_nonneg c; dsimp only [M]; grind
  obtain ⟨N, hN⟩ := h1 (ε / M) (div_pos hε hMpos)
  refine ⟨N, fun n hn => ?_⟩
  rw [← mul_sub, abs_mul]
  have hcM : c.abs ≤ M := by dsimp only [M]; grind
  have h1' := mul_le_mul hcM (hN n hn) (abs_nonneg _) (le_of_lt hMpos)
  have hMR : (ε / M) * M = ε := div_mul_cancel (ne_of_lt hMpos).symm
  grind

theorem lim_mul {f g : Nat → EReal} {L1 L2 : EReal}
    (h1 : ∀ ε : EReal, 0 < ε → ∃ N : Nat, ∀ n, N ≤ n → (f n - L1).abs ≤ ε)
    (h2 : ∀ ε : EReal, 0 < ε → ∃ N : Nat, ∀ n, N ≤ n → (g n - L2).abs ≤ ε) :
    ∀ ε : EReal, 0 < ε → ∃ N : Nat, ∀ n, N ≤ n → (f n * g n - L1 * L2).abs ≤ ε := by
  intro ε hε
  obtain ⟨N0, hN0⟩ := h1 1 zero_lt_one
  let M1 := L1.abs + 2
  let M2 := L2.abs + 1
  have hM1pos : 0 < M1 := by have := abs_nonneg L1; dsimp only [M1]; grind
  have hM2pos : 0 < M2 := by have := abs_nonneg L2; dsimp only [M2]; grind
  obtain ⟨N1, hN1⟩ := h1 ((ε / 2) / M2) (div_pos (div_pos hε (by grind)) hM2pos)
  obtain ⟨N2, hN2⟩ := h2 ((ε / 2) / M1) (div_pos (div_pos hε (by grind)) hM1pos)
  refine ⟨max N0 (max N1 N2), fun n hn => ?_⟩
  have hn0 : N0 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
  have hn1 : N1 ≤ n := Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hn
  have hn2 : N2 ≤ n := Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hn
  have hsplit : f n * g n - L1 * L2 = f n * (g n - L2) + (f n - L1) * L2 := by grind
  rw [hsplit]
  have hfn_bd : (f n).abs ≤ M1 := by
    have htri := abs_add_le (f n - L1) L1
    have heq : (f n - L1) + L1 = f n := by grind
    rw [heq] at htri
    have := hN0 n hn0; dsimp only [M1]; grind
  have hL2_bd : L2.abs ≤ M2 := by dsimp only [M2]; grind
  have ht1 : (f n * (g n - L2)).abs ≤ ε / 2 := by
    rw [abs_mul]
    have hm := mul_le_mul hfn_bd (hN2 n hn2) (abs_nonneg _) (le_of_lt hM1pos)
    have hR : ((ε / 2) / M1) * M1 = ε / 2 := div_mul_cancel (ne_of_lt hM1pos).symm
    grind
  have ht2 : ((f n - L1) * L2).abs ≤ ε / 2 := by
    rw [abs_mul, mul_comm]
    have hm := mul_le_mul hL2_bd (hN1 n hn1) (abs_nonneg _) (le_of_lt hM2pos)
    have hR : ((ε / 2) / M2) * M2 = ε / 2 := div_mul_cancel (ne_of_lt hM2pos).symm
    grind
  have htri := abs_add_le (f n * (g n - L2)) ((f n - L1) * L2)
  have := half_add_half ε
  grind

theorem eexp_zero : eexp 0 = 1 := by
  apply lim_unique (eexp_lim 0)
  intro ε hε
  refine ⟨1, fun n hn => ?_⟩
  have hval : expSum n 0 = 1 := by
    induction n with
    | zero => omega
    | succ m ih =>
      unfold expSum; rw [sumRangeR_succ]
      cases m with
      | zero =>
        rw [sumRangeR_zero]; unfold expTerm; change 0 + (1 : EReal) / 1 = 1
        rw [div_self (by grind)]; grind
      | succ k =>
        change expSum (k + 1) 0 + expTerm 0 (k + 1) = 1
        rw [ih (by omega)]
        have h0 : expTerm 0 (k + 1) = 0 := by
          unfold expTerm; change ((0 : EReal) ^ k * 0) / _ = 0
          rw [div_eq_mul_inv]; grind
        rw [h0]; grind
  rw [hval, sub_self, abs_of_nonneg (le_refl 0)]
  exact le_of_lt hε

private theorem expTerm_add_eq (x y : EReal) (n : Nat) :
    expTerm (x + y) n = sumRangeR (n + 1) (fun k => expTerm x k * expTerm y (n - k)) := by
  unfold expTerm
  rw [binomial_ereal x y n, div_eq_mul_inv, ← sumRangeR_mul_right]
  apply sumRangeR_congr; intro k hk
  have hk_le : k ≤ n := by omega
  have hfact := natChoose_mul_fact hk_le
  have hfn_ne : ofNat (natFact n) ≠ (0 : EReal) := (ne_of_lt (ofNat_pos (natFact_pos n))).symm
  have hfp_ne : ofNat (natFact k) ≠ (0 : EReal) := (ne_of_lt (ofNat_pos (natFact_pos k))).symm
  have hfq_ne : ofNat (natFact (n - k)) ≠ (0 : EReal) := (ne_of_lt (ofNat_pos (natFact_pos (n - k)))).symm
  have hcoef : ofNat (natChoose n k) * inv (ofNat (natFact n)) =
      inv (ofNat (natFact k)) * inv (ofNat (natFact (n - k))) := by
    have hmul : ofNat (natChoose n k) * (ofNat (natFact k) * ofNat (natFact (n - k))) = ofNat (natFact n) := by
      rw [← ofNat_mul, ← ofNat_mul, ← Nat.mul_assoc, hfact]
    have h1 := mul_inv_cancel hfn_ne
    have h2 := mul_inv_cancel hfp_ne
    have h3 := mul_inv_cancel hfq_ne
    grind
  rw [div_eq_mul_inv, div_eq_mul_inv]; grind

private theorem expSum_tri_eq (a b : EReal) (N : Nat) :
    expSum N (a + b) = sumRangeR N (fun i => sumRangeR (N - i) (fun j => expTerm a i * expTerm b j)) := by
  induction N with
  | zero => rfl
  | succ M ih =>
    unfold expSum; rw [sumRangeR_succ]
    change expSum M (a + b) + expTerm (a + b) M = _
    rw [ih, expTerm_add_eq a b M,
        sumRangeR_succ (n := M) (f := fun i => sumRangeR (M + 1 - i) (fun j => expTerm a i * expTerm b j)),
        sumRangeR_succ (n := M) (f := fun k => expTerm a k * expTerm b (M - k))]
    have hlast : sumRangeR (M + 1 - M) (fun j => expTerm a M * expTerm b j) =
        expTerm a M * expTerm b (M - M) := by
      have h1 : M + 1 - M = 1 := by omega
      have h0 : M - M = 0 := Nat.sub_self M
      rw [h1, h0, sumRangeR_succ, sumRangeR_zero, zero_add]
    rw [hlast, ← add_assoc]; congr 1
    rw [← sumRangeR_add]
    exact sumRangeR_congr fun i hi => by
      have hsub : M + 1 - i = (M - i) + 1 := by omega
      rw [hsub, sumRangeR_succ]

private theorem expSum_cauchy_prod_diff (x y : EReal) (N : Nat) :
    (expSum N x * expSum N y - expSum N (x + y)).abs ≤
      expSum (2 * N) x.abs * expSum (2 * N) y.abs - expSum N (x.abs + y.abs) := by
  have hprod : ∀ a b : EReal, expSum N a * expSum N b =
      sumRangeR N (fun i => sumRangeR N (fun j => expTerm a i * expTerm b j)) := fun a b => by
    unfold expSum; rw [← sumRangeR_mul_right]
    exact sumRangeR_congr fun i _ => (sumRangeR_mul_left _ _ _).symm
  have hdiff_eq : ∀ a b : EReal, expSum N a * expSum N b - expSum N (a + b) =
      sumRangeR N (fun i => sumRangeR i (fun j => expTerm a i * expTerm b (N - i + j))) := by
    intro a b
    rw [hprod a b, expSum_tri_eq a b N, ← sumRangeR_sub]
    apply sumRangeR_congr; intro i hi
    have hN : N = (N - i) + i := by omega
    conv => lhs; rw [hN, sumRangeR_append]
    grind
  rw [hdiff_eq x y]
  have h1 : (sumRangeR N (fun i => sumRangeR i (fun j => expTerm x i * expTerm y (N - i + j)))).abs ≤
      sumRangeR N (fun i => sumRangeR i (fun j => expTerm x.abs i * expTerm y.abs (N - i + j))) := by
    refine le_trans (sumRangeR_abs_le _ _) (sumRangeR_le fun i _ => ?_)
    refine le_trans (sumRangeR_abs_le _ _) (sumRangeR_le fun j _ => ?_)
    rw [abs_mul, expTerm_abs, expTerm_abs]; exact le_refl _
  have h2 : sumRangeR N (fun i => sumRangeR i (fun j => expTerm x.abs i * expTerm y.abs (N - i + j))) =
      expSum N x.abs * expSum N y.abs - expSum N (x.abs + y.abs) := (hdiff_eq x.abs y.abs).symm
  have hmono : ∀ z : EReal, 0 ≤ z → expSum N z ≤ expSum (2 * N) z := by
    intro z hz; unfold expSum
    have h2N : 2 * N = N + N := by omega
    rw [h2N, sumRangeR_append]
    have hnn := sumRangeR_nonneg (n := N) (f := fun j => expTerm z (N + j))
      (fun j _ => div_nonneg (pow_nonneg hz _) (ofNat_nonneg _))
    grind
  have hnn_x : 0 ≤ expSum N x.abs := sumRangeR_nonneg (fun k _ => div_nonneg (pow_nonneg (abs_nonneg x) k) (ofNat_nonneg _))
  have hnn_y : 0 ≤ expSum N y.abs := sumRangeR_nonneg (fun k _ => div_nonneg (pow_nonneg (abs_nonneg y) k) (ofNat_nonneg _))
  have h3 := mul_le_mul (hmono x.abs (abs_nonneg x)) (hmono y.abs (abs_nonneg y)) hnn_y
    (le_trans hnn_x (hmono x.abs (abs_nonneg x)))
  grind

theorem eexp_add (x y : EReal) : eexp (x + y) = eexp x * eexp y := by
  have hnonneg_eq : ∀ a b : EReal, 0 ≤ a → 0 ≤ b → eexp (a + b) = eexp a * eexp b := by
    intro a b ha hb
    have hprod : ∀ N, expSum N a * expSum N b =
        sumRangeR N (fun i => sumRangeR N (fun j => expTerm a i * expTerm b j)) := fun N => by
      unfold expSum; rw [← sumRangeR_mul_right]
      exact sumRangeR_congr fun i _ => (sumRangeR_mul_left _ _ _).symm
    have hle1 : eexp (a + b) ≤ eexp a * eexp b := by
      have hsub : ∀ N, expSum N (a + b) ≤ expSum N a * expSum N b := by
        intro N; rw [hprod N, expSum_tri_eq a b N]
        apply sumRangeR_le; intro i hi
        have hN : N = (N - i) + i := by omega
        conv => rhs; rw [hN, sumRangeR_append]
        have hnn := sumRangeR_nonneg (n := i) (f := fun j => expTerm a i * expTerm b (N - i + j))
          (fun j _ => mul_nonneg (div_nonneg (pow_nonneg ha _) (ofNat_nonneg _))
            (div_nonneg (pow_nonneg hb _) (ofNat_nonneg _)))
        grind
      have h0 : eexp (a + b) + (-1) * (eexp a * eexp b) ≤ 0 := by
        apply lim_le_of_eventually_le (lim_add (eexp_lim (a + b)) (lim_mul_const (c := -1) (lim_mul (eexp_lim a) (eexp_lim b))))
        intro N0; refine ⟨N0, Nat.le_refl _, ?_⟩; have := hsub N0; grind
      grind
    have hle2 : eexp a * eexp b ≤ eexp (a + b) := by
      have hsub : ∀ N, expSum N a * expSum N b ≤ expSum (2 * N) (a + b) := by
        intro N; rw [hprod N, expSum_tri_eq a b (2 * N)]
        have h2N : 2 * N = N + N := by omega
        conv => rhs; rw [h2N, sumRangeR_append]
        have htail_nn : 0 ≤ sumRangeR N (fun j => sumRangeR (N + N - (N + j))
            (fun k => expTerm a (N + j) * expTerm b k)) :=
          sumRangeR_nonneg fun j _ => sumRangeR_nonneg fun k _ =>
            mul_nonneg (div_nonneg (pow_nonneg ha _) (ofNat_nonneg _))
              (div_nonneg (pow_nonneg hb _) (ofNat_nonneg _))
        have hhead : sumRangeR N (fun i => sumRangeR N (fun j => expTerm a i * expTerm b j)) ≤
            sumRangeR N (fun i => sumRangeR (N + N - i) (fun j => expTerm a i * expTerm b j)) := by
          apply sumRangeR_le; intro i hi
          have hsp : N + N - i = N + (N - i) := by omega
          rw [hsp, sumRangeR_append]
          have hnn := sumRangeR_nonneg (n := N - i) (f := fun j => expTerm a i * expTerm b (N + j))
            (fun j _ => mul_nonneg (div_nonneg (pow_nonneg ha _) (ofNat_nonneg _))
              (div_nonneg (pow_nonneg hb _) (ofNat_nonneg _)))
          grind
        grind
      have hlim_2 : ∀ ε : EReal, 0 < ε → ∃ N : Nat, ∀ n, N ≤ n → (expSum (2 * n) (a + b) - eexp (a + b)).abs ≤ ε :=
        fun ε hε => by obtain ⟨N, hN⟩ := eexp_lim (a + b) ε hε; exact ⟨N, fun n hn => hN (2 * n) (by omega)⟩
      have h0 : eexp a * eexp b + (-1) * eexp (a + b) ≤ 0 := by
        apply lim_le_of_eventually_le (lim_add (lim_mul (eexp_lim a) (eexp_lim b)) (lim_mul_const (c := -1) hlim_2))
        intro N0; refine ⟨N0, Nat.le_refl _, ?_⟩; have := hsub N0; grind
      grind
    exact le_antisymm hle1 hle2
  have hlim_rhs : ∀ ε : EReal, 0 < ε → ∃ N : Nat, ∀ n, N ≤ n →
      ((expSum (2 * n) x.abs * expSum (2 * n) y.abs - expSum n (x.abs + y.abs)) - 0).abs ≤ ε := by
    have hlim_2x : ∀ ε : EReal, 0 < ε → ∃ N : Nat, ∀ n, N ≤ n → (expSum (2 * n) x.abs - eexp x.abs).abs ≤ ε :=
      fun ε hε => by obtain ⟨N, hN⟩ := eexp_lim x.abs ε hε; exact ⟨N, fun n hn => hN (2 * n) (by omega)⟩
    have hlim_2y : ∀ ε : EReal, 0 < ε → ∃ N : Nat, ∀ n, N ≤ n → (expSum (2 * n) y.abs - eexp y.abs).abs ≤ ε :=
      fun ε hε => by obtain ⟨N, hN⟩ := eexp_lim y.abs ε hε; exact ⟨N, fun n hn => hN (2 * n) (by omega)⟩
    have hcomb := lim_add (lim_mul hlim_2x hlim_2y) (lim_mul_const (c := -1) (eexp_lim (x.abs + y.abs)))
    have heq0 : eexp x.abs * eexp y.abs + (-1) * eexp (x.abs + y.abs) = 0 := by
      rw [hnonneg_eq x.abs y.abs (abs_nonneg x) (abs_nonneg y)]; grind
    intro ε hε; obtain ⟨N, hN⟩ := hcomb ε hε
    refine ⟨N, fun n hn => ?_⟩
    have h := hN n hn
    have hL : expSum (2 * n) x.abs * expSum (2 * n) y.abs + (-1) * expSum n (x.abs + y.abs) =
        expSum (2 * n) x.abs * expSum (2 * n) y.abs - expSum n (x.abs + y.abs) := by grind
    rwa [heq0, hL] at h
  apply lim_unique (eexp_lim (x + y))
  intro ε hε
  obtain ⟨N1, hN1⟩ := lim_mul (eexp_lim x) (eexp_lim y) (ε / 2) (div_pos hε (by grind))
  obtain ⟨N2, hN2⟩ := hlim_rhs (ε / 2) (div_pos hε (by grind))
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have htri := abs_sub_le (expSum n (x + y)) (expSum n x * expSum n y) (eexp x * eexp y)
  rw [abs_sub_comm (expSum n (x + y)) (expSum n x * expSum n y)] at htri
  have hd := expSum_cauchy_prod_diff x y n
  have hr := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have hsub0 : (expSum (2 * n) x.abs * expSum (2 * n) y.abs - expSum n (x.abs + y.abs)) - 0 =
      expSum (2 * n) x.abs * expSum (2 * n) y.abs - expSum n (x.abs + y.abs) := by grind
  rw [hsub0] at hr
  have hd_le : (expSum n x * expSum n y - expSum n (x + y)).abs ≤ ε / 2 :=
    le_trans hd (le_trans (le_abs_self _) hr)
  have hp := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have := half_add_half ε
  grind

theorem eexp_neg (x : EReal) : eexp (-x) = inv (eexp x) := by
  have hmul : eexp x * eexp (-x) = 1 := by rw [← eexp_add, add_neg_cancel, eexp_zero]
  have hne : eexp x ≠ 0 := fun h0 => by rw [h0] at hmul; grind
  have h1 := inv_mul_cancel hne
  grind

private theorem expSum_two (x : EReal) : expSum 2 x = 1 + x := by
  unfold expSum; rw [sumRangeR_succ, sumRangeR_succ, sumRangeR_zero]
  unfold expTerm
  have hinv1 : inv (1 : EReal) = 1 := by have := mul_inv_cancel (x := (1 : EReal)) (by grind); grind
  change 0 + 1 / 1 + (1 * x) / 1 = 1 + x
  rw [div_eq_mul_inv, div_eq_mul_inv, hinv1]; grind

theorem one_add_le_eexp_nonneg {x : EReal} (hx : 0 ≤ x) : 1 + x ≤ eexp x := by
  apply ge_of_eventually_ge (eexp_lim x)
  intro N0; refine ⟨N0 + 2, by omega, ?_⟩
  have h2 : N0 + 2 = 2 + N0 := by omega
  unfold expSum; rw [h2, sumRangeR_append]
  have hhead : sumRangeR 2 (expTerm x) = 1 + x := expSum_two x
  rw [hhead]
  have hnn := sumRangeR_nonneg (n := N0) (f := fun j => expTerm x (2 + j))
    (fun j _ => div_nonneg (pow_nonneg hx _) (ofNat_nonneg _))
  grind

theorem eexp_pos (x : EReal) : 0 < eexp x := by
  rcases le_total 0 x with hx | hx
  · have := one_add_le_eexp_nonneg hx; grind
  · have hnx : 0 ≤ -x := neg_nonneg.mpr hx
    have hp : 0 < eexp (-x) := by have := one_add_le_eexp_nonneg hnx; grind
    have hmul : eexp x * eexp (-x) = 1 := by rw [← eexp_add, add_neg_cancel, eexp_zero]
    have heq : eexp x = inv (eexp (-x)) := by have := mul_inv_cancel (ne_of_lt hp).symm; grind
    rw [heq]; exact inv_pos hp

theorem one_add_le_eexp (x : EReal) : 1 + x ≤ eexp x := by
  rcases le_total 0 x with hx | hx
  · exact one_add_le_eexp_nonneg hx
  · rcases le_total (-1) x with hge | hle
    · apply ge_of_eventually_ge (eexp_lim x)
      intro N0; refine ⟨2 * (N0 + 1), by omega, ?_⟩
      have hpair_nn : ∀ k : Nat, 0 ≤ expTerm x (2 * k) + expTerm x (2 * k + 1) := by
        intro k
        have heven : 0 ≤ x ^ (2 * k) := by
          clear hge hx
          induction k with
          | zero => grind
          | succ m ihm =>
            have h2m : 2 * (m + 1) = 2 * m + 2 := by omega
            rw [h2m, pow_add]
            have hx2 : 0 ≤ x ^ 2 := by change 0 ≤ 1 * x * x; rw [one_mul]; exact sq_nonneg x
            exact mul_nonneg ihm hx2
        have hterm : expTerm x (2 * k) + expTerm x (2 * k + 1) =
            (x ^ (2 * k) / ofNat (natFact (2 * k))) * (1 + x / ofNat (2 * k + 1)) := by
          unfold expTerm
          have hfk : natFact (2 * k + 1) = (2 * k + 1) * natFact (2 * k) := rfl
          rw [hfk, ofNat_mul, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, inv_mul_rev]
          change x ^ (2 * k) * inv (ofNat (natFact (2 * k))) +
            (x ^ (2 * k) * x) * (inv (ofNat (natFact (2 * k))) * inv (ofNat (2 * k + 1))) =
            x ^ (2 * k) * inv (ofNat (natFact (2 * k))) * (1 + x * inv (ofNat (2 * k + 1)))
          grind
        rw [hterm]
        apply mul_nonneg (div_nonneg heven (ofNat_nonneg _))
        have hpos : (0 : EReal) < ofNat (2 * k + 1) := ofNat_pos (by omega)
        have h1le : (1 : EReal) ≤ ofNat (2 * k + 1) := by
          rw [← ofNat_one]; exact ofNat_le_iff.mpr (by omega)
        have hdiv : -1 ≤ x / ofNat (2 * k + 1) := by
          rw [le_div_iff hpos]; grind
        grind
      have hind : ∀ m : Nat, 1 + x ≤ expSum (2 * (m + 1)) x := by
        intro m
        induction m with
        | zero =>
          have h2 : 2 * (0 + 1) = 2 := by decide
          rw [h2, expSum_two]; exact le_refl _
        | succ m ihm =>
          have heq : 2 * (m + 1 + 1) = 2 * (m + 1) + 2 := by omega
          unfold expSum; rw [heq, sumRangeR_succ, sumRangeR_succ]
          have hnn := hpair_nn (m + 1)
          change 1 + x ≤ expSum (2 * (m + 1)) x + expTerm x (2 * (m + 1)) + expTerm x (2 * (m + 1) + 1)
          grind
      exact hind N0
    · have := eexp_pos x; grind

theorem eexp_strictMono {x y : EReal} (h : x < y) : eexp x < eexp y := by
  have h1 : 1 < eexp (y - x) := by have := one_add_le_eexp (y - x); grind
  have hy : y = x + (y - x) := by grind
  conv => rhs; rw [hy, eexp_add]
  have hm := mul_lt_mul_of_pos_left h1 (eexp_pos x)
  grind

theorem eexp_mono {x y : EReal} (h : x ≤ y) : eexp x ≤ eexp y := by
  by_cases heq : x = y
  · rw [heq]; exact le_refl _
  · exact le_of_lt (eexp_strictMono ⟨h, heq⟩)

theorem eexp_inj {x y : EReal} (h : eexp x = eexp y) : x = y := by
  rcases le_total x y with hxy | hyx
  · by_cases heq : x = y
    · exact heq
    · exact absurd h (ne_of_lt (eexp_strictMono ⟨hxy, heq⟩))
  · by_cases heq : y = x
    · exact heq.symm
    · exact absurd h.symm (ne_of_lt (eexp_strictMono ⟨hyx, heq⟩))

theorem eexp_nat_mul (k : Nat) (x : EReal) : eexp (ofNat k * x) = (eexp x) ^ k := by
  induction k with
  | zero => rw [ofNat_zero, zero_mul, eexp_zero]; rfl
  | succ k ih =>
    rw [ofNat_add, ofNat_one, add_mul, one_mul, eexp_add, ih]; rfl

theorem eexp_le_quad {x : EReal} (hx : x.abs ≤ (1 : EReal) / 2) :
    eexp x ≤ 1 + x + x * x := by
  apply lim_le_of_eventually_le (eexp_lim x)
  intro N0; refine ⟨N0 + 2, by omega, ?_⟩
  have h2 : N0 + 2 = 2 + N0 := by omega
  unfold expSum; rw [h2, sumRangeR_append]
  have hhead : sumRangeR 2 (expTerm x) = 1 + x := expSum_two x
  rw [hhead]
  apply add_le_add_left
  have h1 : sumRangeR N0 (fun j => expTerm x (2 + j)) ≤
      sumRangeR N0 (fun j => (expTerm x (2 + j)).abs) :=
    sumRangeR_le fun j _ => le_abs_self _
  have h2' : sumRangeR N0 (fun j => (expTerm x (2 + j)).abs) ≤
      sumRangeR N0 (fun j => ((x * x) / 2) * ((1 : EReal) / 2) ^ j) := by
    apply sumRangeR_le; intro j _
    rw [expTerm_abs]
    have hfact_ge : 2 ≤ natFact (2 + j) := by
      have hall : ∀ m : Nat, 2 ≤ natFact (2 + m) := by
        intro m
        induction m with
        | zero => decide
        | succ m ihm =>
          have : 2 + (m + 1) = (2 + m) + 1 := by omega
          rw [this]; unfold natFact
          have := Nat.mul_le_mul_left (2 + m + 1) ihm; omega
      exact hall j
    have hpow_le : x.abs ^ (2 + j) ≤ (x * x) * ((1 : EReal) / 2) ^ j := by
      rw [pow_add]
      have hx2 : x.abs ^ 2 = x * x := by
        change 1 * x.abs * x.abs = x * x; rw [one_mul, ← abs_mul, abs_of_nonneg (sq_nonneg x)]
      rw [hx2]
      exact mul_le_mul_of_nonneg_left (pow_mono (abs_nonneg x) hx j) (sq_nonneg x)
    have hdiv_le : x.abs ^ (2 + j) / ofNat (natFact (2 + j)) ≤
        ((x * x) * ((1 : EReal) / 2) ^ j) / 2 := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul hpow_le (inv_le_inv (by grind : (0 : EReal) < 2) (ofNat_le_iff.mpr hfact_ge))
        (inv_nonneg (ofNat_nonneg _))
        (mul_nonneg (sq_nonneg x) (pow_nonneg (div_nonneg (by grind) (by grind)) j))
    have hrew : ((x * x) * ((1 : EReal) / 2) ^ j) / 2 = ((x * x) / 2) * ((1 : EReal) / 2) ^ j := by
      simp only [div_eq_mul_inv]; grind
    grind
  rw [sumRangeR_mul_left] at h2'
  have hsum2 : sumRangeR N0 (fun j => ((1 : EReal) / 2) ^ j) ≤ 2 := by
    have h := half_pow_sum N0
    have hnn : (0 : EReal) ≤ ((1 : EReal) / 2) ^ N0 * 2 :=
      mul_nonneg (pow_nonneg (div_nonneg (by grind) (by grind)) _) (by grind)
    grind
  have h3 := mul_le_mul_of_nonneg_left hsum2 (div_nonneg (sq_nonneg x) (by grind : (0 : EReal) ≤ 2))
  have hcancel : (x * x) / 2 * 2 = x * x := div_mul_cancel (by grind)
  grind

/-! ### Part 3: Natural Logarithm `eln` via Exact Bisection -/

private theorem eexp_lipschitz_le {a b M : EReal} (ha : a ≤ b) (hb : b ≤ M) :
    eexp b - eexp a ≤ eexp M * (b - a) * 2 := by
  by_cases hhalf : b - a ≤ (1 : EReal) / 2
  · have hnn : 0 ≤ b - a := sub_nonneg.mpr ha
    have habs : (b - a).abs ≤ (1 : EReal) / 2 := by rwa [abs_of_nonneg hnn]
    have hq := eexp_le_quad habs
    have hsq : (b - a) * (b - a) ≤ b - a := by
      have hle1 : b - a ≤ 1 := le_trans hhalf (by rw [div_le_iff (by grind : (0 : EReal) < 2)]; grind)
      have hm := mul_le_mul_of_nonneg_left hle1 hnn; grind
    have h1 : eexp (b - a) - 1 ≤ (b - a) * 2 := by grind
    have hfact : eexp b - eexp a = eexp a * (eexp (b - a) - 1) := by
      rw [mul_sub, mul_one, ← eexp_add]; congr 1; grind
    rw [hfact]
    have hba_nn : 0 ≤ eexp (b - a) - 1 := by have := one_add_le_eexp (b - a); grind
    have hm1 := mul_le_mul (eexp_mono (le_trans ha hb)) h1 hba_nn (le_of_lt (eexp_pos M))
    grind
  · have hgt : (1 : EReal) / 2 < b - a := not_le.mp hhalf
    have h1 : eexp b - eexp a ≤ eexp M := by
      have := eexp_pos a; have := eexp_mono hb; grind
    have hhalf2 : (1 : EReal) ≤ (b - a) * 2 := by
      have hm := mul_le_mul_of_nonneg_right (le_of_lt hgt) (by grind : (0 : EReal) ≤ 2)
      have hc : (1 : EReal) / 2 * 2 = 1 := div_mul_cancel (by grind)
      grind
    have hm := mul_le_mul_of_nonneg_left hhalf2 (le_of_lt (eexp_pos M))
    grind

open Classical in
private noncomputable def bisectStep (y : EReal) (p : EReal × EReal) : EReal × EReal :=
  let mid := (p.1 + p.2) / 2
  if eexp mid ≤ y then (mid, p.2) else (p.1, mid)

private noncomputable def bisectSeq (y a0 b0 : EReal) : Nat → EReal × EReal
  | 0 => (a0, b0)
  | n + 1 => bisectStep y (bisectSeq y a0 b0 n)

open Classical in
theorem exists_eexp_eq {y : EReal} (hy : 0 < y) : ∃ x : EReal, eexp x = y := by
  obtain ⟨N1, hN1⟩ := exists_nat_gt y
  obtain ⟨N2, hN2⟩ := exists_nat_gt (inv y)
  let a0 := -(ofNat N2)
  let b0 := ofNat N1
  have ha0 : eexp a0 ≤ y := by
    dsimp only [a0]; rw [eexp_neg]
    have h1 : inv y ≤ eexp (ofNat N2) := by
      have := one_add_le_eexp (ofNat N2); grind
    have h2 := inv_le_inv (inv_pos hy) h1
    rwa [inv_inv (ne_of_lt hy).symm] at h2
  have hb0 : y ≤ eexp b0 := by
    have := one_add_le_eexp (ofNat N1); dsimp only [b0]; grind
  have hab0 : a0 ≤ b0 := by
    have := ofNat_nonneg N1; have := ofNat_nonneg N2; dsimp only [a0, b0]; grind
  let seq := bisectSeq y a0 b0
  have hinv : ∀ n : Nat, (seq n).1 ≤ (seq n).2 ∧ eexp (seq n).1 ≤ y ∧ y ≤ eexp (seq n).2 ∧
      (seq n).2 - (seq n).1 = (b0 - a0) * ((1 : EReal) / 2) ^ n := by
    intro n
    induction n with
    | zero =>
      refine ⟨hab0, ha0, hb0, ?_⟩
      change b0 - a0 = (b0 - a0) * 1; grind
    | succ n ih =>
      obtain ⟨hle, hla, hlb, hlen⟩ := ih
      change (bisectStep y (seq n)).1 ≤ (bisectStep y (seq n)).2 ∧
        eexp (bisectStep y (seq n)).1 ≤ y ∧ y ≤ eexp (bisectStep y (seq n)).2 ∧
        (bisectStep y (seq n)).2 - (bisectStep y (seq n)).1 = (b0 - a0) * ((1 : EReal) / 2) ^ (n + 1)
      unfold bisectStep
      have h2pos : (0 : EReal) < 2 := by grind
      have h2ne : (2 : EReal) ≠ 0 := by grind
      have hmid1 : (seq n).1 ≤ ((seq n).1 + (seq n).2) / 2 := by
        rw [le_div_iff h2pos]; grind
      have hmid2 : ((seq n).1 + (seq n).2) / 2 ≤ (seq n).2 := by
        rw [div_le_iff h2pos]; grind
      have hhalf_len : ((seq n).2 - (seq n).1) / 2 = (b0 - a0) * ((1 : EReal) / 2) ^ (n + 1) := by
        rw [hlen]; change ((b0 - a0) * ((1 : EReal) / 2) ^ n) / 2 =
          (b0 - a0) * (((1 : EReal) / 2) ^ n * ((1 : EReal) / 2))
        rw [div_eq_mul_inv, div_eq_mul_inv]; grind
      dsimp only
      by_cases hc : eexp (((seq n).1 + (seq n).2) / 2) ≤ y
      · have hite : (if eexp (((seq n).1 + (seq n).2) / 2) ≤ y then (((seq n).1 + (seq n).2) / 2, (seq n).2)
            else ((seq n).1, ((seq n).1 + (seq n).2) / 2)) = (((seq n).1 + (seq n).2) / 2, (seq n).2) := by
          simp only [hc, ↓reduceIte]
        rw [hite]; dsimp only
        refine ⟨hmid2, hc, hlb, ?_⟩
        have hdiff : (seq n).2 - ((seq n).1 + (seq n).2) / 2 = ((seq n).2 - (seq n).1) / 2 := by
          have hc1 : (((seq n).1 + (seq n).2) / 2) * 2 = (seq n).1 + (seq n).2 := div_mul_cancel h2ne
          have hmul : ((seq n).2 - ((seq n).1 + (seq n).2) / 2) * 2 = (seq n).2 - (seq n).1 := by grind
          rw [← hmul, mul_div_cancel h2ne]
        rw [hdiff, hhalf_len]
      · have hite : (if eexp (((seq n).1 + (seq n).2) / 2) ≤ y then (((seq n).1 + (seq n).2) / 2, (seq n).2)
            else ((seq n).1, ((seq n).1 + (seq n).2) / 2)) = ((seq n).1, ((seq n).1 + (seq n).2) / 2) := by
          simp only [hc, ↓reduceIte]
        rw [hite]; dsimp only
        refine ⟨hmid1, hla, le_of_lt (not_le.mp hc), ?_⟩
        have hdiff : ((seq n).1 + (seq n).2) / 2 - (seq n).1 = ((seq n).2 - (seq n).1) / 2 := by
          have hc1 : (((seq n).1 + (seq n).2) / 2) * 2 = (seq n).1 + (seq n).2 := div_mul_cancel h2ne
          have hmul : (((seq n).1 + (seq n).2) / 2 - (seq n).1) * 2 = (seq n).2 - (seq n).1 := by grind
          rw [← hmul, mul_div_cancel h2ne]
        rw [hdiff, hhalf_len]
  have hmono_a : ∀ m n, m ≤ n → (seq m).1 ≤ (seq n).1 := by
    intro m n hmn
    have hd : n = m + (n - m) := by omega
    rw [hd]
    induction (n - m) with
    | zero => rw [Nat.add_zero]; exact le_refl _
    | succ k ih =>
      rw [Nat.add_succ]; refine le_trans ih ?_
      change (seq (m + k)).1 ≤ (bisectStep y (seq (m + k))).1
      unfold bisectStep
      by_cases hc : eexp (((seq (m + k)).1 + (seq (m + k)).2) / 2) ≤ y
      · simp only [hc, ↓reduceIte]
        rw [le_div_iff (by grind : (0 : EReal) < 2)]
        have := (hinv (m + k)).1; grind
      · simp only [hc, ↓reduceIte]; exact le_refl _
  have hanti_b : ∀ m n, m ≤ n → (seq n).2 ≤ (seq m).2 := by
    intro m n hmn
    have hd : n = m + (n - m) := by omega
    rw [hd]
    induction (n - m) with
    | zero => rw [Nat.add_zero]; exact le_refl _
    | succ k ih =>
      rw [Nat.add_succ]; refine le_trans ?_ ih
      change (bisectStep y (seq (m + k))).2 ≤ (seq (m + k)).2
      unfold bisectStep
      by_cases hc : eexp (((seq (m + k)).1 + (seq (m + k)).2) / 2) ≤ y
      · simp only [hc, ↓reduceIte]; exact le_refl _
      · simp only [hc, ↓reduceIte]
        rw [div_le_iff (by grind : (0 : EReal) < 2)]
        have := (hinv (m + k)).1; grind
  have hcauchy : ∀ ε : EReal, 0 < ε → ∃ N : Nat, ∀ m n, N ≤ m → N ≤ n →
      ((seq m).1 - (seq n).1).abs ≤ ε := by
    intro ε hε
    let D := (b0 - a0) + 1
    have hDpos : 0 < D := by dsimp only [D]; grind
    obtain ⟨k, hk, hklt⟩ := exists_invNat_lt (div_pos hε hDpos)
    refine ⟨k, fun m n hm hn => ?_⟩
    have hbound : ∀ i j, k ≤ i → i ≤ j → ((seq j).1 - (seq i).1).abs ≤ ε := by
      intro i j hi hij
      have hge := hmono_a i j hij
      have hle : (seq j).1 ≤ (seq i).2 := le_trans (hinv j).1 (hanti_b i j hij)
      rw [abs_of_nonneg (sub_nonneg.mpr hge)]
      have hdiff : (seq j).1 - (seq i).1 ≤ (b0 - a0) * ((1 : EReal) / 2) ^ i := by
        have := (hinv i).2.2.2; grind
      have hpow : ((1 : EReal) / 2) ^ i ≤ ofRat (invNatQ k) :=
        le_trans (half_pow_le_inv_nat i) (ofRat_le_iff.mpr (rat_invNatQ_anti hk (by omega)))
      have hmul := mul_le_mul (by dsimp only [D]; grind : b0 - a0 ≤ D) hpow
        (pow_nonneg (div_nonneg (by grind) (by grind)) i) (le_of_lt hDpos)
      have heps : ofRat (invNatQ k) * D ≤ ε := (le_div_iff hDpos).mp (le_of_lt hklt)
      grind
    rcases Nat.le_total m n with hmn | hnm
    · rw [abs_sub_comm]; exact hbound m n hm hmn
    · exact hbound n m hn hnm
  obtain ⟨L, hL⟩ := cauchy_complete (fun n => (seq n).1) hcauchy
  refine ⟨L, ?_⟩
  have hLa : ∀ n, (seq n).1 ≤ L := fun n =>
    ge_of_eventually_ge hL (fun N0 => ⟨max N0 n, Nat.le_max_left _ _, hmono_a n _ (Nat.le_max_right _ _)⟩)
  have hLb : ∀ n, L ≤ (seq n).2 := fun n =>
    lim_le_of_eventually_le hL (fun N0 => ⟨max N0 n, Nat.le_max_left _ _,
      le_trans (hinv _).1 (hanti_b n _ (Nat.le_max_right _ _))⟩)
  have hbound_lip : ∀ (ε : EReal), 0 < ε → ∃ k : Nat, eexp b0 * ((seq k).2 - (seq k).1) * 2 ≤ ε := by
    intro ε hε
    let C := eexp b0 * 2 * ((b0 - a0) + 1)
    have hCpos : 0 < C := mul_pos (mul_pos (eexp_pos b0) (by grind)) (by grind)
    obtain ⟨k, hk, hklt⟩ := exists_invNat_lt (div_pos hε hCpos)
    refine ⟨k, ?_⟩
    rw [(hinv k).2.2.2]
    have hpow : ((1 : EReal) / 2) ^ k ≤ ofRat (invNatQ k) :=
      le_trans (half_pow_le_inv_nat k) (ofRat_le_iff.mpr (rat_invNatQ_anti hk (by omega)))
    have hrew : eexp b0 * ((b0 - a0) * ((1 : EReal) / 2) ^ k) * 2 =
        (eexp b0 * 2 * (b0 - a0)) * ((1 : EReal) / 2) ^ k := by grind
    rw [hrew]
    have hleC : eexp b0 * 2 * (b0 - a0) ≤ C :=
      mul_le_mul_of_nonneg_left (by grind) (mul_nonneg (le_of_lt (eexp_pos b0)) (by grind))
    have hm := mul_le_mul hleC hpow (pow_nonneg (div_nonneg (by grind) (by grind)) k) (le_of_lt hCpos)
    have heps : ofRat (invNatQ k) * C ≤ ε := (le_div_iff hCpos).mp (le_of_lt hklt)
    grind
  have hseq0_snd : (seq 0).2 = b0 := rfl
  have h1 : eexp L ≤ y := by
    apply le_of_forall_pos_le_add; intro ε hε
    obtain ⟨k, hk⟩ := hbound_lip ε hε
    have hlip := eexp_lipschitz_le (hLa k) (le_trans (hLb k) (hanti_b 0 k (Nat.zero_le k)))
    rw [hseq0_snd] at hlip
    have hdm : eexp b0 * (L - (seq k).1) * 2 ≤ eexp b0 * ((seq k).2 - (seq k).1) * 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by have := hLb k; grind) (le_of_lt (eexp_pos b0))) (by grind)
    have := (hinv k).2.1; grind
  have h2 : y ≤ eexp L := by
    apply le_of_forall_pos_le_add; intro ε hε
    obtain ⟨k, hk⟩ := hbound_lip ε hε
    have hlip := eexp_lipschitz_le (hLb k) (hanti_b 0 k (Nat.zero_le k))
    rw [hseq0_snd] at hlip
    have hdm : eexp b0 * ((seq k).2 - L) * 2 ≤ eexp b0 * ((seq k).2 - (seq k).1) * 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by have := hLa k; grind) (le_of_lt (eexp_pos b0))) (by grind)
    have := (hinv k).2.2.1; grind
  exact le_antisymm h1 h2

open Classical in
noncomputable def eln (y : EReal) : EReal :=
  if hy : 0 < y then Classical.choose (exists_eexp_eq hy) else 0

theorem eexp_eln {y : EReal} (hy : 0 < y) : eexp (eln y) = y := by
  unfold eln; simp only [hy, ↓reduceDIte]
  exact Classical.choose_spec (exists_eexp_eq hy)

theorem eln_eexp (x : EReal) : eln (eexp x) = x :=
  eexp_inj (eexp_eln (eexp_pos x))

theorem eln_one : eln 1 = 0 := by
  rw [← eexp_zero, eln_eexp]

theorem eln_mul {x y : EReal} (hx : 0 < x) (hy : 0 < y) : eln (x * y) = eln x + eln y :=
  eexp_inj (by rw [eexp_eln (mul_pos hx hy), eexp_add, eexp_eln hx, eexp_eln hy])

theorem eln_inv {x : EReal} (hx : 0 < x) : eln (inv x) = -(eln x) :=
  eexp_inj (by rw [eexp_eln (inv_pos hx), eexp_neg, eexp_eln hx])

theorem eln_div {x y : EReal} (hx : 0 < x) (hy : 0 < y) : eln (x / y) = eln x - eln y := by
  rw [div_eq_mul_inv, eln_mul hx (inv_pos hy), eln_inv hy, sub_eq_add_neg]

theorem eln_pow {x : EReal} (hx : 0 < x) (k : Nat) : eln (x ^ k) = ofNat k * eln x :=
  eexp_inj (by rw [eexp_eln (pow_pos hx k), eexp_nat_mul, eexp_eln hx])

theorem eln_mono {x y : EReal} (hx : 0 < x) (hxy : x ≤ y) : eln x ≤ eln y := by
  rcases le_total (eln x) (eln y) with hle | hge
  · exact hle
  · by_cases heq : eln y = eln x
    · rw [heq]; exact le_refl _
    · have hlt := eexp_strictMono ⟨hge, heq⟩
      rw [eexp_eln (lt_of_lt_of_le hx hxy), eexp_eln hx] at hlt
      exact absurd hxy (lt_iff_le_not_ge.mp hlt).2

theorem eln_strictMono {x y : EReal} (hx : 0 < x) (hxy : x < y) : eln x < eln y := by
  refine ⟨eln_mono hx (le_of_lt hxy), fun heq => ne_of_lt hxy ?_⟩
  rw [← eexp_eln hx, ← eexp_eln (lt_trans hx hxy), heq]

theorem eln_le_sub_one {x : EReal} (hx : 0 < x) : eln x ≤ x - 1 := by
  have h := one_add_le_eexp (eln x)
  rw [eexp_eln hx] at h; grind

/-! ### Part 4: Power-Series Pinsker Inequality & Entropy-Square Bound -/

private theorem two_pow_ge_three_mul (k : Nat) (hk : 3 ≤ k) : 3 * k ≤ 2 ^ k + 4 := by
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm : m < 3
    · have hm3 : m = 2 := by omega
      subst hm3; decide
    · have := ih (by omega); rw [Nat.pow_succ]; omega

/-- Exact power-series positivity: for ALL `x : EReal`,
    `0 ≤ (3 * x - 5) * eexp (2 * x) + (3 * x + 4) * eexp x + 1`. -/
theorem eexp_pinsker_poly (x : EReal) :
    0 ≤ (3 * x - 5) * eexp (2 * x) + (3 * x + 4) * eexp x + 1 := by
  have hshift_sum : ∀ (z : EReal) (N : Nat),
      sumRangeR (N + 1) (fun k => ofNat k * z ^ k / ofNat (natFact k)) = z * expSum N z := by
    intro z N
    induction N with
    | zero =>
      rw [sumRangeR_succ, sumRangeR_zero, ofNat_zero, div_eq_mul_inv]; unfold expSum; rw [sumRangeR_zero]; grind
    | succ M ih =>
      rw [sumRangeR_succ, ih]; unfold expSum; rw [sumRangeR_succ, mul_add]
      congr 1; unfold expTerm
      have hfk : ofNat (natFact (M + 1)) = ofNat (M + 1) * ofNat (natFact M) := by
        change ofNat ((M + 1) * natFact M) = _; exact ofNat_mul (M + 1) (natFact M)
      have hM1ne : ofNat (M + 1) ≠ (0 : EReal) := (ne_of_lt (ofNat_pos (by omega))).symm
      rw [hfk, div_eq_mul_inv, div_eq_mul_inv, inv_mul_rev]
      have hcancel := mul_inv_cancel hM1ne
      change ofNat (M + 1) * (z ^ M * z) * (inv (ofNat (natFact M)) * inv (ofNat (M + 1))) =
        z * (z ^ M * inv (ofNat (natFact M)))
      grind
  have h2ne : (2 : EReal) ≠ 0 := by grind
  have hinv2 := inv_mul_cancel h2ne
  have hinv1 : inv (1 : EReal) = 1 := by have := mul_inv_cancel (x := (1 : EReal)) (by grind); grind
  rcases le_total 0 x with hx | hx
  · let S : Nat → EReal := fun N =>
      (3 * x) * expSum N (2 * x) - 5 * expSum (N + 1) (2 * x) +
      (3 * x) * expSum N x + 4 * expSum (N + 1) x + 1
    have hS_lim : ∀ ε : EReal, 0 < ε → ∃ N : Nat, ∀ n, N ≤ n →
        (S n - ((3 * x - 5) * eexp (2 * x) + (3 * x + 4) * eexp x + 1)).abs ≤ ε := by
      have hlim_s1 : ∀ y : EReal, ∀ ε : EReal, 0 < ε → ∃ N : Nat, ∀ n, N ≤ n →
          (expSum (n + 1) y - eexp y).abs ≤ ε := fun y ε hε => by
        obtain ⟨N, hN⟩ := eexp_lim y ε hε; exact ⟨N, fun n hn => hN (n + 1) (by omega)⟩
      have hcomb := lim_add (lim_add (lim_add (lim_add
        (lim_mul_const (c := 3 * x) (eexp_lim (2 * x)))
        (lim_mul_const (c := -5) (hlim_s1 (2 * x))))
        (lim_mul_const (c := 3 * x) (eexp_lim x)))
        (lim_mul_const (c := 4) (hlim_s1 x)))
        (fun ε hε => ⟨0, fun _ _ => by rw [sub_self, abs_of_nonneg (le_refl 0)]; exact le_of_lt hε⟩ :
          ∀ ε : EReal, 0 < ε → ∃ N : Nat, ∀ n, N ≤ n → ((1 : EReal) - 1).abs ≤ ε)
      intro ε hε; obtain ⟨N, hN⟩ := hcomb ε hε
      refine ⟨N, fun n hn => ?_⟩
      have h := hN n hn
      have hL : 3 * x * expSum n (2 * x) + -5 * expSum (n + 1) (2 * x) + 3 * x * expSum n x +
          4 * expSum (n + 1) x + 1 = S n := by dsimp only [S]; grind
      have hR : 3 * x * eexp (2 * x) + -5 * eexp (2 * x) + 3 * x * eexp x + 4 * eexp x + 1 =
          (3 * x - 5) * eexp (2 * x) + (3 * x + 4) * eexp x + 1 := by grind
      rwa [hL, hR] at h
    apply ge_of_eventually_ge hS_lim
    intro N0; refine ⟨N0 + 2, by omega, ?_⟩
    let N := N0 + 2
    have hS_eq : S N = sumRangeR (N + 1) (fun k =>
        match k with
        | 0 => 0
        | k' + 1 =>
          ((ofNat (3 * (k' + 1) * 2 ^ k' + 3 * (k' + 1) + 4) - ofNat (5 * 2 ^ (k' + 1))) * x ^ (k' + 1)) /
            ofNat (natFact (k' + 1))) := by
      dsimp only [S]
      have hA : (3 * x) * expSum N (2 * x) =
          ((3 : EReal) / 2) * sumRangeR (N + 1) (fun k => ofNat k * (2 * x) ^ k / ofNat (natFact k)) := by
        rw [hshift_sum (2 * x) N, div_eq_mul_inv]; grind
      have hC : (3 * x) * expSum N x =
          3 * sumRangeR (N + 1) (fun k => ofNat k * x ^ k / ofNat (natFact k)) := by
        rw [hshift_sum x N]; grind
      have h1sum : (1 : EReal) = sumRangeR (N + 1) (fun k => if k = 0 then 1 else 0) := by
        rw [sumRangeR_shift1 N]
        simp only [↓reduceIte]
        rw [sumRangeR_congr (g := fun _ => 0) (fun j _ => by simp only [show j + 1 ≠ 0 by omega, ↓reduceIte]),
            sumRangeR_zero_fn]; grind
      rw [hA, hC, h1sum]; unfold expSum
      rw [← sumRangeR_mul_left, ← sumRangeR_mul_left, ← sumRangeR_mul_left, ← sumRangeR_mul_left,
          ← sumRangeR_sub, ← sumRangeR_add, ← sumRangeR_add, ← sumRangeR_add]
      apply sumRangeR_congr; intro k _
      cases k with
      | zero =>
        simp only [↓reduceIte]; unfold expTerm
        change (3 / 2) * (ofNat 0 * 1 / 1) - 5 * (1 / 1) + 3 * (ofNat 0 * 1 / 1) + 4 * (1 / 1) + 1 = 0
        simp only [ofNat_zero, div_eq_mul_inv, hinv1]; grind
      | succ k' =>
        simp only [show k' + 1 ≠ 0 by omega, ↓reduceIte]; unfold expTerm
        have h2pow : (2 * x) ^ (k' + 1) = ofNat (2 ^ (k' + 1)) * x ^ (k' + 1) := by
          rw [mul_pow, ofNat_pow]; rfl
        have h2split : ofNat (2 ^ (k' + 1)) = 2 * ofNat (2 ^ k') := by
          rw [Nat.pow_succ, Nat.mul_comm, ofNat_mul]; rfl
        simp only [h2pow, h2split, ofNat_add, ofNat_mul, ofNat_one, div_eq_mul_inv]
        have h3 : ofNat 3 = (3 : EReal) := rfl
        have h4 : ofNat 4 = (4 : EReal) := rfl
        have h5 : ofNat 5 = (5 : EReal) := rfl
        rw [h3, h4, h5]; grind
    rw [hS_eq]
    apply sumRangeR_nonneg; intro k _
    cases k with
    | zero => exact le_refl 0
    | succ k' =>
      apply div_nonneg _ (ofNat_nonneg _)
      apply mul_nonneg _ (pow_nonneg hx _)
      rw [sub_nonneg, ofNat_le_iff]
      cases k' with
      | zero => decide
      | succ k'' =>
        cases k'' with
        | zero => decide
        | succ k''' =>
          cases k''' with
          | zero => decide
          | succ m =>
            have h1 : 5 * 2 ^ (m + 1 + 1 + 1 + 1) = 10 * 2 ^ (m + 1 + 1 + 1) := by
              change 5 * (2 ^ (m + 1 + 1 + 1) * 2) = 10 * 2 ^ (m + 1 + 1 + 1); omega
            have h2 : 12 * 2 ^ (m + 1 + 1 + 1) ≤ 3 * (m + 1 + 1 + 1 + 1) * 2 ^ (m + 1 + 1 + 1) :=
              Nat.mul_le_mul_right (2 ^ (m + 1 + 1 + 1)) (by omega)
            omega
  · let t := -x
    have ht : 0 ≤ t := neg_nonneg.mpr hx
    have hmul_eq : eexp (2 * t) * ((3 * x - 5) * eexp (2 * x) + (3 * x + 4) * eexp x + 1) =
        eexp (2 * t) + (4 - 3 * t) * eexp t - (3 * t + 5) := by
      have hx_eq : x = -t := by dsimp only [t]; grind
      have he1 : eexp (2 * t) * eexp (2 * x) = 1 := by
        rw [← eexp_add, hx_eq, show 2 * t + 2 * -t = 0 by grind, eexp_zero]
      have he2 : eexp (2 * t) * eexp x = eexp t := by
        rw [← eexp_add, hx_eq, show 2 * t + -t = t by grind]
      grind
    suffices hpos_rhs : 0 ≤ eexp (2 * t) + (4 - 3 * t) * eexp t - (3 * t + 5) by
      rw [← hmul_eq] at hpos_rhs
      have hm := mul_le_mul_of_nonneg_left hpos_rhs (le_of_lt (inv_pos (eexp_pos (2 * t))))
      have hc := inv_mul_cancel (ne_of_lt (eexp_pos (2 * t))).symm
      grind
    let S : Nat → EReal := fun N =>
      expSum (N + 1) (2 * t) + 4 * expSum (N + 1) t - (3 * t) * expSum N t - (3 * t + 5)
    have hS_lim : ∀ ε : EReal, 0 < ε → ∃ N : Nat, ∀ n, N ≤ n →
        (S n - (eexp (2 * t) + (4 - 3 * t) * eexp t - (3 * t + 5))).abs ≤ ε := by
      have hlim_s1 : ∀ y : EReal, ∀ ε : EReal, 0 < ε → ∃ N : Nat, ∀ n, N ≤ n →
          (expSum (n + 1) y - eexp y).abs ≤ ε := fun y ε hε => by
        obtain ⟨N, hN⟩ := eexp_lim y ε hε; exact ⟨N, fun n hn => hN (n + 1) (by omega)⟩
      have hcomb := lim_add (lim_add (lim_add
        (hlim_s1 (2 * t))
        (lim_mul_const (c := 4) (hlim_s1 t)))
        (lim_mul_const (c := -(3 * t)) (eexp_lim t)))
        (fun ε hε => ⟨0, fun _ _ => by rw [sub_self, abs_of_nonneg (le_refl 0)]; exact le_of_lt hε⟩ :
          ∀ ε : EReal, 0 < ε → ∃ N : Nat, ∀ n, N ≤ n → (-(3 * t + 5) - -(3 * t + 5)).abs ≤ ε)
      intro ε hε; obtain ⟨N, hN⟩ := hcomb ε hε
      refine ⟨N, fun n hn => ?_⟩
      have h := hN n hn
      have hL : expSum (n + 1) (2 * t) + 4 * expSum (n + 1) t + -(3 * t) * expSum n t + -(3 * t + 5) = S n := by
        dsimp only [S]; grind
      have hR : eexp (2 * t) + 4 * eexp t + -(3 * t) * eexp t + -(3 * t + 5) =
          eexp (2 * t) + (4 - 3 * t) * eexp t - (3 * t + 5) := by grind
      rwa [hL, hR] at h
    apply ge_of_eventually_ge hS_lim
    intro N0; refine ⟨N0 + 2, by omega, ?_⟩
    let N := N0 + 2
    have hS_eq : S N = sumRangeR (N + 1) (fun k =>
        match k with
        | 0 => 0
        | 1 => 0
        | k' + 2 =>
          ((ofNat (2 ^ (k' + 2) + 4) - ofNat (3 * (k' + 2))) * t ^ (k' + 2)) / ofNat (natFact (k' + 2))) := by
      dsimp only [S]
      have hC : (3 * t) * expSum N t =
          3 * sumRangeR (N + 1) (fun k => ofNat k * t ^ k / ofNat (natFact k)) := by
        rw [hshift_sum t N]; grind
      have hconst : 3 * t + 5 = sumRangeR (N + 1) (fun k =>
          if k = 0 then 5 else if k = 1 then 3 * t else 0) := by
        have hsp := sumRangeR_append 2 (N - 1) (fun k => if k = 0 then (5 : EReal) else if k = 1 then 3 * t else 0)
        have h2N : 2 + (N - 1) = N + 1 := by dsimp only [N]; omega
        rw [h2N] at hsp
        have h2v : sumRangeR 2 (fun k => if k = 0 then (5 : EReal) else if k = 1 then 3 * t else 0) = 5 + 3 * t := by
          rw [sumRangeR_succ, sumRangeR_succ, sumRangeR_zero]
          simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide]; grind
        rw [h2v] at hsp
        rw [hsp, sumRangeR_congr (g := fun _ => 0) (fun j _ => by
            simp only [show 2 + j ≠ 0 by omega, show 2 + j ≠ 1 by omega, ↓reduceIte]),
            sumRangeR_zero_fn]; grind
      rw [hC, hconst]; unfold expSum
      rw [← sumRangeR_mul_left, ← sumRangeR_mul_left, ← sumRangeR_add, ← sumRangeR_sub, ← sumRangeR_sub]
      apply sumRangeR_congr; intro k _
      cases k with
      | zero =>
        simp only [↓reduceIte]; unfold expTerm
        change 1 / 1 + 4 * (1 / 1) - 3 * (ofNat 0 * 1 / 1) - 5 = 0
        simp only [ofNat_zero, div_eq_mul_inv, hinv1]; grind
      | succ k' =>
        cases k' with
        | zero =>
          simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte]; unfold expTerm
          change (1 * (2 * t)) / 1 + 4 * ((1 * t) / 1) - 3 * (ofNat 1 * (1 * t) / 1) - 3 * t = 0
          simp only [ofNat_one, div_eq_mul_inv, hinv1]; grind
        | succ k'' =>
          simp only [show k'' + 2 ≠ 0 by omega, show k'' + 2 ≠ 1 by omega, ↓reduceIte]
          unfold expTerm
          have h2pow : (2 * t) ^ (k'' + 2) = ofNat (2 ^ (k'' + 2)) * t ^ (k'' + 2) := by
            rw [mul_pow, ofNat_pow]; rfl
          have h2 : ofNat 2 = (2 : EReal) := rfl
          have h3 : ofNat 3 = (3 : EReal) := rfl
          have h4 : ofNat 4 = (4 : EReal) := rfl
          simp only [h2pow, ofNat_add, ofNat_mul, ofNat_one, div_eq_mul_inv, h2, h3, h4]
          grind
    rw [hS_eq]
    apply sumRangeR_nonneg; intro k _
    cases k with
    | zero => exact le_refl 0
    | succ k' =>
      cases k' with
      | zero => exact le_refl 0
      | succ k'' =>
        apply div_nonneg _ (ofNat_nonneg _)
        apply mul_nonneg _ (pow_nonneg ht _)
        rw [sub_nonneg, ofNat_le_iff]
        cases k'' with
        | zero => decide
        | succ m => exact two_pow_ge_three_mul (m + 3) (by omega)

/-- Elementary Pinsker scalar inequality (zero calculus!):
    `0 < u → 0 < v → (2 / 3) * ((u - v)^2 / (u + v)) ≤ u * eln (u / v) - (u - v)`. -/
theorem pinsker_scalar {u v : EReal} (hu : 0 < u) (hv : 0 < v) :
    ((2 : EReal) / 3) * (((u - v) * (u - v)) / (u + v)) ≤ u * eln (u / v) - (u - v) := by
  let x := eln (u / v)
  have hexp : eexp x = u / v := eexp_eln (div_pos hu hv)
  have hvne : v ≠ 0 := (ne_of_lt hv).symm
  have hu_eq : u = v * eexp x := by
    rw [hexp, mul_comm, div_mul_cancel hvne]
  have hpoly := eexp_pinsker_poly x
  have he2 : eexp (2 * x) = eexp x * eexp x := by
    rw [show 2 * x = x + x by grind, eexp_add]
  have hle_e : 2 * ((eexp x - 1) * (eexp x - 1)) ≤ 3 * (x * eexp x - (eexp x - 1)) * (eexp x + 1) := by
    rw [he2] at hpoly; grind
  have he1pos : 0 < eexp x + 1 := by have := eexp_pos x; grind
  have hdiv_e : ((2 : EReal) / 3) * (((eexp x - 1) * (eexp x - 1)) / (eexp x + 1)) ≤
      x * eexp x - (eexp x - 1) := by
    have h1 := (div_le_iff he1pos).mpr hle_e
    have h2 : (2 * ((eexp x - 1) * (eexp x - 1)) / (eexp x + 1)) / 3 ≤ x * eexp x - (eexp x - 1) := by
      rw [div_le_iff (by grind : (0 : EReal) < 3)]; grind
    have hL : (2 * ((eexp x - 1) * (eexp x - 1)) / (eexp x + 1)) / 3 =
        ((2 : EReal) / 3) * (((eexp x - 1) * (eexp x - 1)) / (eexp x + 1)) := by
      rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]; grind
    rwa [hL] at h2
  have hm := mul_le_mul_of_nonneg_left hdiv_e (le_of_lt hv)
  have hR_eq : v * (x * eexp x - (eexp x - 1)) = u * x - (u - v) := by
    rw [hu_eq]; grind
  have hL_eq : v * (((2 : EReal) / 3) * (((eexp x - 1) * (eexp x - 1)) / (eexp x + 1))) =
      ((2 : EReal) / 3) * (((u - v) * (u - v)) / (u + v)) := by
    have hnum : (u - v) * (u - v) = (v * v) * ((eexp x - 1) * (eexp x - 1)) := by rw [hu_eq]; grind
    have hden : u + v = v * (eexp x + 1) := by rw [hu_eq]; grind
    simp only [hnum, hden, div_eq_mul_inv, inv_mul_rev]
    have hc := mul_inv_cancel hvne
    grind
  rwa [hL_eq, hR_eq] at hm

/-- Elementary entropy-square bound: for `0 < q ≤ 1`, `(-(q * eln q))^2 ≤ 4 * q`. -/
theorem neg_mul_eln_sq_le {q : EReal} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    (-(q * eln q)) * (-(q * eln q)) ≤ 4 * q := by
  let t := eexp (eln q / 2)
  have ht_pos : 0 < t := eexp_pos _
  have ht_sq : t * t = q := by
    dsimp only [t]; rw [← eexp_add, half_add_half, eexp_eln hq0]
  have heln_inv : eln (inv t) ≤ inv t := by
    have := eln_le_sub_one (inv_pos ht_pos); grind
  have heln_t : -(eln q) = 2 * eln (inv t) := by
    rw [eln_inv ht_pos]; dsimp only [t]; rw [eln_eexp]
    have hc : (eln q / 2) * 2 = eln q := div_mul_cancel (by grind)
    grind
  have hnonneg : 0 ≤ -(q * eln q) := by
    have hle0 : eln q ≤ 0 := by rw [← eln_one]; exact eln_mono hq0 hq1
    have hmul := mul_le_mul_of_nonneg_left hle0 (le_of_lt hq0)
    grind
  have hlin : -(q * eln q) ≤ 2 * t := by
    have h1 : -(q * eln q) = q * (2 * eln (inv t)) := by rw [← heln_t]; grind
    rw [h1]
    have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left heln_inv (by grind : (0 : EReal) ≤ 2)) (le_of_lt hq0)
    have hR : q * (2 * inv t) = 2 * t := by
      have hc := mul_inv_cancel (ne_of_lt ht_pos).symm
      rw [← ht_sq]; grind
    grind
  have hsq := mul_le_mul hlin hlin hnonneg (by have := le_of_lt ht_pos; grind)
  have h4q : (2 * t) * (2 * t) = 4 * q := by rw [← ht_sq]; grind
  grind

/-! ### Part 5: Real Powers `rpow` -/

noncomputable def rpow (x y : EReal) : EReal := eexp (y * eln x)

theorem rpow_pos (x y : EReal) : 0 < rpow x y := eexp_pos _

theorem rpow_zero (x : EReal) : rpow x 0 = 1 := by
  unfold rpow; rw [zero_mul, eexp_zero]

theorem rpow_one {x : EReal} (hx : 0 < x) : rpow x 1 = x := by
  unfold rpow; rw [one_mul, eexp_eln hx]

theorem rpow_add (x y z : EReal) : rpow x (y + z) = rpow x y * rpow x z := by
  unfold rpow; rw [add_mul, eexp_add]

theorem rpow_mul (x y z : EReal) : rpow (rpow x y) z = rpow x (y * z) := by
  unfold rpow; rw [eln_eexp]; grind

theorem rpow_nat {x : EReal} (hx : 0 < x) (k : Nat) : rpow x (ofNat k) = x ^ k := by
  unfold rpow; rw [eexp_nat_mul, eexp_eln hx]

theorem rpow_mul_base {x y : EReal} (hx : 0 < x) (hy : 0 < y) (z : EReal) :
    rpow (x * y) z = rpow x z * rpow y z := by
  unfold rpow; rw [eln_mul hx hy, mul_add, eexp_add]

theorem rpow_mono_base {x y z : EReal} (hx : 0 < x) (hxy : x ≤ y) (hz : 0 ≤ z) :
    rpow x z ≤ rpow y z := by
  unfold rpow; exact eexp_mono (mul_le_mul_of_nonneg_left (eln_mono hx hxy) hz)

theorem rpow_inv_nat_pow {x : EReal} (hx : 0 < x) {k : Nat} (hk : 0 < k) :
    (rpow x (inv (ofNat k))) ^ k = x := by
  rw [← rpow_nat (rpow_pos x _) k, rpow_mul, inv_mul_cancel (ne_of_lt (ofNat_pos hk)).symm, rpow_one hx]

end EReal
end CollatzMoonshot
