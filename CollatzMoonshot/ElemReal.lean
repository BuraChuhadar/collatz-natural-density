/-!
# CollatzMoonshot.ElemReal

Self-contained, zero-Mathlib, zero-custom-axiom Bishop regular Cauchy reals (`EReal`) built
directly over Lean 4 core `Rat`, providing:
- Full ordered-field arithmetic (`+`, `-`, `*`, `/`, `⁻¹`, `abs`, `pow`, `≤`, `<`)
- Archimedean property, `Nat` floor/ceiling, density of `Rat`, and Cauchy completeness
- Finite sums `sumRangeR` with linearity, monotonicity, swapping, Cauchy-Schwarz, and weighted
  Jensen's inequality for squares
-/

namespace CollatzMoonshot

/-! ### Part 1: Helper Lemmas for Core `Rat` -/

def invNatQ (k : Nat) : Rat := (1 : Rat) / ((k : Nat) : Rat)

def ratPow (q : Rat) : Nat → Rat
  | 0 => 1
  | n + 1 => ratPow q n * q

theorem rat_natCast_mono {m n : Nat} (h : m ≤ n) : (m : Rat) ≤ (n : Rat) := by
  have hd : n = m + (n - m) := by omega
  rw [hd, Rat.natCast_add]
  have hnn : (0 : Rat) ≤ ((n - m : Nat) : Rat) := by
    induction (n - m) with
    | zero => exact Rat.le_refl
    | succ k ih =>
      rw [Rat.natCast_add]
      have h1 : (0 : Rat) ≤ ((1 : Nat) : Rat) := by grind
      grind
  grind

theorem rat_natCast_nonneg (k : Nat) : (0 : Rat) ≤ (k : Rat) :=
  rat_natCast_mono (Nat.zero_le k)

theorem rat_natCast_pos {k : Nat} (hk : 0 < k) : (0 : Rat) < (k : Rat) := by
  have hle : ((1 : Nat) : Rat) ≤ (k : Rat) := rat_natCast_mono hk
  have h01 : (0 : Rat) < ((1 : Nat) : Rat) := by grind
  grind

theorem rat_natCast_lt {m n : Nat} (h : m < n) : (m : Rat) < (n : Rat) := by
  have hle : ((m + 1 : Nat) : Rat) ≤ (n : Rat) := rat_natCast_mono h
  rw [Rat.natCast_add] at hle
  have h01 : (0 : Rat) < ((1 : Nat) : Rat) := by grind
  grind

theorem rat_natCast_ne_zero {k : Nat} (hk : 0 < k) : (k : Rat) ≠ 0 := by
  have := rat_natCast_pos hk; grind

theorem rat_mul_cancel_right {a b c : Rat} (hc : c ≠ 0) (h : a * c = b * c) : a = b := by
  have h0 : (a - b) * c = 0 := by grind
  rcases Rat.mul_eq_zero.mp h0 with h1 | h2
  · grind
  · exact absurd h2 hc

theorem rat_le_of_mul_le_mul_right {a b c : Rat} (hc : 0 < c) (h : a * c ≤ b * c) : a ≤ b :=
  Classical.byContradiction fun hgt => by
    have hlt : b < a := Rat.not_le.mp hgt
    have hpos : 0 < (a - b) * c := Rat.mul_pos (by grind) hc
    grind

theorem rat_invNatQ_pos {k : Nat} (hk : 0 < k) : (0 : Rat) < invNatQ k := by
  unfold invNatQ
  rw [Rat.div_def, Rat.one_mul, Rat.inv_pos]
  exact rat_natCast_pos hk

theorem rat_invNatQ_nonneg (k : Nat) : (0 : Rat) ≤ invNatQ k := by
  by_cases hk : k = 0
  · subst hk; unfold invNatQ; grind
  · exact Rat.le_of_lt (rat_invNatQ_pos (by omega))

theorem rat_invNatQ_mul_self {k : Nat} (hk : 0 < k) : invNatQ k * (k : Rat) = 1 := by
  unfold invNatQ
  rw [Rat.div_def, Rat.one_mul, Rat.inv_mul_cancel _ (rat_natCast_ne_zero hk)]

theorem rat_invNatQ_anti {m n : Nat} (hm : 0 < m) (hmn : m ≤ n) : invNatQ n ≤ invNatQ m := by
  have hmp : (0 : Rat) < (m : Rat) := rat_natCast_pos hm
  have hnp : (0 : Rat) < (n : Rat) := rat_natCast_pos (by omega)
  have hprod : (0 : Rat) < (m : Rat) * (n : Rat) := Rat.mul_pos hmp hnp
  apply rat_le_of_mul_le_mul_right hprod
  have h1 : invNatQ n * ((m : Rat) * (n : Rat)) = (m : Rat) := by
    rw [Rat.mul_comm (m : Rat) (n : Rat), ← Rat.mul_assoc, rat_invNatQ_mul_self (by omega), Rat.one_mul]
  have h2 : invNatQ m * ((m : Rat) * (n : Rat)) = (n : Rat) := by
    rw [← Rat.mul_assoc, rat_invNatQ_mul_self hm, Rat.one_mul]
  rw [h1, h2]
  exact rat_natCast_mono hmn

theorem rat_invNatQ_mul {a b : Nat} (ha : 0 < a) (hb : 0 < b) :
    invNatQ a * invNatQ b = invNatQ (a * b) := by
  have hab : 0 < a * b := Nat.mul_pos ha hb
  apply rat_mul_cancel_right (rat_natCast_ne_zero hab)
  rw [rat_invNatQ_mul_self hab, Rat.natCast_mul]
  calc invNatQ a * invNatQ b * ((a : Rat) * (b : Rat))
      = (invNatQ a * (a : Rat)) * (invNatQ b * (b : Rat)) := by grind
    _ = 1 * 1 := by rw [rat_invNatQ_mul_self ha, rat_invNatQ_mul_self hb]
    _ = 1 := by grind

theorem rat_nat_mul_invNatQ_mul {c k : Nat} (hc : 0 < c) (hk : 0 < k) :
    (c : Rat) * invNatQ (c * k) = invNatQ k := by
  rw [← rat_invNatQ_mul hc hk, ← Rat.mul_assoc, Rat.mul_comm (c : Rat), rat_invNatQ_mul_self hc, Rat.one_mul]

theorem rat_invNatQ_half (n : Nat) : invNatQ (2 * n + 2) + invNatQ (2 * n + 2) = invNatQ (n + 1) := by
  have h2 : (2 * n + 2 : Nat) = 2 * (n + 1) := by omega
  rw [h2]
  have h := rat_nat_mul_invNatQ_mul (c := 2) (k := n + 1) (by decide) (by omega)
  have h2r : ((2 : Nat) : Rat) = (1 : Rat) + (1 : Rat) := by grind
  rw [h2r] at h
  grind

theorem rat_abs_le_iff {x y : Rat} : x.abs ≤ y ↔ -y ≤ x ∧ x ≤ y := by
  unfold Rat.abs
  by_cases h : 0 ≤ x <;> simp only [h, ↓reduceIte] <;> grind

theorem rat_le_abs_self (x : Rat) : x ≤ x.abs := by
  unfold Rat.abs; by_cases h : 0 ≤ x <;> simp only [h, ↓reduceIte] <;> grind

theorem rat_neg_le_abs (x : Rat) : -x ≤ x.abs := by
  unfold Rat.abs; by_cases h : 0 ≤ x <;> simp only [h, ↓reduceIte] <;> grind

theorem rat_abs_add_le (x y : Rat) : (x + y).abs ≤ x.abs + y.abs := by
  rw [rat_abs_le_iff]
  have hx1 := rat_le_abs_self x; have hx2 := rat_neg_le_abs x
  have hy1 := rat_le_abs_self y; have hy2 := rat_neg_le_abs y
  grind

theorem rat_abs_sub_le (x y z : Rat) : (x - z).abs ≤ (x - y).abs + (y - z).abs := by
  have h : x - z = (x - y) + (y - z) := by grind
  rw [h]; exact rat_abs_add_le _ _

theorem rat_abs_sub_abs_le (x y : Rat) : (x.abs - y.abs).abs ≤ (x - y).abs := by
  rw [rat_abs_le_iff]
  have h1 : x.abs ≤ (x - y).abs + y.abs := by
    have := rat_abs_add_le (x - y) y
    have heq : (x - y) + y = x := by grind
    rw [heq] at this; exact this
  have h2 : y.abs ≤ (y - x).abs + x.abs := by
    have := rat_abs_add_le (y - x) x
    have heq : (y - x) + x = y := by grind
    rw [heq] at this; exact this
  rw [Rat.abs_sub_comm] at h2
  grind

theorem rat_abs_mul (x y : Rat) : (x * y).abs = x.abs * y.abs := by
  unfold Rat.abs
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
  · have hxy : 0 ≤ x * y := by
      have := Rat.mul_le_mul_of_nonneg_left hy hx; grind
    simp only [hx, hy, hxy, ↓reduceIte]
  · have hy' : y ≤ 0 := Rat.le_of_lt (Rat.not_le.mp hy)
    have hxy : x * y ≤ 0 := by
      have := Rat.mul_le_mul_of_nonneg_left hy' hx; grind
    by_cases h0 : x * y = 0
    · have h0' : 0 ≤ x * y := by grind
      simp only [hx, hy, h0', ↓reduceIte]; grind
    · have hn : ¬ (0 ≤ x * y) := by grind
      simp only [hx, hy, hn, ↓reduceIte]; grind
  · have hx' : x ≤ 0 := Rat.le_of_lt (Rat.not_le.mp hx)
    have hxy : x * y ≤ 0 := by
      have := Rat.mul_le_mul_of_nonneg_left hx' hy; grind
    by_cases h0 : x * y = 0
    · have h0' : 0 ≤ x * y := by grind
      simp only [hx, hy, h0', ↓reduceIte]; grind
    · have hn : ¬ (0 ≤ x * y) := by grind
      simp only [hx, hy, hn, ↓reduceIte]; grind
  · have hx' : 0 ≤ -x := by grind
    have hy' : 0 ≤ -y := by grind
    have hxy : 0 ≤ x * y := by
      have := Rat.mul_le_mul_of_nonneg_left hy' hx'
      have heq : (-x) * (-y) = x * y := by grind
      grind
    simp only [hx, hy, hxy, ↓reduceIte]; grind

theorem rat_exists_nat_ge (x : Rat) : ∃ n : Nat, x ≤ (n : Rat) := by
  refine ⟨x.ceil.toNat, ?_⟩
  have h1 : x ≤ (x.ceil : Rat) := Rat.le_ceil
  let d : Nat := ((x.ceil.toNat : Int) - x.ceil).toNat
  have hZ : (x.ceil.toNat : Int) = x.ceil + (d : Int) := by dsimp only [d]; omega
  have hQ : ((x.ceil.toNat : Int) : Rat) = (x.ceil : Rat) + ((d : Int) : Rat) := by
    rw [← Rat.intCast_add]; exact congrArg (fun z : Int => (z : Rat)) hZ
  have hnn : (0 : Rat) ≤ (d : Rat) := rat_natCast_nonneg d
  have hcast1 : ((x.ceil.toNat : Int) : Rat) = (x.ceil.toNat : Rat) := rfl
  have hcast2 : ((d : Int) : Rat) = (d : Rat) := rfl
  rw [hcast1, hcast2] at hQ
  grind

theorem rat_exists_invNatQ_lt {ε : Rat} (hε : 0 < ε) : ∃ k : Nat, 0 < k ∧ invNatQ k < ε := by
  obtain ⟨n, hn⟩ := rat_exists_nat_ge (ε⁻¹)
  refine ⟨n + 1, by omega, ?_⟩
  have hlt : ε⁻¹ < ((n + 1 : Nat) : Rat) := by
    have := rat_natCast_lt (m := n) (n := n + 1) (by omega); grind
  have hnp : (0 : Rat) < ((n + 1 : Nat) : Rat) := rat_natCast_pos (by omega)
  exact Classical.byContradiction fun hge => by
    have hle : ε ≤ invNatQ (n + 1) := Rat.not_lt.mp hge
    have hm := Rat.mul_le_mul_of_nonneg_left hle (Rat.le_of_lt (Rat.inv_pos.mpr hε))
    rw [Rat.inv_mul_cancel _ (by grind)] at hm
    have hm2 := Rat.mul_le_mul_of_nonneg_left hm (Rat.le_of_lt hnp)
    have hR : ((n + 1 : Nat) : Rat) * (ε⁻¹ * invNatQ (n + 1)) = ε⁻¹ := by
      rw [Rat.mul_comm ε⁻¹ (invNatQ (n + 1)), ← Rat.mul_assoc, Rat.mul_comm ((n + 1 : Nat) : Rat),
          rat_invNatQ_mul_self (by omega), Rat.one_mul]
    rw [Rat.mul_one, hR] at hm2
    grind

theorem rat_le_of_forall_add_mul_invNatQ {x y c : Rat} (hc : 0 ≤ c)
    (h : ∀ k : Nat, x ≤ y + c * invNatQ (k + 1)) : x ≤ y :=
  Classical.byContradiction fun hgt => by
    have hδ : 0 < x - y := by grind
    by_cases hc0 : c = 0
    · have h0 := h 0; rw [hc0] at h0; grind
    · have hcp : 0 < c := by grind
      have hε : 0 < (x - y) * c⁻¹ := Rat.mul_pos hδ (Rat.inv_pos.mpr hcp)
      obtain ⟨k, hk, hlt⟩ := rat_exists_invNatQ_lt hε
      have hk1 : k = (k - 1) + 1 := by omega
      have hstep := h (k - 1)
      rw [← hk1] at hstep
      have hm : c * invNatQ k < c * ((x - y) * c⁻¹) := by
        have hd : 0 < c * ((x - y) * c⁻¹ - invNatQ k) := Rat.mul_pos hcp (by grind)
        grind
      have hR : c * ((x - y) * c⁻¹) = x - y := by
        rw [← Rat.mul_assoc, Rat.mul_comm c (x - y), Rat.mul_assoc,
            Rat.mul_inv_cancel _ hc0, Rat.mul_one]
      rw [hR] at hm
      grind

/-! ### Part 2: Bishop Regular Cauchy Reals `EReal` -/

structure ERealRaw where
  seq : Nat → Rat
  reg : ∀ m n : Nat, (seq m - seq n).abs ≤ invNatQ (m + 1) + invNatQ (n + 1)

def ERealRaw.equiv (x y : ERealRaw) : Prop :=
  ∀ n : Nat, (x.seq n - y.seq n).abs ≤ invNatQ (n + 1) + invNatQ (n + 1)

theorem ERealRaw.equiv_refl (x : ERealRaw) : x.equiv x := by
  intro n
  have h0 : (x.seq n - x.seq n).abs = 0 := by
    have : x.seq n - x.seq n = 0 := by grind
    rw [this]; grind
  rw [h0]
  have := rat_invNatQ_nonneg (n + 1)
  grind

theorem ERealRaw.equiv_symm {x y : ERealRaw} (h : x.equiv y) : y.equiv x := by
  intro n; rw [Rat.abs_sub_comm]; exact h n

theorem ERealRaw.equiv_trans {x y z : ERealRaw} (h1 : x.equiv y) (h2 : y.equiv z) : x.equiv z := by
  intro n
  apply rat_le_of_forall_add_mul_invNatQ (c := 6) (by grind)
  intro k
  have t1 := rat_abs_sub_le (x.seq n) (x.seq k) (z.seq n)
  have t2 := rat_abs_sub_le (x.seq k) (y.seq k) (z.seq n)
  have t3 := rat_abs_sub_le (y.seq k) (z.seq k) (z.seq n)
  have r1 := x.reg n k
  have r2 := h1 k
  have r3 := h2 k
  have r4 := z.reg k n
  grind

def ERealSetoid : Setoid ERealRaw where
  r := ERealRaw.equiv
  iseqv := ⟨ERealRaw.equiv_refl, ERealRaw.equiv_symm, ERealRaw.equiv_trans⟩

def EReal : Type := Quotient ERealSetoid

namespace EReal

private def mkR (a : ERealRaw) : EReal := Quotient.mk ERealSetoid a

private theorem soundR {a b : ERealRaw} (h : a.equiv b) : mkR a = mkR b :=
  Quotient.sound h

private theorem exists_rep (x : EReal) : ∃ a : ERealRaw, mkR a = x :=
  Quotient.exists_rep x

private theorem rawEquiv_of_forall_pos {x y : ERealRaw}
    (h : ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n ≥ N, (x.seq n - y.seq n).abs ≤ ε) :
    x.equiv y := by
  intro n
  apply rat_le_of_forall_add_mul_invNatQ (c := 3) (by grind)
  intro k
  obtain ⟨N, hN⟩ := h (invNatQ (k + 1)) (rat_invNatQ_pos (by omega))
  let m := max N k
  have t1 := rat_abs_sub_le (x.seq n) (x.seq m) (y.seq n)
  have t2 := rat_abs_sub_le (x.seq m) (y.seq m) (y.seq n)
  have r1 := x.reg n m
  have r2 := hN m (Nat.le_max_left N k)
  have r3 := y.reg m n
  have ha : invNatQ (m + 1) ≤ invNatQ (k + 1) :=
    rat_invNatQ_anti (by omega) (by have := Nat.le_max_right N k; omega)
  grind

private theorem rawEquiv_forall_pos {x y : ERealRaw} (h : x.equiv y) :
    ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n ≥ N, (x.seq n - y.seq n).abs ≤ ε := by
  intro ε hε
  obtain ⟨k, hk, hlt⟩ := rat_exists_invNatQ_lt (ε := ε * ((2 : Nat) : Rat)⁻¹)
    (Rat.mul_pos hε (Rat.inv_pos.mpr (rat_natCast_pos (by decide))))
  refine ⟨k, fun n hn => ?_⟩
  have h1 := h n
  have h2 : invNatQ (n + 1) ≤ invNatQ k := rat_invNatQ_anti hk (by omega)
  have h2r : ((2 : Nat) : Rat) = 2 := by grind
  have hlt2 : invNatQ k + invNatQ k ≤ ε := by
    have hm := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt hlt) (rat_natCast_nonneg 2)
    rw [Rat.mul_comm ε, ← Rat.mul_assoc, Rat.mul_inv_cancel _ (rat_natCast_ne_zero (by decide)),
        Rat.one_mul, h2r] at hm
    grind
  grind

private theorem raw_shift_le (x : ERealRaw) {m n : Nat} (hmn : n ≤ m) :
    (x.seq m - x.seq n).abs ≤ invNatQ (n + 1) + invNatQ (n + 1) := by
  have h1 := x.reg m n
  have h2 := rat_invNatQ_anti (m := n + 1) (n := m + 1) (by omega) (by omega)
  grind

private def rawConst (q : Rat) : ERealRaw where
  seq := fun _ => q
  reg := fun m n => by
    have h0 : (q - q).abs = 0 := by
      have : q - q = 0 := by grind
      rw [this]; grind
    rw [h0]
    have := rat_invNatQ_nonneg (m + 1)
    have := rat_invNatQ_nonneg (n + 1)
    grind

def ofRat (q : Rat) : EReal := mkR (rawConst q)
def ofNat (n : Nat) : EReal := ofRat (n : Rat)
def ofInt (n : Int) : EReal := ofRat (n : Rat)

instance : OfNat EReal n := ⟨ofNat n⟩
instance : Zero EReal := ⟨ofNat 0⟩
instance : One EReal := ⟨ofNat 1⟩

private def rawAdd (x y : ERealRaw) : ERealRaw where
  seq := fun n => x.seq (2 * n + 1) + y.seq (2 * n + 1)
  reg := fun m n => by
    have heq : (x.seq (2 * m + 1) + y.seq (2 * m + 1)) - (x.seq (2 * n + 1) + y.seq (2 * n + 1)) =
        (x.seq (2 * m + 1) - x.seq (2 * n + 1)) + (y.seq (2 * m + 1) - y.seq (2 * n + 1)) := by grind
    rw [heq]
    have h1 := rat_abs_add_le (x.seq (2 * m + 1) - x.seq (2 * n + 1))
      (y.seq (2 * m + 1) - y.seq (2 * n + 1))
    have rx := x.reg (2 * m + 1) (2 * n + 1)
    have ry := y.reg (2 * m + 1) (2 * n + 1)
    have hm := rat_invNatQ_half m
    have hn := rat_invNatQ_half n
    grind

private def rawNeg (x : ERealRaw) : ERealRaw where
  seq := fun n => -(x.seq n)
  reg := fun m n => by
    have heq : -x.seq m - -x.seq n = -(x.seq m - x.seq n) := by grind
    rw [heq, Rat.abs_neg]
    exact x.reg m n

private def rawAbs (x : ERealRaw) : ERealRaw where
  seq := fun n => (x.seq n).abs
  reg := fun m n => Rat.le_trans (rat_abs_sub_abs_le _ _) (x.reg m n)

private def rawBound (x : ERealRaw) : Nat :=
  (x.seq 0).abs.ceil.toNat + 2

private theorem rawBound_pos (x : ERealRaw) : 0 < rawBound x := by
  unfold rawBound; omega

private theorem raw_abs_le_bound (x : ERealRaw) (n : Nat) :
    (x.seq n).abs ≤ ((rawBound x : Nat) : Rat) := by
  have h1 : (x.seq n).abs ≤ (x.seq 0).abs + (x.seq n - x.seq 0).abs := by
    have := rat_abs_add_le (x.seq 0) (x.seq n - x.seq 0)
    have heq : x.seq 0 + (x.seq n - x.seq 0) = x.seq n := by grind
    rw [heq] at this; grind
  have h2 := x.reg n 0
  have h4 : invNatQ 1 = 1 := by unfold invNatQ; grind
  have h3 : invNatQ (n + 1) ≤ 1 := by
    have := rat_invNatQ_anti (m := 1) (n := n + 1) (by decide) (by omega)
    grind
  have h5 : (x.seq 0).abs ≤ ((x.seq 0).abs.ceil.toNat : Rat) := by
    have hc : (x.seq 0).abs ≤ ((x.seq 0).abs.ceil : Rat) := Rat.le_ceil
    let d : Nat := (((x.seq 0).abs.ceil.toNat : Int) - (x.seq 0).abs.ceil).toNat
    have hZ : ((x.seq 0).abs.ceil.toNat : Int) = (x.seq 0).abs.ceil + (d : Int) := by dsimp only [d]; omega
    have hQ : (((x.seq 0).abs.ceil.toNat : Int) : Rat) = ((x.seq 0).abs.ceil : Rat) + ((d : Int) : Rat) := by
      rw [← Rat.intCast_add]; exact congrArg (fun z : Int => (z : Rat)) hZ
    have hnn := rat_natCast_nonneg d
    have hcast1 : (((x.seq 0).abs.ceil.toNat : Int) : Rat) = ((x.seq 0).abs.ceil.toNat : Rat) := rfl
    have hcast2 : ((d : Int) : Rat) = (d : Rat) := rfl
    rw [hcast1, hcast2] at hQ
    grind
  unfold rawBound
  rw [Rat.natCast_add]
  have h2r : ((2 : Nat) : Rat) = 1 + 1 := by grind
  rw [h2r]
  grind

private def rawMul (x y : ERealRaw) : ERealRaw :=
  let B := max (rawBound x) (rawBound y)
  { seq := fun n => x.seq (2 * B * (n + 1) - 1) * y.seq (2 * B * (n + 1) - 1)
    reg := fun m n => by
      have hB : 0 < B := Nat.lt_of_lt_of_le (rawBound_pos x) (Nat.le_max_left _ _)
      have hBm : 2 * B * (m + 1) - 1 + 1 = 2 * B * (m + 1) := by
        have : 1 ≤ 2 * B * (m + 1) := Nat.mul_pos (Nat.mul_pos (by decide) hB) (by omega)
        omega
      have hBn : 2 * B * (n + 1) - 1 + 1 = 2 * B * (n + 1) := by
        have : 1 ≤ 2 * B * (n + 1) := Nat.mul_pos (Nat.mul_pos (by decide) hB) (by omega)
        omega
      let im := 2 * B * (m + 1) - 1
      let in_ := 2 * B * (n + 1) - 1
      have hsplit : x.seq im * y.seq im - x.seq in_ * y.seq in_ =
          x.seq im * (y.seq im - y.seq in_) + (x.seq im - x.seq in_) * y.seq in_ := by grind
      rw [hsplit]
      have htri := rat_abs_add_le (x.seq im * (y.seq im - y.seq in_)) ((x.seq im - x.seq in_) * y.seq in_)
      rw [rat_abs_mul, rat_abs_mul] at htri
      have hbx : (x.seq im).abs ≤ (B : Rat) :=
        Rat.le_trans (raw_abs_le_bound x im) (rat_natCast_mono (Nat.le_max_left _ _))
      have hby : (y.seq in_).abs ≤ (B : Rat) :=
        Rat.le_trans (raw_abs_le_bound y in_) (rat_natCast_mono (Nat.le_max_right _ _))
      have hBnn : (0 : Rat) ≤ (B : Rat) := rat_natCast_nonneg B
      have ht1 : (x.seq im).abs * (y.seq im - y.seq in_).abs ≤
          (B : Rat) * (invNatQ (im + 1) + invNatQ (in_ + 1)) :=
        Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hbx Rat.abs_nonneg)
          (Rat.mul_le_mul_of_nonneg_left (y.reg im in_) hBnn)
      have ht2 : (x.seq im - x.seq in_).abs * (y.seq in_).abs ≤
          (B : Rat) * (invNatQ (im + 1) + invNatQ (in_ + 1)) := by
        rw [Rat.mul_comm]
        exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hby Rat.abs_nonneg)
          (Rat.mul_le_mul_of_nonneg_left (x.reg im in_) hBnn)
      have him_eq : (B : Rat) * invNatQ (im + 1) = invNatQ (2 * m + 2) := by
        dsimp only [im]; rw [hBm]
        have hrew : 2 * B * (m + 1) = B * (2 * m + 2) := by
          rw [Nat.mul_comm 2 B, Nat.mul_assoc B 2 (m + 1)]; exact congrArg (B * ·) (by omega)
        rw [hrew]; exact rat_nat_mul_invNatQ_mul hB (by omega)
      have hin_eq : (B : Rat) * invNatQ (in_ + 1) = invNatQ (2 * n + 2) := by
        dsimp only [in_]; rw [hBn]
        have hrew : 2 * B * (n + 1) = B * (2 * n + 2) := by
          rw [Nat.mul_comm 2 B, Nat.mul_assoc B 2 (n + 1)]; exact congrArg (B * ·) (by omega)
        rw [hrew]; exact rat_nat_mul_invNatQ_mul hB (by omega)
      have hm_half := rat_invNatQ_half m
      have hn_half := rat_invNatQ_half n
      have hdist : (B : Rat) * (invNatQ (im + 1) + invNatQ (in_ + 1)) =
          (B : Rat) * invNatQ (im + 1) + (B : Rat) * invNatQ (in_ + 1) := by grind
      rw [hdist, him_eq, hin_eq] at ht1 ht2
      grind }

private theorem rawAdd_resp (x1 y1 x2 y2 : ERealRaw)
    (hx : x1.equiv x2) (hy : y1.equiv y2) : (rawAdd x1 y1).equiv (rawAdd x2 y2) := by
  apply rawEquiv_of_forall_pos
  intro ε hε
  obtain ⟨N1, hN1⟩ := rawEquiv_forall_pos hx (ε / 2) (by
    rw [Rat.div_def]; exact Rat.mul_pos hε (Rat.inv_pos.mpr (by grind)))
  obtain ⟨N2, hN2⟩ := rawEquiv_forall_pos hy (ε / 2) (by
    rw [Rat.div_def]; exact Rat.mul_pos hε (Rat.inv_pos.mpr (by grind)))
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have h1 : N1 ≤ 2 * n + 1 := by have := Nat.le_max_left N1 N2; omega
  have h2 : N2 ≤ 2 * n + 1 := by have := Nat.le_max_right N1 N2; omega
  change ((x1.seq (2 * n + 1) + y1.seq (2 * n + 1)) - (x2.seq (2 * n + 1) + y2.seq (2 * n + 1))).abs ≤ ε
  have heq : (x1.seq (2 * n + 1) + y1.seq (2 * n + 1)) - (x2.seq (2 * n + 1) + y2.seq (2 * n + 1)) =
      (x1.seq (2 * n + 1) - x2.seq (2 * n + 1)) + (y1.seq (2 * n + 1) - y2.seq (2 * n + 1)) := by grind
  rw [heq]
  have ht := rat_abs_add_le (x1.seq (2 * n + 1) - x2.seq (2 * n + 1)) (y1.seq (2 * n + 1) - y2.seq (2 * n + 1))
  have a1 := hN1 (2 * n + 1) h1
  have a2 := hN2 (2 * n + 1) h2
  have hhalf : ε / 2 + ε / 2 = ε := by grind
  grind

private theorem rawNeg_resp (x1 x2 : ERealRaw) (hx : x1.equiv x2) :
    (rawNeg x1).equiv (rawNeg x2) := by
  intro n
  change (-x1.seq n - -x2.seq n).abs ≤ _
  have heq : -x1.seq n - -x2.seq n = -(x1.seq n - x2.seq n) := by grind
  rw [heq, Rat.abs_neg]
  exact hx n

private theorem rawAbs_resp (x1 x2 : ERealRaw) (hx : x1.equiv x2) :
    (rawAbs x1).equiv (rawAbs x2) :=
  fun n => Rat.le_trans (rat_abs_sub_abs_le _ _) (hx n)

private theorem rawMul_resp (x1 y1 x2 y2 : ERealRaw)
    (hx : x1.equiv x2) (hy : y1.equiv y2) : (rawMul x1 y1).equiv (rawMul x2 y2) := by
  apply rawEquiv_of_forall_pos
  intro ε hε
  let B1 := max (rawBound x1) (rawBound y1)
  let B2 := max (rawBound x2) (rawBound y2)
  let M := max B1 B2
  have hM : 0 < M := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (rawBound_pos x1) (Nat.le_max_left _ _)) (Nat.le_max_left _ _)
  have hMp : (0 : Rat) < (M : Rat) := rat_natCast_pos hM
  let δ := ε * ((6 : Rat) * (M : Rat))⁻¹
  have hδ : 0 < δ := Rat.mul_pos hε (Rat.inv_pos.mpr (Rat.mul_pos (by grind) hMp))
  obtain ⟨Nx, hNx⟩ := rawEquiv_forall_pos hx δ hδ
  obtain ⟨Ny, hNy⟩ := rawEquiv_forall_pos hy δ hδ
  obtain ⟨K, hK, hKlt⟩ := rat_exists_invNatQ_lt hδ
  let N := max (max Nx Ny) K
  refine ⟨N, fun n hn => ?_⟩
  let i1 := 2 * B1 * (n + 1) - 1
  let i2 := 2 * B2 * (n + 1) - 1
  have hB1 : 1 ≤ B1 := Nat.lt_of_lt_of_le (rawBound_pos x1) (Nat.le_max_left _ _)
  have hB2 : 1 ≤ B2 := Nat.lt_of_lt_of_le (rawBound_pos x2) (Nat.le_max_left _ _)
  have hi1_ge : N ≤ i1 := by
    have : 2 * B1 * (n + 1) ≥ 2 * (n + 1) := Nat.mul_le_mul_right (n + 1) (Nat.mul_le_mul_left 2 hB1)
    dsimp only [i1]; omega
  have hi2_ge : N ≤ i2 := by
    have : 2 * B2 * (n + 1) ≥ 2 * (n + 1) := Nat.mul_le_mul_right (n + 1) (Nat.mul_le_mul_left 2 hB2)
    dsimp only [i2]; omega
  change (x1.seq i1 * y1.seq i1 - x2.seq i2 * y2.seq i2).abs ≤ ε
  have hsplit : x1.seq i1 * y1.seq i1 - x2.seq i2 * y2.seq i2 =
      x1.seq i1 * (y1.seq i1 - y2.seq i2) + (x1.seq i1 - x2.seq i2) * y2.seq i2 := by grind
  rw [hsplit]
  have ht := rat_abs_add_le (x1.seq i1 * (y1.seq i1 - y2.seq i2)) ((x1.seq i1 - x2.seq i2) * y2.seq i2)
  rw [rat_abs_mul, rat_abs_mul] at ht
  have hx1M : (x1.seq i1).abs ≤ (M : Rat) :=
    Rat.le_trans (raw_abs_le_bound x1 i1) (rat_natCast_mono (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)))
  have hy2M : (y2.seq i2).abs ≤ (M : Rat) :=
    Rat.le_trans (raw_abs_le_bound y2 i2) (rat_natCast_mono (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
  have h1k : invNatQ (i1 + 1) ≤ invNatQ K := rat_invNatQ_anti hK (by have := Nat.le_max_right (max Nx Ny) K; omega)
  have h2k : invNatQ (i2 + 1) ≤ invNatQ K := rat_invNatQ_anti hK (by have := Nat.le_max_right (max Nx Ny) K; omega)
  have hy_diff : (y1.seq i1 - y2.seq i2).abs ≤ 3 * δ := by
    have h1 := rat_abs_sub_le (y1.seq i1) (y2.seq i1) (y2.seq i2)
    have ha := hNy i1 (Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)) hi1_ge)
    have hb := y2.reg i1 i2
    grind
  have hx_diff : (x1.seq i1 - x2.seq i2).abs ≤ 3 * δ := by
    have h1 := rat_abs_sub_le (x1.seq i1) (x2.seq i1) (x2.seq i2)
    have ha := hNx i1 (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)) hi1_ge)
    have hb := x2.reg i1 i2
    grind
  have hMnn : (0 : Rat) ≤ (M : Rat) := rat_natCast_nonneg M
  have hp1 : (x1.seq i1).abs * (y1.seq i1 - y2.seq i2).abs ≤ (M : Rat) * (3 * δ) :=
    Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hx1M Rat.abs_nonneg)
      (Rat.mul_le_mul_of_nonneg_left hy_diff hMnn)
  have hp2 : (x1.seq i1 - x2.seq i2).abs * (y2.seq i2).abs ≤ (M : Rat) * (3 * δ) := by
    rw [Rat.mul_comm]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hy2M Rat.abs_nonneg)
      (Rat.mul_le_mul_of_nonneg_left hx_diff hMnn)
  have hsum : (M : Rat) * (3 * δ) + (M : Rat) * (3 * δ) = ε := by
    dsimp only [δ]
    have h6M : (6 : Rat) * (M : Rat) ≠ 0 := by grind
    calc (M : Rat) * (3 * (ε * ((6 : Rat) * (M : Rat))⁻¹)) +
          (M : Rat) * (3 * (ε * ((6 : Rat) * (M : Rat))⁻¹))
        = ε * (((6 : Rat) * (M : Rat)) * ((6 : Rat) * (M : Rat))⁻¹) := by grind
      _ = ε * 1 := by rw [Rat.mul_inv_cancel _ h6M]
      _ = ε := Rat.mul_one ε
  grind

def add : EReal → EReal → EReal :=
  Quotient.lift₂ (fun x y => mkR (rawAdd x y))
    (fun _ _ _ _ hx hy => soundR (rawAdd_resp _ _ _ _ hx hy))

def neg : EReal → EReal :=
  Quotient.lift (fun x => mkR (rawNeg x))
    (fun _ _ hx => soundR (rawNeg_resp _ _ hx))

def sub (x y : EReal) : EReal := add x (neg y)

def mul : EReal → EReal → EReal :=
  Quotient.lift₂ (fun x y => mkR (rawMul x y))
    (fun _ _ _ _ hx hy => soundR (rawMul_resp _ _ _ _ hx hy))

def abs : EReal → EReal :=
  Quotient.lift (fun x => mkR (rawAbs x))
    (fun _ _ hx => soundR (rawAbs_resp _ _ hx))

instance : Add EReal := ⟨add⟩
instance : Neg EReal := ⟨neg⟩
instance : Sub EReal := ⟨sub⟩
instance : Mul EReal := ⟨mul⟩

def pow (x : EReal) : Nat → EReal
  | 0 => 1
  | n + 1 => pow x n * x

instance : Pow EReal Nat := ⟨pow⟩

/-! #### Order on `EReal` -/

private def rawLe (x y : ERealRaw) : Prop :=
  ∀ n : Nat, x.seq n ≤ y.seq n + invNatQ (n + 1) + invNatQ (n + 1)

private theorem rawLe_of_forall_pos {x y : ERealRaw}
    (h : ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n ≥ N, x.seq n ≤ y.seq n + ε) :
    rawLe x y := by
  intro n
  apply rat_le_of_forall_add_mul_invNatQ (c := 3) (by grind)
  intro k
  obtain ⟨N, hN⟩ := h (invNatQ (k + 1)) (rat_invNatQ_pos (by omega))
  let m := max N k
  have h1 := rat_abs_le_iff.mp (x.reg n m)
  have h2 := hN m (Nat.le_max_left N k)
  have h3 := rat_abs_le_iff.mp (y.reg m n)
  have ha : invNatQ (m + 1) ≤ invNatQ (k + 1) :=
    rat_invNatQ_anti (by omega) (by have := Nat.le_max_right N k; omega)
  grind

private theorem rawLe_resp (x1 y1 x2 y2 : ERealRaw)
    (hx : x1.equiv x2) (hy : y1.equiv y2) : rawLe x1 y1 = rawLe x2 y2 := by
  apply propext
  constructor <;> intro hle
  · apply rawLe_of_forall_pos
    intro ε hε
    obtain ⟨N1, hN1⟩ := rawEquiv_forall_pos hx (ε / 4) (by rw [Rat.div_def]; exact Rat.mul_pos hε (Rat.inv_pos.mpr (by grind)))
    obtain ⟨N2, hN2⟩ := rawEquiv_forall_pos hy (ε / 4) (by rw [Rat.div_def]; exact Rat.mul_pos hε (Rat.inv_pos.mpr (by grind)))
    obtain ⟨K, hK, hKlt⟩ := rat_exists_invNatQ_lt (ε := ε / 4) (by rw [Rat.div_def]; exact Rat.mul_pos hε (Rat.inv_pos.mpr (by grind)))
    refine ⟨max (max N1 N2) K, fun n hn => ?_⟩
    have a1 := rat_abs_le_iff.mp (hN1 n (by have := Nat.le_max_left (max N1 N2) K; have := Nat.le_max_left N1 N2; omega))
    have a2 := rat_abs_le_iff.mp (hN2 n (by have := Nat.le_max_left (max N1 N2) K; have := Nat.le_max_right N1 N2; omega))
    have a3 := hle n
    have a4 : invNatQ (n + 1) ≤ invNatQ K := rat_invNatQ_anti hK (by have := Nat.le_max_right (max N1 N2) K; omega)
    grind
  · apply rawLe_of_forall_pos
    intro ε hε
    obtain ⟨N1, hN1⟩ := rawEquiv_forall_pos hx (ε / 4) (by rw [Rat.div_def]; exact Rat.mul_pos hε (Rat.inv_pos.mpr (by grind)))
    obtain ⟨N2, hN2⟩ := rawEquiv_forall_pos hy (ε / 4) (by rw [Rat.div_def]; exact Rat.mul_pos hε (Rat.inv_pos.mpr (by grind)))
    obtain ⟨K, hK, hKlt⟩ := rat_exists_invNatQ_lt (ε := ε / 4) (by rw [Rat.div_def]; exact Rat.mul_pos hε (Rat.inv_pos.mpr (by grind)))
    refine ⟨max (max N1 N2) K, fun n hn => ?_⟩
    have a1 := rat_abs_le_iff.mp (hN1 n (by have := Nat.le_max_left (max N1 N2) K; have := Nat.le_max_left N1 N2; omega))
    have a2 := rat_abs_le_iff.mp (hN2 n (by have := Nat.le_max_left (max N1 N2) K; have := Nat.le_max_right N1 N2; omega))
    have a3 := hle n
    have a4 : invNatQ (n + 1) ≤ invNatQ K := rat_invNatQ_anti hK (by have := Nat.le_max_right (max N1 N2) K; omega)
    grind

def le : EReal → EReal → Prop :=
  Quotient.lift₂ rawLe rawLe_resp

def lt (x y : EReal) : Prop := le x y ∧ x ≠ y

instance : LE EReal := ⟨le⟩
instance : LT EReal := ⟨lt⟩

/-! #### Ring & Order Proofs for `EReal` -/

theorem add_comm (x y : EReal) : x + y = y + x := by
  obtain ⟨a, rfl⟩ := exists_rep x
  obtain ⟨b, rfl⟩ := exists_rep y
  apply soundR; intro n
  change ((a.seq (2 * n + 1) + b.seq (2 * n + 1)) - (b.seq (2 * n + 1) + a.seq (2 * n + 1))).abs ≤ _
  have h0 : (a.seq (2 * n + 1) + b.seq (2 * n + 1)) - (b.seq (2 * n + 1) + a.seq (2 * n + 1)) = 0 := by grind
  rw [h0]; have := rat_invNatQ_nonneg (n + 1); grind

theorem add_assoc (x y z : EReal) : (x + y) + z = x + (y + z) := by
  obtain ⟨a, rfl⟩ := exists_rep x
  obtain ⟨b, rfl⟩ := exists_rep y
  obtain ⟨c, rfl⟩ := exists_rep z
  apply soundR
  apply rawEquiv_of_forall_pos
  intro ε hε
  obtain ⟨K, hK, hKlt⟩ := rat_exists_invNatQ_lt (ε := ε / 6)
    (by rw [Rat.div_def]; exact Rat.mul_pos hε (Rat.inv_pos.mpr (by grind)))
  refine ⟨K, fun n hn => ?_⟩
  change (((a.seq (2 * (2 * n + 1) + 1) + b.seq (2 * (2 * n + 1) + 1)) + c.seq (2 * n + 1)) -
    (a.seq (2 * n + 1) + (b.seq (2 * (2 * n + 1) + 1) + c.seq (2 * (2 * n + 1) + 1)))).abs ≤ ε
  have heq : ((a.seq (2 * (2 * n + 1) + 1) + b.seq (2 * (2 * n + 1) + 1)) + c.seq (2 * n + 1)) -
      (a.seq (2 * n + 1) + (b.seq (2 * (2 * n + 1) + 1) + c.seq (2 * (2 * n + 1) + 1))) =
      (a.seq (2 * (2 * n + 1) + 1) - a.seq (2 * n + 1)) + (c.seq (2 * n + 1) - c.seq (2 * (2 * n + 1) + 1)) := by grind
  rw [heq]
  have htri := rat_abs_add_le (a.seq (2 * (2 * n + 1) + 1) - a.seq (2 * n + 1))
    (c.seq (2 * n + 1) - c.seq (2 * (2 * n + 1) + 1))
  have ra := a.reg (2 * (2 * n + 1) + 1) (2 * n + 1)
  have rc := c.reg (2 * n + 1) (2 * (2 * n + 1) + 1)
  have h1 : invNatQ (2 * (2 * n + 1) + 1 + 1) ≤ invNatQ K := rat_invNatQ_anti hK (by omega)
  have h2 : invNatQ (2 * n + 1 + 1) ≤ invNatQ K := rat_invNatQ_anti hK (by omega)
  grind

theorem zero_add (x : EReal) : 0 + x = x := by
  obtain ⟨a, rfl⟩ := exists_rep x
  apply soundR; intro n
  change ((0 + a.seq (2 * n + 1)) - a.seq n).abs ≤ _
  rw [Rat.zero_add]
  exact raw_shift_le a (by omega)

theorem add_zero (x : EReal) : x + 0 = x := by
  rw [add_comm, zero_add]

theorem add_neg_cancel (x : EReal) : x + -x = 0 := by
  obtain ⟨a, rfl⟩ := exists_rep x
  apply soundR; intro n
  change ((a.seq (2 * n + 1) + -a.seq (2 * n + 1)) - 0).abs ≤ _
  have h0 : a.seq (2 * n + 1) + -a.seq (2 * n + 1) - 0 = 0 := by grind
  rw [h0]; have := rat_invNatQ_nonneg (n + 1); grind

theorem neg_add_cancel (x : EReal) : -x + x = 0 := by
  rw [add_comm, add_neg_cancel]

theorem sub_eq_add_neg (x y : EReal) : x - y = x + -y := rfl

theorem sub_self (x : EReal) : x - x = 0 := add_neg_cancel x

theorem neg_neg (x : EReal) : -(-x) = x := by
  obtain ⟨a, rfl⟩ := exists_rep x
  apply soundR; intro n
  change (-(-a.seq n) - a.seq n).abs ≤ _
  have h0 : -(-a.seq n) - a.seq n = 0 := by grind
  rw [h0]; have := rat_invNatQ_nonneg (n + 1); grind

theorem neg_add (x y : EReal) : -(x + y) = -x + -y := by
  obtain ⟨a, rfl⟩ := exists_rep x
  obtain ⟨b, rfl⟩ := exists_rep y
  apply soundR; intro n
  change (-(a.seq (2 * n + 1) + b.seq (2 * n + 1)) - (-a.seq (2 * n + 1) + -b.seq (2 * n + 1))).abs ≤ _
  have h0 : -(a.seq (2 * n + 1) + b.seq (2 * n + 1)) - (-a.seq (2 * n + 1) + -b.seq (2 * n + 1)) = 0 := by grind
  rw [h0]; have := rat_invNatQ_nonneg (n + 1); grind

theorem neg_zero : -(0 : EReal) = 0 := by
  have h := add_neg_cancel (0 : EReal)
  rwa [zero_add] at h

theorem mul_comm (x y : EReal) : x * y = y * x := by
  obtain ⟨a, rfl⟩ := exists_rep x
  obtain ⟨b, rfl⟩ := exists_rep y
  apply soundR; intro n
  have hmax : max (rawBound a) (rawBound b) = max (rawBound b) (rawBound a) := Nat.max_comm _ _
  change (a.seq (2 * max (rawBound a) (rawBound b) * (n + 1) - 1) *
      b.seq (2 * max (rawBound a) (rawBound b) * (n + 1) - 1) -
      b.seq (2 * max (rawBound b) (rawBound a) * (n + 1) - 1) *
      a.seq (2 * max (rawBound b) (rawBound a) * (n + 1) - 1)).abs ≤ _
  rw [hmax]
  have h0 : a.seq (2 * max (rawBound b) (rawBound a) * (n + 1) - 1) *
      b.seq (2 * max (rawBound b) (rawBound a) * (n + 1) - 1) -
      b.seq (2 * max (rawBound b) (rawBound a) * (n + 1) - 1) *
      a.seq (2 * max (rawBound b) (rawBound a) * (n + 1) - 1) = 0 := by grind
  rw [h0]; have := rat_invNatQ_nonneg (n + 1); grind

theorem mul_assoc (x y z : EReal) : (x * y) * z = x * (y * z) := by
  obtain ⟨a, rfl⟩ := exists_rep x
  obtain ⟨b, rfl⟩ := exists_rep y
  obtain ⟨c, rfl⟩ := exists_rep z
  apply soundR
  apply rawEquiv_of_forall_pos
  intro ε hε
  let M := max (max (rawBound a) (rawBound b)) (rawBound c) + 1
  have hM : 0 < M := by dsimp only [M]; omega
  have hMp : (0 : Rat) < (M : Rat) := rat_natCast_pos hM
  have hM2p : (0 : Rat) < (M : Rat) * (M : Rat) := Rat.mul_pos hMp hMp
  let δ := ε * ((12 : Rat) * ((M : Rat) * (M : Rat)))⁻¹
  have hδ : 0 < δ := Rat.mul_pos hε (Rat.inv_pos.mpr (Rat.mul_pos (by grind) hM2p))
  obtain ⟨K, hK, hKlt⟩ := rat_exists_invNatQ_lt hδ
  refine ⟨K, fun n hn => ?_⟩
  let Bxy := max (rawBound a) (rawBound b)
  let B1 := max (rawBound (rawMul a b)) (rawBound c)
  let Byz := max (rawBound b) (rawBound c)
  let B2 := max (rawBound a) (rawBound (rawMul b c))
  let j1 := 2 * B1 * (n + 1) - 1
  let i1 := 2 * Bxy * (j1 + 1) - 1
  let j2 := 2 * B2 * (n + 1) - 1
  let i2 := 2 * Byz * (j2 + 1) - 1
  have hBxy : 1 ≤ Bxy := Nat.lt_of_lt_of_le (rawBound_pos a) (Nat.le_max_left _ _)
  have hB1 : 1 ≤ B1 := Nat.lt_of_lt_of_le (rawBound_pos c) (Nat.le_max_right _ _)
  have hByz : 1 ≤ Byz := Nat.lt_of_lt_of_le (rawBound_pos b) (Nat.le_max_left _ _)
  have hB2 : 1 ≤ B2 := Nat.lt_of_lt_of_le (rawBound_pos a) (Nat.le_max_left _ _)
  have hj1 : n ≤ j1 := by
    have : 2 * B1 * (n + 1) ≥ 2 * (n + 1) := Nat.mul_le_mul_right (n + 1) (Nat.mul_le_mul_left 2 hB1)
    dsimp only [j1]; omega
  have hi1 : n ≤ i1 := by
    have : 2 * Bxy * (j1 + 1) ≥ 2 * (j1 + 1) := Nat.mul_le_mul_right (j1 + 1) (Nat.mul_le_mul_left 2 hBxy)
    dsimp only [i1]; omega
  have hj2 : n ≤ j2 := by
    have : 2 * B2 * (n + 1) ≥ 2 * (n + 1) := Nat.mul_le_mul_right (n + 1) (Nat.mul_le_mul_left 2 hB2)
    dsimp only [j2]; omega
  have hi2 : n ≤ i2 := by
    have : 2 * Byz * (j2 + 1) ≥ 2 * (j2 + 1) := Nat.mul_le_mul_right (j2 + 1) (Nat.mul_le_mul_left 2 hByz)
    dsimp only [i2]; omega
  change (a.seq i1 * b.seq i1 * c.seq j1 - a.seq j2 * (b.seq i2 * c.seq i2)).abs ≤ ε
  have haM : ∀ k, (a.seq k).abs ≤ (M : Rat) := fun k =>
    Rat.le_trans (raw_abs_le_bound a k) (rat_natCast_mono (by dsimp only [M]; have := Nat.le_max_left (rawBound a) (rawBound b); have := Nat.le_max_left (max (rawBound a) (rawBound b)) (rawBound c); omega))
  have hbM : ∀ k, (b.seq k).abs ≤ (M : Rat) := fun k =>
    Rat.le_trans (raw_abs_le_bound b k) (rat_natCast_mono (by dsimp only [M]; have := Nat.le_max_right (rawBound a) (rawBound b); have := Nat.le_max_left (max (rawBound a) (rawBound b)) (rawBound c); omega))
  have hcM : ∀ k, (c.seq k).abs ≤ (M : Rat) := fun k =>
    Rat.le_trans (raw_abs_le_bound c k) (rat_natCast_mono (by dsimp only [M]; have := Nat.le_max_right (max (rawBound a) (rawBound b)) (rawBound c); omega))
  have h_inv_le : ∀ k, n ≤ k → invNatQ (k + 1) ≤ δ := fun k hk =>
    Rat.le_trans (rat_invNatQ_anti hK (by omega)) (Rat.le_of_lt hKlt)
  have hda : (a.seq i1 - a.seq j2).abs ≤ 2 * δ := by
    have := a.reg i1 j2; have := h_inv_le i1 hi1; have := h_inv_le j2 hj2; grind
  have hdb : (b.seq i1 - b.seq i2).abs ≤ 2 * δ := by
    have := b.reg i1 i2; have := h_inv_le i1 hi1; have := h_inv_le i2 hi2; grind
  have hdc : (c.seq j1 - c.seq i2).abs ≤ 2 * δ := by
    have := c.reg j1 i2; have := h_inv_le j1 hj1; have := h_inv_le i2 hi2; grind
  have hsplit : a.seq i1 * b.seq i1 * c.seq j1 - a.seq j2 * (b.seq i2 * c.seq i2) =
      (a.seq i1 - a.seq j2) * (b.seq i1 * c.seq j1) +
      (a.seq j2 * (b.seq i1 - b.seq i2) * c.seq j1 + a.seq j2 * b.seq i2 * (c.seq j1 - c.seq i2)) := by grind
  rw [hsplit]
  have ht1 := rat_abs_add_le ((a.seq i1 - a.seq j2) * (b.seq i1 * c.seq j1))
    (a.seq j2 * (b.seq i1 - b.seq i2) * c.seq j1 + a.seq j2 * b.seq i2 * (c.seq j1 - c.seq i2))
  have ht2 := rat_abs_add_le (a.seq j2 * (b.seq i1 - b.seq i2) * c.seq j1)
    (a.seq j2 * b.seq i2 * (c.seq j1 - c.seq i2))
  rw [rat_abs_mul, rat_abs_mul] at ht1
  rw [rat_abs_mul, rat_abs_mul, rat_abs_mul, rat_abs_mul] at ht2
  have hMnn : (0 : Rat) ≤ (M : Rat) := rat_natCast_nonneg M
  have hmul3 : ∀ u v w : Rat, 0 ≤ u → 0 ≤ v → 0 ≤ w → u ≤ 2 * δ → v ≤ (M : Rat) → w ≤ (M : Rat) →
      u * (v * w) ≤ 2 * δ * ((M : Rat) * (M : Rat)) := by
    intro u v w hu hv hw hdu hdv hdw
    have hvw : v * w ≤ (M : Rat) * (M : Rat) :=
      Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hdv hw) (Rat.mul_le_mul_of_nonneg_left hdw hMnn)
    have hvw_nn : 0 ≤ v * w := by have := Rat.mul_le_mul_of_nonneg_left hw hv; grind
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hdu hvw_nn)
      (Rat.mul_le_mul_of_nonneg_left hvw (by grind))
  have hp1 := hmul3 (a.seq i1 - a.seq j2).abs (b.seq i1).abs (c.seq j1).abs
    Rat.abs_nonneg Rat.abs_nonneg Rat.abs_nonneg hda (hbM i1) (hcM j1)
  have hp2 : (a.seq j2).abs * (b.seq i1 - b.seq i2).abs * (c.seq j1).abs ≤ 2 * δ * ((M : Rat) * (M : Rat)) := by
    have heq : (a.seq j2).abs * (b.seq i1 - b.seq i2).abs * (c.seq j1).abs =
        (b.seq i1 - b.seq i2).abs * ((a.seq j2).abs * (c.seq j1).abs) := by grind
    rw [heq]
    exact hmul3 _ _ _ Rat.abs_nonneg Rat.abs_nonneg Rat.abs_nonneg hdb (haM j2) (hcM j1)
  have hp3 : (a.seq j2).abs * (b.seq i2).abs * (c.seq j1 - c.seq i2).abs ≤ 2 * δ * ((M : Rat) * (M : Rat)) := by
    rw [Rat.mul_comm]
    exact hmul3 _ _ _ Rat.abs_nonneg Rat.abs_nonneg Rat.abs_nonneg hdc (haM j2) (hbM i2)
  have htot : 2 * δ * ((M : Rat) * (M : Rat)) + (2 * δ * ((M : Rat) * (M : Rat)) + 2 * δ * ((M : Rat) * (M : Rat))) ≤ ε := by
    dsimp only [δ]
    have h12M : (12 : Rat) * ((M : Rat) * (M : Rat)) ≠ 0 := by grind
    have h6 : 2 * (ε * ((12 : Rat) * ((M : Rat) * (M : Rat)))⁻¹) * ((M : Rat) * (M : Rat)) +
        (2 * (ε * ((12 : Rat) * ((M : Rat) * (M : Rat)))⁻¹) * ((M : Rat) * (M : Rat)) +
         2 * (ε * ((12 : Rat) * ((M : Rat) * (M : Rat)))⁻¹) * ((M : Rat) * (M : Rat))) =
        (ε / 2) * (((12 : Rat) * ((M : Rat) * (M : Rat))) * ((12 : Rat) * ((M : Rat) * (M : Rat)))⁻¹) := by grind
    rw [h6, Rat.mul_inv_cancel _ h12M, Rat.mul_one]
    grind
  grind

theorem one_mul (x : EReal) : 1 * x = x := by
  obtain ⟨a, rfl⟩ := exists_rep x
  apply soundR; intro n
  let B := max (rawBound (rawConst 1)) (rawBound a)
  have hB : 1 ≤ B := Nat.lt_of_lt_of_le (rawBound_pos a) (Nat.le_max_right _ _)
  have hi : n ≤ 2 * B * (n + 1) - 1 := by
    have : 2 * B * (n + 1) ≥ 2 * (n + 1) := Nat.mul_le_mul_right (n + 1) (Nat.mul_le_mul_left 2 hB)
    omega
  change (1 * a.seq (2 * B * (n + 1) - 1) - a.seq n).abs ≤ _
  rw [Rat.one_mul]
  exact raw_shift_le a hi

theorem mul_one (x : EReal) : x * 1 = x := by
  rw [mul_comm, one_mul]

theorem zero_mul (x : EReal) : 0 * x = 0 := by
  obtain ⟨a, rfl⟩ := exists_rep x
  apply soundR; intro n
  let B := max (rawBound (rawConst 0)) (rawBound a)
  change (0 * a.seq (2 * B * (n + 1) - 1) - 0).abs ≤ _
  have h0 : 0 * a.seq (2 * B * (n + 1) - 1) - 0 = 0 := by grind
  rw [h0]; have := rat_invNatQ_nonneg (n + 1); grind

theorem mul_zero (x : EReal) : x * 0 = 0 := by
  rw [mul_comm, zero_mul]

theorem mul_add (x y z : EReal) : x * (y + z) = x * y + x * z := by
  obtain ⟨a, rfl⟩ := exists_rep x
  obtain ⟨b, rfl⟩ := exists_rep y
  obtain ⟨c, rfl⟩ := exists_rep z
  apply soundR
  apply rawEquiv_of_forall_pos
  intro ε hε
  let M := max (max (rawBound a) (rawBound b)) (rawBound c) + 1
  have hM : 0 < M := by dsimp only [M]; omega
  have hMp : (0 : Rat) < (M : Rat) := rat_natCast_pos hM
  let δ := ε * ((12 : Rat) * (M : Rat))⁻¹
  have hδ : 0 < δ := Rat.mul_pos hε (Rat.inv_pos.mpr (Rat.mul_pos (by grind) hMp))
  obtain ⟨K, hK, hKlt⟩ := rat_exists_invNatQ_lt hδ
  refine ⟨K, fun n hn => ?_⟩
  let B0 := max (rawBound a) (rawBound (rawAdd b c))
  let B1 := max (rawBound a) (rawBound b)
  let B2 := max (rawBound a) (rawBound c)
  let i0 := 2 * B0 * (n + 1) - 1
  let j0 := 2 * i0 + 1
  let i1 := 2 * B1 * (2 * n + 1 + 1) - 1
  let i2 := 2 * B2 * (2 * n + 1 + 1) - 1
  have hB0 : 1 ≤ B0 := Nat.lt_of_lt_of_le (rawBound_pos a) (Nat.le_max_left _ _)
  have hB1 : 1 ≤ B1 := Nat.lt_of_lt_of_le (rawBound_pos a) (Nat.le_max_left _ _)
  have hB2 : 1 ≤ B2 := Nat.lt_of_lt_of_le (rawBound_pos a) (Nat.le_max_left _ _)
  have hi0 : n ≤ i0 := by
    have : 2 * B0 * (n + 1) ≥ 2 * (n + 1) := Nat.mul_le_mul_right (n + 1) (Nat.mul_le_mul_left 2 hB0)
    dsimp only [i0]; omega
  have hj0 : n ≤ j0 := by dsimp only [j0]; omega
  have hi1 : n ≤ i1 := by
    have : 2 * B1 * (2 * n + 1 + 1) ≥ 2 * (2 * n + 2) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hB1)
    dsimp only [i1]; omega
  have hi2 : n ≤ i2 := by
    have : 2 * B2 * (2 * n + 1 + 1) ≥ 2 * (2 * n + 2) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hB2)
    dsimp only [i2]; omega
  change (a.seq i0 * (b.seq j0 + c.seq j0) - (a.seq i1 * b.seq i1 + a.seq i2 * c.seq i2)).abs ≤ ε
  have haM : ∀ k, (a.seq k).abs ≤ (M : Rat) := fun k =>
    Rat.le_trans (raw_abs_le_bound a k) (rat_natCast_mono (by dsimp only [M]; have := Nat.le_max_left (rawBound a) (rawBound b); have := Nat.le_max_left (max (rawBound a) (rawBound b)) (rawBound c); omega))
  have hbM : ∀ k, (b.seq k).abs ≤ (M : Rat) := fun k =>
    Rat.le_trans (raw_abs_le_bound b k) (rat_natCast_mono (by dsimp only [M]; have := Nat.le_max_right (rawBound a) (rawBound b); have := Nat.le_max_left (max (rawBound a) (rawBound b)) (rawBound c); omega))
  have hcM : ∀ k, (c.seq k).abs ≤ (M : Rat) := fun k =>
    Rat.le_trans (raw_abs_le_bound c k) (rat_natCast_mono (by dsimp only [M]; have := Nat.le_max_right (max (rawBound a) (rawBound b)) (rawBound c); omega))
  have h_inv_le : ∀ k, n ≤ k → invNatQ (k + 1) ≤ δ := fun k hk =>
    Rat.le_trans (rat_invNatQ_anti hK (by omega)) (Rat.le_of_lt hKlt)
  have hsplit : a.seq i0 * (b.seq j0 + c.seq j0) - (a.seq i1 * b.seq i1 + a.seq i2 * c.seq i2) =
      ((a.seq i0 - a.seq i1) * b.seq j0 + a.seq i1 * (b.seq j0 - b.seq i1)) +
      ((a.seq i0 - a.seq i2) * c.seq j0 + a.seq i2 * (c.seq j0 - c.seq i2)) := by grind
  rw [hsplit]
  have ht0 := rat_abs_add_le ((a.seq i0 - a.seq i1) * b.seq j0 + a.seq i1 * (b.seq j0 - b.seq i1))
    ((a.seq i0 - a.seq i2) * c.seq j0 + a.seq i2 * (c.seq j0 - c.seq i2))
  have ht1 := rat_abs_add_le ((a.seq i0 - a.seq i1) * b.seq j0) (a.seq i1 * (b.seq j0 - b.seq i1))
  have ht2 := rat_abs_add_le ((a.seq i0 - a.seq i2) * c.seq j0) (a.seq i2 * (c.seq j0 - c.seq i2))
  rw [rat_abs_mul, rat_abs_mul] at ht1 ht2
  have hpair : ∀ u v : Rat, 0 ≤ u → 0 ≤ v → u ≤ 2 * δ → v ≤ (M : Rat) → u * v ≤ 2 * δ * (M : Rat) := by
    intro u v hu hv hdu hdv
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hdu hv) (Rat.mul_le_mul_of_nonneg_left hdv (by grind))
  have hda1 : (a.seq i0 - a.seq i1).abs ≤ 2 * δ := by have := a.reg i0 i1; have := h_inv_le i0 hi0; have := h_inv_le i1 hi1; grind
  have hdb1 : (b.seq j0 - b.seq i1).abs ≤ 2 * δ := by have := b.reg j0 i1; have := h_inv_le j0 hj0; have := h_inv_le i1 hi1; grind
  have hda2 : (a.seq i0 - a.seq i2).abs ≤ 2 * δ := by have := a.reg i0 i2; have := h_inv_le i0 hi0; have := h_inv_le i2 hi2; grind
  have hdc2 : (c.seq j0 - c.seq i2).abs ≤ 2 * δ := by have := c.reg j0 i2; have := h_inv_le j0 hj0; have := h_inv_le i2 hi2; grind
  have hp1 := hpair _ _ Rat.abs_nonneg Rat.abs_nonneg hda1 (hbM j0)
  have hp2 : (a.seq i1).abs * (b.seq j0 - b.seq i1).abs ≤ 2 * δ * (M : Rat) := by
    rw [Rat.mul_comm]; exact hpair _ _ Rat.abs_nonneg Rat.abs_nonneg hdb1 (haM i1)
  have hp3 := hpair _ _ Rat.abs_nonneg Rat.abs_nonneg hda2 (hcM j0)
  have hp4 : (a.seq i2).abs * (c.seq j0 - c.seq i2).abs ≤ 2 * δ * (M : Rat) := by
    rw [Rat.mul_comm]; exact hpair _ _ Rat.abs_nonneg Rat.abs_nonneg hdc2 (haM i2)
  have htot : 4 * (2 * δ * (M : Rat)) ≤ ε := by
    dsimp only [δ]
    have h12M : (12 : Rat) * (M : Rat) ≠ 0 := by grind
    have h8 : 4 * (2 * (ε * ((12 : Rat) * (M : Rat))⁻¹) * (M : Rat)) =
        (2 / 3 : Rat) * ε * (((12 : Rat) * (M : Rat)) * ((12 : Rat) * (M : Rat))⁻¹) := by grind
    rw [h8, Rat.mul_inv_cancel _ h12M, Rat.mul_one]
    grind
  grind

theorem add_mul (x y z : EReal) : (x + y) * z = x * z + y * z := by
  rw [mul_comm, mul_add, mul_comm z x, mul_comm z y]

theorem neg_mul (x y : EReal) : (-x) * y = -(x * y) := by
  have h : x * y + (-x) * y = 0 := by rw [← add_mul, add_neg_cancel, zero_mul]
  calc (-x) * y = 0 + (-x) * y := (zero_add _).symm
    _ = (-(x * y) + x * y) + (-x) * y := by rw [neg_add_cancel]
    _ = -(x * y) + (x * y + (-x) * y) := add_assoc _ _ _
    _ = -(x * y) + 0 := by rw [h]
    _ = -(x * y) := add_zero _

theorem mul_neg (x y : EReal) : x * (-y) = -(x * y) := by
  rw [mul_comm, neg_mul, mul_comm]

theorem mul_sub (x y z : EReal) : x * (y - z) = x * y - x * z := by
  rw [sub_eq_add_neg, mul_add, mul_neg, ← sub_eq_add_neg]

theorem sub_mul (x y z : EReal) : (x - y) * z = x * z - y * z := by
  rw [sub_eq_add_neg, add_mul, neg_mul, ← sub_eq_add_neg]

/-! #### Order Laws for `EReal` -/

theorem le_refl (x : EReal) : x ≤ x := by
  obtain ⟨a, rfl⟩ := exists_rep x
  intro n; have := rat_invNatQ_nonneg (n + 1); grind

theorem le_trans {x y z : EReal} (h1 : x ≤ y) (h2 : y ≤ z) : x ≤ z := by
  obtain ⟨a, rfl⟩ := exists_rep x
  obtain ⟨b, rfl⟩ := exists_rep y
  obtain ⟨c, rfl⟩ := exists_rep z
  apply rawLe_of_forall_pos
  intro ε hε
  obtain ⟨K, hK, hKlt⟩ := rat_exists_invNatQ_lt (ε := ε / 4)
    (by rw [Rat.div_def]; exact Rat.mul_pos hε (Rat.inv_pos.mpr (by grind)))
  refine ⟨K, fun n hn => ?_⟩
  have a1 : a.seq n ≤ b.seq n + invNatQ (n + 1) + invNatQ (n + 1) := h1 n
  have a2 : b.seq n ≤ c.seq n + invNatQ (n + 1) + invNatQ (n + 1) := h2 n
  have hk : invNatQ (n + 1) ≤ invNatQ K := rat_invNatQ_anti hK (by omega)
  grind

theorem le_antisymm {x y : EReal} (h1 : x ≤ y) (h2 : y ≤ x) : x = y := by
  obtain ⟨a, rfl⟩ := exists_rep x
  obtain ⟨b, rfl⟩ := exists_rep y
  apply soundR; intro n
  have a1 : a.seq n ≤ b.seq n + invNatQ (n + 1) + invNatQ (n + 1) := h1 n
  have a2 : b.seq n ≤ a.seq n + invNatQ (n + 1) + invNatQ (n + 1) := h2 n
  rw [rat_abs_le_iff]; grind

theorem le_total (x y : EReal) : x ≤ y ∨ y ≤ x := by
  obtain ⟨a, rfl⟩ := exists_rep x
  obtain ⟨b, rfl⟩ := exists_rep y
  by_cases h : rawLe a b
  · exact Or.inl h
  · right
    have hex : ∃ n0 : Nat, ¬ (a.seq n0 ≤ b.seq n0 + invNatQ (n0 + 1) + invNatQ (n0 + 1)) :=
      Classical.byContradiction fun hall => h fun n =>
        Classical.byContradiction fun hneg => hall ⟨n, hneg⟩
    obtain ⟨n0, hn0⟩ := hex
    have hgt : b.seq n0 + invNatQ (n0 + 1) + invNatQ (n0 + 1) < a.seq n0 := Rat.not_le.mp hn0
    intro n
    have ra := rat_abs_le_iff.mp (a.reg n0 n)
    have rb := rat_abs_le_iff.mp (b.reg n n0)
    grind

theorem lt_iff_le_not_ge {x y : EReal} : x < y ↔ x ≤ y ∧ ¬ (y ≤ x) := by
  constructor
  · intro ⟨hle, hne⟩
    refine ⟨hle, fun hge => hne (le_antisymm hle hge)⟩
  · intro ⟨hle, hnge⟩
    exact ⟨hle, fun heq => hnge (heq ▸ le_refl x)⟩

theorem le_of_lt {x y : EReal} (h : x < y) : x ≤ y := h.1
theorem ne_of_lt {x y : EReal} (h : x < y) : x ≠ y := h.2
theorem lt_irrefl (x : EReal) : ¬ (x < x) := fun h => h.2 rfl

theorem not_le {x y : EReal} : ¬ (x ≤ y) ↔ y < x := by
  rw [lt_iff_le_not_ge]
  constructor
  · intro h; rcases le_total x y with hxy | hyx
    · exact absurd hxy h
    · exact ⟨hyx, h⟩
  · exact fun h => h.2

theorem not_lt {x y : EReal} : ¬ (x < y) ↔ y ≤ x := by
  rw [← not_le]
  exact ⟨fun h => Classical.byContradiction fun hn => h hn, fun h hn => hn h⟩

theorem lt_of_le_of_lt {x y z : EReal} (h1 : x ≤ y) (h2 : y < z) : x < z := by
  rw [lt_iff_le_not_ge] at h2 ⊢
  exact ⟨le_trans h1 h2.1, fun hzx => h2.2 (le_trans hzx h1)⟩

theorem lt_of_lt_of_le {x y z : EReal} (h1 : x < y) (h2 : y ≤ z) : x < z := by
  rw [lt_iff_le_not_ge] at h1 ⊢
  exact ⟨le_trans h1.1 h2, fun hzx => h1.2 (le_trans h2 hzx)⟩

theorem lt_trans {x y z : EReal} (h1 : x < y) (h2 : y < z) : x < z :=
  lt_of_le_of_lt (le_of_lt h1) h2

theorem add_le_add_left {x y : EReal} (h : x ≤ y) (z : EReal) : z + x ≤ z + y := by
  obtain ⟨c, rfl⟩ := exists_rep z
  obtain ⟨a, rfl⟩ := exists_rep x
  obtain ⟨b, rfl⟩ := exists_rep y
  intro n
  change c.seq (2 * n + 1) + a.seq (2 * n + 1) ≤
    c.seq (2 * n + 1) + b.seq (2 * n + 1) + invNatQ (n + 1) + invNatQ (n + 1)
  have h1 : a.seq (2 * n + 1) ≤ b.seq (2 * n + 1) + invNatQ (2 * n + 1 + 1) + invNatQ (2 * n + 1 + 1) :=
    h (2 * n + 1)
  have h2 : invNatQ (2 * n + 1 + 1) ≤ invNatQ (n + 1) := rat_invNatQ_anti (by omega) (by omega)
  grind

theorem add_le_add_right {x y : EReal} (h : x ≤ y) (z : EReal) : x + z ≤ y + z := by
  rw [add_comm x z, add_comm y z]; exact add_le_add_left h z

theorem add_le_add {a b c d : EReal} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans (add_le_add_right h1 c) (add_le_add_left h2 b)

theorem le_of_add_le_add_left {x y z : EReal} (h : z + x ≤ z + y) : x ≤ y := by
  have h1 := add_le_add_left h (-z)
  rw [← add_assoc, ← add_assoc, neg_add_cancel, zero_add, zero_add] at h1
  exact h1

theorem add_lt_add_left {x y : EReal} (h : x < y) (z : EReal) : z + x < z + y := by
  rw [lt_iff_le_not_ge] at h ⊢
  exact ⟨add_le_add_left h.1 z, fun hge => h.2 (le_of_add_le_add_left hge)⟩

theorem add_lt_add_right {x y : EReal} (h : x < y) (z : EReal) : x + z < y + z := by
  rw [add_comm x z, add_comm y z]; exact add_lt_add_left h z

theorem sub_nonneg {x y : EReal} : 0 ≤ y - x ↔ x ≤ y := by
  constructor
  · intro h
    have h1 := add_le_add_right h x
    rw [zero_add, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero] at h1
    exact h1
  · intro h
    have h1 := add_le_add_right h (-x)
    rwa [add_neg_cancel, ← sub_eq_add_neg] at h1

theorem sub_pos {x y : EReal} : 0 < y - x ↔ x < y := by
  rw [lt_iff_le_not_ge, lt_iff_le_not_ge, sub_nonneg]
  constructor
  · intro ⟨h1, h2⟩
    refine ⟨h1, fun hyx => h2 ?_⟩
    have := add_le_add_right hyx (-x)
    rwa [add_neg_cancel, ← sub_eq_add_neg] at this
  · intro ⟨h1, h2⟩
    refine ⟨h1, fun hle => h2 ?_⟩
    have := add_le_add_right hle x
    rwa [zero_add, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero] at this

theorem neg_le_neg {x y : EReal} (h : x ≤ y) : -y ≤ -x := by
  have h1 := add_le_add_right (add_le_add_left h (-y)) (-x)
  rw [neg_add_cancel, zero_add, add_assoc, add_neg_cancel, add_zero] at h1
  exact h1

theorem neg_nonneg {x : EReal} : 0 ≤ -x ↔ x ≤ 0 := by
  constructor
  · intro h; have := neg_le_neg h; rwa [neg_neg, neg_zero] at this
  · intro h; have := neg_le_neg h; rwa [neg_zero] at this

theorem mul_nonneg {x y : EReal} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x * y := by
  obtain ⟨a, rfl⟩ := exists_rep x
  obtain ⟨b, rfl⟩ := exists_rep y
  apply rawLe_of_forall_pos
  intro ε hε
  let B := max (rawBound a) (rawBound b)
  have hB2 : 2 ≤ B := Nat.le_trans (by unfold rawBound; omega) (Nat.le_max_left _ _)
  have hBp : (0 : Rat) < (B : Rat) := rat_natCast_pos (by omega)
  let δ := ε * ((8 : Rat) * (B : Rat))⁻¹
  have hδ : 0 < δ := Rat.mul_pos hε (Rat.inv_pos.mpr (Rat.mul_pos (by grind) hBp))
  obtain ⟨K, hK, hKlt⟩ := rat_exists_invNatQ_lt hδ
  refine ⟨K, fun n hn => ?_⟩
  let i := 2 * B * (n + 1) - 1
  have hi : K ≤ i := by
    have h2B : 2 ≤ 2 * B := by omega
    have hmul : 2 * (n + 1) ≤ 2 * B * (n + 1) := Nat.mul_le_mul_right (n + 1) h2B
    dsimp only [i]; omega
  change (0 : Rat) ≤ a.seq i * b.seq i + ε
  have ha1 : (0 : Rat) ≤ a.seq i + invNatQ (i + 1) + invNatQ (i + 1) := hx i
  have hb1 : (0 : Rat) ≤ b.seq i + invNatQ (i + 1) + invNatQ (i + 1) := hy i
  have hik : invNatQ (i + 1) ≤ invNatQ K := rat_invNatQ_anti hK (by omega)
  have h2i_nn : 0 ≤ 2 * invNatQ (i + 1) := by have := rat_invNatQ_nonneg (i + 1); grind
  have ha_bd : a.seq i ≤ (B : Rat) :=
    Rat.le_trans (rat_le_abs_self _) (Rat.le_trans (raw_abs_le_bound a i) (rat_natCast_mono (Nat.le_max_left _ _)))
  have hb_bd : b.seq i ≤ (B : Rat) :=
    Rat.le_trans (rat_le_abs_self _) (Rat.le_trans (raw_abs_le_bound b i) (rat_natCast_mono (Nat.le_max_right _ _)))
  have hprod : 0 ≤ (a.seq i + 2 * invNatQ (i + 1)) * (b.seq i + 2 * invNatQ (i + 1)) := by
    have := Rat.mul_le_mul_of_nonneg_left (show 0 ≤ b.seq i + 2 * invNatQ (i + 1) by grind)
      (show 0 ≤ a.seq i + 2 * invNatQ (i + 1) by grind)
    grind
  have h1q : invNatQ (i + 1) ≤ 1 := by
    have := rat_invNatQ_anti (m := 1) (n := i + 1) (by decide) (by omega)
    have h1 : invNatQ 1 = 1 := by unfold invNatQ; grind
    grind
  have hB2q : (2 : Rat) ≤ (B : Rat) := rat_natCast_mono hB2
  have hsum4B : a.seq i + b.seq i + 2 * invNatQ (i + 1) ≤ 4 * (B : Rat) := by grind
  have hterm : (a.seq i + b.seq i + 2 * invNatQ (i + 1)) * (2 * invNatQ (i + 1)) ≤ ε := by
    have h1 := Rat.mul_le_mul_of_nonneg_right hsum4B h2i_nn
    have h2 : (4 : Rat) * (B : Rat) * (2 * invNatQ (i + 1)) ≤ (8 : Rat) * (B : Rat) * δ := by
      have hle : invNatQ (i + 1) ≤ δ := Rat.le_trans hik (Rat.le_of_lt hKlt)
      have hm := Rat.mul_le_mul_of_nonneg_left hle (show (0 : Rat) ≤ (8 : Rat) * (B : Rat) by grind)
      grind
    have h8 : (8 : Rat) * (B : Rat) * δ = ε := by
      dsimp only [δ]
      have h8B : (8 : Rat) * (B : Rat) ≠ 0 := by grind
      calc (8 : Rat) * (B : Rat) * (ε * ((8 : Rat) * (B : Rat))⁻¹)
          = ε * (((8 : Rat) * (B : Rat)) * ((8 : Rat) * (B : Rat))⁻¹) := by grind
        _ = ε * 1 := by rw [Rat.mul_inv_cancel _ h8B]
        _ = ε := Rat.mul_one ε
    grind
  grind

theorem mul_le_mul_of_nonneg_left {x y z : EReal} (h : x ≤ y) (hz : 0 ≤ z) : z * x ≤ z * y := by
  rw [← sub_nonneg, ← mul_sub]
  exact mul_nonneg hz (sub_nonneg.mpr h)

theorem mul_le_mul_of_nonneg_right {x y z : EReal} (h : x ≤ y) (hz : 0 ≤ z) : x * z ≤ y * z := by
  rw [mul_comm x z, mul_comm y z]; exact mul_le_mul_of_nonneg_left h hz

theorem mul_le_mul {a b c d : EReal} (h1 : a ≤ b) (h2 : c ≤ d) (hc : 0 ≤ c) (hb : 0 ≤ b) :
    a * c ≤ b * d :=
  le_trans (mul_le_mul_of_nonneg_right h1 hc) (mul_le_mul_of_nonneg_left h2 hb)

theorem sq_nonneg (x : EReal) : 0 ≤ x * x := by
  rcases le_total 0 x with hx | hx
  · exact mul_nonneg hx hx
  · have hnx : 0 ≤ -x := neg_nonneg.mpr hx
    have h := mul_nonneg hnx hnx
    have heq : (-x) * (-x) = x * x := by rw [neg_mul, mul_neg, neg_neg]
    rwa [heq] at h

/-! #### Embeddings `ofRat`, `ofNat`, `ofInt` and `abs` -/

theorem ofRat_add (p q : Rat) : ofRat (p + q) = ofRat p + ofRat q := by
  apply soundR; intro n
  change ((p + q) - (p + q)).abs ≤ _
  have h0 : (p + q) - (p + q) = 0 := by grind
  rw [h0]; have := rat_invNatQ_nonneg (n + 1); grind

theorem ofRat_neg (p : Rat) : ofRat (-p) = -(ofRat p) := by
  apply soundR; intro n
  change (-p - -p).abs ≤ _
  have h0 : -p - -p = 0 := by grind
  rw [h0]; have := rat_invNatQ_nonneg (n + 1); grind

theorem ofRat_sub (p q : Rat) : ofRat (p - q) = ofRat p - ofRat q := by
  have h : p - q = p + -q := by grind
  rw [h, ofRat_add, ofRat_neg, sub_eq_add_neg]

theorem ofRat_mul (p q : Rat) : ofRat (p * q) = ofRat p * ofRat q := by
  apply soundR; intro n
  change (p * q - p * q).abs ≤ _
  have h0 : p * q - p * q = 0 := by grind
  rw [h0]; have := rat_invNatQ_nonneg (n + 1); grind

theorem ofRat_abs (p : Rat) : ofRat p.abs = (ofRat p).abs := by
  apply soundR; intro n
  change (p.abs - p.abs).abs ≤ _
  have h0 : p.abs - p.abs = 0 := by grind
  rw [h0]; have := rat_invNatQ_nonneg (n + 1); grind

theorem ofRat_le_iff {p q : Rat} : ofRat p ≤ ofRat q ↔ p ≤ q := by
  constructor
  · intro h
    apply rat_le_of_forall_add_mul_invNatQ (c := 2) (by grind)
    intro k; have hk := h k; change p ≤ q + invNatQ (k + 1) + invNatQ (k + 1) at hk; grind
  · intro h n
    change p ≤ q + invNatQ (n + 1) + invNatQ (n + 1)
    have := rat_invNatQ_nonneg (n + 1); grind

theorem ofRat_inj {p q : Rat} (h : ofRat p = ofRat q) : p = q :=
  Rat.le_antisymm (ofRat_le_iff.mp (h ▸ le_refl _)) (ofRat_le_iff.mp (h ▸ le_refl _))

theorem ofRat_lt_iff {p q : Rat} : ofRat p < ofRat q ↔ p < q := by
  rw [lt_iff_le_not_ge, ofRat_le_iff, ofRat_le_iff, Rat.not_le]
  exact ⟨fun h => h.2, fun h => ⟨Rat.le_of_lt h, h⟩⟩

theorem ofNat_zero : ofNat 0 = (0 : EReal) := rfl
theorem ofNat_one : ofNat 1 = (1 : EReal) := rfl
theorem ofNat_add (m n : Nat) : ofNat (m + n) = ofNat m + ofNat n := by
  unfold ofNat; rw [Rat.natCast_add, ofRat_add]
theorem ofNat_mul (m n : Nat) : ofNat (m * n) = ofNat m * ofNat n := by
  unfold ofNat; rw [Rat.natCast_mul, ofRat_mul]
theorem ofNat_le_iff {m n : Nat} : ofNat m ≤ ofNat n ↔ m ≤ n := by
  unfold ofNat; rw [ofRat_le_iff]
  constructor
  · intro h; exact Classical.byContradiction fun hgt => by
      have := rat_natCast_lt (m := n) (n := m) (by omega); grind
  · exact rat_natCast_mono
theorem ofNat_lt_iff {m n : Nat} : ofNat m < ofNat n ↔ m < n := by
  rw [lt_iff_le_not_ge, ofNat_le_iff, ofNat_le_iff]; omega
theorem ofNat_nonneg (n : Nat) : (0 : EReal) ≤ ofNat n := ofNat_le_iff.mpr (Nat.zero_le n)
theorem ofNat_pos {n : Nat} (hn : 0 < n) : (0 : EReal) < ofNat n := ofNat_lt_iff.mpr hn
theorem zero_lt_one : (0 : EReal) < 1 := ofNat_pos (by decide)
theorem zero_ne_one : (0 : EReal) ≠ 1 := ne_of_lt zero_lt_one

theorem ofNat_pow (a k : Nat) : ofNat (a ^ k) = (ofNat a) ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.pow_succ, ofNat_mul, ih]; rfl

theorem ofRat_ratPow (q : Rat) (k : Nat) : ofRat (ratPow q k) = (ofRat q) ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => change ofRat (ratPow q k * q) = (ofRat q) ^ k * ofRat q; rw [ofRat_mul, ih]

theorem abs_of_nonneg {x : EReal} (hx : 0 ≤ x) : x.abs = x := by
  obtain ⟨a, rfl⟩ := exists_rep x
  apply soundR
  apply rawEquiv_of_forall_pos
  intro ε hε
  obtain ⟨K, hK, hKlt⟩ := rat_exists_invNatQ_lt (ε := ε / 4)
    (by rw [Rat.div_def]; exact Rat.mul_pos hε (Rat.inv_pos.mpr (by grind)))
  refine ⟨K, fun n hn => ?_⟩
  change ((a.seq n).abs - a.seq n).abs ≤ ε
  have han : (0 : Rat) ≤ a.seq n + invNatQ (n + 1) + invNatQ (n + 1) := hx n
  have hk : invNatQ (n + 1) ≤ invNatQ K := rat_invNatQ_anti hK (by omega)
  unfold Rat.abs
  by_cases h : 0 ≤ a.seq n
  · simp only [h, ↓reduceIte]
    have h0 : a.seq n - a.seq n = 0 := by grind
    rw [h0]; grind
  · simp only [h, ↓reduceIte]
    have hnn : 0 ≤ -a.seq n - a.seq n := by grind
    simp only [hnn, ↓reduceIte]
    grind

theorem abs_neg (x : EReal) : (-x).abs = x.abs := by
  obtain ⟨a, rfl⟩ := exists_rep x
  apply soundR; intro n
  change ((-a.seq n).abs - (a.seq n).abs).abs ≤ _
  rw [Rat.abs_neg]
  have h0 : (a.seq n).abs - (a.seq n).abs = 0 := by grind
  rw [h0]; have := rat_invNatQ_nonneg (n + 1); grind

theorem abs_of_nonpos {x : EReal} (hx : x ≤ 0) : x.abs = -x := by
  rw [← abs_neg, abs_of_nonneg (neg_nonneg.mpr hx)]

theorem abs_nonneg (x : EReal) : 0 ≤ x.abs := by
  rcases le_total 0 x with hx | hx
  · rwa [abs_of_nonneg hx]
  · rw [abs_of_nonpos hx]; exact neg_nonneg.mpr hx

theorem le_abs_self (x : EReal) : x ≤ x.abs := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]; exact le_refl x
  · rw [abs_of_nonpos hx]; exact le_trans hx (neg_nonneg.mpr hx)

theorem neg_le_abs (x : EReal) : -x ≤ x.abs := by
  rw [← abs_neg]; exact le_abs_self (-x)

theorem abs_le_iff {x y : EReal} : x.abs ≤ y ↔ -y ≤ x ∧ x ≤ y := by
  constructor
  · intro h
    refine ⟨?_, le_trans (le_abs_self x) h⟩
    have := neg_le_neg (le_trans (neg_le_abs x) h)
    rwa [neg_neg] at this
  · intro ⟨h1, h2⟩
    rcases le_total 0 x with hx | hx
    · rwa [abs_of_nonneg hx]
    · rw [abs_of_nonpos hx]
      have := neg_le_neg h1; rwa [neg_neg] at this

theorem abs_add_le (x y : EReal) : (x + y).abs ≤ x.abs + y.abs := by
  rw [abs_le_iff]
  constructor
  · rw [neg_add]
    have h1 := neg_le_neg (neg_le_abs x); rw [neg_neg] at h1
    have h2 := neg_le_neg (neg_le_abs y); rw [neg_neg] at h2
    exact add_le_add h1 h2
  · exact add_le_add (le_abs_self x) (le_abs_self y)

theorem abs_sub_comm (x y : EReal) : (x - y).abs = (y - x).abs := by
  have h : x - y = -(y - x) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, add_comm]
  rw [h, abs_neg]

theorem abs_sub_le (x y z : EReal) : (x - z).abs ≤ (x - y).abs + (y - z).abs := by
  have h : x - z = (x - y) + (y - z) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, add_assoc, ← add_assoc (-y), neg_add_cancel, zero_add]
  rw [h]; exact abs_add_le _ _

theorem abs_mul (x y : EReal) : (x * y).abs = x.abs * y.abs := by
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hx, abs_of_nonneg hy, abs_of_nonneg (mul_nonneg hx hy)]
  · have hny : 0 ≤ -y := neg_nonneg.mpr hy
    have hxy : x * y ≤ 0 := by
      have := mul_nonneg hx hny; rw [mul_neg] at this; exact neg_nonneg.mp this
    rw [abs_of_nonneg hx, abs_of_nonpos hy, abs_of_nonpos hxy, mul_neg]
  · have hnx : 0 ≤ -x := neg_nonneg.mpr hx
    have hxy : x * y ≤ 0 := by
      have := mul_nonneg hnx hy; rw [neg_mul] at this; exact neg_nonneg.mp this
    rw [abs_of_nonpos hx, abs_of_nonneg hy, abs_of_nonpos hxy, neg_mul]
  · have hnx : 0 ≤ -x := neg_nonneg.mpr hx
    have hny : 0 ≤ -y := neg_nonneg.mpr hy
    have hxy : 0 ≤ x * y := by
      have := mul_nonneg hnx hny; rwa [neg_mul, mul_neg, neg_neg] at this
    rw [abs_of_nonpos hx, abs_of_nonpos hy, abs_of_nonneg hxy, neg_mul, mul_neg, neg_neg]

theorem abs_eq_zero {x : EReal} : x.abs = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hle : x.abs ≤ 0 := h ▸ le_refl 0
    have h1 := abs_le_iff.mp hle
    rw [neg_zero] at h1
    exact le_antisymm h1.2 h1.1
  · intro h; subst h; exact abs_of_nonneg (le_refl 0)

/-! #### Strict Positivity, Witness Extraction, Inverse & Division -/

private theorem raw_exists_pos_lower_bound {a : ERealRaw} (h : (0 : EReal) < mkR a) :
    ∃ K : Nat, 0 < K ∧ ∀ n ≥ K, invNatQ K ≤ a.seq n := by
  have hnge : ¬ (mkR a ≤ (0 : EReal)) := (lt_iff_le_not_ge.mp h).2
  have hex : ∃ n0 : Nat, ¬ (a.seq n0 ≤ 0 + invNatQ (n0 + 1) + invNatQ (n0 + 1)) :=
    Classical.byContradiction fun hall => hnge fun n =>
      Classical.byContradiction fun hn => hall ⟨n, hn⟩
  obtain ⟨n0, hn0⟩ := hex
  have hgt : 2 * invNatQ (n0 + 1) < a.seq n0 := by
    have := Rat.not_le.mp hn0; grind
  let δ := a.seq n0 - 2 * invNatQ (n0 + 1)
  have hδ : 0 < δ := by grind
  obtain ⟨K0, hK0, hK0lt⟩ := rat_exists_invNatQ_lt (ε := δ / 2)
    (by rw [Rat.div_def]; exact Rat.mul_pos hδ (Rat.inv_pos.mpr (by grind)))
  refine ⟨max K0 1, by have := Nat.le_max_right K0 1; omega, fun n hn => ?_⟩
  have hreg := rat_abs_le_iff.mp (a.reg n0 n)
  have hK1 : invNatQ (max K0 1) ≤ invNatQ K0 := rat_invNatQ_anti hK0 (Nat.le_max_left K0 1)
  have hKn : invNatQ (n + 1) ≤ invNatQ K0 := rat_invNatQ_anti hK0 (by have := Nat.le_max_left K0 1; omega)
  have hn0_nn : (0 : Rat) ≤ invNatQ (n0 + 1) := rat_invNatQ_nonneg (n0 + 1)
  grind

theorem exists_rat_between {x y : EReal} (h : x < y) :
    ∃ q : Rat, x < ofRat q ∧ ofRat q < y := by
  have hd : 0 < y - x := sub_pos.mpr h
  obtain ⟨a, rfl⟩ := exists_rep x
  obtain ⟨b, rfl⟩ := exists_rep y
  have hpos : (0 : EReal) < mkR (rawAdd b (rawNeg a)) := hd
  obtain ⟨K, hK, hKbd⟩ := raw_exists_pos_lower_bound hpos
  let n := 4 * K + 3
  let m := 2 * n + 1
  let q := (a.seq m + b.seq m) / 2
  have hbm : invNatQ K ≤ b.seq m - a.seq m := by
    have := hKbd n (by dsimp only [n]; omega)
    change invNatQ K ≤ b.seq m + -a.seq m at this; grind
  have h1 : invNatQ (m + 1) ≤ invNatQ (8 * K) := rat_invNatQ_anti (by omega) (by dsimp only [m, n]; omega)
  have h8 : (8 : Rat) * invNatQ (8 * K) = invNatQ K := rat_nat_mul_invNatQ_mul (by decide) hK
  have hxlt : mkR a < ofRat q := by
    rw [lt_iff_le_not_ge]
    constructor
    · apply rawLe_of_forall_pos
      intro ε hε
      obtain ⟨M, hM, hMlt⟩ := rat_exists_invNatQ_lt hε
      refine ⟨max M m, fun k hk => ?_⟩
      change a.seq k ≤ q + ε
      have ra := rat_abs_le_iff.mp (a.reg k m)
      have hk1 : invNatQ (k + 1) ≤ invNatQ (8 * K) :=
        rat_invNatQ_anti (by omega) (by have := Nat.le_max_right M m; omega)
      grind
    · intro hge
      have hgm : q ≤ a.seq m + invNatQ (m + 1) + invNatQ (m + 1) := hge m
      have hkp := rat_invNatQ_pos hK
      grind
  have hqty : ofRat q < mkR b := by
    rw [lt_iff_le_not_ge]
    constructor
    · apply rawLe_of_forall_pos
      intro ε hε
      obtain ⟨M, hM, hMlt⟩ := rat_exists_invNatQ_lt hε
      refine ⟨max M m, fun k hk => ?_⟩
      change q ≤ b.seq k + ε
      have rb := rat_abs_le_iff.mp (b.reg k m)
      have hk1 : invNatQ (k + 1) ≤ invNatQ (8 * K) :=
        rat_invNatQ_anti (by omega) (by have := Nat.le_max_right M m; omega)
      grind
    · intro hge
      have hgm : b.seq m ≤ q + invNatQ (m + 1) + invNatQ (m + 1) := hge m
      have hkp := rat_invNatQ_pos hK
      grind
  exact ⟨q, hxlt, hqty⟩

theorem exists_pos_rat_lt {x : EReal} (hx : 0 < x) : ∃ q : Rat, 0 < q ∧ ofRat q < x := by
  obtain ⟨q, h1, h2⟩ := exists_rat_between hx
  exact ⟨q, ofRat_lt_iff.mp h1, h2⟩

theorem exists_nat_gt (x : EReal) : ∃ n : Nat, x < ofNat n := by
  obtain ⟨a, rfl⟩ := exists_rep x
  refine ⟨rawBound a + 1, ?_⟩
  rw [lt_iff_le_not_ge]
  constructor
  · intro n
    change a.seq n ≤ ((rawBound a + 1 : Nat) : Rat) + invNatQ (n + 1) + invNatQ (n + 1)
    have h1 := Rat.le_trans (rat_le_abs_self (a.seq n)) (raw_abs_le_bound a n)
    have h2 := rat_natCast_mono (m := rawBound a) (n := rawBound a + 1) (by omega)
    have h3 := rat_invNatQ_nonneg (n + 1)
    grind
  · intro hge
    have h4 : ((rawBound a + 1 : Nat) : Rat) ≤ a.seq 4 + invNatQ 5 + invNatQ 5 := hge 4
    have h1 := Rat.le_trans (rat_le_abs_self (a.seq 4)) (raw_abs_le_bound a 4)
    have h5 : invNatQ 5 + invNatQ 5 = (2 : Rat) / 5 := by unfold invNatQ; grind
    rw [Rat.natCast_add] at h4
    have h1r : ((1 : Nat) : Rat) = 1 := by grind
    grind

theorem exists_invNat_lt {ε : EReal} (hε : 0 < ε) : ∃ k : Nat, 0 < k ∧ ofRat (invNatQ k) < ε := by
  obtain ⟨q, hq, hqlt⟩ := exists_pos_rat_lt hε
  obtain ⟨k, hk, hkl⟩ := rat_exists_invNatQ_lt hq
  exact ⟨k, hk, lt_trans (ofRat_lt_iff.mpr hkl) hqlt⟩

theorem le_of_forall_pos_le_add {x y : EReal} (h : ∀ ε : EReal, 0 < ε → x ≤ y + ε) : x ≤ y :=
  Classical.byContradiction fun hgt => by
    have hlt : y < x := not_le.mp hgt
    obtain ⟨q, hq1, hq2⟩ := exists_rat_between hlt
    have hε : 0 < ofRat q - y := sub_pos.mpr hq1
    have hle := h (ofRat q - y) hε
    have heq : y + (ofRat q - y) = ofRat q := by
      rw [sub_eq_add_neg, add_comm (ofRat q), ← add_assoc, add_neg_cancel, zero_add]
    rw [heq] at hle
    exact (lt_iff_le_not_ge.mp hq2).2 hle

theorem mul_pos {x y : EReal} (hx : 0 < x) (hy : 0 < y) : 0 < x * y := by
  obtain ⟨qx, hqx, hqx_lt⟩ := exists_pos_rat_lt hx
  obtain ⟨qy, hqy, hqy_lt⟩ := exists_pos_rat_lt hy
  have hq : (0 : EReal) < ofRat (qx * qy) := ofRat_lt_iff.mpr (Rat.mul_pos hqx hqy)
  rw [ofRat_mul] at hq
  exact lt_of_lt_of_le hq (mul_le_mul (le_of_lt hqx_lt) (le_of_lt hqy_lt)
    (ofRat_le_iff.mpr (Rat.le_of_lt hqy)) (le_of_lt hx))

theorem mul_lt_mul_of_pos_left {x y z : EReal} (h : x < y) (hz : 0 < z) : z * x < z * y := by
  rw [← sub_pos, ← mul_sub]
  exact mul_pos hz (sub_pos.mpr h)

theorem mul_lt_mul_of_pos_right {x y z : EReal} (h : x < y) (hz : 0 < z) : x * z < y * z := by
  rw [mul_comm x z, mul_comm y z]; exact mul_lt_mul_of_pos_left h hz

theorem eq_zero_or_eq_zero_of_mul_eq_zero {x y : EReal} (h : x * y = 0) : x = 0 ∨ y = 0 :=
  Classical.byContradiction fun hne => by
    have hx : x ≠ 0 := fun hx0 => hne (Or.inl hx0)
    have hy : y ≠ 0 := fun hy0 => hne (Or.inr hy0)
    have hxa : 0 < x.abs := ⟨abs_nonneg x, fun h0 => hx (abs_eq_zero.mp h0.symm)⟩
    have hya : 0 < y.abs := ⟨abs_nonneg y, fun h0 => hy (abs_eq_zero.mp h0.symm)⟩
    have hpos := mul_pos hxa hya
    rw [← abs_mul, h, abs_of_nonneg (le_refl 0)] at hpos
    exact lt_irrefl 0 hpos

private noncomputable def rawInvOfPos (a : ERealRaw) (K : Nat) (hK : 0 < K)
    (hbd : ∀ n ≥ K, invNatQ K ≤ (a.seq n).abs) : ERealRaw :=
  { seq := fun n => (a.seq (max K (K * K * (n + 1) - 1)))⁻¹
    reg := fun m n => by
      let im := max K (K * K * (m + 1) - 1)
      let in_ := max K (K * K * (n + 1) - 1)
      have hm_ge : K ≤ im := Nat.le_max_left _ _
      have hn_ge : K ≤ in_ := Nat.le_max_left _ _
      have ham : invNatQ K ≤ (a.seq im).abs := hbd im hm_ge
      have han : invNatQ K ≤ (a.seq in_).abs := hbd in_ hn_ge
      have hKp : (0 : Rat) < invNatQ K := rat_invNatQ_pos hK
      have ham_ne : a.seq im ≠ 0 := fun h0 => by rw [h0] at ham; grind
      have han_ne : a.seq in_ ≠ 0 := fun h0 => by rw [h0] at han; grind
      have hdiff : (a.seq im)⁻¹ - (a.seq in_)⁻¹ = (a.seq in_ - a.seq im) * ((a.seq im)⁻¹ * (a.seq in_)⁻¹) := by
        have h1 : (a.seq in_ - a.seq im) * ((a.seq im)⁻¹ * (a.seq in_)⁻¹) =
            (a.seq in_ * (a.seq in_)⁻¹) * (a.seq im)⁻¹ - (a.seq im * (a.seq im)⁻¹) * (a.seq in_)⁻¹ := by grind
        rw [h1, Rat.mul_inv_cancel _ han_ne, Rat.mul_inv_cancel _ ham_ne, Rat.one_mul, Rat.one_mul]
      rw [hdiff, rat_abs_mul, rat_abs_mul, Rat.abs_sub_comm]
      have hinv_le : ∀ z : Rat, invNatQ K ≤ z.abs → (z⁻¹).abs ≤ (K : Rat) := by
        intro z hz
        have hzne : z ≠ 0 := fun h0 => by rw [h0] at hz; grind
        have hza : 0 < z.abs := by grind
        have habs_inv : (z⁻¹).abs * z.abs = 1 := by
          rw [← rat_abs_mul, Rat.inv_mul_cancel _ hzne, Rat.abs_of_nonneg (by grind)]
        apply rat_le_of_mul_le_mul_right hza
        rw [habs_inv]
        have hm := Rat.mul_le_mul_of_nonneg_left hz (rat_natCast_nonneg K)
        rw [Rat.mul_comm (K : Rat), rat_invNatQ_mul_self hK] at hm
        exact hm
      have h1 := hinv_le (a.seq im) ham
      have h2 := hinv_le (a.seq in_) han
      have hKnn : (0 : Rat) ≤ (K : Rat) := rat_natCast_nonneg K
      have h12 : (a.seq im)⁻¹.abs * (a.seq in_)⁻¹.abs ≤ (K : Rat) * (K : Rat) :=
        Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h1 Rat.abs_nonneg)
          (Rat.mul_le_mul_of_nonneg_left h2 hKnn)
      have hreg := a.reg im in_
      have hinv_prod_nn : (0 : Rat) ≤ (a.seq im)⁻¹.abs * (a.seq in_)⁻¹.abs := by
        have := Rat.mul_le_mul_of_nonneg_left (Rat.abs_nonneg (x := (a.seq in_)⁻¹))
          (Rat.abs_nonneg (x := (a.seq im)⁻¹))
        grind
      have hprod := Rat.le_trans
        (Rat.mul_le_mul_of_nonneg_right hreg hinv_prod_nn)
        (Rat.mul_le_mul_of_nonneg_left h12 (by have := rat_invNatQ_nonneg (im + 1); have := rat_invNatQ_nonneg (in_ + 1); grind))
      have hK2 : 0 < K * K := Nat.mul_pos hK hK
      have him_ge : K * K * (m + 1) ≤ im + 1 := by
        have h1' : K * K * (m + 1) - 1 ≤ im := Nat.le_max_right _ _
        have hpos : 1 ≤ K * K * (m + 1) := Nat.mul_pos hK2 (by omega)
        omega
      have hin_ge : K * K * (n + 1) ≤ in_ + 1 := by
        have h1' : K * K * (n + 1) - 1 ≤ in_ := Nat.le_max_right _ _
        have hpos : 1 ≤ K * K * (n + 1) := Nat.mul_pos hK2 (by omega)
        omega
      have hdm : invNatQ (im + 1) ≤ invNatQ (K * K * (m + 1)) :=
        rat_invNatQ_anti (Nat.mul_pos hK2 (by omega)) him_ge
      have hdn : invNatQ (in_ + 1) ≤ invNatQ (K * K * (n + 1)) :=
        rat_invNatQ_anti (Nat.mul_pos hK2 (by omega)) hin_ge
      have hK2q : ((K * K : Nat) : Rat) = (K : Rat) * (K : Rat) := Rat.natCast_mul K K
      have hcm : (K : Rat) * (K : Rat) * invNatQ (K * K * (m + 1)) = invNatQ (m + 1) := by
        rw [← hK2q]; exact rat_nat_mul_invNatQ_mul hK2 (by omega)
      have hcn : (K : Rat) * (K : Rat) * invNatQ (K * K * (n + 1)) = invNatQ (n + 1) := by
        rw [← hK2q]; exact rat_nat_mul_invNatQ_mul hK2 (by omega)
      have hK2nn : (0 : Rat) ≤ (K : Rat) * (K : Rat) := by
        have := Rat.mul_le_mul_of_nonneg_left hKnn hKnn; grind
      have hle_sum : (invNatQ (im + 1) + invNatQ (in_ + 1)) * ((K : Rat) * (K : Rat)) ≤
          invNatQ (m + 1) + invNatQ (n + 1) := by
        have hsum1 := Rat.mul_le_mul_of_nonneg_left (show invNatQ (im + 1) + invNatQ (in_ + 1) ≤
            invNatQ (K * K * (m + 1)) + invNatQ (K * K * (n + 1)) by grind) hK2nn
        have hdist : (K : Rat) * (K : Rat) * (invNatQ (K * K * (m + 1)) + invNatQ (K * K * (n + 1))) =
            invNatQ (m + 1) + invNatQ (n + 1) := by
          have : (K : Rat) * (K : Rat) * (invNatQ (K * K * (m + 1)) + invNatQ (K * K * (n + 1))) =
              (K : Rat) * (K : Rat) * invNatQ (K * K * (m + 1)) + (K : Rat) * (K : Rat) * invNatQ (K * K * (n + 1)) := by grind
          rw [this, hcm, hcn]
        grind
      exact Rat.le_trans hprod hle_sum }

theorem exists_inv {x : EReal} (hx : x ≠ 0) : ∃ y : EReal, x * y = 1 := by
  have hxa : 0 < x.abs := ⟨abs_nonneg x, fun h0 => hx (abs_eq_zero.mp h0.symm)⟩
  obtain ⟨a, rfl⟩ := exists_rep x
  obtain ⟨K, hK, hbd⟩ := raw_exists_pos_lower_bound (a := rawAbs a) hxa
  let b := rawInvOfPos a K hK hbd
  refine ⟨mkR b, soundR ?_⟩
  apply rawEquiv_of_forall_pos
  intro ε hε
  let B := max (rawBound a) (rawBound b)
  have hB : 1 ≤ B := Nat.lt_of_lt_of_le (rawBound_pos a) (Nat.le_max_left _ _)
  let M := rawBound b + 1
  have hMp : (0 : Rat) < (M : Rat) := rat_natCast_pos (by dsimp only [M]; omega)
  let δ := ε * ((2 : Rat) * (M : Rat))⁻¹
  have hδ : 0 < δ := Rat.mul_pos hε (Rat.inv_pos.mpr (Rat.mul_pos (by grind) hMp))
  obtain ⟨N0, hN0, hN0lt⟩ := rat_exists_invNatQ_lt hδ
  refine ⟨max N0 K, fun n hn => ?_⟩
  let i := 2 * B * (n + 1) - 1
  let j := max K (K * K * (i + 1) - 1)
  have hi_ge : max N0 K ≤ i := by
    have : 2 * B * (n + 1) ≥ 2 * (n + 1) := Nat.mul_le_mul_right (n + 1) (Nat.mul_le_mul_left 2 hB)
    dsimp only [i]; omega
  have hj_ge : K ≤ j := Nat.le_max_left _ _
  have hj_ge_N0 : N0 ≤ j := by
    have hK2 : 1 ≤ K * K := Nat.mul_pos hK hK
    have h1 : K * K * (i + 1) ≥ i + 1 := by
      have := Nat.mul_le_mul_right (i + 1) hK2; simpa using this
    have h2 : K * K * (i + 1) - 1 ≤ j := Nat.le_max_right _ _
    have h3 : N0 ≤ max N0 K := Nat.le_max_left _ _
    omega
  have haj_ne : a.seq j ≠ 0 := by
    have h1 : invNatQ K ≤ (a.seq j).abs := hbd j hj_ge
    have hKp := rat_invNatQ_pos hK
    intro h0; rw [h0] at h1; grind
  change (a.seq i * (a.seq j)⁻¹ - 1).abs ≤ ε
  have hsplit : a.seq i * (a.seq j)⁻¹ - 1 = (a.seq i - a.seq j) * (a.seq j)⁻¹ := by
    have h1 : (a.seq i - a.seq j) * (a.seq j)⁻¹ = a.seq i * (a.seq j)⁻¹ - a.seq j * (a.seq j)⁻¹ := by grind
    rw [h1, Rat.mul_inv_cancel _ haj_ne]
  rw [hsplit, rat_abs_mul]
  have hreg := a.reg i j
  have hiN : invNatQ (i + 1) ≤ invNatQ N0 := rat_invNatQ_anti hN0 (by have := Nat.le_max_left N0 K; omega)
  have hjN : invNatQ (j + 1) ≤ invNatQ N0 := rat_invNatQ_anti hN0 (by omega)
  have hdiff : (a.seq i - a.seq j).abs ≤ 2 * δ := by grind
  have hbM : ((a.seq j)⁻¹).abs ≤ (M : Rat) := by
    have h1 : ((a.seq j)⁻¹).abs = (b.seq i).abs := rfl
    rw [h1]
    exact Rat.le_trans (raw_abs_le_bound b i) (rat_natCast_mono (by dsimp only [M]; omega))
  have hprod := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hdiff Rat.abs_nonneg)
    (Rat.mul_le_mul_of_nonneg_left hbM (by grind))
  have h2M : 2 * δ * (M : Rat) = ε := by
    dsimp only [δ]
    have hne : (2 : Rat) * (M : Rat) ≠ 0 := by grind
    calc 2 * (ε * ((2 : Rat) * (M : Rat))⁻¹) * (M : Rat)
        = ε * (((2 : Rat) * (M : Rat)) * ((2 : Rat) * (M : Rat))⁻¹) := by grind
      _ = ε * 1 := by rw [Rat.mul_inv_cancel _ hne]
      _ = ε := Rat.mul_one ε
  grind

open Classical in
noncomputable def inv (x : EReal) : EReal :=
  if h : x = 0 then 0 else Classical.choose (exists_inv h)

noncomputable def div (x y : EReal) : EReal := x * inv y

noncomputable instance : Div EReal := ⟨div⟩

theorem inv_zero : inv (0 : EReal) = 0 := by
  unfold inv; simp only [↓reduceDIte]

theorem mul_inv_cancel {x : EReal} (hx : x ≠ 0) : x * inv x = 1 := by
  unfold inv; simp only [hx, ↓reduceDIte]
  exact Classical.choose_spec (exists_inv hx)

theorem inv_mul_cancel {x : EReal} (hx : x ≠ 0) : inv x * x = 1 := by
  rw [mul_comm]; exact mul_inv_cancel hx

theorem div_eq_mul_inv (x y : EReal) : x / y = x * inv y := rfl

theorem div_mul_cancel {x y : EReal} (hy : y ≠ 0) : (x / y) * y = x := by
  rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel hy, mul_one]

theorem mul_div_cancel {x y : EReal} (hy : y ≠ 0) : (x * y) / y = x := by
  rw [div_eq_mul_inv, mul_assoc, mul_inv_cancel hy, mul_one]

theorem div_self {x : EReal} (hx : x ≠ 0) : x / x = 1 := mul_inv_cancel hx

theorem inv_pos {x : EReal} (hx : 0 < x) : 0 < inv x := by
  have hne : x ≠ 0 := (ne_of_lt hx).symm
  exact Classical.byContradiction fun hle => by
    have hnp : inv x ≤ 0 := not_lt.mp hle
    have h0 : x * inv x ≤ 0 := by
      have := mul_le_mul_of_nonneg_left hnp (le_of_lt hx)
      rwa [mul_zero] at this
    rw [mul_inv_cancel hne] at h0
    exact (lt_iff_le_not_ge.mp zero_lt_one).2 h0

theorem inv_nonneg {x : EReal} (hx : 0 ≤ x) : 0 ≤ inv x := by
  by_cases h0 : x = 0
  · subst h0; rw [inv_zero]; exact le_refl 0
  · exact le_of_lt (inv_pos ⟨hx, fun he => h0 he.symm⟩)

theorem div_pos {x y : EReal} (hx : 0 < x) (hy : 0 < y) : 0 < x / y :=
  mul_pos hx (inv_pos hy)

theorem div_nonneg {x y : EReal} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x / y :=
  mul_nonneg hx (inv_nonneg hy)

theorem le_div_iff {a b c : EReal} (hc : 0 < c) : a ≤ b / c ↔ a * c ≤ b := by
  have hne : c ≠ 0 := (ne_of_lt hc).symm
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_right h (le_of_lt hc)
    rwa [div_mul_cancel hne] at h1
  · intro h
    have h1 := mul_le_mul_of_nonneg_right h (le_of_lt (inv_pos hc))
    rw [mul_assoc, mul_inv_cancel hne, mul_one] at h1
    exact h1

theorem div_le_iff {a b c : EReal} (hc : 0 < c) : a / c ≤ b ↔ a ≤ b * c := by
  have hne : c ≠ 0 := (ne_of_lt hc).symm
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_right h (le_of_lt hc)
    rwa [div_mul_cancel hne] at h1
  · intro h
    have h1 := mul_le_mul_of_nonneg_right h (le_of_lt (inv_pos hc))
    rw [mul_assoc, mul_inv_cancel hne, mul_one] at h1
    exact h1

theorem div_le_div_of_nonneg_right {a b c : EReal} (h : a ≤ b) (hc : 0 ≤ c) : a / c ≤ b / c :=
  mul_le_mul_of_nonneg_right h (inv_nonneg hc)

theorem inv_le_inv {a b : EReal} (ha : 0 < a) (hab : a ≤ b) : inv b ≤ inv a := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have h1 : inv b * a ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hab (le_of_lt (inv_pos hb))
    rwa [inv_mul_cancel (ne_of_lt hb).symm] at this
  have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt (inv_pos ha))
  rw [mul_assoc, mul_inv_cancel (ne_of_lt ha).symm, mul_one, one_mul] at h2
  exact h2

theorem inv_mul_rev (x y : EReal) : inv (x * y) = inv y * inv x := by
  by_cases hx : x = 0
  · subst hx; rw [zero_mul, inv_zero, mul_zero]
  · by_cases hy : y = 0
    · subst hy; rw [mul_zero, inv_zero, zero_mul]
    · have hxy : x * y ≠ 0 := fun h0 => by
        rcases eq_zero_or_eq_zero_of_mul_eq_zero h0 with h | h <;> contradiction
      calc inv (x * y) = inv (x * y) * 1 := (mul_one _).symm
        _ = inv (x * y) * ((x * y) * (inv y * inv x)) := by
            congr 1
            rw [mul_assoc x y, ← mul_assoc y (inv y), mul_inv_cancel hy, one_mul, mul_inv_cancel hx]
        _ = (inv (x * y) * (x * y)) * (inv y * inv x) := (mul_assoc _ _ _).symm
        _ = 1 * (inv y * inv x) := by rw [inv_mul_cancel hxy]
        _ = inv y * inv x := one_mul _

theorem ofRat_inv (q : Rat) : ofRat (q⁻¹) = inv (ofRat q) := by
  by_cases hq : q = 0
  · subst hq
    have h0 : (0 : Rat)⁻¹ = 0 := by grind
    rw [h0]; exact inv_zero.symm
  · have hne : ofRat q ≠ 0 := fun h0 => hq (ofRat_inj h0)
    calc ofRat (q⁻¹) = ofRat (q⁻¹) * 1 := (mul_one _).symm
      _ = ofRat (q⁻¹) * (ofRat q * inv (ofRat q)) := by rw [mul_inv_cancel hne]
      _ = (ofRat (q⁻¹) * ofRat q) * inv (ofRat q) := (mul_assoc _ _ _).symm
      _ = ofRat (q⁻¹ * q) * inv (ofRat q) := by rw [ofRat_mul]
      _ = 1 * inv (ofRat q) := by rw [Rat.inv_mul_cancel _ hq]; rfl
      _ = inv (ofRat q) := one_mul _

theorem ofRat_div (p q : Rat) : ofRat (p / q) = ofRat p / ofRat q := by
  rw [Rat.div_def, ofRat_mul, ofRat_inv, div_eq_mul_inv]

theorem inv_inv {x : EReal} (hx : x ≠ 0) : inv (inv x) = x := by
  have hi : inv x ≠ 0 := fun h0 => by
    have := mul_inv_cancel hx; rw [h0, mul_zero] at this; exact zero_ne_one this
  calc inv (inv x) = inv (inv x) * (inv x * x) := by rw [inv_mul_cancel hx, mul_one]
    _ = (inv (inv x) * inv x) * x := (mul_assoc _ _ _).symm
    _ = 1 * x := by rw [inv_mul_cancel hi]
    _ = x := one_mul x

theorem pow_nonneg {x : EReal} (hx : 0 ≤ x) (k : Nat) : 0 ≤ x ^ k := by
  induction k with
  | zero => exact le_of_lt zero_lt_one
  | succ k ih => exact mul_nonneg ih hx

theorem pow_pos {x : EReal} (hx : 0 < x) (k : Nat) : 0 < x ^ k := by
  induction k with
  | zero => exact zero_lt_one
  | succ k ih => exact mul_pos ih hx

theorem pow_add (x : EReal) (m n : Nat) : x ^ (m + n) = x ^ m * x ^ n := by
  induction n with
  | zero => rw [Nat.add_zero]; exact (mul_one _).symm
  | succ n ih =>
    rw [Nat.add_succ]
    change (x ^ (m + n)) * x = x ^ m * (x ^ n * x)
    rw [ih, mul_assoc]

theorem mul_pow (x y : EReal) (k : Nat) : (x * y) ^ k = x ^ k * y ^ k := by
  induction k with
  | zero => exact (mul_one 1).symm
  | succ k ih =>
    change ((x * y) ^ k) * (x * y) = (x ^ k * x) * (y ^ k * y)
    rw [ih, mul_assoc, ← mul_assoc (y ^ k) x y, mul_comm (y ^ k) x, mul_assoc x (y ^ k) y, ← mul_assoc]

theorem pow_mono {x y : EReal} (hx : 0 ≤ x) (hxy : x ≤ y) (k : Nat) : x ^ k ≤ y ^ k := by
  induction k with
  | zero => exact le_refl 1
  | succ k ih => exact mul_le_mul ih hxy hx (pow_nonneg (le_trans hx hxy) k)

theorem pow_le_one {x : EReal} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (k : Nat) : x ^ k ≤ 1 := by
  have h := pow_mono hx0 hx1 k
  have h1 : (1 : EReal) ^ k = 1 := by
    clear h
    induction k with
    | zero => rfl
    | succ j ih => change (1 : EReal) ^ j * 1 = 1; rw [ih, mul_one]
  rwa [h1] at h

theorem exists_nat_floor {x : EReal} (hx : 0 ≤ x) :
    ∃ n : Nat, ofNat n ≤ x ∧ x < ofNat (n + 1) := by
  obtain ⟨N, hN⟩ := exists_nat_gt x
  suffices ∀ k : Nat, x < ofNat k → ∃ n : Nat, ofNat n ≤ x ∧ x < ofNat (n + 1) from this N hN
  intro k
  induction k with
  | zero => intro h0; exact absurd (lt_of_le_of_lt hx h0) (lt_irrefl 0)
  | succ k ih =>
    intro hlt
    rcases le_total (ofNat k) x with hge | hle
    · exact ⟨k, hge, hlt⟩
    · by_cases heq : x = ofNat k
      · exact ⟨k, heq ▸ le_refl _, hlt⟩
      · exact ih ⟨hle, heq⟩

/-! #### Cauchy Completeness of `EReal` -/

theorem cauchy_complete (f : Nat → EReal)
    (hcauchy : ∀ ε : EReal, 0 < ε → ∃ N : Nat, ∀ m n, N ≤ m → N ≤ n → (f m - f n).abs ≤ ε) :
    ∃ L : EReal, ∀ ε : EReal, 0 < ε → ∃ N : Nat, ∀ n, N ≤ n → (f n - L).abs ≤ ε := by
  have hex_mod : ∀ k : Nat, ∃ N : Nat, ∀ m n, N ≤ m → N ≤ n →
      (f m - f n).abs ≤ ofRat (invNatQ (3 * (k + 1))) := fun k =>
    hcauchy (ofRat (invNatQ (3 * (k + 1)))) (ofRat_lt_iff.mpr (rat_invNatQ_pos (by omega)))
  let M : Nat → Nat := fun k => Classical.choose (hex_mod k)
  have hM : ∀ k m n, M k ≤ m → M k ≤ n → (f m - f n).abs ≤ ofRat (invNatQ (3 * (k + 1))) :=
    fun k => Classical.choose_spec (hex_mod k)
  have hex_q : ∀ k : Nat, ∃ q : Rat, (f (M k) - ofRat q).abs < ofRat (invNatQ (3 * (k + 1))) := by
    intro k
    let δ := ofRat (invNatQ (3 * (k + 1)))
    have hδ : 0 < δ := ofRat_lt_iff.mpr (rat_invNatQ_pos (by omega))
    have hlt1 : f (M k) - δ < f (M k) := by
      rw [← sub_pos]
      have heq : f (M k) - (f (M k) - δ) = δ := by
        rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, ← add_assoc, add_neg_cancel, zero_add]
      rwa [heq]
    have hlt2 : f (M k) < f (M k) + δ := by
      have := add_lt_add_left hδ (f (M k)); rwa [add_zero] at this
    obtain ⟨q, h1, h2⟩ := exists_rat_between (lt_trans hlt1 hlt2)
    refine ⟨q, ?_⟩
    have hab1 : f (M k) - ofRat q < δ := by
      rw [← sub_pos]
      have h1' := sub_pos.mpr h1
      have heq : δ - (f (M k) - ofRat q) = ofRat q - (f (M k) - δ) := by
        rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg,
            neg_add, neg_neg, add_comm δ, add_assoc, ← add_assoc (-(f (M k))) (ofRat q) δ,
            add_comm (-(f (M k))) (ofRat q), add_assoc]
      rwa [heq]
    have hab2 : -(f (M k) - ofRat q) < δ := by
      have h2' := add_lt_add_right h2 (-(f (M k)))
      have hR : f (M k) + δ + -(f (M k)) = δ := by
        rw [add_comm (f (M k)) δ, add_assoc, add_neg_cancel, add_zero]
      have hL : ofRat q + -(f (M k)) = -(f (M k) - ofRat q) := by
        rw [sub_eq_add_neg, neg_add, neg_neg, add_comm]
      rwa [hL, hR] at h2'
    rcases le_total 0 (f (M k) - ofRat q) with hnn | hnp
    · rwa [abs_of_nonneg hnn]
    · rwa [abs_of_nonpos hnp]
  let qseq : Nat → Rat := fun k => Classical.choose (hex_q k)
  have hqseq : ∀ k : Nat, (f (M k) - ofRat (qseq k)).abs < ofRat (invNatQ (3 * (k + 1))) :=
    fun k => Classical.choose_spec (hex_q k)
  let Lraw : ERealRaw :=
    { seq := qseq
      reg := fun i j => by
        rw [← ofRat_le_iff, ofRat_abs, ofRat_sub, ofRat_add]
        let r := max (M i) (M j)
        have h1 := abs_sub_le (ofRat (qseq i)) (f (M i)) (ofRat (qseq j))
        have h2 := abs_sub_le (f (M i)) (f r) (ofRat (qseq j))
        have h3 := abs_sub_le (f r) (f (M j)) (ofRat (qseq j))
        have a1 : (ofRat (qseq i) - f (M i)).abs ≤ ofRat (invNatQ (3 * (i + 1))) := by
          rw [abs_sub_comm]; exact le_of_lt (hqseq i)
        have a2 : (f (M i) - f r).abs ≤ ofRat (invNatQ (3 * (i + 1))) :=
          hM i (M i) r (Nat.le_refl _) (Nat.le_max_left _ _)
        have a3 : (f r - f (M j)).abs ≤ ofRat (invNatQ (3 * (j + 1))) :=
          hM j r (M j) (Nat.le_max_right _ _) (Nat.le_refl _)
        have a4 : (f (M j) - ofRat (qseq j)).abs ≤ ofRat (invNatQ (3 * (j + 1))) :=
          le_of_lt (hqseq j)
        have hsum_i : ofRat (invNatQ (3 * (i + 1))) + ofRat (invNatQ (3 * (i + 1))) ≤ ofRat (invNatQ (i + 1)) := by
          rw [← ofRat_add, ofRat_le_iff]
          have h3 := rat_nat_mul_invNatQ_mul (c := 3) (k := i + 1) (by decide) (by omega)
          have h3r : ((3 : Nat) : Rat) = 1 + 1 + 1 := by grind
          have hnn := rat_invNatQ_nonneg (3 * (i + 1))
          grind
        have hsum_j : ofRat (invNatQ (3 * (j + 1))) + ofRat (invNatQ (3 * (j + 1))) ≤ ofRat (invNatQ (j + 1)) := by
          rw [← ofRat_add, ofRat_le_iff]
          have h3 := rat_nat_mul_invNatQ_mul (c := 3) (k := j + 1) (by decide) (by omega)
          have h3r : ((3 : Nat) : Rat) = 1 + 1 + 1 := by grind
          have hnn := rat_invNatQ_nonneg (3 * (j + 1))
          grind
        have htot : (ofRat (qseq i) - ofRat (qseq j)).abs ≤
            (ofRat (invNatQ (3 * (i + 1))) + ofRat (invNatQ (3 * (i + 1)))) +
            (ofRat (invNatQ (3 * (j + 1))) + ofRat (invNatQ (3 * (j + 1)))) := by
          have ht1 := le_trans h1 (add_le_add_left (le_trans h2 (add_le_add_left h3 _)) _)
          have ht2 := add_le_add a1 (add_le_add a2 (add_le_add a3 a4))
          have hassoc : ofRat (invNatQ (3 * (i + 1))) + (ofRat (invNatQ (3 * (i + 1))) +
              (ofRat (invNatQ (3 * (j + 1))) + ofRat (invNatQ (3 * (j + 1))))) =
              (ofRat (invNatQ (3 * (i + 1))) + ofRat (invNatQ (3 * (i + 1)))) +
              (ofRat (invNatQ (3 * (j + 1))) + ofRat (invNatQ (3 * (j + 1)))) := by
            rw [← add_assoc]
          rw [hassoc] at ht2
          exact le_trans ht1 ht2
        exact le_trans htot (add_le_add hsum_i hsum_j) }
  let L : EReal := mkR Lraw
  refine ⟨L, fun ε hε => ?_⟩
  obtain ⟨k, hk, hklt⟩ := exists_invNat_lt (ε := ε / 4) (div_pos hε (ofNat_pos (by decide)))
  have h4 : ofRat (invNatQ k) * 4 ≤ ε :=
    (le_div_iff (ofNat_pos (n := 4) (by decide))).mp (le_of_lt hklt)
  have hk1 : k = (k - 1) + 1 := by omega
  refine ⟨M (k - 1), fun n hn => ?_⟩
  have h1 := abs_sub_le (f n) (f (M (k - 1))) L
  have h2 := abs_sub_le (f (M (k - 1))) (ofRat (qseq (k - 1))) L
  have a1 : (f n - f (M (k - 1))).abs ≤ ofRat (invNatQ (3 * k)) := by
    have := hM (k - 1) n (M (k - 1)) hn (Nat.le_refl _)
    rwa [← hk1] at this
  have a2 : (f (M (k - 1)) - ofRat (qseq (k - 1))).abs ≤ ofRat (invNatQ (3 * k)) := by
    have := le_of_lt (hqseq (k - 1))
    rwa [← hk1] at this
  have a3 : (ofRat (qseq (k - 1)) - L).abs ≤ ofRat (invNatQ k) + ofRat (invNatQ k) := by
    rw [abs_le_iff]
    have hraw_le : ∀ j : Nat, (qseq (k - 1) - qseq j).abs ≤ invNatQ k + invNatQ (j + 1) := by
      intro j; have := Lraw.reg (k - 1) j; rwa [← hk1] at this
    have hL1 : ofRat (qseq (k - 1)) - L ≤ ofRat (invNatQ k) + ofRat (invNatQ k) := by
      rw [← ofRat_add]
      change rawLe (rawAdd (rawConst (qseq (k - 1))) (rawNeg Lraw)) (rawConst (invNatQ k + invNatQ k))
      intro j
      change qseq (k - 1) + -qseq (2 * j + 1) ≤
        invNatQ k + invNatQ k + invNatQ (j + 1) + invNatQ (j + 1)
      have hlj := rat_abs_le_iff.mp (hraw_le (2 * j + 1))
      have h2j : invNatQ (2 * j + 1 + 1) ≤ invNatQ (j + 1) := rat_invNatQ_anti (by omega) (by omega)
      have hnn := rat_invNatQ_nonneg k
      have hnn2 := rat_invNatQ_nonneg (j + 1)
      grind
    have hL2 : -(ofRat (invNatQ k) + ofRat (invNatQ k)) ≤ ofRat (qseq (k - 1)) - L := by
      rw [← ofRat_add, ← ofRat_neg]
      change rawLe (rawConst (-(invNatQ k + invNatQ k))) (rawAdd (rawConst (qseq (k - 1))) (rawNeg Lraw))
      intro j
      change -(invNatQ k + invNatQ k) ≤
        qseq (k - 1) + -qseq (2 * j + 1) + invNatQ (j + 1) + invNatQ (j + 1)
      have hlj := rat_abs_le_iff.mp (hraw_le (2 * j + 1))
      have h2j : invNatQ (2 * j + 1 + 1) ≤ invNatQ (j + 1) := rat_invNatQ_anti (by omega) (by omega)
      have hnn := rat_invNatQ_nonneg k
      have hnn2 := rat_invNatQ_nonneg (j + 1)
      grind
    exact ⟨hL2, hL1⟩
  have ha12 : ofRat (invNatQ (3 * k)) ≤ ofRat (invNatQ k) :=
    ofRat_le_iff.mpr (rat_invNatQ_anti hk (by omega))
  have h4eq : (4 : EReal) = 1 + (1 + (1 + 1)) := by
    change ofNat 4 = ofNat 1 + (ofNat 1 + (ofNat 1 + ofNat 1))
    rw [← ofNat_add, ← ofNat_add, ← ofNat_add]
  have hsum4 : ofRat (invNatQ k) + (ofRat (invNatQ k) + (ofRat (invNatQ k) + ofRat (invNatQ k))) =
      ofRat (invNatQ k) * 4 := by
    rw [h4eq, mul_add, mul_add, mul_add, mul_one]
  exact le_trans (le_trans h1 (add_le_add a1 (le_trans h2 (add_le_add a2 a3))))
    (le_trans (add_le_add ha12 (add_le_add ha12 (le_refl _))) (hsum4 ▸ h4))

/-! ### Part 3: Finite Sums `sumRangeR`, Cauchy-Schwarz & Weighted Jensen -/

def sumRangeR : Nat → (Nat → EReal) → EReal
  | 0, _ => 0
  | n + 1, f => sumRangeR n f + f n

theorem sumRangeR_zero (f : Nat → EReal) : sumRangeR 0 f = 0 := rfl
theorem sumRangeR_succ (n : Nat) (f : Nat → EReal) : sumRangeR (n + 1) f = sumRangeR n f + f n := rfl

theorem sumRangeR_congr {n : Nat} {f g : Nat → EReal} (h : ∀ i, i < n → f i = g i) :
    sumRangeR n f = sumRangeR n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumRangeR_succ, sumRangeR_succ, ih (fun i hi => h i (by omega)), h n (by omega)]

theorem sumRangeR_zero_fn (n : Nat) : sumRangeR n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumRangeR_succ, ih, add_zero]

theorem sumRangeR_add (n : Nat) (f g : Nat → EReal) :
    sumRangeR n (fun i => f i + g i) = sumRangeR n f + sumRangeR n g := by
  induction n with
  | zero => exact (add_zero 0).symm
  | succ n ih =>
    rw [sumRangeR_succ, sumRangeR_succ, sumRangeR_succ, ih, add_assoc, ← add_assoc (sumRangeR n g),
        add_comm (sumRangeR n g) (f n), add_assoc (f n), ← add_assoc]

theorem sumRangeR_neg (n : Nat) (f : Nat → EReal) :
    sumRangeR n (fun i => -(f i)) = -(sumRangeR n f) := by
  induction n with
  | zero => exact neg_zero.symm
  | succ n ih => rw [sumRangeR_succ, sumRangeR_succ, ih, neg_add]

theorem sumRangeR_sub (n : Nat) (f g : Nat → EReal) :
    sumRangeR n (fun i => f i - g i) = sumRangeR n f - sumRangeR n g := by
  have h : (fun i => f i - g i) = (fun i => f i + -(g i)) := rfl
  rw [h, sumRangeR_add, sumRangeR_neg, sub_eq_add_neg]

theorem sumRangeR_mul_left (c : EReal) (n : Nat) (f : Nat → EReal) :
    sumRangeR n (fun i => c * f i) = c * sumRangeR n f := by
  induction n with
  | zero => exact (mul_zero c).symm
  | succ n ih => rw [sumRangeR_succ, sumRangeR_succ, ih, mul_add]

theorem sumRangeR_mul_right (c : EReal) (n : Nat) (f : Nat → EReal) :
    sumRangeR n (fun i => f i * c) = sumRangeR n f * c := by
  induction n with
  | zero => exact (zero_mul c).symm
  | succ n ih => rw [sumRangeR_succ, sumRangeR_succ, ih, add_mul]

theorem sumRangeR_const (n : Nat) (c : EReal) : sumRangeR n (fun _ => c) = ofNat n * c := by
  induction n with
  | zero => exact (zero_mul c).symm
  | succ n ih => rw [sumRangeR_succ, ih, ofNat_add, ofNat_one, add_mul, one_mul]

theorem sumRangeR_le {n : Nat} {f g : Nat → EReal} (h : ∀ i, i < n → f i ≤ g i) :
    sumRangeR n f ≤ sumRangeR n g := by
  induction n with
  | zero => exact le_refl 0
  | succ n ih =>
    rw [sumRangeR_succ, sumRangeR_succ]
    exact add_le_add (ih (fun i hi => h i (by omega))) (h n (by omega))

theorem sumRangeR_nonneg {n : Nat} {f : Nat → EReal} (h : ∀ i, i < n → 0 ≤ f i) :
    0 ≤ sumRangeR n f := by
  have h0 := sumRangeR_le (f := fun _ => 0) h
  rwa [sumRangeR_zero_fn] at h0

theorem sumRangeR_abs_le (n : Nat) (f : Nat → EReal) :
    (sumRangeR n f).abs ≤ sumRangeR n (fun i => (f i).abs) := by
  induction n with
  | zero => rw [sumRangeR_zero, sumRangeR_zero, abs_of_nonneg (le_refl 0)]; exact le_refl 0
  | succ n ih =>
    rw [sumRangeR_succ, sumRangeR_succ]
    exact le_trans (abs_add_le _ _) (add_le_add ih (le_refl _))

theorem sumRangeR_append (m n : Nat) (f : Nat → EReal) :
    sumRangeR (m + n) f = sumRangeR m f + sumRangeR n (fun j => f (m + j)) := by
  induction n with
  | zero => rw [Nat.add_zero, sumRangeR_zero, add_zero]
  | succ n ih => rw [Nat.add_succ, sumRangeR_succ, sumRangeR_succ, ih, add_assoc]

theorem sumRangeR_swap (m n : Nat) (f : Nat → Nat → EReal) :
    sumRangeR m (fun i => sumRangeR n (fun j => f i j)) =
    sumRangeR n (fun j => sumRangeR m (fun i => f i j)) := by
  induction m with
  | zero =>
    rw [sumRangeR_zero]
    have h0 : (fun j => sumRangeR 0 (fun i => f i j)) = fun _ => 0 := rfl
    rw [h0, sumRangeR_zero_fn]
  | succ m ih =>
    rw [sumRangeR_succ, ih]
    have h : (fun j => sumRangeR (m + 1) (fun i => f i j)) =
        (fun j => sumRangeR m (fun i => f i j) + f m j) := rfl
    rw [h, sumRangeR_add]

theorem sumRangeR_single_le {n : Nat} {f : Nat → EReal} (hnn : ∀ i, i < n → 0 ≤ f i)
    {k : Nat} (hk : k < n) : f k ≤ sumRangeR n f := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sumRangeR_succ]
    by_cases heq : k = n
    · subst heq
      have h0 := sumRangeR_nonneg (n := k) (fun i hi => hnn i (by omega))
      have := add_le_add_right h0 (f k)
      rwa [zero_add] at this
    · have h1 := ih (fun i hi => hnn i (by omega)) (by omega)
      have h2 := add_le_add h1 (hnn n (by omega))
      rwa [add_zero] at h2

theorem two_eq_one_add_one : (2 : EReal) = 1 + 1 := ofNat_add 1 1

/-- Exact Cauchy-Schwarz inequality on `EReal`: `(∑ a_i b_i)^2 ≤ (∑ a_i^2)(∑ b_i^2)`. -/
theorem sumRangeR_cauchy_schwarz (n : Nat) (a b : Nat → EReal) :
    (sumRangeR n (fun i => a i * b i)) * (sumRangeR n (fun i => a i * b i)) ≤
    (sumRangeR n (fun i => a i * a i)) * (sumRangeR n (fun i => b i * b i)) := by
  let A := sumRangeR n (fun i => a i * a i)
  let B := sumRangeR n (fun i => b i * b i)
  let C := sumRangeR n (fun i => a i * b i)
  change C * C ≤ A * B
  have hnonneg : 0 ≤ sumRangeR n (fun i => (B * a i - C * b i) * (B * a i - C * b i)) :=
    sumRangeR_nonneg (fun i _ => sq_nonneg _)
  have hexp : ∀ i, (B * a i - C * b i) * (B * a i - C * b i) =
      (B * B) * (a i * a i) - (2 * B * C) * (a i * b i) + (C * C) * (b i * b i) := by
    intro i
    rw [sub_mul, mul_sub, mul_sub]
    have h1 : (B * a i) * (B * a i) = (B * B) * (a i * a i) := by
      rw [mul_assoc, ← mul_assoc (a i) B, mul_comm (a i) B, mul_assoc B, ← mul_assoc]
    have h2' : (B * a i) * (C * b i) = (B * C) * (a i * b i) := by
      rw [mul_assoc, ← mul_assoc (a i) C, mul_comm (a i) C, mul_assoc C, ← mul_assoc]
    have h3 : (C * b i) * (B * a i) = (B * C) * (a i * b i) := by
      rw [mul_comm (C * b i) (B * a i)]; exact h2'
    have h4 : (C * b i) * (C * b i) = (C * C) * (b i * b i) := by
      rw [mul_assoc, ← mul_assoc (b i) C, mul_comm (b i) C, mul_assoc C, ← mul_assoc]
    rw [h1, h2', h3, h4, two_eq_one_add_one, add_mul, one_mul, add_mul, add_mul]
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, neg_add,
        add_assoc, add_assoc, add_assoc]
  have hsum : sumRangeR n (fun i => (B * a i - C * b i) * (B * a i - C * b i)) =
      B * (A * B - C * C) := by
    rw [sumRangeR_congr (fun i _ => hexp i), sumRangeR_add, sumRangeR_sub,
        sumRangeR_mul_left, sumRangeR_mul_left, sumRangeR_mul_left]
    change (B * B) * A - (2 * B * C) * C + (C * C) * B = B * (A * B - C * C)
    have p1 : (B * B) * A = B * (A * B) := by
      rw [mul_assoc B B A, mul_comm B A]
    have p2 : (C * C) * B = B * (C * C) := mul_comm _ _
    have p3 : (2 * B * C) * C = B * (C * C) + B * (C * C) := by
      rw [two_eq_one_add_one, add_mul, one_mul, add_mul, add_mul, mul_assoc B C C]
    rw [p1, p2, p3, mul_sub, sub_eq_add_neg, sub_eq_add_neg, neg_add, add_assoc,
        add_assoc, neg_add_cancel, add_zero]
  rw [hsum] at hnonneg
  by_cases hB0 : B = 0
  · have hb0 : ∀ i, i < n → b i = 0 := by
      intro i hi
      have hsq : b i * b i ≤ B := sumRangeR_single_le (fun j _ => sq_nonneg (b j)) hi
      rw [hB0] at hsq
      have heq : b i * b i = 0 := le_antisymm hsq (sq_nonneg (b i))
      rcases eq_zero_or_eq_zero_of_mul_eq_zero heq with h | h <;> exact h
    have hC0 : C = 0 := by
      dsimp only [C]
      rw [sumRangeR_congr (g := fun _ => 0) (fun i hi => by rw [hb0 i hi, mul_zero]), sumRangeR_zero_fn]
    rw [hC0, hB0, mul_zero, mul_zero]; exact le_refl 0
  · have hBnn : 0 ≤ B := sumRangeR_nonneg (fun i _ => sq_nonneg (b i))
    have hBpos : 0 < B := ⟨hBnn, fun h => hB0 h.symm⟩
    have hAB : 0 ≤ A * B - C * C := by
      have hm := mul_le_mul_of_nonneg_left hnonneg (le_of_lt (inv_pos hBpos))
      rw [mul_zero, ← mul_assoc, inv_mul_cancel hB0, one_mul] at hm
      exact hm
    exact sub_nonneg.mp hAB

/-- Weighted Jensen's inequality for squares: `(∑ w_i x_i)^2 ≤ (∑ w_i)(∑ w_i x_i^2)` for `w_i ≥ 0`. -/
theorem sumRangeR_jensen_sq (n : Nat) (w x : Nat → EReal) (hw : ∀ i, i < n → 0 ≤ w i) :
    (sumRangeR n (fun i => w i * x i)) * (sumRangeR n (fun i => w i * x i)) ≤
    (sumRangeR n w) * (sumRangeR n (fun i => w i * (x i * x i))) := by
  let W := sumRangeR n w
  let S := sumRangeR n (fun i => w i * x i)
  let Q := sumRangeR n (fun i => w i * (x i * x i))
  change S * S ≤ W * Q
  have hnonneg : 0 ≤ sumRangeR n (fun i => w i * ((W * x i - S) * (W * x i - S))) :=
    sumRangeR_nonneg (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _))
  have hexp : ∀ i, w i * ((W * x i - S) * (W * x i - S)) =
      (W * W) * (w i * (x i * x i)) - (2 * W * S) * (w i * x i) + (S * S) * w i := by
    intro i
    rw [sub_mul, mul_sub, mul_sub, mul_sub, mul_sub, mul_sub]
    have t1 : w i * (W * x i * (W * x i)) = (W * W) * (w i * (x i * x i)) := by
      have hsq : W * x i * (W * x i) = (W * W) * (x i * x i) := by
        rw [mul_assoc, ← mul_assoc (x i) W, mul_comm (x i) W, mul_assoc W, ← mul_assoc]
      rw [hsq, ← mul_assoc, mul_comm (w i) (W * W), mul_assoc]
    have t2 : w i * (W * x i * S) = (W * S) * (w i * x i) := by
      have hs : W * x i * S = (W * S) * x i := by rw [mul_assoc, mul_comm (x i) S, ← mul_assoc]
      rw [hs, ← mul_assoc, mul_comm (w i) (W * S), mul_assoc]
    have t3 : w i * (S * (W * x i)) = (W * S) * (w i * x i) := by
      rw [mul_comm S (W * x i)]; exact t2
    have t4 : w i * (S * S) = (S * S) * w i := mul_comm _ _
    rw [t1, t2, t3, t4, two_eq_one_add_one, add_mul, one_mul, add_mul, add_mul]
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, neg_add,
        add_assoc, add_assoc, add_assoc]
  have hsum : sumRangeR n (fun i => w i * ((W * x i - S) * (W * x i - S))) =
      W * (W * Q - S * S) := by
    rw [sumRangeR_congr (fun i _ => hexp i), sumRangeR_add, sumRangeR_sub,
        sumRangeR_mul_left, sumRangeR_mul_left, sumRangeR_mul_left]
    change (W * W) * Q - (2 * W * S) * S + (S * S) * W = W * (W * Q - S * S)
    have p1 : (W * W) * Q = W * (W * Q) := mul_assoc W W Q
    have p2 : (S * S) * W = W * (S * S) := mul_comm _ _
    have p3 : (2 * W * S) * S = W * (S * S) + W * (S * S) := by
      rw [two_eq_one_add_one, add_mul, one_mul, add_mul, add_mul, mul_assoc W S S]
    rw [p1, p2, p3, mul_sub, sub_eq_add_neg, sub_eq_add_neg, neg_add, add_assoc,
        add_assoc, neg_add_cancel, add_zero]
  rw [hsum] at hnonneg
  by_cases hW0 : W = 0
  · have hw0 : ∀ i, i < n → w i = 0 := by
      intro i hi
      have hle : w i ≤ W := sumRangeR_single_le hw hi
      rw [hW0] at hle
      exact le_antisymm hle (hw i hi)
    have hS0 : S = 0 := by
      dsimp only [S]
      rw [sumRangeR_congr (g := fun _ => 0) (fun i hi => by rw [hw0 i hi, zero_mul]), sumRangeR_zero_fn]
    rw [hS0, hW0, zero_mul, zero_mul]; exact le_refl 0
  · have hWpos : 0 < W := ⟨sumRangeR_nonneg hw, fun h => hW0 h.symm⟩
    have hWQ : 0 ≤ W * Q - S * S := by
      have hm := mul_le_mul_of_nonneg_left hnonneg (le_of_lt (inv_pos hWpos))
      rw [mul_zero, ← mul_assoc, inv_mul_cancel hW0, one_mul] at hm
      exact hm
    exact sub_nonneg.mp hWQ

/-! ### Part 4: Core `Lean.Grind` Ordered Commutative Ring Instances for `EReal` -/

instance : NatCast EReal := ⟨ofNat⟩
instance : IntCast EReal := ⟨ofInt⟩
instance : SMul Nat EReal := ⟨fun n x => ofNat n * x⟩
instance : SMul Int EReal := ⟨fun i x => ofInt i * x⟩

theorem ofInt_ofNat (n : Nat) : ofInt (n : Int) = ofNat n := rfl

theorem ofInt_neg (i : Int) : ofInt (-i) = -(ofInt i) := by
  unfold ofInt
  have h : ((-i : Int) : Rat) = -((i : Int) : Rat) := by grind
  rw [h, ofRat_neg]

instance : Lean.Grind.Semiring EReal where
  add_zero := add_zero
  add_comm := add_comm
  add_assoc := add_assoc
  mul_assoc := mul_assoc
  mul_one := mul_one
  one_mul := one_mul
  left_distrib := mul_add
  right_distrib := add_mul
  zero_mul := zero_mul
  mul_zero := mul_zero
  pow_zero := fun _ => rfl
  pow_succ := fun _ _ => rfl
  ofNat_succ := fun a => ofNat_add a 1
  ofNat_eq_natCast := fun _ => rfl
  nsmul_eq_natCast_mul := fun _ _ => rfl

instance : Lean.Grind.Ring EReal where
  neg_add_cancel := neg_add_cancel
  sub_eq_add_neg := sub_eq_add_neg
  neg_zsmul := fun i x => by
    change ofInt (-i) * x = -(ofInt i * x)
    rw [ofInt_neg, neg_mul]
  zsmul_natCast_eq_nsmul := fun _ _ => rfl
  intCast_ofNat := ofInt_ofNat
  intCast_neg := ofInt_neg

instance : Lean.Grind.CommRing EReal where
  mul_comm := mul_comm

instance : Std.IsPreorder EReal where
  le_refl := le_refl
  le_trans := fun _ _ _ => le_trans

instance : Std.IsPartialOrder EReal where
  le_antisymm := fun _ _ => le_antisymm

instance : Std.IsLinearOrder EReal where
  le_total := le_total

instance : Std.LawfulOrderLT EReal where
  lt_iff := fun _ _ => lt_iff_le_not_ge

instance : Lean.Grind.OrderedAdd EReal where
  add_le_left_iff := fun c => ⟨fun h => add_le_add_right h c, fun h => by
    have h1 := add_le_add_right h (-c)
    rwa [add_assoc, add_assoc, add_neg_cancel, add_zero, add_zero] at h1⟩

instance : Lean.Grind.OrderedRing EReal where
  zero_lt_one := zero_lt_one
  mul_lt_mul_of_pos_left := fun h hc => mul_lt_mul_of_pos_left h hc
  mul_lt_mul_of_pos_right := fun h hc => mul_lt_mul_of_pos_right h hc

end EReal
end CollatzMoonshot

