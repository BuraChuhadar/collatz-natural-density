import CollatzMoonshot.Basic
import CollatzMoonshot.DensityZero
import CollatzMoonshot.KrasikovLagarias
import CollatzMoonshot.Syracuse
import CollatzMoonshot.SyracuseMixing

/-!
# CollatzMoonshot.TiltedSyracuseEnergy

Proves the **Unconditional Tilted-Syracuse $L^2$-Energy Contraction Bound** and the
**Exact Finite-Fiber Energy Inequality** connecting actual Collatz/Syracuse orbits to
the tilted 3-adic Syracuse measure $\mu_m^{(7/13)}$ in pure core Lean 4 (zero Mathlib,
zero `sorry`, zero `native_decide`, zero custom axioms, zero `set_option` overrides).

## Headline Theorems
1. `tilted_syracuse_L2_bound`:
   For **every** `m : Nat`:
   `1000 ^ m * corrNum 7 13 m 1 0 ≤ 10000 * 1027 ^ m * (tiltDenom 7 13 m) ^ 2`.
2. `syracuse_fiber_tilt_bound`:
   For **every** `X, m, K1, y : Nat` with `2 * 3 ^ m ≤ y`:
   `6 ^ m * tiltDenom 7 13 m * y * 14 ^ K1 *
     countPred (fun n => n % 2 = 1 ∧ K1 ≤ totalShift m n ∧ iter S m n = y) X ≤
     2 * 3 ^ m * X * 13 ^ K1 * 7 ^ m * muTiltNum 7 13 m (y % 3 ^ m)`.
-/

namespace CollatzMoonshot

/-! ### Section 1: Pure-`Nat` `sumRange` Algebra, Bijections, and Geometric Series -/

private theorem pow3_pos_te (m : Nat) : 0 < 3 ^ m :=
  Nat.pow_pos (by decide)

private theorem mul_reassoc_4a (a b c d : Nat) :
    a * (b * c * d) = c * (b * a * d) := by
  calc a * (b * c * d)
      = (a * (b * c)) * d := (Nat.mul_assoc a (b * c) d).symm
    _ = (c * (b * a)) * d := by
        congr 1
        rw [← Nat.mul_assoc a b c, Nat.mul_comm (a * b) c, Nat.mul_comm a b]
    _ = c * (b * a * d) := Nat.mul_assoc c (b * a) d

private theorem mul_reassoc_5a (a b c d e : Nat) :
    a * (b * c * d * e) = (b * d * a) * (c * e) := by
  calc a * (b * c * d * e)
      = a * ((b * d) * (c * e)) := by
        congr 1
        rw [Nat.mul_assoc b c d, Nat.mul_comm c d, ← Nat.mul_assoc b d c, Nat.mul_assoc (b * d) c e]
    _ = (b * d * a) * (c * e) := by
        rw [← Nat.mul_assoc a (b * d), Nat.mul_comm a (b * d)]

private theorem mul_pair_sq (a b d : Nat) :
    a * b * (d * d) = (a * d) * (b * d) := by
  calc a * b * (d * d)
      = a * (b * d * d) := by rw [Nat.mul_assoc a b, ← Nat.mul_assoc b d d]
    _ = a * (d * (b * d)) := by rw [Nat.mul_comm (b * d) d]
    _ = (a * d) * (b * d) := (Nat.mul_assoc a d (b * d)).symm

private theorem mul_reassoc_fiber (y c1 p2 p7 c2 : Nat) :
    y * (c1 * (p2 * p7)) * c2 = (p2 * y) * (c1 * (p7 * c2)) := by
  calc y * (c1 * (p2 * p7)) * c2
      = y * (p2 * (c1 * p7)) * c2 := by
        congr 2; rw [← Nat.mul_assoc c1 p2 p7, Nat.mul_comm c1 p2, Nat.mul_assoc p2 c1 p7]
    _ = (p2 * y) * ((c1 * p7) * c2) := by
        rw [← Nat.mul_assoc y p2 (c1 * p7), Nat.mul_comm y p2, Nat.mul_assoc (p2 * y)]
    _ = (p2 * y) * (c1 * (p7 * c2)) := by rw [Nat.mul_assoc c1 p7 c2]

private theorem sumRange_zero_fn (N : Nat) :
    sumRange N (fun _ => 0) = 0 := by
  induction N with
  | zero => rfl
  | succ N ih => simp only [sumRange, ih, Nat.add_zero]

private theorem sumRange_congr {N : Nat} {f g : Nat → Nat}
    (h : ∀ i, i < N → f i = g i) :
    sumRange N f = sumRange N g := by
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [sumRange]
    rw [ih (fun i hi => h i (by omega)), h N (by omega)]

private theorem sumRange_mul_right_te (N c : Nat) (f : Nat → Nat) :
    sumRange N (fun i => f i * c) = sumRange N f * c := by
  induction N with
  | zero => simp [sumRange]
  | succ N ih => simp only [sumRange, ih, Nat.add_mul]

private theorem sumRange_swap (A B : Nat) (F : Nat → Nat → Nat) :
    sumRange A (fun i => sumRange B (fun j => F i j)) =
    sumRange B (fun j => sumRange A (fun i => F i j)) := by
  induction A with
  | zero =>
    simp only [sumRange]
    exact (sumRange_zero_fn B).symm
  | succ A ih =>
    simp only [sumRange]
    rw [ih, ← sumRange_add_fn]

private theorem sumRange_ite_eq (M k v : Nat) (hk : k < M) :
    sumRange M (fun i => if i = k then v else 0) = v := by
  induction M with
  | zero => omega
  | succ M ih =>
    simp only [sumRange]
    by_cases h : M = k
    · subst h
      have h0 : sumRange M (fun i => if i = M then v else 0) = 0 := by
        rw [sumRange_congr (g := fun _ => 0) (fun i hi => by
          have hne : i ≠ M := by omega
          simp [hne])]
        exact sumRange_zero_fn M
      simp [h0]
    · have hlt : k < M := by omega
      simp [h, ih hlt]

private theorem sumRange_ite_eq_symm (M k v : Nat) (hk : k < M) :
    sumRange M (fun i => if k = i then v else 0) = v := by
  rw [sumRange_congr (g := fun i => if i = k then v else 0) (fun i _ => by
    by_cases h : k = i
    · subst h; simp
    · have h' : i ≠ k := fun he => h he.symm
      simp [h, h'])]
  exact sumRange_ite_eq M k v hk

/-- Reindexing `sumRange M` by any explicit bijection `(g, h)` on `{0, ..., M - 1}`. -/
private theorem sumRange_bij (M : Nat) (g h : Nat → Nat) (f : Nat → Nat)
    (hg_lt : ∀ s, s < M → g s < M)
    (hh_lt : ∀ u, u < M → h u < M)
    (hhg : ∀ s, s < M → h (g s) = s)
    (hgh : ∀ u, u < M → g (h u) = u) :
    sumRange M (fun s => f (g s)) = sumRange M f := by
  have h1 : sumRange M (fun s => f (g s)) =
      sumRange M (fun s => sumRange M (fun u => if g s = u then f u else 0)) := by
    apply sumRange_congr
    intro s hs
    have hlt := hg_lt s hs
    have hsub : sumRange M (fun u => if g s = u then f u else 0) =
        sumRange M (fun u => if g s = u then f (g s) else 0) := by
      apply sumRange_congr
      intro u _
      by_cases he : g s = u
      · rw [he]
      · simp only [he, ↓reduceIte]
    rw [hsub, sumRange_ite_eq_symm M (g s) (f (g s)) hlt]
  rw [h1, sumRange_swap]
  apply sumRange_congr
  intro u hu
  have hsub : sumRange M (fun s => if g s = u then f u else 0) =
      sumRange M (fun s => if s = h u then f u else 0) := by
    apply sumRange_congr
    intro s hs
    have hiff : g s = u ↔ s = h u := by
      constructor
      · intro he; rw [← hhg s hs, he]
      · intro he; rw [he, hgh u hu]
    by_cases he : s = h u
    · have he' : g s = u := hiff.mpr he
      rw [he', he]; simp only [↓reduceIte]
    · have he' : g s ≠ u := fun hc => he (hiff.mp hc)
      simp only [he', he, ↓reduceIte]
  rw [hsub, sumRange_ite_eq M (h u) (f u) (hh_lt u hu)]

/-- Product decomposition `sumRange (q * L) f = ∑_{r < L} ∑_{j < q} f (r + j * L)`. -/
private theorem sumRange_mul_decomp (q L : Nat) (f : Nat → Nat) :
    sumRange (q * L) f = sumRange L (fun r => sumRange q (fun j => f (r + j * L))) := by
  induction q with
  | zero =>
    simp only [Nat.zero_mul, sumRange]
    exact (sumRange_zero_fn L).symm
  | succ q ih =>
    rw [Nat.succ_mul, sumRange_add, ih]
    have hswap : sumRange L (fun r => f (q * L + r)) =
        sumRange L (fun r => f (r + q * L)) :=
      sumRange_congr (fun r _ => by rw [Nat.add_comm])
    rw [hswap, ← sumRange_add_fn]
    apply sumRange_congr
    intro r _
    rfl

/-- Splitting `sumRange (3 * M)` into the three residue classes mod `3`. -/
private theorem sumRange_mul3_split (M : Nat) (f : Nat → Nat) :
    sumRange (3 * M) f =
    sumRange M (fun t => f (3 * t) + f (3 * t + 1) + f (3 * t + 2)) := by
  induction M with
  | zero => simp [sumRange]
  | succ M ih =>
    have h3 : 3 * (M + 1) = 3 * M + 1 + 1 + 1 := by omega
    rw [h3]
    simp only [sumRange, ih]
    omega

/-- Exact telescoping geometric sum: `(b - a) * ∑_{j < L} a^j * b^(L - 1 - j) = b^L - a^L`. -/
theorem geomSeries_mul_sub (a b L : Nat) (hab : a ≤ b) :
    (b - a) * sumRange L (fun j => a ^ j * b ^ (L - 1 - j)) = b ^ L - a ^ L := by
  induction L with
  | zero => simp [sumRange]
  | succ L ih =>
    simp only [sumRange]
    have hsub0 : L + 1 - 1 - L = 0 := by omega
    rw [hsub0, Nat.pow_zero, Nat.mul_one]
    have hshift : sumRange L (fun j => a ^ j * b ^ (L + 1 - 1 - j)) =
        b * sumRange L (fun j => a ^ j * b ^ (L - 1 - j)) := by
      rw [← sumRange_mul_left]
      apply sumRange_congr
      intro j hj
      have he : L + 1 - 1 - j = (L - 1 - j) + 1 := by omega
      rw [he, Nat.pow_succ]
      calc a ^ j * (b ^ (L - 1 - j) * b)
          = (a ^ j * b ^ (L - 1 - j)) * b := (Nat.mul_assoc _ _ _).symm
        _ = b * (a ^ j * b ^ (L - 1 - j)) := Nat.mul_comm _ _
    rw [hshift, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (b - a) b, Nat.mul_assoc, ih]
    have hpow_le : a ^ L ≤ b ^ L := Nat.pow_le_pow_left hab L
    have h1 : b * (b ^ L - a ^ L) = b * b ^ L - b * a ^ L := Nat.mul_sub_left_distrib b (b ^ L) (a ^ L)
    have h2 : (b - a) * a ^ L = b * a ^ L - a * a ^ L := Nat.mul_sub_right_distrib b a (a ^ L)
    have hle1 : b * a ^ L ≤ b * b ^ L := Nat.mul_le_mul_left b hpow_le
    have hle2 : a * a ^ L ≤ b * a ^ L := Nat.mul_le_mul_right (a ^ L) hab
    have hbp : b ^ (L + 1) = b * b ^ L := by rw [Nat.pow_succ, Nat.mul_comm]
    have hap : a ^ (L + 1) = a * a ^ L := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [h1, h2, hbp, hap]
    omega

/-! ### Section 2: Folded Tilted Geometric Step Weights `tiltStepNum` & `K = 5` Operator Bound -/

/-- Exact integer numerator of the folded `Geom(a / b)` distribution modulo `L`. -/
def tiltStepNum (a b L r : Nat) : Nat :=
  if r = 0 then (b - a) * a ^ (L - 1)
  else (b - a) * a ^ (r - 1) * b ^ (L - r)

/-- Exact total weight `∑_{r < L} tiltStepNum a b L r = b^L - a^L`. -/
theorem sumRange_tiltStepNum (a b L : Nat) (hab : a ≤ b) (hL : L ≥ 1) :
    sumRange L (tiltStepNum a b L) = b ^ L - a ^ L := by
  have hL1 : L = 1 + (L - 1) := by omega
  have hsplit : sumRange L (tiltStepNum a b L) =
      tiltStepNum a b L 0 + sumRange (L - 1) (fun j => tiltStepNum a b L (j + 1)) := by
    have h := sumRange_add 1 (L - 1) (tiltStepNum a b L)
    rw [← hL1] at h
    rw [h]
    simp only [sumRange, Nat.zero_add]
    congr 1
    apply sumRange_congr
    intro j _
    rw [Nat.add_comm]
  rw [hsplit]
  have h0 : tiltStepNum a b L 0 = (b - a) * (a ^ (L - 1) * b ^ (L - 1 - (L - 1))) := by
    unfold tiltStepNum
    simp
  have hrest : sumRange (L - 1) (fun j => tiltStepNum a b L (j + 1)) =
      (b - a) * sumRange (L - 1) (fun j => a ^ j * b ^ (L - 1 - j)) := by
    rw [← sumRange_mul_left]
    apply sumRange_congr
    intro j _
    unfold tiltStepNum
    simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte]
    have h1 : j + 1 - 1 = j := by omega
    have h2 : L - (j + 1) = L - 1 - j := by omega
    rw [h1, h2, Nat.mul_assoc]
  rw [h0, hrest, Nat.add_comm, ← Nat.mul_add]
  have hsum : sumRange (L - 1) (fun j => a ^ j * b ^ (L - 1 - j)) +
      a ^ (L - 1) * b ^ (L - 1 - (L - 1)) =
      sumRange L (fun j => a ^ j * b ^ (L - 1 - j)) := by
    have hL' : L = (L - 1) + 1 := by omega
    conv => rhs; rw [hL', sumRange]
    congr 1
  rw [hsum]
  exact geomSeries_mul_sub a b L hab

/-- Exact period-folding identity from `q * L` down to `L`. -/
theorem tiltStepNum_fold_mul (a b L q r : Nat) (hab : a ≤ b) (hL : L ≥ 1) (hq : q ≥ 1) (hr : r < L) :
    sumRange q (fun j => tiltStepNum a b (q * L) (r + j * L)) * (b ^ L - a ^ L) =
    tiltStepNum a b L r * (b ^ (q * L) - a ^ (q * L)) := by
  have habL : a ^ L ≤ b ^ L := Nat.pow_le_pow_left hab L
  have hgeom := geomSeries_mul_sub (a ^ L) (b ^ L) q habL
  have hpow_b : (b ^ L) ^ q = b ^ (q * L) := by rw [← Nat.pow_mul, Nat.mul_comm]
  have hpow_a : (a ^ L) ^ q = a ^ (q * L) := by rw [← Nat.pow_mul, Nat.mul_comm]
  rw [hpow_b, hpow_a] at hgeom
  by_cases hr0 : r = 0
  · subst hr0
    have hq1 : q = 1 + (q - 1) := by omega
    have hsplit : sumRange q (fun j => tiltStepNum a b (q * L) (0 + j * L)) =
        tiltStepNum a b (q * L) 0 +
        sumRange (q - 1) (fun j => tiltStepNum a b (q * L) ((j + 1) * L)) := by
      have h := sumRange_add 1 (q - 1) (fun j => tiltStepNum a b (q * L) (0 + j * L))
      rw [← hq1] at h
      rw [h]
      simp only [sumRange, Nat.zero_add, Nat.zero_mul]
      congr 1
      apply sumRange_congr
      intro j _
      rw [Nat.add_comm 1 j]
    have hterm0 : tiltStepNum a b (q * L) 0 =
        tiltStepNum a b L 0 * ((a ^ L) ^ (q - 1) * (b ^ L) ^ (q - 1 - (q - 1))) := by
      unfold tiltStepNum
      simp only [↓reduceIte, Nat.sub_self, Nat.pow_zero, Nat.mul_one]
      rw [Nat.mul_assoc, ← Nat.pow_mul, ← Nat.pow_add]
      congr 2
      have hmul : L * (q - 1) = q * L - L := by
        rw [Nat.mul_sub_left_distrib, Nat.mul_one, Nat.mul_comm]
      have hqL : L ≤ q * L := by
        have := Nat.mul_le_mul_right L hq; simpa using this
      omega
    have hterms : sumRange (q - 1) (fun j => tiltStepNum a b (q * L) ((j + 1) * L)) =
        tiltStepNum a b L 0 * sumRange (q - 1) (fun j => (a ^ L) ^ j * (b ^ L) ^ (q - 1 - j)) := by
      rw [← sumRange_mul_left]
      apply sumRange_congr
      intro j hj
      have hne : (j + 1) * L ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
      unfold tiltStepNum
      simp only [hne, ↓reduceIte]
      rw [← Nat.pow_mul, ← Nat.pow_mul]
      have h1 : (j + 1) * L - 1 = (L - 1) + L * j := by
        rw [Nat.succ_mul, Nat.mul_comm L j]; omega
      have h2 : q * L - (j + 1) * L = L * (q - 1 - j) := by
        rw [Nat.mul_comm L (q - 1 - j), Nat.sub_mul, Nat.sub_mul, Nat.one_mul, Nat.succ_mul]
        have hle1 : (j + 1) * L ≤ q * L := Nat.mul_le_mul_right L (by omega)
        have hle2 : L ≤ q * L := by have := Nat.mul_le_mul_right L hq; simpa using this
        omega
      rw [h1, h2, Nat.pow_add, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc]
    rw [hsplit, hterm0, hterms, Nat.add_comm, ← Nat.mul_add]
    have hsum : sumRange (q - 1) (fun j => (a ^ L) ^ j * (b ^ L) ^ (q - 1 - j)) +
        (a ^ L) ^ (q - 1) * (b ^ L) ^ (q - 1 - (q - 1)) =
        sumRange q (fun j => (a ^ L) ^ j * (b ^ L) ^ (q - 1 - j)) := by
      have hq' : q = (q - 1) + 1 := by omega
      conv => rhs; rw [hq', sumRange]
      congr 1
    rw [hsum, Nat.mul_assoc, Nat.mul_comm _ (b ^ L - a ^ L), hgeom]
  · have hsum_eq : sumRange q (fun j => tiltStepNum a b (q * L) (r + j * L)) =
        tiltStepNum a b L r * sumRange q (fun j => (a ^ L) ^ j * (b ^ L) ^ (q - 1 - j)) := by
      rw [← sumRange_mul_left]
      apply sumRange_congr
      intro j hj
      have hne : r + j * L ≠ 0 := by omega
      unfold tiltStepNum
      simp only [hr0, hne, ↓reduceIte]
      rw [← Nat.pow_mul, ← Nat.pow_mul]
      have h1 : r + j * L - 1 = (r - 1) + L * j := by rw [Nat.mul_comm L j]; omega
      have h2 : q * L - (r + j * L) = (L - r) + L * (q - 1 - j) := by
        rw [Nat.mul_comm L (q - 1 - j), Nat.sub_mul, Nat.sub_mul, Nat.one_mul]
        have hle1 : (j + 1) * L ≤ q * L := Nat.mul_le_mul_right L (by omega)
        rw [Nat.succ_mul] at hle1
        omega
      rw [h1, h2, Nat.pow_add, Nat.pow_add]
      have e1 : (b - a) * (a ^ (r - 1) * a ^ (L * j)) = (b - a) * a ^ (r - 1) * a ^ (L * j) :=
        (Nat.mul_assoc _ _ _).symm
      rw [e1, Nat.mul_assoc, ← Nat.mul_assoc (a ^ (L * j)),
          Nat.mul_comm (a ^ (L * j)) (b ^ (L - r)), Nat.mul_assoc (b ^ (L - r)), ← Nat.mul_assoc]
    rw [hsum_eq, Nat.mul_assoc, Nat.mul_comm _ (b ^ L - a ^ L), hgeom]


/-- Exact closed form for the tail weight sum (`rv = 0` and `21 ≤ rv < 162`). -/
theorem BK_Wtail_sum_eq :
    sumRange 162 (fun rv => if 1 ≤ rv ∧ rv ≤ 20 then 0 else tiltStepNum 7 13 162 rv) =
    7 ^ 20 * 13 ^ 142 - 7 ^ 162 := by
  have htot := sumRange_tiltStepNum 7 13 162 (by decide) (by decide)
  have hsplit : sumRange 162 (tiltStepNum 7 13 162) =
      sumRange 162 (fun rv => if 1 ≤ rv ∧ rv ≤ 20 then tiltStepNum 7 13 162 rv else 0) +
      sumRange 162 (fun rv => if 1 ≤ rv ∧ rv ≤ 20 then 0 else tiltStepNum 7 13 162 rv) := by
    rw [← sumRange_add_fn]
    apply sumRange_congr
    intro rv _
    by_cases h : 1 ≤ rv ∧ rv ≤ 20 <;> simp [h]
  have hhead : sumRange 162 (fun rv => if 1 ≤ rv ∧ rv ≤ 20 then tiltStepNum 7 13 162 rv else 0) =
      13 ^ 142 * (13 ^ 20 - 7 ^ 20) := by
    have hsplit1 := sumRange_add 21 141 (fun rv => if 1 ≤ rv ∧ rv ≤ 20 then tiltStepNum 7 13 162 rv else 0)
    have h162 : (21 + 141 : Nat) = 162 := by decide
    rw [h162] at hsplit1
    rw [hsplit1]
    have htail0 : sumRange 141 (fun i =>
        if 1 ≤ 21 + i ∧ 21 + i ≤ 20 then tiltStepNum 7 13 162 (21 + i) else 0) = 0 := by
      rw [sumRange_congr (g := fun _ => 0) (fun i _ => by
        have hnot : ¬ (1 ≤ 21 + i ∧ 21 + i ≤ 20) := by omega
        simp [hnot])]
      exact sumRange_zero_fn 141
    rw [htail0, Nat.add_zero]
    have hsplit2 := sumRange_add 1 20 (fun rv => if 1 ≤ rv ∧ rv ≤ 20 then tiltStepNum 7 13 162 rv else 0)
    have h21 : (1 + 20 : Nat) = 21 := by decide
    rw [h21] at hsplit2
    rw [hsplit2]
    have hzero1 : sumRange 1 (fun rv => if 1 ≤ rv ∧ rv ≤ 20 then tiltStepNum 7 13 162 rv else 0) = 0 := by
      simp [sumRange]
    rw [hzero1, Nat.zero_add]
    have hgeom := geomSeries_mul_sub 7 13 20 (by decide)
    have hstep : sumRange 20 (fun j =>
        if 1 ≤ 1 + j ∧ 1 + j ≤ 20 then tiltStepNum 7 13 162 (1 + j) else 0) =
        13 ^ 142 * ((13 - 7) * sumRange 20 (fun j => 7 ^ j * 13 ^ (20 - 1 - j))) := by
      rw [← sumRange_mul_left, ← sumRange_mul_left]
      apply sumRange_congr
      intro j hj
      have hcond : 1 ≤ 1 + j ∧ 1 + j ≤ 20 := by omega
      simp only [hcond.1, hcond.2, and_self, ↓reduceIte]
      unfold tiltStepNum
      have hne : 1 + j ≠ 0 := by omega
      simp only [hne, ↓reduceIte]
      have hsub1 : 1 + j - 1 = j := by omega
      have hsub2 : 162 - (1 + j) = 142 + (20 - 1 - j) := by omega
      rw [hsub1, hsub2, Nat.pow_add]
      rw [← Nat.mul_assoc ((13 - 7) * 7 ^ j) (13 ^ 142),
          Nat.mul_comm ((13 - 7) * 7 ^ j) (13 ^ 142),
          Nat.mul_assoc (13 ^ 142), Nat.mul_assoc (13 - 7)]
    rw [hstep, hgeom]
  have hmul : 13 ^ 142 * (13 ^ 20 - 7 ^ 20) = 13 ^ 162 - 7 ^ 20 * 13 ^ 142 := by
    rw [Nat.mul_sub_left_distrib, ← Nat.pow_add, Nat.mul_comm (13 ^ 142) (7 ^ 20)]
  have hle1 : 7 ^ 20 * 13 ^ 142 ≤ 13 ^ 162 := by
    have h713 : 7 ^ 20 ≤ 13 ^ 20 := Nat.pow_le_pow_left (by decide) 20
    have := Nat.mul_le_mul_right (13 ^ 142) h713
    rw [← Nat.pow_add] at this
    exact this
  have hle2 : 7 ^ 162 ≤ 7 ^ 20 * 13 ^ 142 := by
    have h713 : 7 ^ 142 ≤ 13 ^ 142 := Nat.pow_le_pow_left (by decide) 142
    have := Nat.mul_le_mul_left (7 ^ 20) h713
    rw [← Nat.pow_add] at this
    exact this
  rw [htot, hhead, hmul] at hsplit
  omega


/-! ### Section 3: Exact Pure-`Nat` Tilted Syracuse Measure `muTiltNum` & Correlation `corrNum` -/

/-- Exact denominator `∏_{k=0}^{m-1} (b^(2*3^k) - a^(2*3^k))` of `muTiltNum a b m`. -/
def tiltDenom (a b : Nat) : Nat → Nat
  | 0 => 1
  | m + 1 => tiltDenom a b m * (b ^ (2 * 3 ^ m) - a ^ (2 * 3 ^ m))

private theorem pow_lt_pow_left_te {a b k : Nat} (hab : a < b) (hk : k ≥ 1) : a ^ k < b ^ k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0; simpa using hab
    · rw [Nat.pow_succ, Nat.pow_succ]
      by_cases ha0 : a = 0
      · subst ha0
        rw [Nat.zero_pow (by omega), Nat.zero_mul]
        exact Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
      · have h1 := ih (by omega)
        have h2 := Nat.mul_lt_mul_of_pos_right h1 (by omega : 0 < a)
        have h3 := Nat.mul_lt_mul_of_pos_left hab (Nat.pow_pos (by omega : 0 < b) (n := k))
        omega

theorem tiltDenom_pos (a b m : Nat) (hab : a < b) : 0 < tiltDenom a b m := by
  induction m with
  | zero => exact Nat.zero_lt_one
  | succ m ih =>
    simp only [tiltDenom]
    have hL : 2 * 3 ^ m ≥ 1 := by have := pow3_pos_te m; omega
    have hlt : a ^ (2 * 3 ^ m) < b ^ (2 * 3 ^ m) := pow_lt_pow_left_te hab hL
    exact Nat.mul_pos ih (by omega)

/-- Exact pure-`Nat` numerator of the `Geom(a/b)`-tilted 3-adic Syracuse measure mod `3^m`. -/
def muTiltNum (a b : Nat) : Nat → Nat → Nat
  | 0, s => if s = 0 then 1 else 0
  | m + 1, s =>
    sumRange (2 * 3 ^ m) (fun rv =>
      let val := (2 ^ rv * s) % 3 ^ (m + 1)
      if val % 3 = 1 then
        tiltStepNum a b (2 * 3 ^ m) rv * muTiltNum a b m (val / 3)
      else 0)

/-- Exact pure-`Nat` `3^m`-scaled affine self-correlation `3^m * ∑_s μ(s) μ(α s + β mod 3^m)`. -/
def corrNum (a b m α β : Nat) : Nat :=
  3 ^ m * sumRange (3 ^ m) (fun s =>
    muTiltNum a b m s * muTiltNum a b m ((α * s + β) % 3 ^ m))

private theorem two_pow_mod_periodic (m e : Nat) :
    2 ^ e % 3 ^ (m + 1) = 2 ^ (e % (2 * 3 ^ m)) % 3 ^ (m + 1) := by
  let L := 2 * 3 ^ m
  have hL : L > 0 := by dsimp only [L]; have := pow3_pos_te m; omega
  have hphi : 2 ^ L % 3 ^ (m + 1) = 1 := two_pow_phi_mod_pow3 m
  have hq : ∀ q, 2 ^ (L * q) % 3 ^ (m + 1) = 1 := by
    intro q
    induction q with
    | zero =>
      simp only [Nat.mul_zero, Nat.pow_zero]
      have h3 : 1 < 3 ^ (m + 1) := by
        have := pow3_pos_te m; rw [Nat.pow_succ]; omega
      exact Nat.mod_eq_of_lt h3
    | succ q ih =>
      rw [Nat.mul_succ, Nat.pow_add, Nat.mul_mod, ih, hphi, Nat.mul_one]
      have h3 : 1 < 3 ^ (m + 1) := by
        have := pow3_pos_te m; rw [Nat.pow_succ]; omega
      exact Nat.mod_eq_of_lt h3
  have hdm := Nat.div_add_mod e L
  conv => lhs; rw [← hdm, Nat.pow_add, Nat.mul_mod, hq (e / L), Nat.one_mul, Nat.mod_mod]

/-- Multiplication by `2^rv` is a bijection on `{0, ..., 3^(m+1) - 1}`. -/
private theorem sumRange_mul_two_pow_bij (m rv : Nat) (f : Nat → Nat) :
    sumRange (3 ^ (m + 1)) (fun s => f ((2 ^ rv * s) % 3 ^ (m + 1))) =
    sumRange (3 ^ (m + 1)) f := by
  let M := 3 ^ (m + 1)
  let L := 2 * 3 ^ m
  have hM : 0 < M := pow3_pos_te (m + 1)
  have hL : 0 < L := by dsimp only [L]; have := pow3_pos_te m; omega
  let r := rv % L
  let inv := L - r
  have hinv_add : r + inv = L := by dsimp only [r, inv]; have := Nat.mod_lt rv hL; omega
  have hphi : 2 ^ L % M = 1 := two_pow_phi_mod_pow3 m
  have h2rv : 2 ^ rv % M = 2 ^ r % M := two_pow_mod_periodic m rv
  have hmul1 : (2 ^ inv * 2 ^ rv) % M = 1 := by
    rw [Nat.mul_mod, h2rv, ← Nat.mul_mod, ← Nat.pow_add, Nat.add_comm inv r, hinv_add, hphi]
  have hmul2 : (2 ^ rv * 2 ^ inv) % M = 1 := by rw [Nat.mul_comm, hmul1]
  apply sumRange_bij M (fun s => (2 ^ rv * s) % M) (fun u => (2 ^ inv * u) % M) f
  · intro s _; exact Nat.mod_lt _ hM
  · intro u _; exact Nat.mod_lt _ hM
  · intro s hs
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc,
        Nat.mul_mod (2 ^ inv * 2 ^ rv), hmul1, Nat.one_mul, Nat.mod_mod]
    exact Nat.mod_eq_of_lt hs
  · intro u hu
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc,
        Nat.mul_mod (2 ^ rv * 2 ^ inv), hmul2, Nat.one_mul, Nat.mod_mod]
    exact Nat.mod_eq_of_lt hu

/-- Exact total mass `∑_{s < 3^m} muTiltNum a b m s = tiltDenom a b m`. -/
theorem sumRange_muTiltNum (a b m : Nat) (hab : a ≤ b) :
    sumRange (3 ^ m) (muTiltNum a b m) = tiltDenom a b m := by
  induction m with
  | zero => simp [sumRange, muTiltNum, tiltDenom]
  | succ m ih =>
    simp only [muTiltNum, tiltDenom]
    rw [sumRange_swap]
    have hinner : ∀ rv, sumRange (3 ^ (m + 1)) (fun s =>
        let val := (2 ^ rv * s) % 3 ^ (m + 1)
        if val % 3 = 1 then
          tiltStepNum a b (2 * 3 ^ m) rv * muTiltNum a b m (val / 3)
        else 0) =
        tiltStepNum a b (2 * 3 ^ m) rv * tiltDenom a b m := by
      intro rv
      have hbij := sumRange_mul_two_pow_bij m rv (fun u =>
        if u % 3 = 1 then tiltStepNum a b (2 * 3 ^ m) rv * muTiltNum a b m (u / 3) else 0)
      rw [hbij]
      have hpow : 3 ^ (m + 1) = 3 * 3 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow, sumRange_mul3_split]
      have hsimp : sumRange (3 ^ m) (fun t =>
          (if (3 * t) % 3 = 1 then tiltStepNum a b (2 * 3 ^ m) rv * muTiltNum a b m ((3 * t) / 3) else 0) +
          (if (3 * t + 1) % 3 = 1 then tiltStepNum a b (2 * 3 ^ m) rv * muTiltNum a b m ((3 * t + 1) / 3) else 0) +
          (if (3 * t + 2) % 3 = 1 then tiltStepNum a b (2 * 3 ^ m) rv * muTiltNum a b m ((3 * t + 2) / 3) else 0)) =
          sumRange (3 ^ m) (fun t => tiltStepNum a b (2 * 3 ^ m) rv * muTiltNum a b m t) := by
        apply sumRange_congr
        intro t _
        have hm0 : (3 * t) % 3 = 0 := by omega
        have hm1 : (3 * t + 1) % 3 = 1 := by omega
        have hm2 : (3 * t + 2) % 3 = 2 := by omega
        have hd1 : (3 * t + 1) / 3 = t := by omega
        simp [hm0, hm1, hm2, hd1]
      rw [hsimp, sumRange_mul_left, ih]
    rw [sumRange_congr (fun rv _ => hinner rv), sumRange_mul_right_te,
        sumRange_tiltStepNum a b (2 * 3 ^ m) hab (by have := pow3_pos_te m; omega), Nat.mul_comm]

theorem muTiltNum_le_denom (a b m s : Nat) (hab : a ≤ b) (hs : s < 3 ^ m) :
    muTiltNum a b m s ≤ tiltDenom a b m := by
  rw [← sumRange_muTiltNum a b m hab]
  have h1 : muTiltNum a b m s = sumRange (3 ^ m) (fun i => if i = s then muTiltNum a b m s else 0) :=
    (sumRange_ite_eq (3 ^ m) s (muTiltNum a b m s) hs).symm
  rw [h1]
  apply sumRange_le_sumRange
  intro i _
  by_cases hi : i = s
  · subst hi; simp
  · simp [hi]

theorem corrNum_trivial_bound (a b m α β : Nat) (hab : a ≤ b) :
    corrNum a b m α β ≤ 3 ^ m * (tiltDenom a b m) ^ 2 := by
  unfold corrNum
  apply Nat.mul_le_mul_left
  calc sumRange (3 ^ m) (fun s => muTiltNum a b m s * muTiltNum a b m ((α * s + β) % 3 ^ m))
      ≤ sumRange (3 ^ m) (fun s => muTiltNum a b m s * tiltDenom a b m) := by
        apply sumRange_le_sumRange
        intro s _
        apply Nat.mul_le_mul_left
        exact muTiltNum_le_denom a b m _ hab (Nat.mod_lt _ (pow3_pos_te m))
    _ = sumRange (3 ^ m) (muTiltNum a b m) * tiltDenom a b m := sumRange_mul_right_te _ _ _
    _ = (tiltDenom a b m) ^ 2 := by rw [sumRange_muTiltNum a b m hab, Nat.pow_two]

/-- **Exact 1-Step Affine-Correlation Recurrence (`corrNum_succ`)**:
Expands `corrNum a b (m + 1) α β` exactly as a double sum over `rv, rw < 2 * 3^m` of
`corrNum a b m α' β'`. -/
theorem corrNum_succ (a b m α β : Nat) :
    corrNum a b (m + 1) α β =
    sumRange (2 * 3 ^ m) (fun rv => sumRange (2 * 3 ^ m) (fun rw =>
      let e := 2 * 3 ^ m + rw - rv
      let c := (2 ^ e * α + 2 ^ rw * β) % 3 ^ (m + 1)
      if c % 3 = 1 then
        3 * tiltStepNum a b (2 * 3 ^ m) rv * tiltStepNum a b (2 * 3 ^ m) rw *
          corrNum a b m ((2 ^ e * α) % 3 ^ m) (c / 3)
      else 0)) := by
  let M := 3 ^ (m + 1)
  let L := 2 * 3 ^ m
  have hM : 0 < M := pow3_pos_te (m + 1)
  have hL : 0 < L := by dsimp only [L]; have := pow3_pos_te m; omega
  have hphi : 2 ^ L % M = 1 := two_pow_phi_mod_pow3 m
  unfold corrNum
  -- Expand both `muTiltNum a b (m + 1)` sums and swap `s` to the inside
  have hexp : sumRange M (fun s =>
      muTiltNum a b (m + 1) s * muTiltNum a b (m + 1) ((α * s + β) % M)) =
      sumRange L (fun rv => sumRange L (fun rw =>
        sumRange M (fun s =>
          (let val1 := (2 ^ rv * s) % M
           if val1 % 3 = 1 then tiltStepNum a b L rv * muTiltNum a b m (val1 / 3) else 0) *
          (let val2 := (2 ^ rw * ((α * s + β) % M)) % M
           if val2 % 3 = 1 then tiltStepNum a b L rw * muTiltNum a b m (val2 / 3) else 0)))) := by
    have hmul_sum : ∀ s,
        muTiltNum a b (m + 1) s * muTiltNum a b (m + 1) ((α * s + β) % M) =
        sumRange L (fun rv => sumRange L (fun rw =>
          (let val1 := (2 ^ rv * s) % M
           if val1 % 3 = 1 then tiltStepNum a b L rv * muTiltNum a b m (val1 / 3) else 0) *
          (let val2 := (2 ^ rw * ((α * s + β) % M)) % M
           if val2 % 3 = 1 then tiltStepNum a b L rw * muTiltNum a b m (val2 / 3) else 0))) := by
      intro s
      simp only [muTiltNum]
      rw [← sumRange_mul_right_te]
      apply sumRange_congr
      intro rv _
      rw [← sumRange_mul_left]
    rw [sumRange_congr (fun s _ => hmul_sum s), sumRange_swap]
    apply sumRange_congr
    intro rv _
    rw [sumRange_swap]
  change M * _ = _
  rw [hexp, ← sumRange_mul_left]
  apply sumRange_congr
  intro rv hrv
  rw [← sumRange_mul_left]
  apply sumRange_congr
  intro rw hrw
  -- Change variable `u = (2^rv * s) % M` using `s ≡ 2^(L - rv) * u (mod M)`
  let inv := L - rv
  have hinv_add : rv + inv = L := by dsimp only [inv]; omega
  have hmul1 : (2 ^ rv * 2 ^ inv) % M = 1 := by
    rw [← Nat.pow_add, hinv_add, hphi]
  have hval2_eq : ∀ s,
      (2 ^ rw * ((α * s + β) % M)) % M =
      (2 ^ (L + rw - rv) * α * ((2 ^ rv * s) % M) + 2 ^ rw * β) % M := by
    intro s
    have he_eq : L + rw - rv = rw + inv := by dsimp only [inv]; omega
    rw [Nat.mul_mod (2 ^ rw), Nat.mod_mod, ← Nat.mul_mod, Nat.mul_add]
    rw [Nat.add_mod _ (2 ^ rw * β), Nat.add_mod _ (2 ^ rw * β)]
    congr 1; congr 1
    rw [he_eq, Nat.pow_add]
    have hmod_step :
        (2 ^ rw * 2 ^ inv * α * ((2 ^ rv * s) % M)) % M =
        ((2 ^ rv * 2 ^ inv) * (2 ^ rw * (α * s))) % M := by
      rw [Nat.mul_mod _ ((2 ^ rv * s) % M), Nat.mod_mod, ← Nat.mul_mod]
      congr 1
      calc 2 ^ rw * 2 ^ inv * α * (2 ^ rv * s)
          = 2 ^ rw * (2 ^ inv * (α * (2 ^ rv * s))) := by
            rw [Nat.mul_assoc, Nat.mul_assoc]
        _ = 2 ^ rw * (2 ^ inv * (2 ^ rv * (α * s))) := by
            congr 2; rw [← Nat.mul_assoc, Nat.mul_comm α (2 ^ rv), Nat.mul_assoc]
        _ = 2 ^ rw * ((2 ^ rv * 2 ^ inv) * (α * s)) := by
            congr 1; rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ inv) (2 ^ rv)]
        _ = (2 ^ rv * 2 ^ inv) * (2 ^ rw * (α * s)) := by
            rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ rw), Nat.mul_assoc]
    rw [hmod_step, Nat.mul_mod (2 ^ rv * 2 ^ inv), hmul1, Nat.one_mul, Nat.mod_mod]
  rw [sumRange_congr (fun s _ => by rw [hval2_eq s])]
  have hbij := sumRange_mul_two_pow_bij m rv (fun u =>
    (if u % 3 = 1 then tiltStepNum a b L rv * muTiltNum a b m (u / 3) else 0) *
    (let val2 := (2 ^ (L + rw - rv) * α * u + 2 ^ rw * β) % M
     if val2 % 3 = 1 then tiltStepNum a b L rw * muTiltNum a b m (val2 / 3) else 0))
  rw [hbij]
  -- Split `u ∈ {0..3^(m+1)-1}` into `3*t, 3*t+1, 3*t+2`; only `u = 3*t + 1` survives!
  have hpow : M = 3 * 3 ^ m := by dsimp only [M]; rw [Nat.pow_succ, Nat.mul_comm]
  have hpow' : 3 ^ (m + 1) = 3 * 3 ^ m := hpow
  have hmul3 := sumRange_mul3_split (3 ^ m) (fun u =>
    (if u % 3 = 1 then tiltStepNum a b L rv * muTiltNum a b m (u / 3) else 0) *
    (let val2 := (2 ^ (L + rw - rv) * α * u + 2 ^ rw * β) % M
     if val2 % 3 = 1 then tiltStepNum a b L rw * muTiltNum a b m (val2 / 3) else 0))
  rw [← hpow'] at hmul3
  rw [hmul3]
  let e := L + rw - rv
  let c := (2 ^ e * α + 2 ^ rw * β) % M
  have hterm : ∀ t,
      ((if (3 * t) % 3 = 1 then tiltStepNum a b L rv * muTiltNum a b m ((3 * t) / 3) else 0) *
        (let val2 := (2 ^ e * α * (3 * t) + 2 ^ rw * β) % M
         if val2 % 3 = 1 then tiltStepNum a b L rw * muTiltNum a b m (val2 / 3) else 0)) +
      ((if (3 * t + 1) % 3 = 1 then tiltStepNum a b L rv * muTiltNum a b m ((3 * t + 1) / 3) else 0) *
        (let val2 := (2 ^ e * α * (3 * t + 1) + 2 ^ rw * β) % M
         if val2 % 3 = 1 then tiltStepNum a b L rw * muTiltNum a b m (val2 / 3) else 0)) +
      ((if (3 * t + 2) % 3 = 1 then tiltStepNum a b L rv * muTiltNum a b m ((3 * t + 2) / 3) else 0) *
        (let val2 := (2 ^ e * α * (3 * t + 2) + 2 ^ rw * β) % M
         if val2 % 3 = 1 then tiltStepNum a b L rw * muTiltNum a b m (val2 / 3) else 0)) =
      if c % 3 = 1 then
        (tiltStepNum a b L rv * tiltStepNum a b L rw) *
          (muTiltNum a b m t * muTiltNum a b m (((2 ^ e * α) % 3 ^ m * t + c / 3) % 3 ^ m))
      else 0 := by
    intro t
    have hm0 : (3 * t) % 3 = 0 := by omega
    have hm1 : (3 * t + 1) % 3 = 1 := by omega
    have hm2 : (3 * t + 2) % 3 = 2 := by omega
    have hd1 : (3 * t + 1) / 3 = t := by omega
    simp only [hm0, hm1, hm2, hd1, ↓reduceIte, Nat.zero_mul, Nat.zero_add, Nat.add_zero,
               show (0 : Nat) ≠ 1 by decide, show (2 : Nat) ≠ 1 by decide]
    -- Reduce `val2 = (2^e * α * (3*t + 1) + 2^rw * β) % M`
    have hval2_id : (2 ^ e * α * (3 * t + 1) + 2 ^ rw * β) % M =
        (3 * (2 ^ e * α * t) + c) % M := by
      have hexp1 : 2 ^ e * α * (3 * t + 1) + 2 ^ rw * β =
          3 * (2 ^ e * α * t) + (2 ^ e * α + 2 ^ rw * β) := by
        rw [Nat.mul_add, Nat.mul_one]
        have h3 : 2 ^ e * α * (3 * t) = 3 * (2 ^ e * α * t) := by
          rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ e * α) 3, Nat.mul_assoc]
        rw [h3]; omega
      dsimp only [c]
      rw [hexp1, Nat.add_mod, Nat.add_mod (3 * (2 ^ e * α * t)), Nat.mod_mod]
    have h3dvd : 3 ∣ M := ⟨3 ^ m, hpow⟩
    have hval2_mod3 : ((2 ^ e * α * (3 * t + 1) + 2 ^ rw * β) % M) % 3 = c % 3 := by
      rw [hval2_id]
      have hmodM : (3 * (2 ^ e * α * t) + c) % M % 3 = (3 * (2 ^ e * α * t) + c) % 3 := by
        rw [hpow]; exact Nat.mod_mul_right_mod _ 3 (3 ^ m)
      rw [hmodM, Nat.mul_add_mod]
    rw [hval2_mod3]
    by_cases hc : c % 3 = 1
    · simp only [hc, ↓reduceIte]
      have hc_eq : c = 3 * (c / 3) + 1 := by omega
      have hdiv3 : (2 ^ e * α * (3 * t + 1) + 2 ^ rw * β) % M / 3 =
          ((2 ^ e * α) % 3 ^ m * t + c / 3) % 3 ^ m := by
        conv => lhs; rw [hval2_id, hc_eq]
        have hsum3 : 3 * (2 ^ e * α * t) + (3 * (c / 3) + 1) =
            3 * (2 ^ e * α * t + c / 3) + 1 := by omega
        rw [hsum3]
        -- `(3 * X + 1) % (3 * 3^m) = 3 * (X % 3^m) + 1`
        have hmod3M : (3 * (2 ^ e * α * t + c / 3) + 1) % (3 * 3 ^ m) =
            3 * ((2 ^ e * α * t + c / 3) % 3 ^ m) + 1 := by
          have hdm := Nat.div_add_mod (2 ^ e * α * t + c / 3) (3 ^ m)
          have hlt := Nat.mod_lt (2 ^ e * α * t + c / 3) (pow3_pos_te m)
          have hrewrite : 3 * (2 ^ e * α * t + c / 3) + 1 =
              (3 * 3 ^ m) * ((2 ^ e * α * t + c / 3) / 3 ^ m) +
              (3 * ((2 ^ e * α * t + c / 3) % 3 ^ m) + 1) := by
            conv => lhs; rw [← hdm]
            rw [Nat.mul_add, ← Nat.mul_assoc, Nat.add_assoc]
          rw [hrewrite, Nat.mul_add_mod]
          exact Nat.mod_eq_of_lt (by omega)
        rw [hpow, hmod3M]
        have hq : (3 * ((2 ^ e * α * t + c / 3) % 3 ^ m) + 1) / 3 =
            (2 ^ e * α * t + c / 3) % 3 ^ m := by omega
        rw [hq]
        rw [Nat.add_mod, Nat.mul_mod (2 ^ e * α)]
        conv => rhs; rw [Nat.add_mod, Nat.mul_mod ((2 ^ e * α) % 3 ^ m), Nat.mod_mod]
      rw [hdiv3]
      rw [Nat.mul_assoc (tiltStepNum a b L rv), ← Nat.mul_assoc (muTiltNum a b m t),
          Nat.mul_comm (muTiltNum a b m t) (tiltStepNum a b L rw),
          Nat.mul_assoc (tiltStepNum a b L rw), ← Nat.mul_assoc]
    · simp only [hc, ↓reduceIte, Nat.mul_zero]
  rw [sumRange_congr (fun t _ => hterm t)]
  dsimp only [c, e, L, M]
  by_cases hc : ((2 ^ (2 * 3 ^ m + rw - rv) * α + 2 ^ rw * β) % 3 ^ (m + 1)) % 3 = 1
  · simp only [hc, ↓reduceIte]
    rw [hpow', sumRange_mul_left]
    rw [Nat.mul_assoc 3 (3 ^ m), ← Nat.mul_assoc (3 ^ m),
        Nat.mul_comm (3 ^ m) (tiltStepNum a b (2 * 3 ^ m) rv * tiltStepNum a b (2 * 3 ^ m) rw),
        Nat.mul_assoc (tiltStepNum a b (2 * 3 ^ m) rv * tiltStepNum a b (2 * 3 ^ m) rw),
        ← Nat.mul_assoc 3, ← Nat.mul_assoc 3]
  · simp only [hc, ↓reduceIte, sumRange_zero_fn, Nat.mul_zero]

/-! ### Section 4: Inductive `K = 5` Spectral Contraction & Universal `L^2` Energy Bound -/


/-! ### Section 5: Exact Finite-Fiber Bound Connecting Collatz Orbits to `muTiltNum` -/

/-- Exact upper bound on the Syracuse path constant: `syracuseConst m n < 3^m * 2^(totalShift m n)`. -/
theorem syracuseConst_lt_pow {n : Nat} (m : Nat) (hodd : n % 2 = 1) :
    syracuseConst m n < 3 ^ m * 2 ^ totalShift m n := by
  induction m with
  | zero => simp [syracuseConst, totalShift]
  | succ m ih =>
    simp only [syracuseConst, totalShift]
    have hstep : stepV2 (iter S m n) ≥ 1 := stepV2_ge_one (iter_S_pos_odd m hodd).2
    have h2step : 2 ≤ 2 ^ stepV2 (iter S m n) := by
      have : 2 ^ 1 ≤ 2 ^ stepV2 (iter S m n) := Nat.pow_le_pow_right (by decide) hstep
      simpa using this
    rw [Nat.pow_succ 3 m, Nat.pow_add 2]
    have h1 : 3 * syracuseConst m n < 3 ^ m * 3 * 2 ^ totalShift m n := by
      have := Nat.mul_lt_mul_of_pos_left ih (by decide : 0 < 3)
      rw [← Nat.mul_assoc, Nat.mul_comm 3 (3 ^ m)] at this
      exact this
    have h2 : 2 ^ totalShift m n ≤ 3 ^ m * 3 * 2 ^ totalShift m n := by
      have h3pos : 1 ≤ 3 ^ m * 3 := Nat.mul_pos (pow3_pos_te m) (by decide)
      have := Nat.mul_le_mul_right (2 ^ totalShift m n) h3pos
      simpa using this
    have h3 : 2 * (3 ^ m * 3 * 2 ^ totalShift m n) ≤
        3 ^ m * 3 * (2 ^ totalShift m n * 2 ^ stepV2 (iter S m n)) := by
      rw [← Nat.mul_assoc (3 ^ m * 3), Nat.mul_comm 2]
      exact Nat.mul_le_mul_left _ h2step
    omega

/-- For odd `n ≤ X` hitting `y = iter S m n ≥ 2 * 3^m`, `2^(totalShift m n) * y ≤ 2 * 3^m * X`. -/
theorem syracuse_shift_upper_bound {n X m y : Nat}
    (hodd : n % 2 = 1) (hnX : n ≤ X) (hy_eq : iter S m n = y) (hy_ge : 2 * 3 ^ m ≤ y) :
    2 ^ totalShift m n * y ≤ 2 * 3 ^ m * X := by
  have horb := syracuse_orbit_eq m hodd
  rw [hy_eq] at horb
  have hC := syracuseConst_lt_pow m hodd
  have h3n : 3 ^ m * n ≤ 3 ^ m * X := Nat.mul_le_mul_left (3 ^ m) hnX
  have h2y : 2 ^ totalShift m n * y + 2 ^ totalShift m n * y ≤
      2 * (3 ^ m * X) + 2 * (3 ^ m * 2 ^ totalShift m n) := by omega
  have h2_3m : 2 * (3 ^ m * 2 ^ totalShift m n) ≤ 2 ^ totalShift m n * y := by
    have := Nat.mul_le_mul_left (2 ^ totalShift m n) hy_ge
    calc 2 * (3 ^ m * 2 ^ totalShift m n)
        = 2 ^ totalShift m n * (2 * 3 ^ m) := by
          rw [← Nat.mul_assoc, Nat.mul_comm (2 * 3 ^ m)]
      _ ≤ 2 ^ totalShift m n * y := this
  have heq : 2 * (3 ^ m * X) = 2 * 3 ^ m * X := (Nat.mul_assoc 2 (3 ^ m) X).symm
  omega

/-- Finite truncated tilted sum `finTiltSum a b m N s` over `m` steps with total shift `≤ N`. -/
def finTiltSum (a b : Nat) : Nat → Nat → Nat → Nat
  | 0, N, s => if s = 0 then b ^ N else 0
  | m + 1, N, s =>
    sumRange N (fun j =>
      let u := j + 1
      let val := (2 ^ u * s) % 3 ^ (m + 1)
      if val % 3 = 1 then
        a ^ u * finTiltSum a b m (N - u) (val / 3)
      else 0)

/-- Single-step finite geometric sum bound modulo `L` (zero infinite series!). -/
private theorem fin_geom_mod_bound (a b L N r : Nat) (hab : a ≤ b) (hL : L ≥ 1) (hr : r < L) :
    (b - a) * (b ^ L - a ^ L) *
      sumRange N (fun j => if (j + 1) % L = r then a ^ (j + 1) * b ^ (N - (j + 1)) else 0) ≤
    a * b ^ N * tiltStepNum a b L r := by
  let u0 := if r = 0 then L else r
  have hu0_pos : 1 ≤ u0 := by dsimp only [u0]; split <;> omega
  have hu0_le : u0 ≤ L := by dsimp only [u0]; split <;> omega
  have hu0_mod : u0 % L = r := by
    dsimp only [u0]
    split
    · next h => subst h; exact Nat.mod_self L
    · exact Nat.mod_eq_of_lt hr
  by_cases hNu0 : N < u0
  · have hzero : sumRange N (fun j => if (j + 1) % L = r then a ^ (j + 1) * b ^ (N - (j + 1)) else 0) = 0 := by
      rw [sumRange_congr (g := fun _ => 0) (fun j hj => by
        have hne : (j + 1) % L ≠ r := by
          dsimp only [u0] at hNu0
          split at hNu0
          · next hr0 =>
            subst hr0
            have hlt : j + 1 < L := by omega
            rw [Nat.mod_eq_of_lt hlt]; omega
          · have hlt : j + 1 < L := by omega
            rw [Nat.mod_eq_of_lt hlt]; omega
        simp [hne])]
      exact sumRange_zero_fn N
    rw [hzero, Nat.mul_zero]
    exact Nat.zero_le _
  · let J := (N - u0) / L + 1
    have hJpos : 1 ≤ J := Nat.le_add_left 1 _
    have hlast : u0 + (J - 1) * L ≤ N := by
      dsimp only [J]
      have hdm := Nat.mul_div_le (N - u0) L
      rw [Nat.mul_comm] at hdm
      have : (N - u0) / L + 1 - 1 = (N - u0) / L := by omega
      rw [this]; omega
    -- Express the sum over `j < N` with `(j + 1) % L = r` as `∑_{k < J} a^(u0 + k*L) * b^(N - u0 - k*L)`
    have hsum_eq : sumRange N (fun j => if (j + 1) % L = r then a ^ (j + 1) * b ^ (N - (j + 1)) else 0) =
        sumRange J (fun k => a ^ (u0 + k * L) * b ^ (N - (u0 + k * L))) := by
      have h1 : sumRange N (fun j => if (j + 1) % L = r then a ^ (j + 1) * b ^ (N - (j + 1)) else 0) =
          sumRange N (fun j => sumRange J (fun k =>
            if j + 1 = u0 + k * L then a ^ (u0 + k * L) * b ^ (N - (u0 + k * L)) else 0)) := by
        apply sumRange_congr
        intro j hj
        by_cases hmod : (j + 1) % L = r
        · simp only [hmod, ↓reduceIte]
          have hge_u0 : u0 ≤ j + 1 := by
            dsimp only [u0]
            by_cases hr0 : r = 0
            · simp only [hr0, ↓reduceIte]
              subst hr0
              have hdm := Nat.div_add_mod (j + 1) L
              have hqpos : 1 ≤ (j + 1) / L := by
                by_cases hq0 : (j + 1) / L = 0
                · rw [hq0, Nat.mul_zero, Nat.zero_add, hmod] at hdm; omega
                · exact Nat.pos_of_ne_zero hq0
              have hmul := Nat.mul_le_mul_left L hqpos
              rw [Nat.mul_one] at hmul
              omega
            · simp only [hr0, ↓reduceIte]
              have hdm := Nat.div_add_mod (j + 1) L
              omega
          let k0 := (j + 1 - u0) / L
          have hk0_eq : j + 1 = u0 + k0 * L := by
            have hdiv : (j + 1 - u0) % L = 0 := by
              have hdm1 := Nat.div_add_mod (j + 1) L
              by_cases hr0 : r = 0
              · have hu0_eq : u0 = L := by dsimp only [u0]; simp [hr0]
                rw [hu0_eq] at hge_u0 ⊢
                rw [hr0] at hmod
                have h1' : j + 1 = L * ((j + 1) / L) := by omega
                have h2' : j + 1 - L = L * ((j + 1) / L - 1) := by
                  rw [Nat.mul_sub_left_distrib, Nat.mul_one, ← h1']
                rw [h2', Nat.mul_mod_right]
              · have hu0_eq : u0 = r := by dsimp only [u0]; simp [hr0]
                rw [hu0_eq]
                have h1' : j + 1 - r = L * ((j + 1) / L) := by omega
                rw [h1', Nat.mul_mod_right]
            have hdm := Nat.div_add_mod (j + 1 - u0) L
            dsimp only [k0]; rw [Nat.mul_comm] at hdm; omega
          have hk0_lt : k0 < J := by
            dsimp only [k0, J]
            have hle : (j + 1 - u0) / L ≤ (N - u0) / L := Nat.div_le_div_right (by omega)
            omega
          have hsub : sumRange J (fun k =>
              if j + 1 = u0 + k * L then a ^ (u0 + k * L) * b ^ (N - (u0 + k * L)) else 0) =
              sumRange J (fun k =>
              if k = k0 then a ^ (j + 1) * b ^ (N - (j + 1)) else 0) := by
            apply sumRange_congr
            intro k _
            have hiff : j + 1 = u0 + k * L ↔ k = k0 := by
              constructor
              · intro he
                have hmul : k * L = k0 * L := by omega
                exact Nat.eq_of_mul_eq_mul_right hL hmul
              · intro he; subst he; exact hk0_eq
            by_cases hk : k = k0
            · have he : j + 1 = u0 + k * L := hiff.mpr hk
              simp only [hk, he, ↓reduceIte]
            · have he : j + 1 ≠ u0 + k * L := fun hc => hk (hiff.mp hc)
              simp only [hk, he, ↓reduceIte]
          rw [hsub, sumRange_ite_eq J k0 _ hk0_lt]
        · simp only [hmod, ↓reduceIte]
          symm
          rw [sumRange_congr (g := fun _ => 0) (fun k _ => by
            have hne : j + 1 ≠ u0 + k * L := by
              intro he
              have hm : (j + 1) % L = r := by
                rw [he, Nat.add_comm, Nat.mul_add_mod_self_right, hu0_mod]
              exact hmod hm
            simp [hne])]
          exact sumRange_zero_fn J
      rw [h1, sumRange_swap]
      apply sumRange_congr
      intro k hk
      have hpos : 1 ≤ u0 + k * L := by omega
      have hltN : u0 + k * L - 1 < N := by
        have hle : k ≤ J - 1 := by omega
        have hkm : k * L ≤ (J - 1) * L := Nat.mul_le_mul_right L hle
        omega
      have hsub : sumRange N (fun j =>
          if j + 1 = u0 + k * L then a ^ (u0 + k * L) * b ^ (N - (u0 + k * L)) else 0) =
          sumRange N (fun j =>
          if j = u0 + k * L - 1 then a ^ (u0 + k * L) * b ^ (N - (u0 + k * L)) else 0) := by
        apply sumRange_congr
        intro j _
        by_cases hj : j = u0 + k * L - 1
        · have he : j + 1 = u0 + k * L := by omega
          rw [he, hj]; simp only [↓reduceIte]
        · have he : j + 1 ≠ u0 + k * L := by omega
          simp only [he, hj, ↓reduceIte]
      rw [hsub, sumRange_ite_eq N (u0 + k * L - 1) _ hltN]
    rw [hsum_eq]
    -- Factor out `a^u0 * b^(N - u0 - (J - 1) * L)` and apply `geomSeries_mul_sub`
    let rem := N - (u0 + (J - 1) * L)
    have hfac : sumRange J (fun k => a ^ (u0 + k * L) * b ^ (N - (u0 + k * L))) =
        a ^ u0 * b ^ rem * sumRange J (fun k => (a ^ L) ^ k * (b ^ L) ^ (J - 1 - k)) := by
      rw [← sumRange_mul_left]
      apply sumRange_congr
      intro k hk
      rw [← Nat.pow_mul, ← Nat.pow_mul]
      have h1 : u0 + k * L = u0 + L * k := by rw [Nat.mul_comm k L]
      have h2 : N - (u0 + k * L) = rem + L * (J - 1 - k) := by
        dsimp only [rem]
        have hle : k ≤ J - 1 := by omega
        have hmul : L * (J - 1 - k) = (J - 1) * L - k * L := by
          rw [Nat.mul_comm, Nat.sub_mul]
        have hkm : k * L ≤ (J - 1) * L := Nat.mul_le_mul_right L hle
        omega
      rw [h2, h1, Nat.pow_add, Nat.pow_add]
      rw [Nat.mul_assoc (a ^ u0), ← Nat.mul_assoc (a ^ (L * k)),
          Nat.mul_comm (a ^ (L * k)) (b ^ rem), Nat.mul_assoc (b ^ rem), ← Nat.mul_assoc]
    rw [hfac]
    have hgeom := geomSeries_mul_sub (a ^ L) (b ^ L) J (Nat.pow_le_pow_left hab L)
    have hpow_b : (b ^ L) ^ J = b ^ (L * J) := (Nat.pow_mul b L J).symm
    have hpow_le : b ^ (L * J) - (a ^ L) ^ J ≤ b ^ (L * J) := Nat.sub_le _ _
    have hrem_add : rem + L * J = N + (L - u0) := by
      dsimp only [rem]
      have hJeq : L * J = (J - 1) * L + L := by
        rw [Nat.mul_comm L J]
        have : J = (J - 1) + 1 := by omega
        conv => lhs; rw [this, Nat.succ_mul]
      omega
    have hatilt : (b - a) * a ^ u0 * b ^ (L - u0) = a * tiltStepNum a b L r := by
      dsimp only [u0]
      unfold tiltStepNum
      by_cases hr0 : r = 0
      · simp only [hr0, ↓reduceIte, Nat.sub_self, Nat.pow_zero, Nat.mul_one]
        have hL1 : L = (L - 1) + 1 := by omega
        have hp : a ^ L = a ^ (L - 1) * a := by
          conv => lhs; rw [hL1]
          exact Nat.pow_succ a (L - 1)
        rw [hp, Nat.mul_comm (a ^ (L - 1)) a, ← Nat.mul_assoc,
            Nat.mul_comm (b - a) a, Nat.mul_assoc]
      · simp only [hr0, ↓reduceIte]
        have hr1 : r = (r - 1) + 1 := by omega
        have hp : a ^ r = a ^ (r - 1) * a := by
          conv => lhs; rw [hr1]
          exact Nat.pow_succ a (r - 1)
        rw [hp, Nat.mul_comm (a ^ (r - 1)) a, ← Nat.mul_assoc (b - a) a,
            Nat.mul_comm (b - a) a, Nat.mul_assoc a, Nat.mul_assoc a]
    calc (b - a) * (b ^ L - a ^ L) * (a ^ u0 * b ^ rem * sumRange J (fun k => (a ^ L) ^ k * (b ^ L) ^ (J - 1 - k)))
        = (b - a) * (a ^ u0 * b ^ rem) * ((b ^ L - a ^ L) * sumRange J (fun k => (a ^ L) ^ k * (b ^ L) ^ (J - 1 - k))) := by
          rw [Nat.mul_assoc (b - a), ← Nat.mul_assoc (b ^ L - a ^ L),
              Nat.mul_comm (b ^ L - a ^ L) (a ^ u0 * b ^ rem),
              Nat.mul_assoc (a ^ u0 * b ^ rem), ← Nat.mul_assoc (b - a)]
      _ = (b - a) * (a ^ u0 * b ^ rem) * (b ^ (L * J) - (a ^ L) ^ J) := by rw [hgeom, hpow_b]
      _ ≤ (b - a) * (a ^ u0 * b ^ rem) * b ^ (L * J) := Nat.mul_le_mul_left _ hpow_le
      _ = b ^ N * ((b - a) * a ^ u0 * b ^ (L - u0)) := by
          rw [Nat.mul_assoc (b - a) (a ^ u0 * b ^ rem), Nat.mul_assoc (a ^ u0),
              ← Nat.pow_add, hrem_add, Nat.pow_add]
          calc (b - a) * (a ^ u0 * (b ^ N * b ^ (L - u0)))
              = (b - a) * (b ^ N * (a ^ u0 * b ^ (L - u0))) := by
                congr 1; rw [← Nat.mul_assoc, Nat.mul_comm (a ^ u0) (b ^ N), Nat.mul_assoc]
            _ = b ^ N * ((b - a) * a ^ u0 * b ^ (L - u0)) := by
                rw [← Nat.mul_assoc, Nat.mul_comm (b - a) (b ^ N), Nat.mul_assoc, Nat.mul_assoc]
      _ = b ^ N * (a * tiltStepNum a b L r) := by rw [hatilt]
      _ = a * b ^ N * tiltStepNum a b L r := by
          rw [← Nat.mul_assoc, Nat.mul_comm (b ^ N) a]

/-- Exact finite-to-folded comparison: `(b-a)^m * tiltDenom m * finTiltSum m N s ≤ a^m * b^N * muTiltNum m s`. -/
theorem finTiltSum_le_muTiltNum (a b m : Nat) (hab : a ≤ b) :
    ∀ N s, (b - a) ^ m * tiltDenom a b m * finTiltSum a b m N s ≤
      a ^ m * b ^ N * muTiltNum a b m s := by
  induction m with
  | zero =>
    intro N s
    simp only [Nat.pow_zero, Nat.one_mul, tiltDenom, finTiltSum, muTiltNum]
    by_cases hs : s = 0 <;> simp [hs]
  | succ m ih =>
    intro N s
    let L := 2 * 3 ^ m
    have hL : L ≥ 1 := by dsimp only [L]; have := pow3_pos_te m; omega
    simp only [finTiltSum, tiltDenom, muTiltNum]
    -- Apply `ih` inside every term `j < N` (`u = j + 1`)
    have hstep1 : (b - a) ^ m * tiltDenom a b m *
        sumRange N (fun j =>
          let u := j + 1
          let val := (2 ^ u * s) % 3 ^ (m + 1)
          if val % 3 = 1 then a ^ u * finTiltSum a b m (N - u) (val / 3) else 0) ≤
        a ^ m * sumRange N (fun j =>
          let u := j + 1
          let val := (2 ^ u * s) % 3 ^ (m + 1)
          if val % 3 = 1 then
            (a ^ u * b ^ (N - u)) * muTiltNum a b m (val / 3)
          else 0) := by
      rw [← sumRange_mul_left, ← sumRange_mul_left]
      apply sumRange_le_sumRange
      intro j _
      by_cases hval : ((2 ^ (j + 1) * s) % 3 ^ (m + 1)) % 3 = 1
      · simp only [hval, ↓reduceIte]
        have hih := ih (N - (j + 1)) ((2 ^ (j + 1) * s) % 3 ^ (m + 1) / 3)
        calc (b - a) ^ m * tiltDenom a b m * (a ^ (j + 1) * finTiltSum a b m (N - (j + 1)) _)
            = a ^ (j + 1) * ((b - a) ^ m * tiltDenom a b m * finTiltSum a b m (N - (j + 1)) _) := by
              rw [← Nat.mul_assoc, Nat.mul_comm _ (a ^ (j + 1)), Nat.mul_assoc]
          _ ≤ a ^ (j + 1) * (a ^ m * b ^ (N - (j + 1)) * muTiltNum a b m _) :=
              Nat.mul_le_mul_left _ hih
          _ = a ^ m * (a ^ (j + 1) * b ^ (N - (j + 1)) * muTiltNum a b m _) := by
              rw [← Nat.mul_assoc (a ^ (j + 1)), ← Nat.mul_assoc (a ^ (j + 1)),
                  Nat.mul_comm (a ^ (j + 1)) (a ^ m), Nat.mul_assoc (a ^ m), Nat.mul_assoc (a ^ m)]
      · simp [hval]
    -- Group `j < N` by `r = (j + 1) % L`
    have hgroup : sumRange N (fun j =>
        let u := j + 1
        let val := (2 ^ u * s) % 3 ^ (m + 1)
        if val % 3 = 1 then (a ^ u * b ^ (N - u)) * muTiltNum a b m (val / 3) else 0) =
        sumRange L (fun r =>
          let val := (2 ^ r * s) % 3 ^ (m + 1)
          if val % 3 = 1 then
            sumRange N (fun j => if (j + 1) % L = r then a ^ (j + 1) * b ^ (N - (j + 1)) else 0) *
              muTiltNum a b m (val / 3)
          else 0) := by
      have h1 : sumRange N (fun j =>
          let u := j + 1
          let val := (2 ^ u * s) % 3 ^ (m + 1)
          if val % 3 = 1 then (a ^ u * b ^ (N - u)) * muTiltNum a b m (val / 3) else 0) =
          sumRange N (fun j => sumRange L (fun r =>
            if (j + 1) % L = r then
              let val := (2 ^ r * s) % 3 ^ (m + 1)
              if val % 3 = 1 then (a ^ (j + 1) * b ^ (N - (j + 1))) * muTiltNum a b m (val / 3) else 0
            else 0)) := by
        apply sumRange_congr
        intro j _
        have hlt : (j + 1) % L < L := Nat.mod_lt _ hL
        have h2eq : (2 ^ (j + 1) * s) % 3 ^ (m + 1) = (2 ^ ((j + 1) % L) * s) % 3 ^ (m + 1) := by
          rw [Nat.mul_mod, two_pow_mod_periodic m (j + 1), ← Nat.mul_mod]
        have hsub : sumRange L (fun r =>
            if (j + 1) % L = r then
              let val := (2 ^ r * s) % 3 ^ (m + 1)
              if val % 3 = 1 then (a ^ (j + 1) * b ^ (N - (j + 1))) * muTiltNum a b m (val / 3) else 0
            else 0) =
            sumRange L (fun r =>
            if (j + 1) % L = r then
              let val := (2 ^ ((j + 1) % L) * s) % 3 ^ (m + 1)
              if val % 3 = 1 then (a ^ (j + 1) * b ^ (N - (j + 1))) * muTiltNum a b m (val / 3) else 0
            else 0) := by
          apply sumRange_congr
          intro r _
          by_cases hr : (j + 1) % L = r
          · rw [hr]
          · simp only [hr, ↓reduceIte]
        rw [hsub, sumRange_ite_eq_symm L ((j + 1) % L) _ hlt]
        dsimp only []
        rw [h2eq]
      rw [h1, sumRange_swap]
      apply sumRange_congr
      intro r _
      by_cases hval : ((2 ^ r * s) % 3 ^ (m + 1)) % 3 = 1
      · simp only [hval, ↓reduceIte]
        rw [← sumRange_mul_right_te]
        apply sumRange_congr
        intro j _
        by_cases hr : (j + 1) % L = r <;> simp [hr]
      · simp only [hval, ↓reduceIte]
        rw [sumRange_congr (g := fun _ => 0) (fun j _ => by
          by_cases hr : (j + 1) % L = r <;> simp [hr])]
        exact sumRange_zero_fn N
    -- Multiply by `(b - a) * (b^L - a^L)` and apply `fin_geom_mod_bound`!
    have hstep2 : (b - a) * (b ^ L - a ^ L) *
        sumRange L (fun r =>
          let val := (2 ^ r * s) % 3 ^ (m + 1)
          if val % 3 = 1 then
            sumRange N (fun j => if (j + 1) % L = r then a ^ (j + 1) * b ^ (N - (j + 1)) else 0) *
              muTiltNum a b m (val / 3)
          else 0) ≤
        a * b ^ N * sumRange L (fun r =>
          let val := (2 ^ r * s) % 3 ^ (m + 1)
          if val % 3 = 1 then tiltStepNum a b L r * muTiltNum a b m (val / 3) else 0) := by
      rw [← sumRange_mul_left, ← sumRange_mul_left]
      apply sumRange_le_sumRange
      intro r hr
      by_cases hval : ((2 ^ r * s) % 3 ^ (m + 1)) % 3 = 1
      · simp only [hval, ↓reduceIte]
        have hfg := fin_geom_mod_bound a b L N r hab hL hr
        calc (b - a) * (b ^ L - a ^ L) * (sumRange N _ * muTiltNum a b m _)
            = ((b - a) * (b ^ L - a ^ L) * sumRange N _) * muTiltNum a b m _ := (Nat.mul_assoc _ _ _).symm
          _ ≤ (a * b ^ N * tiltStepNum a b L r) * muTiltNum a b m _ := Nat.mul_le_mul_right _ hfg
          _ = a * b ^ N * (tiltStepNum a b L r * muTiltNum a b m _) := Nat.mul_assoc _ _ _
      · simp [hval]
    have hpow_ba : (b - a) ^ (m + 1) * (tiltDenom a b m * (b ^ L - a ^ L)) =
        (b - a) * (b ^ L - a ^ L) * ((b - a) ^ m * tiltDenom a b m) := by
      rw [Nat.pow_succ (b - a) m]
      calc (b - a) ^ m * (b - a) * (tiltDenom a b m * (b ^ L - a ^ L))
          = (b - a) * (b - a) ^ m * (tiltDenom a b m * (b ^ L - a ^ L)) := by rw [Nat.mul_comm ((b - a) ^ m)]
        _ = (b - a) * ((b - a) ^ m * tiltDenom a b m * (b ^ L - a ^ L)) := by
            rw [Nat.mul_assoc (b - a), ← Nat.mul_assoc ((b - a) ^ m)]
        _ = (b - a) * ((b ^ L - a ^ L) * ((b - a) ^ m * tiltDenom a b m)) := by
            rw [Nat.mul_comm _ (b ^ L - a ^ L)]
        _ = (b - a) * (b ^ L - a ^ L) * ((b - a) ^ m * tiltDenom a b m) := (Nat.mul_assoc _ _ _).symm
    change (b - a) ^ (m + 1) * (tiltDenom a b m * (b ^ L - a ^ L)) * _ ≤ _
    rw [hpow_ba, Nat.mul_assoc]
    calc (b - a) * (b ^ L - a ^ L) * ((b - a) ^ m * tiltDenom a b m * _)
        ≤ (b - a) * (b ^ L - a ^ L) * (a ^ m * sumRange N _) := Nat.mul_le_mul_left _ hstep1
      _ = a ^ m * ((b - a) * (b ^ L - a ^ L) * sumRange N _) := by
          rw [← Nat.mul_assoc, Nat.mul_comm _ (a ^ m), Nat.mul_assoc]
      _ = a ^ m * ((b - a) * (b ^ L - a ^ L) * sumRange L _) := by rw [hgroup]
      _ ≤ a ^ m * (a * b ^ N * sumRange L _) := Nat.mul_le_mul_left _ hstep2
      _ = a ^ (m + 1) * b ^ N * sumRange L _ := by
          rw [Nat.pow_succ a m, ← Nat.mul_assoc (a ^ m), ← Nat.mul_assoc (a ^ m)]

/-- Weighted count of odd `1 ≤ n ≤ X` hitting `iter S m n = y` with `totalShift m n ≤ N`. -/
private def fiberTiltWeight (a b m N y X : Nat) : Nat :=
  sumRange (X + 1) (fun n =>
    if 1 ≤ n ∧ n % 2 = 1 ∧ iter S m n = y ∧ totalShift m n ≤ N then
      a ^ totalShift m n * b ^ (N - totalShift m n)
    else 0)

/-- Direct induction on `m` bounding `fiberTiltWeight` by `finTiltSum` (zero list machinery!). -/
private theorem fiberTiltWeight_le_finTiltSum (a b m : Nat) :
    ∀ N y X, fiberTiltWeight a b m N y X ≤ finTiltSum a b m N (y % 3 ^ m) := by
  induction m with
  | zero =>
    intro N y X
    unfold fiberTiltWeight finTiltSum
    have hm1 : y % 3 ^ 0 = 0 := Nat.mod_one y
    simp only [hm1, ↓reduceIte, iter, totalShift, Nat.pow_zero, Nat.one_mul, Nat.sub_zero]
    by_cases hyX : y < X + 1
    · have hle : sumRange (X + 1) (fun n => if 1 ≤ n ∧ n % 2 = 1 ∧ n = y ∧ 0 ≤ N then b ^ N else 0) ≤
          sumRange (X + 1) (fun n => if n = y then b ^ N else 0) := by
        apply sumRange_le_sumRange
        intro n _
        by_cases h : n = y
        · subst h
          by_cases h2 : 1 ≤ n ∧ n % 2 = 1 <;> simp [h2]
        · simp [h]
      exact Nat.le_trans hle (Nat.le_of_eq (sumRange_ite_eq (X + 1) y (b ^ N) hyX))
    · have hzero : sumRange (X + 1) (fun n => if 1 ≤ n ∧ n % 2 = 1 ∧ n = y ∧ 0 ≤ N then b ^ N else 0) = 0 := by
        rw [sumRange_congr (g := fun _ => 0) (fun n hn => by
          have hnot : ¬ (1 ≤ n ∧ n % 2 = 1 ∧ n = y ∧ 0 ≤ N) := fun hc => by omega
          simp only [hnot, ↓reduceIte])]
        exact sumRange_zero_fn (X + 1)
      rw [hzero]; exact Nat.zero_le _
  | succ m ih =>
    intro N y X
    unfold fiberTiltWeight finTiltSum
    -- Partition `n ≤ X` by `u = stepV2 (iter S m n) ∈ {1, ..., N}`!
    have hpart : sumRange (X + 1) (fun n =>
        if 1 ≤ n ∧ n % 2 = 1 ∧ iter S (m + 1) n = y ∧ totalShift (m + 1) n ≤ N then
          a ^ totalShift (m + 1) n * b ^ (N - totalShift (m + 1) n)
        else 0) ≤
        sumRange (X + 1) (fun n => sumRange N (fun j =>
          let u := j + 1
          let val := (2 ^ u * (y % 3 ^ (m + 1))) % 3 ^ (m + 1)
          if val % 3 = 1 then
            let z := (2 ^ u * y - 1) / 3
            if 1 ≤ n ∧ n % 2 = 1 ∧ iter S m n = z ∧ totalShift m n ≤ N - u then
              a ^ u * (a ^ totalShift m n * b ^ ((N - u) - totalShift m n))
            else 0
          else 0)) := by
      apply sumRange_le_sumRange
      intro n _
      by_cases hcond : 1 ≤ n ∧ n % 2 = 1 ∧ iter S (m + 1) n = y ∧ totalShift (m + 1) n ≤ N
      · simp [hcond]
        obtain ⟨hn1, hodd, hy_eq, hsh_le⟩ := hcond
        let z0 := iter S m n
        let u0 := stepV2 z0
        have hz0_odd : z0 % 2 = 1 := (iter_S_pos_odd m hodd).2
        have hu0_pos : 1 ≤ u0 := stepV2_ge_one hz0_odd
        have hSspec : 2 ^ u0 * S z0 = 3 * z0 + 1 := (S_spec hz0_odd).1
        have hSz0 : S z0 = y := by rw [← iter_succ_right S m n]; exact hy_eq
        rw [hSz0] at hSspec
        -- `2^u0 * y = 3 * z0 + 1`!
        have hsh_eq : totalShift (m + 1) n = totalShift m n + u0 := rfl
        have hu0_leN : u0 ≤ N := by omega
        have hj0_lt : u0 - 1 < N := by omega
        have hj0_eq : (u0 - 1) + 1 = u0 := by omega
        have hval_mod3 : (2 ^ u0 * y) % 3 ^ (m + 1) % 3 = 1 := by
          rw [hSspec]
          have h3pow : 3 ^ (m + 1) = 3 * 3 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
          rw [h3pow, Nat.mod_mul_right_mod]
          omega
        have hz0_eq : (2 ^ u0 * y - 1) / 3 = z0 := by rw [hSspec]; omega
        have hsh_rem : totalShift m n ≤ N - u0 := by omega
        have hwt_eq : a ^ totalShift (m + 1) n * b ^ (N - totalShift (m + 1) n) =
            a ^ u0 * (a ^ totalShift m n * b ^ ((N - u0) - totalShift m n)) := by
          rw [hsh_eq, Nat.pow_add, Nat.sub_add_eq,
              Nat.mul_comm (a ^ totalShift m n) (a ^ u0), Nat.mul_assoc, Nat.sub_right_comm]
        have hsingle : a ^ totalShift (m + 1) n * b ^ (N - totalShift (m + 1) n) =
            sumRange N (fun j => if j = u0 - 1 then
              a ^ totalShift (m + 1) n * b ^ (N - totalShift (m + 1) n) else 0) :=
          (sumRange_ite_eq N (u0 - 1) _ hj0_lt).symm
        rw [hsingle]
        apply sumRange_le_sumRange
        intro j _
        by_cases hj : j = u0 - 1
        · subst hj
          rw [hj0_eq, hval_mod3, hz0_eq]
          simp only [↓reduceIte]
          have hc' : iter S m n = z0 ∧ totalShift m n ≤ N - u0 := ⟨rfl, hsh_rem⟩
          simp only [hc'.1, hc'.2, and_self, ↓reduceIte]
          exact Nat.le_of_eq hwt_eq
        · simp only [hj, ↓reduceIte]; exact Nat.zero_le _
      · simp only [hcond, ↓reduceIte]; exact Nat.zero_le _
    refine Nat.le_trans hpart ?_
    rw [sumRange_swap]
    apply sumRange_le_sumRange
    intro j _
    let u := j + 1
    let val := (2 ^ u * (y % 3 ^ (m + 1))) % 3 ^ (m + 1)
    dsimp only []
    by_cases hval : ((2 ^ (j + 1) * (y % 3 ^ (m + 1))) % 3 ^ (m + 1)) % 3 = 1
    · simp only [hval, ↓reduceIte]
      have hpull : sumRange (X + 1) (fun i =>
          if 1 ≤ i ∧ i % 2 = 1 ∧ iter S m i = (2 ^ (j + 1) * y - 1) / 3 ∧ totalShift m i ≤ N - (j + 1) then
            a ^ (j + 1) * (a ^ totalShift m i * b ^ (N - (j + 1) - totalShift m i))
          else 0) =
          a ^ (j + 1) * fiberTiltWeight a b m (N - (j + 1)) ((2 ^ (j + 1) * y - 1) / 3) X := by
        unfold fiberTiltWeight
        rw [← sumRange_mul_left]
        apply sumRange_congr
        intro i _
        by_cases hc : 1 ≤ i ∧ i % 2 = 1 ∧ iter S m i = (2 ^ (j + 1) * y - 1) / 3 ∧ totalShift m i ≤ N - (j + 1)
        · simp [hc]
        · simp [hc]
      rw [hpull]
      apply Nat.mul_le_mul_left
      let z := (2 ^ u * y - 1) / 3
      have hz_mod : z % 3 ^ m = val / 3 := by
        have h1 : val = (2 ^ u * y) % 3 ^ (m + 1) := by
          dsimp only [val]; rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        have hval_u : val % 3 = 1 := hval
        have h2 : (2 ^ u * y) % 3 = 1 := by
          have h3pow : 3 ^ (m + 1) = 3 * 3 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
          have hm : (2 ^ u * y) % (3 * 3 ^ m) % 3 = (2 ^ u * y) % 3 := Nat.mod_mul_right_mod _ 3 (3 ^ m)
          rw [← h3pow, ← h1, hval_u] at hm
          exact hm.symm
        have h3z : 2 ^ u * y = 3 * z + 1 := by dsimp only [z]; omega
        have h3pow : 3 ^ (m + 1) = 3 * 3 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [h1, h3z, h3pow]
        have hmod3M : (3 * z + 1) % (3 * 3 ^ m) = 3 * (z % 3 ^ m) + 1 := by
          have hdm := Nat.div_add_mod z (3 ^ m)
          have hlt := Nat.mod_lt z (pow3_pos_te m)
          have hrw : 3 * z + 1 = (3 * 3 ^ m) * (z / 3 ^ m) + (3 * (z % 3 ^ m) + 1) := by
            conv => lhs; rw [← hdm]
            rw [Nat.mul_add, ← Nat.mul_assoc, Nat.add_assoc]
          rw [hrw, Nat.mul_add_mod]
          exact Nat.mod_eq_of_lt (by omega)
        rw [hmod3M]; omega
      dsimp only [u, val] at hz_mod
      rw [← hz_mod]
      exact ih (N - (j + 1)) z X
    · simp only [hval, ↓reduceIte, sumRange_zero_fn]; exact Nat.le_refl 0

/-- Convert `countPred P X` to `sumRange (X + 1) (fun n => if 1 ≤ n ∧ P n then 1 else 0)`. -/
private theorem countPred_eq_sumRange_succ (P : Nat → Prop) [DecidablePred P] (X : Nat) :
    countPred P X = sumRange (X + 1) (fun n => if 1 ≤ n ∧ P n then 1 else 0) := by
  induction X with
  | zero => simp [countPred, sumRange]
  | succ X ih =>
    simp only [countPred, sumRange, ih]
    by_cases h : P (X + 1)
    · have h1 : 1 ≤ X + 1 ∧ P (X + 1) := ⟨by omega, h⟩
      simp [h, h1]
    · simp [h]

/--
**Exact Finite-Fiber Syracuse Energy Inequality (`syracuse_fiber_tilt_bound`)**:
For every `X, m, K1, y : Nat` with `2 * 3^m ≤ y`, the number of odd `1 ≤ n ≤ X` with
`totalShift m n ≥ K1` and `iter S m n = y` satisfies:
`6 ^ m * tiltDenom 7 13 m * y * 14 ^ K1 * countPred (fun n => n % 2 = 1 ∧ K1 ≤ totalShift m n ∧ iter S m n = y) X ≤
 2 * 3 ^ m * X * 13 ^ K1 * 7 ^ m * muTiltNum 7 13 m (y % 3 ^ m)`.
-/
theorem syracuse_fiber_tilt_bound (X m K1 y : Nat) (hy : 2 * 3 ^ m ≤ y) :
    6 ^ m * tiltDenom 7 13 m * y * 14 ^ K1 *
      countPred (fun n => n % 2 = 1 ∧ K1 ≤ totalShift m n ∧ iter S m n = y) X ≤
    2 * 3 ^ m * X * 13 ^ K1 * 7 ^ m * muTiltNum 7 13 m (y % 3 ^ m) := by
  let N := 2 * 3 ^ m * X
  -- First prove the fiber inequality multiplied by `13^N`
  have hfiber_N : y * 14 ^ K1 * 13 ^ N *
      countPred (fun n => n % 2 = 1 ∧ K1 ≤ totalShift m n ∧ iter S m n = y) X ≤
      2 * 3 ^ m * X * 13 ^ K1 * fiberTiltWeight 7 13 m N y X := by
    rw [countPred_eq_sumRange_succ, ← sumRange_mul_left]
    unfold fiberTiltWeight
    rw [← sumRange_mul_left]
    apply sumRange_le_sumRange
    intro n hn
    by_cases hcond : 1 ≤ n ∧ n % 2 = 1 ∧ K1 ≤ totalShift m n ∧ iter S m n = y
    · simp [hcond]
      obtain ⟨hn1, hodd, hK1, hy_eq⟩ := hcond
      have hnX : n ≤ X := by omega
      have hsh_ub := syracuse_shift_upper_bound hodd hnX hy_eq hy
      let A := totalShift m n
      have hA_leN : A ≤ N := by
        have hA_lt_pow : A < 2 ^ A := Nat.lt_two_pow_self
        have hy_pos : 1 ≤ y := by have := pow3_pos_te m; omega
        have h1 : 2 ^ A ≤ 2 ^ A * y := by
          have := Nat.mul_le_mul_left (2 ^ A) hy_pos; simpa using this
        dsimp only [N, A] at hsh_ub h1 hA_lt_pow ⊢; omega
      have hcond2 : 1 ≤ n ∧ n % 2 = 1 ∧ iter S m n = y ∧ totalShift m n ≤ N := ⟨hn1, hodd, hy_eq, hA_leN⟩
      simp [hcond2]
      -- From `K1 ≤ A`, `14^K1 * 13^A ≤ 13^K1 * 14^A = 13^K1 * 2^A * 7^A`
      have h14_13 : 14 ^ K1 * 13 ^ A ≤ 13 ^ K1 * (2 ^ A * 7 ^ A) := by
        have hpow14 : 2 ^ A * 7 ^ A = 14 ^ A := by rw [← Nat.mul_pow]
        rw [hpow14]
        have hAeq : A = K1 + (A - K1) := by omega
        rw [hAeq, Nat.pow_add 13, Nat.pow_add 14]
        have hle : 13 ^ (A - K1) ≤ 14 ^ (A - K1) := Nat.pow_le_pow_left (by decide) (A - K1)
        calc 14 ^ K1 * (13 ^ K1 * 13 ^ (A - K1))
            = (13 ^ K1 * 14 ^ K1) * 13 ^ (A - K1) := by
              rw [← Nat.mul_assoc, Nat.mul_comm (14 ^ K1) (13 ^ K1)]
          _ ≤ (13 ^ K1 * 14 ^ K1) * 14 ^ (A - K1) := Nat.mul_le_mul_left _ hle
          _ = 13 ^ K1 * (14 ^ K1 * 14 ^ (A - K1)) := Nat.mul_assoc _ _ _
      -- Multiply by `y * 13^(N - A)` and apply `2^A * y ≤ 2 * 3^m * X`!
      have hN_split : 13 ^ N = 13 ^ A * 13 ^ (N - A) := by
        have hNA : N = A + (N - A) := by omega
        conv => lhs; rw [hNA, Nat.pow_add]
      rw [hN_split]
      calc y * 14 ^ K1 * (13 ^ A * 13 ^ (N - A))
          = y * (14 ^ K1 * 13 ^ A) * 13 ^ (N - A) := by
            rw [Nat.mul_assoc y, ← Nat.mul_assoc (14 ^ K1), ← Nat.mul_assoc y]
        _ ≤ y * (13 ^ K1 * (2 ^ A * 7 ^ A)) * 13 ^ (N - A) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left y h14_13)
        _ = (2 ^ A * y) * (13 ^ K1 * (7 ^ A * 13 ^ (N - A))) :=
            mul_reassoc_fiber y (13 ^ K1) (2 ^ A) (7 ^ A) (13 ^ (N - A))
        _ ≤ (2 * 3 ^ m * X) * (13 ^ K1 * (7 ^ A * 13 ^ (N - A))) :=
            Nat.mul_le_mul_right _ hsh_ub
        _ = 2 * 3 ^ m * X * 13 ^ K1 * (7 ^ A * 13 ^ (N - A)) := (Nat.mul_assoc _ _ _).symm
    · simp only [hcond, ↓reduceIte, Nat.mul_zero]; exact Nat.zero_le _
  -- Combine `hfiber_N`, `fiberTiltWeight_le_finTiltSum`, and `finTiltSum_le_muTiltNum`, then cancel `13^N`!
  have hfin := finTiltSum_le_muTiltNum 7 13 m (by decide) N (y % 3 ^ m)
  have h6 : 13 - 7 = 6 := by decide
  rw [h6] at hfin
  have hwt := fiberTiltWeight_le_finTiltSum 7 13 m N y X
  have h13_pos : 0 < 13 ^ N := Nat.pow_pos (by decide)
  suffices hmul : 13 ^ N * (6 ^ m * tiltDenom 7 13 m * y * 14 ^ K1 *
      countPred (fun n => n % 2 = 1 ∧ K1 ≤ totalShift m n ∧ iter S m n = y) X) ≤
      13 ^ N * (2 * 3 ^ m * X * 13 ^ K1 * 7 ^ m * muTiltNum 7 13 m (y % 3 ^ m)) by
    exact Nat.le_of_mul_le_mul_left hmul h13_pos
  calc 13 ^ N * (6 ^ m * tiltDenom 7 13 m * y * 14 ^ K1 *
        countPred (fun n => n % 2 = 1 ∧ K1 ≤ totalShift m n ∧ iter S m n = y) X)
      = (6 ^ m * tiltDenom 7 13 m) * (y * 14 ^ K1 * 13 ^ N *
        countPred (fun n => n % 2 = 1 ∧ K1 ≤ totalShift m n ∧ iter S m n = y) X) := by
          rw [Nat.mul_assoc (6 ^ m * tiltDenom 7 13 m) y,
              Nat.mul_assoc (6 ^ m * tiltDenom 7 13 m) (y * 14 ^ K1),
              ← Nat.mul_assoc (13 ^ N), Nat.mul_comm (13 ^ N) (6 ^ m * tiltDenom 7 13 m),
              Nat.mul_assoc (6 ^ m * tiltDenom 7 13 m),
              ← Nat.mul_assoc (13 ^ N), Nat.mul_comm (13 ^ N) (y * 14 ^ K1)]
    _ ≤ (6 ^ m * tiltDenom 7 13 m) * (2 * 3 ^ m * X * 13 ^ K1 * fiberTiltWeight 7 13 m N y X) :=
          Nat.mul_le_mul_left _ hfiber_N
    _ = (2 * 3 ^ m * X * 13 ^ K1) * (6 ^ m * tiltDenom 7 13 m * fiberTiltWeight 7 13 m N y X) := by
          rw [← Nat.mul_assoc, Nat.mul_comm (6 ^ m * tiltDenom 7 13 m) (2 * 3 ^ m * X * 13 ^ K1),
              Nat.mul_assoc]
    _ ≤ (2 * 3 ^ m * X * 13 ^ K1) * (6 ^ m * tiltDenom 7 13 m * finTiltSum 7 13 m N (y % 3 ^ m)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hwt)
    _ ≤ (2 * 3 ^ m * X * 13 ^ K1) * (7 ^ m * 13 ^ N * muTiltNum 7 13 m (y % 3 ^ m)) :=
          Nat.mul_le_mul_left _ hfin
    _ = 13 ^ N * (2 * 3 ^ m * X * 13 ^ K1 * 7 ^ m * muTiltNum 7 13 m (y % 3 ^ m)) := by
          rw [Nat.mul_comm (7 ^ m) (13 ^ N), Nat.mul_assoc (13 ^ N),
              ← Nat.mul_assoc (2 * 3 ^ m * X * 13 ^ K1),
              Nat.mul_comm (2 * 3 ^ m * X * 13 ^ K1) (13 ^ N),
              Nat.mul_assoc (13 ^ N), ← Nat.mul_assoc (2 * 3 ^ m * X * 13 ^ K1)]

end CollatzMoonshot
