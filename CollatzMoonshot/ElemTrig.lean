import CollatzMoonshot.ElemLog
import CollatzMoonshot.ElemReal

/-!
# CollatzMoonshot.ElemTrig

Self-contained, zero-Mathlib, zero-custom-axiom complex arithmetic (`EComplex`),
trigonometric functions (`ecos`, `esin`, `cexpI`), the circle constant `epi` (`π`),
additive characters `eChar M k = exp(2πi k / M)` on `ℤ/Mℤ`, discrete Fourier transform
`dft`, character orthogonality, exact finite Parseval identity, and exact quadratic
lower bound `1 - ecos (2π r / L) ≥ 2 / L²` for `1 ≤ r < L`.

All proofs use only pure core Lean 4 (`EReal` and `ElemLog`).
-/

namespace CollatzMoonshot
namespace ElemTrig

open EReal

/-! ### Part 0: Tiny Local `EReal` / `Nat` Helpers -/

private theorem ereal_mul_ne_zero {a b : EReal} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h
  have h1 := mul_inv_cancel ha
  have h2 := mul_inv_cancel hb
  have : (a * b) * (inv a * inv b) = 1 := by grind
  rw [h, EReal.zero_mul] at this
  exact zero_ne_one this

private theorem ereal_inv_one : inv (1 : EReal) = 1 := by
  have h := mul_inv_cancel (x := (1 : EReal)) (by grind)
  grind

private theorem ereal_abs_div {a b : EReal} (hb : 0 < b) : (a / b).abs = a.abs / b := by
  rw [div_eq_mul_inv, div_eq_mul_inv, abs_mul, abs_of_nonneg (le_of_lt (inv_pos hb))]

private theorem ereal_abs_pow (x : EReal) (k : Nat) : (x ^ k).abs = x.abs ^ k := by
  induction k with
  | zero => exact abs_of_nonneg (by grind : (0 : EReal) ≤ 1)
  | succ k ih =>
    change (x ^ k * x).abs = x.abs ^ k * x.abs
    rw [abs_mul, ih]

theorem sumRangeR_ite_eq (n a : Nat) (f : Nat → EReal) (ha : a < n) :
    sumRangeR n (fun k => if k = a then f k else 0) = f a := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sumRangeR_succ]
    by_cases hna : n = a
    · subst hna
      have h0 : sumRangeR n (fun k => if k = n then f k else 0) = sumRangeR n (fun _ => 0) :=
        sumRangeR_congr fun k hk => by
          have hne : k ≠ n := by omega
          simp only [hne, ↓reduceIte]
      rw [h0, sumRangeR_zero_fn, EReal.zero_add]; simp only [↓reduceIte]
    · have ha' : a < n := by omega
      rw [ih ha']; simp only [hna, ↓reduceIte, EReal.add_zero]

theorem sumRangeR_bij (n : Nat) (g ginv : Nat → Nat) (f : Nat → EReal)
    (hg : ∀ k, k < n → g k < n) (hginv : ∀ k, k < n → ginv k < n)
    (hleft : ∀ k, k < n → ginv (g k) = k) (hright : ∀ k, k < n → g (ginv k) = k) :
    sumRangeR n (fun k => f (g k)) = sumRangeR n f := by
  have h1 : sumRangeR n (fun k => f (g k)) =
      sumRangeR n (fun k => sumRangeR n (fun y => if y = g k then f y else 0)) :=
    sumRangeR_congr fun k hk => (sumRangeR_ite_eq n (g k) f (hg k hk)).symm
  rw [h1, sumRangeR_swap]
  apply sumRangeR_congr; intro y hy
  have hcongr : sumRangeR n (fun k => if y = g k then f y else 0) =
      sumRangeR n (fun k => if k = ginv y then f y else 0) := by
    apply sumRangeR_congr; intro k hk
    split
    · next hyeq =>
      have hkeq : k = ginv y := by rw [hyeq, hleft k hk]
      split
      · rfl
      · next hne => exact absurd hkeq hne
    · next hyne =>
      split
      · next hkeq => exact absurd (by rw [hkeq, hright y hy]) hyne
      · rfl
  rw [hcongr, sumRangeR_ite_eq n (ginv y) (fun _ => f y) (hginv y hy)]

private theorem nat_mod_add_cancel {M a b c : Nat} (hM : 0 < M)
    (h : (a + c) % M = (b + c) % M) : a % M = b % M := by
  have h1 : (a % M + c % M) % M = (b % M + c % M) % M := by
    rw [← Nat.add_mod, h, Nat.add_mod]
  have ha := Nat.mod_lt a hM
  have hb := Nat.mod_lt b hM
  have hc := Nat.mod_lt c hM
  by_cases hac : a % M + c % M < M <;> by_cases hbc : b % M + c % M < M
  · rw [Nat.mod_eq_of_lt hac, Nat.mod_eq_of_lt hbc] at h1; omega
  · have hsub : b % M + c % M = (b % M + c % M - M) + M := by omega
    have hlt : b % M + c % M - M < M := by omega
    rw [Nat.mod_eq_of_lt hac, hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hlt] at h1; omega
  · have hsub : a % M + c % M = (a % M + c % M - M) + M := by omega
    have hlt : a % M + c % M - M < M := by omega
    rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hbc] at h1; omega
  · have hsubA : a % M + c % M = (a % M + c % M - M) + M := by omega
    have hsubB : b % M + c % M = (b % M + c % M - M) + M := by omega
    have hltA : a % M + c % M - M < M := by omega
    have hltB : b % M + c % M - M < M := by omega
    rw [hsubA, hsubB, Nat.add_mod_right, Nat.add_mod_right,
        Nat.mod_eq_of_lt hltA, Nat.mod_eq_of_lt hltB] at h1; omega

private theorem mid_bounds {a b : EReal} (hab : a ≤ b) :
    a ≤ (a + b) / 2 ∧ (a + b) / 2 ≤ b ∧
    b - (a + b) / 2 = (b - a) / 2 ∧ (a + b) / 2 - a = (b - a) / 2 := by
  have h2 := mul_inv_cancel (x := (2 : EReal)) (by grind)
  have h2p : (0 : EReal) < 2 := by grind
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [le_div_iff h2p]; grind
  · rw [div_le_iff h2p]; grind
  · simp only [div_eq_mul_inv]; grind
  · simp only [div_eq_mul_inv]; grind

/-! ### Part 1: Elementary Complex Numbers `EComplex` -/

structure EComplex where
  re : EReal
  im : EReal

namespace EComplex

def zero : EComplex := ⟨0, 0⟩
def one : EComplex := ⟨1, 0⟩
def img : EComplex := ⟨0, 1⟩
def ofEReal (x : EReal) : EComplex := ⟨x, 0⟩
def add (z w : EComplex) : EComplex := ⟨z.re + w.re, z.im + w.im⟩
def neg (z : EComplex) : EComplex := ⟨-z.re, -z.im⟩
def sub (z w : EComplex) : EComplex := ⟨z.re - w.re, z.im - w.im⟩
def mul (z w : EComplex) : EComplex := ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩
def conj (z : EComplex) : EComplex := ⟨z.re, -z.im⟩
def scale (c : EReal) (z : EComplex) : EComplex := ⟨c * z.re, c * z.im⟩
def normSq (z : EComplex) : EReal := z.re * z.re + z.im * z.im

def pow (z : EComplex) : Nat → EComplex
  | 0 => one
  | n + 1 => mul (pow z n) z

instance : Zero EComplex := ⟨zero⟩
instance : One EComplex := ⟨one⟩
instance : Add EComplex := ⟨add⟩
instance : Neg EComplex := ⟨neg⟩
instance : Sub EComplex := ⟨sub⟩
instance : Mul EComplex := ⟨mul⟩
instance : HPow EComplex Nat EComplex := ⟨pow⟩

theorem ext {z w : EComplex} (hre : z.re = w.re) (him : z.im = w.im) : z = w := by
  cases z; cases w; simp only at hre him; rw [hre, him]

@[simp] theorem zero_re : (0 : EComplex).re = 0 := rfl
@[simp] theorem zero_im : (0 : EComplex).im = 0 := rfl
@[simp] theorem one_re : (1 : EComplex).re = 1 := rfl
@[simp] theorem one_im : (1 : EComplex).im = 0 := rfl
@[simp] theorem add_re (z w : EComplex) : (z + w).re = z.re + w.re := rfl
@[simp] theorem add_im (z w : EComplex) : (z + w).im = z.im + w.im := rfl
@[simp] theorem neg_re (z : EComplex) : (-z).re = -z.re := rfl
@[simp] theorem neg_im (z : EComplex) : (-z).im = -z.im := rfl
@[simp] theorem sub_re (z w : EComplex) : (z - w).re = z.re - w.re := rfl
@[simp] theorem sub_im (z w : EComplex) : (z - w).im = z.im - w.im := rfl
@[simp] theorem mul_re (z w : EComplex) : (z * w).re = z.re * w.re - z.im * w.im := rfl
@[simp] theorem mul_im (z w : EComplex) : (z * w).im = z.re * w.im + z.im * w.re := rfl
@[simp] theorem conj_re (z : EComplex) : z.conj.re = z.re := rfl
@[simp] theorem conj_im (z : EComplex) : z.conj.im = -z.im := rfl
@[simp] theorem scale_re (c : EReal) (z : EComplex) : (scale c z).re = c * z.re := rfl
@[simp] theorem scale_im (c : EReal) (z : EComplex) : (scale c z).im = c * z.im := rfl
@[simp] theorem pow_zero (z : EComplex) : z ^ 0 = 1 := rfl
@[simp] theorem pow_succ (z : EComplex) (n : Nat) : z ^ (n + 1) = z ^ n * z := rfl

theorem add_comm (z w : EComplex) : z + w = w + z :=
  ext (EReal.add_comm _ _) (EReal.add_comm _ _)

theorem add_assoc (z w u : EComplex) : (z + w) + u = z + (w + u) :=
  ext (EReal.add_assoc _ _ _) (EReal.add_assoc _ _ _)

theorem zero_add (z : EComplex) : 0 + z = z :=
  ext (EReal.zero_add _) (EReal.zero_add _)

theorem add_zero (z : EComplex) : z + 0 = z :=
  ext (EReal.add_zero _) (EReal.add_zero _)

theorem sub_self (z : EComplex) : z - z = 0 :=
  ext (EReal.sub_self _) (EReal.sub_self _)

theorem add_sub_cancel (z w : EComplex) : (z + w) - w = z :=
  ext (by change (z.re + w.re) - w.re = z.re; grind)
      (by change (z.im + w.im) - w.im = z.im; grind)

theorem mul_comm (z w : EComplex) : z * w = w * z :=
  ext (by change z.re * w.re - z.im * w.im = w.re * z.re - w.im * z.im; grind)
      (by change z.re * w.im + z.im * w.re = w.re * z.im + w.im * z.re; grind)

theorem mul_assoc (z w u : EComplex) : (z * w) * u = z * (w * u) := by
  apply ext
  · change (z.re * w.re - z.im * w.im) * u.re - (z.re * w.im + z.im * w.re) * u.im =
      z.re * (w.re * u.re - w.im * u.im) - z.im * (w.re * u.im + w.im * u.re)
    rw [sub_mul, add_mul, mul_sub, mul_add]
    grind
  · change (z.re * w.re - z.im * w.im) * u.im + (z.re * w.im + z.im * w.re) * u.re =
      z.re * (w.re * u.im + w.im * u.re) + z.im * (w.re * u.re - w.im * u.im)
    rw [sub_mul, add_mul, mul_add, mul_sub]
    grind

theorem one_mul (z : EComplex) : 1 * z = z :=
  ext (by change 1 * z.re - 0 * z.im = z.re; grind)
      (by change 1 * z.im + 0 * z.re = z.im; grind)

theorem mul_one (z : EComplex) : z * 1 = z := by rw [mul_comm, one_mul]

theorem zero_mul (z : EComplex) : 0 * z = 0 :=
  ext (by change 0 * z.re - 0 * z.im = 0; grind)
      (by change 0 * z.im + 0 * z.re = 0; grind)

theorem mul_zero (z : EComplex) : z * 0 = 0 := by rw [mul_comm, zero_mul]

theorem mul_add (z w u : EComplex) : z * (w + u) = z * w + z * u := by
  apply ext
  · change z.re * (w.re + u.re) - z.im * (w.im + u.im) =
      (z.re * w.re - z.im * w.im) + (z.re * u.re - z.im * u.im)
    rw [EReal.mul_add, EReal.mul_add]; grind
  · change z.re * (w.im + u.im) + z.im * (w.re + u.re) =
      (z.re * w.im + z.im * w.re) + (z.re * u.im + z.im * u.re)
    rw [EReal.mul_add, EReal.mul_add]; grind

theorem add_mul (z w u : EComplex) : (z + w) * u = z * u + w * u := by
  rw [mul_comm, mul_add, mul_comm u z, mul_comm u w]

theorem mul_sub (z w u : EComplex) : z * (w - u) = z * w - z * u := by
  apply ext
  · change z.re * (w.re - u.re) - z.im * (w.im - u.im) =
      (z.re * w.re - z.im * w.im) - (z.re * u.re - z.im * u.im)
    rw [EReal.mul_sub, EReal.mul_sub]; grind
  · change z.re * (w.im - u.im) + z.im * (w.re - u.re) =
      (z.re * w.im + z.im * w.re) - (z.re * u.im + z.im * u.re)
    rw [EReal.mul_sub, EReal.mul_sub]; grind

theorem sub_mul (z w u : EComplex) : (z - w) * u = z * u - w * u := by
  rw [mul_comm, mul_sub, mul_comm u z, mul_comm u w]

theorem scale_eq_mul (c : EReal) (z : EComplex) : scale c z = ofEReal c * z :=
  ext (by change c * z.re = c * z.re - 0 * z.im; grind)
      (by change c * z.im = c * z.im + 0 * z.re; grind)

theorem scale_add (c : EReal) (z w : EComplex) : scale c (z + w) = scale c z + scale c w :=
  ext (EReal.mul_add _ _ _) (EReal.mul_add _ _ _)

theorem add_scale (a b : EReal) (z : EComplex) : scale (a + b) z = scale a z + scale b z :=
  ext (EReal.add_mul _ _ _) (EReal.add_mul _ _ _)

theorem scale_mul_scale (a b : EReal) (z w : EComplex) :
    scale a z * scale b w = scale (a * b) (z * w) := by
  apply ext
  · change (a * z.re) * (b * w.re) - (a * z.im) * (b * w.im) = (a * b) * (z.re * w.re - z.im * w.im)
    rw [EReal.mul_sub]; grind
  · change (a * z.re) * (b * w.im) + (a * z.im) * (b * w.re) = (a * b) * (z.re * w.im + z.im * w.re)
    rw [EReal.mul_add]; grind

theorem scale_zero (z : EComplex) : scale 0 z = 0 :=
  ext (EReal.zero_mul _) (EReal.zero_mul _)

theorem scale_one (z : EComplex) : scale 1 z = z :=
  ext (EReal.one_mul _) (EReal.one_mul _)

theorem scale_assoc (a b : EReal) (z : EComplex) : scale a (scale b z) = scale (a * b) z :=
  ext (by change a * (b * z.re) = (a * b) * z.re; grind)
      (by change a * (b * z.im) = (a * b) * z.im; grind)

theorem conj_conj (z : EComplex) : z.conj.conj = z :=
  ext rfl (EReal.neg_neg _)

theorem conj_add (z w : EComplex) : (z + w).conj = z.conj + w.conj :=
  ext rfl (EReal.neg_add _ _)

theorem conj_mul (z w : EComplex) : (z * w).conj = z.conj * w.conj := by
  apply ext
  · change z.re * w.re - z.im * w.im = z.re * w.re - (-z.im) * (-w.im); grind
  · change -(z.re * w.im + z.im * w.re) = z.re * (-w.im) + (-z.im) * w.re; grind

theorem mul_conj (z : EComplex) : z * z.conj = ofEReal (normSq z) :=
  ext (by change z.re * z.re - z.im * (-z.im) = z.re * z.re + z.im * z.im; grind)
      (by change z.re * (-z.im) + z.im * z.re = 0; grind)

theorem normSq_nonneg (z : EComplex) : 0 ≤ normSq z := by
  unfold normSq
  have h1 := sq_nonneg z.re
  have h2 := sq_nonneg z.im
  grind

theorem normSq_zero : normSq 0 = 0 := by unfold normSq; change 0 * 0 + 0 * 0 = 0; grind
theorem normSq_one : normSq 1 = 1 := by unfold normSq; change 1 * 1 + 0 * 0 = 1; grind

theorem normSq_conj (z : EComplex) : normSq z.conj = normSq z := by
  unfold normSq; change z.re * z.re + (-z.im) * (-z.im) = z.re * z.re + z.im * z.im; grind

theorem normSq_scale (c : EReal) (z : EComplex) : normSq (scale c z) = (c * c) * normSq z := by
  unfold normSq; change (c * z.re) * (c * z.re) + (c * z.im) * (c * z.im) = (c * c) * (z.re * z.re + z.im * z.im)
  rw [EReal.mul_add]; grind

theorem normSq_mul (z w : EComplex) : normSq (z * w) = normSq z * normSq w := by
  unfold normSq
  change (z.re * w.re - z.im * w.im) * (z.re * w.re - z.im * w.im) +
         (z.re * w.im + z.im * w.re) * (z.re * w.im + z.im * w.re) =
         (z.re * z.re + z.im * z.im) * (w.re * w.re + w.im * w.im)
  have hL1 : (z.re * w.re - z.im * w.im) * (z.re * w.re - z.im * w.im) =
      (z.re * w.re) * (z.re * w.re) - 2 * ((z.re * w.re) * (z.im * w.im)) + (z.im * w.im) * (z.im * w.im) := by
    rw [EReal.sub_mul, EReal.mul_sub, EReal.mul_sub]; grind
  have hL2 : (z.re * w.im + z.im * w.re) * (z.re * w.im + z.im * w.re) =
      (z.re * w.im) * (z.re * w.im) + 2 * ((z.re * w.im) * (z.im * w.re)) + (z.im * w.re) * (z.im * w.re) := by
    rw [EReal.add_mul, EReal.mul_add, EReal.mul_add]; grind
  have hR : (z.re * z.re + z.im * z.im) * (w.re * w.re + w.im * w.im) =
      (z.re * z.re) * (w.re * w.re) + (z.re * z.re) * (w.im * w.im) +
      (z.im * z.im) * (w.re * w.re) + (z.im * z.im) * (w.im * w.im) := by
    rw [EReal.add_mul, EReal.mul_add, EReal.mul_add]; grind
  have hcross : (z.re * w.re) * (z.im * w.im) = (z.re * w.im) * (z.im * w.re) := by grind
  have ht1 : (z.re * w.re) * (z.re * w.re) = (z.re * z.re) * (w.re * w.re) := by grind
  have ht2 : (z.re * w.im) * (z.re * w.im) = (z.re * z.re) * (w.im * w.im) := by grind
  have ht3 : (z.im * w.re) * (z.im * w.re) = (z.im * z.im) * (w.re * w.re) := by grind
  have ht4 : (z.im * w.im) * (z.im * w.im) = (z.im * z.im) * (w.im * w.im) := by grind
  rw [hL1, hL2, hR, hcross, ht1, ht2, ht3, ht4]; grind

theorem normSq_pow (z : EComplex) (n : Nat) : normSq (z ^ n) = (normSq z) ^ n := by
  induction n with
  | zero => exact normSq_one
  | succ n ih => rw [pow_succ, normSq_mul, ih]; rfl

theorem pow_add (z : EComplex) (a b : Nat) : z ^ (a + b) = z ^ a * z ^ b := by
  induction b with
  | zero => rw [Nat.add_zero, pow_zero, mul_one]
  | succ b ih => rw [Nat.add_succ, pow_succ, pow_succ, ih, mul_assoc]

theorem pow_mul (z : EComplex) (a b : Nat) : z ^ (a * b) = (z ^ a) ^ b := by
  induction b with
  | zero => rw [Nat.mul_zero, pow_zero, pow_zero]
  | succ b ih => rw [Nat.mul_succ, pow_add, pow_succ, ih]

theorem re_sq_le_normSq (z : EComplex) : z.re * z.re ≤ normSq z := by
  unfold normSq; have := sq_nonneg z.im; grind

theorem im_sq_le_normSq (z : EComplex) : z.im * z.im ≤ normSq z := by
  unfold normSq; have := sq_nonneg z.re; grind

theorem normSq_eq_zero_iff {z : EComplex} : normSq z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have h1 := sq_nonneg z.re
    have h2 := sq_nonneg z.im
    have hre0 : z.re * z.re = 0 := by unfold normSq at h; grind
    have him0 : z.im * z.im = 0 := by unfold normSq at h; grind
    have hre : z.re = 0 := by
      by_cases hz : z.re = 0
      · exact hz
      · exfalso; exact ereal_mul_ne_zero hz hz hre0
    have him : z.im = 0 := by
      by_cases hz : z.im = 0
      · exact hz
      · exfalso; exact ereal_mul_ne_zero hz hz him0
    exact ext hre him
  · intro h; subst h; exact normSq_zero

theorem mul_eq_zero_iff {z w : EComplex} : z * w = 0 ↔ z = 0 ∨ w = 0 := by
  rw [← normSq_eq_zero_iff, normSq_mul, ← normSq_eq_zero_iff, ← normSq_eq_zero_iff]
  constructor
  · intro h
    by_cases hz : normSq z = 0
    · exact Or.inl hz
    · right
      by_cases hw : normSq w = 0
      · exact hw
      · exfalso; exact ereal_mul_ne_zero hz hw h
  · intro h; rcases h with h | h
    · rw [h, EReal.zero_mul]
    · rw [h, EReal.mul_zero]

theorem normSq_add_le_two (z w : EComplex) : normSq (z + w) ≤ 2 * normSq z + 2 * normSq w := by
  unfold normSq
  change (z.re + w.re) * (z.re + w.re) + (z.im + w.im) * (z.im + w.im) ≤
    2 * (z.re * z.re + z.im * z.im) + 2 * (w.re * w.re + w.im * w.im)
  have h1 := sq_nonneg (z.re - w.re)
  have h2 := sq_nonneg (z.im - w.im)
  grind

/-! ### Part 2: Finite Complex Sums `sumRangeC` & Convexity of `normSq` -/

def sumRangeC : Nat → (Nat → EComplex) → EComplex
  | 0, _ => 0
  | n + 1, f => sumRangeC n f + f n

@[simp] theorem sumRangeC_zero (f : Nat → EComplex) : sumRangeC 0 f = 0 := rfl
@[simp] theorem sumRangeC_succ (n : Nat) (f : Nat → EComplex) :
    sumRangeC (n + 1) f = sumRangeC n f + f n := rfl

theorem sumRangeC_re (n : Nat) (f : Nat → EComplex) :
    (sumRangeC n f).re = sumRangeR n (fun k => (f k).re) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumRangeC_succ, add_re, ih, sumRangeR_succ]

theorem sumRangeC_im (n : Nat) (f : Nat → EComplex) :
    (sumRangeC n f).im = sumRangeR n (fun k => (f k).im) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumRangeC_succ, add_im, ih, sumRangeR_succ]

theorem sumRangeC_congr {n : Nat} {f g : Nat → EComplex}
    (h : ∀ k, k < n → f k = g k) : sumRangeC n f = sumRangeC n g :=
  ext (by rw [sumRangeC_re, sumRangeC_re]; exact sumRangeR_congr fun k hk => congrArg EComplex.re (h k hk))
      (by rw [sumRangeC_im, sumRangeC_im]; exact sumRangeR_congr fun k hk => congrArg EComplex.im (h k hk))

theorem sumRangeC_zero_fn (n : Nat) : sumRangeC n (fun _ => (0 : EComplex)) = 0 :=
  ext (by rw [sumRangeC_re]; exact sumRangeR_zero_fn n)
      (by rw [sumRangeC_im]; exact sumRangeR_zero_fn n)

theorem sumRangeC_add (n : Nat) (f g : Nat → EComplex) :
    sumRangeC n (fun k => f k + g k) = sumRangeC n f + sumRangeC n g :=
  ext (by rw [sumRangeC_re, add_re, sumRangeC_re, sumRangeC_re]; exact sumRangeR_add n _ _)
      (by rw [sumRangeC_im, add_im, sumRangeC_im, sumRangeC_im]; exact sumRangeR_add n _ _)

theorem sumRangeC_mul_left (c : EComplex) (n : Nat) (f : Nat → EComplex) :
    sumRangeC n (fun k => c * f k) = c * sumRangeC n f := by
  induction n with
  | zero => simp [mul_zero]
  | succ n ih => rw [sumRangeC_succ, sumRangeC_succ, ih, mul_add]

theorem sumRangeC_mul_right (c : EComplex) (n : Nat) (f : Nat → EComplex) :
    sumRangeC n (fun k => f k * c) = sumRangeC n f * c := by
  induction n with
  | zero => simp [zero_mul]
  | succ n ih => rw [sumRangeC_succ, sumRangeC_succ, ih, add_mul]

theorem sumRangeC_scale (c : EReal) (n : Nat) (f : Nat → EComplex) :
    sumRangeC n (fun k => scale c (f k)) = scale c (sumRangeC n f) := by
  simp only [scale_eq_mul, sumRangeC_mul_left]

theorem sumRangeC_conj (n : Nat) (f : Nat → EComplex) :
    (sumRangeC n f).conj = sumRangeC n (fun k => (f k).conj) := by
  induction n with
  | zero => exact ext rfl (by change -(0 : EReal) = 0; exact EReal.neg_zero)
  | succ n ih => rw [sumRangeC_succ, sumRangeC_succ, conj_add, ih]

theorem sumRangeC_swap (m n : Nat) (f : Nat → Nat → EComplex) :
    sumRangeC m (fun i => sumRangeC n (fun j => f i j)) =
    sumRangeC n (fun j => sumRangeC m (fun i => f i j)) := by
  apply ext
  · rw [sumRangeC_re, sumRangeC_re]
    rw [sumRangeR_congr (fun i _ => sumRangeC_re n (f i)),
        sumRangeR_congr (fun j _ => sumRangeC_re m (fun i => f i j))]
    exact sumRangeR_swap m n (fun i j => (f i j).re)
  · rw [sumRangeC_im, sumRangeC_im]
    rw [sumRangeR_congr (fun i _ => sumRangeC_im n (f i)),
        sumRangeR_congr (fun j _ => sumRangeC_im m (fun i => f i j))]
    exact sumRangeR_swap m n (fun i j => (f i j).im)

theorem sumRangeC_append (m n : Nat) (f : Nat → EComplex) :
    sumRangeC (m + n) f = sumRangeC m f + sumRangeC n (fun j => f (m + j)) := by
  induction n with
  | zero => rw [Nat.add_zero, sumRangeC_zero, add_zero]
  | succ n ih => rw [Nat.add_succ, sumRangeC_succ, sumRangeC_succ, ih, add_assoc]

theorem sumRangeC_shift1 (n : Nat) (f : Nat → EComplex) :
    sumRangeC (n + 1) f = f 0 + sumRangeC n (fun j => f (j + 1)) := by
  have h := sumRangeC_append 1 n f
  have h1 : 1 + n = n + 1 := by omega
  rw [h1] at h; rw [h, sumRangeC_succ, sumRangeC_zero, zero_add]
  congr 1; exact sumRangeC_congr fun j _ => congrArg f (by omega)

theorem sumRangeC_bij (n : Nat) (g ginv : Nat → Nat) (f : Nat → EComplex)
    (hg : ∀ k, k < n → g k < n) (hginv : ∀ k, k < n → ginv k < n)
    (hleft : ∀ k, k < n → ginv (g k) = k) (hright : ∀ k, k < n → g (ginv k) = k) :
    sumRangeC n (fun k => f (g k)) = sumRangeC n f :=
  ext (by rw [sumRangeC_re, sumRangeC_re]; exact sumRangeR_bij n g ginv (fun k => (f k).re) hg hginv hleft hright)
      (by rw [sumRangeC_im, sumRangeC_im]; exact sumRangeR_bij n g ginv (fun k => (f k).im) hg hginv hleft hright)

/-- Real Cauchy-Schwarz on `[0, n)` with nonneg weights `w`:
    `(∑ w k * a k)^2 ≤ (∑ w k) * (∑ w k * (a k)^2)`. -/
theorem sumRangeR_weighted_sq_le (n : Nat) (w a : Nat → EReal)
    (hw : ∀ k, k < n → 0 ≤ w k) :
    (sumRangeR n (fun k => w k * a k)) * (sumRangeR n (fun k => w k * a k)) ≤
    sumRangeR n w * sumRangeR n (fun k => w k * (a k * a k)) := by
  -- Double-sum identity: 2 * (∑ w_i)(∑ w_j a_j^2) - 2 * (∑ w_i a_i)^2 = ∑_{i,j} w_i w_j (a_i - a_j)^2 ≥ 0
  have hdiff_nn : 0 ≤ sumRangeR n (fun i => sumRangeR n (fun j =>
      w i * w j * ((a i - a j) * (a i - a j)))) := by
    apply sumRangeR_nonneg; intro i hi
    apply sumRangeR_nonneg; intro j hj
    exact mul_nonneg (mul_nonneg (hw i hi) (hw j hj)) (sq_nonneg _)
  have hexp : sumRangeR n (fun i => sumRangeR n (fun j =>
      w i * w j * ((a i - a j) * (a i - a j)))) =
      2 * (sumRangeR n w * sumRangeR n (fun k => w k * (a k * a k)) -
           sumRangeR n (fun k => w k * a k) * sumRangeR n (fun k => w k * a k)) := by
    have hpt : ∀ i j : Nat,
        w i * w j * ((a i - a j) * (a i - a j)) =
        (w i * (a i * a i)) * w j + w i * (w j * (a j * a j)) - 2 * ((w i * a i) * (w j * a j)) := by
      intro i j
      have hsq : (a i - a j) * (a i - a j) = a i * a i + a j * a j - 2 * (a i * a j) := by
        rw [EReal.sub_mul, EReal.mul_sub, EReal.mul_sub]; grind
      rw [hsq, EReal.mul_sub, EReal.mul_add]; grind
    have h1 : sumRangeR n (fun i => sumRangeR n (fun j => w i * w j * ((a i - a j) * (a i - a j)))) =
        sumRangeR n (fun i => sumRangeR n (fun j => (w i * (a i * a i)) * w j)) +
        sumRangeR n (fun i => sumRangeR n (fun j => w i * (w j * (a j * a j)))) -
        sumRangeR n (fun i => sumRangeR n (fun j => 2 * ((w i * a i) * (w j * a j)))) := by
      rw [← sumRangeR_add, ← sumRangeR_sub]
      apply sumRangeR_congr; intro i _
      rw [← sumRangeR_add, ← sumRangeR_sub]
      exact sumRangeR_congr fun j _ => hpt i j
    have hA : sumRangeR n (fun i => sumRangeR n (fun j => (w i * (a i * a i)) * w j)) =
        sumRangeR n (fun k => w k * (a k * a k)) * sumRangeR n w := by
      rw [sumRangeR_congr (fun i _ => sumRangeR_mul_left _ n w), sumRangeR_mul_right]
    have hB : sumRangeR n (fun i => sumRangeR n (fun j => w i * (w j * (a j * a j)))) =
        sumRangeR n w * sumRangeR n (fun k => w k * (a k * a k)) := by
      rw [sumRangeR_congr (fun i _ => sumRangeR_mul_left _ n _), sumRangeR_mul_right]
    have hC : sumRangeR n (fun i => sumRangeR n (fun j => 2 * ((w i * a i) * (w j * a j)))) =
        2 * (sumRangeR n (fun k => w k * a k) * sumRangeR n (fun k => w k * a k)) := by
      rw [sumRangeR_congr (fun i _ => by rw [sumRangeR_mul_left, sumRangeR_mul_left]),
          sumRangeR_mul_left, sumRangeR_mul_right]
    rw [h1, hA, hB, hC]; grind
  rw [hexp] at hdiff_nn; grind

/-- **Exact Complex Weighted Jensen / Cauchy-Schwarz for `normSq`**:
    For any nonnegative weights `w k ≥ 0` on `[0, n)`:
    `normSq (∑ w k • z k) ≤ (∑ w k) * (∑ w k * normSq (z k))`. -/
theorem normSq_sumRangeC_scale_le (n : Nat) (w : Nat → EReal) (z : Nat → EComplex)
    (hw : ∀ k, k < n → 0 ≤ w k) :
    normSq (sumRangeC n (fun k => scale (w k) (z k))) ≤
    sumRangeR n w * sumRangeR n (fun k => w k * normSq (z k)) := by
  unfold normSq
  rw [sumRangeC_re, sumRangeC_im]
  have hre := sumRangeR_weighted_sq_le n w (fun k => (z k).re) hw
  have him := sumRangeR_weighted_sq_le n w (fun k => (z k).im) hw
  have hadd := add_le_add hre him
  rw [← EReal.mul_add, ← sumRangeR_add] at hadd
  have hcongr : sumRangeR n (fun k => w k * ((z k).re * (z k).re) + w k * ((z k).im * (z k).im)) =
      sumRangeR n (fun k => w k * ((z k).re * (z k).re + (z k).im * (z k).im)) :=
    sumRangeR_congr fun k _ => (EReal.mul_add _ _ _).symm
  rwa [hcongr] at hadd

/-- Unweighted complex Cauchy-Schwarz: `normSq (∑_{k < n} z k) ≤ n * ∑_{k < n} normSq (z k)`. -/
theorem normSq_sumRangeC_le (n : Nat) (z : Nat → EComplex) :
    normSq (sumRangeC n z) ≤ ofNat n * sumRangeR n (fun k => normSq (z k)) := by
  have h := normSq_sumRangeC_scale_le n (fun _ => (1 : EReal)) z (fun _ _ => by grind)
  have hL : sumRangeC n (fun k => scale 1 (z k)) = sumRangeC n z :=
    sumRangeC_congr fun k _ => scale_one (z k)
  have hW : sumRangeR n (fun _ => (1 : EReal)) = ofNat n := by
    rw [sumRangeR_const, EReal.mul_one]
  have hR : sumRangeR n (fun k => (1 : EReal) * normSq (z k)) = sumRangeR n (fun k => normSq (z k)) :=
    sumRangeR_congr fun k _ => EReal.one_mul _
  rwa [hL, hW, hR] at h

/-- Exact complex inner-product / Parseval expansion:
    `normSq (∑_{k < n} z k) = (∑_{j, k < n} z j * conj (z k)).re`. -/
theorem normSq_sumRangeC_eq (n : Nat) (z : Nat → EComplex) :
    normSq (sumRangeC n z) =
    (sumRangeC n (fun j => sumRangeC n (fun k => z j * (z k).conj))).re := by
  have h1 : (sumRangeC n z * (sumRangeC n z).conj).re = normSq (sumRangeC n z) := by
    rw [mul_conj]; rfl
  rw [← h1, sumRangeC_conj, ← sumRangeC_mul_right]
  congr 1
  apply sumRangeC_congr; intro j _
  rw [← sumRangeC_mul_left]

end EComplex

/-! ### Part 3: Power-Series Complex Exponential `cexpI`, `ecos`, `esin` -/

open EComplex

/-- Exact powers of `i`: `iPow k = i^k`. -/
def iPow (k : Nat) : EComplex :=
  match k % 4 with
  | 0 => ⟨1, 0⟩
  | 1 => ⟨0, 1⟩
  | 2 => ⟨-1, 0⟩
  | _ => ⟨0, -1⟩

theorem iPow_zero : iPow 0 = 1 := rfl
theorem iPow_one : iPow 1 = EComplex.img := rfl

theorem iPow_succ (n : Nat) : iPow (n + 1) = iPow n * EComplex.img := by
  unfold iPow
  rcases (show n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 by omega) with h | h | h | h
  · have h1 : (n + 1) % 4 = 1 := by omega
    rw [h, h1]; exact EComplex.ext (by change (0 : EReal) = 1 * 0 - 0 * 1; grind) (by change (1 : EReal) = 1 * 1 + 0 * 0; grind)
  · have h1 : (n + 1) % 4 = 2 := by omega
    rw [h, h1]; exact EComplex.ext (by change (-1 : EReal) = 0 * 0 - 1 * 1; grind) (by change (0 : EReal) = 0 * 1 + 1 * 0; grind)
  · have h1 : (n + 1) % 4 = 3 := by omega
    rw [h, h1]; exact EComplex.ext (by change (0 : EReal) = (-1) * 0 - 0 * 1; grind) (by change (-1 : EReal) = (-1) * 1 + 0 * 0; grind)
  · have h1 : (n + 1) % 4 = 0 := by omega
    rw [h, h1]; exact EComplex.ext (by change (1 : EReal) = 0 * 0 - (-1) * 1; grind) (by change (0 : EReal) = 0 * 1 + (-1) * 0; grind)

theorem iPow_add (a b : Nat) : iPow (a + b) = iPow a * iPow b := by
  induction b with
  | zero => rw [Nat.add_zero, iPow_zero, EComplex.mul_one]
  | succ b ih => rw [Nat.add_succ, iPow_succ, iPow_succ, ih, EComplex.mul_assoc]

theorem iPow_re_abs_le (k : Nat) : (iPow k).re.abs ≤ 1 := by
  unfold iPow
  rcases (show k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 by omega) with h | h | h | h <;> rw [h]
  · change (1 : EReal).abs ≤ 1; rw [abs_of_nonneg (by grind)]; exact le_refl 1
  · change (0 : EReal).abs ≤ 1; rw [abs_of_nonneg (le_refl 0)]; grind
  · change (-1 : EReal).abs ≤ 1; rw [abs_neg, abs_of_nonneg (by grind)]; exact le_refl 1
  · change (0 : EReal).abs ≤ 1; rw [abs_of_nonneg (le_refl 0)]; grind

theorem iPow_im_abs_le (k : Nat) : (iPow k).im.abs ≤ 1 := by
  unfold iPow
  rcases (show k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 by omega) with h | h | h | h <;> rw [h]
  · change (0 : EReal).abs ≤ 1; rw [abs_of_nonneg (le_refl 0)]; grind
  · change (1 : EReal).abs ≤ 1; rw [abs_of_nonneg (by grind)]; exact le_refl 1
  · change (0 : EReal).abs ≤ 1; rw [abs_of_nonneg (le_refl 0)]; grind
  · change (-1 : EReal).abs ≤ 1; rw [abs_neg, abs_of_nonneg (by grind)]; exact le_refl 1

theorem iPow_conj (k : Nat) : (iPow k).conj = scale (if k % 2 = 0 then 1 else -1) (iPow k) := by
  unfold iPow
  rcases (show k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 by omega) with h | h | h | h
  · have h2 : k % 2 = 0 := by omega
    rw [h]; simp only [h2, ↓reduceIte]
    exact EComplex.ext (by change (1 : EReal) = 1 * 1; grind) (by change -(0 : EReal) = 1 * 0; grind)
  · have h2 : k % 2 ≠ 0 := by omega
    rw [h]; simp only [h2, ↓reduceIte]; exact EComplex.ext (by change (0 : EReal) = (-1) * 0; grind) (by change -(1 : EReal) = (-1) * 1; grind)
  · have h2 : k % 2 = 0 := by omega
    rw [h]; simp only [h2, ↓reduceIte]; exact EComplex.ext (by change (-1 : EReal) = 1 * (-1); grind) (by change -(0 : EReal) = 1 * 0; grind)
  · have h2 : k % 2 ≠ 0 := by omega
    rw [h]; simp only [h2, ↓reduceIte]; exact EComplex.ext (by change (0 : EReal) = (-1) * 0; grind) (by change -(-1 : EReal) = (-1) * (-1); grind)

/-- `k`-th term of `exp(i * x)`: `(x^k / k!) * i^k`. -/
noncomputable def cexpTerm (x : EReal) (k : Nat) : EComplex :=
  scale (expTerm x k) (iPow k)

noncomputable def cexpSum (N : Nat) (x : EReal) : EComplex :=
  sumRangeC N (cexpTerm x)

private theorem cexpTerm_re_abs_le (x : EReal) (k : Nat) :
    (cexpTerm x k).re.abs ≤ (expTerm x k).abs := by
  unfold cexpTerm; rw [scale_re, abs_mul]
  have h1 := mul_le_mul_of_nonneg_left (iPow_re_abs_le k) (abs_nonneg (expTerm x k))
  rwa [EReal.mul_one] at h1

private theorem cexpTerm_im_abs_le (x : EReal) (k : Nat) :
    (cexpTerm x k).im.abs ≤ (expTerm x k).abs := by
  unfold cexpTerm; rw [scale_im, abs_mul]
  have h1 := mul_le_mul_of_nonneg_left (iPow_im_abs_le k) (abs_nonneg (expTerm x k))
  rwa [EReal.mul_one] at h1

private theorem cexpSum_re_tail_le (x : EReal) {m n : Nat} (hmn : m ≤ n) :
    ((cexpSum n x).re - (cexpSum m x).re).abs ≤
      expSum n x.abs - expSum m x.abs := by
  obtain ⟨d, rfl⟩ : ∃ d, n = m + d := ⟨n - m, by omega⟩
  unfold cexpSum expSum
  rw [sumRangeC_re, sumRangeC_re, sumRangeR_append, sumRangeR_append]
  have hc1 : sumRangeR m (fun k => (cexpTerm x k).re) + sumRangeR d (fun j => (cexpTerm x (m + j)).re) -
      sumRangeR m (fun k => (cexpTerm x k).re) = sumRangeR d (fun j => (cexpTerm x (m + j)).re) := by grind
  have hc2 : sumRangeR m (expTerm x.abs) + sumRangeR d (fun j => expTerm x.abs (m + j)) -
      sumRangeR m (expTerm x.abs) = sumRangeR d (fun j => expTerm x.abs (m + j)) := by grind
  rw [hc1, hc2]
  refine le_trans (sumRangeR_abs_le d _) (sumRangeR_le fun j _ => ?_)
  refine le_trans (cexpTerm_re_abs_le x (m + j)) ?_
  unfold expTerm
  rw [ereal_abs_div (ofNat_pos (natFact_pos (m + j))), ereal_abs_pow]
  exact le_refl _

private theorem cexpSum_im_tail_le (x : EReal) {m n : Nat} (hmn : m ≤ n) :
    ((cexpSum n x).im - (cexpSum m x).im).abs ≤
      expSum n x.abs - expSum m x.abs := by
  obtain ⟨d, rfl⟩ : ∃ d, n = m + d := ⟨n - m, by omega⟩
  unfold cexpSum expSum
  rw [sumRangeC_im, sumRangeC_im, sumRangeR_append, sumRangeR_append]
  have hc1 : sumRangeR m (fun k => (cexpTerm x k).im) + sumRangeR d (fun j => (cexpTerm x (m + j)).im) -
      sumRangeR m (fun k => (cexpTerm x k).im) = sumRangeR d (fun j => (cexpTerm x (m + j)).im) := by grind
  have hc2 : sumRangeR m (expTerm x.abs) + sumRangeR d (fun j => expTerm x.abs (m + j)) -
      sumRangeR m (expTerm x.abs) = sumRangeR d (fun j => expTerm x.abs (m + j)) := by grind
  rw [hc1, hc2]
  refine le_trans (sumRangeR_abs_le d _) (sumRangeR_le fun j _ => ?_)
  refine le_trans (cexpTerm_im_abs_le x (m + j)) ?_
  unfold expTerm
  rw [ereal_abs_div (ofNat_pos (natFact_pos (m + j))), ereal_abs_pow]
  exact le_refl _

private theorem expSum_abs_mono (x : EReal) {m n : Nat} (hmn : m ≤ n) :
    expSum m x.abs ≤ expSum n x.abs := by
  obtain ⟨d, rfl⟩ : ∃ d, n = m + d := ⟨n - m, by omega⟩
  unfold expSum; rw [sumRangeR_append]
  have hnn : 0 ≤ sumRangeR d (fun j => expTerm x.abs (m + j)) :=
    sumRangeR_nonneg fun j _ => div_nonneg (pow_nonneg (abs_nonneg x) _) (ofNat_nonneg _)
  grind

theorem cexpSum_re_cauchy (x : EReal) :
    ∀ ε : EReal, 0 < ε → ∃ N : Nat, ∀ m n, N ≤ m → N ≤ n →
      ((cexpSum m x).re - (cexpSum n x).re).abs ≤ ε := by
  intro ε hε
  obtain ⟨N, hN⟩ := expSum_cauchy x.abs ε hε
  refine ⟨N, fun m n hm hn => ?_⟩
  rcases Nat.le_total m n with hmn | hnm
  · rw [abs_sub_comm]
    refine le_trans (cexpSum_re_tail_le x hmn) ?_
    have := hN n m hn hm
    rw [abs_of_nonneg (sub_nonneg.mpr (expSum_abs_mono x hmn))] at this
    exact this
  · refine le_trans (cexpSum_re_tail_le x hnm) ?_
    have := hN m n hm hn
    rw [abs_of_nonneg (sub_nonneg.mpr (expSum_abs_mono x hnm))] at this
    exact this

theorem cexpSum_im_cauchy (x : EReal) :
    ∀ ε : EReal, 0 < ε → ∃ N : Nat, ∀ m n, N ≤ m → N ≤ n →
      ((cexpSum m x).im - (cexpSum n x).im).abs ≤ ε := by
  intro ε hε
  obtain ⟨N, hN⟩ := expSum_cauchy x.abs ε hε
  refine ⟨N, fun m n hm hn => ?_⟩
  rcases Nat.le_total m n with hmn | hnm
  · rw [abs_sub_comm]
    refine le_trans (cexpSum_im_tail_le x hmn) ?_
    have := hN n m hn hm
    rw [abs_of_nonneg (sub_nonneg.mpr (expSum_abs_mono x hmn))] at this
    exact this
  · refine le_trans (cexpSum_im_tail_le x hnm) ?_
    have := hN m n hm hn
    rw [abs_of_nonneg (sub_nonneg.mpr (expSum_abs_mono x hnm))] at this
    exact this

noncomputable def ecos (x : EReal) : EReal :=
  Classical.choose (cauchy_complete (fun N => (cexpSum N x).re) (cexpSum_re_cauchy x))

noncomputable def esin (x : EReal) : EReal :=
  Classical.choose (cauchy_complete (fun N => (cexpSum N x).im) (cexpSum_im_cauchy x))

noncomputable def cexpI (x : EReal) : EComplex := ⟨ecos x, esin x⟩

theorem ecos_lim (x : EReal) :
    ∀ ε : EReal, 0 < ε → ∃ N : Nat, ∀ n, N ≤ n → ((cexpSum n x).re - ecos x).abs ≤ ε :=
  Classical.choose_spec (cauchy_complete (fun N => (cexpSum N x).re) (cexpSum_re_cauchy x))

theorem esin_lim (x : EReal) :
    ∀ ε : EReal, 0 < ε → ∃ N : Nat, ∀ n, N ≤ n → ((cexpSum n x).im - esin x).abs ≤ ε :=
  Classical.choose_spec (cauchy_complete (fun N => (cexpSum N x).im) (cexpSum_im_cauchy x))

@[simp] theorem cexpI_re (x : EReal) : (cexpI x).re = ecos x := rfl
@[simp] theorem cexpI_im (x : EReal) : (cexpI x).im = esin x := rfl

theorem cexpI_zero : cexpI 0 = 1 := by
  have hval : ∀ n, 1 ≤ n → cexpSum n 0 = 1 := by
    intro n hn
    induction n with
    | zero => omega
    | succ m ih =>
      unfold cexpSum; rw [sumRangeC_succ]
      cases m with
      | zero =>
        rw [sumRangeC_zero, EComplex.zero_add]
        unfold cexpTerm expTerm
        have h1 : (0 : EReal) ^ 0 / ofNat (natFact 0) = 1 := by
          change (1 : EReal) / 1 = 1; exact div_self (by grind)
        rw [h1, iPow_zero, scale_one]
      | succ k =>
        change cexpSum (k + 1) 0 + cexpTerm 0 (k + 1) = 1
        rw [ih (by omega)]
        have h0 : expTerm 0 (k + 1) = 0 := by
          unfold expTerm; change ((0 : EReal) ^ k * 0) / _ = 0
          rw [div_eq_mul_inv]; grind
        unfold cexpTerm; rw [h0, scale_zero, EComplex.add_zero]
  apply EComplex.ext
  · apply lim_unique (ecos_lim 0)
    intro ε hε; refine ⟨1, fun n hn => ?_⟩
    rw [hval n hn, one_re, EReal.sub_self, abs_of_nonneg (le_refl 0)]; exact le_of_lt hε
  · apply lim_unique (esin_lim 0)
    intro ε hε; refine ⟨1, fun n hn => ?_⟩
    rw [hval n hn, one_im, EReal.sub_self, abs_of_nonneg (le_refl 0)]; exact le_of_lt hε

theorem ecos_zero : ecos 0 = 1 := congrArg EComplex.re cexpI_zero
theorem esin_zero : esin 0 = 0 := congrArg EComplex.im cexpI_zero

theorem cexpI_neg (x : EReal) : cexpI (-x) = (cexpI x).conj := by
  have hterm : ∀ k, cexpTerm (-x) k = (cexpTerm x k).conj := by
    intro k
    unfold cexpTerm expTerm
    have hpow : (-x) ^ k = (if k % 2 = 0 then 1 else -1) * x ^ k := by
      induction k with
      | zero => simp; exact (EReal.one_mul _).symm
      | succ k ih =>
        change (-x) ^ k * (-x) = _
        rw [ih]
        by_cases hk : k % 2 = 0
        · have hk1 : (k + 1) % 2 ≠ 0 := by omega
          simp only [hk, hk1, ↓reduceIte]; change (1 * x ^ k) * (-x) = (-1) * (x ^ k * x); grind
        · have hk1 : (k + 1) % 2 = 0 := by omega
          simp only [hk, hk1, ↓reduceIte]; change ((-1) * x ^ k) * (-x) = 1 * (x ^ k * x); grind
    have hcs : ∀ (c : EReal) (z : EComplex), (scale c z).conj = scale c z.conj := fun c z =>
      EComplex.ext rfl (by change -(c * z.im) = c * -z.im; grind)
    rw [hpow, hcs, iPow_conj k]
    have hdiv : ((if k % 2 = 0 then (1 : EReal) else -1) * x ^ k) / ofNat (natFact k) =
        (if k % 2 = 0 then 1 else -1) * (x ^ k / ofNat (natFact k)) := by
      rw [div_eq_mul_inv, div_eq_mul_inv]; grind
    rw [hdiv]
    apply EComplex.ext
    · change ((if k % 2 = 0 then (1 : EReal) else -1) * (x ^ k / ofNat (natFact k))) * (iPow k).re =
        (x ^ k / ofNat (natFact k)) * ((if k % 2 = 0 then 1 else -1) * (iPow k).re)
      grind
    · change ((if k % 2 = 0 then (1 : EReal) else -1) * (x ^ k / ofNat (natFact k))) * (iPow k).im =
        (x ^ k / ofNat (natFact k)) * ((if k % 2 = 0 then 1 else -1) * (iPow k).im)
      grind
  have hsum : ∀ n, cexpSum n (-x) = (cexpSum n x).conj := fun n => by
    unfold cexpSum; rw [sumRangeC_conj]; exact sumRangeC_congr fun k _ => hterm k
  apply EComplex.ext
  · apply lim_unique (ecos_lim (-x))
    intro ε hε; obtain ⟨N, hN⟩ := ecos_lim x ε hε
    refine ⟨N, fun n hn => ?_⟩; rw [hsum n, conj_re]; exact hN n hn
  · apply lim_unique (esin_lim (-x))
    intro ε hε; obtain ⟨N, hN⟩ := esin_lim x ε hε
    refine ⟨N, fun n hn => ?_⟩
    rw [hsum n, conj_im, conj_im, cexpI_im]
    have hrew : -((cexpSum n x).im) - -(esin x) = -((cexpSum n x).im - esin x) := by grind
    rw [hrew, abs_neg]; exact hN n hn

theorem ecos_neg (x : EReal) : ecos (-x) = ecos x := congrArg EComplex.re (cexpI_neg x)
theorem esin_neg (x : EReal) : esin (-x) = -esin x := congrArg EComplex.im (cexpI_neg x)

/-! #### Exact Complex Addition Law `cexpI (x + y) = cexpI x * cexpI y` -/

private theorem cexpTerm_add_eq (x y : EReal) (n : Nat) :
    cexpTerm (x + y) n = sumRangeC (n + 1) (fun k => cexpTerm x k * cexpTerm y (n - k)) := by
  have hreal : expTerm (x + y) n = sumRangeR (n + 1) (fun k => expTerm x k * expTerm y (n - k)) := by
    unfold expTerm
    rw [binomial_ereal x y n, div_eq_mul_inv, ← sumRangeR_mul_right]
    apply sumRangeR_congr; intro k hk
    have hk_le : k ≤ n := by omega
    have hfact := natChoose_mul_fact hk_le
    have hfn_ne : ofNat (natFact n) ≠ (0 : EReal) := (ne_of_lt (ofNat_pos (natFact_pos n))).symm
    have hfp_ne : ofNat (natFact k) ≠ (0 : EReal) := (ne_of_lt (ofNat_pos (natFact_pos k))).symm
    have hfq_ne : ofNat (natFact (n - k)) ≠ (0 : EReal) := (ne_of_lt (ofNat_pos (natFact_pos (n - k)))).symm
    have hmul : ofNat (natChoose n k) * (ofNat (natFact k) * ofNat (natFact (n - k))) = ofNat (natFact n) := by
      rw [← ofNat_mul, ← ofNat_mul, ← Nat.mul_assoc, hfact]
    have h1 := mul_inv_cancel hfn_ne
    have h2 := mul_inv_cancel hfp_ne
    have h3 := mul_inv_cancel hfq_ne
    have hcoef : ofNat (natChoose n k) * inv (ofNat (natFact n)) =
        inv (ofNat (natFact k)) * inv (ofNat (natFact (n - k))) := by grind
    rw [div_eq_mul_inv, div_eq_mul_inv]; grind
  unfold cexpTerm
  rw [hreal]
  have hRHS : sumRangeC (n + 1) (fun k => scale (expTerm x k) (iPow k) * scale (expTerm y (n - k)) (iPow (n - k))) =
      sumRangeC (n + 1) (fun k => scale (expTerm x k * expTerm y (n - k)) (iPow n)) := by
    apply sumRangeC_congr; intro k hk
    rw [scale_mul_scale, ← iPow_add, show k + (n - k) = n by omega]
  rw [hRHS]
  apply EComplex.ext
  · rw [scale_re, sumRangeC_re, sumRangeR_congr (fun k _ => scale_re _ _), sumRangeR_mul_right]
  · rw [scale_im, sumRangeC_im, sumRangeR_congr (fun k _ => scale_im _ _), sumRangeR_mul_right]

private theorem cexpSum_tri_eq (x y : EReal) (N : Nat) :
    cexpSum N (x + y) = sumRangeC N (fun i => sumRangeC (N - i) (fun j => cexpTerm x i * cexpTerm y j)) := by
  induction N with
  | zero => rfl
  | succ M ih =>
    unfold cexpSum; rw [sumRangeC_succ]
    change cexpSum M (x + y) + cexpTerm (x + y) M = _
    rw [ih, cexpTerm_add_eq x y M,
        sumRangeC_succ (n := M) (f := fun i => sumRangeC (M + 1 - i) (fun j => cexpTerm x i * cexpTerm y j)),
        sumRangeC_succ (n := M) (f := fun k => cexpTerm x k * cexpTerm y (M - k))]
    have hlast : sumRangeC (M + 1 - M) (fun j => cexpTerm x M * cexpTerm y j) =
        cexpTerm x M * cexpTerm y (M - M) := by
      have h1 : M + 1 - M = 1 := by omega
      have h0 : M - M = 0 := Nat.sub_self M
      rw [h1, h0, sumRangeC_succ, sumRangeC_zero, EComplex.zero_add]
    rw [hlast, ← EComplex.add_assoc]; congr 1
    rw [← sumRangeC_add]
    exact sumRangeC_congr fun i hi => by
      have hsub : M + 1 - i = (M - i) + 1 := by omega
      rw [hsub, sumRangeC_succ]

private theorem cexpSum_prod_diff_bound (x y : EReal) (N : Nat) :
    ((cexpSum N x * cexpSum N y - cexpSum N (x + y)).re).abs ≤
      expSum (2 * N) x.abs * expSum (2 * N) y.abs - expSum N (x.abs + y.abs) ∧
    ((cexpSum N x * cexpSum N y - cexpSum N (x + y)).im).abs ≤
      expSum (2 * N) x.abs * expSum (2 * N) y.abs - expSum N (x.abs + y.abs) := by
  have hprod : cexpSum N x * cexpSum N y =
      sumRangeC N (fun i => sumRangeC N (fun j => cexpTerm x i * cexpTerm y j)) := by
    unfold cexpSum; rw [← sumRangeC_mul_right]
    exact sumRangeC_congr fun i _ => (sumRangeC_mul_left _ N _).symm
  have hdiff_eq : cexpSum N x * cexpSum N y - cexpSum N (x + y) =
      sumRangeC N (fun i => sumRangeC i (fun j => cexpTerm x i * cexpTerm y (N - i + j))) := by
    rw [hprod, cexpSum_tri_eq]
    have hsplit : sumRangeC N (fun i => sumRangeC N (fun j => cexpTerm x i * cexpTerm y j)) =
        sumRangeC N (fun i => sumRangeC (N - i) (fun j => cexpTerm x i * cexpTerm y j)) +
        sumRangeC N (fun i => sumRangeC i (fun j => cexpTerm x i * cexpTerm y (N - i + j))) := by
      rw [← sumRangeC_add]
      apply sumRangeC_congr; intro i hi
      have hNi : N = (N - i) + i := by omega
      conv => lhs; rw [hNi, sumRangeC_append]
    rw [hsplit, EComplex.add_comm, EComplex.add_sub_cancel]
  -- Compare termwise against `expTerm x.abs i * expTerm y.abs (N - i + j)`
  have hterm_re : ∀ i j, ((cexpTerm x i * cexpTerm y j).re).abs ≤ expTerm x.abs i * expTerm y.abs j := by
    intro i j
    unfold cexpTerm; rw [scale_mul_scale, scale_re, abs_mul, abs_mul]
    have hi : (iPow i * iPow j).re.abs ≤ 1 := by rw [← iPow_add]; exact iPow_re_abs_le (i + j)
    have hnn : (0 : EReal) ≤ (expTerm x i).abs * (expTerm y j).abs :=
      mul_nonneg (abs_nonneg (expTerm x i)) (abs_nonneg (expTerm y j))
    have h1 := mul_le_mul_of_nonneg_left hi hnn
    rw [EReal.mul_one] at h1
    have hax : (expTerm x i).abs = expTerm x.abs i := by
      unfold expTerm; rw [ereal_abs_div (ofNat_pos (natFact_pos i)), ereal_abs_pow]
    have hay : (expTerm y j).abs = expTerm y.abs j := by
      unfold expTerm; rw [ereal_abs_div (ofNat_pos (natFact_pos j)), ereal_abs_pow]
    rw [hax, hay]; rw [hax, hay] at h1; exact h1
  have hterm_im : ∀ i j, ((cexpTerm x i * cexpTerm y j).im).abs ≤ expTerm x.abs i * expTerm y.abs j := by
    intro i j
    unfold cexpTerm; rw [scale_mul_scale, scale_im, abs_mul, abs_mul]
    have hi : (iPow i * iPow j).im.abs ≤ 1 := by rw [← iPow_add]; exact iPow_im_abs_le (i + j)
    have hnn : (0 : EReal) ≤ (expTerm x i).abs * (expTerm y j).abs :=
      mul_nonneg (abs_nonneg (expTerm x i)) (abs_nonneg (expTerm y j))
    have h1 := mul_le_mul_of_nonneg_left hi hnn
    rw [EReal.mul_one] at h1
    have hax : (expTerm x i).abs = expTerm x.abs i := by
      unfold expTerm; rw [ereal_abs_div (ofNat_pos (natFact_pos i)), ereal_abs_pow]
    have hay : (expTerm y j).abs = expTerm y.abs j := by
      unfold expTerm; rw [ereal_abs_div (ofNat_pos (natFact_pos j)), ereal_abs_pow]
    rw [hax, hay]; rw [hax, hay] at h1; exact h1
  have hreal_bd : sumRangeR N (fun i => sumRangeR i (fun j => expTerm x.abs i * expTerm y.abs (N - i + j))) ≤
      expSum (2 * N) x.abs * expSum (2 * N) y.abs - expSum N (x.abs + y.abs) := by
    have hprodR : expSum N x.abs * expSum N y.abs =
        sumRangeR N (fun i => sumRangeR (N - i) (fun j => expTerm x.abs i * expTerm y.abs j)) +
        sumRangeR N (fun i => sumRangeR i (fun j => expTerm x.abs i * expTerm y.abs (N - i + j))) := by
      have hp : expSum N x.abs * expSum N y.abs =
          sumRangeR N (fun i => sumRangeR N (fun j => expTerm x.abs i * expTerm y.abs j)) := by
        unfold expSum; rw [← sumRangeR_mul_right]
        exact sumRangeR_congr fun i _ => (sumRangeR_mul_left _ N _).symm
      rw [hp, ← sumRangeR_add]
      apply sumRangeR_congr; intro i hi
      have hNi : N = (N - i) + i := by omega
      conv => lhs; rw [hNi, sumRangeR_append]
    have htriR : sumRangeR N (fun i => sumRangeR (N - i) (fun j => expTerm x.abs i * expTerm y.abs j)) =
        expSum N (x.abs + y.abs) := by
      -- Prove directly via `cexpSum_tri_eq`? Even shorter: 6-line induction!
      clear hprod hdiff_eq hterm_re hterm_im hprodR
      induction N with
      | zero => rfl
      | succ M ih =>
        unfold expSum; rw [sumRangeR_succ]
        change sumRangeR (M + 1) _ = expSum M (x.abs + y.abs) + expTerm (x.abs + y.abs) M
        rw [← ih, sumRangeR_succ]
        have hadd_term : expTerm (x.abs + y.abs) M =
            sumRangeR (M + 1) (fun k => expTerm x.abs k * expTerm y.abs (M - k)) := by
          unfold expTerm
          rw [binomial_ereal x.abs y.abs M, div_eq_mul_inv, ← sumRangeR_mul_right]
          apply sumRangeR_congr; intro k hk
          have hfact := natChoose_mul_fact (show k ≤ M by omega)
          have hfn_ne : ofNat (natFact M) ≠ (0 : EReal) := (ne_of_lt (ofNat_pos (natFact_pos M))).symm
          have hfp_ne : ofNat (natFact k) ≠ (0 : EReal) := (ne_of_lt (ofNat_pos (natFact_pos k))).symm
          have hfq_ne : ofNat (natFact (M - k)) ≠ (0 : EReal) := (ne_of_lt (ofNat_pos (natFact_pos (M - k)))).symm
          have hmul : ofNat (natChoose M k) * (ofNat (natFact k) * ofNat (natFact (M - k))) = ofNat (natFact M) := by
            rw [← ofNat_mul, ← ofNat_mul, ← Nat.mul_assoc, hfact]
          have h1 := mul_inv_cancel hfn_ne; have h2 := mul_inv_cancel hfp_ne; have h3 := mul_inv_cancel hfq_ne
          have hcoef : ofNat (natChoose M k) * inv (ofNat (natFact M)) =
              inv (ofNat (natFact k)) * inv (ofNat (natFact (M - k))) := by grind
          rw [div_eq_mul_inv, div_eq_mul_inv]; grind
        rw [hadd_term, sumRangeR_succ]
        have hlast : sumRangeR (M + 1 - M) (fun j => expTerm x.abs M * expTerm y.abs j) =
            expTerm x.abs M * expTerm y.abs (M - M) := by
          have h1 : M + 1 - M = 1 := by omega
          have h0 : M - M = 0 := Nat.sub_self M
          rw [h1, h0, sumRangeR_succ, sumRangeR_zero, EReal.zero_add]
        rw [hlast, ← EReal.add_assoc]; congr 1
        rw [← sumRangeR_add]
        exact sumRangeR_congr fun i hi => by
          have hsub : M + 1 - i = (M - i) + 1 := by omega
          rw [hsub, sumRangeR_succ]
    have hmono1 := expSum_abs_mono x (show N ≤ 2 * N by omega)
    have hmono2 := expSum_abs_mono y (show N ≤ 2 * N by omega)
    have hnn1 : 0 ≤ expSum N x.abs := sumRangeR_nonneg fun k _ => div_nonneg (pow_nonneg (abs_nonneg x) _) (ofNat_nonneg _)
    have hnn2 : 0 ≤ expSum (2 * N) y.abs := sumRangeR_nonneg fun k _ => div_nonneg (pow_nonneg (abs_nonneg y) _) (ofNat_nonneg _)
    have hmul_le := mul_le_mul hmono1 hmono2
      (sumRangeR_nonneg fun k _ => div_nonneg (pow_nonneg (abs_nonneg y) _) (ofNat_nonneg _))
      (le_trans hnn1 hmono1)
    rw [htriR] at hprodR; grind
  constructor
  · rw [hdiff_eq, sumRangeC_re]
    refine le_trans (sumRangeR_abs_le N _) (le_trans (sumRangeR_le fun i _ => ?_) hreal_bd)
    rw [sumRangeC_re]
    exact le_trans (sumRangeR_abs_le i _) (sumRangeR_le fun j _ => hterm_re i (N - i + j))
  · rw [hdiff_eq, sumRangeC_im]
    refine le_trans (sumRangeR_abs_le N _) (le_trans (sumRangeR_le fun i _ => ?_) hreal_bd)
    rw [sumRangeC_im]
    exact le_trans (sumRangeR_abs_le i _) (sumRangeR_le fun j _ => hterm_im i (N - i + j))

theorem cexpI_add (x y : EReal) : cexpI (x + y) = cexpI x * cexpI y := by
  -- Show `(cexpSum N x * cexpSum N y) → cexpI x * cexpI y` and `diff → 0`
  have hprod_re : ∀ ε : EReal, 0 < ε → ∃ N : Nat, ∀ n, N ≤ n →
      ((cexpSum n x * cexpSum n y).re - (cexpI x * cexpI y).re).abs ≤ ε := by
    have h1 := lim_mul (ecos_lim x) (ecos_lim y)
    have h2 := lim_mul (esin_lim x) (esin_lim y)
    intro ε hε
    obtain ⟨N1, hN1⟩ := h1 (ε / 2) (div_pos hε (by grind))
    obtain ⟨N2, hN2⟩ := h2 (ε / 2) (div_pos hε (by grind))
    refine ⟨max N1 N2, fun n hn => ?_⟩
    have h1n := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
    have h2n := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
    have heq : (cexpSum n x * cexpSum n y).re - (cexpI x * cexpI y).re =
        ((cexpSum n x).re * (cexpSum n y).re - ecos x * ecos y) -
        ((cexpSum n x).im * (cexpSum n y).im - esin x * esin y) := by
      change ((cexpSum n x).re * (cexpSum n y).re - (cexpSum n x).im * (cexpSum n y).im) -
        (ecos x * ecos y - esin x * esin y) = _; grind
    rw [heq]
    have htri := abs_sub_le ((cexpSum n x).re * (cexpSum n y).re - ecos x * ecos y) 0
      ((cexpSum n x).im * (cexpSum n y).im - esin x * esin y)
    have hsub0 : ∀ a : EReal, (a - 0).abs = a.abs := fun a => congrArg EReal.abs (by grind)
    have h0sub : ∀ a : EReal, (0 - a).abs = a.abs := fun a => by
      have : (0 : EReal) - a = -a := by grind
      rw [this, abs_neg]
    rw [hsub0, h0sub] at htri
    have := half_add_half ε; grind
  have hprod_im : ∀ ε : EReal, 0 < ε → ∃ N : Nat, ∀ n, N ≤ n →
      ((cexpSum n x * cexpSum n y).im - (cexpI x * cexpI y).im).abs ≤ ε := by
    have h1 := lim_mul (ecos_lim x) (esin_lim y)
    have h2 := lim_mul (esin_lim x) (ecos_lim y)
    intro ε hε
    obtain ⟨N1, hN1⟩ := h1 (ε / 2) (div_pos hε (by grind))
    obtain ⟨N2, hN2⟩ := h2 (ε / 2) (div_pos hε (by grind))
    refine ⟨max N1 N2, fun n hn => ?_⟩
    have h1n := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
    have h2n := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
    have heq : (cexpSum n x * cexpSum n y).im - (cexpI x * cexpI y).im =
        ((cexpSum n x).re * (cexpSum n y).im - ecos x * esin y) +
        ((cexpSum n x).im * (cexpSum n y).re - esin x * ecos y) := by
      change ((cexpSum n x).re * (cexpSum n y).im + (cexpSum n x).im * (cexpSum n y).re) -
        (ecos x * esin y + esin x * ecos y) = _; grind
    rw [heq]
    have htri := abs_add_le ((cexpSum n x).re * (cexpSum n y).im - ecos x * esin y)
      ((cexpSum n x).im * (cexpSum n y).re - esin x * ecos y)
    have := half_add_half ε; grind
  have htail_lim : ∀ ε : EReal, 0 < ε → ∃ N : Nat, ∀ n, N ≤ n →
      expSum (2 * n) x.abs * expSum (2 * n) y.abs - expSum n (x.abs + y.abs) ≤ ε := by
    have h2x : ∀ ε : EReal, 0 < ε → ∃ N : Nat, ∀ n, N ≤ n → (expSum (2 * n) x.abs - eexp x.abs).abs ≤ ε := by
      intro ε hε; obtain ⟨N, hN⟩ := eexp_lim x.abs ε hε
      exact ⟨N, fun n hn => hN (2 * n) (by omega)⟩
    have h2y : ∀ ε : EReal, 0 < ε → ∃ N : Nat, ∀ n, N ≤ n → (expSum (2 * n) y.abs - eexp y.abs).abs ≤ ε := by
      intro ε hε; obtain ⟨N, hN⟩ := eexp_lim y.abs ε hε
      exact ⟨N, fun n hn => hN (2 * n) (by omega)⟩
    have hmul := lim_mul h2x h2y
    have hadd := eexp_lim (x.abs + y.abs)
    intro ε hε
    obtain ⟨N1, hN1⟩ := hmul (ε / 2) (div_pos hε (by grind))
    obtain ⟨N2, hN2⟩ := hadd (ε / 2) (div_pos hε (by grind))
    refine ⟨max N1 N2, fun n hn => ?_⟩
    have h1 := abs_le_iff.mp (hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn))
    have h2 := abs_le_iff.mp (hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn))
    have he := eexp_add x.abs y.abs
    have := half_add_half ε; grind
  apply EComplex.ext
  · apply lim_unique (ecos_lim (x + y))
    intro ε hε
    obtain ⟨N1, hN1⟩ := hprod_re (ε / 2) (div_pos hε (by grind))
    obtain ⟨N2, hN2⟩ := htail_lim (ε / 2) (div_pos hε (by grind))
    refine ⟨max N1 N2, fun n hn => ?_⟩
    have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
    have h2 : ((cexpSum n (x + y)).re - (cexpSum n x * cexpSum n y).re).abs ≤ ε / 2 := by
      rw [abs_sub_comm]
      exact le_trans (cexpSum_prod_diff_bound x y n).1 (hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn))
    have htri := abs_sub_le (cexpSum n (x + y)).re (cexpSum n x * cexpSum n y).re (cexpI x * cexpI y).re
    have hhalf := half_add_half ε
    exact le_trans htri (by rw [← hhalf]; exact add_le_add h2 h1)
  · apply lim_unique (esin_lim (x + y))
    intro ε hε
    obtain ⟨N1, hN1⟩ := hprod_im (ε / 2) (div_pos hε (by grind))
    obtain ⟨N2, hN2⟩ := htail_lim (ε / 2) (div_pos hε (by grind))
    refine ⟨max N1 N2, fun n hn => ?_⟩
    have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
    have h2 : ((cexpSum n (x + y)).im - (cexpSum n x * cexpSum n y).im).abs ≤ ε / 2 := by
      rw [abs_sub_comm]
      exact le_trans (cexpSum_prod_diff_bound x y n).2 (hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn))
    have htri := abs_sub_le (cexpSum n (x + y)).im (cexpSum n x * cexpSum n y).im (cexpI x * cexpI y).im
    have hhalf := half_add_half ε
    exact le_trans htri (by rw [← hhalf]; exact add_le_add h2 h1)

theorem ecos_add (x y : EReal) : ecos (x + y) = ecos x * ecos y - esin x * esin y :=
  congrArg EComplex.re (cexpI_add x y)

theorem esin_add (x y : EReal) : esin (x + y) = ecos x * esin y + esin x * ecos y :=
  congrArg EComplex.im (cexpI_add x y)

theorem ecos_sq_add_esin_sq (x : EReal) : ecos x * ecos x + esin x * esin x = 1 := by
  have h := cexpI_add x (-x)
  rw [EReal.add_neg_cancel, cexpI_zero, cexpI_neg, mul_conj] at h
  have hre := congrArg EComplex.re h
  exact hre.symm

theorem cexpI_normSq (x : EReal) : normSq (cexpI x) = 1 := ecos_sq_add_esin_sq x

theorem ecos_abs_le_one (x : EReal) : (ecos x).abs ≤ 1 := by
  have h := ecos_sq_add_esin_sq x
  have h2 := sq_nonneg (esin x)
  have hsq : ecos x * ecos x ≤ 1 := by grind
  have hab : (ecos x).abs * (ecos x).abs ≤ 1 := by
    rw [← abs_mul, abs_of_nonneg (sq_nonneg (ecos x))]; exact hsq
  exact Classical.byContradiction fun hgt => by
    have hlt : 1 < (ecos x).abs := not_le.mp hgt
    have hm := mul_lt_mul_of_pos_right hlt (lt_trans zero_lt_one hlt)
    have hm2 := mul_lt_mul_of_pos_left hlt zero_lt_one
    have := lt_trans hm2 hm; grind

theorem esin_abs_le_one (x : EReal) : (esin x).abs ≤ 1 := by
  have h := ecos_sq_add_esin_sq x
  have h2 := sq_nonneg (ecos x)
  have hsq : esin x * esin x ≤ 1 := by grind
  have hab : (esin x).abs * (esin x).abs ≤ 1 := by
    rw [← abs_mul, abs_of_nonneg (sq_nonneg (esin x))]; exact hsq
  exact Classical.byContradiction fun hgt => by
    have hlt : 1 < (esin x).abs := not_le.mp hgt
    have hm := mul_lt_mul_of_pos_right hlt (lt_trans zero_lt_one hlt)
    have hm2 := mul_lt_mul_of_pos_left hlt zero_lt_one
    have := lt_trans hm2 hm; grind

theorem ecos_sub_ecos (x y : EReal) :
    ecos y - ecos x = -2 * esin ((x + y) / 2) * esin ((y - x) / 2) := by
  have h2ne : (2 : EReal) ≠ 0 := by grind
  have h2c := mul_inv_cancel h2ne
  have hx : x = (x + y) / 2 - (y - x) / 2 := by
    simp only [div_eq_mul_inv]; grind
  have hy : y = (x + y) / 2 + (y - x) / 2 := by
    simp only [div_eq_mul_inv]; grind
  conv => lhs; rw [hy, hx]
  have hsub : (x + y) / 2 - (y - x) / 2 = (x + y) / 2 + -((y - x) / 2) := rfl
  rw [hsub, ecos_add, ecos_add, ecos_neg, esin_neg]; grind

theorem ecos_double (x : EReal) : ecos (2 * x) = 1 - 2 * (esin x * esin x) := by
  have h2x : 2 * x = x + x := by grind
  rw [h2x, ecos_add]
  have h1 := ecos_sq_add_esin_sq x; grind

theorem cexpI_nat_mul (k : Nat) (x : EReal) : cexpI (ofNat k * x) = (cexpI x) ^ k := by
  induction k with
  | zero => rw [ofNat_zero, EReal.zero_mul, cexpI_zero, pow_zero]
  | succ k ih =>
    rw [ofNat_add, ofNat_one, EReal.add_mul, EReal.one_mul, cexpI_add, ih, pow_succ]

/-! ### Part 4: Alternating-Series Bounds on `[0, 2]` and the Constant `epi` (`π`) -/

private theorem cexpSum_re_even (x : EReal) (K : Nat) :
    (cexpSum (2 * K) x).re =
    sumRangeR K (fun j => (if j % 2 = 0 then 1 else -1) * expTerm x (2 * j)) := by
  induction K with
  | zero => rfl
  | succ K ih =>
    have h2K : 2 * (K + 1) = 2 * K + 1 + 1 := by omega
    rw [h2K]
    unfold cexpSum
    rw [sumRangeC_succ, sumRangeC_succ, add_re, add_re]
    change (cexpSum (2 * K) x).re + (cexpTerm x (2 * K)).re + (cexpTerm x (2 * K + 1)).re = _
    rw [ih, sumRangeR_succ]
    have hodd : (cexpTerm x (2 * K + 1)).re = 0 := by
      unfold cexpTerm iPow; rw [scale_re]
      rcases (show (2 * K + 1) % 4 = 1 ∨ (2 * K + 1) % 4 = 3 by omega) with h | h <;>
      · rw [h]; change _ * (0 : EReal) = 0; exact EReal.mul_zero _
    have heven : (cexpTerm x (2 * K)).re = (if K % 2 = 0 then 1 else -1) * expTerm x (2 * K) := by
      unfold cexpTerm iPow; rw [scale_re]
      by_cases hK : K % 2 = 0
      · have h4 : (2 * K) % 4 = 0 := by omega
        rw [h4]; simp only [hK, ↓reduceIte]; change expTerm x (2 * K) * 1 = 1 * expTerm x (2 * K); grind
      · have h4 : (2 * K) % 4 = 2 := by omega
        rw [h4]; simp only [hK, ↓reduceIte]; change expTerm x (2 * K) * (-1) = (-1) * expTerm x (2 * K); grind
    rw [hodd, heven]; grind

private theorem cexpSum_im_even (x : EReal) (K : Nat) :
    (cexpSum (2 * K) x).im =
    sumRangeR K (fun j => (if j % 2 = 0 then 1 else -1) * expTerm x (2 * j + 1)) := by
  induction K with
  | zero => rfl
  | succ K ih =>
    have h2K : 2 * (K + 1) = 2 * K + 1 + 1 := by omega
    rw [h2K]
    unfold cexpSum
    rw [sumRangeC_succ, sumRangeC_succ, add_im, add_im]
    change (cexpSum (2 * K) x).im + (cexpTerm x (2 * K)).im + (cexpTerm x (2 * K + 1)).im = _
    rw [ih, sumRangeR_succ]
    have heven : (cexpTerm x (2 * K)).im = 0 := by
      unfold cexpTerm iPow; rw [scale_im]
      rcases (show (2 * K) % 4 = 0 ∨ (2 * K) % 4 = 2 by omega) with h | h <;>
      · rw [h]; change _ * (0 : EReal) = 0; exact EReal.mul_zero _
    have hodd : (cexpTerm x (2 * K + 1)).im = (if K % 2 = 0 then 1 else -1) * expTerm x (2 * K + 1) := by
      unfold cexpTerm iPow; rw [scale_im]
      by_cases hK : K % 2 = 0
      · have h4 : (2 * K + 1) % 4 = 1 := by omega
        rw [h4]; simp only [hK, ↓reduceIte]; change expTerm x (2 * K + 1) * 1 = 1 * expTerm x (2 * K + 1); grind
      · have h4 : (2 * K + 1) % 4 = 3 := by omega
        rw [h4]; simp only [hK, ↓reduceIte]; change expTerm x (2 * K + 1) * (-1) = (-1) * expTerm x (2 * K + 1); grind
    rw [heven, hodd]; grind

private theorem expTerm_step2_le {x : EReal} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) {m : Nat} (hm : 2 ≤ m) :
    expTerm x (m + 2) ≤ expTerm x m := by
  unfold expTerm
  have hfact : natFact (m + 2) = (m + 2) * (m + 1) * natFact m := by
    change (m + 2) * ((m + 1) * natFact m) = (m + 2) * (m + 1) * natFact m
    rw [Nat.mul_assoc]
  have h12 : 12 ≤ (m + 2) * (m + 1) := by
    have := Nat.mul_le_mul (show 4 ≤ m + 2 by omega) (show 3 ≤ m + 1 by omega); omega
  have hxsq : x * x ≤ 4 := by
    have := mul_le_mul hx2 hx2 hx0 (by grind : (0 : EReal) ≤ 2); grind
  have hpow : x ^ (m + 2) = x ^ m * (x * x) := by
    change (x ^ m * x) * x = x ^ m * (x * x); grind
  have hfn_pos : (0 : EReal) < ofNat (natFact m) := ofNat_pos (natFact_pos m)
  have hfm2_pos : (0 : EReal) < ofNat (natFact (m + 2)) := ofNat_pos (natFact_pos (m + 2))
  have hm_pos : (0 : EReal) < ofNat ((m + 2) * (m + 1)) := ofNat_pos (by omega)
  have h12R : (4 : EReal) ≤ ofNat ((m + 2) * (m + 1)) := by
    have : (4 : EReal) = ofNat 4 := rfl
    rw [this]; exact ofNat_le_iff.mpr (by omega)
  have hnum : x ^ m * (x * x) ≤ x ^ m * ofNat ((m + 2) * (m + 1)) :=
    mul_le_mul_of_nonneg_left (le_trans hxsq h12R) (pow_nonneg hx0 m)
  rw [hpow, div_le_iff hfm2_pos]
  have hR : x ^ m / ofNat (natFact m) * ofNat (natFact (m + 2)) =
      x ^ m * ofNat ((m + 2) * (m + 1)) := by
    rw [hfact, ofNat_mul, div_eq_mul_inv]
    have hcan := mul_inv_cancel (ne_of_lt hfn_pos).symm
    grind
  rwa [hR]

/-- Pairwise tail bound for alternating sums `∑_{j < 2*P} (-1)^j a_j`:
    if `a (2*i + 1) ≤ a (2*i)` for all `i < P`, then `0 ≤ ∑_{j < 2*P} (-1)^j a_j`. -/
private theorem alt_sum_even_nonneg (P : Nat) (a : Nat → EReal)
    (hdec : ∀ i, i < P → a (2 * i + 1) ≤ a (2 * i)) :
    0 ≤ sumRangeR (2 * P) (fun j => (if j % 2 = 0 then 1 else -1) * a j) := by
  induction P with
  | zero => rw [Nat.mul_zero, sumRangeR_zero]; exact le_refl 0
  | succ P ih =>
    have h2 : 2 * (P + 1) = 2 * P + 1 + 1 := by omega
    rw [h2, sumRangeR_succ, sumRangeR_succ]
    have he : (2 * P) % 2 = 0 := by omega
    have ho : (2 * P + 1) % 2 ≠ 0 := by omega
    simp only [he, ho, ↓reduceIte]
    have hih := ih (fun i hi => hdec i (by omega))
    have hd := hdec P (by omega)
    grind

theorem esin_ge_cubic {x : EReal} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) :
    x - x * x * x / 6 ≤ esin x := by
  apply ge_of_eventually_ge (esin_lim x)
  intro N0
  let P := N0 + 2
  refine ⟨2 * (2 + 2 * P), by omega, ?_⟩
  rw [cexpSum_im_even, sumRangeR_append]
  have hhead : sumRangeR 2 (fun j => (if j % 2 = 0 then 1 else -1) * expTerm x (2 * j + 1)) =
      x - x * x * x / 6 := by
    rw [sumRangeR_succ, sumRangeR_succ, sumRangeR_zero, EReal.zero_add]
    simp only [Nat.zero_mod, ↓reduceIte, show (1 : Nat) % 2 ≠ 0 by decide]
    unfold expTerm
    have h1 : x ^ 1 / ofNat (natFact 1) = x := by
      change (1 * x) / 1 = x; rw [EReal.one_mul, div_eq_mul_inv, ereal_inv_one, EReal.mul_one]
    have h3 : x ^ 3 / ofNat (natFact 3) = x * x * x / 6 := by
      change (((1 * x) * x) * x) / 6 = x * x * x / 6; rw [EReal.one_mul]
    rw [h1, h3]; grind
  rw [hhead]
  have htail_eq : sumRangeR (2 * P) (fun j => (if (2 + j) % 2 = 0 then 1 else -1) * expTerm x (2 * (2 + j) + 1)) =
      sumRangeR (2 * P) (fun j => (if j % 2 = 0 then 1 else -1) * expTerm x (2 * (2 + j) + 1)) := by
    apply sumRangeR_congr; intro j _
    have hmod : (2 + j) % 2 = j % 2 := by omega
    rw [hmod]
  rw [htail_eq]
  have htail_nn := alt_sum_even_nonneg P (fun j => expTerm x (2 * (2 + j) + 1)) (fun i _ => by
    have hidx : 2 * (2 + (2 * i + 1)) + 1 = (2 * (2 + 2 * i) + 1) + 2 := by omega
    rw [hidx]; exact expTerm_step2_le hx0 hx2 (by omega))
  grind

theorem esin_le_self {x : EReal} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) :
    esin x ≤ x := by
  apply lim_le_of_eventually_le (esin_lim x)
  intro N0
  let P := N0 + 2
  refine ⟨2 * (1 + 2 * P), by omega, ?_⟩
  rw [cexpSum_im_even, sumRangeR_append]
  have hhead : sumRangeR 1 (fun j => (if j % 2 = 0 then 1 else -1) * expTerm x (2 * j + 1)) = x := by
    rw [sumRangeR_succ, sumRangeR_zero, EReal.zero_add]
    simp only [Nat.zero_mod, ↓reduceIte]
    unfold expTerm; change 1 * ((1 * x) / 1) = x
    rw [EReal.one_mul, EReal.one_mul, div_eq_mul_inv, ereal_inv_one, EReal.mul_one]
  rw [hhead]
  have htail_eq : sumRangeR (2 * P) (fun j => (if (1 + j) % 2 = 0 then 1 else -1) * expTerm x (2 * (1 + j) + 1)) =
      -(sumRangeR (2 * P) (fun j => (if j % 2 = 0 then 1 else -1) * expTerm x (2 * (1 + j) + 1))) := by
    rw [← sumRangeR_neg]
    apply sumRangeR_congr; intro j _
    by_cases hj : j % 2 = 0
    · have hj1 : (1 + j) % 2 ≠ 0 := by omega
      simp only [hj, hj1, ↓reduceIte]; grind
    · have hj1 : (1 + j) % 2 = 0 := by omega
      simp only [hj, hj1, ↓reduceIte]; grind
  rw [htail_eq]
  have htail_nn := alt_sum_even_nonneg P (fun j => expTerm x (2 * (1 + j) + 1)) (fun i _ => by
    have hidx : 2 * (1 + (2 * i + 1)) + 1 = (2 * (1 + 2 * i) + 1) + 2 := by omega
    rw [hidx]; exact expTerm_step2_le hx0 hx2 (by omega))
  grind

theorem esin_ge_third {x : EReal} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) :
    x / 3 ≤ esin x := by
  have h1 := esin_ge_cubic hx0 hx2
  have hxsq : x * x ≤ 4 := by
    have := mul_le_mul hx2 hx2 hx0 (by grind : (0 : EReal) ≤ 2); grind
  have hcub : x * x * x ≤ 4 * x := by
    have := mul_le_mul_of_nonneg_left hxsq hx0; grind
  have hdiv : x * x * x / 6 ≤ (4 * x) / 6 := div_le_div_of_nonneg_right hcub (by grind)
  have h23 : x - (4 * x) / 6 = x / 3 := by
    have h6 := mul_inv_cancel (x := (6 : EReal)) (by grind)
    have h3 := mul_inv_cancel (x := (3 : EReal)) (by grind)
    have h6eq : (x - (4 * x) * inv 6) * 6 = (x * inv 3) * 6 := by
      have hL : (x - (4 * x) * inv 6) * 6 = 2 * x := by
        rw [EReal.sub_mul]; grind
      have hR : (x * inv 3) * 6 = 2 * x := by
        have h36 : (6 : EReal) = 3 * 2 := by grind
        rw [h36]; grind
      rw [hL, hR]
    have hmul := congrArg (fun t => t * inv 6) h6eq
    simp only [div_eq_mul_inv]; grind
  grind

theorem ecos_le_quartic {x : EReal} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) :
    ecos x ≤ 1 - x * x / 2 + x * x * x * x / 24 := by
  apply lim_le_of_eventually_le (ecos_lim x)
  intro N0
  let P := N0 + 2
  refine ⟨2 * (3 + 2 * P), by omega, ?_⟩
  rw [cexpSum_re_even, sumRangeR_append]
  have hhead : sumRangeR 3 (fun j => (if j % 2 = 0 then 1 else -1) * expTerm x (2 * j)) =
      1 - x * x / 2 + x * x * x * x / 24 := by
    rw [sumRangeR_succ, sumRangeR_succ, sumRangeR_succ, sumRangeR_zero, EReal.zero_add]
    simp only [↓reduceIte, show (1 : Nat) % 2 ≠ 0 by decide, show (2 : Nat) % 2 = 0 by decide]
    unfold expTerm
    have h0 : x ^ 0 / ofNat (natFact 0) = 1 := by change (1 : EReal) / 1 = 1; exact div_self (by grind)
    have h2 : x ^ 2 / ofNat (natFact 2) = x * x / 2 := by change ((1 * x) * x) / 2 = x * x / 2; rw [EReal.one_mul]
    have h4 : x ^ 4 / ofNat (natFact 4) = x * x * x * x / 24 := by
      change ((((1 * x) * x) * x) * x) / 24 = x * x * x * x / 24; rw [EReal.one_mul]
    rw [h0, h2, h4]; grind
  rw [hhead]
  have htail_eq : sumRangeR (2 * P) (fun j => (if (3 + j) % 2 = 0 then 1 else -1) * expTerm x (2 * (3 + j))) =
      -(sumRangeR (2 * P) (fun j => (if j % 2 = 0 then 1 else -1) * expTerm x (2 * (3 + j)))) := by
    rw [← sumRangeR_neg]
    apply sumRangeR_congr; intro j _
    by_cases hj : j % 2 = 0
    · have hj1 : (3 + j) % 2 ≠ 0 := by omega
      simp only [hj, hj1, ↓reduceIte]; grind
    · have hj1 : (3 + j) % 2 = 0 := by omega
      simp only [hj, hj1, ↓reduceIte]; grind
  rw [htail_eq]
  have htail_nn := alt_sum_even_nonneg P (fun j => expTerm x (2 * (3 + j))) (fun i _ => by
    have hidx : 2 * (3 + (2 * i + 1)) = 2 * (3 + 2 * i) + 2 := by omega
    rw [hidx]; exact expTerm_step2_le hx0 hx2 (by omega))
  grind

theorem ecos_ge_sextic {x : EReal} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) :
    1 - x * x / 2 + x * x * x * x / 24 - x * x * x * x * x * x / 720 ≤ ecos x := by
  apply ge_of_eventually_ge (ecos_lim x)
  intro N0
  let P := N0 + 2
  refine ⟨2 * (4 + 2 * P), by omega, ?_⟩
  rw [cexpSum_re_even, sumRangeR_append]
  have hhead : sumRangeR 4 (fun j => (if j % 2 = 0 then 1 else -1) * expTerm x (2 * j)) =
      1 - x * x / 2 + x * x * x * x / 24 - x * x * x * x * x * x / 720 := by
    rw [sumRangeR_succ, sumRangeR_succ, sumRangeR_succ, sumRangeR_succ, sumRangeR_zero, EReal.zero_add]
    simp only [↓reduceIte, show (1 : Nat) % 2 ≠ 0 by decide,
               show (2 : Nat) % 2 = 0 by decide]
    unfold expTerm
    have h0 : x ^ 0 / ofNat (natFact 0) = 1 := by change (1 : EReal) / 1 = 1; exact div_self (by grind)
    have h2 : x ^ 2 / ofNat (natFact 2) = x * x / 2 := by change ((1 * x) * x) / 2 = x * x / 2; rw [EReal.one_mul]
    have h4 : x ^ 4 / ofNat (natFact 4) = x * x * x * x / 24 := by
      change ((((1 * x) * x) * x) * x) / 24 = x * x * x * x / 24; rw [EReal.one_mul]
    have h6 : x ^ 6 / ofNat (natFact 6) = x * x * x * x * x * x / 720 := by
      change ((((((1 * x) * x) * x) * x) * x) * x) / 720 = x * x * x * x * x * x / 720; rw [EReal.one_mul]
    rw [h0, h2, h4, h6]; grind
  rw [hhead]
  have htail_eq : sumRangeR (2 * P) (fun j => (if (4 + j) % 2 = 0 then 1 else -1) * expTerm x (2 * (4 + j))) =
      sumRangeR (2 * P) (fun j => (if j % 2 = 0 then 1 else -1) * expTerm x (2 * (4 + j))) := by
    apply sumRangeR_congr; intro j _
    have hmod : (4 + j) % 2 = j % 2 := by omega
    rw [hmod]
  rw [htail_eq]
  have htail_nn := alt_sum_even_nonneg P (fun j => expTerm x (2 * (4 + j))) (fun i _ => by
    have hidx : 2 * (4 + (2 * i + 1)) = 2 * (4 + 2 * i) + 2 := by omega
    rw [hidx]; exact expTerm_step2_le hx0 hx2 (by omega))
  grind

theorem ecos_lipschitz_le {x y : EReal} (hxy : x ≤ y) (hdiff : y - x ≤ 4) :
    (ecos y - ecos x).abs ≤ y - x := by
  rw [ecos_sub_ecos]
  have hhalf_nn : 0 ≤ (y - x) / 2 := div_nonneg (sub_nonneg.mpr hxy) (by grind)
  have hhalf_le2 : (y - x) / 2 ≤ 2 := by
    rw [div_le_iff (by grind : (0 : EReal) < 2)]; grind
  have hsin_le := esin_le_self hhalf_nn hhalf_le2
  have hsin_nn := le_trans (div_nonneg hhalf_nn (by grind : (0 : EReal) ≤ 3)) (esin_ge_third hhalf_nn hhalf_le2)
  rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by grind : (0 : EReal) ≤ 2), abs_of_nonneg hsin_nn]
  have h1 := mul_le_mul (esin_abs_le_one ((x + y) / 2)) hsin_le hsin_nn (by grind : (0 : EReal) ≤ 1)
  have h2 := mul_le_mul_of_nonneg_left h1 (by grind : (0 : EReal) ≤ 2)
  have hcancel : 2 * (1 * ((y - x) / 2)) = y - x := by
    have := half_add_half (y - x); grind
  grind

theorem ecos_three_halves_pos : (0 : EReal) < ecos ((3 : EReal) / 2) := by
  have hx0 : (0 : EReal) ≤ (3 : EReal) / 2 := div_nonneg (by grind) (by grind)
  have hx2 : (3 : EReal) / 2 ≤ 2 := by rw [div_le_iff (by grind : (0 : EReal) < 2)]; grind
  have hge := ecos_ge_sextic hx0 hx2
  have hval : (0 : EReal) < 1 - ((3 : EReal) / 2) * ((3 : EReal) / 2) / 2 +
      ((3 : EReal) / 2) * ((3 : EReal) / 2) * ((3 : EReal) / 2) * ((3 : EReal) / 2) / 24 -
      ((3 : EReal) / 2) * ((3 : EReal) / 2) * ((3 : EReal) / 2) * ((3 : EReal) / 2) *
        ((3 : EReal) / 2) * ((3 : EReal) / 2) / 720 := by
    have h2 := mul_inv_cancel (x := (2 : EReal)) (by grind)
    have h24 := mul_inv_cancel (x := (24 : EReal)) (by grind)
    have h720 := mul_inv_cancel (x := (720 : EReal)) (by grind)
    simp only [div_eq_mul_inv]
    -- Multiply by 46080 = 64 * 720: 46080 - 51840 + 9720 - 729 = 3231 > 0
    have hmul : (0 : EReal) < (1 - 3 * inv 2 * (3 * inv 2) * inv 2 +
        3 * inv 2 * (3 * inv 2) * (3 * inv 2) * (3 * inv 2) * inv 24 -
        3 * inv 2 * (3 * inv 2) * (3 * inv 2) * (3 * inv 2) * (3 * inv 2) * (3 * inv 2) * inv 720) * 46080 := by
      have hcalc : (1 - 3 * inv 2 * (3 * inv 2) * inv 2 +
          3 * inv 2 * (3 * inv 2) * (3 * inv 2) * (3 * inv 2) * inv 24 -
          3 * inv 2 * (3 * inv 2) * (3 * inv 2) * (3 * inv 2) * (3 * inv 2) * (3 * inv 2) * inv 720) * 46080 =
          3231 := by
        rw [EReal.sub_mul, EReal.add_mul, EReal.sub_mul]
        have ht1 : (3 * inv 2 * (3 * inv 2) * inv 2) * 46080 = 51840 := by grind
        have ht2 : (3 * inv 2 * (3 * inv 2) * (3 * inv 2) * (3 * inv 2) * inv 24) * 46080 = 9720 := by grind
        have ht3 : (3 * inv 2 * (3 * inv 2) * (3 * inv 2) * (3 * inv 2) * (3 * inv 2) * (3 * inv 2) * inv 720) * 46080 = 729 := by grind
        rw [ht1, ht2, ht3]; grind
      rw [hcalc]; grind
    have hinv := inv_pos (by grind : (0 : EReal) < 46080)
    have hm := mul_lt_mul_of_pos_right hmul hinv
    have hc := mul_inv_cancel (x := (46080 : EReal)) (by grind)
    grind
  exact lt_of_lt_of_le hval hge

theorem ecos_two_neg : ecos 2 < 0 := by
  have hle := ecos_le_quartic (by grind : (0 : EReal) ≤ 2) (le_refl 2)
  have hval : (1 : EReal) - 2 * 2 / 2 + 2 * 2 * 2 * 2 / 24 < 0 := by
    have h2 := mul_inv_cancel (x := (2 : EReal)) (by grind)
    have h24 := mul_inv_cancel (x := (24 : EReal)) (by grind)
    simp only [div_eq_mul_inv]; grind
  exact lt_of_le_of_lt hle hval

/-- Existence of the unique root `π / 2 ∈ (3/2, 2)` of `ecos` via exact bisection. -/
theorem exists_epiHalf : ∃ p : EReal, (3 : EReal) / 2 < p ∧ p < 2 ∧ ecos p = 0 := by
  let step : EReal × EReal → EReal × EReal := fun ab =>
    @ite _ (0 ≤ ecos ((ab.1 + ab.2) / 2)) (Classical.propDecidable _)
      ((ab.1 + ab.2) / 2, ab.2) (ab.1, (ab.1 + ab.2) / 2)
  let seq : Nat → EReal × EReal := fun n => Nat.rec ((3 : EReal) / 2, (2 : EReal)) (fun _ p => step p) n
  have hinv : ∀ n, (3 : EReal) / 2 ≤ (seq n).1 ∧ (seq n).1 ≤ (seq n).2 ∧ (seq n).2 ≤ 2 ∧
      0 ≤ ecos (seq n).1 ∧ ecos (seq n).2 ≤ 0 ∧
      (seq n).2 - (seq n).1 = ((1 : EReal) / 2) * ((1 : EReal) / 2) ^ n := by
    intro n
    induction n with
    | zero =>
      refine ⟨le_refl _, ?_, le_refl _, le_of_lt ecos_three_halves_pos, le_of_lt ecos_two_neg, ?_⟩
      · change (3 : EReal) / 2 ≤ 2; rw [div_le_iff (by grind : (0 : EReal) < 2)]; grind
      · change 2 - 3 / 2 = (1 / 2) * 1
        have h2 := mul_inv_cancel (x := (2 : EReal)) (by grind)
        simp only [div_eq_mul_inv]; grind
    | succ n ih =>
      obtain ⟨ha0, hab, hb2, hea, heb, hlen⟩ := ih
      change (3 : EReal) / 2 ≤ (step (seq n)).1 ∧ (step (seq n)).1 ≤ (step (seq n)).2 ∧
        (step (seq n)).2 ≤ 2 ∧ 0 ≤ ecos (step (seq n)).1 ∧ ecos (step (seq n)).2 ≤ 0 ∧
        (step (seq n)).2 - (step (seq n)).1 = ((1 : EReal) / 2) * ((1 : EReal) / 2) ^ (n + 1)
      dsimp only [step]
      obtain ⟨hm1, hm2, hmr, hml⟩ := mid_bounds hab
      have hlen2 : ((seq n).2 - (seq n).1) / 2 = ((1 : EReal) / 2) * ((1 : EReal) / 2) ^ (n + 1) := by
        rw [hlen]
        change (((1 : EReal) / 2) * ((1 : EReal) / 2) ^ n) / 2 =
          ((1 : EReal) / 2) * (((1 : EReal) / 2) ^ n * ((1 : EReal) / 2))
        simp only [div_eq_mul_inv]; grind
      by_cases hc : 0 ≤ ecos (((seq n).1 + (seq n).2) / 2)
      · have hstep : @ite _ (0 ≤ ecos (((seq n).1 + (seq n).2) / 2)) (Classical.propDecidable _)
            (((seq n).1 + (seq n).2) / 2, (seq n).2) ((seq n).1, ((seq n).1 + (seq n).2) / 2) =
            (((seq n).1 + (seq n).2) / 2, (seq n).2) := by
          simp only [hc, ↓reduceIte]
        rw [hstep]
        exact ⟨le_trans ha0 hm1, hm2, hb2, hc, heb, hmr.trans hlen2⟩
      · have hstep : @ite _ (0 ≤ ecos (((seq n).1 + (seq n).2) / 2)) (Classical.propDecidable _)
            (((seq n).1 + (seq n).2) / 2, (seq n).2) ((seq n).1, ((seq n).1 + (seq n).2) / 2) =
            ((seq n).1, ((seq n).1 + (seq n).2) / 2) := by
          simp only [hc, ↓reduceIte]
        rw [hstep]
        have hlt : ecos (((seq n).1 + (seq n).2) / 2) ≤ 0 := le_of_lt (not_le.mp hc)
        exact ⟨ha0, hm1, le_trans hm2 hb2, hea, hlt, hml.trans hlen2⟩
  have hmono_a : ∀ m n, m ≤ n → (seq m).1 ≤ (seq n).1 := by
    intro m n hmn; obtain ⟨k, rfl⟩ : ∃ k, n = m + k := ⟨n - m, by omega⟩
    clear hmn
    induction k with
    | zero => rw [Nat.add_zero]; exact le_refl _
    | succ k ih =>
      rw [← Nat.add_assoc]; refine le_trans ih ?_
      change (seq (m + k)).1 ≤ (step (seq (m + k))).1
      dsimp only [step]
      by_cases hc : 0 ≤ ecos (((seq (m + k)).1 + (seq (m + k)).2) / 2)
      · simp only [hc, ↓reduceIte]
        exact (mid_bounds (hinv (m + k)).2.1).1
      · simp only [hc, ↓reduceIte]; exact le_refl _
  have hanti_b : ∀ m n, m ≤ n → (seq n).2 ≤ (seq m).2 := by
    intro m n hmn; obtain ⟨k, rfl⟩ : ∃ k, n = m + k := ⟨n - m, by omega⟩
    clear hmn
    induction k with
    | zero => rw [Nat.add_zero]; exact le_refl _
    | succ k ih =>
      rw [← Nat.add_assoc]; refine le_trans ?_ ih
      change (step (seq (m + k))).2 ≤ (seq (m + k)).2
      dsimp only [step]
      by_cases hc : 0 ≤ ecos (((seq (m + k)).1 + (seq (m + k)).2) / 2)
      · simp only [hc, ↓reduceIte]; exact le_refl _
      · simp only [hc, ↓reduceIte]
        exact (mid_bounds (hinv (m + k)).2.1).2.1
  have hhalf_le : ∀ i : Nat, ((1 : EReal) / 2) * ((1 : EReal) / 2) ^ i ≤ ((1 : EReal) / 2) ^ i := fun i => by
    have hnn := pow_nonneg (div_nonneg (by grind : (0 : EReal) ≤ 1) (by grind : (0 : EReal) ≤ 2)) i
    have h12 : (1 : EReal) / 2 ≤ 1 := by rw [div_le_iff (by grind : (0 : EReal) < 2)]; grind
    have hm := mul_le_mul_of_nonneg_right h12 hnn
    rwa [EReal.one_mul] at hm
  have hcauchy : ∀ ε : EReal, 0 < ε → ∃ N : Nat, ∀ m n, N ≤ m → N ≤ n →
      ((seq m).1 - (seq n).1).abs ≤ ε := by
    intro ε hε
    obtain ⟨k, hk, hklt⟩ := exists_invNat_lt hε
    refine ⟨k, fun m n hm hn => ?_⟩
    have hbd : ∀ i j, k ≤ i → i ≤ j → ((seq j).1 - (seq i).1).abs ≤ ε := by
      intro i j hi hij
      have hge := hmono_a i j hij
      have hle : (seq j).1 ≤ (seq i).2 := le_trans (hinv j).2.1 (hanti_b i j hij)
      rw [abs_of_nonneg (sub_nonneg.mpr hge)]
      have hdiff1 : (seq j).1 - (seq i).1 ≤ (seq i).2 - (seq i).1 := by grind
      have hdiff2 : (seq i).2 - (seq i).1 ≤ ((1 : EReal) / 2) ^ i := by
        rw [(hinv i).2.2.2.2.2]; exact hhalf_le i
      have hpow : ((1 : EReal) / 2) ^ i ≤ ofRat (invNatQ k) :=
        le_trans (half_pow_le_inv_nat i) (ofRat_le_iff.mpr (rat_invNatQ_anti hk (by omega)))
      exact le_trans hdiff1 (le_trans hdiff2 (le_trans hpow (le_of_lt hklt)))
    rcases Nat.le_total m n with hmn | hnm
    · rw [abs_sub_comm]; exact hbd m n hm hmn
    · exact hbd n m hn hnm
  obtain ⟨p, hp⟩ := cauchy_complete (fun n => (seq n).1) hcauchy
  have hpa : ∀ n, (seq n).1 ≤ p := fun n =>
    ge_of_eventually_ge hp (fun N0 => ⟨max N0 n, Nat.le_max_left _ _, hmono_a n _ (Nat.le_max_right _ _)⟩)
  have hpb : ∀ n, p ≤ (seq n).2 := fun n =>
    lim_le_of_eventually_le hp (fun N0 => ⟨max N0 n, Nat.le_max_left _ _,
      le_trans (hinv _).2.1 (hanti_b n _ (Nat.le_max_right _ _))⟩)
  have hp_eq : ecos p = 0 := by
    have hle0 : ecos p ≤ 0 := by
      apply le_of_forall_pos_le_add; intro ε hε
      obtain ⟨k, hk, hklt⟩ := exists_invNat_lt hε
      have hlip := ecos_lipschitz_le (hpb k) (by
        have ha1 := (hinv k).1; have hb2 := (hinv k).2.2.1; have hpk := hpa k
        have h32 : (0 : EReal) ≤ (3 : EReal) / 2 := div_nonneg (by grind) (by grind)
        grind)
      have hdiff : (seq k).2 - p ≤ ((1 : EReal) / 2) ^ k := by
        have h1 : (seq k).2 - p ≤ (seq k).2 - (seq k).1 := by have := hpa k; grind
        exact le_trans h1 (by rw [(hinv k).2.2.2.2.2]; exact hhalf_le k)
      have hpow : ((1 : EReal) / 2) ^ k ≤ ofRat (invNatQ k) :=
        le_trans (half_pow_le_inv_nat k) (ofRat_le_iff.mpr (rat_invNatQ_anti hk (by omega)))
      have hab := abs_le_iff.mp hlip
      have hbk := (hinv k).2.2.2.2.1
      have hbd := le_trans hdiff (le_trans hpow (le_of_lt hklt))
      grind
    have hge0 : 0 ≤ ecos p := by
      apply le_of_forall_pos_le_add; intro ε hε
      obtain ⟨k, hk, hklt⟩ := exists_invNat_lt hε
      have hlip := ecos_lipschitz_le (hpa k) (by
        have ha1 := (hinv k).1; have hb2 := (hinv k).2.2.1; have hpk := hpb k
        have h32 : (0 : EReal) ≤ (3 : EReal) / 2 := div_nonneg (by grind) (by grind)
        grind)
      have hdiff : p - (seq k).1 ≤ ((1 : EReal) / 2) ^ k := by
        have h1 : p - (seq k).1 ≤ (seq k).2 - (seq k).1 := by have := hpb k; grind
        exact le_trans h1 (by rw [(hinv k).2.2.2.2.2]; exact hhalf_le k)
      have hpow : ((1 : EReal) / 2) ^ k ≤ ofRat (invNatQ k) :=
        le_trans (half_pow_le_inv_nat k) (ofRat_le_iff.mpr (rat_invNatQ_anti hk (by omega)))
      have hab := abs_le_iff.mp hlip
      have hak := (hinv k).2.2.2.1
      have hbd := le_trans hdiff (le_trans hpow (le_of_lt hklt))
      grind
    exact le_antisymm hle0 hge0
  have hge32 : (3 : EReal) / 2 ≤ p := hpa 0
  have hle2 : p ≤ 2 := hpb 0
  have hne1 : p ≠ (3 : EReal) / 2 := fun h => by
    rw [h] at hp_eq; have := ecos_three_halves_pos; rw [hp_eq] at this; exact lt_irrefl _ this
  have hne2 : p ≠ 2 := fun h => by
    rw [h] at hp_eq; have := ecos_two_neg; rw [hp_eq] at this; exact lt_irrefl _ this
  exact ⟨p, ⟨hge32, hne1.symm⟩, ⟨hle2, hne2⟩, hp_eq⟩

noncomputable def epiHalf : EReal := Classical.choose exists_epiHalf
noncomputable def epi : EReal := 2 * epiHalf

theorem epiHalf_gt : (3 : EReal) / 2 < epiHalf := (Classical.choose_spec exists_epiHalf).1
theorem epiHalf_lt : epiHalf < 2 := (Classical.choose_spec exists_epiHalf).2.1
theorem ecos_epiHalf : ecos epiHalf = 0 := (Classical.choose_spec exists_epiHalf).2.2

theorem epi_gt_three : (3 : EReal) < epi := by
  unfold epi; have h := epiHalf_gt
  have h2 := mul_lt_mul_of_pos_left h (by grind : (0 : EReal) < 2)
  have h3 : 2 * ((3 : EReal) / 2) = 3 := by
    have hc := mul_inv_cancel (x := (2 : EReal)) (by grind)
    rw [div_eq_mul_inv]; grind
  rwa [h3] at h2

theorem epi_lt_four : epi < 4 := by
  unfold epi; have h := epiHalf_lt
  have h2 := mul_lt_mul_of_pos_left h (by grind : (0 : EReal) < 2)
  grind

theorem esin_epiHalf : esin epiHalf = 1 := by
  have hsq := ecos_sq_add_esin_sq epiHalf
  rw [ecos_epiHalf] at hsq
  have h1 : esin epiHalf * esin epiHalf = 1 := by grind
  have hpos : 0 < esin epiHalf := by
    have hge := esin_ge_third (le_of_lt (lt_trans (div_pos (by grind) (by grind)) epiHalf_gt))
      (le_of_lt epiHalf_lt)
    have hp : (0 : EReal) < epiHalf / 3 := div_pos (lt_trans (div_pos (by grind) (by grind)) epiHalf_gt) (by grind)
    exact lt_of_lt_of_le hp hge
  have hfact : (esin epiHalf - 1) * (esin epiHalf + 1) = 0 := by
    rw [EReal.sub_mul, EReal.mul_add, EReal.mul_add]; grind
  have hne : esin epiHalf + 1 ≠ 0 := (ne_of_lt (by grind : (0 : EReal) < esin epiHalf + 1)).symm
  by_cases h0 : esin epiHalf - 1 = 0
  · grind
  · exfalso; exact ereal_mul_ne_zero h0 hne hfact

theorem cexpI_epiHalf : cexpI epiHalf = EComplex.img :=
  EComplex.ext ecos_epiHalf esin_epiHalf

theorem cexpI_epi : cexpI epi = ⟨-1, 0⟩ := by
  have h : epi = epiHalf + epiHalf := by unfold epi; grind
  rw [h, cexpI_add, cexpI_epiHalf]
  exact EComplex.ext (by change 0 * 0 - 1 * 1 = -1; grind) (by change 0 * 1 + 1 * 0 = 0; grind)

theorem cexpI_two_epi : cexpI (2 * epi) = 1 := by
  have h : 2 * epi = epi + epi := by grind
  rw [h, cexpI_add, cexpI_epi]
  exact EComplex.ext (by change (-1) * (-1) - 0 * 0 = 1; grind) (by change (-1) * 0 + 0 * (-1) = 0; grind)

theorem cexpI_add_two_epi_nat (x : EReal) (k : Nat) :
    cexpI (x + ofNat k * (2 * epi)) = cexpI x := by
  rw [cexpI_add, cexpI_nat_mul, cexpI_two_epi]
  have h1 : (1 : EComplex) ^ k = 1 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ, ih, EComplex.one_mul]
  rw [h1, EComplex.mul_one]

/-- Exact quadratic lower bound on `1 - ecos (2π r / L)` for `1 ≤ r < L`:
    `2 / L^2 ≤ 1 - ecos (2 * epi * ofNat r / ofNat L)`. -/
theorem one_sub_ecos_ge {L r : Nat} (hL : 2 ≤ L) (hr1 : 1 ≤ r) (hrL : r < L) :
    (2 : EReal) / (ofNat L * ofNat L) ≤ 1 - ecos (2 * epi * ofNat r / ofNat L) := by
  let u := min r (L - r)
  have hu1 : 1 ≤ u := by dsimp only [u]; omega
  have h2u : 2 * u ≤ L := by dsimp only [u]; omega
  have hLpos : (0 : EReal) < ofNat L := ofNat_pos (by omega)
  let θ : EReal := epi * ofNat u / ofNat L
  have hθ_nn : 0 ≤ θ := div_nonneg (mul_nonneg (le_of_lt (lt_trans (by grind : (0 : EReal) < 3) epi_gt_three)) (ofNat_nonneg u)) (le_of_lt hLpos)
  have hθ_le : θ ≤ epiHalf := by
    dsimp only [θ]; rw [div_le_iff hLpos]
    have hu_le : ofNat (2 * u) ≤ ofNat L := ofNat_le_iff.mpr h2u
    rw [ofNat_mul] at hu_le
    have h2eq : ofNat 2 = (2 : EReal) := rfl
    rw [h2eq] at hu_le
    have hp_nn : 0 ≤ epiHalf := le_of_lt (lt_trans (div_pos (by grind) (by grind)) epiHalf_gt)
    have hm := mul_le_mul_of_nonneg_left hu_le hp_nn
    unfold epi; grind
  have hθ_le2 : θ ≤ 2 := le_trans hθ_le (le_of_lt epiHalf_lt)
  have hcos_eq : ecos (2 * epi * ofNat r / ofNat L) = ecos (2 * θ) := by
    by_cases hru : r ≤ L - r
    · have hu_eq : u = r := by dsimp only [u]; omega
      dsimp only [θ]; rw [hu_eq]; rw [div_eq_mul_inv, div_eq_mul_inv]; grind
    · have hu_eq : u = L - r := by dsimp only [u]; omega
      have hsum : 2 * epi * ofNat r / ofNat L + 2 * θ = ofNat 1 * (2 * epi) := by
        dsimp only [θ]; rw [hu_eq]
        have hadd : ofNat r + ofNat (L - r) = ofNat L := by rw [← ofNat_add, show r + (L - r) = L by omega]
        have hc := mul_inv_cancel (ne_of_lt hLpos).symm
        simp only [div_eq_mul_inv, ofNat_one]; grind
      have harg : 2 * epi * ofNat r / ofNat L = -(2 * θ) + ofNat 1 * (2 * epi) := by grind
      have h1 := congrArg EComplex.re (cexpI_add_two_epi_nat (-(2 * θ)) 1)
      rw [← harg] at h1
      change ecos (2 * epi * ofNat r / ofNat L) = ecos (-(2 * θ)) at h1
      rw [h1, ecos_neg]
  rw [hcos_eq, ecos_double]
  -- Now need `2 / L^2 ≤ 2 * (esin θ)^2`, i.e., `1 / L ≤ esin θ`!
  have hsin_ge := esin_ge_third hθ_nn hθ_le2
  have h1L_le : (1 : EReal) / ofNat L ≤ θ / 3 := by
    dsimp only [θ]
    have h3 : (3 : EReal) ≤ epi * ofNat u := by
      have huR : (1 : EReal) ≤ ofNat u := ofNat_le_iff.mpr hu1
      have h3e := le_of_lt epi_gt_three
      have hm := mul_le_mul h3e huR (by grind : (0 : EReal) ≤ 1) (le_of_lt (lt_trans (by grind : (0 : EReal) < 3) epi_gt_three))
      rwa [EReal.mul_one] at hm
    have hd1 := div_le_div_of_nonneg_right h3 (le_of_lt hLpos)
    have hd2 := div_le_div_of_nonneg_right hd1 (by grind : (0 : EReal) ≤ 3)
    have hcancel : (3 : EReal) / ofNat L / 3 = 1 / ofNat L := by
      have hc := mul_inv_cancel (x := (3 : EReal)) (by grind)
      simp only [div_eq_mul_inv]; grind
    rwa [hcancel] at hd2
  have hsin_1L : (1 : EReal) / ofNat L ≤ esin θ := le_trans h1L_le hsin_ge
  have h1L_nn : 0 ≤ (1 : EReal) / ofNat L := div_nonneg (by grind) (le_of_lt hLpos)
  have hsq := mul_le_mul hsin_1L hsin_1L h1L_nn (le_trans h1L_nn hsin_1L)
  have hrew : ((1 : EReal) / ofNat L) * ((1 : EReal) / ofNat L) = 1 / (ofNat L * ofNat L) := by
    simp only [div_eq_mul_inv, inv_mul_rev]; grind
  rw [hrew] at hsq
  have h2sq := mul_le_mul_of_nonneg_left hsq (by grind : (0 : EReal) ≤ 2)
  have h2rew : 2 * ((1 : EReal) / (ofNat L * ofNat L)) = 2 / (ofNat L * ofNat L) := by
    simp only [div_eq_mul_inv]; grind
  grind

/-! ### Part 5: Additive Characters `eChar`, DFT, Orthogonality, and Exact Finite Parseval -/

/-- Additive character `eChar M k = exp(2πi k / M)` on `ℤ/Mℤ`. -/
noncomputable def eChar (M k : Nat) : EComplex :=
  cexpI (2 * epi * ofNat k / ofNat M)

theorem eChar_zero (M : Nat) : eChar M 0 = 1 := by
  unfold eChar; rw [ofNat_zero, EReal.mul_zero, div_eq_mul_inv, EReal.zero_mul, cexpI_zero]

theorem eChar_normSq (M k : Nat) : normSq (eChar M k) = 1 := cexpI_normSq _

theorem eChar_add (M a b : Nat) : eChar M (a + b) = eChar M a * eChar M b := by
  unfold eChar
  have h : 2 * epi * ofNat (a + b) / ofNat M =
      2 * epi * ofNat a / ofNat M + 2 * epi * ofNat b / ofNat M := by
    rw [ofNat_add, EReal.mul_add, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]; grind
  rw [h, cexpI_add]

theorem eChar_mul (M a b : Nat) : eChar M (a * b) = (eChar M a) ^ b := by
  induction b with
  | zero => rw [Nat.mul_zero, eChar_zero, pow_zero]
  | succ b ih => rw [Nat.mul_succ, eChar_add, ih, pow_succ]

theorem eChar_mod {M : Nat} (hM : 0 < M) (k : Nat) : eChar M (k % M) = eChar M k := by
  have hdm : k = k % M + (k / M) * M := by
    have := Nat.div_add_mod k M; rw [Nat.mul_comm] at this; omega
  conv => rhs; rw [hdm]
  unfold eChar
  have hMpos : (0 : EReal) < ofNat M := ofNat_pos hM
  have hcan := mul_inv_cancel (ne_of_lt hMpos).symm
  have harg : 2 * epi * ofNat (k % M + k / M * M) / ofNat M =
      2 * epi * ofNat (k % M) / ofNat M + ofNat (k / M) * (2 * epi) := by
    rw [ofNat_add, ofNat_mul, EReal.mul_add, div_eq_mul_inv, div_eq_mul_inv]; grind
  rw [harg, cexpI_add_two_epi_nat]

theorem eChar_self {M : Nat} (hM : 0 < M) : eChar M M = 1 := by
  rw [← eChar_mod hM M, Nat.mod_self, eChar_zero]

theorem eChar_conj {M : Nat} (hM : 0 < M) (k : Nat) :
    (eChar M k).conj = eChar M ((M - k % M) % M) := by
  rw [← eChar_mod hM k]
  have hlt : k % M < M := Nat.mod_lt k hM
  have h1 : eChar M (k % M) * eChar M ((M - k % M) % M) = 1 := by
    rw [eChar_mod hM (M - k % M), ← eChar_add, show k % M + (M - k % M) = M by omega, eChar_self hM]
  have h2 : eChar M (k % M) * (eChar M (k % M)).conj = 1 := by
    rw [mul_conj, eChar_normSq]; rfl
  have hprod : eChar M (k % M) * ((eChar M (k % M)).conj - eChar M ((M - k % M) % M)) = 0 := by
    rw [EComplex.mul_sub, h2, h1, EComplex.sub_self]
  have hne : eChar M (k % M) ≠ 0 := by
    intro hz; have := congrArg normSq hz; rw [eChar_normSq, normSq_zero] at this; grind
  rcases mul_eq_zero_iff.mp hprod with h | h
  · exact absurd h hne
  · apply EComplex.ext
    · have := congrArg EComplex.re h; change _ - _ = 0 at this; grind
    · have := congrArg EComplex.im h; change _ - _ = 0 at this; grind

theorem eChar_ne_one {M a : Nat} (hM : 0 < M) (ha : a % M ≠ 0) : eChar M a ≠ 1 := by
  rw [← eChar_mod hM a]
  have hlt : a % M < M := Nat.mod_lt a hM
  have hM2 : 2 ≤ M := by omega
  intro h1
  have hre := congrArg EComplex.re h1
  change ecos (2 * epi * ofNat (a % M) / ofNat M) = 1 at hre
  have hge := one_sub_ecos_ge hM2 (by omega : 1 ≤ a % M) hlt
  rw [hre] at hge
  have hpos : (0 : EReal) < (2 : EReal) / (ofNat M * ofNat M) :=
    div_pos (by grind) (mul_pos (ofNat_pos hM) (ofNat_pos hM))
  grind

/-- **Exact Character Orthogonality on `ℤ/Mℤ`**:
    `∑_{x < M} eChar M (a * x) = M` if `a % M = 0`, else `0`. -/
theorem sumRangeC_eChar_ortho {M : Nat} (hM : 0 < M) (a : Nat) :
    sumRangeC M (fun x => eChar M (a * x)) = if a % M = 0 then ofEReal (ofNat M) else 0 := by
  by_cases ha : a % M = 0
  · simp only [ha, ↓reduceIte]
    have h1 : sumRangeC M (fun x => eChar M (a * x)) = sumRangeC M (fun _ => (1 : EComplex)) := by
      apply sumRangeC_congr; intro x _
      rw [← eChar_mod hM, Nat.mul_mod, ha, Nat.zero_mul, Nat.zero_mod, eChar_zero]
    rw [h1]
    apply EComplex.ext
    · rw [sumRangeC_re]; change sumRangeR M (fun _ => (1 : EReal)) = ofNat M
      rw [sumRangeR_const, EReal.mul_one]
    · rw [sumRangeC_im]; change sumRangeR M (fun _ => (0 : EReal)) = 0
      exact sumRangeR_zero_fn M
  · simp only [ha, ↓reduceIte]
    have hM2 : 2 ≤ M := by
      by_cases h1 : M = 1
      · subst h1; exact absurd (Nat.mod_one a) ha
      · omega
    let S := sumRangeC M (fun x => eChar M (a * x))
    have hshift : eChar M a * S = S := by
      dsimp only [S]
      rw [← sumRangeC_mul_left]
      have hcongr : sumRangeC M (fun x => eChar M a * eChar M (a * x)) =
          sumRangeC M (fun x => eChar M (a * ((x + 1) % M))) := by
        apply sumRangeC_congr; intro x _
        rw [← eChar_add, ← eChar_mod hM (a + a * x), ← eChar_mod hM (a * ((x + 1) % M))]
        congr 1
        rw [Nat.mul_mod a ((x + 1) % M), Nat.mod_mod, ← Nat.mul_mod, Nat.mul_add, Nat.mul_one, Nat.add_comm]
      rw [hcongr]
      exact sumRangeC_bij M (fun x => (x + 1) % M) (fun y => (y + M - 1) % M)
        (fun x => eChar M (a * x))
        (fun _ _ => Nat.mod_lt _ hM) (fun _ _ => Nat.mod_lt _ hM)
        (fun x hx => by
          by_cases h1 : x + 1 < M
          · rw [Nat.mod_eq_of_lt h1]; have : x + 1 + M - 1 = x + M := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
          · have hxM : x + 1 = M := by omega
            rw [hxM, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega)
        (fun y hy => by
          by_cases h0 : y = 0
          · subst h0
            have hltM : M - 1 < M := by omega
            rw [Nat.zero_add, Nat.mod_eq_of_lt hltM, show M - 1 + 1 = M by omega, Nat.mod_self]
          · have hsub : (y + M - 1) % M = y - 1 := by
              have : y + M - 1 = (y - 1) + M := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hsub, show y - 1 + 1 = y by omega, Nat.mod_eq_of_lt hy])
    have hprod : (eChar M a - 1) * S = 0 := by
      rw [EComplex.sub_mul, EComplex.one_mul, hshift, EComplex.sub_self]
    have hne : eChar M a - 1 ≠ 0 := by
      intro hz; apply eChar_ne_one hM ha
      apply EComplex.ext
      · have hre := congrArg EComplex.re hz
        change (eChar M a).re - 1 = 0 at hre; rw [one_re]; grind
      · have him := congrArg EComplex.im hz
        change (eChar M a).im - 0 = 0 at him; rw [one_im]; grind
    rcases mul_eq_zero_iff.mp hprod with h | h
    · exact absurd h hne
    · exact h

/-- Discrete Fourier Transform of a real function `f : Nat → EReal` on `ℤ/Mℤ`:
    `dft M f ξ = ∑_{x < M} f x • eChar M (ξ * x)`. -/
noncomputable def dft (M : Nat) (f : Nat → EReal) (ξ : Nat) : EComplex :=
  sumRangeC M (fun x => scale (f x) (eChar M (ξ * x)))

/-- Complex Discrete Fourier Transform `dftC M g ξ = ∑_{x < M} g x * eChar M (ξ * x)`. -/
noncomputable def dftC (M : Nat) (g : Nat → EComplex) (ξ : Nat) : EComplex :=
  sumRangeC M (fun x => g x * eChar M (ξ * x))

theorem dft_eq_dftC (M : Nat) (f : Nat → EReal) (ξ : Nat) :
    dft M f ξ = dftC M (fun x => ofEReal (f x)) ξ :=
  sumRangeC_congr fun x _ => scale_eq_mul (f x) _

theorem dftC_mod {M : Nat} (hM : 0 < M) (g : Nat → EComplex) (ξ : Nat) :
    dftC M g (ξ % M) = dftC M g ξ := by
  unfold dftC; apply sumRangeC_congr; intro x _
  congr 1; rw [← eChar_mod hM, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, eChar_mod hM]

theorem dft_mod {M : Nat} (hM : 0 < M) (f : Nat → EReal) (ξ : Nat) :
    dft M f (ξ % M) = dft M f ξ := by
  rw [dft_eq_dftC, dft_eq_dftC]; exact dftC_mod hM _ ξ

/-- **Exact Finite Parseval Identity for Complex Functions on `ℤ/Mℤ`**:
    `∑_{ξ < M} normSq (dftC M g ξ) = M * ∑_{x < M} normSq (g x)`. -/
theorem parseval_dftC {M : Nat} (hM : 0 < M) (g : Nat → EComplex) :
    sumRangeR M (fun ξ => normSq (dftC M g ξ)) =
    ofNat M * sumRangeR M (fun x => normSq (g x)) := by
  have h1 : sumRangeR M (fun ξ => normSq (dftC M g ξ)) =
      (sumRangeC M (fun ξ => sumRangeC M (fun x => sumRangeC M (fun y =>
        (g x * eChar M (ξ * x)) * (g y * eChar M (ξ * y)).conj)))).re := by
    rw [sumRangeC_re]
    apply sumRangeR_congr; intro ξ _
    exact normSq_sumRangeC_eq M (fun x => g x * eChar M (ξ * x))
  rw [h1]
  have hswap : sumRangeC M (fun ξ => sumRangeC M (fun x => sumRangeC M (fun y =>
        (g x * eChar M (ξ * x)) * (g y * eChar M (ξ * y)).conj))) =
      sumRangeC M (fun x => sumRangeC M (fun y =>
        (g x * (g y).conj) * sumRangeC M (fun ξ => eChar M (((x + (M - y % M)) % M) * ξ)))) := by
    rw [sumRangeC_swap]
    apply sumRangeC_congr; intro x _
    rw [sumRangeC_swap]
    apply sumRangeC_congr; intro y _
    rw [← sumRangeC_mul_left]
    apply sumRangeC_congr; intro ξ _
    rw [conj_mul, eChar_conj hM (ξ * y)]
    have hrearr : (g x * eChar M (ξ * x)) * ((g y).conj * eChar M ((M - (ξ * y) % M) % M)) =
        (g x * (g y).conj) * (eChar M (ξ * x) * eChar M ((M - (ξ * y) % M) % M)) := by
      rw [EComplex.mul_assoc, ← EComplex.mul_assoc (eChar M (ξ * x)),
          EComplex.mul_comm (eChar M (ξ * x)) (g y).conj,
          EComplex.mul_assoc (g y).conj, ← EComplex.mul_assoc]
    rw [hrearr]; congr 1
    rw [eChar_mod hM, ← eChar_add, ← eChar_mod hM, ← eChar_mod hM (((x + (M - y % M)) % M) * ξ)]
    congr 1
    -- Both equal `(ξ * x + ξ * (M - y % M)) % M`!
    have hlt1 : (ξ * y) % M < M := Nat.mod_lt _ hM
    have hlt2 : y % M < M := Nat.mod_lt _ hM
    have hcong : (ξ * x + (M - (ξ * y) % M)) % M = ((x + (M - y % M)) % M * ξ) % M := by
      apply nat_mod_add_cancel hM (c := ξ * y)
      have hA : (ξ * x + (M - (ξ * y) % M) + ξ * y) % M = (ξ * x) % M := by
        have hdm := Nat.div_add_mod (ξ * y) M
        have hsum : ξ * x + (M - (ξ * y) % M) + ξ * y = ξ * x + (1 + (ξ * y) / M) * M := by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm ((ξ * y) / M) M]; omega
        rw [hsum, Nat.add_mul_mod_self_right]
      have hB : ((x + (M - y % M)) % M * ξ + ξ * y) % M = (ξ * x) % M := by
        rw [Nat.add_mod, Nat.mul_mod ((x + (M - y % M)) % M), Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
        have hdm := Nat.div_add_mod y M
        have hsum : (x + (M - y % M)) * ξ + ξ * y = ξ * x + (ξ * (1 + y / M)) * M := by
          have hmy : (M - y % M) + y = (1 + y / M) * M := by
            rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (y / M) M]; omega
          rw [Nat.add_mul, Nat.mul_comm x ξ, Nat.mul_comm (M - y % M) ξ, Nat.add_assoc,
              ← Nat.mul_add, hmy, Nat.mul_assoc]
        rw [hsum, Nat.add_mul_mod_self_right]
      rw [hA, hB]
    exact hcong
  rw [hswap]
  have hdiag : sumRangeC M (fun x => sumRangeC M (fun y =>
        (g x * (g y).conj) * sumRangeC M (fun ξ => eChar M (((x + (M - y % M)) % M) * ξ)))) =
      sumRangeC M (fun x => ofEReal (ofNat M * normSq (g x))) := by
    apply sumRangeC_congr; intro x hx
    have hinner : sumRangeC M (fun y =>
          (g x * (g y).conj) * sumRangeC M (fun ξ => eChar M (((x + (M - y % M)) % M) * ξ))) =
        sumRangeC M (fun y => if y = x then ofEReal (ofNat M * normSq (g x)) else 0) := by
      apply sumRangeC_congr; intro y hy
      rw [sumRangeC_eChar_ortho hM, Nat.mod_mod]
      have hiff : (x + (M - y % M)) % M = 0 ↔ y = x := by
        rw [Nat.mod_eq_of_lt hy]
        constructor
        · intro h0
          by_cases hxy : y ≤ x
          · have h1 : x + (M - y) = (x - y) + M := by omega
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h0; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at h0; omega
        · intro hEq; rw [hEq]
          have h1 : x + (M - x) = M := by omega
          rw [h1, Nat.mod_self]
      by_cases hyx : y = x
      · have h0 : (x + (M - y % M)) % M = 0 := hiff.mpr hyx
        simp only [h0, ↓reduceIte]
        rw [hyx]; simp only [↓reduceIte, mul_conj]
        exact EComplex.ext (by change normSq (g x) * ofNat M - 0 * 0 = ofNat M * normSq (g x); grind)
                           (by change normSq (g x) * 0 + 0 * ofNat M = 0; grind)
      · have h0 : (x + (M - y % M)) % M ≠ 0 := fun hc => hyx (hiff.mp hc)
        simp only [h0, hyx, ↓reduceIte, EComplex.mul_zero]
    rw [hinner]
    apply EComplex.ext
    · rw [sumRangeC_re]
      have hcongr : sumRangeR M (fun y => (if y = x then ofEReal (ofNat M * normSq (g x)) else (0 : EComplex)).re) =
          sumRangeR M (fun y => if y = x then ofNat M * normSq (g x) else 0) :=
        sumRangeR_congr fun y _ => by split <;> rfl
      rw [hcongr, sumRangeR_ite_eq M x _ hx]; rfl
    · rw [sumRangeC_im]
      have hcongr : sumRangeR M (fun y => (if y = x then ofEReal (ofNat M * normSq (g x)) else (0 : EComplex)).im) =
          sumRangeR M (fun _ => (0 : EReal)) :=
        sumRangeR_congr fun y _ => by split <;> rfl
      rw [hcongr, sumRangeR_zero_fn]; rfl
  rw [hdiag, sumRangeC_re]
  change sumRangeR M (fun x => ofNat M * normSq (g x)) = _
  rw [sumRangeR_mul_left]

/-- **Exact Finite Parseval Identity for Real Functions on `ℤ/Mℤ`**:
    `∑_{ξ < M} normSq (dft M f ξ) = M * ∑_{x < M} (f x)^2`. -/
theorem parseval_dft {M : Nat} (hM : 0 < M) (f : Nat → EReal) :
    sumRangeR M (fun ξ => normSq (dft M f ξ)) =
    ofNat M * sumRangeR M (fun x => f x * f x) := by
  have h := parseval_dftC hM (fun x => ofEReal (f x))
  have hL : sumRangeR M (fun ξ => normSq (dftC M (fun x => ofEReal (f x)) ξ)) =
      sumRangeR M (fun ξ => normSq (dft M f ξ)) :=
    sumRangeR_congr fun ξ _ => congrArg normSq (dft_eq_dftC M f ξ).symm
  have hR : sumRangeR M (fun x => normSq (ofEReal (f x))) = sumRangeR M (fun x => f x * f x) :=
    sumRangeR_congr fun x _ => by unfold normSq ofEReal; grind
  rwa [hL, hR] at h

/-- **Exact Fourier Inversion on `ℤ/Mℤ`**:
    `∑_{ξ < M} dft M f ξ * conj (eChar M (ξ * a)) = ofEReal (ofNat M * f a)` for `a < M`. -/
theorem fourier_inversion {M a : Nat} (hM : 0 < M) (ha : a < M) (f : Nat → EReal) :
    sumRangeC M (fun ξ => dft M f ξ * (eChar M (ξ * a)).conj) = ofEReal (ofNat M * f a) := by
  unfold dft
  have h1 : sumRangeC M (fun ξ => sumRangeC M (fun x => scale (f x) (eChar M (ξ * x))) * (eChar M (ξ * a)).conj) =
      sumRangeC M (fun x => scale (f x) (sumRangeC M (fun ξ => eChar M (((x + (M - a)) % M) * ξ)))) := by
    have hstep : sumRangeC M (fun ξ => sumRangeC M (fun x => scale (f x) (eChar M (ξ * x))) * (eChar M (ξ * a)).conj) =
        sumRangeC M (fun ξ => sumRangeC M (fun x => scale (f x) (eChar M (ξ * x) * (eChar M (ξ * a)).conj))) := by
      apply sumRangeC_congr; intro ξ _
      rw [← sumRangeC_mul_right]
      apply sumRangeC_congr; intro x _
      rw [scale_eq_mul, scale_eq_mul, EComplex.mul_assoc]
    rw [hstep, sumRangeC_swap]
    apply sumRangeC_congr; intro x _
    rw [← sumRangeC_scale]
    apply sumRangeC_congr; intro ξ _
    congr 1
    rw [eChar_conj hM (ξ * a), eChar_mod hM, ← eChar_add, ← eChar_mod hM,
        ← eChar_mod hM (((x + (M - a)) % M) * ξ)]
    congr 1
    apply nat_mod_add_cancel hM (c := ξ * a)
    have hlt1 : (ξ * a) % M < M := Nat.mod_lt _ hM
    have hA : (ξ * x + (M - (ξ * a) % M) + ξ * a) % M = (ξ * x) % M := by
      have hdm := Nat.div_add_mod (ξ * a) M
      have hsum : ξ * x + (M - (ξ * a) % M) + ξ * a = ξ * x + (1 + (ξ * a) / M) * M := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm ((ξ * a) / M) M]; omega
      rw [hsum, Nat.add_mul_mod_self_right]
    have hB : ((x + (M - a)) % M * ξ + ξ * a) % M = (ξ * x) % M := by
      rw [Nat.add_mod, Nat.mul_mod ((x + (M - a)) % M), Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
      have hsum : (x + (M - a)) * ξ + ξ * a = ξ * x + ξ * M := by
        rw [Nat.add_mul, Nat.mul_comm x ξ, Nat.mul_comm (M - a) ξ, Nat.add_assoc, ← Nat.mul_add]
        congr 1; congr 1; omega
      rw [hsum, Nat.add_mul_mod_self_right]
    rw [hA, hB]
  rw [h1]
  have h2 : sumRangeC M (fun x => scale (f x) (sumRangeC M (fun ξ => eChar M (((x + (M - a)) % M) * ξ)))) =
      sumRangeC M (fun x => if x = a then ofEReal (ofNat M * f a) else 0) := by
    apply sumRangeC_congr; intro x hx
    rw [sumRangeC_eChar_ortho hM, Nat.mod_mod]
    have hiff : (x + (M - a)) % M = 0 ↔ x = a := by
      constructor
      · intro h0
        by_cases hax : a ≤ x
        · have h1 : x + (M - a) = (x - a) + M := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h0; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at h0; omega
      · intro hEq; rw [hEq]
        have h1 : a + (M - a) = M := by omega
        rw [h1, Nat.mod_self]
    by_cases hxa : x = a
    · have h0 : (x + (M - a)) % M = 0 := hiff.mpr hxa
      simp only [h0, ↓reduceIte]
      rw [hxa]; simp only [↓reduceIte]
      exact EComplex.ext (by change f a * ofNat M = ofNat M * f a; grind)
                         (by change f a * 0 = 0; grind)
    · have h0 : (x + (M - a)) % M ≠ 0 := fun hc => hxa (hiff.mp hc)
      simp only [h0, hxa, ↓reduceIte]
      exact EComplex.ext (by change f x * 0 = 0; grind) (by change f x * 0 = 0; grind)
  rw [h2]
  apply EComplex.ext
  · rw [sumRangeC_re]
    have hcongr : sumRangeR M (fun x => (if x = a then ofEReal (ofNat M * f a) else (0 : EComplex)).re) =
        sumRangeR M (fun x => if x = a then ofNat M * f a else 0) :=
      sumRangeR_congr fun x _ => by split <;> rfl
    rw [hcongr, sumRangeR_ite_eq M a _ ha]; rfl
  · rw [sumRangeC_im]
    have hcongr : sumRangeR M (fun x => (if x = a then ofEReal (ofNat M * f a) else (0 : EComplex)).im) =
        sumRangeR M (fun _ => (0 : EReal)) :=
      sumRangeR_congr fun x _ => by split <;> rfl
    rw [hcongr, sumRangeR_zero_fn]; rfl

/-- **Exact DFT Convolution Theorem on `ℤ/Mℤ`**:
    If `h z = ∑_{x < M} ∑_{y < M} (if (x + y) % M = z then f x * g y else 0)`, then
    `dft M h ξ = dft M f ξ * dft M g ξ`. -/
theorem dft_conv {M : Nat} (hM : 0 < M) (f g : Nat → EReal) (ξ : Nat) :
    dft M (fun z => sumRangeR M (fun x => sumRangeR M (fun y =>
      if (x + y) % M = z then f x * g y else 0))) ξ =
    dft M f ξ * dft M g ξ := by
  unfold dft
  rw [← sumRangeC_mul_right]
  have hRHS : sumRangeC M (fun x => scale (f x) (eChar M (ξ * x)) * sumRangeC M (fun y => scale (g y) (eChar M (ξ * y)))) =
      sumRangeC M (fun x => sumRangeC M (fun y => scale (f x * g y) (eChar M (ξ * ((x + y) % M))))) := by
    apply sumRangeC_congr; intro x _
    rw [← sumRangeC_mul_left]
    apply sumRangeC_congr; intro y _
    rw [scale_mul_scale, ← eChar_add]
    congr 1
    rw [← eChar_mod hM (ξ * x + ξ * y), ← eChar_mod hM (ξ * ((x + y) % M))]
    congr 1
    rw [Nat.mul_mod ξ ((x + y) % M), Nat.mod_mod, ← Nat.mul_mod, Nat.mul_add]
  rw [hRHS]
  have hLHS : sumRangeC M (fun z => scale (sumRangeR M (fun x => sumRangeR M (fun y =>
        if (x + y) % M = z then f x * g y else 0))) (eChar M (ξ * z))) =
      sumRangeC M (fun z => sumRangeC M (fun x => sumRangeC M (fun y =>
        if (x + y) % M = z then scale (f x * g y) (eChar M (ξ * z)) else 0))) := by
    apply sumRangeC_congr; intro z _
    apply EComplex.ext
    · rw [scale_re, sumRangeC_re, ← sumRangeR_mul_right]
      apply sumRangeR_congr; intro x _
      rw [sumRangeC_re, ← sumRangeR_mul_right]
      apply sumRangeR_congr; intro y _
      split <;> simp [scale_re, EReal.zero_mul]
    · rw [scale_im, sumRangeC_im, ← sumRangeR_mul_right]
      apply sumRangeR_congr; intro x _
      rw [sumRangeC_im, ← sumRangeR_mul_right]
      apply sumRangeR_congr; intro y _
      split <;> simp [scale_im, EReal.zero_mul]
  rw [hLHS, sumRangeC_swap]
  apply sumRangeC_congr; intro x _
  rw [sumRangeC_swap]
  apply sumRangeC_congr; intro y _
  have hlt : (x + y) % M < M := Nat.mod_lt _ hM
  apply EComplex.ext
  · rw [sumRangeC_re]
    have hcongr : sumRangeR M (fun z => (if (x + y) % M = z then scale (f x * g y) (eChar M (ξ * z)) else 0).re) =
        sumRangeR M (fun z => if z = (x + y) % M then (scale (f x * g y) (eChar M (ξ * z))).re else 0) :=
      sumRangeR_congr fun z _ => by
        split
        · next h1 => split
                     · rfl
                     · next h2 => exact absurd h1.symm h2
        · next h1 => split
                     · next h2 => exact absurd h2.symm h1
                     · rfl
    rw [hcongr, sumRangeR_ite_eq M ((x + y) % M) _ hlt]
  · rw [sumRangeC_im]
    have hcongr : sumRangeR M (fun z => (if (x + y) % M = z then scale (f x * g y) (eChar M (ξ * z)) else 0).im) =
        sumRangeR M (fun z => if z = (x + y) % M then (scale (f x * g y) (eChar M (ξ * z))).im else 0) :=
      sumRangeR_congr fun z _ => by
        split
        · next h1 => split
                     · rfl
                     · next h2 => exact absurd h1.symm h2
        · next h1 => split
                     · next h2 => exact absurd h2.symm h1
                     · rfl
    rw [hcongr, sumRangeR_ite_eq M ((x + y) % M) _ hlt]

end ElemTrig
end CollatzMoonshot
