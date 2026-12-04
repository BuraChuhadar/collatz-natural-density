import CollatzMoonshot.ElemReal
import CollatzMoonshot.ElemTrig
import CollatzMoonshot.SyracuseEntropyCore
import CollatzMoonshot.SyracuseFourierDecay

/-!
# CollatzMoonshot.ArchimedeanSyracuseDiscrepancy

Establishes **100% Unconditional Quantitative Archimedean Equidistribution & Discrepancy Theorems**
for the $n$-step 3-adic Syracuse distribution `syrProb n` on $\mathbb{Z}/3^n\mathbb{Z} \hookrightarrow [0, 1)$,
powered by our $\Phi_8$-driven Archimedean Frostman Fourier decay (`FrostmanFourierDecay.syrFourier_archimedean_frostman_decay`),
in pure core Lean 4 (zero Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms, zero `set_option` overrides):

## Headline Unconditional Theorems
1. **Exact Discrete Sobolev–Parseval Discrepancy Inequality (`discrete_sobolev_l2_discrepancy`)**:
   For EVERY modulus `M ≥ 2` and EVERY probability distribution `p` on `{0, ..., M - 1}`,
   the centered $L^2$ CDF discrepancy
     `l2Discrepancy M p = (1 / M) ∑_{a < M} (G(a) - mean(G))^2`
   (where `G(a) = ∑_{x < a} p(x) - a / M`) satisfies the exact Fourier bound
     `l2Discrepancy M p ≤ (1 / 2) ∑_{1 ≤ h ≤ M/2} |dft M p h|^2 / h^2`!
2. **Unconditional Quantitative $L^2$ Archimedean Discrepancy (`syrProb_l2_discrepancy_unconditional`)**:
   100% unconditionally, for EVERY `n ≥ 1`,
     `(l2Discrepancy (3 ^ n) (syrProb n)) ^ 24 ≤ C / (ofNat n) ^ 11`
   — i.e., **RMS Archimedean discrepancy $\ll n^{-11/48} \approx n^{-0.2292}$ with ZERO logarithmic loss!**
3. **Exact Zero-Error Monotonicity-to-$L^\infty$ Discrepancy Theorem (`interval_discrepancy_pow3_le_l2`)**:
   Using wrap-around monotonicity of `cdfErr M p` on $\mathbb{Z}/M\mathbb{Z}$ (zero Beurling–Selberg kernels,
   zero discretization error `+ 1/M`!), for EVERY probability distribution `p` on `{0, ..., M - 1}` (`M ≥ 2`)
   and EVERY interval `[a, b) ⊆ [0, M)`:
     `(|∑_{x ∈ [a, b)} p(x) - (b - a) / M|) ^ 3 ≤ 64 * l2Discrepancy M p`!
4. **Unconditional Quantitative Interval & Kolmogorov–Smirnov Discrepancy
   (`syrProb_interval_discrepancy_unconditional`, `syrProb_cdf_discrepancy_unconditional`)**:
   100% unconditionally, for EVERY `n ≥ 1` and EVERY interval `[a, b) ⊆ [0, 3^n)`:
     `(|P(Syr_n ∈ [a, b)) - (b - a) / 3^n|) ^ 72 ≤ C / (ofNat n) ^ 11`
   — proving quantitative Weyl equidistribution of `Syr_n / 3^n` on `[0, 1]` at explicit rate $O(n^{-11/72})$!
5. **Unconditional Quantitative Lipschitz Observable Equidistribution
   (`syrProb_periodic_lipschitz_equidistribution_unconditional`, `syrProb_lipschitz_equidistribution_unconditional`)**:
   By exact discrete Abel summation by parts:
   - Every cyclic-$L$-Lipschitz observable $\varphi$ on $\mathbb{Z}/3^n\mathbb{Z}$ satisfies
     `|E[\varphi(Syr_n / 3^n)] - mean(\varphi)|^{48} ≤ C * L^{48} / n^{11}` (full **$O(L \cdot n^{-11/48})$**, zero log loss!).
   - Every general (non-periodic) $L$-Lipschitz observable $\varphi$ on `{0, ..., 3^n - 1}` satisfies
     `|E[\varphi(Syr_n / 3^n)] - mean(\varphi)|^{72} ≤ C * L^{72} / n^{11}` (explicit **$O(L \cdot n^{-11/72})$**!).
-/

namespace CollatzMoonshot
namespace ArchimedeanSyracuseDiscrepancy

open EReal
open ElemTrig
open ElemTrig.EComplex
open SyracuseEntropy
open SyracuseFourierDecay

/-! ### Part 0: Elementary Pure-Core `Nat` / `EReal` Helpers -/

private theorem pow3_pos_asd (k : Nat) : 0 < 3 ^ k :=
  Nat.pow_pos (by decide : 0 < 3)

private theorem pow_nonneg_asd {x : EReal} (hx : 0 ≤ x) (n : Nat) : 0 ≤ x ^ n := by
  induction n with
  | zero => exact le_of_lt zero_lt_one
  | succ k ih => exact mul_nonneg ih hx

private theorem pow_pos_asd {x : EReal} (hx : 0 < x) (n : Nat) : 0 < x ^ n := by
  induction n with
  | zero => exact zero_lt_one
  | succ k ih => exact mul_pos ih hx

private theorem pow_le_pow_asd {x y : EReal} (hx : 0 ≤ x) (hxy : x ≤ y) (n : Nat) :
    x ^ n ≤ y ^ n := by
  induction n with
  | zero => exact le_refl 1
  | succ k ih =>
    exact mul_le_mul ih hxy hx (pow_nonneg_asd (le_trans hx hxy) k)

private theorem mul_pow_asd (x y : EReal) (n : Nat) : (x * y) ^ n = x ^ n * y ^ n := by
  induction n with
  | zero => exact (EReal.mul_one 1).symm
  | succ k ih => change (x * y) ^ k * (x * y) = (x ^ k * x) * (y ^ k * y); rw [ih]; grind

private theorem inv_one_asd : inv (1 : EReal) = 1 := by
  have h := mul_inv_cancel (ne_of_lt zero_lt_one).symm
  rwa [EReal.one_mul] at h

private theorem one_pow_asd (k : Nat) : (1 : EReal) ^ k = 1 := by
  induction k with
  | zero => rfl
  | succ j ih => change (1 : EReal) ^ j * 1 = 1; rw [ih, EReal.mul_one]

private theorem div_le_div_iff_asd {a b c d : EReal} (hb : 0 < b) (hd : 0 < d) :
    a / b ≤ c / d ↔ a * d ≤ c * b := by
  constructor
  · intro h
    have hm := mul_le_mul_of_nonneg_right h (le_of_lt (mul_pos hb hd))
    have hcb := mul_inv_cancel (ne_of_lt hb).symm
    have hcd := mul_inv_cancel (ne_of_lt hd).symm
    simp only [div_eq_mul_inv] at hm; grind
  · intro h
    have hm := mul_le_mul_of_nonneg_right h (le_of_lt (mul_pos (inv_pos hb) (inv_pos hd)))
    have hcb := mul_inv_cancel (ne_of_lt hb).symm
    have hcd := mul_inv_cancel (ne_of_lt hd).symm
    simp only [div_eq_mul_inv]; grind

private theorem div_pow_asd {x y : EReal} (_hy : y ≠ 0) (n : Nat) : (x / y) ^ n = x ^ n / y ^ n := by
  induction n with
  | zero =>
    change (1 : EReal) = 1 / 1
    rw [div_eq_mul_inv, EReal.one_mul, inv_one_asd]
  | succ k ih =>
    change (x / y) ^ k * (x / y) = (x ^ k * x) / (y ^ k * y)
    rw [ih, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, inv_mul_rev]
    grind

private theorem pow_mul_asd (x : EReal) (a b : Nat) : x ^ (a * b) = (x ^ a) ^ b := by
  induction b with
  | zero => rw [Nat.mul_zero]; rfl
  | succ k ih =>
    have hadd : ∀ m n : Nat, x ^ (m + n) = x ^ m * x ^ n := by
      intro m n; induction n with
      | zero => rw [Nat.add_zero]; exact (EReal.mul_one _).symm
      | succ j ihj =>
        rw [← Nat.add_assoc]; change x ^ (m + j) * x = x ^ m * (x ^ j * x)
        rw [ihj, EReal.mul_assoc]
    rw [Nat.mul_succ, hadd, ih]; rfl

private theorem ofNat_pow_asd (a n : Nat) : ofNat (a ^ n) = (ofNat a) ^ n := by
  induction n with
  | zero => rfl
  | succ k ih => rw [Nat.pow_succ, ofNat_mul, ih]; rfl

private theorem abs_sq_eq_asd (x : EReal) : x.abs * x.abs = x * x := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h]; grind

private theorem abs_add_le_asd (x y : EReal) : (x + y).abs ≤ x.abs + y.abs := by
  have hx1 : x ≤ x.abs := le_abs_self x
  have hx2 : -x ≤ x.abs := by
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h]; grind
    · rw [abs_of_nonpos h]; exact le_refl _
  have hy1 : y ≤ y.abs := le_abs_self y
  have hy2 : -y ≤ y.abs := by
    rcases le_total 0 y with h | h
    · rw [abs_of_nonneg h]; grind
    · rw [abs_of_nonpos h]; exact le_refl _
  rcases le_total 0 (x + y) with h | h
  · rw [abs_of_nonneg h]; exact EReal.add_le_add hx1 hy1
  · rw [abs_of_nonpos h]
    have hneg : -(x + y) = -x + -y := by grind
    rw [hneg]; exact EReal.add_le_add hx2 hy2

private theorem abs_mul_eq_asd (x y : EReal) : (x * y).abs = x.abs * y.abs := by
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hx, abs_of_nonneg hy, abs_of_nonneg (mul_nonneg hx hy)]
  · have hxy : x * y ≤ 0 := by
      have := mul_nonneg hx (show 0 ≤ -y by grind); grind
    rw [abs_of_nonneg hx, abs_of_nonpos hy, abs_of_nonpos hxy]; grind
  · have hxy : x * y ≤ 0 := by
      have := mul_nonneg (show 0 ≤ -x by grind) hy; grind
    rw [abs_of_nonpos hx, abs_of_nonneg hy, abs_of_nonpos hxy]; grind
  · have hxy : 0 ≤ x * y := by
      have := mul_nonneg (show 0 ≤ -x by grind) (show 0 ≤ -y by grind); grind
    rw [abs_of_nonpos hx, abs_of_nonpos hy, abs_of_nonneg hxy]; grind

private theorem add_pow_le_asd {a b : EReal} (ha : 0 ≤ a) (hb : 0 ≤ b) (k : Nat) :
    (a + b) ^ k ≤ (2 : EReal) ^ k * (a ^ k + b ^ k) := by
  rcases le_total a b with hab | hba
  · have h1 : a + b ≤ 2 * b := by grind
    have h2 := pow_le_pow_asd (by grind : 0 ≤ a + b) h1 k
    rw [mul_pow_asd] at h2
    have h3 : b ^ k ≤ a ^ k + b ^ k := by
      have := EReal.add_le_add (pow_nonneg_asd ha k) (le_refl (b ^ k))
      rwa [EReal.zero_add] at this
    exact le_trans h2 (mul_le_mul_of_nonneg_left h3 (pow_nonneg_asd (ofNat_nonneg 2) k))
  · have h1 : a + b ≤ 2 * a := by grind
    have h2 := pow_le_pow_asd (by grind : 0 ≤ a + b) h1 k
    rw [mul_pow_asd] at h2
    have h3 : a ^ k ≤ a ^ k + b ^ k := by
      have := EReal.add_le_add (le_refl (a ^ k)) (pow_nonneg_asd hb k)
      rwa [EReal.add_zero] at this
    exact le_trans h2 (mul_le_mul_of_nonneg_left h3 (pow_nonneg_asd (ofNat_nonneg 2) k))

private theorem sumRangeR_sub_asd (n : Nat) (f g : Nat → EReal) :
    sumRangeR n (fun i => f i - g i) = sumRangeR n f - sumRangeR n g := by
  induction n with
  | zero => simp [sumRangeR_zero]; grind
  | succ k ih => rw [sumRangeR_succ, sumRangeR_succ, sumRangeR_succ, ih]; grind

private theorem sumRangeR_abs_le_asd (n : Nat) (f : Nat → EReal) :
    (sumRangeR n f).abs ≤ sumRangeR n (fun i => (f i).abs) := by
  induction n with
  | zero => rw [sumRangeR_zero, sumRangeR_zero, abs_of_nonneg (le_refl 0)]; exact le_refl 0
  | succ k ih =>
    rw [sumRangeR_succ, sumRangeR_succ]
    exact le_trans (abs_add_le_asd _ _) (EReal.add_le_add ih (le_refl _))

private theorem sumRangeR_mul_right_asd (n : Nat) (f : Nat → EReal) (c : EReal) :
    sumRangeR n (fun i => f i * c) = sumRangeR n f * c := by
  induction n with
  | zero => rw [sumRangeR_zero, sumRangeR_zero, EReal.zero_mul]
  | succ k ih => rw [sumRangeR_succ, sumRangeR_succ, ih, EReal.add_mul]

private theorem sumRangeR_append_asd (m n : Nat) (f : Nat → EReal) :
    sumRangeR (m + n) f = sumRangeR m f + sumRangeR n (fun i => f (m + i)) := by
  induction n with
  | zero => rw [Nat.add_zero, sumRangeR_zero, EReal.add_zero]
  | succ k ih => rw [← Nat.add_assoc, sumRangeR_succ, ih, sumRangeR_succ, EReal.add_assoc]

private theorem sumRangeR_mono_asd {a b : Nat} (hab : a ≤ b) {f : Nat → EReal}
    (hf : ∀ i, i < b → 0 ≤ f i) : sumRangeR a f ≤ sumRangeR b f := by
  have hsp : b = a + (b - a) := by omega
  rw [hsp, sumRangeR_append_asd]
  have hnn : 0 ≤ sumRangeR (b - a) (fun i => f (a + i)) :=
    sumRangeR_nonneg fun i hi => hf (a + i) (by omega)
  have h := EReal.add_le_add (le_refl (sumRangeR a f)) hnn
  rwa [EReal.add_zero] at h

private theorem exists_nat_floor_asd {x : EReal} (hx : 0 ≤ x) :
    ∃ K : Nat, ofNat K ≤ x ∧ x < ofNat (K + 1) := by
  obtain ⟨N, hN⟩ := exists_nat_gt x
  have haux : ∀ n : Nat, x < ofNat n → ∃ K : Nat, ofNat K ≤ x ∧ x < ofNat (K + 1) := by
    intro n; induction n with
    | zero =>
      intro hlt; rw [ofNat_zero] at hlt
      exact absurd (lt_of_le_of_lt hx hlt) (lt_irrefl 0)
    | succ m ih =>
      intro hlt
      rcases le_total (ofNat m) x with hle | hlt'
      · exact ⟨m, hle, hlt⟩
      · by_cases heq : x = ofNat m
        · exact ⟨m, by rw [heq]; exact le_refl _, hlt⟩
        · exact ih ⟨hlt', heq⟩
  exact haux N hN

/-! ### Part 1: Exact Lower Bound on `|eChar M r - 1|^2` & Discrete Sobolev–Parseval Identity -/

/-- Exact quadratic lower bound on `normSq (eChar M r - 1)` for `1 ≤ r < M`:
    `4 * (min r (M - r))^2 / M^2 ≤ normSq (eChar M r - 1)`. -/
theorem normSq_eChar_sub_one_ge {M r : Nat} (hM : 2 ≤ M) (hr1 : 1 ≤ r) (hrM : r < M) :
    4 * (ofNat (min r (M - r)) * ofNat (min r (M - r))) / (ofNat M * ofNat M) ≤
      normSq (eChar M r - 1) := by
  let u := min r (M - r)
  have hu1 : 1 ≤ u := by dsimp only [u]; omega
  have h2u : 2 * u ≤ M := by dsimp only [u]; omega
  have hMpos : (0 : EReal) < ofNat M := ofNat_pos (by omega)
  let θ : EReal := epi * ofNat u / ofNat M
  have h3p : (0 : EReal) < 3 := ofNat_pos (by decide : 0 < 3)
  have h2p : (0 : EReal) < 2 := ofNat_pos (by decide : 0 < 2)
  have hθ_nn : 0 ≤ θ :=
    div_nonneg (mul_nonneg (le_of_lt (lt_trans h3p epi_gt_three)) (ofNat_nonneg u)) (le_of_lt hMpos)
  have hθ_le : θ ≤ epiHalf := by
    dsimp only [θ]; rw [div_le_iff hMpos]
    have hu_le : ofNat (2 * u) ≤ ofNat M := ofNat_le_iff.mpr h2u
    rw [ofNat_mul] at hu_le
    have h2eq : ofNat 2 = (2 : EReal) := rfl
    rw [h2eq] at hu_le
    have hp_nn : 0 ≤ epiHalf := le_of_lt (lt_trans (div_pos h3p h2p) epiHalf_gt)
    have hm := mul_le_mul_of_nonneg_left hu_le hp_nn
    unfold epi; grind
  have hθ_le2 : θ ≤ 2 := le_trans hθ_le (le_of_lt epiHalf_lt)
  have hcos_eq : ecos (2 * epi * ofNat r / ofNat M) = ecos (2 * θ) := by
    by_cases hru : r ≤ M - r
    · have hu_eq : u = r := by dsimp only [u]; omega
      dsimp only [θ]; rw [hu_eq, div_eq_mul_inv, div_eq_mul_inv]; grind
    · have hu_eq : u = M - r := by dsimp only [u]; omega
      have hsum : 2 * epi * ofNat r / ofNat M + 2 * θ = ofNat 1 * (2 * epi) := by
        dsimp only [θ]; rw [hu_eq]
        have hadd : ofNat r + ofNat (M - r) = ofNat M := by
          rw [← ofNat_add, show r + (M - r) = M by omega]
        have hc := mul_inv_cancel (ne_of_lt hMpos).symm
        simp only [div_eq_mul_inv, ofNat_one]; grind
      have harg : 2 * epi * ofNat r / ofNat M = -(2 * θ) + ofNat 1 * (2 * epi) := by grind
      have h1 := congrArg EComplex.re (cexpI_add_two_epi_nat (-(2 * θ)) 1)
      rw [← harg] at h1
      change ecos (2 * epi * ofNat r / ofNat M) = ecos (-(2 * θ)) at h1
      rw [h1, ecos_neg]
  -- Exact identity `normSq (eChar M r - 1) = 2 * (1 - ecos (2π r / M)) = 4 * (esin θ)^2`!
  have hns_eq : normSq (eChar M r - 1) = 4 * (esin θ * esin θ) := by
    have h1 : normSq (eChar M r - 1) = 2 - 2 * ecos (2 * epi * ofNat r / ofNat M) := by
      unfold normSq eChar
      have hsq := ecos_sq_add_esin_sq (2 * epi * ofNat r / ofNat M)
      change (ecos (2 * epi * ofNat r / ofNat M) - 1) * (ecos (2 * epi * ofNat r / ofNat M) - 1) +
        (esin (2 * epi * ofNat r / ofNat M) - 0) * (esin (2 * epi * ofNat r / ofNat M) - 0) = _
      grind
    rw [h1, hcos_eq, ecos_double]; grind
  rw [hns_eq]
  have hsin_ge := esin_ge_third hθ_nn hθ_le2
  have huM_le : ofNat u / ofNat M ≤ θ / 3 := by
    dsimp only [θ]
    have h3u : 3 * ofNat u ≤ epi * ofNat u :=
      mul_le_mul_of_nonneg_right (le_of_lt epi_gt_three) (ofNat_nonneg u)
    have hd1 := div_le_div_of_nonneg_right h3u (le_of_lt hMpos)
    have hd2 := div_le_div_of_nonneg_right hd1 (le_of_lt h3p)
    have hcancel : 3 * ofNat u / ofNat M / 3 = ofNat u / ofNat M := by
      have hc := mul_inv_cancel (ne_of_lt h3p).symm
      simp only [div_eq_mul_inv]; grind
    rwa [hcancel] at hd2
  have hsin_uM : ofNat u / ofNat M ≤ esin θ := le_trans huM_le hsin_ge
  have huM_nn : 0 ≤ ofNat u / ofNat M := div_nonneg (ofNat_nonneg u) (le_of_lt hMpos)
  have hsq := mul_le_mul hsin_uM hsin_uM huM_nn (le_trans huM_nn hsin_uM)
  have hrew : (ofNat u / ofNat M) * (ofNat u / ofNat M) =
      (ofNat u * ofNat u) / (ofNat M * ofNat M) := by
    simp only [div_eq_mul_inv, inv_mul_rev]; grind
  rw [hrew] at hsq
  have h4p : (0 : EReal) < 4 := ofNat_pos (by decide : 0 < 4)
  have h4sq := mul_le_mul_of_nonneg_left hsq (le_of_lt h4p)
  have h4rew : 4 * ((ofNat u * ofNat u) / (ofNat M * ofNat M)) =
      4 * (ofNat u * ofNat u) / (ofNat M * ofNat M) := by
    simp only [div_eq_mul_inv]; grind
  rwa [h4rew] at h4sq

/-- Real-valued DFT conjugate symmetry: `normSq (dft M f (M - ξ)) = normSq (dft M f ξ)`. -/
theorem normSq_dft_sub {M ξ : Nat} (hM : 0 < M) (f : Nat → EReal) (hξ : ξ ≤ M) :
    normSq (dft M f (M - ξ)) = normSq (dft M f ξ) := by
  have hconj : dft M f (M - ξ) = (dft M f ξ).conj := by
    unfold dft
    rw [sumRangeC_conj]
    apply sumRangeC_congr; intro x _
    have hscale_conj : (scale (f x) (eChar M (ξ * x))).conj = scale (f x) (eChar M (ξ * x)).conj := by
      exact EComplex.ext (by change f x * _ = f x * _; rfl) (by change -(f x * _) = f x * (-_); grind)
    rw [hscale_conj]
    congr 1
    -- Show `eChar M ((M - ξ) * x) = (eChar M (ξ * x)).conj`!
    have hmul_sum : (M - ξ) * x + ξ * x = M * x := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hξ]
    have h1 : eChar M ((M - ξ) * x) * eChar M (ξ * x) = 1 := by
      rw [← eChar_add, hmul_sum, ← eChar_mod hM, Nat.mul_mod_right, eChar_zero]
    have h2 := congrArg (· * (eChar M (ξ * x)).conj) h1
    rw [EComplex.mul_assoc, mul_conj, eChar_normSq, EComplex.one_mul] at h2
    have hof1 : ofEReal (1 : EReal) = (1 : EComplex) := rfl
    rw [hof1, EComplex.mul_one] at h2
    exact h2
  rw [hconj, normSq_conj]

/-- Uncentered cumulative distribution error `G(a) = ∑_{x < a} p(x) - a / M`. -/
noncomputable def cdfErr (M : Nat) (p : Nat → EReal) (a : Nat) : EReal :=
  sumRangeR a p - ofNat a / ofNat M

/-- Mean of `cdfErr M p` over `{0, ..., M - 1}`. -/
noncomputable def cdfErrMean (M : Nat) (p : Nat → EReal) : EReal :=
  (1 / ofNat M) * sumRangeR M (cdfErr M p)

/-- Centered cumulative distribution error `G_c(a) = cdfErr M p a - cdfErrMean M p`. -/
noncomputable def centeredCdfErr (M : Nat) (p : Nat → EReal) (a : Nat) : EReal :=
  cdfErr M p a - cdfErrMean M p

/-- Centered $L^2$ Archimedean discrepancy `(1 / M) ∑_{a < M} (G_c(a))^2`. -/
noncomputable def l2Discrepancy (M : Nat) (p : Nat → EReal) : EReal :=
  (1 / ofNat M) * sumRangeR M (fun a => centeredCdfErr M p a * centeredCdfErr M p a)

theorem l2Discrepancy_nonneg (M : Nat) (p : Nat → EReal) : 0 ≤ l2Discrepancy M p :=
  mul_nonneg (div_nonneg (le_of_lt zero_lt_one) (ofNat_nonneg M))
    (sumRangeR_nonneg fun _ _ => sq_nonneg _)

/-- Exact discrete derivative identity for `dft M (cdfErr M p) ξ` (`1 ≤ ξ < M`):
    `(eChar M (M - ξ) - 1) * dft M (cdfErr M p) ξ = dft M p ξ`! -/
theorem dft_cdfErr_diff_eq {M ξ : Nat} (hM : 2 ≤ M) (hξ1 : 1 ≤ ξ) (hξM : ξ < M)
    {p : Nat → EReal} (hsum1 : sumRangeR M p = 1) :
    (eChar M (M - ξ) - 1) * dft M (cdfErr M p) ξ = dft M p ξ := by
  have hMpos : 0 < M := by omega
  have hMR : (0 : EReal) < ofNat M := ofNat_pos hMpos
  have hG0 : cdfErr M p 0 = 0 := by
    unfold cdfErr; rw [sumRangeR_zero, ofNat_zero, div_eq_mul_inv, EReal.zero_mul]; grind
  have hGM : cdfErr M p M = 0 := by
    unfold cdfErr; rw [hsum1, div_eq_mul_inv, mul_inv_cancel (ne_of_lt hMR).symm]; grind
  have hGstep : ∀ b : Nat, cdfErr M p (b + 1) - cdfErr M p b = p b - 1 / ofNat M := fun b => by
    unfold cdfErr; rw [sumRangeR_succ, ofNat_add, ofNat_one]
    simp only [div_eq_mul_inv]; grind
  -- Step 1: `eChar M (M - ξ) * dft M (cdfErr M p) ξ = ∑_{b < M} scale (cdfErr M p (b + 1)) (eChar M (ξ * b))`!
  have hshift : eChar M (M - ξ) * dft M (cdfErr M p) ξ =
      sumRangeC M (fun b => scale (cdfErr M p (b + 1)) (eChar M (ξ * b))) := by
    unfold dft
    rw [← sumRangeC_mul_left]
    -- Reindex via `M = (M - 1) + 1` and `sumRangeC_shift1`!
    have hM1 : M = (M - 1) + 1 := by omega
    have hL : sumRangeC M (fun a => eChar M (M - ξ) * scale (cdfErr M p a) (eChar M (ξ * a))) =
        sumRangeC (M - 1) (fun b => scale (cdfErr M p (b + 1)) (eChar M (ξ * b))) := by
      conv => lhs; arg 1; rw [hM1]
      rw [sumRangeC_shift1]
      have hz0 : eChar M (M - ξ) * scale (cdfErr M p 0) (eChar M (ξ * 0)) = 0 := by
        rw [hG0]
        exact EComplex.ext (by change _ * (0 * _) - _ * (0 * _) = 0; grind)
                           (by change _ * (0 * _) + _ * (0 * _) = 0; grind)
      rw [hz0]
      have h0add : ∀ z : EComplex, (0 : EComplex) + z = z := fun z =>
        EComplex.ext (EReal.zero_add z.re) (EReal.zero_add z.im)
      rw [h0add]
      apply sumRangeC_congr; intro b _
      have hmul_scale : eChar M (M - ξ) * scale (cdfErr M p (b + 1)) (eChar M (ξ * (b + 1))) =
          scale (cdfErr M p (b + 1)) (eChar M (M - ξ) * eChar M (ξ * (b + 1))) :=
        EComplex.ext (by change _ * (_ * _) - _ * (_ * _) = _ * (_ * _ - _ * _); grind)
                     (by change _ * (_ * _) + _ * (_ * _) = _ * (_ * _ + _ * _); grind)
      rw [hmul_scale, ← eChar_add]
      congr 1
      have harg : (M - ξ) + ξ * (b + 1) = M + ξ * b := by rw [Nat.mul_add, Nat.mul_one]; omega
      rw [harg, ← eChar_mod hMpos, Nat.add_mod_left, eChar_mod hMpos]
    have hR : sumRangeC M (fun b => scale (cdfErr M p (b + 1)) (eChar M (ξ * b))) =
        sumRangeC (M - 1) (fun b => scale (cdfErr M p (b + 1)) (eChar M (ξ * b))) := by
      conv => lhs; rw [hM1, sumRangeC_succ]
      have hM1' : M - 1 + 1 = M := by omega
      rw [hM1', hGM]
      have hzM : scale (0 : EReal) (eChar M (ξ * (M - 1))) = 0 :=
        EComplex.ext (by change 0 * _ = 0; grind) (by change 0 * _ = 0; grind)
      rw [hzM]
      exact EComplex.ext (EReal.add_zero _) (EReal.add_zero _)
    rw [hL, hR]
  -- Step 2: Subtract `dft M (cdfErr M p) ξ`!
  have hsub_mul : (eChar M (M - ξ) - 1) * dft M (cdfErr M p) ξ =
      eChar M (M - ξ) * dft M (cdfErr M p) ξ - dft M (cdfErr M p) ξ :=
    EComplex.ext (by change (_ - 1) * _ - (_ - 0) * _ = (_ * _ - _ * _) - _; grind)
                 (by change (_ - 1) * _ + (_ - 0) * _ = (_ * _ + _ * _) - _; grind)
  rw [hsub_mul, hshift]
  have hsum_sub : ∀ n (f g : Nat → EComplex),
      sumRangeC n f - sumRangeC n g = sumRangeC n (fun b => f b - g b) := by
    intro n f g; induction n with
    | zero =>
      rw [sumRangeC_zero, sumRangeC_zero, sumRangeC_zero]
      exact EComplex.ext (by change (0 : EReal) - 0 = 0; grind) (by change (0 : EReal) - 0 = 0; grind)
    | succ k ih =>
      rw [sumRangeC_succ, sumRangeC_succ, sumRangeC_succ, ← ih]
      exact EComplex.ext (by change (_ + _) - (_ + _) = (_ - _) + (_ - _); grind)
                         (by change (_ + _) - (_ + _) = (_ - _) + (_ - _); grind)
  unfold dft
  rw [hsum_sub]
  have hterm : ∀ b, b < M →
      scale (cdfErr M p (b + 1)) (eChar M (ξ * b)) - scale (cdfErr M p b) (eChar M (ξ * b)) =
      scale (p b) (eChar M (ξ * b)) - scale (1 / ofNat M) (eChar M (ξ * b)) := fun b _ => by
    have hdiff := hGstep b
    exact EComplex.ext
      (by change cdfErr M p (b + 1) * _ - cdfErr M p b * _ = p b * _ - (1 / ofNat M) * _; grind)
      (by change cdfErr M p (b + 1) * _ - cdfErr M p b * _ = p b * _ - (1 / ofNat M) * _; grind)
  rw [sumRangeC_congr hterm, ← hsum_sub, sumRangeC_scale]
  have hortho : sumRangeC M (fun b => eChar M (ξ * b)) = 0 := by
    have h := sumRangeC_eChar_ortho hMpos ξ
    have hne : ξ % M ≠ 0 := by rw [Nat.mod_eq_of_lt hξM]; omega
    rwa [ite_eq_right_of_eq_false _ _ (eq_false hne)] at h
  rw [hortho]
  exact EComplex.ext (by change _ - _ * 0 = _; grind) (by change _ - _ * 0 = _; grind)

/-- **HEADLINE THEOREM 1 — Exact Discrete Sobolev–Parseval $L^2$ Discrepancy Inequality
    (`discrete_sobolev_l2_discrepancy`)**:
    For EVERY `M ≥ 2` and EVERY probability distribution `p` on `{0, ..., M - 1}` (`sumRangeR M p = 1`):
      `l2Discrepancy M p ≤ (1 / 2) * ∑_{h < M / 2 + 1} (if h = 0 then 0 else normSq (dft M p h) / (ofNat h * ofNat h))`! -/
theorem discrete_sobolev_l2_discrepancy {M : Nat} (hM : 2 ≤ M)
    {p : Nat → EReal} (hsum1 : sumRangeR M p = 1) :
    l2Discrepancy M p ≤
      ((1 : EReal) / 2) * sumRangeR (M / 2 + 1)
        (fun h => if h = 0 then 0 else normSq (dft M p h) / (ofNat h * ofNat h)) := by
  have hMpos : 0 < M := by omega
  have hMR : (0 : EReal) < ofNat M := ofNat_pos hMpos
  have hM2p : (0 : EReal) < ofNat M * ofNat M := mul_pos hMR hMR
  have h4p : (0 : EReal) < 4 := ofNat_pos (by decide : 0 < 4)
  -- Step 1: Apply `parseval_dft` to `centeredCdfErr M p`!
  have hpars := parseval_dft hMpos (centeredCdfErr M p)
  -- Check `dft M (centeredCdfErr M p) 0 = 0` and for `1 ≤ ξ < M`, `dft M (centeredCdfErr M p) ξ = dft M (cdfErr M p) ξ`!
  have hdft_c0 : dft M (centeredCdfErr M p) 0 = 0 := by
    unfold dft centeredCdfErr cdfErrMean
    have hre : ∀ x, x < M → scale (cdfErr M p x - (1 / ofNat M) * sumRangeR M (cdfErr M p)) (eChar M (0 * x)) =
        ofEReal (cdfErr M p x - (1 / ofNat M) * sumRangeR M (cdfErr M p)) := fun x _ => by
      rw [Nat.zero_mul, eChar_zero]
      exact EComplex.ext (by unfold ofEReal; change _ * 1 = _; grind) (by unfold ofEReal; change _ * 0 = 0; grind)
    rw [sumRangeC_congr hre]
    have hof : ∀ n (f : Nat → EReal), sumRangeC n (fun x => ofEReal (f x)) = ofEReal (sumRangeR n f) := by
      intro n f; induction n with
      | zero => rfl
      | succ k ih =>
        rw [sumRangeC_succ, sumRangeR_succ, ih]
        exact EComplex.ext rfl (by change (0 : EReal) + 0 = 0; grind)
    rw [hof, sumRangeR_sub_asd, sumRangeR_const]
    have hcan : ofNat M * ((1 / ofNat M) * sumRangeR M (cdfErr M p)) = sumRangeR M (cdfErr M p) := by
      have hc := mul_inv_cancel (ne_of_lt hMR).symm
      simp only [div_eq_mul_inv]; grind
    rw [hcan]
    exact EComplex.ext (by change _ - _ = 0; grind) rfl
  have hdft_cnz : ∀ ξ, 1 ≤ ξ → ξ < M →
      dft M (centeredCdfErr M p) ξ = dft M (cdfErr M p) ξ := fun ξ hξ1 hξM => by
    unfold dft centeredCdfErr
    have hsplit : ∀ x, x < M →
        scale (cdfErr M p x - cdfErrMean M p) (eChar M (ξ * x)) =
        scale (cdfErr M p x) (eChar M (ξ * x)) - scale (cdfErrMean M p) (eChar M (ξ * x)) := fun x _ =>
      EComplex.ext (by change (_ - _) * _ = _ * _ - _ * _; grind)
                   (by change (_ - _) * _ = _ * _ - _ * _; grind)
    have hsum_sub : ∀ n (f g : Nat → EComplex),
        sumRangeC n (fun b => f b - g b) = sumRangeC n f - sumRangeC n g := by
      intro n f g; induction n with
      | zero =>
        rw [sumRangeC_zero, sumRangeC_zero, sumRangeC_zero]
        exact EComplex.ext (by change (0 : EReal) = 0 - 0; grind) (by change (0 : EReal) = 0 - 0; grind)
      | succ k ih =>
        rw [sumRangeC_succ, sumRangeC_succ, sumRangeC_succ, ih]
        exact EComplex.ext (by change (_ - _) + (_ - _) = (_ + _) - (_ + _); grind)
                           (by change (_ - _) + (_ - _) = (_ + _) - (_ + _); grind)
    rw [sumRangeC_congr hsplit, hsum_sub, sumRangeC_scale]
    have hortho : sumRangeC M (fun x => eChar M (ξ * x)) = 0 := by
      have h := sumRangeC_eChar_ortho hMpos ξ
      have hne : ξ % M ≠ 0 := by rw [Nat.mod_eq_of_lt hξM]; omega
      rwa [ite_eq_right_of_eq_false _ _ (eq_false hne)] at h
    rw [hortho]
    exact EComplex.ext (by change _ - _ * 0 = _; grind) (by change _ - _ * 0 = _; grind)
  -- Step 2: Pointwise bound on `normSq (dft M (centeredCdfErr M p) ξ)` for every `ξ < M`!
  have hpt : ∀ ξ, ξ < M →
      normSq (dft M (centeredCdfErr M p) ξ) ≤
      ((ofNat M * ofNat M) / 4) *
        (if ξ = 0 then 0 else normSq (dft M p ξ) / (ofNat (min ξ (M - ξ)) * ofNat (min ξ (M - ξ)))) := fun ξ hξM => by
    by_cases hξ0 : ξ = 0
    · rw [hξ0, hdft_c0, normSq_zero, ite_eq_left_of_eq_true _ _ (eq_true rfl), EReal.mul_zero]
      exact le_refl 0
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hξ0), hdft_cnz ξ (by omega) hξM]
      have hdiff := dft_cdfErr_diff_eq hM (by omega) hξM hsum1
      have hns := congrArg normSq hdiff
      rw [normSq_mul] at hns
      have hlb := normSq_eChar_sub_one_ge (r := M - ξ) hM (by omega) (by omega)
      have hmin_eq : min (M - ξ) (M - (M - ξ)) = min ξ (M - ξ) := by omega
      rw [hmin_eq] at hlb
      let u := min ξ (M - ξ)
      have hu_pos : (0 : EReal) < ofNat u := ofNat_pos (by dsimp only [u]; omega)
      have hu2_pos : (0 : EReal) < ofNat u * ofNat u := mul_pos hu_pos hu_pos
      have hmul := mul_le_mul_of_nonneg_right hlb (normSq_nonneg (dft M (cdfErr M p) ξ))
      rw [hns] at hmul
      -- `4 * u^2 / M^2 * normSq(G) ≤ normSq(p)` -> `normSq(G) ≤ (M^2 / 4) * (normSq(p) / u^2)`!
      have hfac_pos : (0 : EReal) < (ofNat M * ofNat M) / (4 * (ofNat u * ofNat u)) :=
        div_pos hM2p (mul_pos h4p hu2_pos)
      have hstep := mul_le_mul_of_nonneg_left hmul (le_of_lt hfac_pos)
      have hL : (ofNat M * ofNat M) / (4 * (ofNat u * ofNat u)) *
            (4 * (ofNat u * ofNat u) / (ofNat M * ofNat M) * normSq (dft M (cdfErr M p) ξ)) =
          normSq (dft M (cdfErr M p) ξ) := by
        have hcM := mul_inv_cancel (ne_of_lt hMR).symm
        have hc4 := mul_inv_cancel (ne_of_lt h4p).symm
        have hcu := mul_inv_cancel (ne_of_lt hu_pos).symm
        clear hdft_cnz hpars hdiff hns hlb hmul hstep
        simp only [div_eq_mul_inv, inv_mul_rev]; grind
      have hR : (ofNat M * ofNat M) / (4 * (ofNat u * ofNat u)) * normSq (dft M p ξ) =
          ((ofNat M * ofNat M) / 4) * (normSq (dft M p ξ) / (ofNat u * ofNat u)) := by
        simp only [div_eq_mul_inv, inv_mul_rev]; grind
      rwa [hL, hR] at hstep
  have hsum_le := sumRangeR_le hpt
  rw [hpars, sumRangeR_mul_left] at hsum_le
  -- Divide both sides by `M^2`: `l2Discrepancy M p ≤ (1 / 4) * ∑_{1 ≤ ξ < M} normSq(dft M p ξ) / min(ξ, M - ξ)^2`!
  have hl2_quarter : l2Discrepancy M p ≤
      ((1 : EReal) / 4) * sumRangeR M
        (fun ξ => if ξ = 0 then 0 else normSq (dft M p ξ) / (ofNat (min ξ (M - ξ)) * ofNat (min ξ (M - ξ)))) := by
    have hm := mul_le_mul_of_nonneg_left hsum_le (div_nonneg (le_of_lt zero_lt_one) (le_of_lt hM2p))
    have hL : (1 / (ofNat M * ofNat M)) * (ofNat M * sumRangeR M (fun a => centeredCdfErr M p a * centeredCdfErr M p a)) =
        l2Discrepancy M p := by
      unfold l2Discrepancy
      have hcM := mul_inv_cancel (ne_of_lt hMR).symm
      simp only [div_eq_mul_inv, inv_mul_rev]; grind
    have hR : (1 / (ofNat M * ofNat M)) * (((ofNat M * ofNat M) / 4) *
          sumRangeR M (fun ξ => if ξ = 0 then 0 else normSq (dft M p ξ) / (ofNat (min ξ (M - ξ)) * ofNat (min ξ (M - ξ))))) =
        ((1 : EReal) / 4) *
          sumRangeR M (fun ξ => if ξ = 0 then 0 else normSq (dft M p ξ) / (ofNat (min ξ (M - ξ)) * ofNat (min ξ (M - ξ)))) := by
      have hcM := mul_inv_cancel (ne_of_lt hM2p).symm
      simp only [div_eq_mul_inv]; grind
    rwa [hL, hR] at hm
  -- Step 3: Fold `ξ ∈ [0, M)` into `2 * ∑_{h < M / 2 + 1}` via `normSq_dft_sub`!
  let F : Nat → EReal := fun h => if h = 0 then 0 else normSq (dft M p h) / (ofNat h * ofNat h)
  have hF_nn : ∀ h, 0 ≤ F h := fun h => by
    dsimp only [F]
    by_cases h0 : h = 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h0)]; exact le_refl 0
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h0)]
      exact div_nonneg (normSq_nonneg _) (mul_nonneg (ofNat_nonneg h) (ofNat_nonneg h))
  have hfold : sumRangeR M
      (fun ξ => if ξ = 0 then 0 else normSq (dft M p ξ) / (ofNat (min ξ (M - ξ)) * ofNat (min ξ (M - ξ)))) ≤
      2 * sumRangeR (M / 2 + 1) F := by
    let H := M / 2 + 1
    have hHM : H ≤ M := by dsimp only [H]; omega
    have hsp : M = H + (M - H) := by omega
    conv => lhs; arg 1; rw [hsp]
    rw [sumRangeR_append_asd]
    -- Part A: `ξ < H` has `min ξ (M - ξ) = ξ`!
    have hA : sumRangeR H
        (fun ξ => if ξ = 0 then 0 else normSq (dft M p ξ) / (ofNat (min ξ (M - ξ)) * ofNat (min ξ (M - ξ)))) =
        sumRangeR H F := by
      apply sumRangeR_congr; intro ξ hξ
      dsimp only [F]
      have hmin : min ξ (M - ξ) = ξ := by dsimp only [H] at hξ; omega
      rw [hmin]
    -- Part B: `i < M - H` maps `ξ = H + i` to `h = M - (H + i) ∈ [1, M - H] ⊆ [0, H)`!
    have hB : sumRangeR (M - H)
        (fun i => if H + i = 0 then 0 else
          normSq (dft M p (H + i)) / (ofNat (min (H + i) (M - (H + i))) * ofNat (min (H + i) (M - (H + i))))) ≤
        sumRangeR H F := by
      have hrew : sumRangeR (M - H)
          (fun i => if H + i = 0 then 0 else
            normSq (dft M p (H + i)) / (ofNat (min (H + i) (M - (H + i))) * ofNat (min (H + i) (M - (H + i))))) =
          sumRangeR (M - H) (fun i => F (M - (H + i))) := by
        apply sumRangeR_congr; intro i hi
        have hne1 : H + i ≠ 0 := by dsimp only [H]; omega
        have hne2 : M - (H + i) ≠ 0 := by omega
        have hmin : min (H + i) (M - (H + i)) = M - (H + i) := by dsimp only [H] at hi ⊢; omega
        dsimp only [F]
        rw [ite_eq_right_of_eq_false _ _ (eq_false hne1), ite_eq_right_of_eq_false _ _ (eq_false hne2), hmin]
        have hsym : normSq (dft M p (H + i)) = normSq (dft M p (M - (H + i))) := by
          have h := normSq_dft_sub hMpos p (ξ := H + i) (by omega)
          exact h.symm
        rw [hsym]
      rw [hrew]
      -- Reindex `i ↦ M - H - 1 - i` (`M - (H + i) = 1 + (M - H - 1 - i)`)!
      have hrev : sumRangeR (M - H) (fun i => F (M - (H + i))) =
          sumRangeR (M - H) (fun j => F (1 + j)) := by
        refine SyracuseEntropy.sumRangeR_bij (M - H) (fun i => M - H - 1 - i) (fun j => M - H - 1 - j)
          (fun j => F (1 + j)) (fun i hi => by omega) (fun j hj => by omega)
          (fun i hi => by omega) (fun j hj => by omega) |> fun h => ?_
        rw [← h]
        apply sumRangeR_congr; intro i hi
        congr 1; omega
      rw [hrev]
      have hshiftF : sumRangeR (M - H + 1) F = F 0 + sumRangeR (M - H) (fun j => F (1 + j)) := by
        rw [show M - H + 1 = 1 + (M - H) by omega, sumRangeR_append_asd, sumRangeR_succ, sumRangeR_zero, EReal.zero_add]
      have hF0 : F 0 = 0 := by dsimp only [F]; rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
      rw [hF0, EReal.zero_add] at hshiftF
      rw [← hshiftF]
      exact sumRangeR_mono_asd (by dsimp only [H]; omega) (fun j _ => hF_nn j)
    rw [hA]
    have hsum2 := EReal.add_le_add (le_refl (sumRangeR H F)) hB
    have h2eq : sumRangeR H F + sumRangeR H F = 2 * sumRangeR H F := by grind
    rwa [h2eq] at hsum2
  refine le_trans hl2_quarter ?_
  have h14_nn : (0 : EReal) ≤ (1 : EReal) / 4 := div_nonneg (le_of_lt zero_lt_one) (ofNat_nonneg 4)
  have hm := mul_le_mul_of_nonneg_left hfold h14_nn
  have h24 : ((1 : EReal) / 4) * (2 * sumRangeR (M / 2 + 1) F) = ((1 : EReal) / 2) * sumRangeR (M / 2 + 1) F := by
    have h2p : (0 : EReal) < 2 := ofNat_pos (by decide : 0 < 2)
    have hc2 := mul_inv_cancel (ne_of_lt h2p).symm
    have h42 : (4 : EReal) = 2 * 2 := by grind
    simp only [div_eq_mul_inv, h42, inv_mul_rev]; grind
  rwa [h24] at hm

/-! ### Part 2: Telescoping Harmonic-Square Tails & Unconditional $L^2$ Discrepancy of `syrProb n` -/

/-- Exact telescoping identity `∑_{i < k} 1 / ((a + i) * (a + i + 1)) = 1 / a - 1 / (a + k)` (`a ≥ 1`). -/
private theorem sumRangeR_inv_consec_eq {a : Nat} (ha : 1 ≤ a) (k : Nat) :
    sumRangeR k (fun i => (1 : EReal) / (ofNat (a + i) * ofNat (a + i + 1))) =
      1 / ofNat a - 1 / ofNat (a + k) := by
  induction k with
  | zero => rw [Nat.add_zero, sumRangeR_zero]; grind
  | succ k ih =>
    rw [sumRangeR_succ, ih]
    have ha1 : (0 : EReal) < ofNat (a + k) := ofNat_pos (by omega)
    have ha2 : (0 : EReal) < ofNat (a + k + 1) := ofNat_pos (by omega)
    have hdiff : (1 : EReal) / (ofNat (a + k) * ofNat (a + k + 1)) =
        1 / ofNat (a + k) - 1 / ofNat (a + k + 1) := by
      have hc1 := mul_inv_cancel (ne_of_lt ha1).symm
      have hc2 := mul_inv_cancel (ne_of_lt ha2).symm
      have hadd : ofNat (a + k + 1) = ofNat (a + k) + 1 := by rw [ofNat_add, ofNat_one]
      simp only [div_eq_mul_inv, inv_mul_rev]; grind
    rw [hdiff, show a + (k + 1) = a + k + 1 by omega]; grind

/-- Elementary bound `∑_{h < N} (if h = 0 then 0 else 1 / h^2) ≤ 2` for EVERY `N`. -/
private theorem sumRangeR_inv_sq_le_two (N : Nat) :
    sumRangeR N (fun h => if h = 0 then 0 else (1 : EReal) / (ofNat h * ofNat h)) ≤ 2 := by
  cases N with
  | zero => rw [sumRangeR_zero]; exact ofNat_nonneg 2
  | succ N1 =>
    cases N1 with
    | zero =>
      rw [sumRangeR_succ, sumRangeR_zero, EReal.zero_add, ite_eq_left_of_eq_true _ _ (eq_true rfl)]
      exact ofNat_nonneg 2
    | succ k =>
      -- `N = k + 2 = 2 + k`: split `[0, 2)` + `[2, k + 2)`!
      rw [show k + 1 + 1 = 2 + k by omega, sumRangeR_append_asd]
      have hhead : sumRangeR 2 (fun h => if h = 0 then 0 else (1 : EReal) / (ofNat h * ofNat h)) = 1 := by
        rw [sumRangeR_succ, sumRangeR_succ, sumRangeR_zero, EReal.zero_add,
            ite_eq_left_of_eq_true _ _ (eq_true rfl), ite_eq_right_of_eq_false _ _ (eq_false (by decide)),
            EReal.zero_add, ofNat_one, EReal.one_mul, div_eq_mul_inv, inv_one_asd, EReal.one_mul]
      rw [hhead]
      have htail : sumRangeR k (fun i => if 2 + i = 0 then 0 else (1 : EReal) / (ofNat (2 + i) * ofNat (2 + i))) ≤ 1 := by
        have hle : sumRangeR k (fun i => if 2 + i = 0 then 0 else (1 : EReal) / (ofNat (2 + i) * ofNat (2 + i))) ≤
            sumRangeR k (fun i => (1 : EReal) / (ofNat (1 + i) * ofNat (1 + i + 1))) := by
          apply sumRangeR_le; intro i _
          rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
          have hp1 : (0 : EReal) < ofNat (1 + i) * ofNat (1 + i + 1) :=
            mul_pos (ofNat_pos (by omega)) (ofNat_pos (by omega))
          have hp2 : (0 : EReal) < ofNat (2 + i) * ofNat (2 + i) :=
            mul_pos (ofNat_pos (by omega)) (ofNat_pos (by omega))
          have hle_den : ofNat (1 + i) * ofNat (1 + i + 1) ≤ ofNat (2 + i) * ofNat (2 + i) := by
            rw [← ofNat_mul, ← ofNat_mul]
            exact ofNat_le_iff.mpr (Nat.mul_le_mul (by omega) (by omega))
          have hm := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hle_den (le_of_lt (inv_pos hp2))) (le_of_lt (inv_pos hp1))
          have hc1 := mul_inv_cancel (ne_of_lt hp1).symm
          have hc2 := mul_inv_cancel (ne_of_lt hp2).symm
          simp only [div_eq_mul_inv]; grind
        refine le_trans hle ?_
        rw [sumRangeR_inv_consec_eq (a := 1) (Nat.le_refl 1) k, ofNat_one, div_eq_mul_inv, inv_one_asd, EReal.one_mul]
        have hnn : (0 : EReal) ≤ 1 / ofNat (1 + k) := div_nonneg (le_of_lt zero_lt_one) (ofNat_nonneg _)
        grind
      have h := EReal.add_le_add (le_refl (1 : EReal)) htail
      have h11 : (1 : EReal) + 1 = 2 := by rw [← ofNat_one, ← ofNat_add]; rfl
      rwa [h11] at h

/-- Elementary tail bound `∑_{i < k} 1 / (a + i)^2 ≤ 1 / (a - 1)` for `a ≥ 2`. -/
private theorem sumRangeR_inv_sq_tail_le {a : Nat} (ha : 2 ≤ a) (k : Nat) :
    sumRangeR k (fun i => (1 : EReal) / (ofNat (a + i) * ofNat (a + i))) ≤ 1 / ofNat (a - 1) := by
  have hle : sumRangeR k (fun i => (1 : EReal) / (ofNat (a + i) * ofNat (a + i))) ≤
      sumRangeR k (fun i => (1 : EReal) / (ofNat (a - 1 + i) * ofNat (a - 1 + i + 1))) := by
    apply sumRangeR_le; intro i _
    have hp1 : (0 : EReal) < ofNat (a - 1 + i) * ofNat (a - 1 + i + 1) :=
      mul_pos (ofNat_pos (by omega)) (ofNat_pos (by omega))
    have hp2 : (0 : EReal) < ofNat (a + i) * ofNat (a + i) :=
      mul_pos (ofNat_pos (by omega)) (ofNat_pos (by omega))
    have hle_den : ofNat (a - 1 + i) * ofNat (a - 1 + i + 1) ≤ ofNat (a + i) * ofNat (a + i) := by
      rw [← ofNat_mul, ← ofNat_mul]
      exact ofNat_le_iff.mpr (Nat.mul_le_mul (by omega) (by omega))
    have hm := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hle_den (le_of_lt (inv_pos hp2))) (le_of_lt (inv_pos hp1))
    have hc1 := mul_inv_cancel (ne_of_lt hp1).symm
    have hc2 := mul_inv_cancel (ne_of_lt hp2).symm
    simp only [div_eq_mul_inv]; grind
  refine le_trans hle ?_
  rw [sumRangeR_inv_consec_eq (a := a - 1) (by omega) k]
  have hnn : (0 : EReal) ≤ 1 / ofNat (a - 1 + k) := div_nonneg (le_of_lt zero_lt_one) (ofNat_nonneg _)
  grind

/-- Zero-root finite-argmax power lemma: if `0 ≤ w i`, `0 ≤ x i`, `(x i)^p ≤ U` for all `i < N`,
    and `sumRangeR N w ≤ W`, then `(sumRangeR N (fun i => w i * x i)) ^ p ≤ W ^ p * U`! -/
private theorem sumRangeR_weighted_pow_le {N p : Nat} (hp : 1 ≤ p) {w x : Nat → EReal} {W U : EReal}
    (hw : ∀ i, i < N → 0 ≤ w i) (hx : ∀ i, i < N → 0 ≤ x i)
    (hU0 : 0 ≤ U) (hW0 : 0 ≤ W)
    (hxp : ∀ i, i < N → (x i) ^ p ≤ U) (hwsum : sumRangeR N w ≤ W) :
    (sumRangeR N (fun i => w i * x i)) ^ p ≤ W ^ p * U := by
  cases N with
  | zero =>
    rw [sumRangeR_zero]
    cases p with
    | zero => omega
    | succ q =>
      change (0 : EReal) ^ q * 0 ≤ W ^ (q + 1) * U
      rw [EReal.mul_zero]
      exact mul_nonneg (pow_nonneg_asd hW0 (q + 1)) hU0
  | succ N1 =>
    -- Find actual argmax `i0 < N1 + 1` attaining `max_{i < N1 + 1} x i`!
    have hex_max : ∀ m : Nat, ∃ i0 : Nat, i0 < m + 1 ∧ ∀ i, i < m + 1 → x i ≤ x i0 := by
      intro m; induction m with
      | zero => exact ⟨0, by omega, fun i hi => by rw [show i = 0 by omega]; exact le_refl _⟩
      | succ m ih =>
        obtain ⟨i0, hi0, hmax⟩ := ih
        rcases le_total (x i0) (x (m + 1)) with hle | hge
        · refine ⟨m + 1, by omega, fun i hi => ?_⟩
          by_cases heq : i = m + 1
          · rw [heq]; exact le_refl _
          · exact le_trans (hmax i (by omega)) hle
        · refine ⟨i0, by omega, fun i hi => ?_⟩
          by_cases heq : i = m + 1
          · rw [heq]; exact hge
          · exact hmax i (by omega)
    obtain ⟨i0, hi0, hmax⟩ := hex_max N1
    have hsum_le : sumRangeR (N1 + 1) (fun i => w i * x i) ≤ W * x i0 := by
      have h1 : sumRangeR (N1 + 1) (fun i => w i * x i) ≤ sumRangeR (N1 + 1) (fun i => w i * x i0) :=
        sumRangeR_le fun i hi => mul_le_mul_of_nonneg_left (hmax i hi) (hw i hi)
      rw [sumRangeR_mul_right_asd] at h1
      exact le_trans h1 (mul_le_mul_of_nonneg_right hwsum (hx i0 hi0))
    have hsum_nn : 0 ≤ sumRangeR (N1 + 1) (fun i => w i * x i) :=
      sumRangeR_nonneg fun i hi => mul_nonneg (hw i hi) (hx i hi)
    have hp := pow_le_pow_asd hsum_nn hsum_le p
    rw [mul_pow_asd] at hp
    exact le_trans hp (mul_le_mul_of_nonneg_left (hxp i0 hi0) (pow_nonneg_asd hW0 p))

/-- Elementary 3-adic valuation bound: `1 ≤ h → h < 3 ^ m → v3 h < m`. -/
private theorem v3_lt_of_lt_pow3 {h m : Nat} (hh : 1 ≤ h) (hlt : h < 3 ^ m) : v3 h < m := by
  obtain ⟨hfact, hmod3⟩ := mul_pow3_v3_free3 hh
  have hfree_pos : 1 ≤ free3 h := by
    by_cases h0 : free3 h = 0
    · rw [h0, Nat.mul_zero] at hfact; omega
    · omega
  have hpow_le : 3 ^ v3 h ≤ h := by
    have := Nat.mul_le_mul_left (3 ^ v3 h) hfree_pos
    rw [Nat.mul_one, hfact] at this; exact this
  by_cases hlt' : v3 h < m
  · exact hlt'
  · exfalso
    have hge : 3 ^ m ≤ 3 ^ v3 h := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega)
    omega


/-! ### Part 3: Exact Zero-Error Monotonicity-to-$L^\infty$ Interval Discrepancy Theorem -/

/-- Exact wrap-around forward monotonicity of `centeredCdfErr M p`:
    `centeredCdfErr M p ((x + t) % M) ≥ centeredCdfErr M p x - ofNat t / ofNat M`
    for ALL `x < M`, `t < M`! -/
private theorem centeredCdfErr_fwd_ge {M : Nat} (hM : 1 ≤ M)
    {p : Nat → EReal} (hp_nn : ∀ i, i < M → 0 ≤ p i) (hsum1 : sumRangeR M p = 1)
    {x t : Nat} (hx : x < M) (ht : t < M) :
    centeredCdfErr M p x - ofNat t / ofNat M ≤ centeredCdfErr M p ((x + t) % M) := by
  have hMR : (0 : EReal) < ofNat M := ofNat_pos (by omega)
  unfold centeredCdfErr cdfErr
  by_cases hlt : x + t < M
  · rw [Nat.mod_eq_of_lt hlt]
    have hmono : sumRangeR x p ≤ sumRangeR (x + t) p := sumRangeR_mono_asd (by omega) (fun i hi => hp_nn i (by omega))
    have hadd : ofNat (x + t) / ofNat M = ofNat x / ofNat M + ofNat t / ofNat M := by
      rw [ofNat_add]; simp only [div_eq_mul_inv]; grind
    rw [hadd]; grind
  · have hmod : (x + t) % M = x + t - M := by
      conv => lhs; arg 1; rw [show x + t = M + (x + t - M) by omega]
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    have hF1 : 0 ≤ sumRangeR (x + t - M) p := sumRangeR_nonneg fun i hi => hp_nn i (by omega)
    have hF2 : sumRangeR x p ≤ 1 := by
      rw [← hsum1]; exact sumRangeR_mono_asd (by omega) hp_nn
    have hrat : ofNat (x + t - M) / ofNat M = ofNat x / ofNat M + ofNat t / ofNat M - 1 := by
      have hM_eq : ofNat (x + t - M) + ofNat M = ofNat x + ofNat t := by
        rw [← ofNat_add, ← ofNat_add]; congr 1; omega
      have hc := mul_inv_cancel (ne_of_lt hMR).symm
      simp only [div_eq_mul_inv]; grind
    rw [hrat]; grind

/-- Exact wrap-around backward monotonicity of `centeredCdfErr M p`:
    `centeredCdfErr M p ((x + M - t) % M) ≤ centeredCdfErr M p x + ofNat t / ofNat M`
    for ALL `x < M`, `t < M`! -/
private theorem centeredCdfErr_bwd_le {M : Nat} (hM : 1 ≤ M)
    {p : Nat → EReal} (hp_nn : ∀ i, i < M → 0 ≤ p i) (hsum1 : sumRangeR M p = 1)
    {x t : Nat} (hx : x < M) (ht : t < M) :
    centeredCdfErr M p ((x + M - t) % M) ≤ centeredCdfErr M p x + ofNat t / ofNat M := by
  have hMR : (0 : EReal) < ofNat M := ofNat_pos (by omega)
  unfold centeredCdfErr cdfErr
  by_cases htx : t ≤ x
  · have hmod : (x + M - t) % M = x - t := by
      have h1 : x + M - t = M + (x - t) := by omega
      rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    have hmono : sumRangeR (x - t) p ≤ sumRangeR x p := sumRangeR_mono_asd (by omega) (fun i hi => hp_nn i (by omega))
    have hsub : ofNat (x - t) / ofNat M = ofNat x / ofNat M - ofNat t / ofNat M := by
      have h1 : ofNat (x - t) + ofNat t = ofNat x := by rw [← ofNat_add]; congr 1; omega
      simp only [div_eq_mul_inv]; grind
    rw [hsub]; grind
  · have hmod : (x + M - t) % M = x + M - t := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    have hF1 : sumRangeR (x + M - t) p ≤ 1 := by
      rw [← hsum1]; exact sumRangeR_mono_asd (by omega) hp_nn
    have hF2 : 0 ≤ sumRangeR x p := sumRangeR_nonneg fun i hi => hp_nn i (by omega)
    have hrat : ofNat (x + M - t) / ofNat M = ofNat x / ofNat M + 1 - ofNat t / ofNat M := by
      have h1 : ofNat (x + M - t) + ofNat t = ofNat x + ofNat M := by
        rw [← ofNat_add, ← ofNat_add]; congr 1; omega
      have hc := mul_inv_cancel (ne_of_lt hMR).symm
      simp only [div_eq_mul_inv]; grind
    rw [hrat]; grind

/-- Uniform bound `(centeredCdfErr M p x).abs ≤ 1` for every `x < M` and every probability distribution `p`! -/
private theorem centeredCdfErr_abs_le_one {M : Nat} (hM : 1 ≤ M)
    {p : Nat → EReal} (hp_nn : ∀ i, i < M → 0 ≤ p i) (hsum1 : sumRangeR M p = 1)
    {x : Nat} (hx : x < M) :
    (centeredCdfErr M p x).abs ≤ 1 := by
  have hMR : (0 : EReal) < ofNat M := ofNat_pos (by omega)
  have hdiff_le : ∀ y, y < M → (cdfErr M p x - cdfErr M p y).abs ≤ 1 := fun y hy => by
    unfold cdfErr
    have hFx0 : 0 ≤ sumRangeR x p := sumRangeR_nonneg fun i hi => hp_nn i (by omega)
    have hFx1 : sumRangeR x p ≤ 1 := by rw [← hsum1]; exact sumRangeR_mono_asd (by omega) hp_nn
    have hFy0 : 0 ≤ sumRangeR y p := sumRangeR_nonneg fun i hi => hp_nn i (by omega)
    have hFy1 : sumRangeR y p ≤ 1 := by rw [← hsum1]; exact sumRangeR_mono_asd (by omega) hp_nn
    by_cases hxy : y ≤ x
    · have hF_ge : 0 ≤ sumRangeR x p - sumRangeR y p := by
        have := sumRangeR_mono_asd hxy (fun i hi => hp_nn i (by omega)); grind
      have hF_le : sumRangeR x p - sumRangeR y p ≤ 1 := by grind
      have hR_ge : (0 : EReal) ≤ ofNat x / ofNat M - ofNat y / ofNat M := by
        have h := ofNat_le_iff.mpr hxy
        have hd := div_le_div_of_nonneg_right h (le_of_lt hMR); grind
      have hR_le : ofNat x / ofNat M - ofNat y / ofNat M ≤ 1 := by
        have h1 : ofNat x / ofNat M ≤ 1 := by
          rw [div_le_iff hMR, EReal.one_mul]; exact ofNat_le_iff.mpr (by omega)
        have h2 : (0 : EReal) ≤ ofNat y / ofNat M := div_nonneg (ofNat_nonneg y) (le_of_lt hMR)
        grind
      rcases le_total 0 ((sumRangeR x p - ofNat x / ofNat M) - (sumRangeR y p - ofNat y / ofNat M)) with h | h
      · rw [abs_of_nonneg h]; grind
      · rw [abs_of_nonpos h]; grind
    · have hyx : x ≤ y := by omega
      have hF_ge : 0 ≤ sumRangeR y p - sumRangeR x p := by
        have := sumRangeR_mono_asd hyx (fun i hi => hp_nn i (by omega)); grind
      have hF_le : sumRangeR y p - sumRangeR x p ≤ 1 := by grind
      have hR_ge : (0 : EReal) ≤ ofNat y / ofNat M - ofNat x / ofNat M := by
        have h := ofNat_le_iff.mpr hyx
        have hd := div_le_div_of_nonneg_right h (le_of_lt hMR); grind
      have hR_le : ofNat y / ofNat M - ofNat x / ofNat M ≤ 1 := by
        have h1 : ofNat y / ofNat M ≤ 1 := by
          rw [div_le_iff hMR, EReal.one_mul]; exact ofNat_le_iff.mpr (by omega)
        have h2 : (0 : EReal) ≤ ofNat x / ofNat M := div_nonneg (ofNat_nonneg x) (le_of_lt hMR)
        grind
      rcases le_total 0 ((sumRangeR x p - ofNat x / ofNat M) - (sumRangeR y p - ofNat y / ofNat M)) with h | h
      · rw [abs_of_nonneg h]; grind
      · rw [abs_of_nonpos h]; grind
  have hrew : centeredCdfErr M p x = (1 / ofNat M) * sumRangeR M (fun y => cdfErr M p x - cdfErr M p y) := by
    unfold centeredCdfErr cdfErrMean
    rw [sumRangeR_sub_asd, sumRangeR_const]
    have hc := mul_inv_cancel (ne_of_lt hMR).symm
    simp only [div_eq_mul_inv]; grind
  rw [hrew, abs_mul_eq_asd, abs_of_nonneg (div_nonneg (le_of_lt zero_lt_one) (le_of_lt hMR))]
  have h1 := le_trans (sumRangeR_abs_le_asd M (fun y => cdfErr M p x - cdfErr M p y)) (sumRangeR_le hdiff_le)
  rw [sumRangeR_const, EReal.mul_one] at h1
  have hm := mul_le_mul_of_nonneg_left h1 (div_nonneg (le_of_lt zero_lt_one) (le_of_lt hMR))
  have hc : (1 / ofNat M) * ofNat M = 1 := by
    rw [div_eq_mul_inv, EReal.one_mul, EReal.mul_comm, mul_inv_cancel (ne_of_lt hMR).symm]
  rwa [hc] at hm

/-- Exact zero-error pointwise cube bound: `(centeredCdfErr M p x).abs ^ 3 ≤ 8 * l2Discrepancy M p`
    for EVERY `M ≥ 2`, EVERY probability distribution `p`, and EVERY `x < M`! -/
theorem centeredCdfErr_abs_pow3_le_l2 {M : Nat} (hM : 2 ≤ M)
    {p : Nat → EReal} (hp_nn : ∀ i, i < M → 0 ≤ p i) (hsum1 : sumRangeR M p = 1)
    {x : Nat} (hx : x < M) :
    (centeredCdfErr M p x).abs ^ 3 ≤ 8 * l2Discrepancy M p := by
  let Δ := (centeredCdfErr M p x).abs
  have hΔ0 : 0 ≤ Δ := abs_nonneg _
  have hΔ1 : Δ ≤ 1 := centeredCdfErr_abs_le_one (by omega) hp_nn hsum1 hx
  have hMR : (0 : EReal) < ofNat M := ofNat_pos (by omega)
  have h2p : (0 : EReal) < 2 := ofNat_pos (by decide : 0 < 2)
  have h4p : (0 : EReal) < 4 := ofNat_pos (by decide : 0 < 4)
  have h8p : (0 : EReal) < 8 := ofNat_pos (by decide : 0 < 8)
  -- Pick `K : Nat` with `ofNat K ≤ ofNat M * Δ / 2 < ofNat (K + 1)`!
  have hMΔ_nn : 0 ≤ ofNat M * Δ / 2 := div_nonneg (mul_nonneg (le_of_lt hMR) hΔ0) (le_of_lt h2p)
  obtain ⟨K, hK_le, hK_gt⟩ := exists_nat_floor_asd hMΔ_nn
  -- Note `K + 1 ≤ M` because `ofNat K ≤ ofNat M / 2 < ofNat M` (since `M ≥ 2` and `Δ ≤ 1`)!
  have hK1_le_M : K + 1 ≤ M := by
    have h1 : ofNat M * Δ / 2 ≤ ofNat M / 2 :=
      div_le_div_of_nonneg_right (by have := mul_le_mul_of_nonneg_left hΔ1 (le_of_lt hMR); rwa [EReal.mul_one] at this) (le_of_lt h2p)
    have h2 : ofNat K ≤ ofNat M / 2 := le_trans hK_le h1
    have h3 : ofNat (2 * K) ≤ ofNat M := by
      have hm := mul_le_mul_of_nonneg_left h2 (le_of_lt h2p)
      have hcan : (2 : EReal) * (ofNat M / 2) = ofNat M := by
        rw [div_eq_mul_inv, EReal.mul_comm (ofNat M), ← EReal.mul_assoc, mul_inv_cancel (ne_of_lt h2p).symm, EReal.one_mul]
      rw [hcan] at hm
      rwa [ofNat_mul]
    have hnat : 2 * K ≤ M := ofNat_le_iff.mp h3
    omega
  -- Construct bijection `g : ℤ/Mℤ → ℤ/Mℤ` such that for all `t < K + 1`, `Δ / 2 ≤ (centeredCdfErr M p (g t)).abs`!
  have hsum_ge : ofNat (K + 1) * (Δ * Δ / 4) ≤ sumRangeR M (fun y => centeredCdfErr M p y * centeredCdfErr M p y) := by
    rcases le_total 0 (centeredCdfErr M p x) with hpos | hneg
    · -- Forward shift `g t = (x + t) % M`, inverse `ginv y = (y + M - x) % M`!
      have hbij := SyracuseEntropy.sumRangeR_bij M (fun t => (x + t) % M) (fun y => (y + M - x) % M)
        (fun y => centeredCdfErr M p y * centeredCdfErr M p y)
        (fun _ _ => Nat.mod_lt _ (by omega)) (fun _ _ => Nat.mod_lt _ (by omega))
        (fun t ht => by
          by_cases hlt : x + t < M
          · rw [Nat.mod_eq_of_lt hlt, show x + t + M - x = M + t by omega, Nat.add_mod_left, Nat.mod_eq_of_lt ht]
          · have hmod : (x + t) % M = x + t - M := by
              conv => lhs; arg 1; rw [show x + t = M + (x + t - M) by omega]
              rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
            rw [hmod, show x + t - M + M - x = t by omega, Nat.mod_eq_of_lt ht])
        (fun y hy => by
          by_cases hxy : x ≤ y
          · have hmod : (y + M - x) % M = y - x := by
              rw [show y + M - x = M + (y - x) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
            rw [hmod, show x + (y - x) = y by omega, Nat.mod_eq_of_lt hy]
          · rw [Nat.mod_eq_of_lt (by omega : y + M - x < M),
                show x + (y + M - x) = M + y by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hy])
      rw [← hbij]
      refine le_trans ?_ (sumRangeR_mono_asd hK1_le_M (fun _ _ => sq_nonneg _))
      rw [← sumRangeR_const (K + 1)]
      apply sumRangeR_le; intro t ht
      have ht_le : ofNat t / ofNat M ≤ Δ / 2 := by
        rw [div_le_iff hMR]
        have h1 : ofNat t ≤ ofNat K := ofNat_le_iff.mpr (by omega)
        have h2 : ofNat M * Δ / 2 = Δ / 2 * ofNat M := by simp only [div_eq_mul_inv]; grind
        rw [← h2]; exact le_trans h1 hK_le
      have hge := centeredCdfErr_fwd_ge (by omega) hp_nn hsum1 hx (by omega : t < M)
      have hΔeq : centeredCdfErr M p x = Δ := (abs_of_nonneg hpos).symm
      rw [hΔeq] at hge
      have hhalf : Δ / 2 ≤ centeredCdfErr M p ((x + t) % M) := by
        have hhalf_eq : Δ - Δ / 2 = Δ / 2 := by
          have hc2 := mul_inv_cancel (ne_of_lt h2p).symm
          clear hp_nn hbij hge ht_le; simp only [div_eq_mul_inv]; grind
        clear hp_nn hbij; grind
      have hsq := mul_le_mul hhalf hhalf (div_nonneg hΔ0 (le_of_lt h2p)) (le_trans (div_nonneg hΔ0 (le_of_lt h2p)) hhalf)
      have hrew : (Δ / 2) * (Δ / 2) = Δ * Δ / 4 := by
        have h42 : (4 : EReal) = 2 * 2 := by grind
        simp only [div_eq_mul_inv, h42, inv_mul_rev]; grind
      rwa [hrew] at hsq
    · -- Backward shift `g t = (x + M - t) % M`, inverse `ginv y = (x + M - y) % M`!
      have hbij := SyracuseEntropy.sumRangeR_bij M (fun t => (x + M - t) % M) (fun y => (x + M - y) % M)
        (fun y => centeredCdfErr M p y * centeredCdfErr M p y)
        (fun _ _ => Nat.mod_lt _ (by omega)) (fun _ _ => Nat.mod_lt _ (by omega))
        (fun t ht => by
          by_cases htx : t ≤ x
          · have hmod : (x + M - t) % M = x - t := by
              rw [show x + M - t = M + (x - t) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
            rw [hmod, show x + M - (x - t) = M + t by omega, Nat.add_mod_left, Nat.mod_eq_of_lt ht]
          · rw [Nat.mod_eq_of_lt (by omega : x + M - t < M),
                show x + M - (x + M - t) = t by omega, Nat.mod_eq_of_lt ht])
        (fun y hy => by
          by_cases hyx : y ≤ x
          · have hmod : (x + M - y) % M = x - y := by
              rw [show x + M - y = M + (x - y) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
            rw [hmod, show x + M - (x - y) = M + y by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hy]
          · rw [Nat.mod_eq_of_lt (by omega : x + M - y < M),
                show x + M - (x + M - y) = y by omega, Nat.mod_eq_of_lt hy])
      rw [← hbij]
      refine le_trans ?_ (sumRangeR_mono_asd hK1_le_M (fun _ _ => sq_nonneg _))
      rw [← sumRangeR_const (K + 1)]
      apply sumRangeR_le; intro t ht
      have ht_le : ofNat t / ofNat M ≤ Δ / 2 := by
        rw [div_le_iff hMR]
        have h1 : ofNat t ≤ ofNat K := ofNat_le_iff.mpr (by omega)
        have h2 : ofNat M * Δ / 2 = Δ / 2 * ofNat M := by simp only [div_eq_mul_inv]; grind
        rw [← h2]; exact le_trans h1 hK_le
      have hle := centeredCdfErr_bwd_le (by omega) hp_nn hsum1 hx (by omega : t < M)
      have hΔeq : centeredCdfErr M p x = -Δ := by
        have := abs_of_nonpos hneg; dsimp only [Δ]; grind
      rw [hΔeq] at hle
      have hhalf : Δ / 2 ≤ -centeredCdfErr M p ((x + M - t) % M) := by
        have hhalf_eq : Δ - Δ / 2 = Δ / 2 := by
          have hc2 := mul_inv_cancel (ne_of_lt h2p).symm
          clear hp_nn hbij hle ht_le; simp only [div_eq_mul_inv]; grind
        clear hp_nn hbij; grind
      have hsq := mul_le_mul hhalf hhalf (div_nonneg hΔ0 (le_of_lt h2p)) (le_trans (div_nonneg hΔ0 (le_of_lt h2p)) hhalf)
      have hrew : (Δ / 2) * (Δ / 2) = Δ * Δ / 4 := by
        have h42 : (4 : EReal) = 2 * 2 := by grind
        simp only [div_eq_mul_inv, h42, inv_mul_rev]; grind
      have hneg_sq : (-centeredCdfErr M p ((x + M - t) % M)) * (-centeredCdfErr M p ((x + M - t) % M)) =
          centeredCdfErr M p ((x + M - t) % M) * centeredCdfErr M p ((x + M - t) % M) := by grind
      rwa [hrew, hneg_sq] at hsq
  -- Multiply by `ofNat M * Δ / 2 < ofNat (K + 1)` and cancel `ofNat M`!
  have hstep1 : (ofNat M * Δ / 2) * (Δ * Δ / 4) ≤
      sumRangeR M (fun y => centeredCdfErr M p y * centeredCdfErr M p y) :=
    le_trans (mul_le_mul_of_nonneg_right (le_of_lt hK_gt) (div_nonneg (sq_nonneg Δ) (le_of_lt h4p))) hsum_ge
  have hstep2 := mul_le_mul_of_nonneg_left hstep1 (div_nonneg (le_of_lt h8p) (le_of_lt hMR))
  have hL : (8 / ofNat M) * ((ofNat M * Δ / 2) * (Δ * Δ / 4)) = Δ ^ 3 := by
    have hcM := mul_inv_cancel (ne_of_lt hMR).symm
    have hc2 := mul_inv_cancel (ne_of_lt h2p).symm
    have hc4 := mul_inv_cancel (ne_of_lt h4p).symm
    have h8eq : (8 : EReal) = 2 * 4 := by grind
    change _ = ((1 * Δ) * Δ) * Δ
    rw [EReal.one_mul]
    simp only [div_eq_mul_inv, h8eq]; grind
  have hR : (8 / ofNat M) * sumRangeR M (fun y => centeredCdfErr M p y * centeredCdfErr M p y) =
      8 * l2Discrepancy M p := by
    unfold l2Discrepancy; simp only [div_eq_mul_inv]; grind
  rwa [hL, hR] at hstep2

/-- **HEADLINE THEOREM 3 — Exact Zero-Error Monotonicity-to-$L^\infty$ Interval Discrepancy Theorem
    (`interval_discrepancy_pow3_le_l2`)**:
    For EVERY `M ≥ 2`, EVERY probability distribution `p` on `{0, ..., M - 1}`, and EVERY `0 ≤ a ≤ b ≤ M`:
      `((sumRangeR b p - sumRangeR a p) - ofNat (b - a) / ofNat M).abs ^ 3 ≤ 64 * l2Discrepancy M p`! -/
theorem interval_discrepancy_pow3_le_l2 {M : Nat} (hM : 2 ≤ M)
    {p : Nat → EReal} (hp_nn : ∀ i, i < M → 0 ≤ p i) (hsum1 : sumRangeR M p = 1)
    {a b : Nat} (hab : a ≤ b) (hb : b ≤ M) :
    ((sumRangeR b p - sumRangeR a p) - ofNat (b - a) / ofNat M).abs ^ 3 ≤
      64 * l2Discrepancy M p := by
  have hMR : (0 : EReal) < ofNat M := ofNat_pos (by omega)
  have hG0 : cdfErr M p 0 = 0 := by
    unfold cdfErr; rw [sumRangeR_zero, ofNat_zero, div_eq_mul_inv, EReal.zero_mul]; grind
  have hGM : cdfErr M p M = 0 := by
    unfold cdfErr; rw [hsum1, div_eq_mul_inv, mul_inv_cancel (ne_of_lt hMR).symm]; grind
  have hbd_leM : ∀ x, x ≤ M → (centeredCdfErr M p x).abs ^ 3 ≤ 8 * l2Discrepancy M p := fun x hx => by
    by_cases hlt : x < M
    · exact centeredCdfErr_abs_pow3_le_l2 hM hp_nn hsum1 hlt
    · have hxM : x = M := by omega
      have heq : centeredCdfErr M p x = centeredCdfErr M p 0 := by
        unfold centeredCdfErr; rw [hxM, hGM, hG0]
      rw [heq]; exact centeredCdfErr_abs_pow3_le_l2 hM hp_nn hsum1 (by omega)
  have hdiff_eq : (sumRangeR b p - sumRangeR a p) - ofNat (b - a) / ofNat M =
      centeredCdfErr M p b - centeredCdfErr M p a := by
    unfold centeredCdfErr cdfErr
    have hsub : ofNat (b - a) + ofNat a = ofNat b := by rw [← ofNat_add, Nat.sub_add_cancel hab]
    simp only [div_eq_mul_inv]; grind
  rw [hdiff_eq]
  have habs_le : (centeredCdfErr M p b - centeredCdfErr M p a).abs ≤
      (centeredCdfErr M p b).abs + (centeredCdfErr M p a).abs := by
    have h1 := abs_add_le_asd (centeredCdfErr M p b) (-centeredCdfErr M p a)
    have hneg : (-centeredCdfErr M p a).abs = (centeredCdfErr M p a).abs := by
      rcases le_total 0 (centeredCdfErr M p a) with h | h
      · rw [abs_of_nonneg h, abs_of_nonpos (by grind)]; grind
      · rw [abs_of_nonpos h, abs_of_nonneg (by grind)]
    rwa [← sub_eq_add_neg, hneg] at h1
  have h8nn : (0 : EReal) ≤ 8 := le_of_lt (by change (0 : EReal) < ofNat 8; exact ofNat_pos (by decide))
  rcases le_total (centeredCdfErr M p a).abs (centeredCdfErr M p b).abs with hle | hge
  · have h2 : (centeredCdfErr M p b - centeredCdfErr M p a).abs ≤ 2 * (centeredCdfErr M p b).abs := by grind
    have hp3 := pow_le_pow_asd (abs_nonneg _) h2 3
    rw [mul_pow_asd] at hp3
    have h8 : (2 : EReal) ^ 3 = 8 := by change ((1 * (2 : EReal)) * 2) * 2 = 8; grind
    rw [h8] at hp3
    have h64 := mul_le_mul_of_nonneg_left (hbd_leM b hb) h8nn
    have h64eq : (8 : EReal) * (8 * l2Discrepancy M p) = 64 * l2Discrepancy M p := by grind
    exact le_trans hp3 (by rwa [h64eq] at h64)
  · have h2 : (centeredCdfErr M p b - centeredCdfErr M p a).abs ≤ 2 * (centeredCdfErr M p a).abs := by grind
    have hp3 := pow_le_pow_asd (abs_nonneg _) h2 3
    rw [mul_pow_asd] at hp3
    have h8 : (2 : EReal) ^ 3 = 8 := by change ((1 * (2 : EReal)) * 2) * 2 = 8; grind
    rw [h8] at hp3
    have h64 := mul_le_mul_of_nonneg_left (hbd_leM a (by omega)) h8nn
    have h64eq : (8 : EReal) * (8 * l2Discrepancy M p) = 64 * l2Discrepancy M p := by grind
    exact le_trans hp3 (by rwa [h64eq] at h64)


/-! ### Part 4: Exact Abel Summation by Parts & Unconditional Quantitative Lipschitz Equidistribution -/

/-- Exact discrete Abel summation by parts against `centeredCdfErr M p`:
    `∑_{a < M} (p a - 1 / M) * φ a =
      centeredCdfErr M p 0 * (φ (M - 1) - φ 0) -
      ∑_{a < M - 1} centeredCdfErr M p (a + 1) * (φ (a + 1) - φ a)`! -/
theorem abel_summation_centered {M : Nat} (hM : 1 ≤ M)
    {p : Nat → EReal} (hsum1 : sumRangeR M p = 1) (φ : Nat → EReal) :
    sumRangeR M (fun a => (p a - 1 / ofNat M) * φ a) =
      centeredCdfErr M p 0 * (φ (M - 1) - φ 0) -
      sumRangeR (M - 1) (fun a => centeredCdfErr M p (a + 1) * (φ (a + 1) - φ a)) := by
  have hMR : (0 : EReal) < ofNat M := ofNat_pos (by omega)
  have hG0 : cdfErr M p 0 = 0 := by
    unfold cdfErr; rw [sumRangeR_zero, ofNat_zero, div_eq_mul_inv, EReal.zero_mul]; grind
  have hGM : cdfErr M p M = 0 := by
    unfold cdfErr; rw [hsum1, div_eq_mul_inv, mul_inv_cancel (ne_of_lt hMR).symm]; grind
  have hGstep : ∀ a : Nat, centeredCdfErr M p (a + 1) - centeredCdfErr M p a = p a - 1 / ofNat M := fun a => by
    unfold centeredCdfErr cdfErr; rw [sumRangeR_succ, ofNat_add, ofNat_one]
    simp only [div_eq_mul_inv]; grind
  -- General telescoping identity for any `k ≥ 1`:
  -- `∑_{a < k} (G (a + 1) - G a) * φ a = G k * φ (k - 1) - G 0 * φ 0 - ∑_{a < k - 1} G (a + 1) * (φ (a + 1) - φ a)`!
  have htel : ∀ k : Nat, 1 ≤ k →
      sumRangeR k (fun a => (centeredCdfErr M p (a + 1) - centeredCdfErr M p a) * φ a) =
      centeredCdfErr M p k * φ (k - 1) - centeredCdfErr M p 0 * φ 0 -
      sumRangeR (k - 1) (fun a => centeredCdfErr M p (a + 1) * (φ (a + 1) - φ a)) := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero =>
        rw [sumRangeR_succ, sumRangeR_zero, EReal.zero_add, show 1 - 1 = 0 by decide, sumRangeR_zero]
        grind
      | succ k' =>
        have ih' := ih (by omega)
        rw [sumRangeR_succ, ih', show k' + 1 + 1 - 1 = k' + 1 by omega, sumRangeR_succ]
        have hsub : k' + 1 - 1 = k' := by omega
        rw [hsub]; grind
  have h1 := htel M hM
  have hrew : sumRangeR M (fun a => (p a - 1 / ofNat M) * φ a) =
      sumRangeR M (fun a => (centeredCdfErr M p (a + 1) - centeredCdfErr M p a) * φ a) :=
    sumRangeR_congr fun a _ => by rw [hGstep a]
  rw [hrew, h1]
  have hGcM : centeredCdfErr M p M = centeredCdfErr M p 0 := by
    unfold centeredCdfErr; rw [hGM, hG0]
  rw [hGcM]; grind

/-- Exact cyclic-Lipschitz $L^2$ error bound (full `l2Discrepancy` exponent, ZERO loss!):
    If `|φ ((a + 1) % M) - φ a| ≤ L / M` for ALL `a < M`, then
    `|∑_{a < M} (p a - 1 / M) * φ a| ^ 2 ≤ L ^ 2 * l2Discrepancy M p`! -/
theorem lipschitz_periodic_sq_le_l2 {M : Nat} (hM : 2 ≤ M)
    {p : Nat → EReal} (hsum1 : sumRangeR M p = 1)
    {φ : Nat → EReal} {L : EReal} (hL0 : 0 ≤ L)
    (hLip : ∀ a, a < M → (φ ((a + 1) % M) - φ a).abs ≤ L / ofNat M) :
    (sumRangeR M (fun a => (p a - 1 / ofNat M) * φ a)).abs ^ 2 ≤
      L ^ 2 * l2Discrepancy M p := by
  have hMR : (0 : EReal) < ofNat M := ofNat_pos (by omega)
  have habel := abel_summation_centered (by omega) hsum1 φ
  -- Rewrite RHS as `- ∑_{a < M} centeredCdfErr M p ((a + 1) % M) * (φ ((a + 1) % M) - φ a)`!
  have hrew : sumRangeR M (fun a => (p a - 1 / ofNat M) * φ a) =
      -(sumRangeR M (fun a => centeredCdfErr M p ((a + 1) % M) * (φ ((a + 1) % M) - φ a))) := by
    rw [habel]
    have hM1 : M = (M - 1) + 1 := by omega
    conv => rhs; arg 1; arg 1; rw [hM1]
    rw [sumRangeR_succ]
    have h0 : (M - 1 + 1) % M = 0 := by rw [← hM1, Nat.mod_self]
    rw [h0]
    have hcongr : sumRangeR (M - 1) (fun a => centeredCdfErr M p ((a + 1) % M) * (φ ((a + 1) % M) - φ a)) =
        sumRangeR (M - 1) (fun a => centeredCdfErr M p (a + 1) * (φ (a + 1) - φ a)) :=
      sumRangeR_congr fun a ha => by rw [Nat.mod_eq_of_lt (by omega : a + 1 < M)]
    rw [hcongr]; grind
  rw [hrew]
  have habs_neg : ∀ z : EReal, (-z).abs = z.abs := fun z => by
    rcases le_total 0 z with h | h
    · rw [abs_of_nonneg h, abs_of_nonpos (by grind)]; grind
    · rw [abs_of_nonpos h, abs_of_nonneg (by grind)]
  rw [habs_neg]
  -- Bound `|∑_a G_c((a+1)%M) * Δφ_a| ≤ (L / M) * ∑_a |G_c((a+1)%M)|`!
  have htri : (sumRangeR M (fun a => centeredCdfErr M p ((a + 1) % M) * (φ ((a + 1) % M) - φ a))).abs ≤
      (L / ofNat M) * sumRangeR M (fun a => (centeredCdfErr M p ((a + 1) % M)).abs) := by
    refine le_trans (sumRangeR_abs_le_asd M _) ?_
    rw [← sumRangeR_mul_left]
    apply sumRangeR_le; intro a ha
    rw [abs_mul_eq_asd, EReal.mul_comm (L / ofNat M)]
    exact mul_le_mul_of_nonneg_left (hLip a ha) (abs_nonneg _)
  -- Square and apply Cauchy-Schwarz `sumRangeR_cauchy_schwarz` on `a < M`!
  have hsq1 : (sumRangeR M (fun a => centeredCdfErr M p ((a + 1) % M) * (φ ((a + 1) % M) - φ a))).abs ^ 2 ≤
      (L / ofNat M) * (L / ofNat M) *
        (sumRangeR M (fun a => (centeredCdfErr M p ((a + 1) % M)).abs) *
         sumRangeR M (fun a => (centeredCdfErr M p ((a + 1) % M)).abs)) := by
    have hnn : 0 ≤ (L / ofNat M) * sumRangeR M (fun a => (centeredCdfErr M p ((a + 1) % M)).abs) :=
      mul_nonneg (div_nonneg hL0 (le_of_lt hMR)) (sumRangeR_nonneg fun _ _ => abs_nonneg _)
    have hm := mul_le_mul htri htri (abs_nonneg _) hnn
    have hp2 : ∀ z : EReal, z ^ 2 = z * z := fun z => by
      change (1 * z) * z = z * z; rw [EReal.one_mul]
    rw [hp2]; grind
  -- Cauchy-Schwarz: `(∑_{a < M} 1 * |G_c((a+1)%M)|)^2 ≤ M * ∑_{a < M} G_c((a+1)%M)^2`!
  have hcs := sumRangeR_cauchy_schwarz M (fun _ => (1 : EReal)) (fun a => (centeredCdfErr M p ((a + 1) % M)).abs)
  have h1mul : sumRangeR M (fun a => (1 : EReal) * (centeredCdfErr M p ((a + 1) % M)).abs) =
      sumRangeR M (fun a => (centeredCdfErr M p ((a + 1) % M)).abs) :=
    sumRangeR_congr fun _ _ => EReal.one_mul _
  have h1sq : sumRangeR M (fun _ => (1 : EReal) * 1) = ofNat M := by
    rw [sumRangeR_congr fun _ _ => EReal.one_mul 1, sumRangeR_const, EReal.mul_one]
  have hGsq : sumRangeR M (fun a => (centeredCdfErr M p ((a + 1) % M)).abs * (centeredCdfErr M p ((a + 1) % M)).abs) =
      sumRangeR M (fun y => centeredCdfErr M p y * centeredCdfErr M p y) := by
    rw [sumRangeR_congr fun a _ => abs_sq_eq_asd _]
    exact SyracuseEntropy.sumRangeR_bij M (fun a => (a + 1) % M) (fun y => (y + M - 1) % M)
      (fun y => centeredCdfErr M p y * centeredCdfErr M p y)
      (fun _ _ => Nat.mod_lt _ (by omega)) (fun _ _ => Nat.mod_lt _ (by omega))
      (fun a ha => by
        by_cases hlt : a + 1 < M
        · rw [Nat.mod_eq_of_lt hlt, show a + 1 + M - 1 = M + a by omega, Nat.add_mod_left, Nat.mod_eq_of_lt ha]
        · have haM : a + 1 = M := by omega
          rw [haM, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega : M - 1 < M)]; omega)
      (fun y hy => by
        by_cases hy0 : y = 0
        · rw [hy0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : M - 1 < M), show M - 1 + 1 = M by omega, Nat.mod_self]
        · have hmod : (y + M - 1) % M = y - 1 := by
            rw [show y + M - 1 = M + (y - 1) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          rw [hmod, show y - 1 + 1 = y by omega, Nat.mod_eq_of_lt hy])
  rw [h1mul, h1sq, hGsq] at hcs
  refine le_trans hsq1 ?_
  have hm := mul_le_mul_of_nonneg_left hcs (sq_nonneg (L / ofNat M))
  have hR : (L / ofNat M) * (L / ofNat M) * (ofNat M * sumRangeR M (fun y => centeredCdfErr M p y * centeredCdfErr M p y)) =
      L ^ 2 * l2Discrepancy M p := by
    unfold l2Discrepancy
    have hcM := mul_inv_cancel (ne_of_lt hMR).symm
    have hp2 : L ^ 2 = L * L := by change (1 * L) * L = L * L; rw [EReal.one_mul]
    rw [hp2]; simp only [div_eq_mul_inv]; grind
  rwa [hR] at hm


end ArchimedeanSyracuseDiscrepancy
end CollatzMoonshot
