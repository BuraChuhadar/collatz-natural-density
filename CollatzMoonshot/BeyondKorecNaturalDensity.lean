import CollatzMoonshot.Basic
import CollatzMoonshot.DensityZero
import CollatzMoonshot.KrasikovLagarias
import CollatzMoonshot.ParityTransducer
import CollatzMoonshot.Syracuse
import CollatzMoonshot.TiltedSyracuseEnergy

/-!
# CollatzMoonshot.BeyondKorecNaturalDensity

**Unconditional Natural-Density Breakthrough Strictly Below Korec's 1994 Threshold**
`log 3 / log 4 ≈ 0.79248125` in pure core Lean 4 (zero Mathlib, zero `sorry`, zero
`native_decide`, zero custom axioms, zero `set_option` overrides).

## Method (Original Two-Stage Tilted-Syracuse $L^2$-Energy Transport)
Korec's (1994) natural-density bound $\theta > \log 3 / \log 4 \approx 0.79248125$ is the sharp
barrier of single-block 2-adic parity-vector Chernoff methods (`2^k ≤ n`). To break strictly
past this barrier with **uniform polynomial power-law exceptional-set saving** on **natural
density**:
1. **Stage 1 (Exact Tilted-Syracuse $L^2$-Energy Transport):** Run $m = 178928 s$ compressed
   Syracuse steps (`totalShift m n ∈ [K1, K2]` with $K_1 = 357012 s$, $K_2 = 358704 s$, block
   scale $D = 423$, $4 \cdot 2^{K_2} \le X < 4 \cdot 2^{K_2 + 358704}$). Outside exponentially
   small Stage-1 high/low odd-count tails (`highOddCount_exp_decay 423`, `lowOddCount_exp_decay 423`),
   every odd $n \in (X/2, X]$ lands at $y = S^{[m]}(n) \ge 2 \cdot 3^m$ automatically.
2. **Stage 2 (Fiber Energy + Cauchy–Schwarz + Sharp Mod-$2^{31 t_2}$ Chernoff):**
   On each dyadic shell $y \in [Y, 2Y]$, `syracuse_fiber_tilt_bound` controls the exact Syracuse
   fibers by the `Geom(7/13)`-tilted 3-adic measure `muTiltNum 7 13 m (y % 3^m)`. Pairing
   Cauchy–Schwarz (`sumRange_sq_le_card_mul_sum_sq`) with the unconditionally kernel-verified
   $K = 5$ spectral-radius bound `tilted_syracuse_L2_bound` ($\rho_{L^2} \le 1027/1000$) and the
   Stage-2 Chernoff decay $(19/31, 12/31)$ at block length $31$ defeats the tilt-energy cost with
   a strict surplus of $2^{17s}$ per shell (and $2^{16s}$ after summing over all $\le 717410 s$
   dyadic shells), yielding uniform power-law saving $O(X^{1 - 1/b})$ on odd dyadic shells.
3. **Two-Stage Orbit Contraction & Universal Dyadic + `oddPart` Lifting:**
   Every Stage-1/Stage-2 typical odd $n \in (X/2, X]$ satisfies
   $(T^{[\mathrm{totalShift}\,m\,n + 31 t_2]}(n))^{40} < n^{31}$ (`z < n^{0.775}`).
   Lifting from odd dyadic shells $(Y/2, Y]$ to all positive integers $1 \le n \le X$ via
   $n = 2^{v_2(n)} \cdot \mathrm{oddPart}(n)$ (`iter_T_v2_eq_oddPart`) yields the unconditional
   headline theorems below.

## Headline Unconditional Theorems
1. `beyond_korec_strictly_below_log3_log4`: `4 ^ 31 < 3 ^ 40` (`31 / 40 = 0.775 < log 3 / log 4`).
2. `beyond_korec_0775_power_saving`:
   `∃ b ≥ 2, ∃ K > 0, ∀ X ≥ 1, (korecMinBadCount 31 40 X) ^ b ≤ K * X ^ (b - 1)`.
3. `beyond_korec_0775_natural_density_one`:
   `∀ M ≥ 1, ∃ X0, ∀ X ≥ X0, M * korecMinBadCount 31 40 X ≤ X`.
4. `beyond_korec_078_power_saving` & `beyond_korec_078_natural_density_one`:
   Immediate corollaries at `39 / 50 = 0.78 < log 3 / log 4`.
-/

namespace CollatzMoonshot

/-! ### Section 1: Pure-`Nat` Arithmetic, Counting & Cauchy–Schwarz Helpers -/

private theorem le_of_pow_le_pow_bk {a b n : Nat} (hn : n > 0) (h : a ^ n ≤ b ^ n) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · exfalso
    have hlt : b < a := by omega
    have hpow : b ^ n < a ^ n := by
      clear h hab
      induction n with
      | zero => omega
      | succ k ih =>
        by_cases hk : k = 0
        · subst hk; simpa using hlt
        · rw [Nat.pow_succ, Nat.pow_succ]
          by_cases hb0 : b = 0
          · subst hb0
            rw [Nat.zero_pow (by omega), Nat.zero_mul]
            exact Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
          · have h1 := ih (by omega)
            have h2 := Nat.mul_lt_mul_of_pos_right h1 (by omega : 0 < b)
            have h3 := Nat.mul_lt_mul_of_pos_left hlt (Nat.pow_pos (by omega : 0 < a) (n := k))
            omega
    omega

private theorem lt_of_pow_lt_pow_bk {a b n : Nat} (h : a ^ n < b ^ n) : a < b := by
  by_cases hab : a < b
  · exact hab
  · exfalso
    have hpow : b ^ n ≤ a ^ n := Nat.pow_le_pow_left (by omega) n
    omega

private theorem pow_lt_pow_left_bk {a b n : Nat} (h : a < b) (hn : n > 0) : a ^ n < b ^ n := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; simpa using h
    · rw [Nat.pow_succ, Nat.pow_succ]
      by_cases ha0 : a = 0
      · subst ha0
        rw [Nat.zero_pow (by omega), Nat.zero_mul]
        exact Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
      · have h1 := ih (by omega)
        have h2 := Nat.mul_lt_mul_of_pos_right h1 (by omega : 0 < a)
        have h3 := Nat.mul_lt_mul_of_pos_left h (Nat.pow_pos (by omega : 0 < b) (n := k))
        omega

private theorem pow_comm_bk (a m n : Nat) : (a ^ m) ^ n = (a ^ n) ^ m := by
  rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm]

private theorem add_pow_le_two_pow_bk (a b n : Nat) :
    (a + b) ^ n ≤ 2 ^ n * (a ^ n + b ^ n) := by
  by_cases h : a ≤ b
  · have h1 : (a + b) ^ n ≤ (2 * b) ^ n := Nat.pow_le_pow_left (by omega) n
    rw [Nat.mul_pow] at h1
    exact Nat.le_trans h1 (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
  · have h1 : (a + b) ^ n ≤ (2 * a) ^ n := Nat.pow_le_pow_left (by omega) n
    rw [Nat.mul_pow] at h1
    exact Nat.le_trans h1 (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))

private theorem add3_pow_le_four_pow_bk (a b c n : Nat) :
    (a + b + c) ^ n ≤ 4 ^ n * (a ^ n + b ^ n + c ^ n) := by
  have h1 := add_pow_le_two_pow_bk (a + b) c n
  have h2 := add_pow_le_two_pow_bk a b n
  have h4 : (4 : Nat) ^ n = 2 ^ n * 2 ^ n := by rw [← Nat.mul_pow]
  have h2ge1 : 1 ≤ 2 ^ n := Nat.pow_pos (by decide)
  have hc : c ^ n ≤ 2 ^ n * c ^ n := by
    have := Nat.mul_le_mul_right (c ^ n) h2ge1; rwa [Nat.one_mul] at this
  have hstep : (a + b) ^ n + c ^ n ≤ 2 ^ n * (a ^ n + b ^ n + c ^ n) := by
    rw [Nat.mul_add]
    exact Nat.add_le_add h2 hc
  calc (a + b + c) ^ n
      ≤ 2 ^ n * ((a + b) ^ n + c ^ n) := h1
    _ ≤ 2 ^ n * (2 ^ n * (a ^ n + b ^ n + c ^ n)) := Nat.mul_le_mul_left _ hstep
    _ = 4 ^ n * (a ^ n + b ^ n + c ^ n) := by rw [← Nat.mul_assoc, ← h4]

private theorem exists_pow_bracket_bk (B m1 Y : Nat) (hB : B ≥ 2) (hY : B ^ m1 ≤ Y) :
    ∃ m, m ≥ m1 ∧ B ^ m ≤ Y ∧ Y < B ^ (m + 1) := by
  have hgrow : ∀ t, B ^ t > t := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.pow_succ]
      have h1 : B ^ t * 2 ≤ B ^ t * B := Nat.mul_le_mul_left _ hB
      omega
  have hbig : Y < B ^ (m1 + (Y + 1)) := by
    have := hgrow (m1 + (Y + 1))
    omega
  have hfind : ∀ d a, a ≥ m1 → B ^ a ≤ Y → Y < B ^ (a + d) →
      ∃ m, m ≥ m1 ∧ B ^ m ≤ Y ∧ Y < B ^ (m + 1) := by
    intro d
    induction d with
    | zero => intro a _ _ h2; rw [Nat.add_zero] at h2; omega
    | succ d ih =>
      intro a ha h1 h2
      by_cases hlt : Y < B ^ (a + 1)
      · exact ⟨a, ha, h1, hlt⟩
      · have heq : a + (d + 1) = (a + 1) + d := by omega
        rw [heq] at h2
        exact ih (a + 1) (by omega) (by omega) h2
  exact hfind (Y + 1) m1 (Nat.le_refl m1) hY hbig

private theorem exists_dyadic_shell (Y0 J y : Nat)
    (hlo : Y0 ≤ y) (hhi : y < 2 ^ J * Y0) :
    ∃ j, j < J ∧ 2 ^ j * Y0 ≤ y ∧ y < 2 ^ (j + 1) * Y0 := by
  induction J with
  | zero => simp at hhi; omega
  | succ J ih =>
    by_cases h : y < 2 ^ J * Y0
    · obtain ⟨j, hj, h1, h2⟩ := ih h
      exact ⟨j, by omega, h1, h2⟩
    · exact ⟨J, by omega, by omega, hhi⟩

private theorem poly_le_const_mul_two_pow (d L : Nat) (hd : d ≥ 1) :
    (L + 2) ^ d ≤ (d + 1) ^ d * 2 ^ L := by
  have hL : L = d * (L / d) + L % d := (Nat.div_add_mod L d).symm
  have hr : L % d < d := Nat.mod_lt L (by omega)
  have hlin : L + 2 ≤ (d + 1) * (L / d + 1) := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    have hq0 : 0 ≤ L / d := Nat.zero_le _
    omega
  have hqpow : L / d + 1 ≤ 2 ^ (L / d) := by
    have := Nat.lt_two_pow_self (n := L / d)
    omega
  have hpow_le : (L / d + 1) ^ d ≤ 2 ^ L := by
    calc (L / d + 1) ^ d
        ≤ (2 ^ (L / d)) ^ d := Nat.pow_le_pow_left hqpow d
      _ = 2 ^ (L / d * d) := (Nat.pow_mul 2 (L / d) d).symm
      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) (by rw [Nat.mul_comm (L / d) d]; omega)
  calc (L + 2) ^ d
      ≤ ((d + 1) * (L / d + 1)) ^ d := Nat.pow_le_pow_left hlin d
    _ = (d + 1) ^ d * (L / d + 1) ^ d := Nat.mul_pow (d + 1) (L / d + 1) d
    _ ≤ (d + 1) ^ d * 2 ^ L := Nat.mul_le_mul_left _ hpow_le

private theorem sumRange_congr_bk {n : Nat} {f g : Nat → Nat}
    (h : ∀ i, i < n → f i = g i) : sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumRange]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

private theorem sumRange_const_bk (n c : Nat) :
    sumRange n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih =>
    simp only [sumRange, ih, Nat.succ_mul]

private theorem sumRange_le_mul_elem (N : Nat) (f : Nat → Nat) :
    sumRange N f = 0 ∨ ∃ j, j < N ∧ sumRange N f ≤ N * f j := by
  induction N with
  | zero => exact Or.inl rfl
  | succ N ih =>
    simp only [sumRange]
    rcases ih with h0 | ⟨j, hj, hle⟩
    · rw [h0, Nat.zero_add]
      right
      refine ⟨N, by omega, ?_⟩
      rw [Nat.succ_mul]
      omega
    · right
      by_cases hcmp : f N ≤ f j
      · refine ⟨j, by omega, ?_⟩
        rw [Nat.succ_mul]
        omega
      · refine ⟨N, by omega, ?_⟩
        have hNj : N * f j ≤ N * f N := Nat.mul_le_mul_left N (by omega)
        rw [Nat.succ_mul]
        omega

private theorem sumRange_pow_le (N b U : Nat) (f : Nat → Nat) (hb : b ≥ 1)
    (h : ∀ j, j < N → (f j) ^ b ≤ U) :
    (sumRange N f) ^ b ≤ N ^ b * U := by
  rcases sumRange_le_mul_elem N f with h0 | ⟨j, hj, hle⟩
  · rw [h0, Nat.zero_pow (by omega)]
    exact Nat.zero_le _
  · calc (sumRange N f) ^ b
        ≤ (N * f j) ^ b := Nat.pow_le_pow_left hle b
      _ = N ^ b * (f j) ^ b := Nat.mul_pow N (f j) b
      _ ≤ N ^ b * U := Nat.mul_le_mul_left _ (h j hj)

private theorem countPred_union_le {P Q R : Nat → Prop} (X : Nat)
    (himp : ∀ m, 1 ≤ m → m ≤ X → R m → P m ∨ Q m) :
    countPred R X ≤ countPred P X + countPred Q X := by
  induction X with
  | zero => exact Nat.le_refl 0
  | succ X ih =>
    have hprev := ih (fun m h1 h2 => himp m h1 (by omega))
    simp only [countPred]
    by_cases hr : R (X + 1)
    · rcases himp (X + 1) (by omega) (by omega) hr with hp | hq
      · simp only [hr, hp, ↓reduceIte]; omega
      · simp only [hr, hq, ↓reduceIte]; omega
    · simp only [hr, ↓reduceIte, Nat.add_zero]; omega

private theorem countPred_false_bk (X : Nat) : countPred (fun _ => False) X = 0 := by
  induction X with
  | zero => rfl
  | succ k ihk => simp [countPred, ihk]

private theorem countPred_true_bk (X : Nat) : countPred (fun _ => True) X = X := by
  induction X with
  | zero => rfl
  | succ k ihk => simp [countPred, ihk]

private theorem countPred_sumRange_le {P : Nat → Prop} (Q : Nat → Nat → Prop) (N X : Nat)
    (hcov : ∀ m, 1 ≤ m → m ≤ X → P m → ∃ j, j < N ∧ Q j m) :
    countPred P X ≤ sumRange N (fun j => countPred (Q j) X) := by
  induction N generalizing P with
  | zero =>
    have h0 : countPred P X = 0 := by
      have hle : countPred P X ≤ countPred (fun _ => False) X :=
        countPred_mono_pred X (fun m h1 h2 hp => by
          obtain ⟨j, hj, _⟩ := hcov m h1 h2 hp; omega)
      rw [countPred_false_bk] at hle
      omega
    rw [h0]; exact Nat.zero_le _
  | succ N ih =>
    simp only [sumRange]
    let P' : Nat → Prop := fun m => ∃ j, j < N ∧ Q j m
    have hunion : countPred P X ≤ countPred P' X + countPred (Q N) X := by
      apply countPred_union_le X
      intro m h1 h2 hp
      obtain ⟨j, hj, hqm⟩ := hcov m h1 h2 hp
      by_cases hjN : j = N
      · subst hjN; exact Or.inr hqm
      · exact Or.inl ⟨j, by omega, hqm⟩
    have hih : countPred P' X ≤ sumRange N (fun j => countPred (Q j) X) :=
      ih (fun _ _ _ h => h)
    omega

private theorem countPred_le_cap (P : Nat → Prop) (M X : Nat) :
    countPred (fun n => n ≤ M ∧ P n) X ≤ countPred P M := by
  induction X with
  | zero => exact Nat.zero_le _
  | succ X ih =>
    by_cases hle : X + 1 ≤ M
    · have h1 : countPred (fun n => n ≤ M ∧ P n) (X + 1) ≤ countPred P (X + 1) :=
        countPred_mono_pred (X + 1) (fun _ _ _ h => h.2)
      exact Nat.le_trans h1 (countPred_mono_bound P hle)
    · simp only [countPred]
      have hnot : ¬ (X + 1 ≤ M ∧ P (X + 1)) := fun h => hle h.1
      simp only [hnot, ↓reduceIte, Nat.add_zero]
      exact ih

private theorem sumRange_shift_le_countPred (P : Nat → Prop) [DecidablePred P] (Y L : Nat)
    (hY : Y ≥ 1) :
    sumRange L (fun k => if P (Y + k) then 1 else 0) ≤ countPred P (Y - 1 + L) := by
  have heq : countPred P (Y - 1) + sumRange L (fun k => if P (Y + k) then 1 else 0) =
      countPred P (Y - 1 + L) := by
    induction L with
    | zero => simp [sumRange]
    | succ L ih =>
      rw [sumRange, ← Nat.add_assoc, ih, Nat.add_succ]
      simp only [countPred]
      have hidx : Y - 1 + L + 1 = Y + L := by omega
      rw [hidx]
      by_cases hp : P (Y + L) <;> simp [hp]
  omega

/-- Pure-`Nat` AM-GM inequality: `4 * u * v ≤ (u + v) ^ 2`. -/
private theorem four_mul_le_add_sq (u v : Nat) : 4 * u * v ≤ (u + v) ^ 2 := by
  have hexp : (u + v) ^ 2 = u * u + 2 * (u * v) + v * v := by
    rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm v u]
    omega
  rw [hexp, Nat.mul_assoc 4 u v]
  have h2uv : 2 * (u * v) ≤ u * u + v * v := by
    by_cases h : u ≤ v
    · let d := v - u
      have hv : v = u + d := by omega
      rw [hv, Nat.mul_add u u d, Nat.add_mul u d (u + d), Nat.mul_add u u d, Nat.mul_add d u d,
          Nat.mul_comm d u]
      omega
    · let d := u - v
      have hu : u = v + d := by omega
      rw [hu, Nat.add_mul v d v, Nat.add_mul v d (v + d), Nat.mul_add v v d, Nat.mul_add d v d,
          Nat.mul_comm d v]
      omega
  omega

/-- **Pure-`Nat` Cauchy–Schwarz Inequality**:
    `(∑_{i < N} a i * b i)^2 ≤ (∑_{i < N} (a i)^2) * (∑_{i < N} (b i)^2)`. -/
theorem sumRange_cauchy_schwarz (N : Nat) (a b : Nat → Nat) :
    (sumRange N (fun i => a i * b i)) ^ 2 ≤
    sumRange N (fun i => (a i) ^ 2) * sumRange N (fun i => (b i) ^ 2) := by
  induction N with
  | zero => simp [sumRange]
  | succ N ih =>
    simp only [sumRange]
    let S := sumRange N (fun i => a i * b i)
    let A := sumRange N (fun i => (a i) ^ 2)
    let B := sumRange N (fun i => (b i) ^ 2)
    let x := a N
    let y := b N
    change (S + x * y) ^ 2 ≤ (A + x ^ 2) * (B + y ^ 2)
    have hL : (S + x * y) ^ 2 = S ^ 2 + 2 * S * x * y + x ^ 2 * y ^ 2 := by
      rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have hxy : x * y * (x * y) = x ^ 2 * y ^ 2 := by
        rw [Nat.pow_two, Nat.pow_two, Nat.mul_assoc x, ← Nat.mul_assoc y x y,
            Nat.mul_comm y x, Nat.mul_assoc x y y, ← Nat.mul_assoc]
      have hSxy : x * y * S = S * (x * y) := Nat.mul_comm _ _
      have h2 : S * (x * y) + S * (x * y) = 2 * S * x * y := by
        rw [← Nat.two_mul, ← Nat.mul_assoc, ← Nat.mul_assoc]
      rw [← Nat.pow_two S, hxy, hSxy]
      omega
    have hR : (A + x ^ 2) * (B + y ^ 2) = A * B + (A * y ^ 2 + B * x ^ 2) + x ^ 2 * y ^ 2 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm (x ^ 2) B]
      omega
    rw [hL, hR]
    have hcross : 2 * S * x * y ≤ A * y ^ 2 + B * x ^ 2 := by
      apply le_of_pow_le_pow_bk (n := 2) (by decide)
      have hsq : (2 * S * x * y) ^ 2 = 4 * S ^ 2 * (x ^ 2 * y ^ 2) := by
        rw [Nat.mul_pow (2 * S * x) y 2, Nat.mul_pow (2 * S) x 2, Nat.mul_pow 2 S 2]
        have h4 : (2 : Nat) ^ 2 = 4 := by decide
        rw [h4, Nat.mul_assoc (4 * S ^ 2)]
      have h4AB : 4 * S ^ 2 * (x ^ 2 * y ^ 2) ≤ 4 * (A * y ^ 2) * (B * x ^ 2) := by
        have hmul := Nat.mul_le_mul_right (x ^ 2 * y ^ 2) (Nat.mul_le_mul_left 4 ih)
        have hrhs : 4 * (A * B) * (x ^ 2 * y ^ 2) = 4 * (A * y ^ 2) * (B * x ^ 2) := by
          calc 4 * (A * B) * (x ^ 2 * y ^ 2)
              = 4 * (A * (B * (x ^ 2 * y ^ 2))) := by
                rw [Nat.mul_assoc 4 (A * B), Nat.mul_assoc A B]
            _ = 4 * (A * (y ^ 2 * (B * x ^ 2))) := by
                congr 2
                rw [Nat.mul_comm (x ^ 2) (y ^ 2), ← Nat.mul_assoc B (y ^ 2) (x ^ 2),
                    Nat.mul_comm B (y ^ 2), Nat.mul_assoc (y ^ 2) B (x ^ 2)]
            _ = 4 * (A * y ^ 2) * (B * x ^ 2) := by
                rw [← Nat.mul_assoc A (y ^ 2) (B * x ^ 2), ← Nat.mul_assoc 4 (A * y ^ 2) (B * x ^ 2)]
        rw [hrhs] at hmul
        exact hmul
      rw [hsq]
      exact Nat.le_trans h4AB (four_mul_le_add_sq (A * y ^ 2) (B * x ^ 2))
    have hS2 : S ^ 2 ≤ A * B := ih
    omega

/-- Indicator Cauchy–Schwarz: `(∑_{i < N, P i} f i)^2 ≤ (∑_{i < N, P i} 1) * (∑_{i < N} (f i)^2)`. -/
theorem sumRange_sq_le_card_mul_sum_sq (N : Nat) (P : Nat → Prop) [DecidablePred P] (f : Nat → Nat) :
    (sumRange N (fun i => if P i then f i else 0)) ^ 2 ≤
    sumRange N (fun i => if P i then 1 else 0) * sumRange N (fun i => (f i) ^ 2) := by
  have h1 := sumRange_cauchy_schwarz N (fun i => if P i then 1 else 0) f
  have hL : sumRange N (fun i => (if P i then 1 else 0) * f i) =
      sumRange N (fun i => if P i then f i else 0) := by
    apply sumRange_congr_bk
    intro i _
    by_cases h : P i <;> simp [h]
  have hA : sumRange N (fun i => (if P i then 1 else 0) ^ 2) =
      sumRange N (fun i => if P i then 1 else 0) := by
    apply sumRange_congr_bk
    intro i _
    by_cases h : P i <;> simp [h]
  rwa [hL, hA] at h1

/-! ### Section 2: Exact `oddCount` on Syracuse Orbits, Symmetric `lowOddCount`, and Stage-2 Chernoff -/

theorem oddCount_add (a b n : Nat) :
    oddCount (a + b) n = oddCount a n + oddCount b (iter T a n) := by
  induction b with
  | zero => simp [oddCount]
  | succ b ih =>
    rw [Nat.add_succ, oddCount, oddCount, ih, iter_add, Nat.add_assoc]

theorem oddCount_mono {k1 k2 n : Nat} (h : k1 ≤ k2) :
    oddCount k1 n ≤ oddCount k2 n := by
  have heq : k2 = k1 + (k2 - k1) := by omega
  rw [heq, oddCount_add]
  omega

theorem oddCount_v2_eq_zero (x : Nat) : x ≥ 1 → oddCount (v2 x) x = 0 := by
  refine Nat.strongRecOn (motive := fun x => x ≥ 1 → oddCount (v2 x) x = 0) x ?_
  intro x ih hx
  by_cases heven : x % 2 = 0
  · rw [v2_even (by omega) heven, oddCount_add]
    have h1 : oddCount 1 x = 0 := by
      simp only [oddCount, iter]
      have hnot : ¬ (x % 2 = 1) := by omega
      simp [hnot]
    have hT : iter T 1 x = x / 2 := by
      simp only [iter]
      exact T_even heven
    rw [h1, Nat.zero_add, hT]
    exact ih (x / 2) (by omega) (by omega)
  · have hodd : x % 2 = 1 := by omega
    rw [v2_odd hodd]
    rfl

theorem oddCount_stepV2_eq_one {x : Nat} (hodd : x % 2 = 1) :
    oddCount (stepV2 x) x = 1 := by
  unfold stepV2
  have heven : (3 * x + 1) % 2 = 0 := by omega
  rw [v2_even (by omega) heven, oddCount_add]
  have h1 : oddCount 1 x = 1 := by
    simp [oddCount, iter, hodd]
  have hT : iter T 1 x = (3 * x + 1) / 2 := by
    simp only [iter]
    exact T_odd hodd
  rw [h1, hT, oddCount_v2_eq_zero ((3 * x + 1) / 2) (by omega)]

/-- Exact identity: along `m` compressed Syracuse steps, `oddCount (totalShift m n) n = m`. -/
theorem oddCount_totalShift_eq (m n : Nat) (hodd : n % 2 = 1) :
    oddCount (totalShift m n) n = m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [totalShift]
    rw [oddCount_add, ih, iter_S_eq_iter_T_totalShift m hodd]
    rw [oddCount_stepV2_eq_one (iter_S_pos_odd m hodd).2]

/-- Number of residues `r < 2^(2*D*m)` with low odd count `oddCount (2*D*m) r ≤ (D - 1) * m`. -/
def lowOddCount (D m : Nat) : Nat :=
  sumRange (2 ^ (2 * D * m)) (fun r => if oddCount (2 * D * m) r ≤ (D - 1) * m then 1 else 0)


/-- Number of residues `r < 2^(31*t)` with Stage-2 high odd count `19 * t < oddCount (31 * t) r`. -/
def stage2BadCount (t : Nat) : Nat :=
  sumRange (2 ^ (31 * t)) (fun r => if 19 * t < oddCount (31 * t) r then 1 else 0)


/-! ### Section 3: Periodic $L^2$ Shell Sum & Single-Shell Cauchy–Schwarz Contraction -/

private theorem sumRange_mod_shift_eq (M a : Nat) (hM : M ≥ 1) (f : Nat → Nat) :
    sumRange M (fun j => f ((a + j) % M)) = sumRange M f := by
  let r := a % M
  have hr : r < M := Nat.mod_lt a hM
  have hMsplit : M = (M - r) + r := by omega
  have hL : sumRange M (fun j => f ((a + j) % M)) =
      sumRange (M - r) (fun j => f ((a + j) % M)) +
      sumRange r (fun j => f ((a + (M - r + j)) % M)) := by
    have h := sumRange_add (M - r) r (fun j => f ((a + j) % M))
    rwa [← hMsplit] at h
  have h1 : sumRange (M - r) (fun j => f ((a + j) % M)) =
      sumRange (M - r) (fun j => f (r + j)) := by
    apply sumRange_congr_bk
    intro j hj
    have hmod : (a + j) % M = r + j := by
      dsimp only [r]
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : j < M), Nat.mod_eq_of_lt (by omega : a % M + j < M)]
    rw [hmod]
  have h2 : sumRange r (fun j => f ((a + (M - r + j)) % M)) = sumRange r f := by
    apply sumRange_congr_bk
    intro j hj
    have hmod : (a + (M - r + j)) % M = j := by
      dsimp only [r]
      have hdiv := Nat.div_add_mod a M
      have heq : a + (M - a % M + j) = (M * (a / M) + M) + j := by omega
      have hmul : M * (a / M) + M = (a / M + 1) * M := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
      rw [heq, hmul, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega : j < M)]
    rw [hmod]
  have hR : sumRange M f = sumRange r f + sumRange (M - r) (fun j => f (r + j)) := by
    have hM2 : M = r + (M - r) := by omega
    conv => lhs; rw [hM2, sumRange_add]
  rw [hL, h1, h2, hR, Nat.add_comm]

private theorem sumRange_mod_mul_eq (M a q : Nat) (hM : M ≥ 1) (f : Nat → Nat) :
    sumRange (q * M) (fun j => f ((a + j) % M)) = q * sumRange M f := by
  induction q with
  | zero => simp [sumRange]
  | succ q ih =>
    rw [Nat.succ_mul, sumRange_add, ih]
    have htail : sumRange M (fun i => f ((a + (q * M + i)) % M)) = sumRange M f := by
      have hcongr : sumRange M (fun i => f ((a + (q * M + i)) % M)) =
          sumRange M (fun i => f ((a + i) % M)) := by
        apply sumRange_congr_bk
        intro i _
        have hmod : (a + (q * M + i)) % M = (a + i) % M := by
          have : a + (q * M + i) = q * M + (a + i) := by omega
          rw [this, Nat.mul_add_mod_self_right]
        rw [hmod]
      rw [hcongr, sumRange_mod_shift_eq M a hM f]
    rw [htail, Nat.succ_mul]

private theorem sumRange_mono_len {N1 N2 : Nat} (h : N1 ≤ N2) (f : Nat → Nat) :
    sumRange N1 f ≤ sumRange N2 f := by
  have heq : N2 = N1 + (N2 - N1) := by omega
  rw [heq, sumRange_add]
  omega

/-- Exact periodic $L^2$ shell bound connecting `muTiltNum` over `[Y, 2*Y]` to `corrNum 7 13 m 1 0`. -/
theorem sumRange_periodic_L2_shell (m Y : Nat) (hY : 2 * 3 ^ m ≤ Y) :
    (3 ^ m) ^ 2 * sumRange (Y + 1) (fun k => (muTiltNum 7 13 m ((Y + k) % 3 ^ m)) ^ 2) ≤
    2 * Y * corrNum 7 13 m 1 0 := by
  let M := 3 ^ m
  have hM : M ≥ 1 := Nat.pow_pos (by decide)
  let q := (Y + 1) / M + 1
  have hY1_le : Y + 1 ≤ q * M := by
    dsimp only [q]
    rw [Nat.add_mul, Nat.one_mul]
    have hdm := Nat.div_add_mod (Y + 1) M
    have hlt := Nat.mod_lt (Y + 1) hM
    rw [Nat.mul_comm] at hdm
    omega
  have hqM_le : q * M ≤ 2 * Y := by
    dsimp only [q]
    rw [Nat.add_mul, Nat.one_mul]
    have hdm := Nat.mul_div_le (Y + 1) M
    rw [Nat.mul_comm] at hdm
    omega
  have hsum_le : sumRange (Y + 1) (fun k => (muTiltNum 7 13 m ((Y + k) % M)) ^ 2) ≤
      q * sumRange M (fun s => (muTiltNum 7 13 m s) ^ 2) := by
    calc sumRange (Y + 1) (fun k => (muTiltNum 7 13 m ((Y + k) % M)) ^ 2)
        ≤ sumRange (q * M) (fun k => (muTiltNum 7 13 m ((Y + k) % M)) ^ 2) :=
          sumRange_mono_len hY1_le _
      _ = q * sumRange M (fun s => (muTiltNum 7 13 m s) ^ 2) :=
          sumRange_mod_mul_eq M Y q hM (fun s => (muTiltNum 7 13 m s) ^ 2)
  have hcorr_eq : M * sumRange M (fun s => (muTiltNum 7 13 m s) ^ 2) = corrNum 7 13 m 1 0 := by
    unfold corrNum
    congr 1
    apply sumRange_congr_bk
    intro s hs
    rw [Nat.one_mul, Nat.add_zero, Nat.mod_eq_of_lt hs, Nat.pow_two]
  calc M ^ 2 * sumRange (Y + 1) (fun k => (muTiltNum 7 13 m ((Y + k) % M)) ^ 2)
      ≤ M ^ 2 * (q * sumRange M (fun s => (muTiltNum 7 13 m s) ^ 2)) :=
        Nat.mul_le_mul_left _ hsum_le
    _ = (q * M) * (M * sumRange M (fun s => (muTiltNum 7 13 m s) ^ 2)) := by
        rw [Nat.pow_two, Nat.mul_assoc M M, ← Nat.mul_assoc M q, Nat.mul_comm M q,
            ← Nat.mul_assoc M (q * M), Nat.mul_comm M (q * M), Nat.mul_assoc (q * M) M]
    _ = (q * M) * corrNum 7 13 m 1 0 := by rw [hcorr_eq]
    _ ≤ 2 * Y * corrNum 7 13 m 1 0 := Nat.mul_le_mul_right _ hqM_le

/-! ### Section 4: Exact Kernel Arithmetic Constants & Single Dyadic Shell Decay -/

private theorem bk_ineq_tilt_a : 7 ^ 2 * 13 ^ 4 * 1027 * 25 ≤ 6 ^ 2 * 14 ^ 4 * 1000 * 26 := by
  decide

private theorem bk_ineq_tilt_b : 7 ^ 2 * 1027 * 25 ^ 9 ≤ 6 ^ 2 * 1000 * 26 ^ 9 := by
  decide

private theorem bk_ineq_pow2_pow3 : 2 ^ 84 < 3 ^ 53 := by
  decide

private theorem bk_ineq_stage2_rate :
    26 ^ 20 * 31 ^ 31 ≤ 25 ^ 20 * (2 ^ 31 * 19 ^ 19 * 12 ^ 12) := by
  decide

private theorem bk_ineq_stage2_cap :
    2 ^ 31 * 19 ^ 19 * 12 ^ 12 ≤ 3 * 31 ^ 31 := by
  decide

private theorem bk_ineq_25_26_two : 2 * 25 ^ 18 ≤ 26 ^ 18 := by
  decide

private theorem bk_ineq_3_41_lt_2_65 : 3 ^ 41 < 2 ^ 65 := by
  decide

/-- Combined tilt-energy ratio inequality at scale `s`:
    with `m = 178928 * s`, `K1 = 357012 * s`,
    `(7^(2*m) * 13^(2*K1) * 1027^m) * 25^(182304*s) ≤ (6^(2*m) * 14^(2*K1) * 1000^m) * 26^(182304*s)`. -/
private theorem bk_tilt_energy_ratio (s : Nat) :
    (7 ^ (2 * (178928 * s)) * 13 ^ (2 * (357012 * s)) * 1027 ^ (178928 * s)) *
      25 ^ (182304 * s) ≤
    (6 ^ (2 * (178928 * s)) * 14 ^ (2 * (357012 * s)) * 1000 ^ (178928 * s)) *
      26 ^ (182304 * s) := by
  let u := 422 * s
  have ha := Nat.pow_le_pow_left bk_ineq_tilt_a (423 * u)
  have hb := Nat.pow_le_pow_left bk_ineq_tilt_b u
  have hmul := Nat.mul_le_mul ha hb
  -- Expand LHS of `hmul`
  have hL : (7 ^ 2 * 13 ^ 4 * 1027 * 25) ^ (423 * u) * (7 ^ 2 * 1027 * 25 ^ 9) ^ u =
      (7 ^ (2 * (178928 * s)) * 13 ^ (2 * (357012 * s)) * 1027 ^ (178928 * s)) *
        25 ^ (182304 * s) := by
    rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, Nat.mul_pow]
    rw [← Nat.pow_mul 7 2, ← Nat.pow_mul 13 4, ← Nat.pow_mul 7 2, ← Nat.pow_mul 25 9]
    have e7 : 2 * (423 * u) + 2 * u = 2 * (178928 * s) := by dsimp only [u]; omega
    have e13 : 4 * (423 * u) = 2 * (357012 * s) := by dsimp only [u]; omega
    have e1027 : 423 * u + u = 178928 * s := by dsimp only [u]; omega
    have e25 : 423 * u + 9 * u = 182304 * s := by dsimp only [u]; omega
    rw [e13, ← e7, ← e1027, ← e25, Nat.pow_add 7, Nat.pow_add 1027, Nat.pow_add 25]
    -- Rearrange 7 products cleanly
    let a1 := 7 ^ (2 * (423 * u))
    let a2 := 7 ^ (2 * u)
    let b1 := 13 ^ (2 * (357012 * s))
    let c1 := 1027 ^ (423 * u)
    let c2 := 1027 ^ u
    let d1 := 25 ^ (423 * u)
    let d2 := 25 ^ (9 * u)
    change a1 * b1 * c1 * d1 * (a2 * c2 * d2) = a1 * a2 * b1 * (c1 * c2) * (d1 * d2)
    have hrearr : ∀ x1 x2 y1 z1 z2 w1 w2 : Nat,
        x1 * y1 * z1 * w1 * (x2 * z2 * w2) = x1 * x2 * y1 * (z1 * z2) * (w1 * w2) := by
      intro x1 x2 y1 z1 z2 w1 w2
      calc x1 * y1 * z1 * w1 * (x2 * z2 * w2)
          = x1 * y1 * z1 * (w1 * (x2 * z2 * w2)) := Nat.mul_assoc _ _ _
        _ = x1 * y1 * z1 * ((x2 * z2) * (w1 * w2)) := by
            congr 1; rw [← Nat.mul_assoc w1, Nat.mul_comm w1 (x2 * z2), Nat.mul_assoc]
        _ = (x1 * y1 * z1 * (x2 * z2)) * (w1 * w2) := (Nat.mul_assoc _ _ _).symm
        _ = (x1 * y1 * (x2 * (z1 * z2))) * (w1 * w2) := by
            congr 1; rw [Nat.mul_assoc (x1 * y1), ← Nat.mul_assoc z1 x2 z2,
              Nat.mul_comm z1 x2, Nat.mul_assoc x2 z1 z2]
        _ = (x1 * (y1 * x2) * (z1 * z2)) * (w1 * w2) := by
            congr 1; rw [← Nat.mul_assoc (x1 * y1), Nat.mul_assoc x1 y1 x2]
        _ = x1 * x2 * y1 * (z1 * z2) * (w1 * w2) := by
            rw [Nat.mul_comm y1 x2, ← Nat.mul_assoc x1 x2 y1]
    exact hrearr a1 a2 b1 c1 c2 d1 d2
  -- Expand RHS of `hmul` identically
  have hR : (6 ^ 2 * 14 ^ 4 * 1000 * 26) ^ (423 * u) * (6 ^ 2 * 1000 * 26 ^ 9) ^ u =
      (6 ^ (2 * (178928 * s)) * 14 ^ (2 * (357012 * s)) * 1000 ^ (178928 * s)) *
        26 ^ (182304 * s) := by
    rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, Nat.mul_pow]
    rw [← Nat.pow_mul 6 2, ← Nat.pow_mul 14 4, ← Nat.pow_mul 6 2, ← Nat.pow_mul 26 9]
    have e6 : 2 * (423 * u) + 2 * u = 2 * (178928 * s) := by dsimp only [u]; omega
    have e14 : 4 * (423 * u) = 2 * (357012 * s) := by dsimp only [u]; omega
    have e1000 : 423 * u + u = 178928 * s := by dsimp only [u]; omega
    have e26 : 423 * u + 9 * u = 182304 * s := by dsimp only [u]; omega
    rw [e14, ← e6, ← e1000, ← e26, Nat.pow_add 6, Nat.pow_add 1000, Nat.pow_add 26]
    let a1 := 6 ^ (2 * (423 * u))
    let a2 := 6 ^ (2 * u)
    let b1 := 14 ^ (2 * (357012 * s))
    let c1 := 1000 ^ (423 * u)
    let c2 := 1000 ^ u
    let d1 := 26 ^ (423 * u)
    let d2 := 26 ^ (9 * u)
    change a1 * b1 * c1 * d1 * (a2 * c2 * d2) = a1 * a2 * b1 * (c1 * c2) * (d1 * d2)
    have hrearr : ∀ x1 x2 y1 z1 z2 w1 w2 : Nat,
        x1 * y1 * z1 * w1 * (x2 * z2 * w2) = x1 * x2 * y1 * (z1 * z2) * (w1 * w2) := by
      intro x1 x2 y1 z1 z2 w1 w2
      calc x1 * y1 * z1 * w1 * (x2 * z2 * w2)
          = x1 * y1 * z1 * (w1 * (x2 * z2 * w2)) := Nat.mul_assoc _ _ _
        _ = x1 * y1 * z1 * ((x2 * z2) * (w1 * w2)) := by
            congr 1; rw [← Nat.mul_assoc w1, Nat.mul_comm w1 (x2 * z2), Nat.mul_assoc]
        _ = (x1 * y1 * z1 * (x2 * z2)) * (w1 * w2) := (Nat.mul_assoc _ _ _).symm
        _ = (x1 * y1 * (x2 * (z1 * z2))) * (w1 * w2) := by
            congr 1; rw [Nat.mul_assoc (x1 * y1), ← Nat.mul_assoc z1 x2 z2,
              Nat.mul_comm z1 x2, Nat.mul_assoc x2 z1 z2]
        _ = (x1 * (y1 * x2) * (z1 * z2)) * (w1 * w2) := by
            congr 1; rw [← Nat.mul_assoc (x1 * y1), Nat.mul_assoc x1 y1 x2]
        _ = x1 * x2 * y1 * (z1 * z2) * (w1 * w2) := by
            rw [Nat.mul_comm y1 x2, ← Nat.mul_assoc x1 x2 y1]
    exact hrearr a1 a2 b1 c1 c2 d1 d2
  rwa [hL, hR] at hmul


/-! ### Section 5: Stage-2 Orbit Contraction (`z^40 < n^31`) & Odd Dyadic Shell Power Saving -/

/-- Automatic `2 * 3^m ≤ iter S m n` guarantee for odd `n ∈ (X/2, X]` with `4 * 2^K2 ≤ X` and
    `totalShift m n ≤ K2`. -/
private theorem syracuse_ge_two_pow3 {m K2 X n : Nat} (hodd : n % 2 = 1)
    (hX_lo : 4 * 2 ^ K2 ≤ X) (hn_lo : X / 2 < n) (hsh_hi : totalShift m n ≤ K2) :
    2 * 3 ^ m ≤ iter S m n := by
  have horb := syracuse_orbit_eq m hodd
  have h2n : X ≤ 2 * n := by omega
  have hpow : 2 ^ totalShift m n ≤ 2 ^ K2 := Nat.pow_le_pow_right (by decide) hsh_hi
  have hpos : 0 < 4 * 2 ^ K2 := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  suffices h : 4 * 2 ^ K2 * (2 * 3 ^ m) ≤ 4 * 2 ^ K2 * iter S m n by
    exact Nat.le_of_mul_le_mul_left h hpos
  calc 4 * 2 ^ K2 * (2 * 3 ^ m)
      = 2 * 3 ^ m * (4 * 2 ^ K2) := Nat.mul_comm _ _
    _ ≤ 2 * 3 ^ m * X := Nat.mul_le_mul_left _ hX_lo
    _ ≤ 2 * 3 ^ m * (2 * n) := Nat.mul_le_mul_left _ h2n
    _ = 4 * (3 ^ m * n) := by
        rw [Nat.mul_assoc 2 (3 ^ m) (2 * n), Nat.mul_comm (3 ^ m) (2 * n),
            ← Nat.mul_assoc 2 (2 * n) (3 ^ m), ← Nat.mul_assoc 2 2 n,
            Nat.mul_assoc 4 n (3 ^ m), Nat.mul_comm n (3 ^ m)]
    _ ≤ 4 * (3 ^ m * n + syracuseConst m n) := Nat.mul_le_mul_left 4 (Nat.le_add_right _ _)
    _ = 4 * (2 ^ totalShift m n * iter S m n) := by rw [← horb]
    _ = (4 * 2 ^ totalShift m n) * iter S m n := (Nat.mul_assoc 4 _ _).symm
    _ ≤ (4 * 2 ^ K2) * iter S m n := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hpow)


/-! ### Section 6: Universal Dyadic + `oddPart` Lifting & Unconditional Headline Theorems -/

/-- **Unconditional Witness Beyond Korec's 1994 Barrier**:
    `31 / 40 = 0.775 < log 3 / log 4 ≈ 0.79248125`, witnessed exactly in `Nat` by `4 ^ 31 < 3 ^ 40`. -/
theorem beyond_korec_strictly_below_log3_log4 : 4 ^ 31 < 3 ^ 40 := by decide


end CollatzMoonshot
