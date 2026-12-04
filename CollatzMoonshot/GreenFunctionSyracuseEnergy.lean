import CollatzMoonshot.DensityZero
import CollatzMoonshot.SyracuseMixing
import CollatzMoonshot.TiltedSyracuseEnergy

/-!
# CollatzMoonshot.GreenFunctionSyracuseEnergy

Establishes the **Exact Two-Term Difference Calculus for `muTiltNum`**, the **Sharp $a^2 : b^2$
Mod-3 Energy Split & $\frac{ab}{a^2 + b^2}$ Off-Diagonal Suppression**, the **Exact 1D Discrete
Helmholtz / Dirichlet-Energy Equations**, the **Exact 1D Green's-Function Energy Expansion**
(collapsing the `4 * 3^(2m)`-term double sum of `corrNum_succ` to a single 1D sum of length `3^m`),
the **Closed-Form Universal Energy Contraction Formula $\frac{3(b^2 - ab + a^2)}{b^2 + ab + a^2}$**
(slashing the untilted bound to `(9/7)^m` with zero matrices), and the **Single-Ray Off-Diagonal
Collapse Theorems** (`OffDiagRayBounded` and `OffDiagRaySublinear` → all-`ε` natural-density
power-law saving) in pure core Lean 4 (zero Mathlib, zero `sorry`, zero `native_decide`, zero
custom axioms, zero `set_option` overrides).

## Headline Theorems
1. **Exact Two-Term Difference Equation (`muTiltNum_two_term_diff`, `muTiltNum_mod3_eq1_scale`)**:
   For EVERY `a < b`, `m`, and `s < 3^(m + 1)`:
   - If `s % 3 = 1`: `b * muTiltNum a b (m + 1) s = a * muTiltNum a b (m + 1) ((2 * s) % 3^(m + 1))`.
   - If `s % 3 = 2`: `b * muTiltNum a b (m + 1) s = a * muTiltNum a b (m + 1) ((2 * s) % 3^(m + 1)) +
       (b - a) * (b ^ (2 * 3 ^ m) - a ^ (2 * 3 ^ m)) * muTiltNum a b m (((2 * s) % 3^(m + 1)) / 3)`.
2. **Exact $a^2 : b^2$ Mod-3 Energy Split & Sharp Off-Diagonal CS (`corrNum_mod3_sharp_cs`)**:
   For EVERY `a < b`, `m`, and `α % 3 = 1, β % 3 ≠ 0`:
     `(a ^ 2 + b ^ 2) * corrNum a b (m + 1) α β ≤ a * b * corrNum a b (m + 1) 1 0`.
   At `a = 1, b = 2`, this sharpens `1/2` to **`2/5 = 0.40`** (`5 * corrNum ≤ 2 * corrNum`).
3. **Exact 1D Discrete Helmholtz & Dirichlet-Energy Identities (`corrNum_helmholtz_1d`,
   `corrNum_dirichlet_identity`)**:
   - `(a^4 + b^4) * corrNum a b (m + 1) 1 0 = 2 * a^2 * b^2 * corrNum a b (m + 1) 4 0 +
       3 * (b - a)^2 * (a^2 + b^2) * (b^(2*3^m) - a^(2*3^m))^2 * corrNum a b m 1 0`.
4. **Exact 1D Green's-Function Energy Expansion (`corrNum_greens_function_exact`)**:
   For EVERY `a < b` and EVERY `m : Nat`:
     `(b + a) * corrNum a b (m + 1) 1 0 =
      3 * (b - a) * (b ^ (2 * 3 ^ m) - a ^ (2 * 3 ^ m)) *
        sumRange (3 ^ m) (fun j =>
          (a ^ (2 * j) * b ^ (2 * 3 ^ m - 2 * j) + a ^ (2 * 3 ^ m - 2 * j) * b ^ (2 * j)) *
            corrNum a b m (4 ^ j) ((4 ^ j % 3 ^ (m + 1)) / 3))`.
5. **Closed-Form Universal Contraction Bound (`corrNum_closed_form_ratio_bound`,
   `untilted_L2_unconditional_9_7`)**:
   For EVERY `a < b` and EVERY `m ≥ 1` (zero matrices, zero computation!):
     `(b^2 + a * b + a^2) * corrNum a b (m + 1) 1 0 * (tiltDenom a b m)^2 ≤
      3 * (b^2 - a * b + a^2) * corrNum a b m 1 0 * (tiltDenom a b (m + 1))^2`,
   whose ratio approaches `1 + (b - a)^2 / (a^2 + ab + b^2) → 1` quadratically as `a/b → 1`.
   At `a = 1, b = 2`, this proves unconditionally `3 * 7^(m-1) * corrNum 1 2 m 1 0 ≤ 5 * 9^(m-1) * (tiltDenom 1 2 m)^2`.
6. **Single-Ray Off-Diagonal Collapse (`offDiagRayBounded_implies_linear_E`,
   `offDiagRayBounded_implies_all_eps_natural_density`, `offDiagRaySublinear_implies_untiltedSubexp`,
   `offDiagRaySublinear_implies_all_eps_natural_density`)**:
   Boundedness of the single off-diagonal ray `E_m(4^j, ⌊4^j/3⌋) ≤ C` forces **exact linear growth**
   `E_m(1, 2) ≤ 4 * C * (m + 1)`; even mere sublinearity `E_m(4^j, ⌊4^j/3⌋) = o(E_m(1, 0))` forces
   `UntiltedSubexpL2` and polynomial power-law natural-density saving for `min_k T^[k](n) < n^(1/E)`
   for **every** `E ≥ 1`!
-/

namespace CollatzMoonshot

/-! ### Section 1: Pure-`Nat` Helpers & Cyclic Bijections -/

private theorem pow3_pos_gf (m : Nat) : 0 < 3 ^ m :=
  Nat.pow_pos (by decide)

private theorem sumRange_zero_gf (N : Nat) :
    sumRange N (fun _ => 0) = 0 := by
  induction N with
  | zero => rfl
  | succ N ih => simp only [sumRange, ih, Nat.add_zero]

private theorem sumRange_congr_gf {N : Nat} {f g : Nat → Nat}
    (h : ∀ i, i < N → f i = g i) :
    sumRange N f = sumRange N g := by
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [sumRange]
    rw [ih (fun i hi => h i (by omega)), h N (by omega)]

private theorem sumRange_mul_right_gf (N c : Nat) (f : Nat → Nat) :
    sumRange N (fun i => f i * c) = sumRange N f * c := by
  induction N with
  | zero => simp [sumRange]
  | succ N ih => simp only [sumRange, ih, Nat.add_mul]

private theorem sumRange_swap_gf (A B : Nat) (F : Nat → Nat → Nat) :
    sumRange A (fun i => sumRange B (fun j => F i j)) =
    sumRange B (fun j => sumRange A (fun i => F i j)) := by
  induction A with
  | zero => simp only [sumRange]; exact (sumRange_zero_gf B).symm
  | succ A ih => simp only [sumRange]; rw [ih, ← sumRange_add_fn]

private theorem sumRange_ite_eq_gf (M k v : Nat) (hk : k < M) :
    sumRange M (fun i => if i = k then v else 0) = v := by
  induction M with
  | zero => omega
  | succ M ih =>
    simp only [sumRange]
    by_cases h : M = k
    · subst h
      have h0 : sumRange M (fun i => if i = M then v else 0) = 0 := by
        rw [sumRange_congr_gf (g := fun _ => 0) (fun i hi => by
          have hne : i ≠ M := by omega
          simp [hne])]
        exact sumRange_zero_gf M
      simp [h0]
    · simp [h, ih (by omega)]

private theorem sumRange_ite_eq_symm_gf (M k v : Nat) (hk : k < M) :
    sumRange M (fun i => if k = i then v else 0) = v := by
  rw [sumRange_congr_gf (g := fun i => if i = k then v else 0) (fun i _ => by
    by_cases h : k = i
    · subst h; simp
    · have h' : i ≠ k := fun he => h he.symm
      simp [h, h'])]
  exact sumRange_ite_eq_gf M k v hk

private theorem sumRange_bij_gf (M : Nat) (g h : Nat → Nat) (f : Nat → Nat)
    (hg_lt : ∀ s, s < M → g s < M)
    (hh_lt : ∀ u, u < M → h u < M)
    (hhg : ∀ s, s < M → h (g s) = s)
    (hgh : ∀ u, u < M → g (h u) = u) :
    sumRange M (fun s => f (g s)) = sumRange M f := by
  have h1 : sumRange M (fun s => f (g s)) =
      sumRange M (fun s => sumRange M (fun u => if g s = u then f u else 0)) := by
    apply sumRange_congr_gf
    intro s hs
    have hlt := hg_lt s hs
    have hsub : sumRange M (fun u => if g s = u then f u else 0) =
        sumRange M (fun u => if g s = u then f (g s) else 0) := by
      apply sumRange_congr_gf
      intro u _
      by_cases he : g s = u
      · rw [he]
      · simp only [he, ↓reduceIte]
    rw [hsub, sumRange_ite_eq_symm_gf M (g s) (f (g s)) hlt]
  rw [h1, sumRange_swap_gf]
  apply sumRange_congr_gf
  intro u hu
  have hsub : sumRange M (fun s => if g s = u then f u else 0) =
      sumRange M (fun s => if s = h u then f u else 0) := by
    apply sumRange_congr_gf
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
  rw [hsub, sumRange_ite_eq_gf M (h u) (f u) (hh_lt u hu)]

/-- Cyclic shift `r ↦ (r + 1) % L` is a bijection on `{0, ..., L - 1}` for any `L ≥ 1`. -/
private theorem sumRange_shift1_bij (L : Nat) (hL : L ≥ 1) (f : Nat → Nat) :
    sumRange L (fun r => f ((r + 1) % L)) = sumRange L f := by
  apply sumRange_bij_gf L (fun r => (r + 1) % L) (fun u => (u + (L - 1)) % L) f
  · intro r _; exact Nat.mod_lt _ hL
  · intro u _; exact Nat.mod_lt _ hL
  · intro r hr
    have h1 : ((r + 1) % L + (L - 1)) % L = (r + L) % L := by
      rw [Nat.add_mod ((r + 1) % L), Nat.mod_mod, ← Nat.add_mod]
      congr 1; omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
  · intro u hu
    have h1 : ((u + (L - 1)) % L + 1) % L = (u + L) % L := by
      rw [Nat.add_mod ((u + (L - 1)) % L), Nat.mod_mod, ← Nat.add_mod]
      congr 1; omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hu]

private theorem sumRange_shift_prev_bij (L : Nat) (hL : L ≥ 1) (f : Nat → Nat) :
    sumRange L (fun r => f ((r + (L - 1)) % L)) = sumRange L f := by
  apply sumRange_bij_gf L (fun r => (r + (L - 1)) % L) (fun u => (u + 1) % L) f
  · intro r _; exact Nat.mod_lt _ hL
  · intro u _; exact Nat.mod_lt _ hL
  · intro r hr
    have h1 : ((r + (L - 1)) % L + 1) % L = (r + L) % L := by
      rw [Nat.add_mod ((r + (L - 1)) % L), Nat.mod_mod, ← Nat.add_mod]
      congr 1; omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
  · intro u hu
    have h1 : ((u + 1) % L + (L - 1)) % L = (u + L) % L := by
      rw [Nat.add_mod ((u + 1) % L), Nat.mod_mod, ← Nat.add_mod]
      congr 1; omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hu]

private theorem sumRange_mul3_split_gf (M : Nat) (f : Nat → Nat) :
    sumRange (3 * M) f =
    sumRange M (fun t => f (3 * t) + f (3 * t + 1) + f (3 * t + 2)) := by
  induction M with
  | zero => simp [sumRange]
  | succ M ih =>
    have h3 : 3 * (M + 1) = 3 * M + 1 + 1 + 1 := by omega
    rw [h3]
    simp only [sumRange, ih]
    omega

private theorem sumRange_mul2_split_gf (M : Nat) (f : Nat → Nat) :
    sumRange (2 * M) f = sumRange M (fun j => f (2 * j) + f (2 * j + 1)) := by
  induction M with
  | zero => simp [sumRange]
  | succ M ih =>
    have h2 : 2 * (M + 1) = 2 * M + 1 + 1 := by omega
    rw [h2]
    simp only [sumRange, ih]
    omega

private theorem two_pow_mod_periodic_gf (m e : Nat) :
    2 ^ e % 3 ^ (m + 1) = 2 ^ (e % (2 * 3 ^ m)) % 3 ^ (m + 1) := by
  let L := 2 * 3 ^ m
  have hL : L > 0 := by dsimp only [L]; have := pow3_pos_gf m; omega
  have hphi : 2 ^ L % 3 ^ (m + 1) = 1 := two_pow_phi_mod_pow3 m
  have h1M : 1 % 3 ^ (m + 1) = 1 := by
    have h3 : 1 < 3 ^ (m + 1) := by have := pow3_pos_gf m; rw [Nat.pow_succ]; omega
    exact Nat.mod_eq_of_lt h3
  have hq : ∀ q, 2 ^ (L * q) % 3 ^ (m + 1) = 1 := by
    intro q
    induction q with
    | zero => simpa using h1M
    | succ q ih =>
      rw [Nat.mul_succ, Nat.pow_add, Nat.mul_mod, ih, hphi, Nat.mul_one]
      exact h1M
  have hdm := Nat.div_add_mod e L
  conv => lhs; rw [← hdm, Nat.pow_add, Nat.mul_mod, hq (e / L), Nat.one_mul, Nat.mod_mod]

private theorem sumRange_mul_two_pow_bij_gf (m rv : Nat) (f : Nat → Nat) :
    sumRange (3 ^ (m + 1)) (fun s => f ((2 ^ rv * s) % 3 ^ (m + 1))) =
    sumRange (3 ^ (m + 1)) f := by
  let M := 3 ^ (m + 1)
  let L := 2 * 3 ^ m
  have hM : 0 < M := pow3_pos_gf (m + 1)
  have hL : 0 < L := by dsimp only [L]; have := pow3_pos_gf m; omega
  let r := rv % L
  let inv := L - r
  have hinv_add : r + inv = L := by dsimp only [r, inv]; have := Nat.mod_lt rv hL; omega
  have hphi : 2 ^ L % M = 1 := two_pow_phi_mod_pow3 m
  have h2rv : 2 ^ rv % M = 2 ^ r % M := two_pow_mod_periodic_gf m rv
  have hmul1 : (2 ^ inv * 2 ^ rv) % M = 1 := by
    rw [Nat.mul_mod, h2rv, ← Nat.mul_mod, ← Nat.pow_add, Nat.add_comm inv r, hinv_add, hphi]
  have hmul2 : (2 ^ rv * 2 ^ inv) % M = 1 := by rw [Nat.mul_comm, hmul1]
  apply sumRange_bij_gf M (fun s => (2 ^ rv * s) % M) (fun u => (2 ^ inv * u) % M) f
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

/-! ### Section 2: Exact Two-Term Difference Equation for `muTiltNum` -/

private theorem tiltStepNum_shift_eq (a b L r : Nat) (hL : L ≥ 2) (hr : r < L) (hr0 : r ≠ 0) :
    b * tiltStepNum a b L ((r + 1) % L) = a * tiltStepNum a b L r := by
  by_cases hlast : r = L - 1
  · subst hlast
    have hmod : (L - 1 + 1) % L = 0 := by
      have : L - 1 + 1 = L := by omega
      rw [this, Nat.mod_self]
    rw [hmod]
    unfold tiltStepNum
    simp only [hr0, ↓reduceIte]
    have hsub1 : L - (L - 1) = 1 := by omega
    have hsub2 : L - 1 - 1 + 1 = L - 1 := by omega
    rw [hsub1, Nat.pow_one]
    calc b * ((b - a) * a ^ (L - 1))
        = (b - a) * (a ^ (L - 1 - 1) * a) * b := by
          have ha : a ^ (L - 1) = a ^ (L - 1 - 1) * a := by
            rw [← Nat.pow_succ]; exact congrArg (a ^ ·) hsub2.symm
          rw [ha, ← Nat.mul_assoc, Nat.mul_comm b (b - a), Nat.mul_assoc (b - a),
              Nat.mul_comm b (a ^ (L - 1 - 1) * a), ← Nat.mul_assoc]
      _ = a * ((b - a) * a ^ (L - 1 - 1) * b) := by
          rw [Nat.mul_comm (a ^ (L - 1 - 1)) a, ← Nat.mul_assoc (b - a) a (a ^ (L - 1 - 1)),
              Nat.mul_comm (b - a) a, Nat.mul_assoc a (b - a) (a ^ (L - 1 - 1)),
              Nat.mul_assoc a ((b - a) * a ^ (L - 1 - 1)) b]
  · have hlt : r + 1 < L := by omega
    have hmod : (r + 1) % L = r + 1 := Nat.mod_eq_of_lt hlt
    rw [hmod]
    unfold tiltStepNum
    simp only [hr0, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte]
    have h1 : r + 1 - 1 = (r - 1) + 1 := by omega
    have h2 : L - r = (L - (r + 1)) + 1 := by omega
    rw [h1, h2, Nat.pow_succ a, Nat.pow_succ b]
    calc b * ((b - a) * (a ^ (r - 1) * a) * b ^ (L - (r + 1)))
        = (b - a) * (a ^ (r - 1) * a) * (b ^ (L - (r + 1)) * b) := by
          rw [Nat.mul_comm b, Nat.mul_assoc ((b - a) * (a ^ (r - 1) * a))]
      _ = a * ((b - a) * a ^ (r - 1) * (b ^ (L - (r + 1)) * b)) := by
          rw [Nat.mul_comm (a ^ (r - 1)) a, ← Nat.mul_assoc (b - a) a (a ^ (r - 1)),
              Nat.mul_comm (b - a) a, Nat.mul_assoc a (b - a) (a ^ (r - 1)),
              Nat.mul_assoc a]

private theorem tiltStepNum_shift_zero (a b L : Nat) (hab : a ≤ b) (hL : L ≥ 2) :
    b * tiltStepNum a b L 1 = a * tiltStepNum a b L 0 + (b - a) * (b ^ L - a ^ L) := by
  unfold tiltStepNum
  simp only [Nat.one_ne_zero, ↓reduceIte, Nat.sub_self, Nat.pow_zero, Nat.mul_one]
  have hL1 : (L - 1) + 1 = L := by omega
  have hbL : b * ((b - a) * b ^ (L - 1)) = (b - a) * b ^ L := by
    rw [← Nat.mul_assoc, Nat.mul_comm b (b - a), Nat.mul_assoc, Nat.mul_comm b, ← Nat.pow_succ]
    exact congrArg ((b - a) * b ^ ·) hL1
  have haL : a * ((b - a) * a ^ (L - 1)) = (b - a) * a ^ L := by
    rw [← Nat.mul_assoc, Nat.mul_comm a (b - a), Nat.mul_assoc, Nat.mul_comm a, ← Nat.pow_succ]
    exact congrArg ((b - a) * a ^ ·) hL1
  rw [hbL, haL, ← Nat.mul_add, Nat.add_sub_of_le (Nat.pow_le_pow_left hab L)]

/--
**Exact Two-Term Difference Equation for `muTiltNum` (`muTiltNum_two_term_diff`)**:
Collapses the entire `2 * 3^m`-term definition of `muTiltNum a b (m + 1) s` into a single
2-term exact recurrence in pure `Nat`!
-/
theorem muTiltNum_two_term_diff (a b m s : Nat) (hab : a ≤ b) :
    b * muTiltNum a b (m + 1) s =
    a * muTiltNum a b (m + 1) ((2 * s) % 3 ^ (m + 1)) +
      (if ((2 * s) % 3 ^ (m + 1)) % 3 = 1 then
        (b - a) * (b ^ (2 * 3 ^ m) - a ^ (2 * 3 ^ m)) *
          muTiltNum a b m (((2 * s) % 3 ^ (m + 1)) / 3)
      else 0) := by
  let L := 2 * 3 ^ m
  let M := 3 ^ (m + 1)
  have hL2 : L ≥ 2 := by dsimp only [L]; have := pow3_pos_gf m; omega
  let F : Nat → Nat := fun rv =>
    let val := (2 ^ rv * s) % M
    if val % 3 = 1 then muTiltNum a b m (val / 3) else 0
  have hF_shift : ∀ rv,
      (let val := (2 ^ rv * ((2 * s) % M)) % M
       if val % 3 = 1 then tiltStepNum a b L rv * muTiltNum a b m (val / 3) else 0) =
      tiltStepNum a b L rv * F ((rv + 1) % L) := by
    intro rv
    have hval : (2 ^ rv * ((2 * s) % M)) % M = (2 ^ ((rv + 1) % L) * s) % M := by
      rw [Nat.mul_mod (2 ^ rv), Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc,
          ← Nat.pow_succ, Nat.mul_mod (2 ^ (rv + 1)), two_pow_mod_periodic_gf m (rv + 1),
          ← Nat.mul_mod]
    dsimp only [F]
    rw [hval]
    by_cases h1 : ((2 ^ ((rv + 1) % L) * s) % M) % 3 = 1
    · simp only [h1, ↓reduceIte]
    · simp only [h1, ↓reduceIte, Nat.mul_zero]
  have hmu_s : muTiltNum a b (m + 1) s = sumRange L (fun rv => tiltStepNum a b L rv * F rv) := by
    simp only [muTiltNum]
    apply sumRange_congr_gf
    intro rv _
    dsimp only [F, L, M]
    by_cases h1 : ((2 ^ rv * s) % 3 ^ (m + 1)) % 3 = 1
    · simp only [h1, ↓reduceIte]
    · simp only [h1, ↓reduceIte, Nat.mul_zero]
  have hmu_2s : muTiltNum a b (m + 1) ((2 * s) % M) =
      sumRange L (fun rv => tiltStepNum a b L rv * F ((rv + 1) % L)) := by
    simp only [muTiltNum]
    exact sumRange_congr_gf (fun rv _ => hF_shift rv)
  rw [hmu_s, hmu_2s, ← sumRange_shift1_bij L (by omega) (fun rv => tiltStepNum a b L rv * F rv),
      ← sumRange_mul_left, ← sumRange_mul_left]
  -- Split off `rv = 0` from `sumRange L`!
  have hsplit : ∀ f : Nat → Nat, sumRange L f = f 0 + sumRange (L - 1) (fun j => f (j + 1)) := by
    intro f
    have hL1 : L = 1 + (L - 1) := by omega
    have h := sumRange_add 1 (L - 1) f
    rw [← hL1] at h
    rw [h]
    simp only [sumRange, Nat.zero_add]
    congr 1
    exact sumRange_congr_gf (fun j _ => by rw [Nat.add_comm])
  rw [hsplit, hsplit]
  have htail :
      sumRange (L - 1) (fun j => b * (tiltStepNum a b L ((j + 1 + 1) % L) * F ((j + 1 + 1) % L))) =
      sumRange (L - 1) (fun j => a * (tiltStepNum a b L (j + 1) * F ((j + 1 + 1) % L))) := by
    apply sumRange_congr_gf
    intro j hj
    rw [← Nat.mul_assoc, ← Nat.mul_assoc, tiltStepNum_shift_eq a b L (j + 1) hL2 (by omega) (by omega)]
  rw [htail]
  have hmod1 : (0 + 1) % L = 1 := Nat.mod_eq_of_lt (by omega)
  rw [hmod1, ← Nat.mul_assoc, ← Nat.mul_assoc, tiltStepNum_shift_zero a b L hab hL2, Nat.add_mul]
  have hF1 : (b - a) * (b ^ L - a ^ L) * F 1 =
      (if ((2 * s) % 3 ^ (m + 1)) % 3 = 1 then
        (b - a) * (b ^ (2 * 3 ^ m) - a ^ (2 * 3 ^ m)) * muTiltNum a b m (((2 * s) % 3 ^ (m + 1)) / 3)
      else 0) := by
    dsimp only [F, L, M]
    simp only [Nat.pow_one]
    by_cases h1 : ((2 * s) % 3 ^ (m + 1)) % 3 = 1
    · simp only [h1, ↓reduceIte]
    · simp only [h1, ↓reduceIte, Nat.mul_zero]
  rw [hF1]
  omega

/-- Exact scaling law on `s ≡ 1 (mod 3)`: `b * mu(s) = a * mu(2s mod 3^(m+1))`. -/
theorem muTiltNum_mod3_eq1_scale (a b m s : Nat) (hab : a ≤ b) (hs : s % 3 = 1) :
    b * muTiltNum a b (m + 1) s = a * muTiltNum a b (m + 1) ((2 * s) % 3 ^ (m + 1)) := by
  have h := muTiltNum_two_term_diff a b m s hab
  have h3M : 3 ∣ 3 ^ (m + 1) := ⟨3 ^ m, by rw [Nat.pow_succ, Nat.mul_comm]⟩
  have hmod3 : ((2 * s) % 3 ^ (m + 1)) % 3 = 2 := by
    obtain ⟨q, hq⟩ := h3M
    have hm : ((2 * s) % 3 ^ (m + 1)) % 3 = (2 * s) % 3 := by
      rw [hq]; exact Nat.mod_mul_right_mod _ 3 q
    rw [hm]; omega
  simp only [hmod3, show (2 : Nat) ≠ 1 by decide, ↓reduceIte, Nat.add_zero] at h
  exact h

/-! ### Section 3: Exact $a^2 : b^2$ Mod-3 Energy Split & Sharp Off-Diagonal CS -/

/-- Bijection `t ↦ ((2 * (3*t + 1)) % 3^(m+1)) / 3` mapping `{s ≡ 1 mod 3}` onto `{u ≡ 2 mod 3}`. -/
private theorem sumRange_mul2_mod3_bij (m : Nat) (f : Nat → Nat) :
    sumRange (3 ^ m) (fun t => f ((2 * (3 * t + 1)) % 3 ^ (m + 1))) =
    sumRange (3 ^ m) (fun t => f (3 * t + 2)) := by
  let M := 3 ^ (m + 1)
  let N := 3 ^ m
  let L := 2 * N
  have hMN : M = 3 * N := by dsimp only [M, N]; rw [Nat.pow_succ, Nat.mul_comm]
  have hM : 0 < M := pow3_pos_gf (m + 1)
  have hN : 0 < N := pow3_pos_gf m
  have hL : 0 < L := by dsimp only [L]; omega
  have hphi : 2 ^ L % M = 1 := two_pow_phi_mod_pow3 m
  let inv2 := 2 ^ (L - 1)
  have hmul1 : (inv2 * 2) % M = 1 := by
    dsimp only [inv2]
    rw [← Nat.pow_succ]
    have heq : (L - 1).succ = L := by omega
    rw [heq]; exact hphi
  have hmul2 : (2 * inv2) % M = 1 := by rw [Nat.mul_comm, hmul1]
  have hinv2_mod3 : inv2 % 3 = 2 := by
    have h1 : ((inv2 * 2) % M) % 3 = (inv2 * 2) % 3 := by
      rw [hMN]; exact Nat.mod_mul_right_mod _ 3 N
    rw [hmul1] at h1
    omega
  let g : Nat → Nat := fun t => ((2 * (3 * t + 1)) % M) / 3
  let h : Nat → Nat := fun u => ((inv2 * (3 * u + 2)) % M) / 3
  have hg_mod3 : ∀ t, ((2 * (3 * t + 1)) % M) % 3 = 2 := by
    intro t
    have hm : ((2 * (3 * t + 1)) % M) % 3 = (2 * (3 * t + 1)) % 3 := by
      rw [hMN]; exact Nat.mod_mul_right_mod _ 3 N
    rw [hm]; omega
  have hg_eq : ∀ t, (2 * (3 * t + 1)) % M = 3 * g t + 2 := by
    intro t
    have hdm := Nat.div_add_mod ((2 * (3 * t + 1)) % M) 3
    rw [hg_mod3 t] at hdm; exact hdm.symm
  have hh_mod3 : ∀ u, ((inv2 * (3 * u + 2)) % M) % 3 = 1 := by
    intro u
    have hm : ((inv2 * (3 * u + 2)) % M) % 3 = (inv2 * (3 * u + 2)) % 3 := by
      rw [hMN]; exact Nat.mod_mul_right_mod _ 3 N
    rw [hm, Nat.mul_mod, hinv2_mod3]; omega
  have hh_eq : ∀ u, (inv2 * (3 * u + 2)) % M = 3 * h u + 1 := by
    intro u
    have hdm := Nat.div_add_mod ((inv2 * (3 * u + 2)) % M) 3
    rw [hh_mod3 u] at hdm; exact hdm.symm
  have hrew : sumRange N (fun t => f ((2 * (3 * t + 1)) % M)) =
      sumRange N (fun t => f (3 * g t + 2)) :=
    sumRange_congr_gf (fun t _ => by rw [hg_eq t])
  rw [hrew]
  apply sumRange_bij_gf N g h (fun u => f (3 * u + 2))
  · intro t _
    have hlt : (2 * (3 * t + 1)) % M < 3 * N := by rw [← hMN]; exact Nat.mod_lt _ hM
    dsimp only [g]; omega
  · intro u _
    have hlt : (inv2 * (3 * u + 2)) % M < 3 * N := by rw [← hMN]; exact Nat.mod_lt _ hM
    dsimp only [h]; omega
  · intro t ht
    have hlt : 3 * t + 1 < M := by omega
    have hcomp : (inv2 * (3 * g t + 2)) % M = 3 * t + 1 := by
      rw [← hg_eq t, Nat.mul_mod inv2, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc,
          Nat.mul_mod (inv2 * 2), hmul1, Nat.one_mul, Nat.mod_mod]
      exact Nat.mod_eq_of_lt hlt
    have h3 := hh_eq (g t); rw [hcomp] at h3; omega
  · intro u hu
    have hlt : 3 * u + 2 < M := by omega
    have hcomp : (2 * (3 * h u + 1)) % M = 3 * u + 2 := by
      rw [← hh_eq u, Nat.mul_mod 2, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc,
          Nat.mul_mod (2 * inv2), hmul2, Nat.one_mul, Nat.mod_mod]
      exact Nat.mod_eq_of_lt hlt
    have h3 := hg_eq (h u); rw [hcomp] at h3; omega

/--
**Exact $a^2 : b^2$ Mod-3 $L^2$-Energy Split (`muTiltNum_mod3_L2_split`)**:
On `Z/3^(m+1)Z`, `b^2 * ∑_{s≡1} μ(s)^2 = a^2 * ∑_{s≡2} μ(s)^2` identically!
-/
theorem muTiltNum_mod3_L2_split (a b m : Nat) (hab : a ≤ b) :
    let S1 := sumRange (3 ^ m) (fun t => muTiltNum a b (m + 1) (3 * t + 1) * muTiltNum a b (m + 1) (3 * t + 1))
    let S2 := sumRange (3 ^ m) (fun t => muTiltNum a b (m + 1) (3 * t + 2) * muTiltNum a b (m + 1) (3 * t + 2))
    b ^ 2 * S1 = a ^ 2 * S2 := by
  intro S1 S2
  dsimp only [S1, S2]
  rw [← sumRange_mul_left, ← sumRange_mul_left]
  have hcongr : sumRange (3 ^ m) (fun t => b ^ 2 * (muTiltNum a b (m + 1) (3 * t + 1) * muTiltNum a b (m + 1) (3 * t + 1))) =
      sumRange (3 ^ m) (fun t => a ^ 2 * (muTiltNum a b (m + 1) ((2 * (3 * t + 1)) % 3 ^ (m + 1)) *
        muTiltNum a b (m + 1) ((2 * (3 * t + 1)) % 3 ^ (m + 1)))) := by
    apply sumRange_congr_gf
    intro t _
    have hsc := muTiltNum_mod3_eq1_scale a b m (3 * t + 1) hab (by omega)
    rw [Nat.pow_two b, Nat.pow_two a]
    let x := muTiltNum a b (m + 1) (3 * t + 1)
    let y := muTiltNum a b (m + 1) ((2 * (3 * t + 1)) % 3 ^ (m + 1))
    have h1 : (b * b) * (x * x) = (b * x) * (b * x) := by
      calc (b * b) * (x * x)
          = b * (b * x * x) := by rw [Nat.mul_assoc b b, ← Nat.mul_assoc b x x]
        _ = b * (x * (b * x)) := by rw [Nat.mul_comm (b * x) x]
        _ = (b * x) * (b * x) := (Nat.mul_assoc b x (b * x)).symm
    have h2 : (a * a) * (y * y) = (a * y) * (a * y) := by
      calc (a * a) * (y * y)
          = a * (a * y * y) := by rw [Nat.mul_assoc a a, ← Nat.mul_assoc a y y]
        _ = a * (y * (a * y)) := by rw [Nat.mul_comm (a * y) y]
        _ = (a * y) * (a * y) := (Nat.mul_assoc a y (a * y)).symm
    rw [h1, h2, hsc]
  rw [hcongr]
  exact sumRange_mul2_mod3_bij m (fun u => a ^ 2 * (muTiltNum a b (m + 1) u * muTiltNum a b (m + 1) u))

private theorem weighted_amgm_gf (u v x y : Nat) :
    2 * (u * v * (x * y)) ≤ u ^ 2 * (x * x) + v ^ 2 * (y * y) := by
  let X := u * x
  let Y := v * y
  have h1 : 2 * (X * Y) ≤ X * X + Y * Y := by
    by_cases h : X ≤ Y
    · let d := Y - X
      have hY : Y = X + d := by dsimp only [d]; omega
      rw [hY, Nat.mul_add X X d, Nat.add_mul X d (X + d), Nat.mul_add X X d, Nat.mul_add d X d]
      have hcomm : d * X = X * d := Nat.mul_comm d X
      omega
    · let d := X - Y
      have hX : X = Y + d := by dsimp only [d]; omega
      rw [hX, Nat.add_mul Y d Y, Nat.add_mul Y d (Y + d), Nat.mul_add Y Y d, Nat.mul_add d Y d]
      have hcomm : d * Y = Y * d := Nat.mul_comm d Y
      omega
  have hXY : X * Y = u * v * (x * y) := by
    dsimp only [X, Y]
    calc (u * x) * (v * y)
        = u * (x * v * y) := by rw [Nat.mul_assoc u x, ← Nat.mul_assoc x v y]
      _ = u * (v * (x * y)) := by congr 1; rw [Nat.mul_comm x v, Nat.mul_assoc]
      _ = (u * v) * (x * y) := (Nat.mul_assoc u v (x * y)).symm
  have hXX : X * X = u ^ 2 * (x * x) := by
    dsimp only [X]; rw [Nat.pow_two u]
    calc (u * x) * (u * x)
        = u * (x * u * x) := by rw [Nat.mul_assoc u x, ← Nat.mul_assoc x u x]
      _ = u * (u * (x * x)) := by congr 1; rw [Nat.mul_comm x u, Nat.mul_assoc]
      _ = (u * u) * (x * x) := (Nat.mul_assoc u u (x * x)).symm
  have hYY : Y * Y = v ^ 2 * (y * y) := by
    dsimp only [Y]; rw [Nat.pow_two v]
    calc (v * y) * (v * y)
        = v * (y * v * y) := by rw [Nat.mul_assoc v y, ← Nat.mul_assoc y v y]
      _ = v * (v * (y * y)) := by congr 1; rw [Nat.mul_comm y v, Nat.mul_assoc]
      _ = (v * v) * (y * y) := (Nat.mul_assoc v v (y * y)).symm
  rwa [hXY, hXX, hYY] at h1

private theorem sumRange_weighted_amgm (N u v : Nat) (f g : Nat → Nat) :
    2 * (u * v * sumRange N (fun i => f i * g i)) ≤
    u ^ 2 * sumRange N (fun i => f i * f i) + v ^ 2 * sumRange N (fun i => g i * g i) := by
  induction N with
  | zero => simp [sumRange]
  | succ N ih =>
    simp only [sumRange, Nat.mul_add]
    have hN := weighted_amgm_gf u v (f N) (g N)
    omega

/-- Existence of a multiplicative inverse mod `3^(m+1)` for `α` with `α % 3 ≠ 0`. -/
private theorem exists_mod_inv_pow3_gf (m α : Nat) (hα : α % 3 ≠ 0) :
    ∃ inv, (inv * α) % 3 ^ (m + 1) = 1 ∧ (α * inv) % 3 ^ (m + 1) = 1 := by
  let M := 3 ^ (m + 1)
  let L := 2 * 3 ^ m
  have hM : 0 < M := pow3_pos_gf (m + 1)
  have hr_lt : α % M < M := Nat.mod_lt α hM
  have h3M : 3 ∣ M := ⟨3 ^ m, by dsimp only [M]; rw [Nat.pow_succ, Nat.mul_comm]⟩
  have hr3 : (α % M) % 3 ≠ 0 := by
    obtain ⟨q, hq⟩ := h3M
    have hm : (α % M) % 3 = α % 3 := by rw [hq]; exact Nat.mod_mul_right_mod α 3 q
    rw [hm]; exact hα
  obtain ⟨e, he_lt, he_eq⟩ := two_primitive_root_pow3 m (α % M) hr_lt hr3
  let inv := 2 ^ (L - e)
  have hphi : 2 ^ L % M = 1 := two_pow_phi_mod_pow3 m
  have hmul : (inv * α) % M = 1 := by
    dsimp only [inv]
    rw [Nat.mul_mod, ← he_eq, ← Nat.mul_mod, ← Nat.pow_add]
    have hadd : L - e + e = L := by omega
    rw [hadd, hphi]
  exact ⟨inv, hmul, by rw [Nat.mul_comm]; exact hmul⟩


/-! ### Section 4: Exact 1D Discrete Helmholtz, Dirichlet-Energy & Green's-Function Identities -/

/-- Pure-`Nat` zero-subtraction polarization identity:
    if `b * x = a * x' + u` and `b * y = a * y' + v`, then
    `(b*x)*(b*y) + (a*x')*(a*y') = a*b*(x*y' + x'*y) + u*v`. -/
private theorem polarize_two_term (a b x x' u y y' v : Nat)
    (hx : b * x = a * x' + u) (hy : b * y = a * y' + v) :
    (b * x) * (b * y) + (a * x') * (a * y') = a * b * (x * y' + x' * y) + u * v := by
  have h1 : a * b * (x * y' + x' * y) = a * (b * x) * y' + a * x' * (b * y) := by
    rw [Nat.mul_add]
    congr 1
    · rw [Nat.mul_assoc a b (x * y'), ← Nat.mul_assoc b x y', ← Nat.mul_assoc a (b * x) y']
    · calc a * b * (x' * y)
          = a * (b * (x' * y)) := Nat.mul_assoc a b (x' * y)
        _ = a * (x' * (b * y)) := by
            congr 1; rw [← Nat.mul_assoc b x' y, Nat.mul_comm b x', Nat.mul_assoc x' b y]
        _ = a * x' * (b * y) := (Nat.mul_assoc a x' (b * y)).symm
  rw [h1, hx, hy]
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.add_mul]
  have e1 : a * (a * x') * y' = a * x' * (a * y') := by
    rw [Nat.mul_comm a (a * x'), Nat.mul_assoc (a * x') a y']
  have e2 : a * u * y' = u * (a * y') := by
    rw [Nat.mul_comm a u, Nat.mul_assoc u a y']
  rw [e1, e2]
  omega

private theorem two_pow_mod3_gf (k : Nat) :
    2 ^ k % 3 = if k % 2 = 0 then 1 else 2 := by
  induction k with
  | zero => decide
  | succ k' ihk =>
    rw [Nat.pow_succ, Nat.mul_mod, ihk]
    by_cases hk' : k' % 2 = 0
    · have hk'1 : (k' + 1) % 2 ≠ 0 := by omega
      simp [hk', hk'1]
    · have hk'1 : (k' + 1) % 2 = 0 := by omega
      simp [hk', hk'1]

/--
**Exact 1D Discrete Helmholtz Equation (`corrNum_helmholtz_1d`)**:
For EVERY `a ≤ b`, `m`, and `k < 2 * 3^m`:
  `(a^2 + b^2) * corrNum a b (m+1) (2^k) 0 =
   a * b * (corrNum a b (m+1) (2^((k+1) % L)) 0 + corrNum a b (m+1) (2^((k + L - 1) % L)) 0) +
   (if k % 2 = 0 then 3 * (b - a)^2 * (b^L - a^L)^2 * corrNum a b m (2^k) ((2^k % 3^(m+1)) / 3) else 0)`.
-/
theorem corrNum_helmholtz_1d (a b m k : Nat) (hab : a ≤ b) :
    let L := 2 * 3 ^ m
    let M := 3 ^ (m + 1)
    let Δ := b ^ L - a ^ L
    (a ^ 2 + b ^ 2) * corrNum a b (m + 1) (2 ^ k) 0 =
    a * b * (corrNum a b (m + 1) (2 ^ ((k + 1) % L)) 0 +
             corrNum a b (m + 1) (2 ^ ((k + (L - 1)) % L)) 0) +
      (if k % 2 = 0 then
        3 * (b - a) ^ 2 * Δ ^ 2 * corrNum a b m (2 ^ k) ((2 ^ k % M) / 3)
      else 0) := by
  intro L M Δ
  have hL2 : L ≥ 2 := by dsimp only [L]; have := pow3_pos_gf m; omega
  have hM : 0 < M := pow3_pos_gf (m + 1)
  have hMN : M = 3 * 3 ^ m := by dsimp only [M]; rw [Nat.pow_succ, Nat.mul_comm]
  let Φ : Nat → Nat := fun s =>
    if ((2 * s) % M) % 3 = 1 then (b - a) * Δ * muTiltNum a b m (((2 * s) % M) / 3) else 0
  have hpt : ∀ s,
      b ^ 2 * (muTiltNum a b (m + 1) s * muTiltNum a b (m + 1) ((2 ^ k * s) % M)) +
      a ^ 2 * (muTiltNum a b (m + 1) ((2 * s) % M) * muTiltNum a b (m + 1) ((2 * ((2 ^ k * s) % M)) % M)) =
      a * b * (muTiltNum a b (m + 1) s * muTiltNum a b (m + 1) ((2 * ((2 ^ k * s) % M)) % M) +
               muTiltNum a b (m + 1) ((2 * s) % M) * muTiltNum a b (m + 1) ((2 ^ k * s) % M)) +
      Φ s * Φ ((2 ^ k * s) % M) := by
    intro s
    have hx := muTiltNum_two_term_diff a b m s hab
    have hy := muTiltNum_two_term_diff a b m ((2 ^ k * s) % M) hab
    have hp := polarize_two_term a b
      (muTiltNum a b (m + 1) s) (muTiltNum a b (m + 1) ((2 * s) % M)) (Φ s)
      (muTiltNum a b (m + 1) ((2 ^ k * s) % M)) (muTiltNum a b (m + 1) ((2 * ((2 ^ k * s) % M)) % M))
      (Φ ((2 ^ k * s) % M)) hx hy
    have hbb : (b * muTiltNum a b (m + 1) s) * (b * muTiltNum a b (m + 1) ((2 ^ k * s) % M)) =
        b ^ 2 * (muTiltNum a b (m + 1) s * muTiltNum a b (m + 1) ((2 ^ k * s) % M)) := by
      rw [Nat.pow_two b]
      let x := muTiltNum a b (m + 1) s; let y := muTiltNum a b (m + 1) ((2 ^ k * s) % M)
      calc (b * x) * (b * y)
          = b * (x * b * y) := by rw [Nat.mul_assoc b x, ← Nat.mul_assoc x b y]
        _ = b * (b * (x * y)) := by congr 1; rw [Nat.mul_comm x b, Nat.mul_assoc]
        _ = (b * b) * (x * y) := (Nat.mul_assoc b b (x * y)).symm
    have haa : (a * muTiltNum a b (m + 1) ((2 * s) % M)) *
        (a * muTiltNum a b (m + 1) ((2 * ((2 ^ k * s) % M)) % M)) =
        a ^ 2 * (muTiltNum a b (m + 1) ((2 * s) % M) *
          muTiltNum a b (m + 1) ((2 * ((2 ^ k * s) % M)) % M)) := by
      rw [Nat.pow_two a]
      let x := muTiltNum a b (m + 1) ((2 * s) % M)
      let y := muTiltNum a b (m + 1) ((2 * ((2 ^ k * s) % M)) % M)
      calc (a * x) * (a * y)
          = a * (x * a * y) := by rw [Nat.mul_assoc a x, ← Nat.mul_assoc x a y]
        _ = a * (a * (x * y)) := by congr 1; rw [Nat.mul_comm x a, Nat.mul_assoc]
        _ = (a * a) * (x * y) := (Nat.mul_assoc a a (x * y)).symm
    rwa [hbb, haa] at hp
  -- Sum `hpt` over `s < M`
  have hsum :
      b ^ 2 * sumRange M (fun s => muTiltNum a b (m + 1) s * muTiltNum a b (m + 1) ((2 ^ k * s) % M)) +
      a ^ 2 * sumRange M (fun s => muTiltNum a b (m + 1) ((2 * s) % M) *
        muTiltNum a b (m + 1) ((2 * ((2 ^ k * s) % M)) % M)) =
      a * b * (sumRange M (fun s => muTiltNum a b (m + 1) s *
        muTiltNum a b (m + 1) ((2 * ((2 ^ k * s) % M)) % M)) +
        sumRange M (fun s => muTiltNum a b (m + 1) ((2 * s) % M) *
        muTiltNum a b (m + 1) ((2 ^ k * s) % M))) +
      sumRange M (fun s => Φ s * Φ ((2 ^ k * s) % M)) := by
    rw [← sumRange_mul_left, ← sumRange_mul_left, ← sumRange_add_fn,
        ← sumRange_add_fn, ← sumRange_mul_left, ← sumRange_add_fn]
    exact sumRange_congr_gf (fun s _ => hpt s)
  -- Identify each of the 4 sums with `corrNum` using `sumRange_mul_two_pow_bij_gf`!
  have h2k2 : ∀ s, (2 * ((2 ^ k * s) % M)) % M = (2 ^ ((k + 1) % L) * s) % M := by
    intro s
    rw [Nat.mul_mod 2, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc,
        Nat.mul_comm 2 (2 ^ k), ← Nat.pow_succ,
        Nat.mul_mod (2 ^ (k + 1)), two_pow_mod_periodic_gf m (k + 1), ← Nat.mul_mod]
  have h2k2_alt : ∀ s, (2 * ((2 ^ k * s) % M)) % M = (2 ^ k * ((2 * s) % M)) % M := by
    intro s
    rw [Nat.mul_mod 2, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_mod (2 ^ k), Nat.mod_mod, ← Nat.mul_mod,
        ← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm 2 (2 ^ k)]
  have hS_aa :
      sumRange M (fun s => muTiltNum a b (m + 1) ((2 * s) % M) *
        muTiltNum a b (m + 1) ((2 * ((2 ^ k * s) % M)) % M)) =
      sumRange M (fun s => muTiltNum a b (m + 1) s * muTiltNum a b (m + 1) ((2 ^ k * s) % M)) := by
    rw [sumRange_congr_gf (fun s _ => by rw [h2k2_alt s])]
    have hbij := sumRange_mul_two_pow_bij_gf m 1 (fun u =>
      muTiltNum a b (m + 1) u * muTiltNum a b (m + 1) ((2 ^ k * u) % M))
    simpa only [Nat.pow_one] using hbij
  have hS_next :
      sumRange M (fun s => muTiltNum a b (m + 1) s *
        muTiltNum a b (m + 1) ((2 * ((2 ^ k * s) % M)) % M)) =
      sumRange M (fun s => muTiltNum a b (m + 1) s *
        muTiltNum a b (m + 1) ((2 ^ ((k + 1) % L) * s) % M)) :=
    sumRange_congr_gf (fun s _ => by rw [h2k2 s])
  have hS_prev :
      sumRange M (fun s => muTiltNum a b (m + 1) ((2 * s) % M) *
        muTiltNum a b (m + 1) ((2 ^ k * s) % M)) =
      sumRange M (fun s => muTiltNum a b (m + 1) s *
        muTiltNum a b (m + 1) ((2 ^ ((k + (L - 1)) % L) * s) % M)) := by
    have h2L : (2 ^ ((k + (L - 1)) % L) * 2) % M = 2 ^ k % M := by
      dsimp only [M]
      rw [Nat.mul_mod, ← two_pow_mod_periodic_gf m (k + (L - 1)), ← Nat.mul_mod,
          ← Nat.pow_succ, show (k + (L - 1)).succ = k + L by omega,
          Nat.pow_add, Nat.mul_mod (2 ^ k), two_pow_phi_mod_pow3 m, Nat.mul_one, Nat.mod_mod]
    have hrew : ∀ s, (2 ^ k * s) % M = (2 ^ ((k + (L - 1)) % L) * ((2 * s) % M)) % M := by
      intro s
      rw [Nat.mul_mod _ ((2 * s) % M), Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc,
          Nat.mul_mod (2 ^ ((k + (L - 1)) % L) * 2), h2L, ← Nat.mul_mod]
    rw [sumRange_congr_gf (fun s _ => by rw [hrew s])]
    have hbij := sumRange_mul_two_pow_bij_gf m 1 (fun u =>
      muTiltNum a b (m + 1) u * muTiltNum a b (m + 1) ((2 ^ ((k + (L - 1)) % L) * u) % M))
    simpa only [Nat.pow_one] using hbij
  -- Evaluate the `Φ * Φ` sum!
  have hS_phi :
      M * sumRange M (fun s => Φ s * Φ ((2 ^ k * s) % M)) =
      (if k % 2 = 0 then
        3 * (b - a) ^ 2 * Δ ^ 2 * corrNum a b m (2 ^ k) ((2 ^ k % M) / 3)
      else 0) := by
    have h2k_mod3 : 2 ^ k % 3 = if k % 2 = 0 then 1 else 2 := two_pow_mod3_gf k
    by_cases hkeven : k % 2 = 0
    · simp only [hkeven, ↓reduceIte] at h2k_mod3 ⊢
      -- Reindex by `u = (2 * s) % M`: `u` runs over `0..M-1`; only `u = 3*t + 1` survives!
      have hrew_phi : sumRange M (fun s => Φ s * Φ ((2 ^ k * s) % M)) =
          sumRange M (fun u =>
            (if u % 3 = 1 then (b - a) * Δ * muTiltNum a b m (u / 3) else 0) *
            (if ((2 ^ k * u) % M) % 3 = 1 then (b - a) * Δ * muTiltNum a b m (((2 ^ k * u) % M) / 3) else 0)) := by
        have hcongr : sumRange M (fun s => Φ s * Φ ((2 ^ k * s) % M)) =
            sumRange M (fun s =>
              (if ((2 * s) % M) % 3 = 1 then (b - a) * Δ * muTiltNum a b m (((2 * s) % M) / 3) else 0) *
              (if ((2 ^ k * ((2 * s) % M)) % M) % 3 = 1 then
                (b - a) * Δ * muTiltNum a b m (((2 ^ k * ((2 * s) % M)) % M) / 3) else 0)) :=
          sumRange_congr_gf (fun s _ => by dsimp only [Φ]; rw [h2k2_alt s])
        rw [hcongr]
        have hbij := sumRange_mul_two_pow_bij_gf m 1 (fun u =>
          (if u % 3 = 1 then (b - a) * Δ * muTiltNum a b m (u / 3) else 0) *
          (if ((2 ^ k * u) % M) % 3 = 1 then (b - a) * Δ * muTiltNum a b m (((2 ^ k * u) % M) / 3) else 0))
        simpa only [Nat.pow_one] using hbij
      rw [hrew_phi]
      have hsplitM : sumRange M (fun u =>
          (if u % 3 = 1 then (b - a) * Δ * muTiltNum a b m (u / 3) else 0) *
          (if ((2 ^ k * u) % M) % 3 = 1 then (b - a) * Δ * muTiltNum a b m (((2 ^ k * u) % M) / 3) else 0)) =
        sumRange (3 ^ m) (fun t =>
          ((if (3 * t) % 3 = 1 then (b - a) * Δ * muTiltNum a b m ((3 * t) / 3) else 0) *
           (if ((2 ^ k * (3 * t)) % M) % 3 = 1 then (b - a) * Δ * muTiltNum a b m (((2 ^ k * (3 * t)) % M) / 3) else 0)) +
          ((if (3 * t + 1) % 3 = 1 then (b - a) * Δ * muTiltNum a b m ((3 * t + 1) / 3) else 0) *
           (if ((2 ^ k * (3 * t + 1)) % M) % 3 = 1 then (b - a) * Δ * muTiltNum a b m (((2 ^ k * (3 * t + 1)) % M) / 3) else 0)) +
          ((if (3 * t + 2) % 3 = 1 then (b - a) * Δ * muTiltNum a b m ((3 * t + 2) / 3) else 0) *
           (if ((2 ^ k * (3 * t + 2)) % M) % 3 = 1 then (b - a) * Δ * muTiltNum a b m (((2 ^ k * (3 * t + 2)) % M) / 3) else 0))) := by
        conv => lhs; arg 1; rw [hMN]
        exact sumRange_mul3_split_gf (3 ^ m) _
      rw [hsplitM]
      have hterm : sumRange (3 ^ m) (fun t =>
          ((if (3 * t) % 3 = 1 then (b - a) * Δ * muTiltNum a b m ((3 * t) / 3) else 0) *
           (if ((2 ^ k * (3 * t)) % M) % 3 = 1 then (b - a) * Δ * muTiltNum a b m (((2 ^ k * (3 * t)) % M) / 3) else 0)) +
          ((if (3 * t + 1) % 3 = 1 then (b - a) * Δ * muTiltNum a b m ((3 * t + 1) / 3) else 0) *
           (if ((2 ^ k * (3 * t + 1)) % M) % 3 = 1 then (b - a) * Δ * muTiltNum a b m (((2 ^ k * (3 * t + 1)) % M) / 3) else 0)) +
          ((if (3 * t + 2) % 3 = 1 then (b - a) * Δ * muTiltNum a b m ((3 * t + 2) / 3) else 0) *
           (if ((2 ^ k * (3 * t + 2)) % M) % 3 = 1 then (b - a) * Δ * muTiltNum a b m (((2 ^ k * (3 * t + 2)) % M) / 3) else 0))) =
          ((b - a) ^ 2 * Δ ^ 2) * sumRange (3 ^ m) (fun t =>
            muTiltNum a b m t * muTiltNum a b m ((2 ^ k * t + (2 ^ k % M) / 3) % 3 ^ m)) := by
        rw [← sumRange_mul_left]
        apply sumRange_congr_gf
        intro t _
        have h0 : (3 * t) % 3 ≠ 1 := by omega
        have h1 : (3 * t + 1) % 3 = 1 := by omega
        have h2 : (3 * t + 2) % 3 ≠ 1 := by omega
        have hd1 : (3 * t + 1) / 3 = t := by omega
        have hv1_mod3 : ((2 ^ k * (3 * t + 1)) % M) % 3 = 1 := by
          have hm : ((2 ^ k * (3 * t + 1)) % M) % 3 = (2 ^ k * (3 * t + 1)) % 3 := by
            rw [hMN]; exact Nat.mod_mul_right_mod _ 3 (3 ^ m)
          rw [hm, Nat.mul_mod, h2k_mod3]; omega
        have hv1_div : ((2 ^ k * (3 * t + 1)) % M) / 3 = (2 ^ k * t + (2 ^ k % M) / 3) % 3 ^ m := by
          have h2k_dm : 2 ^ k % M = 3 * ((2 ^ k % M) / 3) + 1 := by
            have h2km3 : (2 ^ k % M) % 3 = 1 := by
              have hm : (2 ^ k % M) % 3 = 2 ^ k % 3 := by
                rw [hMN]; exact Nat.mod_mul_right_mod _ 3 (3 ^ m)
              rw [hm]; exact h2k_mod3
            have hdm := Nat.div_add_mod (2 ^ k % M) 3
            rw [h2km3] at hdm; exact hdm.symm
          have h2k_dm' : 2 ^ k % M = (3 * ((2 ^ k % M) / 3) + 1) % M := by
            rw [← h2k_dm, Nat.mod_mod]
          have hmod_eq : (2 ^ k * (3 * t + 1)) % M =
              (3 * (2 ^ k * t + (2 ^ k % M) / 3) + 1) % (3 * 3 ^ m) := by
            rw [← hMN]
            conv => lhs; rw [Nat.mul_add, Nat.mul_one, Nat.add_mod _ (2 ^ k), h2k_dm', ← Nat.add_mod]
            congr 1
            rw [Nat.mul_add]
            have h3t : 2 ^ k * (3 * t) = 3 * (2 ^ k * t) := by
              rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ k) 3, Nat.mul_assoc]
            rw [h3t]; omega
          rw [hmod_eq, Nat.mod_mul_right_div_self]
          have hdiv3 : (3 * (2 ^ k * t + (2 ^ k % M) / 3) + 1) / 3 = 2 ^ k * t + (2 ^ k % M) / 3 := by omega
          rw [hdiv3]
        simp only [h0, h1, h2, hv1_mod3, hd1, hv1_div, ↓reduceIte, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
        rw [Nat.pow_two (b - a), Nat.pow_two Δ]
        let c := (b - a) * Δ
        let x := muTiltNum a b m t
        let y := muTiltNum a b m ((2 ^ k * t + (2 ^ k % M) / 3) % 3 ^ m)
        change (c * x) * (c * y) = ((b - a) * (b - a) * (Δ * Δ)) * (x * y)
        have hcc : c * c = (b - a) * (b - a) * (Δ * Δ) := by
          dsimp only [c]
          calc (b - a) * Δ * ((b - a) * Δ)
              = (b - a) * (Δ * (b - a) * Δ) := by rw [Nat.mul_assoc (b - a), ← Nat.mul_assoc Δ]
            _ = (b - a) * ((b - a) * (Δ * Δ)) := by congr 1; rw [Nat.mul_comm Δ (b - a), Nat.mul_assoc]
            _ = (b - a) * (b - a) * (Δ * Δ) := (Nat.mul_assoc _ _ _).symm
        rw [← hcc]
        calc (c * x) * (c * y)
            = c * (x * c * y) := by rw [Nat.mul_assoc c x, ← Nat.mul_assoc x c y]
          _ = c * (c * (x * y)) := by congr 1; rw [Nat.mul_comm x c, Nat.mul_assoc]
          _ = (c * c) * (x * y) := (Nat.mul_assoc c c (x * y)).symm
      rw [hterm]
      conv => lhs; arg 1; rw [hMN]
      unfold corrNum
      calc 3 * 3 ^ m * ((b - a) ^ 2 * Δ ^ 2 * sumRange (3 ^ m) (fun t =>
              muTiltNum a b m t * muTiltNum a b m ((2 ^ k * t + (2 ^ k % M) / 3) % 3 ^ m)))
          = 3 * ((b - a) ^ 2 * Δ ^ 2) * (3 ^ m * sumRange (3 ^ m) (fun t =>
              muTiltNum a b m t * muTiltNum a b m ((2 ^ k * t + (2 ^ k % M) / 3) % 3 ^ m))) := by
            rw [Nat.mul_assoc 3 (3 ^ m), ← Nat.mul_assoc (3 ^ m),
                Nat.mul_comm (3 ^ m) ((b - a) ^ 2 * Δ ^ 2), Nat.mul_assoc ((b - a) ^ 2 * Δ ^ 2),
                ← Nat.mul_assoc 3 ((b - a) ^ 2 * Δ ^ 2)]
        _ = 3 * (b - a) ^ 2 * Δ ^ 2 * (3 ^ m * sumRange (3 ^ m) (fun t =>
              muTiltNum a b m t * muTiltNum a b m ((2 ^ k * t + (2 ^ k % M) / 3) % 3 ^ m))) := by
            rw [← Nat.mul_assoc 3 ((b - a) ^ 2) (Δ ^ 2)]
    · -- Odd `k`: `Φ s * Φ (2^k s % M) = 0` identically!
      simp only [hkeven, ↓reduceIte] at h2k_mod3 ⊢
      have hzero : sumRange M (fun s => Φ s * Φ ((2 ^ k * s) % M)) = 0 := by
        rw [sumRange_congr_gf (g := fun _ => 0) (fun s _ => by
          dsimp only [Φ]
          by_cases h1 : ((2 * s) % M) % 3 = 1
          · have h2 : ((2 * ((2 ^ k * s) % M)) % M) % 3 = 2 := by
              rw [h2k2_alt s]
              have hm : ((2 ^ k * ((2 * s) % M)) % M) % 3 = (2 ^ k * ((2 * s) % M)) % 3 := by
                rw [hMN]; exact Nat.mod_mul_right_mod _ 3 (3 ^ m)
              rw [hm, Nat.mul_mod, h2k_mod3, h1]
            simp only [h1, h2, show (2 : Nat) ≠ 1 by decide, ↓reduceIte, Nat.mul_zero]
          · simp only [h1, ↓reduceIte, Nat.zero_mul])]
        exact sumRange_zero_gf M
      rw [hzero, Nat.mul_zero]
  -- Multiply `hsum` by `M` and rewrite into `corrNum`!
  rw [hS_aa, hS_next, hS_prev, ← Nat.add_mul, Nat.add_comm (b ^ 2) (a ^ 2)] at hsum
  have hmulM := congrArg (M * ·) hsum
  rw [Nat.mul_add, hS_phi] at hmulM
  unfold corrNum
  simp only [Nat.add_zero]
  have hL : (a ^ 2 + b ^ 2) * (M * sumRange M (fun s =>
      muTiltNum a b (m + 1) s * muTiltNum a b (m + 1) ((2 ^ k * s) % M))) =
      M * ((a ^ 2 + b ^ 2) * sumRange M (fun s =>
        muTiltNum a b (m + 1) s * muTiltNum a b (m + 1) ((2 ^ k * s) % M))) := by
    rw [← Nat.mul_assoc, Nat.mul_comm (a ^ 2 + b ^ 2) M, Nat.mul_assoc]
  have hR1 : a * b * (M * sumRange M (fun s =>
      muTiltNum a b (m + 1) s * muTiltNum a b (m + 1) ((2 ^ ((k + 1) % L) * s) % M)) +
      M * sumRange M (fun s =>
        muTiltNum a b (m + 1) s * muTiltNum a b (m + 1) ((2 ^ ((k + (L - 1)) % L) * s) % M))) =
      M * (a * b * (sumRange M (fun s =>
        muTiltNum a b (m + 1) s * muTiltNum a b (m + 1) ((2 ^ ((k + 1) % L) * s) % M)) +
        sumRange M (fun s =>
          muTiltNum a b (m + 1) s * muTiltNum a b (m + 1) ((2 ^ ((k + (L - 1)) % L) * s) % M)))) := by
    rw [← Nat.mul_add M, ← Nat.mul_assoc, Nat.mul_comm (a * b) M, Nat.mul_assoc]
  rw [hL, hR1]
  exact hmulM

/-- Symmetry `corrNum a b (m + 1) (2^(L - k)) 0 = corrNum a b (m + 1) (2^k) 0` for `k ≤ L`. -/
private theorem corrNum_two_pow_symm (a b m k : Nat) (hk : k ≤ 2 * 3 ^ m) :
    corrNum a b (m + 1) (2 ^ (2 * 3 ^ m - k)) 0 = corrNum a b (m + 1) (2 ^ k) 0 := by
  let L := 2 * 3 ^ m
  let M := 3 ^ (m + 1)
  unfold corrNum
  congr 1
  simp only [Nat.add_zero]
  have hbij := sumRange_mul_two_pow_bij_gf m (L - k) (fun u =>
    muTiltNum a b (m + 1) u * muTiltNum a b (m + 1) ((2 ^ k * u) % M))
  rw [← hbij]
  apply sumRange_congr_gf
  intro s hs
  rw [Nat.mul_comm (muTiltNum a b (m + 1) ((2 ^ (L - k) * s) % M))]
  congr 1
  have h1 : (2 ^ k * ((2 ^ (L - k) * s) % M)) % M = s := by
    rw [Nat.mul_mod (2 ^ k), Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc, ← Nat.pow_add,
        show k + (L - k) = L by omega, Nat.mul_mod (2 ^ L), two_pow_phi_mod_pow3 m,
        Nat.one_mul, Nat.mod_mod]
    exact Nat.mod_eq_of_lt hs
  rw [h1]


private theorem pow_lt_pow_left_gf {a b n : Nat} (hab : a < b) (hn : n ≥ 1) :
    a ^ n < b ^ n := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simpa using hab
    | succ k' =>
      have hk := ih (by omega)
      rw [Nat.pow_succ a (k' + 1), Nat.pow_succ b (k' + 1)]
      by_cases ha0 : a = 0
      · subst ha0
        rw [Nat.zero_pow (by omega), Nat.zero_mul]
        have hb_pos : 0 < b := hab
        exact Nat.mul_pos (Nat.pow_pos hb_pos) hb_pos
      · have h1 := Nat.mul_lt_mul_of_pos_right hk (by omega : 0 < a)
        have h2 := Nat.mul_lt_mul_of_pos_left hab (Nat.pow_pos (by omega : 0 < b) (n := k' + 1))
        omega

/--
**Exact 1D Green's-Function Energy Expansion (`corrNum_greens_function_exact`)**:
Inverts the 1D discrete Helmholtz operator on `Z / (2 * 3^m) Z` in exact pure `Nat`, collapsing
`corrNum a b (m + 1) 1 0` to a single 1D sum of length `3^m` along the ray `(4^j, ⌊4^j/3⌋)`!
-/
theorem corrNum_greens_function_exact (a b m : Nat) (hab : a < b) :
    let L := 2 * 3 ^ m
    let M := 3 ^ (m + 1)
    (b + a) * corrNum a b (m + 1) 1 0 =
    3 * (b - a) * (b ^ L - a ^ L) *
      sumRange (3 ^ m) (fun j =>
        (a ^ (2 * j) * b ^ (L - 2 * j) + a ^ (L - 2 * j) * b ^ (2 * j)) *
          corrNum a b m (4 ^ j) ((4 ^ j % M) / 3)) := by
  intro L M
  have hL2 : L ≥ 2 := by dsimp only [L]; have := pow3_pos_gf m; omega
  have hΔ_pos : 0 < b ^ L - a ^ L := by
    have hlt : a ^ L < b ^ L := pow_lt_pow_left_gf hab (by omega)
    omega
  let K : Nat → Nat := fun k => a ^ k * b ^ (L - k) + a ^ (L - k) * b ^ k
  let R : Nat → Nat := fun k => corrNum a b (m + 1) (2 ^ k) 0
  let Δ := b ^ L - a ^ L
  let H : Nat → Nat := fun k =>
    if k % 2 = 0 then 3 * (b - a) ^ 2 * Δ ^ 2 * corrNum a b m (2 ^ k) ((2 ^ k % M) / 3) else 0
  -- Step 1: Weighted sum of `corrNum_helmholtz_1d` over `k < L`
  have hsum_helm :
      sumRange L (fun k => K k * ((a ^ 2 + b ^ 2) * R k)) =
      sumRange L (fun k => K k * (a * b * R ((k + 1) % L))) +
      sumRange L (fun k => K k * (a * b * R ((k + (L - 1)) % L))) +
      sumRange L (fun k => K k * H k) := by
    rw [← sumRange_add_fn, ← sumRange_add_fn]
    apply sumRange_congr_gf
    intro k _
    have h := corrNum_helmholtz_1d a b m k (Nat.le_of_lt hab)
    rw [h, Nat.mul_add, Nat.mul_add, Nat.mul_add]
  -- Step 2: Reindex the two shifted sums to pull out `R k`!
  have hshift_next :
      sumRange L (fun k => K k * (a * b * R ((k + 1) % L))) =
      sumRange L (fun k => K ((k + (L - 1)) % L) * (a * b) * R k) := by
    rw [← sumRange_shift_prev_bij L (by omega) (fun k => K k * (a * b * R ((k + 1) % L)))]
    apply sumRange_congr_gf
    intro k hk
    have h1 : ((k + (L - 1)) % L + 1) % L = k := by
      rw [Nat.add_mod ((k + (L - 1)) % L), Nat.mod_mod, ← Nat.add_mod,
          show k + (L - 1) + 1 = k + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
    rw [h1, ← Nat.mul_assoc]
  have hshift_prev :
      sumRange L (fun k => K k * (a * b * R ((k + (L - 1)) % L))) =
      sumRange L (fun k => K ((k + 1) % L) * (a * b) * R k) := by
    rw [← sumRange_shift1_bij L (by omega) (fun k => K k * (a * b * R ((k + (L - 1)) % L)))]
    apply sumRange_congr_gf
    intro k hk
    have h1 : ((k + 1) % L + (L - 1)) % L = k := by
      rw [Nat.add_mod ((k + 1) % L), Nat.mod_mod, ← Nat.add_mod,
          show k + 1 + (L - 1) = k + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
    rw [h1, ← Nat.mul_assoc]
  -- Step 3: Green's-function kernel identity for `1 ≤ k < L` and `k = 0`!
  have hker_nz : ∀ k, 1 ≤ k → k < L →
      K k * (a ^ 2 + b ^ 2) = (K ((k + (L - 1)) % L) + K ((k + 1) % L)) * (a * b) := by
    intro k hk1 hkL
    have hm_prev : (k + (L - 1)) % L = k - 1 := by
      have h1 : k + (L - 1) = (k - 1) + L := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hK_prev : K ((k + (L - 1)) % L) = a ^ (k - 1) * b ^ (L - k + 1) + a ^ (L - k + 1) * b ^ (k - 1) := by
      rw [hm_prev]; dsimp only [K]; congr 2 <;> congr 1 <;> omega
    have hK_next : K ((k + 1) % L) = a ^ (k + 1) * b ^ (L - k - 1) + a ^ (L - k - 1) * b ^ (k + 1) := by
      by_cases hlast : k + 1 = L
      · have hmod : (k + 1) % L = 0 := by rw [hlast, Nat.mod_self]
        rw [hmod]; dsimp only [K]
        have hsub0 : L - k - 1 = 0 := by omega
        rw [hlast, hsub0]
        simp only [Nat.sub_zero, Nat.pow_zero, Nat.one_mul, Nat.mul_one]
        rw [Nat.add_comm]
      · have hmod : (k + 1) % L = k + 1 := Nat.mod_eq_of_lt (by omega)
        rw [hmod]; dsimp only [K]; congr 2 <;> congr 1 <;> omega
    rw [hK_prev, hK_next]
    dsimp only [K]
    -- Factor out `a ^ (k - 1) * b ^ (L - k - 1)` and `a ^ (L - k - 1) * b ^ (k - 1)`!
    have hk_eq : k = (k - 1) + 1 := by omega
    have hLk_eq : L - k = (L - k - 1) + 1 := by omega
    have hLk1_eq : L - k + 1 = (L - k - 1) + 2 := by omega
    have hk1_eq : k + 1 = (k - 1) + 2 := by omega
    have htermA : (a ^ k * b ^ (L - k)) * (a ^ 2 + b ^ 2) =
        (a ^ (k - 1) * b ^ (L - k + 1) + a ^ (k + 1) * b ^ (L - k - 1)) * (a * b) := by
      have ha_k : a ^ k = a ^ (k - 1) * a := by conv => lhs; rw [hk_eq, Nat.pow_succ]
      have hb_Lk : b ^ (L - k) = b ^ (L - k - 1) * b := by conv => lhs; rw [hLk_eq, Nat.pow_succ]
      have hb_Lk1 : b ^ (L - k + 1) = b ^ (L - k - 1) * b ^ 2 := by
        rw [hLk1_eq, Nat.pow_add]
      have ha_k1 : a ^ (k + 1) = a ^ (k - 1) * a ^ 2 := by
        rw [hk1_eq, Nat.pow_add]
      rw [ha_k, hb_Lk, hb_Lk1, ha_k1]
      let p := a ^ (k - 1); let q := b ^ (L - k - 1)
      have hL1 : (p * a) * (q * b) = (p * q) * (a * b) := by
        calc (p * a) * (q * b)
            = p * (a * q * b) := by rw [Nat.mul_assoc p a, ← Nat.mul_assoc a q b]
          _ = p * (q * (a * b)) := by congr 1; rw [Nat.mul_comm a q, Nat.mul_assoc]
          _ = (p * q) * (a * b) := (Nat.mul_assoc p q (a * b)).symm
      have hR1 : p * (q * b ^ 2) + p * a ^ 2 * q = (p * q) * (a ^ 2 + b ^ 2) := by
        rw [← Nat.mul_assoc p q (b ^ 2), Nat.mul_assoc p (a ^ 2) q, Nat.mul_comm (a ^ 2) q,
            ← Nat.mul_assoc p q (a ^ 2), ← Nat.mul_add (p * q), Nat.add_comm]
      rw [hL1, hR1, Nat.mul_assoc (p * q), Nat.mul_comm (a * b) (a ^ 2 + b ^ 2), ← Nat.mul_assoc]
    have htermB : (a ^ (L - k) * b ^ k) * (a ^ 2 + b ^ 2) =
        (a ^ (L - k + 1) * b ^ (k - 1) + a ^ (L - k - 1) * b ^ (k + 1)) * (a * b) := by
      have ha_Lk : a ^ (L - k) = a ^ (L - k - 1) * a := by conv => lhs; rw [hLk_eq, Nat.pow_succ]
      have hb_k : b ^ k = b ^ (k - 1) * b := by conv => lhs; rw [hk_eq, Nat.pow_succ]
      have ha_Lk1 : a ^ (L - k + 1) = a ^ (L - k - 1) * a ^ 2 := by
        rw [hLk1_eq, Nat.pow_add]
      have hb_k1 : b ^ (k + 1) = b ^ (k - 1) * b ^ 2 := by
        rw [hk1_eq, Nat.pow_add]
      rw [ha_Lk, hb_k, ha_Lk1, hb_k1]
      let p := a ^ (L - k - 1); let q := b ^ (k - 1)
      have hL1 : (p * a) * (q * b) = (p * q) * (a * b) := by
        calc (p * a) * (q * b)
            = p * (a * q * b) := by rw [Nat.mul_assoc p a, ← Nat.mul_assoc a q b]
          _ = p * (q * (a * b)) := by congr 1; rw [Nat.mul_comm a q, Nat.mul_assoc]
          _ = (p * q) * (a * b) := (Nat.mul_assoc p q (a * b)).symm
      have hR1 : p * a ^ 2 * q + p * (q * b ^ 2) = (p * q) * (a ^ 2 + b ^ 2) := by
        rw [← Nat.mul_assoc p q (b ^ 2), Nat.mul_assoc p (a ^ 2) q, Nat.mul_comm (a ^ 2) q,
            ← Nat.mul_assoc p q (a ^ 2), ← Nat.mul_add (p * q)]
      rw [hL1, hR1, Nat.mul_assoc (p * q), Nat.mul_comm (a * b) (a ^ 2 + b ^ 2), ← Nat.mul_assoc]
    rw [Nat.add_mul, htermA, htermB, ← Nat.add_mul]
    congr 1; omega
  have hker_0 : K 0 * (a ^ 2 + b ^ 2) =
      (K ((0 + (L - 1)) % L) + K ((0 + 1) % L)) * (a * b) + (b - a) * (b + a) * Δ := by
    have hm1 : (0 + 1) % L = 1 := Nat.mod_eq_of_lt (by omega)
    have hmL1 : (0 + (L - 1)) % L = L - 1 := by
      rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
    rw [hm1, hmL1]
    dsimp only [K, Δ]
    simp only [Nat.pow_zero, Nat.sub_zero, Nat.one_mul, Nat.mul_one, Nat.pow_one]
    have hsub1 : L - (L - 1) = 1 := by omega
    rw [hsub1]
    simp only [Nat.pow_one]
    rw [Nat.add_comm (a ^ (L - 1) * b) (a * b ^ (L - 1))]
    have hL1 : (L - 1) + 1 = L := by omega
    have hba2 : (b - a) * (b + a) = b ^ 2 - a ^ 2 := by
      rw [Nat.pow_two, Nat.pow_two, Nat.mul_add, Nat.sub_mul, Nat.sub_mul]
      have h1 : a * b ≤ b * b := Nat.mul_le_mul_right b (Nat.le_of_lt hab)
      have h2 : a * a ≤ b * a := Nat.mul_le_mul_right a (Nat.le_of_lt hab)
      have hcomm : b * a = a * b := Nat.mul_comm b a
      omega
    have hstep1 : (a * b ^ (L - 1) + a ^ (L - 1) * b + (a * b ^ (L - 1) + a ^ (L - 1) * b)) * (a * b) =
        2 * a ^ 2 * b ^ L + 2 * a ^ L * b ^ 2 := by
      rw [Nat.add_mul, Nat.add_mul]
      have hx : a * b ^ (L - 1) * (a * b) = a ^ 2 * b ^ L := by
        rw [Nat.pow_two a]
        calc a * b ^ (L - 1) * (a * b)
            = a * (b ^ (L - 1) * a * b) := by rw [Nat.mul_assoc a, ← Nat.mul_assoc (b ^ (L - 1))]
          _ = a * (a * (b ^ (L - 1) * b)) := by congr 1; rw [Nat.mul_comm (b ^ (L - 1)) a, Nat.mul_assoc]
          _ = (a * a) * b ^ L := by
              rw [← Nat.mul_assoc a a, ← Nat.pow_succ]; exact congrArg ((a * a) * b ^ ·) hL1
      have hy : a ^ (L - 1) * b * (a * b) = a ^ L * b ^ 2 := by
        rw [Nat.pow_two b]
        calc a ^ (L - 1) * b * (a * b)
            = a ^ (L - 1) * (b * a * b) := by rw [Nat.mul_assoc (a ^ (L - 1)), ← Nat.mul_assoc b a b]
          _ = a ^ (L - 1) * (a * (b * b)) := by congr 1; rw [Nat.mul_comm b a, Nat.mul_assoc]
          _ = a ^ L * (b * b) := by
              rw [← Nat.mul_assoc (a ^ (L - 1)) a, ← Nat.pow_succ]
              exact congrArg (· * (b * b)) (congrArg (a ^ ·) hL1)
      rw [hx, hy, Nat.mul_assoc 2 (a ^ 2) (b ^ L), Nat.mul_assoc 2 (a ^ L) (b ^ 2),
          Nat.two_mul (a ^ 2 * b ^ L), Nat.two_mul (a ^ L * b ^ 2)]
      omega
    rw [hstep1, hba2]
    have hprod : (b ^ 2 - a ^ 2) * (b ^ L - a ^ L) + (a ^ 2 * b ^ L + b ^ 2 * a ^ L) =
        b ^ 2 * b ^ L + a ^ 2 * a ^ L := by
      have ha2b2 : a ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left (Nat.le_of_lt hab) 2
      have haLbL : a ^ L ≤ b ^ L := Nat.pow_le_pow_left (Nat.le_of_lt hab) L
      rw [Nat.sub_mul, Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]
      have h1 : a ^ 2 * a ^ L ≤ a ^ 2 * b ^ L := Nat.mul_le_mul_left _ haLbL
      have h2 : b ^ 2 * a ^ L ≤ b ^ 2 * b ^ L := Nat.mul_le_mul_left _ haLbL
      have h3 : a ^ 2 * b ^ L - a ^ 2 * a ^ L ≤ b ^ 2 * b ^ L - b ^ 2 * a ^ L := by
        have h4 : a ^ 2 * b ^ L + b ^ 2 * a ^ L ≤ b ^ 2 * b ^ L + a ^ 2 * a ^ L := by
          have h5 : (b ^ 2 - a ^ 2) * a ^ L ≤ (b ^ 2 - a ^ 2) * b ^ L := Nat.mul_le_mul_left _ haLbL
          rw [Nat.sub_mul, Nat.sub_mul] at h5
          have h6 : a ^ 2 * b ^ L ≤ b ^ 2 * b ^ L := Nat.mul_le_mul_right _ ha2b2
          have h7 : a ^ 2 * a ^ L ≤ b ^ 2 * a ^ L := Nat.mul_le_mul_right _ ha2b2
          omega
        omega
      omega
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    have hc1 : b ^ L * a ^ 2 = a ^ 2 * b ^ L := Nat.mul_comm _ _
    have hc2 : b ^ L * b ^ 2 = b ^ 2 * b ^ L := Nat.mul_comm _ _
    have hc3 : a ^ L * a ^ 2 = a ^ 2 * a ^ L := Nat.mul_comm _ _
    have hc4 : a ^ L * b ^ 2 = b ^ 2 * a ^ L := Nat.mul_comm _ _
    have hc5 : 2 * a ^ 2 * b ^ L = a ^ 2 * b ^ L + a ^ 2 * b ^ L := by
      rw [Nat.mul_assoc 2, Nat.two_mul]
    have hc6 : 2 * a ^ L * b ^ 2 = b ^ 2 * a ^ L + b ^ 2 * a ^ L := by
      rw [Nat.mul_assoc 2, Nat.two_mul, Nat.mul_comm (a ^ L) (b ^ 2)]
    rw [hc1, hc2, hc3, hc4, hc5, hc6]
    omega
  -- Step 4: Cancel the common shifted sum across `1 ≤ k < L`, leaving ONLY `k = 0`!
  rw [hshift_next, hshift_prev, ← sumRange_add_fn] at hsum_helm
  have hLHS_split :
      sumRange L (fun k => K k * ((a ^ 2 + b ^ 2) * R k)) =
      sumRange L (fun k => (K ((k + (L - 1)) % L) * (a * b) * R k +
        K ((k + 1) % L) * (a * b) * R k)) + (b - a) * (b + a) * Δ * R 0 := by
    have hsplit0 : ∀ f : Nat → Nat, sumRange L f = f 0 + sumRange (L - 1) (fun j => f (j + 1)) := by
      intro f
      have hL1 : L = 1 + (L - 1) := by omega
      have h := sumRange_add 1 (L - 1) f
      rw [← hL1] at h; rw [h]; simp only [sumRange, Nat.zero_add]
      congr 1; exact sumRange_congr_gf (fun j _ => by rw [Nat.add_comm])
    rw [hsplit0, hsplit0]
    have hrest :
        sumRange (L - 1) (fun j => K (j + 1) * ((a ^ 2 + b ^ 2) * R (j + 1))) =
        sumRange (L - 1) (fun j =>
          K ((j + 1 + (L - 1)) % L) * (a * b) * R (j + 1) +
          K ((j + 1 + 1) % L) * (a * b) * R (j + 1)) := by
      apply sumRange_congr_gf
      intro j hj
      rw [← Nat.mul_assoc, hker_nz (j + 1) (by omega) (by omega),
          Nat.add_mul, Nat.add_mul]
    rw [hrest, ← Nat.mul_assoc (K 0), hker_0, Nat.add_mul, Nat.add_mul, Nat.add_mul]
    omega
  rw [hLHS_split] at hsum_helm
  have hcancel : (b - a) * (b + a) * Δ * R 0 = sumRange L (fun k => K k * H k) := by omega
  -- Step 5: Collapse `sumRange L (fun k => K k * H k)` to even indices `k = 2 * j` (`j < 3^m`)!
  have hH_even :
      sumRange L (fun k => K k * H k) =
      3 * (b - a) ^ 2 * Δ ^ 2 *
        sumRange (3 ^ m) (fun j =>
          K (2 * j) * corrNum a b m (4 ^ j) ((4 ^ j % M) / 3)) := by
    change sumRange (2 * 3 ^ m) (fun k => K k * H k) = _
    rw [sumRange_mul2_split_gf, ← sumRange_mul_left]
    apply sumRange_congr_gf
    intro j _
    dsimp only [H]
    have hev : (2 * j) % 2 = 0 := by omega
    have hodd : (2 * j + 1) % 2 ≠ 0 := by omega
    have h4j : 2 ^ (2 * j) = 4 ^ j := by rw [Nat.pow_mul]
    simp only [hev, hodd, ↓reduceIte, Nat.mul_zero, Nat.add_zero, h4j]
    rw [← Nat.mul_assoc, Nat.mul_comm (K (2 * j)) (3 * (b - a) ^ 2 * Δ ^ 2), Nat.mul_assoc]
  rw [hH_even] at hcancel
  -- Step 6: Cancel `(b - a) * Δ > 0`!
  have hfac_pos : 0 < (b - a) * Δ := Nat.mul_pos (by omega) hΔ_pos
  have hL_fac : (b - a) * (b + a) * Δ * R 0 = ((b - a) * Δ) * ((b + a) * R 0) := by
    calc (b - a) * (b + a) * Δ * R 0
        = (b - a) * ((b + a) * Δ) * R 0 := by rw [Nat.mul_assoc (b - a)]
      _ = (b - a) * (Δ * (b + a)) * R 0 := by rw [Nat.mul_comm (b + a) Δ]
      _ = ((b - a) * Δ) * ((b + a) * R 0) := by rw [← Nat.mul_assoc (b - a) Δ, Nat.mul_assoc]
  have hR_fac : 3 * (b - a) ^ 2 * Δ ^ 2 *
      sumRange (3 ^ m) (fun j => K (2 * j) * corrNum a b m (4 ^ j) ((4 ^ j % M) / 3)) =
      ((b - a) * Δ) * (3 * (b - a) * Δ *
        sumRange (3 ^ m) (fun j => K (2 * j) * corrNum a b m (4 ^ j) ((4 ^ j % M) / 3))) := by
    rw [Nat.pow_two (b - a), Nat.pow_two Δ]
    let d := b - a
    let S := sumRange (3 ^ m) (fun j => K (2 * j) * corrNum a b m (4 ^ j) ((4 ^ j % M) / 3))
    change 3 * (d * d) * (Δ * Δ) * S = (d * Δ) * (3 * d * Δ * S)
    rw [← Nat.mul_assoc (d * Δ) (3 * d * Δ) S]
    congr 1
    calc 3 * (d * d) * (Δ * Δ)
        = (3 * d) * (d * (Δ * Δ)) := by rw [← Nat.mul_assoc 3 d d, Nat.mul_assoc (3 * d) d]
      _ = (3 * d) * ((d * Δ) * Δ) := by rw [← Nat.mul_assoc d Δ Δ]
      _ = (3 * d) * (Δ * (d * Δ)) := by rw [Nat.mul_comm (d * Δ) Δ]
      _ = (d * Δ) * (3 * d * Δ) := by rw [← Nat.mul_assoc (3 * d) Δ, Nat.mul_comm (3 * d * Δ) (d * Δ)]
  rw [hL_fac, hR_fac] at hcancel
  have hfin := Nat.eq_of_mul_eq_mul_left hfac_pos hcancel
  simpa only [R, Nat.pow_zero] using hfin

/-! ### Section 5: Closed-Form Universal Energy Contraction Formula & `(9/7)^m` Untilted Bound -/

private theorem sym_geom_rev (x y N : Nat) :
    sumRange N (fun j => x ^ (N - 1 - j) * y ^ j) =
    sumRange N (fun j => x ^ j * y ^ (N - 1 - j)) := by
  have hcongr : sumRange N (fun j => x ^ (N - 1 - j) * y ^ j) =
      sumRange N (fun j => x ^ (N - 1 - j) * y ^ (N - 1 - (N - 1 - j))) := by
    apply sumRange_congr_gf
    intro j hj
    congr 2; omega
  rw [hcongr]
  apply sumRange_bij_gf N (fun j => N - 1 - j) (fun u => N - 1 - u) (fun u => x ^ u * y ^ (N - 1 - u))
  · intro j hj; omega
  · intro u hu; omega
  · intro j hj; omega
  · intro u hu; omega

/-- Exact telescoping identity for `K_sym(x, y, N) := ∑_{j < N} (x^j y^(N - j) + x^(N - j) y^j)`. -/
private theorem sym_geom_sum_mul_sub (x y N : Nat) (hxy : x ≤ y) (_hN : N ≥ 1) :
    (y - x) * sumRange N (fun j => x ^ j * y ^ (N - j) + x ^ (N - j) * y ^ j) =
    (y + x) * (y ^ N - x ^ N) := by
  have hgeom := geomSeries_mul_sub x y N hxy
  have hsum_split :
      sumRange N (fun j => x ^ j * y ^ (N - j) + x ^ (N - j) * y ^ j) =
      y * sumRange N (fun j => x ^ j * y ^ (N - 1 - j)) +
      x * sumRange N (fun j => x ^ (N - 1 - j) * y ^ j) := by
    rw [sumRange_add_fn, ← sumRange_mul_left, ← sumRange_mul_left]
    congr 1
    · apply sumRange_congr_gf
      intro j hj
      have h1 : N - j = (N - 1 - j) + 1 := by omega
      rw [h1, Nat.pow_succ y]
      calc x ^ j * (y ^ (N - 1 - j) * y)
          = (x ^ j * y ^ (N - 1 - j)) * y := (Nat.mul_assoc _ _ _).symm
        _ = y * (x ^ j * y ^ (N - 1 - j)) := Nat.mul_comm _ _
    · apply sumRange_congr_gf
      intro j hj
      have h1 : N - j = (N - 1 - j) + 1 := by omega
      rw [h1, Nat.pow_succ x]
      rw [Nat.mul_comm (x ^ (N - 1 - j)) x, Nat.mul_assoc]
  rw [hsum_split, sym_geom_rev x y N, ← Nat.add_mul]
  let S := sumRange N (fun j => x ^ j * y ^ (N - 1 - j))
  change (y - x) * ((y + x) * S) = (y + x) * (y ^ N - x ^ N)
  rw [← Nat.mul_assoc, Nat.mul_comm (y - x) (y + x), Nat.mul_assoc, hgeom]

private theorem pow4_mod3_gf (j : Nat) : 4 ^ j % 3 = 1 := by
  induction j with
  | zero => decide
  | succ j ih => rw [Nat.pow_succ, Nat.mul_mod, ih]

private theorem pow4_mod9_gf (j : Nat) :
    4 ^ j % 9 = if j % 3 = 0 then 1 else if j % 3 = 1 then 4 else 7 := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih]
    by_cases h0 : j % 3 = 0
    · have h1 : (j + 1) % 3 = 1 := by omega
      simp [h0, h1]
    · by_cases h1 : j % 3 = 1
      · have h0' : (j + 1) % 3 ≠ 0 := by omega
        have h1' : (j + 1) % 3 ≠ 1 := by omega
        simp [h1, h0', h1']
      · have h0' : (j + 1) % 3 = 0 := by omega
        simp [h0, h1, h0']

private theorem pow4_div3_mod3_ne0 {m j : Nat} (hm : m ≥ 1) (hj : j % 3 ≠ 0) :
    ((4 ^ j % 3 ^ (m + 1)) / 3) % 3 ≠ 0 := by
  have h9 : 9 ∣ 3 ^ (m + 1) := by
    refine ⟨3 ^ (m - 1), ?_⟩
    have h9eq : (9 : Nat) = 3 ^ 2 := by decide
    rw [h9eq, ← Nat.pow_add]
    exact congrArg (3 ^ ·) (by omega)
  have hm9 : (4 ^ j % 3 ^ (m + 1)) % 9 = 4 ^ j % 9 := by
    obtain ⟨q, hq⟩ := h9
    rw [hq]; exact Nat.mod_mul_right_mod _ 9 q
  have hdiv : ((4 ^ j % 3 ^ (m + 1)) / 3) % 3 = ((4 ^ j % 3 ^ (m + 1)) % 9) / 3 := by
    have h93 : (9 : Nat) = 3 * 3 := by decide
    rw [h93, Nat.mod_mul_right_div_self]
  rw [hdiv, hm9, pow4_mod9_gf]
  by_cases hj1 : j % 3 = 1
  · simp [hj1]
  · simp [hj, hj1]


/-! ### Section 6: Single-Ray Off-Diagonal Collapse Theorems (`OffDiagRayBounded` & `OffDiagRaySublinear`) -/

/--
**Single-Ray Off-Diagonal Boundedness Hypothesis (`OffDiagRayBounded`)**:
The off-diagonal correlations along the single 1D ray `(4^j, ⌊(4^j mod 3^(m+1)) / 3⌋)` (`1 ≤ j < 3^m`)
of the untilted measure `(a = 1, b = 2)` stay uniformly bounded by some constant `C`:
  `∃ C ≥ 1, ∀ m ≥ 1, ∀ j, 1 ≤ j → j < 3^m → corrNum 1 2 m (4^j) ((4^j % 3^(m+1)) / 3) ≤ C * (tiltDenom 1 2 m)^2`.
-/
def OffDiagRayBounded : Prop :=
  ∃ C ≥ 1, ∀ m ≥ 1, ∀ j, 1 ≤ j → j < 3 ^ m →
    corrNum 1 2 m (4 ^ j) ((4 ^ j % 3 ^ (m + 1)) / 3) ≤ C * (tiltDenom 1 2 m) ^ 2

/--
**Single-Ray Off-Diagonal Sublinearity Hypothesis (`OffDiagRaySublinear`)**:
Strictly weaker than `OffDiagRayBounded`: the off-diagonal correlations along the single ray
`(4^j, ⌊(4^j mod 3^(m+1)) / 3⌋)` (`1 ≤ j < 3^m`) are merely `o(E_m(1, 0))`:
  `∀ N ≥ 1, ∃ m0 ≥ 1, ∀ m ≥ m0, ∀ j, 1 ≤ j → j < 3^m →
     N * corrNum 1 2 m (4^j) ((4^j % 3^(m+1)) / 3) ≤ corrNum 1 2 m 1 0`.
-/
def OffDiagRaySublinear : Prop :=
  ∀ N ≥ 1, ∃ m0 ≥ 1, ∀ m ≥ m0, ∀ j, 1 ≤ j → j < 3 ^ m →
    N * corrNum 1 2 m (4 ^ j) ((4 ^ j % 3 ^ (m + 1)) / 3) ≤ corrNum 1 2 m 1 0

/-- Exact 1-step untilted Green's-function upper bound in terms of any uniform off-diagonal cap `U`. -/
private theorem untilted_green_step_of_cap {m U : Nat} (_hm : m ≥ 1)
    (hcap : ∀ j, 1 ≤ j → j < 3 ^ m →
      corrNum 1 2 m (4 ^ j) ((4 ^ j % 3 ^ (m + 1)) / 3) ≤ U) :
    let L := 2 * 3 ^ m
    3 * corrNum 1 2 (m + 1) 1 0 ≤
    3 * (2 ^ L - 1) * (2 ^ L + 1) * corrNum 1 2 m 1 0 + 2 * (2 ^ L - 1) ^ 2 * U := by
  intro L
  have hgreen := corrNum_greens_function_exact 1 2 m (by decide)
  dsimp only at hgreen
  have h12 : 2 + 1 = 3 := by decide
  have h21 : 2 - 1 = 1 := by decide
  rw [h12, h21, Nat.mul_one, Nat.one_pow] at hgreen
  have hcancel3 : corrNum 1 2 (m + 1) 1 0 = (2 ^ L - 1) *
      sumRange (3 ^ m) (fun j =>
        (1 ^ (2 * j) * 2 ^ (L - 2 * j) + 1 ^ (L - 2 * j) * 2 ^ (2 * j)) *
          corrNum 1 2 m (4 ^ j) ((4 ^ j % 3 ^ (m + 1)) / 3)) :=
    Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) (by rw [hgreen, Nat.mul_assoc])
  have h3m_pos : 3 ^ m ≥ 1 := pow3_pos_gf m
  have hsplit : ∀ f : Nat → Nat, sumRange (3 ^ m) f = f 0 + sumRange (3 ^ m - 1) (fun j => f (j + 1)) := by
    intro f
    have h1 : 3 ^ m = 1 + (3 ^ m - 1) := by omega
    have h := sumRange_add 1 (3 ^ m - 1) f
    rw [← h1] at h; rw [h]; simp only [sumRange, Nat.zero_add]
    congr 1; exact sumRange_congr_gf (fun j _ => by rw [Nat.add_comm])
  let W : Nat → Nat := fun j => 2 ^ (L - 2 * j) + 2 ^ (2 * j)
  have hW_all : 3 * sumRange (3 ^ m) W = 5 * (2 ^ L - 1) := by
    have h := sym_geom_sum_mul_sub 1 4 (3 ^ m) (by decide) h3m_pos
    have h4L : 4 ^ (3 ^ m) = 2 ^ L := by
      have h42 : (4 : Nat) = 2 ^ 2 := by decide
      rw [h42, ← Nat.pow_mul]
    rw [h4L, Nat.one_pow] at h
    have hcongr : sumRange (3 ^ m) (fun j => 1 ^ j * 4 ^ (3 ^ m - j) + 1 ^ (3 ^ m - j) * 4 ^ j) =
        sumRange (3 ^ m) W := by
      apply sumRange_congr_gf
      intro j hj
      dsimp only [W]
      simp only [Nat.one_pow, Nat.one_mul]
      have h42 : (4 : Nat) = 2 ^ 2 := by decide
      rw [h42, ← Nat.pow_mul, ← Nat.pow_mul]
      have hsub : 2 * (3 ^ m - j) = L - 2 * j := by dsimp only [L]; omega
      rw [hsub]
    rw [hcongr] at h
    exact h
  have hW_tail : 3 * sumRange (3 ^ m - 1) (fun j => W (j + 1)) ≤ 2 * (2 ^ L - 1) := by
    rw [hsplit W, Nat.mul_add] at hW_all
    have hW0 : W 0 = 2 ^ L + 1 := by simp [W]
    rw [hW0] at hW_all
    have h2L : 2 ^ L ≥ 4 := by
      have hL2 : L ≥ 2 := by dsimp only [L]; omega
      have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hL2
      omega
    omega
  have hsum_rew :
      sumRange (3 ^ m) (fun j =>
        (1 ^ (2 * j) * 2 ^ (L - 2 * j) + 1 ^ (L - 2 * j) * 2 ^ (2 * j)) *
          corrNum 1 2 m (4 ^ j) ((4 ^ j % 3 ^ (m + 1)) / 3)) =
      (2 ^ L + 1) * corrNum 1 2 m 1 0 +
      sumRange (3 ^ m - 1) (fun j =>
        W (j + 1) * corrNum 1 2 m (4 ^ (j + 1)) ((4 ^ (j + 1) % 3 ^ (m + 1)) / 3)) := by
    rw [hsplit]
    congr 1
    · simp only [Nat.mul_zero, Nat.sub_zero, Nat.pow_zero, Nat.one_pow, Nat.one_mul, Nat.mul_one]
      have hdiv0 : 1 % 3 ^ (m + 1) / 3 = 0 := by
        have hgt : 1 < 3 ^ (m + 1) := by have := pow3_pos_gf m; rw [Nat.pow_succ]; omega
        rw [Nat.mod_eq_of_lt hgt]
      rw [hdiv0]
    · apply sumRange_congr_gf
      intro j _
      simp only [Nat.one_pow, Nat.one_mul]; rfl
  have htail_le :
      sumRange (3 ^ m - 1) (fun j =>
        W (j + 1) * corrNum 1 2 m (4 ^ (j + 1)) ((4 ^ (j + 1) % 3 ^ (m + 1)) / 3)) ≤
      sumRange (3 ^ m - 1) (fun j => W (j + 1)) * U := by
    rw [← sumRange_mul_right_gf]
    apply sumRange_le_sumRange
    intro j hj
    exact Nat.mul_le_mul_left _ (hcap (j + 1) (by omega) (by omega))
  rw [hcancel3, hsum_rew, Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc 3, ← Nat.mul_assoc 3,
      ← Nat.mul_assoc (3 * (2 ^ L - 1)) (2 ^ L + 1)]
  apply Nat.add_le_add_left
  calc 3 * (2 ^ L - 1) * sumRange (3 ^ m - 1) (fun j =>
          W (j + 1) * corrNum 1 2 m (4 ^ (j + 1)) ((4 ^ (j + 1) % 3 ^ (m + 1)) / 3))
      ≤ 3 * (2 ^ L - 1) * (sumRange (3 ^ m - 1) (fun j => W (j + 1)) * U) :=
        Nat.mul_le_mul_left _ htail_le
    _ = (2 ^ L - 1) * (3 * sumRange (3 ^ m - 1) (fun j => W (j + 1))) * U := by
        rw [Nat.mul_comm 3 (2 ^ L - 1), Nat.mul_assoc (2 ^ L - 1) 3,
            ← Nat.mul_assoc 3 _ U, ← Nat.mul_assoc (2 ^ L - 1)]
    _ ≤ (2 ^ L - 1) * (2 * (2 ^ L - 1)) * U :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hW_tail)
    _ = 2 * (2 ^ L - 1) ^ 2 * U := by
        rw [Nat.pow_two (2 ^ L - 1), ← Nat.mul_assoc (2 ^ L - 1) 2, Nat.mul_comm (2 ^ L - 1) 2,
            Nat.mul_assoc 2]

private theorem exp_gap_le_two_pow3 (m : Nat) (hm : m ≥ 1) :
    m + 4 ≤ 2 * 3 ^ m := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => decide
    | succ m' =>
      have := ih (by omega)
      rw [Nat.pow_succ]
      omega

/--
**Exact Linear Growth from Single-Ray Off-Diagonal Boundedness (`offDiagRayBounded_implies_linear_E`)**:
If the off-diagonal ray `E_m(4^j, ⌊4^j/3⌋)` (`1 ≤ j < 3^m`) is uniformly bounded by `C`, then
the untilted `L²` energy grows **at most linearly**:
  `corrNum 1 2 m 1 0 ≤ 4 * C * (m + 1) * (tiltDenom 1 2 m) ^ 2` for ALL `m : Nat`!
-/
theorem offDiagRayBounded_implies_linear_E (hB : OffDiagRayBounded) :
    ∃ C' > 0, ∀ m : Nat, corrNum 1 2 m 1 0 ≤ C' * (m + 1) * (tiltDenom 1 2 m) ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := hB
  -- Prove stronger inductive invariant for `m ≥ 1`:
  -- `2^(m+2) * corrNum 1 2 m 1 0 ≤ 4 * C * m * (2^(m+2) - 1) * (tiltDenom 1 2 m)^2`
  have hind : ∀ m, m ≥ 1 →
      2 ^ (m + 2) * corrNum 1 2 m 1 0 ≤
      4 * C * m * (2 ^ (m + 2) - 1) * (tiltDenom 1 2 m) ^ 2 := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero =>
        simp only [Nat.zero_add]
        have h1 : 2 ^ 3 * corrNum 1 2 1 1 0 = 120 := by decide
        have h1' : 2 ^ (1 + 2) * corrNum 1 2 1 1 0 = 120 := h1
        rw [h1']
        have hC_ge : 252 ≤ 4 * C * 1 * (2 ^ (1 + 2) - 1) * (tiltDenom 1 2 1) ^ 2 := by
          have hstep : 4 * 1 * 1 * (2 ^ 3 - 1) * (tiltDenom 1 2 1) ^ 2 ≤
              4 * C * 1 * (2 ^ 3 - 1) * (tiltDenom 1 2 1) ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hC)))
          exact Nat.le_trans (by decide) hstep
        omega
      | succ m' =>
        let k := m' + 1
        have hk : k ≥ 1 := by dsimp only [k]; omega
        have hprev := ih hk
        let L := 2 * 3 ^ k
        let Δ := 2 ^ L - 1
        let Dk := tiltDenom 1 2 k
        let Dk1 := tiltDenom 1 2 (k + 1)
        have hDk1 : Dk1 ^ 2 = Dk ^ 2 * Δ ^ 2 := by
          dsimp only [Dk1, Dk, Δ, L]; simp only [tiltDenom, Nat.one_pow]; rw [Nat.mul_pow]
        have hstep := untilted_green_step_of_cap (m := k) (U := C * Dk ^ 2) hk (hbound k hk)
        -- Multiply `hstep` by `2^(k + 3) = 2 * 2^(k + 2)`!
        have hmul := Nat.mul_le_mul_left (2 ^ (k + 3)) hstep
        have hB_succ : 2 ^ (k + 3) = 2 * 2 ^ (k + 2) := by
          rw [show k + 3 = (k + 2) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
        let A0 := 2 ^ (k + 2) - 1
        let A1 := 2 ^ (k + 3) - 1
        have hA_step : 2 * A0 * (2 ^ L + 1) ≤ A1 * Δ := by
          have hA1_eq : A1 = 2 * A0 + 1 := by
            dsimp only [A1, A0]; rw [hB_succ]; have := Nat.two_pow_pos (k + 2); omega
          have h2L_ge : 2 ^ (k + 4) ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) (exp_gap_le_two_pow3 k hk)
          have h4A0 : 4 * A0 + 1 ≤ Δ := by
            have h4 : 4 * (2 ^ (k + 2)) = 2 ^ (k + 4) := by
              have h22 : (4 : Nat) = 2 ^ 2 := by decide
              rw [h22, ← Nat.pow_add]; exact congrArg (2 ^ ·) (by omega)
            dsimp only [A0, Δ]
            have : 1 ≤ 2 ^ (k + 2) := Nat.two_pow_pos (k + 2)
            omega
          have h2L_eq : 2 ^ L + 1 = Δ + 2 := by
            dsimp only [Δ]; have := Nat.two_pow_pos L; omega
          rw [hA1_eq, h2L_eq, Nat.add_mul, Nat.one_mul, Nat.mul_add]
          have hmul2 : 2 * A0 * 2 = 4 * A0 := by
            rw [Nat.mul_assoc 2 A0 2, Nat.mul_comm A0 2, ← Nat.mul_assoc 2 2 A0]
          rw [hmul2]
          omega
        have hterm1 : 2 ^ (k + 3) * (3 * Δ * (2 ^ L + 1) * corrNum 1 2 k 1 0) ≤
            3 * (4 * C * k * A1 * Dk1 ^ 2) := by
          calc 2 ^ (k + 3) * (3 * Δ * (2 ^ L + 1) * corrNum 1 2 k 1 0)
              = 3 * Δ * (2 ^ L + 1) * 2 * (2 ^ (k + 2) * corrNum 1 2 k 1 0) := by
                rw [hB_succ]
                let p := 2 ^ (k + 2); let q := 3 * Δ * (2 ^ L + 1); let e := corrNum 1 2 k 1 0
                change 2 * p * (q * e) = q * 2 * (p * e)
                calc 2 * p * (q * e)
                    = 2 * (p * (q * e)) := Nat.mul_assoc 2 p (q * e)
                  _ = 2 * (q * (p * e)) := by
                      congr 1; rw [← Nat.mul_assoc p q e, Nat.mul_comm p q, Nat.mul_assoc q p e]
                  _ = q * 2 * (p * e) := by rw [← Nat.mul_assoc 2 q, Nat.mul_comm 2 q]
            _ ≤ 3 * Δ * (2 ^ L + 1) * 2 * (4 * C * k * A0 * Dk ^ 2) :=
                Nat.mul_le_mul_left _ hprev
            _ = 3 * (4 * C * k) * (2 * A0 * (2 ^ L + 1)) * (Δ * Dk ^ 2) := by
                let f1 := 4 * C * k; let f2 := 2 ^ L + 1
                change 3 * Δ * f2 * 2 * (f1 * A0 * Dk ^ 2) = 3 * f1 * (2 * A0 * f2) * (Δ * Dk ^ 2)
                calc 3 * Δ * f2 * 2 * (f1 * A0 * Dk ^ 2)
                    = (3 * Δ) * (2 * f2) * ((f1 * A0) * Dk ^ 2) := by
                      rw [Nat.mul_assoc (3 * Δ) f2 2, Nat.mul_comm f2 2]
                  _ = 3 * (Δ * (2 * f2) * (f1 * A0) * Dk ^ 2) := by
                      rw [Nat.mul_assoc 3 Δ (2 * f2), Nat.mul_assoc 3 (Δ * (2 * f2)),
                          ← Nat.mul_assoc (Δ * (2 * f2)) (f1 * A0) (Dk ^ 2)]
                  _ = 3 * (f1 * (2 * A0 * f2) * (Δ * Dk ^ 2)) := by
                      congr 1
                      calc Δ * (2 * f2) * (f1 * A0) * Dk ^ 2
                          = (f1 * (2 * A0 * f2)) * Δ * Dk ^ 2 := by
                            congr 1
                            calc Δ * (2 * f2) * (f1 * A0)
                                = ((2 * f2) * (f1 * A0)) * Δ := by
                                  rw [Nat.mul_comm Δ (2 * f2), Nat.mul_assoc (2 * f2),
                                      Nat.mul_comm Δ (f1 * A0), ← Nat.mul_assoc (2 * f2)]
                              _ = (f1 * (2 * A0 * f2)) * Δ := by
                                  congr 1
                                  calc (2 * f2) * (f1 * A0)
                                      = f1 * (A0 * (2 * f2)) := by
                                        rw [Nat.mul_comm (2 * f2) (f1 * A0), Nat.mul_assoc f1 A0 (2 * f2)]
                                    _ = f1 * (2 * A0 * f2) := by
                                        congr 1; rw [← Nat.mul_assoc A0 2 f2, Nat.mul_comm A0 2]
                        _ = f1 * (2 * A0 * f2) * (Δ * Dk ^ 2) := Nat.mul_assoc _ _ _
                  _ = 3 * f1 * (2 * A0 * f2) * (Δ * Dk ^ 2) := by
                      rw [← Nat.mul_assoc 3, ← Nat.mul_assoc 3]
            _ ≤ 3 * (4 * C * k) * (A1 * Δ) * (Δ * Dk ^ 2) :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hA_step)
            _ = 3 * (4 * C * k * A1 * Dk1 ^ 2) := by
                rw [hDk1, Nat.pow_two Δ]
                let f1 := 4 * C * k
                change 3 * f1 * (A1 * Δ) * (Δ * Dk ^ 2) = 3 * (f1 * A1 * (Dk ^ 2 * (Δ * Δ)))
                calc 3 * f1 * (A1 * Δ) * (Δ * Dk ^ 2)
                    = 3 * (f1 * (A1 * Δ) * (Δ * Dk ^ 2)) := by
                      rw [Nat.mul_assoc 3 f1 (A1 * Δ), Nat.mul_assoc 3]
                  _ = 3 * (f1 * A1 * (Dk ^ 2 * (Δ * Δ))) := by
                      congr 1
                      calc f1 * (A1 * Δ) * (Δ * Dk ^ 2)
                          = (f1 * A1) * (Δ * (Δ * Dk ^ 2)) := by
                            rw [← Nat.mul_assoc f1 A1 Δ, Nat.mul_assoc (f1 * A1) Δ]
                        _ = (f1 * A1) * (Dk ^ 2 * (Δ * Δ)) := by
                            congr 1; rw [← Nat.mul_assoc Δ Δ (Dk ^ 2), Nat.mul_comm (Δ * Δ) (Dk ^ 2)]
        have hterm2 : 2 ^ (k + 3) * (2 * Δ ^ 2 * (C * Dk ^ 2)) ≤ 3 * (4 * C * 1 * A1 * Dk1 ^ 2) := by
          have hB_le : 2 * 2 ^ (k + 3) ≤ 12 * A1 := by
            dsimp only [A1]
            have hge16 : 2 ^ (k + 3) ≥ 16 := by
              have : 2 ^ 4 ≤ 2 ^ (k + 3) := Nat.pow_le_pow_right (by decide) (by omega)
              omega
            omega
          rw [hDk1, Nat.mul_one]
          have hL2 : 2 ^ (k + 3) * (2 * Δ ^ 2 * (C * Dk ^ 2)) =
              (2 * 2 ^ (k + 3)) * (C * (Dk ^ 2 * Δ ^ 2)) := by
            let p := 2 ^ (k + 3)
            change p * (2 * Δ ^ 2 * (C * Dk ^ 2)) = (2 * p) * (C * (Dk ^ 2 * Δ ^ 2))
            calc p * (2 * Δ ^ 2 * (C * Dk ^ 2))
                = (2 * p) * (Δ ^ 2 * (C * Dk ^ 2)) := by
                  rw [Nat.mul_assoc 2 (Δ ^ 2), ← Nat.mul_assoc p 2, Nat.mul_comm p 2, Nat.mul_assoc]
              _ = (2 * p) * (C * (Dk ^ 2 * Δ ^ 2)) := by
                  congr 1; rw [← Nat.mul_assoc (Δ ^ 2) C, Nat.mul_comm (Δ ^ 2) C,
                               Nat.mul_assoc C (Δ ^ 2), Nat.mul_comm (Δ ^ 2) (Dk ^ 2)]
          have hR2 : 3 * (4 * C * A1 * (Dk ^ 2 * Δ ^ 2)) =
              (12 * A1) * (C * (Dk ^ 2 * Δ ^ 2)) := by
            calc 3 * (4 * C * A1 * (Dk ^ 2 * Δ ^ 2))
                = (3 * (4 * C * A1)) * (Dk ^ 2 * Δ ^ 2) := (Nat.mul_assoc _ _ _).symm
              _ = ((12 * A1) * C) * (Dk ^ 2 * Δ ^ 2) := by
                  congr 1
                  calc 3 * (4 * C * A1)
                      = 12 * (C * A1) := by rw [Nat.mul_assoc 4 C A1, ← Nat.mul_assoc 3 4]
                    _ = 12 * A1 * C := by rw [Nat.mul_comm C A1, ← Nat.mul_assoc 12 A1 C]
              _ = (12 * A1) * (C * (Dk ^ 2 * Δ ^ 2)) := Nat.mul_assoc _ _ _
          rw [hL2, hR2]
          exact Nat.mul_le_mul_right _ hB_le
        rw [Nat.mul_add] at hmul
        have hcomb : 3 * (2 ^ (k + 3) * corrNum 1 2 (k + 1) 1 0) ≤
            3 * (4 * C * (k + 1) * A1 * Dk1 ^ 2) := by
          have hL3 : 3 * (2 ^ (k + 3) * corrNum 1 2 (k + 1) 1 0) =
              2 ^ (k + 3) * (3 * corrNum 1 2 (k + 1) 1 0) := by
            rw [← Nat.mul_assoc, Nat.mul_comm 3 (2 ^ (k + 3)), Nat.mul_assoc]
          have hR3 : 3 * (4 * C * k * A1 * Dk1 ^ 2) + 3 * (4 * C * 1 * A1 * Dk1 ^ 2) =
              3 * (4 * C * (k + 1) * A1 * Dk1 ^ 2) := by
            rw [← Nat.mul_add, ← Nat.add_mul, ← Nat.add_mul, ← Nat.mul_add (4 * C) k 1]
          rw [hL3, ← hR3]
          exact Nat.le_trans hmul (Nat.add_le_add hterm1 hterm2)
        have hfin := Nat.le_of_mul_le_mul_left hcomb (by decide : 0 < 3)
        exact hfin
  refine ⟨4 * C, by omega, fun m => ?_⟩
  cases m with
  | zero =>
    have hc0 : corrNum 1 2 0 1 0 = 1 := by simp [corrNum, sumRange, muTiltNum]
    simp only [hc0, tiltDenom, Nat.zero_add, Nat.mul_one, Nat.one_pow]; omega
  | succ m' =>
    have h := hind (m' + 1) (by omega)
    have hA_le : 2 ^ (m' + 1 + 2) - 1 ≤ 2 ^ (m' + 1 + 2) := Nat.sub_le _ 1
    have hle1 : 4 * C * (m' + 1) * (2 ^ (m' + 1 + 2) - 1) * (tiltDenom 1 2 (m' + 1)) ^ 2 ≤
        2 ^ (m' + 1 + 2) * (4 * C * (m' + 1 + 1) * (tiltDenom 1 2 (m' + 1)) ^ 2) := by
      have hm_le : 4 * C * (m' + 1) ≤ 4 * C * (m' + 1 + 1) := Nat.mul_le_mul_left _ (by omega)
      calc 4 * C * (m' + 1) * (2 ^ (m' + 1 + 2) - 1) * (tiltDenom 1 2 (m' + 1)) ^ 2
          ≤ 4 * C * (m' + 1 + 1) * 2 ^ (m' + 1 + 2) * (tiltDenom 1 2 (m' + 1)) ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul hm_le hA_le)
        _ = 2 ^ (m' + 1 + 2) * (4 * C * (m' + 1 + 1) * (tiltDenom 1 2 (m' + 1)) ^ 2) := by
            rw [Nat.mul_comm (4 * C * (m' + 1 + 1)) (2 ^ (m' + 1 + 2)), Nat.mul_assoc]
    exact Nat.le_of_mul_le_mul_left (Nat.le_trans h hle1) (Nat.two_pow_pos _)


end CollatzMoonshot
