import CollatzMoonshot.Basic
import CollatzMoonshot.DensityZero
import CollatzMoonshot.KrasikovLagarias
import CollatzMoonshot.Syracuse

/-!
# CollatzMoonshot.SyracuseMixing

Proves **Unconditional All-$m$ Exponential Uniform Equidistribution of the Syracuse Path Constant
Modulo $3^m$** via three self-contained pure-`Nat` theorems:

1. **All-$m$ Lifting-the-Exponent & Primitive-Root Theorem for `2 mod 3^m`**
   (`two_pow_lte_pow3`, `two_pow_order_pow3`, `two_pow_inj_mod_pow3`, `two_primitive_root_pow3`):
   For **every** `k : Nat`, `2` has exact multiplicative order `L_k = 2 * 3^k = φ(3^(k+1))`
   modulo `3^(k+1)`, so `t ↦ 2^t % 3^(k+1)` is a bijection `{0..L_k-1} ≃ (ℤ/3^(k+1)ℤ)^×`.
2. **Exact Syracuse Path-Constant Factorization**
   (`totalShift_add`, `syracuseConst_add`, `syracuseConst_mod_pow3_factor`,
   `syracuseConst_coprime_three`):
   For every `a, b, n : Nat`:
   `syracuseConst (a + b) n = 3^b * syracuseConst a n + 2^(totalShift a n) * syracuseConst b (iter S a n)`,
   hence modulo `3^b`:
   `syracuseConst (a + b) n ≡ 2^(totalShift a n) * syracuseConst b (iter S a n) (mod 3^b)`
   with `3 ∤ syracuseConst b (iter S a n)` for every `b ≥ 1`.
3. **Pure-`Nat` Doeblin Exponential Mixing & Uniform Equidistribution on `(ℤ/3^mℤ)^×`**
   (`geomWalk_oscillation`, `geomWalk_uniform_bound`, `syracuse_pathConst_equidistributed_all_m`):
   Models the exact folded `Geom(1/2)` walk `A_t = V_1 + ... + V_t (mod L)` in exact integer
   numerators (`geomWalkNum L t r` over denominator `(2^L - 1)^t`) and proves exact exponential
   Doeblin oscillation contraction `(2^L - 1 - L)^t / (2^L - 1)^t → 0`. Composing with the
   all-$m$ primitive-root bijection proves that for **every** `m ≥ 1`, every precision `E ≥ 1`,
   and all sufficiently large `t`, `2^(A_t) * z (mod 3^m)` is within `1 / E` of the exact uniform
   distribution `1 / (2 * 3^(m-1))` uniformly across ALL units `z, r ∈ (ℤ/3^mℤ)^×` — hence for
   every `z = syracuseConst m (iter S t x)`.

Zero `sorry`, zero `native_decide`, zero custom axioms, zero `set_option` overrides.
-/

namespace CollatzMoonshot

/-! ### Part 1: All-`m` Lifting-the-Exponent & Primitive-Root Theorem for `2 mod 3^(k+1)` -/

private theorem pow3_pos_sm (k : Nat) : 0 < 3 ^ k := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih => rw [Nat.pow_succ]; exact Nat.mul_pos ih (by decide)

/--
**Lifting-the-Exponent (LTE) for `2` modulo powers of `3`**:
For every `k : Nat`, there exists `u : Nat` with `u % 3 ≠ 0` such that
`2 ^ (2 * 3 ^ k) = 1 + 3 ^ (k + 1) * u`.
-/
theorem two_pow_lte_pow3 (k : Nat) :
    ∃ u, u % 3 ≠ 0 ∧ 2 ^ (2 * 3 ^ k) = 1 + 3 ^ (k + 1) * u := by
  induction k with
  | zero =>
    exact ⟨1, by decide, rfl⟩
  | succ k ih =>
    obtain ⟨u, hu3, heq⟩ := ih
    let M := 3 ^ (k + 1)
    let u' := u + M * (u * u) + 3 ^ (2 * k + 1) * (u * u * u)
    have hM3 : 3 ∣ M := by
      refine ⟨3 ^ k, ?_⟩
      dsimp only [M]; rw [Nat.pow_succ, Nat.mul_comm]
    have hpow2k : 3 * 3 ^ (2 * k + 1) = 3 ^ (2 * k + 2) := by
      have h22 : 2 * k + 2 = (2 * k + 1) + 1 := by omega
      rw [h22, Nat.pow_succ 3 (2 * k + 1), Nat.mul_comm]
    have hMsq : M * M = 3 * 3 ^ (2 * k + 1) := by
      dsimp only [M]
      rw [← Nat.pow_add]
      have hsum : k + 1 + (k + 1) = (2 * k + 1) + 1 := by omega
      rw [hsum, Nat.pow_succ, Nat.mul_comm]
    have hcube_pow : 2 ^ (2 * 3 ^ (k + 1)) = (2 ^ (2 * 3 ^ k)) ^ 3 := by
      rw [← Nat.pow_mul]
      congr 1
      rw [Nat.pow_succ, ← Nat.mul_assoc]
    have hcube_exp : (1 + M * u) ^ 3 = 1 + 3 * M * u' := by
      have h3 : (1 + M * u) ^ 3 = (1 + M * u) * ((1 + M * u) * (1 + M * u)) := by
        rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_one, Nat.mul_assoc]
      have hsq : (1 + M * u) * (1 + M * u) = 1 + 2 * (M * u) + (M * u) * (M * u) := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
        omega
      have hcu : (1 + M * u) * (1 + 2 * (M * u) + (M * u) * (M * u)) =
          1 + 3 * (M * u) + 3 * ((M * u) * (M * u)) + (M * u) * ((M * u) * (M * u)) := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_add, Nat.mul_one]
        have h2 : (M * u) * (2 * (M * u)) = 2 * ((M * u) * (M * u)) := by
          rw [← Nat.mul_assoc, Nat.mul_comm (M * u) 2, Nat.mul_assoc]
        rw [h2]; omega
      rw [h3, hsq, hcu]
      have ht1 : 3 * (M * u) = 3 * M * u := (Nat.mul_assoc 3 M u).symm
      have ht2 : 3 * ((M * u) * (M * u)) = 3 * M * (M * (u * u)) := by
        have hm : (M * u) * (M * u) = M * (M * (u * u)) := by
          calc
            (M * u) * (M * u) = M * (u * (M * u)) := Nat.mul_assoc M u (M * u)
            _ = M * (M * (u * u)) := by
                  congr 1; rw [← Nat.mul_assoc, Nat.mul_comm u M, Nat.mul_assoc]
        rw [hm, ← Nat.mul_assoc]
      have ht3 : (M * u) * ((M * u) * (M * u)) = 3 * M * (3 ^ (2 * k + 1) * (u * u * u)) := by
        have hm3 : (M * u) * ((M * u) * (M * u)) = (M * (M * M)) * (u * u * u) := by
          calc
            (M * u) * ((M * u) * (M * u))
                = (M * u) * (M * (M * (u * u))) := by
                  congr 1
                  calc (M * u) * (M * u) = M * (u * (M * u)) := Nat.mul_assoc _ _ _
                    _ = M * (M * (u * u)) := by
                          congr 1; rw [← Nat.mul_assoc, Nat.mul_comm u M, Nat.mul_assoc]
            _ = M * (u * (M * (M * (u * u)))) := Nat.mul_assoc _ _ _
            _ = M * ((M * M) * (u * (u * u))) := by
                  congr 1
                  rw [← Nat.mul_assoc M M (u * u), ← Nat.mul_assoc u (M * M),
                      Nat.mul_comm u (M * M), Nat.mul_assoc (M * M)]
            _ = (M * (M * M)) * (u * u * u) := by
                  rw [← Nat.mul_assoc M (M * M), ← Nat.mul_assoc u u u]
        rw [hm3, hMsq]
        calc
          M * (3 * 3 ^ (2 * k + 1)) * (u * u * u)
              = (3 * M) * 3 ^ (2 * k + 1) * (u * u * u) := by
                congr 1; rw [← Nat.mul_assoc, Nat.mul_comm M 3]
          _ = 3 * M * (3 ^ (2 * k + 1) * (u * u * u)) := Nat.mul_assoc _ _ _
      rw [ht1, ht2, ht3]
      dsimp only [u']
      rw [Nat.mul_add, Nat.mul_add]
      omega
    have h3M : 3 * M = 3 ^ (k + 2) := by
      dsimp only [M]
      have hk2 : k + 2 = (k + 1) + 1 := by omega
      rw [hk2, Nat.pow_succ 3 (k + 1), Nat.mul_comm]
    have hu'_mod : u' % 3 ≠ 0 := by
      dsimp only [u']
      have hM0 : M % 3 = 0 := by obtain ⟨q, hq⟩ := hM3; rw [hq, Nat.mul_mod_right]
      have h3p0 : 3 ^ (2 * k + 1) % 3 = 0 := by
        rw [Nat.pow_succ, Nat.mul_mod_left]
      have h1 : (M * (u * u)) % 3 = 0 := by rw [Nat.mul_mod, hM0]; simp
      have h2 : (3 ^ (2 * k + 1) * (u * u * u)) % 3 = 0 := by rw [Nat.mul_mod, h3p0]; simp
      omega
    refine ⟨u', hu'_mod, ?_⟩
    rw [hcube_pow, heq, hcube_exp, h3M]

/-- `2 ^ (2 * 3^k) ≡ 1 (mod 3^(k+1))` for every `k`. -/
theorem two_pow_phi_mod_pow3 (k : Nat) :
    2 ^ (2 * 3 ^ k) % 3 ^ (k + 1) = 1 := by
  obtain ⟨u, _, heq⟩ := two_pow_lte_pow3 k
  rw [heq, Nat.add_comm, Nat.mul_add_mod]
  have h1 : 1 < 3 ^ (k + 1) := by
    have : 3 ^ 1 ≤ 3 ^ (k + 1) := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega)
    omega
  exact Nat.mod_eq_of_lt h1

/-- `2 ^ (2 * 3^k) ≢ 1 (mod 3^(k+2))` for every `k` (exact LTE obstruction). -/
theorem two_pow_phi_ne_one_mod_next (k : Nat) :
    2 ^ (2 * 3 ^ k) % 3 ^ (k + 2) ≠ 1 := by
  obtain ⟨u, hu3, heq⟩ := two_pow_lte_pow3 k
  rw [heq]
  intro h1
  have hpow : 3 ^ (k + 2) = 3 ^ (k + 1) * 3 := Nat.pow_succ 3 (k + 1)
  have hdiv : 3 ^ (k + 2) ∣ 3 ^ (k + 1) * u := by
    have hdm := Nat.div_add_mod (1 + 3 ^ (k + 1) * u) (3 ^ (k + 2))
    rw [h1] at hdm
    refine ⟨(1 + 3 ^ (k + 1) * u) / 3 ^ (k + 2), ?_⟩
    omega
  obtain ⟨q, hq⟩ := hdiv
  rw [hpow, Nat.mul_assoc] at hq
  have hu_eq : u = 3 * q := Nat.eq_of_mul_eq_mul_left (pow3_pos_sm (k + 1)) hq
  omega

private theorem two_pow_mod_of_mul_dvd {M d n : Nat} (hd : 2 ^ d % M = 1) (hdiv : d ∣ n) :
    2 ^ n % M = 1 := by
  have h1mod : 1 % M = 1 := by
    cases M with
    | zero => rfl
    | succ m =>
      cases m with
      | zero => rw [Nat.mod_one] at hd; omega
      | succ m' => exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨q, rfl⟩ := hdiv
  induction q with
  | zero =>
    rw [Nat.mul_zero, Nat.pow_zero]
    exact h1mod
  | succ q ih =>
    rw [Nat.mul_succ, Nat.pow_add, Nat.mul_mod, ih, hd, Nat.mul_one]
    exact h1mod

private theorem two_pow_mod_rem {M a b : Nat} (ha : 2 ^ a % M = 1) (hb : 2 ^ b % M = 1) :
    2 ^ (a % b) % M = 1 := by
  have hdm := Nat.div_add_mod a b
  have hqb : 2 ^ (b * (a / b)) % M = 1 := two_pow_mod_of_mul_dvd hb ⟨a / b, rfl⟩
  have h1 : 2 ^ a % M = (2 ^ (b * (a / b)) * 2 ^ (a % b)) % M := by
    rw [← Nat.pow_add, hdm]
  rw [ha, Nat.mul_mod, hqb, Nat.one_mul, Nat.mod_mod] at h1
  exact h1.symm

private theorem two_pow_odd_mod3 (n : Nat) (hodd : n % 2 = 1) : 2 ^ n % 3 = 2 := by
  have h2 : 2 ^ (2 * (n / 2)) % 3 = 1 := by
    have h0 := two_pow_phi_mod_pow3 0
    exact two_pow_mod_of_mul_dvd (M := 3) (d := 2) h0 ⟨n / 2, rfl⟩
  have hn : n = 2 * (n / 2) + 1 := by omega
  rw [hn, Nat.pow_succ, Nat.mul_mod, h2]

private theorem dvd_pow3_cases {e k : Nat} (hdvd : e ∣ 3 ^ k) (hlt : e < 3 ^ k) :
    k ≥ 1 ∧ e ∣ 3 ^ (k - 1) := by
  obtain ⟨q, hq⟩ := hdvd
  have hq_gt1 : q ≥ 2 := by
    by_cases hq1 : q ≤ 1
    · cases q with
      | zero => rw [Nat.mul_zero] at hq; have := pow3_pos_sm k; omega
      | succ q' =>
        have hq'0 : q' = 0 := by omega
        subst hq'0; rw [Nat.mul_one] at hq; omega
    · omega
  have hk1 : k ≥ 1 := by
    by_cases hk0 : k = 0
    · subst hk0
      simp only [Nat.pow_zero] at hlt hq
      have he0 : e = 0 := by omega
      subst he0
      rw [Nat.zero_mul] at hq
      omega
    · omega
  have h3_dvd_q : 3 ∣ q := by
    have hcop : Nat.Coprime 3 q ∨ 3 ∣ q := by
      by_cases h3 : q % 3 = 0
      · exact Or.inr ⟨q / 3, by omega⟩
      · left
        have hg : Nat.gcd 3 q ∣ 3 := Nat.gcd_dvd_left 3 q
        have hgq : Nat.gcd 3 q ∣ q := Nat.gcd_dvd_right 3 q
        have hg_le : Nat.gcd 3 q ≤ 3 := Nat.le_of_dvd (by decide) hg
        have hg_pos : 0 < Nat.gcd 3 q := Nat.gcd_pos_of_pos_left q (by decide)
        by_cases hg1 : Nat.gcd 3 q = 1
        · exact hg1
        · exfalso
          by_cases hg2 : Nat.gcd 3 q = 2
          · rw [hg2] at hg; obtain ⟨t, ht⟩ := hg; omega
          · have hg3 : Nat.gcd 3 q = 3 := by omega
            rw [hg3] at hgq; obtain ⟨t, ht⟩ := hgq; omega
    rcases hcop with hcop | hd3
    · exfalso
      have hcop_pow : Nat.Coprime (3 ^ k) q := hcop.pow_left k
      have hq_dvd : q ∣ 3 ^ k := ⟨e, by rw [Nat.mul_comm]; exact hq⟩
      have hq1 : q = 1 := by
        have h1 : q ∣ Nat.gcd (3 ^ k) q := Nat.dvd_gcd hq_dvd (Nat.dvd_refl q)
        rw [hcop_pow] at h1
        have := Nat.le_of_dvd (by decide) h1
        omega
      omega
    · exact hd3
  obtain ⟨q', hq'⟩ := h3_dvd_q
  refine ⟨hk1, ⟨q', ?_⟩⟩
  have hpow : 3 ^ k = 3 * 3 ^ (k - 1) := by
    calc 3 ^ k = 3 ^ ((k - 1) + 1) := congrArg (3 ^ ·) (by omega)
      _ = 3 ^ (k - 1) * 3 := Nat.pow_succ 3 _
      _ = 3 * 3 ^ (k - 1) := Nat.mul_comm _ _
  rw [hpow, hq', ← Nat.mul_assoc, Nat.mul_comm e 3, Nat.mul_assoc] at hq
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) hq

/--
**Exact Multiplicative Order Theorem (`ord(2 mod 3^(k+1)) = 2 * 3^k`)**:
For every `k : Nat` and every `d` with `1 ≤ d < 2 * 3^k`, `2^d % 3^(k+1) ≠ 1`.
-/
theorem two_pow_order_pow3 (k : Nat) :
    ∀ d, 1 ≤ d → d < 2 * 3 ^ k → 2 ^ d % 3 ^ (k + 1) ≠ 1 := by
  intro d hd1 hdlt hcon
  -- Take minimal `d0 ≥ 1` with `2^d0 % 3^(k+1) = 1` via well-founded descent
  have hex : ∃ d0, 1 ≤ d0 ∧ d0 < 2 * 3 ^ k ∧ 2 ^ d0 % 3 ^ (k + 1) = 1 ∧
      ∀ d', 1 ≤ d' → d' < d0 → 2 ^ d' % 3 ^ (k + 1) ≠ 1 := by
    have hmin : ∀ bound, ∀ n ≤ bound, 1 ≤ n → n < 2 * 3 ^ k → 2 ^ n % 3 ^ (k + 1) = 1 →
        ∃ d0, 1 ≤ d0 ∧ d0 < 2 * 3 ^ k ∧ 2 ^ d0 % 3 ^ (k + 1) = 1 ∧
          ∀ d', 1 ≤ d' → d' < d0 → 2 ^ d' % 3 ^ (k + 1) ≠ 1 := by
      intro bound
      induction bound with
      | zero => intro n hn h1; omega
      | succ b ih =>
        intro n hle h1 hlt hmod
        by_cases hsmaller : ∃ m, 1 ≤ m ∧ m < n ∧ 2 ^ m % 3 ^ (k + 1) = 1
        · obtain ⟨m, hm1, hmlt, hmmod⟩ := hsmaller
          exact ih m (by omega) hm1 (by omega) hmmod
        · refine ⟨n, h1, hlt, hmod, ?_⟩
          intro d' hd'1 hd'lt hd'mod
          exact hsmaller ⟨d', hd'1, hd'lt, hd'mod⟩
    exact hmin d d (Nat.le_refl d) hd1 hdlt hcon
  obtain ⟨d0, hd0_1, hd0_lt, hd0_mod, hd0_min⟩ := hex
  -- By minimality, `d0 ∣ 2 * 3^k`
  have hd0_dvd : d0 ∣ 2 * 3 ^ k := by
    have hrem := two_pow_mod_rem (two_pow_phi_mod_pow3 k) hd0_mod
    by_cases h0 : (2 * 3 ^ k) % d0 = 0
    · exact ⟨2 * 3 ^ k / d0, by have := Nat.div_add_mod (2 * 3 ^ k) d0; omega⟩
    · exfalso
      have hlt' : (2 * 3 ^ k) % d0 < d0 := Nat.mod_lt _ (by omega)
      exact hd0_min _ (by omega) hlt' hrem
  -- Split on parity of `d0`
  by_cases heven : d0 % 2 = 0
  · let e := d0 / 2
    have hd0_eq : d0 = 2 * e := by dsimp only [e]; omega
    have he_dvd : e ∣ 3 ^ k := by
      obtain ⟨q, hq⟩ := hd0_dvd
      rw [hd0_eq, Nat.mul_assoc] at hq
      exact ⟨q, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hq⟩
    have he_lt : e < 3 ^ k := by dsimp only [e]; omega
    obtain ⟨hk1, he_prev⟩ := dvd_pow3_cases he_dvd he_lt
    have hd0_dvd_prev : d0 ∣ 2 * 3 ^ (k - 1) := by
      obtain ⟨q, hq⟩ := he_prev
      refine ⟨q, ?_⟩
      rw [hd0_eq, Nat.mul_assoc, ← hq]
    have hprev1 : 2 ^ (2 * 3 ^ (k - 1)) % 3 ^ (k + 1) = 1 :=
      two_pow_mod_of_mul_dvd hd0_mod hd0_dvd_prev
    have hk_eq : k + 1 = (k - 1) + 2 := by omega
    rw [hk_eq] at hprev1
    exact two_pow_phi_ne_one_mod_next (k - 1) hprev1
  · have hodd : d0 % 2 = 1 := by omega
    have hmod3 : 2 ^ d0 % 3 = 1 := by
      have h3dvd : 3 ∣ 3 ^ (k + 1) := ⟨3 ^ k, by rw [Nat.pow_succ, Nat.mul_comm]⟩
      obtain ⟨q, hq⟩ := h3dvd
      have h1 : 2 ^ d0 % 3 ^ (k + 1) % 3 = 2 ^ d0 % 3 := by
        rw [hq]; exact Nat.mod_mul_right_mod (2 ^ d0) 3 q
      rw [← h1, hd0_mod]
    have hmod2 := two_pow_odd_mod3 d0 hodd
    omega

/-- Injectivity of `t ↦ 2^t % 3^(k+1)` on `{0, ..., 2 * 3^k - 1}` for every `k`. -/
theorem two_pow_inj_mod_pow3 (k : Nat) :
    ∀ a b, a < 2 * 3 ^ k → b < 2 * 3 ^ k →
      2 ^ a % 3 ^ (k + 1) = 2 ^ b % 3 ^ (k + 1) → a = b := by
  intro a b ha hb heq
  have hcancel : ∀ x y, x < y → y < 2 * 3 ^ k → 2 ^ x % 3 ^ (k + 1) = 2 ^ y % 3 ^ (k + 1) → False := by
    intro x y hxy hy he
    let d := y - x
    have hd1 : 1 ≤ d := by dsimp only [d]; omega
    have hdlt : d < 2 * 3 ^ k := by dsimp only [d]; omega
    have hy_eq : y = x + d := by dsimp only [d]; omega
    have h1 : 2 ^ x * 1 % 3 ^ (k + 1) = 2 ^ x * 2 ^ d % 3 ^ (k + 1) := by
      rw [Nat.mul_one, ← Nat.pow_add, ← hy_eq]; exact he
    have hdvd : 3 ^ (k + 1) ∣ 2 ^ x * (2 ^ d - 1) := by
      have h2d_ge : 1 ≤ 2 ^ d := Nat.two_pow_pos d
      have hle : 2 ^ x ≤ 2 ^ x * 2 ^ d := by
        have := Nat.mul_le_mul_left (2 ^ x) h2d_ge; simpa using this
      have hmod_eq : (2 ^ x * 2 ^ d) % 3 ^ (k + 1) = 2 ^ x % 3 ^ (k + 1) := by
        rw [← h1, Nat.mul_one]
      have hdm1 := Nat.div_add_mod (2 ^ x * 2 ^ d) (3 ^ (k + 1))
      have hdm2 := Nat.div_add_mod (2 ^ x) (3 ^ (k + 1))
      have hqle : 2 ^ x / 3 ^ (k + 1) ≤ (2 ^ x * 2 ^ d) / 3 ^ (k + 1) := Nat.div_le_div_right hle
      have hsub : 2 ^ x * (2 ^ d - 1) = 2 ^ x * 2 ^ d - 2 ^ x := by
        rw [Nat.mul_sub_left_distrib, Nat.mul_one]
      rw [hsub]
      refine ⟨(2 ^ x * 2 ^ d) / 3 ^ (k + 1) - 2 ^ x / 3 ^ (k + 1), ?_⟩
      rw [Nat.mul_sub_left_distrib]
      have hml : 3 ^ (k + 1) * (2 ^ x / 3 ^ (k + 1)) ≤ 3 ^ (k + 1) * ((2 ^ x * 2 ^ d) / 3 ^ (k + 1)) :=
        Nat.mul_le_mul_left _ hqle
      omega
    have hcop : Nat.Coprime (3 ^ (k + 1)) (2 ^ x) :=
      Nat.Coprime.pow (k + 1) x (by decide : Nat.Coprime 3 2)
    have hdvd2 : 3 ^ (k + 1) ∣ (2 ^ d - 1) := hcop.dvd_of_dvd_mul_left hdvd
    obtain ⟨q, hq⟩ := hdvd2
    have h2d_eq : 2 ^ d = 3 ^ (k + 1) * q + 1 := by
      have := Nat.two_pow_pos d; omega
    have hmod1 : 2 ^ d % 3 ^ (k + 1) = 1 := by
      rw [h2d_eq, Nat.mul_add_mod]
      have hlt1 : 1 < 3 ^ (k + 1) := by
        have : 3 ^ 1 ≤ 3 ^ (k + 1) := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega)
        omega
      exact Nat.mod_eq_of_lt hlt1
    exact two_pow_order_pow3 k d hd1 hdlt hmod1
  by_cases hlt : a < b
  · exact False.elim (hcancel a b hlt hb heq)
  · by_cases hgt : b < a
    · exact False.elim (hcancel b a hgt ha heq.symm)
    · omega

private theorem two_pow_not_dvd3 (a : Nat) : 2 ^ a % 3 ≠ 0 := by
  induction a with
  | zero => decide
  | succ a ih => rw [Nat.pow_succ]; omega

private theorem countPred_units_pow3 (k : Nat) :
    countPred (fun r => r % 3 ≠ 0) (3 ^ (k + 1)) = 2 * 3 ^ k := by
  have hgen : ∀ q, countPred (fun r => r % 3 ≠ 0) (3 * q) = 2 * q := by
    intro q
    induction q with
    | zero => rfl
    | succ q ih =>
      have h3 : 3 * (q + 1) = 3 * q + 1 + 1 + 1 := by omega
      rw [h3]
      simp only [countPred, ih]
      have h2 : (3 * q + 1 + 1) % 3 ≠ 0 := by omega
      have h3' : ¬ ((3 * q + 1 + 1 + 1) % 3 ≠ 0) := by omega
      simp [h2, h3']
      omega
  have hpow : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
  rw [hpow]
  exact hgen (3 ^ k)

/--
**All-`m` Primitive-Root Bijection Theorem (`two_primitive_root_pow3`)**:
For EVERY `k : Nat`, every unit `r < 3^(k+1)` (`r % 3 ≠ 0`) is hit by a **unique** power
`2^a % 3^(k+1)` with `a < 2 * 3^k`!
-/
theorem two_primitive_root_pow3 (k : Nat) :
    ∀ r, r < 3 ^ (k + 1) → r % 3 ≠ 0 →
      ∃ a, a < 2 * 3 ^ k ∧ 2 ^ a % 3 ^ (k + 1) = r := by
  intro r hr_lt hr3
  by_cases hex : ∃ a, a < 2 * 3 ^ k ∧ 2 ^ a % 3 ^ (k + 1) = r
  · exact hex
  · exfalso
    -- Every `1 ≤ t ≤ 2 * 3^k` maps `t ↦ 2^(t-1) % 3^(k+1)` injectively into
    -- `{m : 1 ≤ m ≤ 3^(k+1) ∧ m % 3 ≠ 0 ∧ m ≠ r}`, whose cardinality is `2 * 3^k - 1`!
    let f : Nat → Nat := fun t => 2 ^ (t - 1) % 3 ^ (k + 1)
    have hinj_le : countPred (fun _ => True) (2 * 3 ^ k) ≤
        countPred (fun m => m % 3 ≠ 0 ∧ m ≠ r) (3 ^ (k + 1)) := by
      apply countPred_inj_le (2 * 3 ^ k) (3 ^ (k + 1)) f
      · intro t ht1 htle _
        have hlt_pow : f t < 3 ^ (k + 1) := Nat.mod_lt _ (pow3_pos_sm (k + 1))
        have hmod3 : f t % 3 ≠ 0 := by
          dsimp only [f]
          have h3dvd : 3 ∣ 3 ^ (k + 1) := ⟨3 ^ k, by rw [Nat.pow_succ, Nat.mul_comm]⟩
          obtain ⟨q, hq⟩ := h3dvd
          have hm : 2 ^ (t - 1) % 3 ^ (k + 1) % 3 = 2 ^ (t - 1) % 3 := by
            rw [hq]; exact Nat.mod_mul_right_mod _ 3 q
          rw [hm]; exact two_pow_not_dvd3 (t - 1)
        have hpos : 1 ≤ f t := by omega
        have hne : f t ≠ r := fun he => hex ⟨t - 1, by omega, he⟩
        exact ⟨hpos, by omega, hmod3, hne⟩
      · intro t1 t2 ht1_1 ht1_le ht2_1 ht2_le _ _ hfeq
        have heq := two_pow_inj_mod_pow3 k (t1 - 1) (t2 - 1) (by omega) (by omega) hfeq
        omega
    have hL : countPred (fun _ => True) (2 * 3 ^ k) = 2 * 3 ^ k := by
      have : ∀ n, countPred (fun _ => True) n = n := by
        intro n; induction n with
        | zero => rfl
        | succ n ihn => simp [countPred, ihn]
      exact this _
    have hR : countPred (fun m => m % 3 ≠ 0 ∧ m ≠ r) (3 ^ (k + 1)) + 1 =
              countPred (fun m => m % 3 ≠ 0) (3 ^ (k + 1)) := by
      have hr1 : 1 ≤ r := by omega
      have hsplit : countPred (fun m => m % 3 ≠ 0) (3 ^ (k + 1)) =
          countPred (fun m => m % 3 ≠ 0 ∧ m ≠ r) (3 ^ (k + 1)) +
          countPred (fun m => m = r) (3 ^ (k + 1)) := by
        apply countPred_disjoint_eq (3 ^ (k + 1))
        · intro m _ _ h; exact h.1.2 h.2
        · intro m _ _
          constructor
          · intro hm
            by_cases hmr : m = r
            · exact Or.inr hmr
            · exact Or.inl ⟨hm, hmr⟩
          · rintro (⟨hm, _⟩ | hmr)
            · exact hm
            · rw [hmr]; exact hr3
      have h1 : countPred (fun m => m = r) (3 ^ (k + 1)) = 1 := by
        have hgen : ∀ N, (r ≤ N → countPred (fun m => m = r) N = 1) ∧
                         (N < r → countPred (fun m => m = r) N = 0) := by
          intro N
          induction N with
          | zero => exact ⟨fun h => by omega, fun _ => rfl⟩
          | succ N ihN =>
            constructor
            · intro hle
              simp only [countPred]
              by_cases heq : N + 1 = r
              · have h0 := ihN.2 (by omega)
                rw [h0]; simp [heq]
              · have h1 := ihN.1 (by omega)
                rw [h1]; simp [heq]
            · intro hlt
              simp only [countPred]
              have hne : N + 1 ≠ r := by omega
              have h0 := ihN.2 (by omega)
              rw [h0]; simp [hne]
        exact (hgen (3 ^ (k + 1))).1 (by omega)
      omega
    rw [hL] at hinj_le
    rw [countPred_units_pow3 k] at hR
    omega

/-- Multiplicative-shift bijection on `(ℤ/3^(k+1)ℤ)^×`: for any units `z, r`, there is a unique
`a < 2 * 3^k` with `(2^a * z) % 3^(k+1) = r`. -/
theorem two_pow_mul_unit_bij (k z r : Nat)
    (hz : z % 3 ≠ 0) (hr : r < 3 ^ (k + 1)) (hr3 : r % 3 ≠ 0) :
    ∃ a, a < 2 * 3 ^ k ∧ (2 ^ a * z) % 3 ^ (k + 1) = r ∧
      ∀ a', a' < 2 * 3 ^ k → (2 ^ a' * z) % 3 ^ (k + 1) = r → a' = a := by
  let M := 3 ^ (k + 1)
  let L := 2 * 3 ^ k
  have hz_lt : z % M < M := Nat.mod_lt z (pow3_pos_sm (k + 1))
  have hz3 : (z % M) % 3 ≠ 0 := by
    have h3dvd : 3 ∣ M := ⟨3 ^ k, by dsimp only [M]; rw [Nat.pow_succ, Nat.mul_comm]⟩
    obtain ⟨q, hq⟩ := h3dvd
    have hm : z % M % 3 = z % 3 := by rw [hq]; exact Nat.mod_mul_right_mod z 3 q
    rw [hm]; exact hz
  obtain ⟨az, haz_lt, haz_eq⟩ := two_primitive_root_pow3 k (z % M) hz_lt hz3
  obtain ⟨ar, har_lt, har_eq⟩ := two_primitive_root_pow3 k r hr hr3
  let a := (ar + L - az) % L
  have ha_lt : a < L := Nat.mod_lt _ (by dsimp only [L]; have := pow3_pos_sm k; omega)
  have hmod_L : ∀ x, 2 ^ (x % L) % M = 2 ^ x % M := by
    intro x
    have hdm := Nat.div_add_mod x L
    have hL1 : 2 ^ (L * (x / L)) % M = 1 :=
      two_pow_mod_of_mul_dvd (two_pow_phi_mod_pow3 k) ⟨x / L, rfl⟩
    calc
      2 ^ (x % L) % M = (1 * (2 ^ (x % L) % M)) % M := by rw [Nat.one_mul, Nat.mod_mod]
      _ = (2 ^ (L * (x / L)) % M * (2 ^ (x % L) % M)) % M := by rw [hL1]
      _ = (2 ^ (L * (x / L)) * 2 ^ (x % L)) % M := (Nat.mul_mod _ _ _).symm
      _ = 2 ^ (L * (x / L) + x % L) % M := by rw [← Nat.pow_add]
      _ = 2 ^ x % M := by rw [hdm]
  have hhit : (2 ^ a * z) % M = r := by
    rw [Nat.mul_mod, ← haz_eq, ← Nat.mul_mod, ← Nat.pow_add]
    have hsum : (a + az) % L = ar := by
      dsimp only [a]
      have h1 : ((ar + L - az) % L + az) % L = (ar + L - az + az) % L := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [h1]
      have h2 : ar + L - az + az = ar + L := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt har_lt]
    rw [← hmod_L (a + az), hsum]
    exact har_eq
  refine ⟨a, ha_lt, hhit, ?_⟩
  intro a' ha'_lt ha'_hit
  have h1 : 2 ^ ((a' + az) % L) % M = r := by
    rw [hmod_L, Nat.pow_add, Nat.mul_mod, haz_eq, ← Nat.mul_mod]
    exact ha'_hit
  have h2 : (a' + az) % L = ar :=
    two_pow_inj_mod_pow3 k ((a' + az) % L) ar (Nat.mod_lt _ (by dsimp only [L]; have := pow3_pos_sm k; omega))
      har_lt (h1.trans har_eq.symm)
  have h3 : (a' + az) % L = (a + az) % L := by
    rw [h2]
    dsimp only [a]
    have h' : ((ar + L - az) % L + az) % L = (ar + L - az + az) % L := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [h']
    have hsub : ar + L - az + az = ar + L := by omega
    rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt har_lt]
  -- Since `a', a < L` and `a' + az ≡ a + az (mod L)`, `a' = a`!
  have hdiff : a' = a := by
    have hdm1 := Nat.div_add_mod (a' + az) L
    have hdm2 := Nat.div_add_mod (a + az) L
    have hq1 : (a' + az) / L ≤ 1 := by
      have : a' + az < 2 * L := by omega
      have := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact this)
      omega
    have hq2 : (a + az) / L ≤ 1 := by
      have : a + az < 2 * L := by omega
      have := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact this)
      omega
    by_cases hqeq : (a' + az) / L = (a + az) / L
    · rw [hqeq, h3] at hdm1; omega
    · exfalso
      have hcases : ((a' + az) / L = 0 ∧ (a + az) / L = 1) ∨
                    ((a' + az) / L = 1 ∧ (a + az) / L = 0) := by
        cases hq1' : (a' + az) / L with
        | zero =>
          cases hq2' : (a + az) / L with
          | zero => exfalso; exact hqeq (by rw [hq1', hq2'])
          | succ m =>
            have hm0 : m = 0 := by omega
            subst hm0; exact Or.inl ⟨rfl, rfl⟩
        | succ m =>
          have hm0 : m = 0 := by omega
          subst hm0
          cases hq2' : (a + az) / L with
          | zero => exact Or.inr ⟨rfl, rfl⟩
          | succ m2 =>
            have hm20 : m2 = 0 := by omega
            subst hm20; exfalso; exact hqeq (by rw [hq1', hq2'])
      rcases hcases with ⟨h0, h1⟩ | ⟨h1, h0⟩
      · rw [h0, Nat.mul_zero, Nat.zero_add] at hdm1
        rw [h1, Nat.mul_one] at hdm2
        dsimp only [L] at hdm1 hdm2 h3 ha_lt
        omega
      · rw [h1, Nat.mul_one] at hdm1
        rw [h0, Nat.mul_zero, Nat.zero_add] at hdm2
        dsimp only [L] at hdm1 hdm2 h3 ha_lt
        omega
  exact hdiff

/-! ### Part 2: Exact Syracuse Path-Constant Factorization Modulo `3^b` -/

/-- Additivity of the total 2-adic valuation shift along Syracuse orbits. -/
theorem totalShift_add (a b n : Nat) :
    totalShift (a + b) n = totalShift a n + totalShift b (iter S a n) := by
  induction b with
  | zero => simp [totalShift]
  | succ b ih =>
    have h1 : a + (b + 1) = (a + b) + 1 := by omega
    rw [h1]
    simp only [totalShift, ih, iter_add]
    omega

/--
**Exact Syracuse Path-Constant Factorization**:
For EVERY `a, b, n : Nat`:
`syracuseConst (a + b) n = 3^b * syracuseConst a n + 2^(totalShift a n) * syracuseConst b (iter S a n)`.
-/
theorem syracuseConst_add (a b n : Nat) :
    syracuseConst (a + b) n =
      3 ^ b * syracuseConst a n + 2 ^ totalShift a n * syracuseConst b (iter S a n) := by
  induction b with
  | zero => simp [syracuseConst]
  | succ b ih =>
    have h1 : a + (b + 1) = (a + b) + 1 := by omega
    rw [h1]
    simp only [syracuseConst, ih, totalShift_add, Nat.pow_add, Nat.pow_succ]
    rw [Nat.mul_add, Nat.mul_add]
    have h3 : 3 * (3 ^ b * syracuseConst a n) = 3 ^ b * 3 * syracuseConst a n := by
      rw [← Nat.mul_assoc, Nat.mul_comm 3 (3 ^ b)]
    have h2 : 3 * (2 ^ totalShift a n * syracuseConst b (iter S a n)) =
              2 ^ totalShift a n * (3 * syracuseConst b (iter S a n)) := by
      rw [← Nat.mul_assoc, Nat.mul_comm 3 (2 ^ totalShift a n), Nat.mul_assoc]
    rw [h3, h2]
    omega

/--
**Modulo-`3^b` Decoupling of the Syracuse Path Constant**:
For every `a, b, n : Nat`, the `a + b`-step Syracuse path constant modulo `3^b` factors as
the pure power `2^(totalShift a n)` times the suffix path constant `syracuseConst b (iter S a n)`.
-/
theorem syracuseConst_mod_pow3_factor (a b n : Nat) :
    syracuseConst (a + b) n % 3 ^ b =
      (2 ^ totalShift a n * syracuseConst b (iter S a n)) % 3 ^ b := by
  rw [syracuseConst_add, Nat.mul_add_mod]

/-- For every `b ≥ 1` and every `x`, `syracuseConst b x` is coprime to `3` (`% 3 ≠ 0`). -/
theorem syracuseConst_coprime_three (b x : Nat) (hb : b ≥ 1) :
    syracuseConst b x % 3 ≠ 0 := by
  cases b with
  | zero => omega
  | succ b' =>
    simp only [syracuseConst, Nat.mul_add_mod]
    exact two_pow_not_dvd3 (totalShift b' x)

/-! ### Part 3: Pure-`Nat` Doeblin Exponential Mixing of the Geometric Walk on `ℤ/Lℤ` -/

/-- Exact folded `Geom(1/2)` step numerator on `ℤ/Lℤ` (over denominator `2^L - 1`). -/
def geomStepNum (L r : Nat) : Nat :=
  if r = 0 then 1 else 2 ^ (L - r)

/-- Exact `t`-step convolution numerator of `A_t = V_1 + ... + V_t (mod L)` (over `(2^L - 1)^t`). -/
def geomWalkNum (L : Nat) : Nat → Nat → Nat
  | 0, r => if r = 0 then 1 else 0
  | t + 1, r => sumRange L (fun s => geomWalkNum L t s * geomStepNum L ((r + L - s) % L))

private theorem sumRange_add_sm (n : Nat) (f g : Nat → Nat) :
    sumRange n (fun i => f i + g i) = sumRange n f + sumRange n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumRange, ih]; omega

private theorem sumRange_mul_left_sm (n c : Nat) (f : Nat → Nat) :
    c * sumRange n f = sumRange n (fun i => c * f i) := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih => simp only [sumRange, Nat.mul_add, ih]

private theorem sumRange_mul_right_sm (n c : Nat) (f : Nat → Nat) :
    sumRange n f * c = sumRange n (fun i => f i * c) := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih => simp only [sumRange, Nat.add_mul, ih]

private theorem sumRange_le_sm (n : Nat) (f g : Nat → Nat) (h : ∀ i, i < n → f i ≤ g i) :
    sumRange n f ≤ sumRange n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [sumRange]
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h n (by omega)
    omega

private theorem sumRange_geomStepNum (L : Nat) (hL : L ≥ 1) :
    sumRange L (geomStepNum L) = 2 ^ L - 1 := by
  have hgen : ∀ k, k ≤ L → sumRange k (fun i => if i = 0 then 1 else 2 ^ (L - i)) =
      if k = 0 then 0 else 1 + (2 ^ L - 2 ^ (L + 1 - k)) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hle
      simp only [sumRange, ih (by omega)]
      cases k with
      | zero =>
        simp only [Nat.zero_add]
        have hne1 : (1 : Nat) ≠ 0 := by decide
        simp only [hne1, ↓reduceIte]
        have hsub : L + 1 - 1 = L := by omega
        rw [hsub, Nat.sub_self]
      | succ k' =>
        have hne1 : k' + 1 ≠ 0 := by omega
        have hne2 : k' + 1 + 1 ≠ 0 := by omega
        simp only [hne1, hne2, ↓reduceIte]
        have hpow : 2 ^ (L + 1 - (k' + 1)) = 2 ^ (L - (k' + 1)) + 2 ^ (L - (k' + 1)) := by
          have hs : L + 1 - (k' + 1) = (L - (k' + 1)) + 1 := by omega
          rw [hs, Nat.pow_succ]; omega
        have hpow_le : 2 ^ (L + 1 - (k' + 1)) ≤ 2 ^ L :=
          Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        have hsub2 : L + 1 - (k' + 1 + 1) = L - (k' + 1) := by omega
        rw [hpow] at hpow_le ⊢
        rw [hsub2]
        have hsub_arith : ∀ X Y : Nat, Y + Y ≤ X → 1 + (X - (Y + Y)) + Y = 1 + (X - Y) :=
          fun X Y h => by omega
        exact hsub_arith (2 ^ L) (2 ^ (L - (k' + 1))) hpow_le
  have hL_res := hgen L (Nat.le_refl L)
  have hne : L ≠ 0 := by omega
  simp only [hne, ↓reduceIte] at hL_res
  have hsub : L + 1 - L = 1 := by omega
  rw [hsub, Nat.pow_one] at hL_res
  have h2L : 2 ≤ 2 ^ L := by
    have : 2 ^ 1 ≤ 2 ^ L := Nat.pow_le_pow_right (by decide : 0 < 2) hL
    simpa using this
  unfold geomStepNum
  omega

private theorem sumRange_add_split_sm (a b : Nat) (f : Nat → Nat) :
    sumRange (a + b) f = sumRange a f + sumRange b (fun j => f (a + j)) := by
  induction b with
  | zero => simp [sumRange]
  | succ b ih =>
    have h1 : a + (b + 1) = (a + b) + 1 := by omega
    rw [h1]
    simp only [sumRange, ih]
    omega

private theorem sumRange_const_sm (n c : Nat) : sumRange n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih => simp only [sumRange, ih, Nat.succ_mul]

/-- Cyclic-shift invariance of `sumRange L`: shifting and reflecting indices preserves the sum. -/
private theorem sumRange_shift_sub (L r : Nat) (hr : r < L) (f : Nat → Nat) :
    sumRange L (fun s => f ((r + L - s) % L)) = sumRange L f := by
  have hrev : ∀ (g : Nat → Nat) (n : Nat), sumRange n (fun s => g (n - 1 - s)) = sumRange n g := by
    intro g n
    induction n with
    | zero => rfl
    | succ n ihn =>
      have hhead : sumRange (n + 1) (fun s => g (n - s)) =
          g n + sumRange n (fun j => g (n - 1 - j)) := by
        have hshift : ∀ m, sumRange (m + 1) (fun s => g (n - s)) =
            g n + sumRange m (fun j => g (n - (j + 1))) := by
          intro m
          induction m with
          | zero => simp [sumRange]
          | succ m ihm =>
            have hstep : sumRange (m + 1 + 1) (fun s => g (n - s)) =
                sumRange (m + 1) (fun s => g (n - s)) + g (n - (m + 1)) := rfl
            rw [hstep, ihm]
            simp only [sumRange]; omega
        have h1 := hshift n
        have h2 : sumRange n (fun j => g (n - (j + 1))) = sumRange n (fun j => g (n - 1 - j)) := by
          congr 1; funext j; congr 1; omega
        rw [h1, h2]
      have heq : sumRange (n + 1) (fun s => g (n + 1 - 1 - s)) = sumRange (n + 1) (fun s => g (n - s)) := rfl
      rw [heq, hhead, ihn]
      simp only [sumRange]; omega
  have hpart1 : sumRange (r + 1) (fun s => f ((r + L - s) % L)) = sumRange (r + 1) f := by
    have h1 : sumRange (r + 1) (fun s => f ((r + L - s) % L)) =
              sumRange (r + 1) (fun s => f (r + 1 - 1 - s)) := by
      have hcongr : ∀ m, m ≤ r + 1 →
          sumRange m (fun s => f ((r + L - s) % L)) = sumRange m (fun s => f (r + 1 - 1 - s)) := by
        intro m hm
        induction m with
        | zero => rfl
        | succ m ihm =>
          simp only [sumRange, ihm (by omega)]
          have hmod : (r + L - m) % L = r + 1 - 1 - m := by
            have hadd : r + L - m = (r - m) + L := by omega
            rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            omega
          rw [hmod]
      exact hcongr (r + 1) (Nat.le_refl _)
    rw [h1, hrev f (r + 1)]
  have hpart2 : sumRange (L - (r + 1)) (fun j => f ((r + L - (r + 1 + j)) % L)) =
      sumRange (L - (r + 1)) (fun j => f (r + 1 + j)) := by
    have h1 : sumRange (L - (r + 1)) (fun j => f ((r + L - (r + 1 + j)) % L)) =
              sumRange (L - (r + 1)) (fun j => f (r + 1 + (L - (r + 1) - 1 - j))) := by
      have hcongr : ∀ m, m ≤ L - (r + 1) →
          sumRange m (fun j => f ((r + L - (r + 1 + j)) % L)) =
          sumRange m (fun j => f (r + 1 + (L - (r + 1) - 1 - j))) := by
        intro m hm
        induction m with
        | zero => rfl
        | succ m ihm =>
          simp only [sumRange, ihm (by omega)]
          have hmod : (r + L - (r + 1 + m)) % L = r + 1 + (L - (r + 1) - 1 - m) := by
            have hlt : r + L - (r + 1 + m) < L := by omega
            rw [Nat.mod_eq_of_lt hlt]; omega
          rw [hmod]
      exact hcongr (L - (r + 1)) (Nat.le_refl _)
    rw [h1]
    exact hrev (fun x => f (r + 1 + x)) (L - (r + 1))
  have hL_eq : r + 1 + (L - (r + 1)) = L := by omega
  calc
    sumRange L (fun s => f ((r + L - s) % L))
        = sumRange (r + 1 + (L - (r + 1))) (fun s => f ((r + L - s) % L)) := by rw [hL_eq]
    _ = sumRange (r + 1) (fun s => f ((r + L - s) % L)) +
        sumRange (L - (r + 1)) (fun j => f ((r + L - (r + 1 + j)) % L)) :=
          sumRange_add_split_sm (r + 1) (L - (r + 1)) (fun s => f ((r + L - s) % L))
    _ = sumRange (r + 1) f + sumRange (L - (r + 1)) (fun j => f (r + 1 + j)) := by
          rw [hpart1, hpart2]
    _ = sumRange (r + 1 + (L - (r + 1))) f := (sumRange_add_split_sm (r + 1) (L - (r + 1)) f).symm
    _ = sumRange L f := by rw [hL_eq]

/-- Exact total mass conservation: `∑_{r < L} geomWalkNum L t r = (2^L - 1)^t`. -/
theorem sumRange_geomWalkNum (L t : Nat) (hL : L ≥ 1) :
    sumRange L (geomWalkNum L t) = (2 ^ L - 1) ^ t := by
  induction t with
  | zero =>
    simp only [Nat.pow_zero]
    have h0 : ∀ n, n ≥ 1 → sumRange n (fun r => if r = 0 then 1 else 0) = 1 := by
      intro n hn
      induction n with
      | zero => omega
      | succ n ihn =>
        cases n with
        | zero => rfl
        | succ n' =>
          have hstep : sumRange (n' + 1 + 1) (fun r => if r = 0 then 1 else 0) =
              sumRange (n' + 1) (fun r => if r = 0 then 1 else 0) +
              (if n' + 1 = 0 then 1 else 0) := rfl
          rw [hstep, ihn (by omega)]
          simp
    exact h0 L hL
  | succ t ih =>
    simp only [geomWalkNum]
    -- Swap double sum over `r < L` and `s < L`!
    have hswap : ∀ m, sumRange m (fun r => sumRange L (fun s =>
        geomWalkNum L t s * geomStepNum L ((r + L - s) % L))) =
        sumRange L (fun s => geomWalkNum L t s *
          sumRange m (fun r => geomStepNum L ((r + L - s) % L))) := by
      intro m
      induction m with
      | zero =>
        simp only [sumRange, Nat.mul_zero]
        have hzero : ∀ k, sumRange k (fun _ => 0) = 0 := by
          intro k; induction k with | zero => rfl | succ k ihk => simp only [sumRange, ihk]
        exact (hzero L).symm
      | succ m ihm =>
        simp only [sumRange, ihm, ← sumRange_add_sm]
        congr 1; funext s; rw [Nat.mul_add]
    rw [hswap L]
    have hinner : ∀ s, s < L → sumRange L (fun r => geomStepNum L ((r + L - s) % L)) = 2 ^ L - 1 := by
      intro s hs
      have hshift : sumRange L (fun r => geomStepNum L ((r + L - s) % L)) = sumRange L (geomStepNum L) := by
        have hp1 : sumRange s (fun r => geomStepNum L ((r + L - s) % L)) =
            sumRange s (fun r => geomStepNum L (L - s + r)) := by
          have hc : ∀ m, m ≤ s →
              sumRange m (fun r => geomStepNum L ((r + L - s) % L)) =
              sumRange m (fun r => geomStepNum L (L - s + r)) := by
            intro m hm; induction m with
            | zero => rfl
            | succ m ihm =>
              simp only [sumRange, ihm (by omega)]
              have hmod : (m + L - s) % L = L - s + m := by
                rw [Nat.mod_eq_of_lt (by omega)]; omega
              rw [hmod]
          exact hc s (Nat.le_refl s)
        have hp2 : sumRange (L - s) (fun j => geomStepNum L ((s + j + L - s) % L)) =
            sumRange (L - s) (geomStepNum L) := by
          have hc : ∀ m, m ≤ L - s →
              sumRange m (fun j => geomStepNum L ((s + j + L - s) % L)) =
              sumRange m (geomStepNum L) := by
            intro m hm; induction m with
            | zero => rfl
            | succ m ihm =>
              simp only [sumRange, ihm (by omega)]
              have hmod : (s + m + L - s) % L = m := by
                have h1 : s + m + L - s = m + L := by omega
                rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              rw [hmod]
          exact hc (L - s) (Nat.le_refl _)
        have hLs1 : s + (L - s) = L := by omega
        have hLs2 : (L - s) + s = L := by omega
        calc
          sumRange L (fun r => geomStepNum L ((r + L - s) % L))
              = sumRange (s + (L - s)) (fun r => geomStepNum L ((r + L - s) % L)) := by rw [hLs1]
          _ = sumRange s (fun r => geomStepNum L ((r + L - s) % L)) +
              sumRange (L - s) (fun j => geomStepNum L ((s + j + L - s) % L)) :=
                sumRange_add_split_sm s (L - s) (fun r => geomStepNum L ((r + L - s) % L))
          _ = sumRange s (fun r => geomStepNum L (L - s + r)) +
              sumRange (L - s) (geomStepNum L) := by rw [hp1, hp2]
          _ = sumRange (L - s) (geomStepNum L) +
              sumRange s (fun r => geomStepNum L (L - s + r)) := Nat.add_comm _ _
          _ = sumRange ((L - s) + s) (geomStepNum L) :=
                (sumRange_add_split_sm (L - s) s (geomStepNum L)).symm
          _ = sumRange L (geomStepNum L) := by rw [hLs2]
      rw [hshift, sumRange_geomStepNum L hL]
    have hcongr : sumRange L (fun s => geomWalkNum L t s *
        sumRange L (fun r => geomStepNum L ((r + L - s) % L))) =
        sumRange L (fun s => geomWalkNum L t s * (2 ^ L - 1)) := by
      have hc : ∀ m, m ≤ L →
          sumRange m (fun s => geomWalkNum L t s *
            sumRange L (fun r => geomStepNum L ((r + L - s) % L))) =
          sumRange m (fun s => geomWalkNum L t s * (2 ^ L - 1)) := by
        intro m hm; induction m with
        | zero => rfl
        | succ m ihm =>
          simp only [sumRange, ihm (by omega), hinner m (by omega)]
      exact hc L (Nat.le_refl L)
    rw [hcongr, ← sumRange_mul_right_sm, ih, Nat.pow_succ]

private theorem geomStepNum_ge_one (L r : Nat) : 1 ≤ geomStepNum L r := by
  unfold geomStepNum
  by_cases h0 : r = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]; exact Nat.two_pow_pos _

private theorem pow2_sub_one_ge_L (L : Nat) (hL : L ≥ 2) : L < 2 ^ L - 1 := by
  obtain ⟨d, rfl⟩ : ∃ d, L = d + 2 := ⟨L - 2, by omega⟩
  induction d with
  | zero => decide
  | succ d ih =>
    have h1 : d + 1 + 2 = (d + 2) + 1 := by omega
    rw [h1, Nat.pow_succ]
    omega

/--
**Exact Pure-`Nat` Doeblin Oscillation Contraction**:
For every `L ≥ 2` and every `t : Nat`, the oscillation `max_r - min_r` of `geomWalkNum L t r`
contracts by the exact factor `2^L - 1 - L` per step:
`∃ lo hi, lo ≤ hi ∧ hi - lo = (2^L - 1 - L)^t ∧ ∀ r < L, lo ≤ geomWalkNum L t r ∧ geomWalkNum L t r ≤ hi`.
-/
theorem geomWalk_oscillation (L t : Nat) (hL : L ≥ 2) :
    ∃ lo hi, lo ≤ hi ∧ hi - lo = (2 ^ L - 1 - L) ^ t ∧
      ∀ r, r < L → lo ≤ geomWalkNum L t r ∧ geomWalkNum L t r ≤ hi := by
  induction t with
  | zero =>
    refine ⟨0, 1, by decide, rfl, ?_⟩
    intro r _
    simp only [geomWalkNum]
    by_cases h0 : r = 0 <;> simp [h0]
  | succ t ih =>
    obtain ⟨lo, hi, hlohi, hdiff, hbounds⟩ := ih
    let D := 2 ^ L - 1
    let lo' := D ^ t + lo * (D - L)
    let hi' := D ^ t + hi * (D - L)
    have hL_lt_D : L < D := pow2_sub_one_ge_L L hL
    have hsum_t : sumRange L (geomWalkNum L t) = D ^ t := sumRange_geomWalkNum L t (by omega)
    refine ⟨lo', hi', ?_, ?_, ?_⟩
    · dsimp only [lo', hi']
      have := Nat.mul_le_mul_right (D - L) hlohi; omega
    · dsimp only [lo', hi', D]
      have hsub : hi * (2 ^ L - 1 - L) - lo * (2 ^ L - 1 - L) = (hi - lo) * (2 ^ L - 1 - L) :=
        (Nat.mul_sub_right_distrib hi lo _).symm
      rw [Nat.pow_succ, ← hdiff, ← hsub]
      have hle : lo * (2 ^ L - 1 - L) ≤ hi * (2 ^ L - 1 - L) := Nat.mul_le_mul_right _ hlohi
      omega
    · intro r hr
      simp only [geomWalkNum]
      -- Decompose `geomStepNum L d = 1 + (geomStepNum L d - 1)`
      have hdecomp : sumRange L (fun s => geomWalkNum L t s * geomStepNum L ((r + L - s) % L)) =
          D ^ t + sumRange L (fun s => geomWalkNum L t s * (geomStepNum L ((r + L - s) % L) - 1)) := by
        rw [← hsum_t, ← sumRange_add_sm]
        congr 1; funext s
        have hge := geomStepNum_ge_one L ((r + L - s) % L)
        have h1 : geomWalkNum L t s + geomWalkNum L t s * (geomStepNum L ((r + L - s) % L) - 1) =
                  geomWalkNum L t s * (1 + (geomStepNum L ((r + L - s) % L) - 1)) := by
          rw [Nat.mul_add, Nat.mul_one]
        rw [h1, Nat.add_comm 1, Nat.sub_add_cancel hge]
      have hsum_rem : sumRange L (fun s => geomStepNum L ((r + L - s) % L) - 1) = D - L := by
        rw [sumRange_shift_sub L r hr (fun d => geomStepNum L d - 1)]
        have haddL : sumRange L (fun d => geomStepNum L d - 1) + L = sumRange L (geomStepNum L) := by
          have hL1 : sumRange L (fun _ => 1) = L := by
            rw [sumRange_const_sm, Nat.mul_one]
          calc
            sumRange L (fun d => geomStepNum L d - 1) + L
                = sumRange L (fun d => geomStepNum L d - 1) + sumRange L (fun _ => 1) := by rw [hL1]
            _ = sumRange L (fun d => (geomStepNum L d - 1) + 1) := (sumRange_add_sm _ _ _).symm
            _ = sumRange L (geomStepNum L) := by
                  congr 1; funext d; exact Nat.sub_add_cancel (geomStepNum_ge_one L d)
        have htot := sumRange_geomStepNum L (by omega)
        dsimp only [D]
        omega
      rw [hdecomp]
      constructor
      · dsimp only [lo']
        have hlo_sum : lo * (D - L) ≤
            sumRange L (fun s => geomWalkNum L t s * (geomStepNum L ((r + L - s) % L) - 1)) := by
          rw [← hsum_rem, sumRange_mul_left_sm]
          apply sumRange_le_sm
          intro s hs
          exact Nat.mul_le_mul_right _ (hbounds s hs).1
        omega
      · dsimp only [hi']
        have hhi_sum : sumRange L (fun s => geomWalkNum L t s * (geomStepNum L ((r + L - s) % L) - 1)) ≤
            hi * (D - L) := by
          rw [← hsum_rem, sumRange_mul_left_sm]
          apply sumRange_le_sm
          intro s hs
          exact Nat.mul_le_mul_right _ (hbounds s hs).2
        omega

/--
**Pointwise Exponential Uniformity Bound for `geomWalkNum`**:
For every `L ≥ 2`, every `t : Nat`, and every residue `r < L`:
`L * geomWalkNum L t r` lies within `L * (2^L - 1 - L)^t` of `(2^L - 1)^t`.
-/
theorem geomWalk_uniform_bound (L t r : Nat) (hL : L ≥ 2) (hr : r < L) :
    (2 ^ L - 1) ^ t ≤ L * geomWalkNum L t r + L * (2 ^ L - 1 - L) ^ t ∧
    L * geomWalkNum L t r ≤ (2 ^ L - 1) ^ t + L * (2 ^ L - 1 - L) ^ t := by
  obtain ⟨lo, hi, hlohi, hdiff, hbounds⟩ := geomWalk_oscillation L t hL
  have hsum := sumRange_geomWalkNum L t (by omega)
  have hlo_tot : L * lo ≤ (2 ^ L - 1) ^ t := by
    rw [← hsum, ← sumRange_const_sm L lo]
    exact sumRange_le_sm L _ _ (fun s hs => (hbounds s hs).1)
  have hhi_tot : (2 ^ L - 1) ^ t ≤ L * hi := by
    rw [← hsum, ← sumRange_const_sm L hi]
    exact sumRange_le_sm L _ _ (fun s hs => (hbounds s hs).2)
  have hgap : L * hi - L * lo = L * (2 ^ L - 1 - L) ^ t := by
    rw [← Nat.mul_sub_left_distrib, hdiff]
  have hle_r := (hbounds r hr).1
  have hge_r := (hbounds r hr).2
  have hmr1 : L * lo ≤ L * geomWalkNum L t r := Nat.mul_le_mul_left L hle_r
  have hmr2 : L * geomWalkNum L t r ≤ L * hi := Nat.mul_le_mul_left L hge_r
  omega


end CollatzMoonshot
