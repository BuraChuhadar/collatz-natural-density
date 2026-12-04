import CollatzMoonshot.Basic

/-!
# CollatzMoonshot.ParityTransducer

Treats `k` iterations of the shortcut Collatz map `T` as a 2-adic binary stream
transducer consuming the lowest `k` bits of `n` and emitting a `k`-bit branch trace
(`parityVec k n`).

Key theorems proven completely (zero `sorry`):
1. `affine_orbit_eq`: `2^k * T^[k] n = 3^(oddCount k n) * n + pathConst k n`.
2. `shift_locality`: `T^[k] (n + q * 2^k) = T^[k] n + q * 3^(oddCount k n)` and
   invariance of `parityVec`, `oddCount`, `pathConst` modulo `2^k`.
3. `parityVec_inj_mod` & `parityVec_invertParity` & `invertParity_parityVec`:
   **Terras's Fundamental 2-Adic Bijection** — a constructive, executable bijection
   between `Fin (2^k)` (residues mod `2^k`) and `{0, 1}^k` (`k`-bit parity vectors).
-/

namespace CollatzMoonshot

/-- The parity bit of `n`: `true` if odd, `false` if even. -/
def parityBit (n : Nat) : Bool :=
  decide (n % 2 = 1)

/-- The `k`-step parity vector (branch trace) of `n` under `T`. -/
def parityVec : Nat → Nat → List Bool
  | 0, _ => []
  | k + 1, n => parityVec k n ++ [parityBit (iter T k n)]

/-- Number of odd steps among the first `k` iterations of `T` starting at `n`. -/
def oddCount : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => oddCount k n + if iter T k n % 2 = 1 then 1 else 0

/--
The exact integer path constant `R_k(n)` in the affine orbit identity:
`2^k * T^[k] n = 3^(oddCount k n) * n + pathConst k n`.
-/
def pathConst : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n =>
    if iter T k n % 2 = 1 then 3 * pathConst k n + 2 ^ k else pathConst k n

/-- Pure count of `true` bits in a parity vector. -/
def onesCount : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + onesCount bs

/-- Pure path constant reconstructed directly from a parity vector `bs`. -/
def pathConstOfVecAux : Nat → Nat → List Bool → Nat
  | _, acc, [] => acc
  | k, acc, b :: bs =>
    let acc' := if b then 3 * acc + 2 ^ k else acc
    pathConstOfVecAux (k + 1) acc' bs

def pathConstOfVec (bs : List Bool) : Nat :=
  pathConstOfVecAux 0 0 bs

/-! ### Helper Lemmas -/

theorem parityBit_true_iff (n : Nat) : parityBit n = true ↔ n % 2 = 1 := by
  simp [parityBit]

theorem parityBit_false_iff (n : Nat) : parityBit n = false ↔ n % 2 = 0 := by
  unfold parityBit
  by_cases h : n % 2 = 1 <;> simp [h] <;> omega

theorem parityVec_length (k n : Nat) : (parityVec k n).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [parityVec, ih]

theorem pow_three_odd (c : Nat) : 3 ^ c % 2 = 1 := by
  induction c with
  | zero => rfl
  | succ c ih =>
    rw [Nat.pow_succ]
    omega

theorem onesCount_append (xs ys : List Bool) :
    onesCount (xs ++ ys) = onesCount xs + onesCount ys := by
  induction xs with
  | nil => simp [onesCount]
  | cons b xs ih =>
    simp [onesCount, ih]
    omega

theorem oddCount_eq_onesCount (k n : Nat) :
    oddCount k n = onesCount (parityVec k n) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [oddCount, parityVec, onesCount_append, ih, onesCount, Nat.add_zero]
    unfold parityBit
    by_cases h : iter T k n % 2 = 1 <;> simp [h]

theorem pathConstOfVecAux_append (k acc : Nat) (xs ys : List Bool) :
    pathConstOfVecAux k acc (xs ++ ys) =
    pathConstOfVecAux (k + xs.length) (pathConstOfVecAux k acc xs) ys := by
  induction xs generalizing k acc with
  | nil => simp [pathConstOfVecAux]
  | cons b xs ih =>
    simp only [List.cons_append, pathConstOfVecAux, List.length_cons]
    rw [ih (k + 1)]
    have : k + 1 + xs.length = k + (xs.length + 1) := by omega
    rw [this]

theorem pathConst_eq_pathConstOfVec (k n : Nat) :
    pathConst k n = pathConstOfVec (parityVec k n) := by
  unfold pathConstOfVec
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [parityVec, pathConstOfVecAux_append, Nat.zero_add, parityVec_length]
    rw [← ih]
    simp only [pathConstOfVecAux, pathConst]
    unfold parityBit
    by_cases h : iter T k n % 2 = 1 <;> simp [h]

/-! ### Exact Affine Orbit Equation -/

/--
**Exact Affine Orbit Equation (Böhm–Sontacchi / Terras)**:
For all `k, n : Nat`:
`2^k * T^[k] n = 3^(oddCount k n) * n + pathConst k n`.
-/
theorem affine_orbit_eq (k n : Nat) :
    2 ^ k * iter T k n = 3 ^ oddCount k n * n + pathConst k n := by
  induction k with
  | zero => simp [iter, oddCount, pathConst]
  | succ k ih =>
    rw [iter_succ_right, oddCount, pathConst]
    by_cases h : iter T k n % 2 = 1
    · simp only [h, ↓reduceIte]
      rw [T_odd h, Nat.pow_succ, Nat.pow_succ]
      have h2x : 2 * ((3 * iter T k n + 1) / 2) = 3 * iter T k n + 1 := by omega
      calc
        2 ^ k * 2 * ((3 * iter T k n + 1) / 2)
            = 2 ^ k * (2 * ((3 * iter T k n + 1) / 2)) := by rw [Nat.mul_assoc]
        _ = 2 ^ k * (3 * iter T k n + 1) := by rw [h2x]
        _ = 3 * (2 ^ k * iter T k n) + 2 ^ k := by
            rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm (2 ^ k) 3, Nat.mul_assoc]
        _ = 3 * (3 ^ oddCount k n * n + pathConst k n) + 2 ^ k := by rw [ih]
        _ = 3 ^ oddCount k n * 3 * n + (3 * pathConst k n + 2 ^ k) := by
            rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 3 (3 ^ oddCount k n), Nat.add_assoc]
    · have heven : iter T k n % 2 = 0 := by omega
      simp only [h, ↓reduceIte, Nat.add_zero]
      rw [T_even heven, Nat.pow_succ]
      have h2x : 2 * (iter T k n / 2) = iter T k n := by omega
      calc
        2 ^ k * 2 * (iter T k n / 2)
            = 2 ^ k * (2 * (iter T k n / 2)) := by rw [Nat.mul_assoc]
        _ = 2 ^ k * iter T k n := by rw [h2x]
        _ = 3 ^ oddCount k n * n + pathConst k n := ih

/-! ### Finite-Horizon Locality (Shift Theorem) -/

/--
**Shift Locality Theorem**:
Adding any multiple `q * 2^k` to `n` preserves the first `k` parity bits, `oddCount`,
and `pathConst`, and shifts `T^[k] n` linearly by `q * 3^(oddCount k n)`.
-/
theorem shift_locality (k n q : Nat) :
    parityVec k (n + q * 2 ^ k) = parityVec k n ∧
    oddCount k (n + q * 2 ^ k) = oddCount k n ∧
    pathConst k (n + q * 2 ^ k) = pathConst k n ∧
    iter T k (n + q * 2 ^ k) = iter T k n + q * 3 ^ oddCount k n := by
  induction k generalizing q with
  | zero =>
    simp [parityVec, oddCount, pathConst, iter]
  | succ k ih =>
    have hrewrite : n + q * 2 ^ (k + 1) = n + (2 * q) * 2 ^ k := by
      rw [Nat.pow_succ]
      have : q * (2 ^ k * 2) = 2 * q * 2 ^ k := by
        calc
          q * (2 ^ k * 2) = q * (2 * 2 ^ k) := by rw [Nat.mul_comm (2 ^ k) 2]
          _ = (q * 2) * 2 ^ k := by rw [Nat.mul_assoc]
          _ = (2 * q) * 2 ^ k := by rw [Nat.mul_comm q 2]
      rw [this]
    have hprev := ih (2 * q)
    rw [← hrewrite] at hprev
    rcases hprev with ⟨hpv, hoc, hpc, hit⟩
    have hpar_eq : iter T k (n + q * 2 ^ (k + 1)) % 2 = iter T k n % 2 := by
      rw [hit]
      have h2q : 2 * q * 3 ^ oddCount k n = 2 * (q * 3 ^ oddCount k n) := by
        rw [Nat.mul_assoc]
      rw [h2q]
      omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [parityVec, hpv, parityBit, hpar_eq]
    · simp only [oddCount, hoc, hpar_eq]
    · simp only [pathConst, hpc, hpar_eq]
    · rw [iter_succ_right, iter_succ_right, hit, oddCount]
      have h2q : 2 * q * 3 ^ oddCount k n = 2 * (q * 3 ^ oddCount k n) :=
        Nat.mul_assoc 2 q (3 ^ oddCount k n)
      by_cases hodd : iter T k n % 2 = 1
      · have hodd' : (iter T k n + 2 * q * 3 ^ oddCount k n) % 2 = 1 := by rw [h2q]; omega
        simp only [hodd, ↓reduceIte]
        rw [T_odd hodd', T_odd hodd, Nat.pow_succ]
        have hstep : 3 * (iter T k n + 2 * q * 3 ^ oddCount k n) + 1 =
            (3 * iter T k n + 1) + 2 * (q * (3 ^ oddCount k n * 3)) := by
          have h1 : 3 * (2 * q * 3 ^ oddCount k n) = 2 * (q * (3 ^ oddCount k n * 3)) := by
            calc
              3 * (2 * q * 3 ^ oddCount k n) = 3 * (2 * (q * 3 ^ oddCount k n)) := by rw [Nat.mul_assoc]
              _ = (3 * 2) * (q * 3 ^ oddCount k n) := by rw [← Nat.mul_assoc]
              _ = (2 * 3) * (q * 3 ^ oddCount k n) := by rw [Nat.mul_comm 3 2]
              _ = 2 * (3 * (q * 3 ^ oddCount k n)) := by rw [Nat.mul_assoc]
              _ = 2 * (q * (3 ^ oddCount k n * 3)) := by
                  congr 1
                  calc
                    3 * (q * 3 ^ oddCount k n) = (3 * q) * 3 ^ oddCount k n := by rw [← Nat.mul_assoc]
                    _ = (q * 3) * 3 ^ oddCount k n := by rw [Nat.mul_comm 3 q]
                    _ = q * (3 * 3 ^ oddCount k n) := by rw [Nat.mul_assoc]
                    _ = q * (3 ^ oddCount k n * 3) := by rw [Nat.mul_comm 3 (3 ^ oddCount k n)]
          rw [Nat.mul_add, h1]
          omega
        rw [hstep]
        omega
      · have heven : iter T k n % 2 = 0 := by omega
        have heven' : (iter T k n + 2 * q * 3 ^ oddCount k n) % 2 = 0 := by rw [h2q]; omega
        simp only [hodd, ↓reduceIte, Nat.add_zero]
        rw [T_even heven', T_even heven, h2q]
        omega

theorem iter_T_shift (k n q : Nat) :
    iter T k (n + q * 2 ^ k) = iter T k n + q * 3 ^ oddCount k n :=
  (shift_locality k n q).2.2.2

theorem parityVec_shift (k n q : Nat) :
    parityVec k (n + q * 2 ^ k) = parityVec k n :=
  (shift_locality k n q).1

theorem oddCount_shift (k n q : Nat) :
    oddCount k (n + q * 2 ^ k) = oddCount k n :=
  (shift_locality k n q).2.1

theorem pathConst_shift (k n q : Nat) :
    pathConst k (n + q * 2 ^ k) = pathConst k n :=
  (shift_locality k n q).2.2.1

/-- `parityVec k n` depends only on `n % 2^k`. -/
theorem parityVec_mod (k n : Nat) :
    parityVec k (n % 2 ^ k) = parityVec k n := by
  have hdiv : n % 2 ^ k + (n / 2 ^ k) * 2 ^ k = n := by
    have := Nat.div_add_mod n (2 ^ k)
    rw [Nat.mul_comm] at this
    omega
  have := parityVec_shift k (n % 2 ^ k) (n / 2 ^ k)
  rw [hdiv] at this
  exact this.symm

theorem oddCount_mod (k n : Nat) :
    oddCount k (n % 2 ^ k) = oddCount k n := by
  have hdiv : n % 2 ^ k + (n / 2 ^ k) * 2 ^ k = n := by
    have := Nat.div_add_mod n (2 ^ k)
    rw [Nat.mul_comm] at this
    omega
  have := oddCount_shift k (n % 2 ^ k) (n / 2 ^ k)
  rw [hdiv] at this
  exact this.symm

/-! ### Terras's 2-Adic Parity-Vector Bijection -/

/--
**Parity-Bit Flip Lemma**:
Adding `2^k` to `n` preserves the first `k` parity bits and *always flips* the `k`-th
parity bit, because `3^(oddCount k n)` is odd.
-/
theorem parityBit_flip_at_pow2 (k n : Nat) :
    parityBit (iter T k (n + 2 ^ k)) = !(parityBit (iter T k n)) := by
  have hshift := iter_T_shift k n 1
  rw [Nat.one_mul] at hshift
  rw [hshift]
  have h3odd := pow_three_odd (oddCount k n)
  unfold parityBit
  by_cases h : iter T k n % 2 = 1
  · have h' : (iter T k n + 3 ^ oddCount k n) % 2 = 0 := by omega
    have hneq : ¬ ((iter T k n + 3 ^ oddCount k n) % 2 = 1) := by omega
    simp [h, hneq]
  · have h0 : iter T k n % 2 = 0 := by omega
    have h' : (iter T k n + 3 ^ oddCount k n) % 2 = 1 := by omega
    simp [h, h']

/--
**Injectivity Modulo `2^k` (Terras 1976)**:
If two integers `n, m` have the same `k`-step parity vector, then `n ≡ m (mod 2^k)`.
-/
theorem parityVec_inj_mod (k n m : Nat) (h : parityVec k n = parityVec k m) :
    n % 2 ^ k = m % 2 ^ k := by
  induction k with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    simp only [parityVec] at h
    have hlen : (parityVec k n).length = (parityVec k m).length := by
      rw [parityVec_length, parityVec_length]
    have ⟨hpref, hlast⟩ := List.append_inj h hlen
    have hbit : parityBit (iter T k n) = parityBit (iter T k m) := by
      simpa using hlast
    have hmodk : n % 2 ^ k = m % 2 ^ k := ih hpref
    -- Helper: x % 2^(k+1) is either x % 2^k or x % 2^k + 2^k
    have hdecomp : ∀ x, x % 2 ^ (k + 1) = x % 2 ^ k ∨ x % 2 ^ (k + 1) = x % 2 ^ k + 2 ^ k := by
      intro x
      have hpow_pos : 0 < 2 ^ k := Nat.two_pow_pos k
      rw [Nat.pow_succ]
      have h1 : x % (2 ^ k * 2) % 2 ^ k = x % 2 ^ k := Nat.mod_mul_right_mod x (2 ^ k) 2
      have h2 : x % (2 ^ k * 2) < 2 ^ k * 2 := Nat.mod_lt x (by omega)
      have hdiv := Nat.div_add_mod (x % (2 ^ k * 2)) (2 ^ k)
      rw [h1] at hdiv
      have hq : x % (2 ^ k * 2) / 2 ^ k < 2 := Nat.div_lt_of_lt_mul h2
      have hq01 : x % (2 ^ k * 2) / 2 ^ k = 0 ∨ x % (2 ^ k * 2) / 2 ^ k = 1 := by
        generalize x % (2 ^ k * 2) / 2 ^ k = q at hq
        omega
      rcases hq01 with hq0 | hq1
      · left; rw [hq0] at hdiv; simpa using hdiv.symm
      · right; rw [hq1] at hdiv; simp only [Nat.mul_one] at hdiv; omega
    have hn_decomp := hdecomp n
    have hm_decomp := hdecomp m
    -- Relate parityBit at n to parityBit at n % 2^(k+1)
    have hbit_mod : ∀ x, parityBit (iter T k (x % 2 ^ (k + 1))) = parityBit (iter T k x) := by
      intro x
      have hx := parityVec_mod (k + 1) x
      simp only [parityVec] at hx
      have hlenx : (parityVec k (x % 2 ^ (k + 1))).length = (parityVec k x).length := by
        rw [parityVec_length, parityVec_length]
      have hlastx := (List.append_inj hx hlenx).2
      simpa using hlastx
    have hbit' : parityBit (iter T k (n % 2 ^ (k + 1))) =
                 parityBit (iter T k (m % 2 ^ (k + 1))) := by
      rw [hbit_mod n, hbit_mod m, hbit]
    rcases hn_decomp with hn0 | hn1 <;> rcases hm_decomp with hm0 | hm1
    · rw [hn0, hm0, hmodk]
    · rw [hn0, hm1, ← hmodk, parityBit_flip_at_pow2] at hbit'
      cases hval : parityBit (iter T k (n % 2 ^ k)) <;> simp [hval] at hbit'
    · rw [hn1, hm0, hmodk, parityBit_flip_at_pow2] at hbit'
      cases hval : parityBit (iter T k (m % 2 ^ k)) <;> simp [hval] at hbit'
    · rw [hn1, hm1, hmodk]

/--
Constructive bit-by-bit inverse of the Collatz parity transducer:
given any target branch trace `bs : List Bool`, synthesizes the unique residue
`r < 2^bs.length` whose first `bs.length` parity bits equal `bs`.
-/
def invertParityAux : Nat → Nat → List Bool → Nat
  | _, r, [] => r
  | k, r, b :: rest =>
    let r' := if parityBit (iter T k r) = b then r else r + 2 ^ k
    invertParityAux (k + 1) r' rest

def invertParity (bs : List Bool) : Nat :=
  invertParityAux 0 0 bs

private theorem invertParityAux_spec (k r : Nat) (bs : List Bool) (hr : r < 2 ^ k) :
    invertParityAux k r bs < 2 ^ (k + bs.length) ∧
    parityVec (k + bs.length) (invertParityAux k r bs) = parityVec k r ++ bs := by
  induction bs generalizing k r with
  | nil =>
    simp [invertParityAux, hr]
  | cons b rest ih =>
    simp only [invertParityAux, List.length_cons]
    let r' := if parityBit (iter T k r) = b then r else r + 2 ^ k
    have hr'_lt : r' < 2 ^ (k + 1) := by
      dsimp only [r']
      rw [Nat.pow_succ]
      split <;> omega
    have hr'_pv : parityVec (k + 1) r' = parityVec k r ++ [b] := by
      dsimp only [r']
      by_cases hb : parityBit (iter T k r) = b
      · simp only [hb, ↓reduceIte, parityVec]
      · simp only [hb, ↓reduceIte, parityVec]
        have hpref : parityVec k (r + 2 ^ k) = parityVec k r := by
          have := parityVec_shift k r 1
          simpa using this
        have hflip : parityBit (iter T k (r + 2 ^ k)) = b := by
          rw [parityBit_flip_at_pow2]
          cases hcur : parityBit (iter T k r) <;> cases b <;> simp_all
        rw [hpref, hflip]
    have ⟨hlt, hpv⟩ := ih (k + 1) r' hr'_lt
    have hidx : k + 1 + rest.length = k + (rest.length + 1) := by omega
    rw [hidx] at hlt hpv
    refine ⟨hlt, ?_⟩
    rw [hpv, hr'_pv, List.append_assoc]
    rfl

/-- **Surjectivity of the Parity Transducer**: `invertParity bs` produces exact trace `bs`. -/
theorem parityVec_invertParity (bs : List Bool) :
    parityVec bs.length (invertParity bs) = bs := by
  have h := (invertParityAux_spec 0 0 bs (by decide)).2
  simpa [invertParity, parityVec] using h

/-- `invertParity bs` always lies in `0 .. 2^bs.length - 1`. -/
theorem invertParity_lt (bs : List Bool) :
    invertParity bs < 2 ^ bs.length := by
  have h := (invertParityAux_spec 0 0 bs (by decide)).1
  simpa [invertParity] using h

/-- **Left Inverse**: inverting the `k`-step parity trace of `n` recovers `n % 2^k`. -/
theorem invertParity_parityVec (k n : Nat) :
    invertParity (parityVec k n) = n % 2 ^ k := by
  have hlen : (parityVec k n).length = k := parityVec_length k n
  have hpv := parityVec_invertParity (parityVec k n)
  rw [hlen] at hpv
  have hinj := parityVec_inj_mod k (invertParity (parityVec k n)) n hpv
  have hlt := invertParity_lt (parityVec k n)
  rw [hlen] at hlt
  rw [Nat.mod_eq_of_lt hlt] at hinj
  exact hinj

end CollatzMoonshot
