import Mathlib

/-!
# Toward full addability of the Weyl algebra A₁(K): foundations

Wehrung (arXiv 2405.08364, Forum Math. 37 (2025), §9) asks whether the pair `(x², y)` is summable
in the Weyl algebra `A₁(ℚ)`, i.e. whether every map `f : A₁(ℚ) → S` into a unital ring with
`f (a * b) = f a * f b` and `f (1 + a) = 1 + f a` satisfies `f (x² + y) = f (x²) + f y`.

We prove the stronger, coefficient-free statement: in ANY ring `R`, whenever `x * y = 1 + y * x`,
every such `f` satisfies `f (x ^ 2 + y) = f (x ^ 2) + f y`.  (Proof found by the agent team,
see `agy.md` Round 4, Theorem 1; this file is an independent formal check.)
-/

namespace Brachy

variable {R S : Type*} [Ring R] [Ring S]

/-- A brachymorphism: multiplicative and successor-preserving. -/
structure IsBrachy (f : R → S) : Prop where
  map_mul : ∀ a b, f (a * b) = f a * f b
  map_one_add : ∀ a, f (1 + a) = 1 + f a

namespace IsBrachy

variable {f : R → S} (hf : IsBrachy f)
include hf

theorem map_zero : f 0 = 0 := by
  have h1 := hf.map_mul 0 0
  have h2 := hf.map_one_add 0
  have h4 := hf.map_mul 0 1
  rw [mul_zero] at h1
  rw [add_zero] at h2
  rw [mul_one, h2, mul_add, mul_one, ← h1] at h4
  calc f 0 = (f 0 + f 0) - f 0 := by abel
    _ = f 0 - f 0 := by rw [← h4]
    _ = 0 := sub_self _

theorem map_add_one (a : R) : f (a + 1) = f a + 1 := by
  rw [add_comm, hf.map_one_add, add_comm]

theorem map_sub_one (a : R) : f (a - 1) = f a - 1 := by
  have h := hf.map_add_one (a - 1)
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

theorem map_add_nat (a : R) (n : ℕ) : f (a + n) = f a + n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := hf.map_add_one (a + n)
    rw [ih] at h
    push_cast
    rw [← add_assoc, h, ← add_assoc]

theorem map_sub_nat (a : R) (n : ℕ) : f (a - n) = f a - n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := hf.map_sub_one (a - n)
    rw [ih] at h
    push_cast
    rw [← sub_sub, h, ← sub_sub]

theorem map_two_add (a : R) : f (2 + a) = 2 + f a := by
  have h := hf.map_add_nat a 2
  push_cast at h
  rw [add_comm (2 : R) a, h, add_comm]

theorem map_sub_two (a : R) : f (a - 2) = f a - 2 := by
  have h := hf.map_sub_nat a 2
  push_cast at h
  exact h

theorem comm_rel {a b : R} (hab : a * b = 1 + b * a) : f a * f b - f b * f a - 1 = 0 := by
  have h := congrArg f hab
  simp only [hf.map_mul, hf.map_one_add] at h
  rw [h]; abel

theorem map_one : f 1 = 1 := by
  have h := hf.map_one_add 0
  rwa [add_zero, hf.map_zero, add_zero] at h

theorem map_neg_one : f (-1) = -1 := by
  have h := hf.map_one_add (-1)
  rw [add_neg_cancel, hf.map_zero] at h
  calc f (-1) = (1 + f (-1)) - 1 := by abel
    _ = -1 := by rw [← h]; abel

theorem map_neg (a : R) : f (-a) = -f a := by
  rw [neg_eq_neg_one_mul, hf.map_mul, hf.map_neg_one, neg_one_mul]

theorem map_natCast (n : ℕ) : f (n : R) = n := by
  have h := hf.map_add_nat 0 n
  rwa [zero_add, hf.map_zero, zero_add] at h

theorem map_pow (a : R) (n : ℕ) : f (a ^ n) = f a ^ n := by
  induction n with
  | zero => simp [hf.map_one]
  | succ n ih => rw [pow_succ, hf.map_mul, ih, pow_succ]

/-- Wehrung, Lemma `L:pq2Add`: if `x y x = x x y` then `(x, y)` is summable. -/
theorem map_add_of_xyx (x y : R) (h : x * y * x = x * x * y) : f (x + y) = f x + f y := by
  have hE : x * x * y - x * y * x = 0 := by rw [h, sub_self]
  -- three identities in R (z = x + y)
  have r1 : (1 + x * (x + y)) * (1 + y * (x + y)) = 1 + (1 + x * y) * ((x + y) * (x + y)) := by
    rw [← sub_eq_zero]
    have e : (1 + x * (x + y)) * (1 + y * (x + y)) - (1 + (1 + x * y) * ((x + y) * (x + y)))
        = (x * x * y - x * y * x) * (x + y) := by noncomm_ring
    rw [e, hE, zero_mul]
  have r2 : (1 + x * (1 + (x + y))) * (1 + (1 + y) * (1 + (x + y)))
      = 1 + (1 + x * (1 + y)) * ((1 + (x + y)) * (1 + (x + y))) := by
    rw [← sub_eq_zero]
    have e : (1 + x * (1 + (x + y))) * (1 + (1 + y) * (1 + (x + y)))
          - (1 + (1 + x * (1 + y)) * ((1 + (x + y)) * (1 + (x + y))))
        = (x * x * y - x * y * x) * (1 + (x + y)) := by noncomm_ring
    rw [e, hE, zero_mul]
  have r3 : x * (x + y) * y = x * y * (x + y) := by
    rw [← sub_eq_zero]
    have e : x * (x + y) * y - x * y * (x + y) = x * x * y - x * y * x := by noncomm_ring
    rw [e, hE]
  have s1 := congrArg f r1
  have s2 := congrArg f r2
  have s3 := congrArg f r3
  simp only [hf.map_mul, hf.map_one_add] at s1 s2 s3
  set X := f x
  set Y := f y
  set Z := f (x + y)
  have k1 : (X + Y - Z) * Z = ((1 + X * Z) * (1 + Y * Z) - (1 + (1 + X * Y) * (Z * Z)))
      - (X * Z * Y - X * Y * Z) * Z := by noncomm_ring
  have k2 : (X + Y - Z) * (1 + Z) = ((1 + X * (1 + Z)) * (1 + (1 + Y) * (1 + Z))
        - (1 + (1 + X * (1 + Y)) * ((1 + Z) * (1 + Z))))
      - (X * (1 + Z) * (1 + Y) - X * (1 + Y) * (1 + Z)) * (1 + Z) := by noncomm_ring
  have s3' : X * (1 + Z) * (1 + Y) - X * (1 + Y) * (1 + Z) = 0 := by
    have e : X * (1 + Z) * (1 + Y) - X * (1 + Y) * (1 + Z) = X * Z * Y - X * Y * Z := by
      noncomm_ring
    rw [e, s3, sub_self]
  rw [s1, sub_self, s3, sub_self, zero_mul, sub_zero] at k1
  rw [s2, sub_self, s3', zero_mul, sub_zero] at k2
  have : X + Y - Z = 0 := by
    have e : X + Y - Z = (X + Y - Z) * (1 + Z) - (X + Y - Z) * Z := by noncomm_ring
    rw [e, k1, k2, sub_zero]
  rw [sub_eq_zero] at this
  exact this.symm

theorem map_add_of_commute {x y : R} (h : Commute x y) : f (x + y) = f x + f y :=
  hf.map_add_of_xyx x y (by rw [mul_assoc, ← h.eq, ← mul_assoc])

end IsBrachy

/-- Lemma 11.1 (agy): a free-ring identity turning six product relations into
`(fQ - fP + U) + (fQ' - fP' + U) = 0`. -/
theorem six_relations {S : Type*} [Ring S] (fW0 fW fQ fP fQ' fP' G U : S)
    (e1 : fQ * G = U * fW0 + 1) (e2 : fP * G = U * fW + 1) (e3 : fP * fW0 = fQ * fW - 1)
    (e4 : G * fQ' = fW0 * U + 1) (e5 : G * fP' = fW * U + 1) (e6 : fW0 * fP' = fW * fQ' - 1) :
    (fQ - fP + U) + (fQ' - fP' + U) = 0 := by
  have key : (fQ - fP + U) + (fQ' - fP' + U)
      = (fP * fW0 - fQ * fW + 1) * U + fP * (G * fQ' - fW0 * U - 1)
        - fQ * (G * fP' - fW * U - 1) - (fP * G - U * fW - 1) * fQ'
        + (fQ * G - U * fW0 - 1) * fP' + U * (fW0 * fP' - fW * fQ' + 1) := by noncomm_ring
  rw [key, e1, e2, e3, e4, e5, e6]; noncomm_ring


namespace IsBrachy
variable {R S : Type*} [Ring R] [Ring S] {f : R → S} (hf : IsBrachy f)
include hf

/-- Core of Lemma 11.2: one-sided Ore/Bezout witnesses give an anti-commutation law. -/
theorem anticomm (W0 g F Q Q' : R) (hFg : F * g = g * F)
    (h1 : Q * g = F * W0 + 1) (h4 : g * Q' = W0 * F + 1) :
    f (F * g) * (f (W0 + g) - f W0 - f g) + (f (W0 + g) - f W0 - f g) * f (F * g) = 0 := by
  have r2 : (Q + F) * g = F * (W0 + g) + 1 := by
    rw [add_mul, h1, mul_add]; abel
  have r3 : (Q + F) * W0 = Q * (W0 + g) - 1 := by
    rw [add_mul, mul_add, h1]; abel
  have r5 : g * (Q' + F) = (W0 + g) * F + 1 := by
    rw [mul_add, h4, add_mul]; abel
  have r6 : W0 * (Q' + F) = (W0 + g) * Q' - 1 := by
    rw [mul_add, add_mul, h4]; abel
  have e1 := congrArg f h1
  have e2 := congrArg f r2
  have e3 := congrArg f r3
  have e4 := congrArg f h4
  have e5 := congrArg f r5
  have e6 := congrArg f r6
  have hc := congrArg f hFg
  simp only [hf.map_mul, hf.map_add_one, hf.map_sub_one] at e1 e2 e3 e4 e5 e6 hc
  have hsum := six_relations (f W0) (f (W0 + g)) (f Q) (f (Q + F)) (f Q') (f (Q' + F))
    (f g) (f F) e1 e2 e3 e4 e5 e6
  rw [hf.map_mul]
  set G := f g
  set U := f F
  set A := f W0
  set B := f (W0 + g)
  have key : G * U * (B - A - G) + (B - A - G) * U * G
      = -(G * ((f Q - f (Q + F) + U) + (f Q' - f (Q' + F) + U)) * G)
        + G * (f Q * G - (U * A + 1)) - G * (f (Q + F) * G - (U * B + 1))
        + (G * f Q' - (A * U + 1)) * G - (G * f (Q' + F) - (B * U + 1)) * G := by
    noncomm_ring
  rw [hsum, e1, e2, e4, e5] at key
  simp only [sub_self, mul_zero, zero_mul, neg_zero, add_zero] at key
  have hl : U * G * (B - A - G) = G * U * (B - A - G) := by rw [hc]
  calc U * G * (B - A - G) + (B - A - G) * (U * G)
      = G * U * (B - A - G) + (B - A - G) * U * G := by rw [hl, ← mul_assoc (B - A - G)]
    _ = 0 := key

/-- Lemma 11.2, generic form. `p` and `W0` are arbitrary; `c₁, c₂` are central; for each `i`
two multipliers `F0 i`, `F1 i` admit Ore witnesses for `g i = p + c i`, and the differences
`D i = (F1 i - F0 i) * g i` form a commuting partition of unity. If `2` is invertible in `R`,
then `(W0, p)` is summable. -/
theorem summable_of_witnesses (W0 p : R) (c : Fin 2 → R) (hc : ∀ i z, Commute (c i) z)
    (F0 F1 Q0 Q0' Q1 Q1' : Fin 2 → R)
    (hF0 : ∀ i, F0 i * (p + c i) = (p + c i) * F0 i)
    (hF1 : ∀ i, F1 i * (p + c i) = (p + c i) * F1 i)
    (h01 : ∀ i, Q0 i * (p + c i) = F0 i * W0 + 1) (h04 : ∀ i, (p + c i) * Q0' i = W0 * F0 i + 1)
    (h11 : ∀ i, Q1 i * (p + c i) = F1 i * W0 + 1) (h14 : ∀ i, (p + c i) * Q1' i = W0 * F1 i + 1)
    (hcomm : ∀ i, Commute (F0 i * (p + c i)) ((F1 i - F0 i) * (p + c i)))
    (hD : Commute ((F1 0 - F0 0) * (p + c 0)) ((F1 1 - F0 1) * (p + c 1)))
    (hsum : (F1 0 - F0 0) * (p + c 0) + (F1 1 - F0 1) * (p + c 1) = 1)
    (a : R) (ha : 2 * a = 1) :
    f (W0 + p) = f W0 + f p := by
  set Δ := f (W0 + p) - f W0 - f p with hΔ
  -- the defect is the same for every shift by a central element
  have hshift : ∀ i, f (W0 + (p + c i)) - f W0 - f (p + c i) = Δ := by
    intro i
    have h1 : f (W0 + (p + c i)) = f (W0 + p) + f (c i) := by
      rw [← add_assoc]; exact hf.map_add_of_commute (hc i _).symm
    have h2 : f (p + c i) = f p + f (c i) := hf.map_add_of_commute (hc i _).symm
    rw [h1, h2, hΔ]; abel
  have hanti : ∀ i, f ((F1 i - F0 i) * (p + c i)) * Δ + Δ * f ((F1 i - F0 i) * (p + c i)) = 0 := by
    intro i
    have a0 := hf.anticomm W0 (p + c i) (F0 i) (Q0 i) (Q0' i) (hF0 i) (h01 i) (h04 i)
    have a1 := hf.anticomm W0 (p + c i) (F1 i) (Q1 i) (Q1' i) (hF1 i) (h11 i) (h14 i)
    rw [hshift i] at a0 a1
    have split : f (F1 i * (p + c i)) = f (F0 i * (p + c i)) + f ((F1 i - F0 i) * (p + c i)) := by
      rw [← hf.map_add_of_commute (hcomm i)]; congr 1; noncomm_ring
    rw [split] at a1
    calc f ((F1 i - F0 i) * (p + c i)) * Δ + Δ * f ((F1 i - F0 i) * (p + c i))
        = ((f (F0 i * (p + c i)) + f ((F1 i - F0 i) * (p + c i))) * Δ
            + Δ * (f (F0 i * (p + c i)) + f ((F1 i - F0 i) * (p + c i))))
          - (f (F0 i * (p + c i)) * Δ + Δ * f (F0 i * (p + c i))) := by noncomm_ring
      _ = 0 := by rw [a0, a1, sub_zero]
  have hone : f ((F1 0 - F0 0) * (p + c 0)) + f ((F1 1 - F0 1) * (p + c 1)) = 1 := by
    rw [← hf.map_add_of_commute hD, hsum, hf.map_one]
  have h2Δ : (2 : S) * Δ = 0 := by
    have e : (2 : S) * Δ = (f ((F1 0 - F0 0) * (p + c 0)) * Δ + Δ * f ((F1 0 - F0 0) * (p + c 0)))
        + (f ((F1 1 - F0 1) * (p + c 1)) * Δ + Δ * f ((F1 1 - F0 1) * (p + c 1)))
        + ((1 - (f ((F1 0 - F0 0) * (p + c 0)) + f ((F1 1 - F0 1) * (p + c 1)))) * Δ
          + Δ * (1 - (f ((F1 0 - F0 0) * (p + c 0)) + f ((F1 1 - F0 1) * (p + c 1))))) := by
      noncomm_ring
    rw [e, hanti 0, hanti 1, hone]; simp
  have ha2 : f a * 2 = 1 := by
    have : a * 2 = 1 := by rw [← ha]; exact (Nat.cast_commute 2 a).symm.eq
    have h := congrArg f this
    rw [hf.map_mul, hf.map_one] at h
    have h2 : f (2 : R) = 2 := by exact_mod_cast hf.map_natCast 2
    rwa [h2] at h
  have : Δ = 0 := by
    calc Δ = (f a * 2) * Δ := by rw [ha2, one_mul]
      _ = f a * (2 * Δ) := by rw [mul_assoc]
      _ = 0 := by rw [h2Δ, mul_zero]
  rw [hΔ, sub_sub, sub_eq_zero] at this
  exact this

end IsBrachy
end Brachy

namespace Brachy

/-! ## Weyl pairs: `x * y = 1 + y * x` inside a `K`-algebra -/

namespace Weyl
open Polynomial

variable {K : Type*} [Field K] {R : Type*} [Ring R] [Algebra K R]
variable (x y : R) (hxy : x * y = 1 + y * x)
include hxy

/-- Pushing `x` through a polynomial in `y`: `p(y) x = x p(y) - p'(y)`. -/
theorem push (p : K[X]) : aeval y p * x = x * aeval y p - aeval y (derivative p) := by
  have hyx : y * x = x * y - 1 := by rw [hxy]; abel
  refine Polynomial.induction_on p ?_ ?_ ?_
  · intro a
    simp only [aeval_C, derivative_C, map_zero, sub_zero]
    exact Algebra.commutes a x
  · intro p q hp hq
    rw [map_add, add_mul, hp, hq, derivative_add, map_add, mul_add]; abel
  · intro n a ih
    have e : (C a * X ^ (n + 1) : K[X]) = (C a * X ^ n) * X := by ring
    rw [e, derivative_mul, derivative_X, mul_one, map_add, map_mul (aeval y) (C a * X ^ n) X,
      map_mul (aeval y) (derivative (C a * X ^ n)) X, aeval_X]
    calc aeval y (C a * X ^ n) * y * x = aeval y (C a * X ^ n) * (y * x) := by rw [mul_assoc]
      _ = (aeval y (C a * X ^ n) * x) * y - aeval y (C a * X ^ n) := by rw [hyx]; noncomm_ring
      _ = _ := by rw [ih]; noncomm_ring

/-- Left congruence: `g^(j+r) h x^j ≡ (-1)^j (j+r)_j g^r g'^j h  (mod R·g^(r+1))`. -/
theorem tleft (g : K[X]) : ∀ (j r : ℕ) (h : K[X]), ∃ Q : R,
    aeval y (g ^ (j + r) * h) * x ^ j
      - aeval y (C ((-1) ^ j * ((j + r).descFactorial j : K)) * g ^ r * derivative g ^ j * h)
      = Q * aeval y (g ^ (r + 1)) := by
  intro j
  induction j with
  | zero => intro r h; refine ⟨0, ?_⟩; simp
  | succ j ih =>
    intro r h
    obtain ⟨Q1, hQ1⟩ := ih (r + 1) h
    obtain ⟨Q2, hQ2⟩ := ih r (C (((j + r : ℕ) : K) + 1) * derivative g * h + g * derivative h)
    have hder : derivative (g ^ (j + 1 + r) * h)
        = g ^ (j + r) * (C (((j + r : ℕ) : K) + 1) * derivative g * h + g * derivative h) := by
      rw [show j + 1 + r = (j + r) + 1 by omega, derivative_mul, derivative_pow_succ]; ring
    have hexp : g ^ (j + 1 + r) * h = g ^ (j + (r + 1)) * h := by
      rw [show j + 1 + r = j + (r + 1) by omega]
    set c1 : K := (-1) ^ j * ((j + (r + 1)).descFactorial j : K)
    set c1' : K := (-1) ^ j * ((j + r).descFactorial j : K)
    set c2 : K := (-1) ^ (j + 1) * ((j + 1 + r).descFactorial (j + 1) : K)
    have hc : C c2 = -(C c1' * C (((j + r : ℕ) : K) + 1)) := by
      rw [← C_mul, ← C_neg]; congr 1
      simp only [c2, c1', show j + 1 + r = (j + r) + 1 by omega, Nat.succ_descFactorial_succ]
      push_cast; ring
    have hpoly : C c1' * g ^ r * derivative g ^ j
          * (C (((j + r : ℕ) : K) + 1) * derivative g * h + g * derivative h)
        + C c2 * g ^ r * derivative g ^ (j + 1) * h
        = (C c1' * derivative g ^ j * derivative h) * g ^ (r + 1) := by
      rw [hc]; ring
    have p1 : C c1 * g ^ (r + 1) * derivative g ^ j * h
        = (C c1 * derivative g ^ j * h) * g ^ (r + 1) := by ring
    have p2 : g ^ (r + 1 + 1) = g * g ^ (r + 1) := by ring
    rw [p1, p2, map_mul (aeval y) (C c1 * derivative g ^ j * h) (g ^ (r + 1)),
      map_mul (aeval y) g (g ^ (r + 1))] at hQ1
    have A1 := sub_eq_iff_eq_add.mp hQ1
    have A2 := sub_eq_iff_eq_add.mp hQ2
    have hsum := congrArg (aeval y) hpoly
    rw [map_add, map_mul (aeval y) (C c1' * derivative g ^ j * derivative h)] at hsum
    have hpush := push x y hxy (g ^ (j + 1 + r) * h)
    rw [hder] at hpush
    refine ⟨x * aeval y (C c1 * derivative g ^ j * h) + x * Q1 * aeval y g
      - aeval y (C c1' * derivative g ^ j * derivative h) - Q2, ?_⟩
    rw [pow_succ', ← mul_assoc, hpush, sub_mul, mul_assoc, hexp, A1, A2]
    rw [← sub_eq_zero]
    generalize aeval y (C c1' * g ^ r * derivative g ^ j
      * (C (((j + r : ℕ) : K) + 1) * derivative g * h + g * derivative h)) = B at hsum ⊢
    generalize aeval y (C c2 * g ^ r * derivative g ^ (j + 1) * h) = Cc at hsum ⊢
    rw [show B = aeval y (C c1' * derivative g ^ j * derivative h) * aeval y (g ^ (r + 1)) - Cc by
      rw [← hsum]; abel]
    noncomm_ring

/-- Right congruence: `x^j g^(j+r) h ≡ (j+r)_j g^r g'^j h  (mod g^(r+1)·R)`. -/
theorem tright (g : K[X]) : ∀ (j r : ℕ) (h : K[X]), ∃ Q : R,
    x ^ j * aeval y (g ^ (j + r) * h)
      - aeval y (C ((j + r).descFactorial j : K) * g ^ r * derivative g ^ j * h)
      = aeval y (g ^ (r + 1)) * Q := by
  intro j
  induction j with
  | zero => intro r h; refine ⟨0, ?_⟩; simp
  | succ j ih =>
    intro r h
    obtain ⟨Q1, hQ1⟩ := ih (r + 1) h
    obtain ⟨Q2, hQ2⟩ := ih r (C (((j + r : ℕ) : K) + 1) * derivative g * h + g * derivative h)
    have hder : derivative (g ^ (j + 1 + r) * h)
        = g ^ (j + r) * (C (((j + r : ℕ) : K) + 1) * derivative g * h + g * derivative h) := by
      rw [show j + 1 + r = (j + r) + 1 by omega, derivative_mul, derivative_pow_succ]; ring
    have hexp : g ^ (j + 1 + r) * h = g ^ (j + (r + 1)) * h := by
      rw [show j + 1 + r = j + (r + 1) by omega]
    set c1 : K := ((j + (r + 1)).descFactorial j : K)
    set c1' : K := ((j + r).descFactorial j : K)
    set c2 : K := ((j + 1 + r).descFactorial (j + 1) : K)
    have hc : C c2 = C c1' * C (((j + r : ℕ) : K) + 1) := by
      rw [← C_mul]; congr 1
      simp only [c2, c1', show j + 1 + r = (j + r) + 1 by omega, Nat.succ_descFactorial_succ]
      push_cast; ring
    have hpoly : C c1' * g ^ r * derivative g ^ j
          * (C (((j + r : ℕ) : K) + 1) * derivative g * h + g * derivative h)
        - C c2 * g ^ r * derivative g ^ (j + 1) * h
        = g ^ (r + 1) * (C c1' * derivative g ^ j * derivative h) := by
      rw [hc]; ring
    have p1 : C c1 * g ^ (r + 1) * derivative g ^ j * h
        = g ^ (r + 1) * (C c1 * derivative g ^ j * h) := by ring
    have p2 : g ^ (r + 1 + 1) = g ^ (r + 1) * g := by ring
    rw [p1, p2, map_mul (aeval y) (g ^ (r + 1)) (C c1 * derivative g ^ j * h),
      map_mul (aeval y) (g ^ (r + 1)) g] at hQ1
    have A1 := sub_eq_iff_eq_add.mp hQ1
    have A2 := sub_eq_iff_eq_add.mp hQ2
    have hsum := congrArg (aeval y) hpoly
    rw [map_sub, map_mul (aeval y) (g ^ (r + 1))] at hsum
    have hpush : x * aeval y (g ^ (j + 1 + r) * h)
        = aeval y (g ^ (j + 1 + r) * h) * x + aeval y (derivative (g ^ (j + 1 + r) * h)) := by
      rw [push x y hxy]; abel
    rw [hder] at hpush
    refine ⟨aeval y (C c1 * derivative g ^ j * h) * x + aeval y g * Q1 * x
      + Q2 + aeval y (C c1' * derivative g ^ j * derivative h), ?_⟩
    rw [pow_succ, mul_assoc, hpush, mul_add, ← mul_assoc, hexp, A1, A2]
    rw [← sub_eq_zero]
    generalize aeval y (C c1' * g ^ r * derivative g ^ j
      * (C (((j + r : ℕ) : K) + 1) * derivative g * h + g * derivative h)) = B at hsum ⊢
    generalize aeval y (C c2 * g ^ r * derivative g ^ (j + 1) * h) = Cc at hsum ⊢
    rw [show B = aeval y (g ^ (r + 1)) * aeval y (C c1' * derivative g ^ j * derivative h) + Cc by
      rw [← hsum]; abel]
    noncomm_ring

end Weyl
end Brachy

namespace Brachy
namespace Weyl
open Polynomial

theorem sum_rmul {R ι : Type*} [Ring R] (s : Finset ι) (t : ι → R) (G : R)
    (h : ∀ i ∈ s, ∃ Z, t i = Z * G) : ∃ Z, ∑ i ∈ s, t i = Z * G := by
  refine Finset.sum_induction t (fun z => ∃ Z, z = Z * G) ?_ ?_ h
  · rintro a b ⟨Za, rfl⟩ ⟨Zb, rfl⟩; exact ⟨Za + Zb, by rw [add_mul]⟩
  · exact ⟨0, by rw [zero_mul]⟩

theorem sum_lmul {R ι : Type*} [Ring R] (s : Finset ι) (t : ι → R) (G : R)
    (h : ∀ i ∈ s, ∃ Z, t i = G * Z) : ∃ Z, ∑ i ∈ s, t i = G * Z := by
  refine Finset.sum_induction t (fun z => ∃ Z, z = G * Z) ?_ ?_ h
  · rintro a b ⟨Za, rfl⟩ ⟨Zb, rfl⟩; exact ⟨Za + Zb, by rw [mul_add]⟩
  · exact ⟨0, by rw [mul_zero]⟩

variable {K : Type*} [Field K] {R : Type*} [Ring R] [Algebra K R]
variable (x y : R) (hxy : x * y = 1 + y * x)
include hxy

/-- Left Ore witness (needs `m` even): `Q g = F W0 + 1` for `F = u g^m`. -/
theorem left_witness (g u t : K[X]) (m : ℕ) (hm : Even m) (a : ℕ → K[X])
    (ht : C (m.factorial : K) * u * derivative g ^ m * a m + 1 = t * g) :
    ∃ Q : R, Q * aeval y g
      = aeval y (u * g ^ m) * (∑ j ∈ Finset.range (m + 1), x ^ j * aeval y (a j)) + 1 := by
  rw [Finset.mul_sum, Finset.sum_range_succ]
  obtain ⟨Z, hZ⟩ := sum_rmul (Finset.range m)
    (fun j => aeval y (u * g ^ m) * (x ^ j * aeval y (a j))) (aeval y g) (by
      intro j hj
      have hj' : j < m := Finset.mem_range.mp hj
      obtain ⟨Q, hQ⟩ := tleft x y hxy g j (m - j) u
      set c : K := (-1) ^ j * ((j + (m - j)).descFactorial j : K)
      have e1 : u * g ^ m = g ^ (j + (m - j)) * u := by rw [Nat.add_sub_cancel' hj'.le]; ring
      have e2 : C c * g ^ (m - j) * derivative g ^ j * u * a j
          = (C c * g ^ (m - j - 1) * derivative g ^ j * u * a j) * g := by
        conv_lhs => rw [show m - j = (m - j - 1) + 1 by omega]
        ring
      have e3 : g ^ (m - j + 1) * a j = (g ^ (m - j) * a j) * g := by ring
      refine ⟨aeval y (C c * g ^ (m - j - 1) * derivative g ^ j * u * a j)
        + Q * aeval y (g ^ (m - j) * a j), ?_⟩
      calc aeval y (u * g ^ m) * (x ^ j * aeval y (a j))
          = (aeval y (g ^ (j + (m - j)) * u) * x ^ j) * aeval y (a j) := by rw [e1, mul_assoc]
        _ = (aeval y (C c * g ^ (m - j) * derivative g ^ j * u)
              + Q * aeval y (g ^ (m - j + 1))) * aeval y (a j) := by
            rw [sub_eq_iff_eq_add.mp hQ]; noncomm_ring
        _ = aeval y (C c * g ^ (m - j) * derivative g ^ j * u * a j)
              + Q * aeval y (g ^ (m - j + 1) * a j) := by
            rw [map_mul (aeval y) _ (a j), map_mul (aeval y) (g ^ (m - j + 1)) (a j)]; noncomm_ring
        _ = aeval y ((C c * g ^ (m - j - 1) * derivative g ^ j * u * a j) * g)
              + Q * aeval y ((g ^ (m - j) * a j) * g) := by rw [e2, e3]
        _ = _ := by simp only [map_mul]; noncomm_ring)
  obtain ⟨Q, hQ⟩ := tleft x y hxy g m 0 u
  simp only [add_zero, pow_zero, zero_add, pow_one, mul_one, Nat.descFactorial_self,
    hm.neg_one_pow, one_mul] at hQ
  have ht' : C (m.factorial : K) * derivative g ^ m * u * a m + 1 = t * g := by rw [← ht]; ring
  have htop : aeval y (C (m.factorial : K) * derivative g ^ m * u) * aeval y (a m) + 1
      = aeval y t * aeval y g := by
    have h1 := congrArg (aeval y) ht'
    rw [map_add, map_one, map_mul (aeval y) _ (a m), map_mul (aeval y) t g] at h1
    exact h1
  have hGA : aeval y g * aeval y (a m) = aeval y (a m) * aeval y g := by
    rw [← map_mul, ← map_mul, mul_comm]
  have Tm : aeval y (u * g ^ m) * (x ^ m * aeval y (a m))
      = aeval y (C (m.factorial : K) * derivative g ^ m * u) * aeval y (a m)
        + Q * (aeval y (a m) * aeval y g) := by
    rw [show u * g ^ m = g ^ m * u by ring, ← mul_assoc, sub_eq_iff_eq_add.mp hQ, add_mul,
      mul_assoc Q, hGA]
    abel
  refine ⟨Z + Q * aeval y (a m) + aeval y t, ?_⟩
  rw [hZ, Tm, add_mul, add_mul, ← htop]
  noncomm_ring

/-- Right Ore witness (any `m`): `g Q' = W0 F + 1` for `F = u g^m`. -/
theorem right_witness (g u t : K[X]) (m : ℕ) (a : ℕ → K[X])
    (ht : C (m.factorial : K) * u * derivative g ^ m * a m + 1 = t * g) :
    ∃ Q : R, aeval y g * Q
      = (∑ j ∈ Finset.range (m + 1), x ^ j * aeval y (a j)) * aeval y (u * g ^ m) + 1 := by
  rw [Finset.sum_mul, Finset.sum_range_succ]
  have hterm : ∀ j ≤ m, x ^ j * aeval y (a j) * aeval y (u * g ^ m)
      = x ^ j * aeval y (g ^ (j + (m - j)) * (u * a j)) := by
    intro j hj
    rw [mul_assoc, ← map_mul, Nat.add_sub_cancel' hj]; congr 2; ring
  obtain ⟨Z, hZ⟩ := sum_lmul (Finset.range m)
    (fun j => x ^ j * aeval y (a j) * aeval y (u * g ^ m)) (aeval y g) (by
      intro j hj
      have hj' : j < m := Finset.mem_range.mp hj
      obtain ⟨Q, hQ⟩ := tright x y hxy g j (m - j) (u * a j)
      set c : K := ((j + (m - j)).descFactorial j : K)
      have e2 : C c * g ^ (m - j) * derivative g ^ j * (u * a j)
          = g * (C c * g ^ (m - j - 1) * derivative g ^ j * (u * a j)) := by
        conv_lhs => rw [show m - j = (m - j - 1) + 1 by omega]
        ring
      have e3 : g ^ (m - j + 1) = g * g ^ (m - j) := by ring
      refine ⟨aeval y (C c * g ^ (m - j - 1) * derivative g ^ j * (u * a j))
        + aeval y (g ^ (m - j)) * Q, ?_⟩
      rw [hterm j hj'.le, sub_eq_iff_eq_add.mp hQ, e2, e3, map_mul (aeval y) g,
        map_mul (aeval y) g]
      noncomm_ring)
  obtain ⟨Q, hQ⟩ := tright x y hxy g m 0 (u * a m)
  simp only [add_zero, pow_zero, zero_add, pow_one, mul_one, Nat.descFactorial_self] at hQ
  have ht' : C (m.factorial : K) * derivative g ^ m * (u * a m) + 1 = g * t := by rw [mul_comm g, ← ht]; ring
  have htop : aeval y (C (m.factorial : K) * derivative g ^ m * (u * a m)) + 1
      = aeval y g * aeval y t := by
    have h1 := congrArg (aeval y) ht'
    rw [map_add, map_one, map_mul (aeval y) g t] at h1
    exact h1
  refine ⟨Z + Q + aeval y t, ?_⟩
  rw [hZ, hterm m le_rfl, Nat.sub_self, add_zero, sub_eq_iff_eq_add.mp hQ, mul_add, mul_add, ← htop]
  noncomm_ring

end Weyl
end Brachy

namespace Brachy
namespace Weyl
open Polynomial

/-- Only finitely many shifts `c` make `P + c` share a factor with `H ≠ 0`; so two good ones exist. -/
theorem exists_two_coprime {K : Type*} [Field K] [CharZero K] (P H : K[X]) (hH : H ≠ 0) :
    ∃ c0 c1 : K, c0 ≠ c1 ∧ IsCoprime (P + C c0) H ∧ IsCoprime (P + C c1) H := by
  classical
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  set B : Set K := {c | ¬ IsCoprime (P + C c) H} with hB
  have hsub : B ⊆ ⋃ q ∈ (UniqueFactorizationMonoid.normalizedFactors H).toFinset,
      {c | q ∣ P + C c} := by
    intro c hc
    simp only [Set.mem_iUnion, Set.mem_setOf_eq, Multiset.mem_toFinset, exists_prop]
    by_contra hno
    push_neg at hno
    apply hc
    apply isCoprime_of_irreducible_dvd
    · rintro ⟨-, h0⟩; exact hH h0
    · intro z hz hzP hzH
      obtain ⟨q, hq, hzq⟩ :=
        UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hH hz hzH
      exact hno q hq (hzq.symm.dvd.trans hzP)
  have hfin : B.Finite := by
    refine Set.Finite.subset (Set.Finite.biUnion (Finset.finite_toSet _) fun q hq => ?_) hsub
    apply Set.Subsingleton.finite
    intro c1 hc1 c2 hc2
    by_contra hne
    have hirr := UniqueFactorizationMonoid.irreducible_of_normalized_factor q
      (Multiset.mem_toFinset.mp hq)
    have hd : q ∣ C (c1 - c2) := by
      have := dvd_sub hc1 hc2
      rwa [show P + C c1 - (P + C c2) = C (c1 - c2) by rw [C_sub]; ring] at this
    have hu : IsUnit (C (c1 - c2)) := isUnit_C.mpr (sub_ne_zero.mpr hne).isUnit
    exact hirr.not_isUnit (isUnit_of_dvd_unit hd hu)
  obtain ⟨c0, hc0, c1, hc1, hne⟩ := hfin.infinite_compl.nontrivial
  refine ⟨c0, c1, hne, ?_, ?_⟩
  · by_contra h; exact hc0 h
  · by_contra h; exact hc1 h

theorem aeval_commute {K R : Type*} [Field K] [Ring R] [Algebra K R] (y : R) (p q : K[X]) :
    Commute (aeval y p) (aeval y q) := (Commute.all p q).map (aeval y)

variable {K : Type*} [Field K] [CharZero K] {R : Type*} [Ring R] [Algebra K R]
variable (x y : R) (hxy : x * y = 1 + y * x)
include hxy

/-- **Lemma 11.2** (agy), for any `K`-algebra with `x y = 1 + y x`, `K` of characteristic 0:
if `W0 = ∑_{j ≤ m} x^j a_j(y)` with `m` even and `a_m ≠ 0`, then `(W0, P(y))` is summable. -/
theorem lemma_11_2 {S : Type*} [Ring S] {f : R → S} (hf : IsBrachy f) (m : ℕ) (hm : Even m)
    (a : ℕ → K[X]) (ham : a m ≠ 0) (P : K[X]) :
    f ((∑ j ∈ Finset.range (m + 1), x ^ j * aeval y (a j)) + aeval y P)
      = f (∑ j ∈ Finset.range (m + 1), x ^ j * aeval y (a j)) + f (aeval y P) := by
  set W0 := ∑ j ∈ Finset.range (m + 1), x ^ j * aeval y (a j) with hW0
  by_cases hP : derivative P = 0
  · have hPc : P = C (P.coeff 0) := eq_C_of_natDegree_eq_zero (derivative_eq_zero.mp hP)
    rw [hPc, aeval_C]
    exact hf.map_add_of_commute (Algebra.commutes _ _).symm
  have hH : C (m.factorial : K) * derivative P ^ m * a m ≠ 0 :=
    mul_ne_zero (mul_ne_zero (C_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)))
      (pow_ne_zero _ hP)) ham
  obtain ⟨c0, c1, hne, hcop0, hcop1⟩ := exists_two_coprime P _ hH
  let cs : Fin 2 → K := ![c0, c1]
  let g : Fin 2 → K[X] := fun i => P + C (cs i)
  have hcop : ∀ i, IsCoprime (g i) (C (m.factorial : K) * derivative P ^ m * a m) := by
    intro i; fin_cases i
    · exact hcop0
    · exact hcop1
  have hdg : ∀ i, derivative (g i) = derivative P := by intro i; simp [g]
  choose α β hαβ using hcop
  have hg01 : IsCoprime (g 0) (g 1) := by
    refine ⟨C (c0 - c1)⁻¹, -C (c0 - c1)⁻¹, ?_⟩
    have e : g 0 - g 1 = C (c0 - c1) := by simp [g, cs, C_sub]
    calc C (c0 - c1)⁻¹ * g 0 + -C (c0 - c1)⁻¹ * g 1 = C (c0 - c1)⁻¹ * (g 0 - g 1) := by ring
      _ = 1 := by rw [e, ← C_mul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), C_1]
  obtain ⟨v0, v1, hv⟩ := IsCoprime.pow (m := m + 2) (n := m + 2) hg01
  let v : Fin 2 → K[X] := ![v0, v1]
  let u : Fin 2 → K[X] := fun i => -β i
  have ht0 : ∀ i, C (m.factorial : K) * u i * derivative (g i) ^ m * a m + 1 = α i * g i := by
    intro i; rw [hdg]; linear_combination -(hαβ i)
  have ht1 : ∀ i, C (m.factorial : K) * (u i + v i * g i) * derivative (g i) ^ m * a m + 1
      = (α i + C (m.factorial : K) * v i * derivative P ^ m * a m) * g i := by
    intro i; have h := ht0 i; rw [hdg] at h ⊢; linear_combination h
  have hL0 : ∀ i, ∃ Q : R, Q * aeval y (g i) = aeval y (u i * g i ^ m) * W0 + 1 :=
    fun i => left_witness x y hxy (g i) (u i) (α i) m hm a (ht0 i)
  have hR0 : ∀ i, ∃ Q : R, aeval y (g i) * Q = W0 * aeval y (u i * g i ^ m) + 1 :=
    fun i => right_witness x y hxy (g i) (u i) (α i) m a (ht0 i)
  have hL1 : ∀ i, ∃ Q : R,
      Q * aeval y (g i) = aeval y ((u i + v i * g i) * g i ^ m) * W0 + 1 :=
    fun i => left_witness x y hxy (g i) (u i + v i * g i) _ m hm a (ht1 i)
  have hR1 : ∀ i, ∃ Q : R,
      aeval y (g i) * Q = W0 * aeval y ((u i + v i * g i) * g i ^ m) + 1 :=
    fun i => right_witness x y hxy (g i) (u i + v i * g i) _ m a (ht1 i)
  choose Q0 hQ0 using hL0
  choose Q0' hQ0' using hR0
  choose Q1 hQ1 using hL1
  choose Q1' hQ1' using hR1
  have hg : ∀ i, aeval y P + algebraMap K R (cs i) = aeval y (g i) := by
    intro i; simp [g, aeval_C]
  have hdiff : ∀ i, (aeval y ((u i + v i * g i) * g i ^ m) - aeval y (u i * g i ^ m)) * aeval y (g i)
      = aeval y (v i * g i ^ (m + 2)) := by
    intro i
    rw [← map_sub, ← map_mul]; congr 1; ring
  have h2 : (2 : R) * algebraMap K R (1 / 2) = 1 := by
    have e : (2 : R) = algebraMap K R 2 := (map_ofNat (algebraMap K R) 2).symm
    rw [e, ← map_mul]; norm_num
  refine hf.summable_of_witnesses W0 (aeval y P) (fun i => algebraMap K R (cs i))
    (fun i z => Algebra.commutes (cs i) z)
    (fun i => aeval y (u i * g i ^ m)) (fun i => aeval y ((u i + v i * g i) * g i ^ m))
    Q0 Q0' Q1 Q1' ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (algebraMap K R (1 / 2)) h2
  · intro i; simp only [hg]; exact (aeval_commute y _ _).eq
  · intro i; simp only [hg]; exact (aeval_commute y _ _).eq
  · intro i; simp only [hg]; exact hQ0 i
  · intro i; simp only [hg]; exact hQ0' i
  · intro i; simp only [hg]; exact hQ1 i
  · intro i; simp only [hg]; exact hQ1' i
  · intro i; simp only [hg]; rw [hdiff, ← map_mul]; exact aeval_commute y _ _
  · simp only [hg]; rw [hdiff, hdiff]; exact aeval_commute y _ _
  · simp only [hg]; rw [hdiff, hdiff, ← map_add]
    have : v 0 * g 0 ^ (m + 2) + v 1 * g 1 ^ (m + 2) = 1 := hv
    rw [this, map_one]

end Weyl
end Brachy

namespace Brachy
namespace Weyl
open Polynomial

/-- `(x y + n) x^n = x^(n+1) y` in any ring with `x y = 1 + y x`. -/
theorem pow_rel {T : Type*} [Ring T] (x y : T) (h : x * y = 1 + y * x) (n : ℕ) :
    (x * y + n) * x ^ n = x ^ (n + 1) * y := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc (x * y + ((n + 1 : ℕ) : T)) * x ^ (n + 1) = ((x * y + n) * x ^ n) * x + x ^ n * x := by
          rw [Nat.cast_succ, pow_succ]; noncomm_ring
      _ = x ^ (n + 1) * y * x + x ^ (n + 1) := by rw [ih, pow_succ]
      _ = x ^ (n + 1) * (1 + y * x) := by noncomm_ring
      _ = x ^ (n + 1 + 1) * y := by rw [← h, ← mul_assoc, ← pow_succ]

theorem commute_xpoly {K R : Type*} [Field K] [Ring R] [Algebra K R] (x : R) (a b : K) (i j : ℕ) :
    Commute (algebraMap K R a * x ^ i) (algebraMap K R b * x ^ j) := by
  have h := aeval_commute x (C a * X ^ i) (C b * X ^ j)
  simpa only [map_mul, map_pow, aeval_C, aeval_X] using h

variable {K : Type*} [Field K] [CharZero K] {R : Type*} [Ring R] [Algebra K R]
variable {S : Type*} [Ring S] {f : R → S} (hf : IsBrachy f)
include hf

/-- The relation behind agy's Theorem 1: with `Δ = f(c xⁿ + y) - f(c xⁿ) - f y`,
`n Δ + X (Y Δ - Δ Y) = 0`. -/
theorem thm1_rel (x y : R) (hxy : x * y = 1 + y * x) (c : K) (n : ℕ) :
    (n : S) * (f (algebraMap K R c * x ^ n + y) - f (algebraMap K R c * x ^ n) - f y)
      + f x * (f y * (f (algebraMap K R c * x ^ n + y) - f (algebraMap K R c * x ^ n) - f y)
        - (f (algebraMap K R c * x ^ n + y) - f (algebraMap K R c * x ^ n) - f y) * f y) = 0 := by
  set C := algebraMap K R c with hCdef
  have hP := pow_rel x y hxy n
  have hC1 : C * (x * y + n) = (x * y + n) * C := Algebra.commutes c _
  have hC2 : C * x = x * C := Algebra.commutes c x
  have hC3 : C * y = y * C := Algebra.commutes c y
  have hR1 : (x * y + n) * (C * x ^ n + y) = (x * (C * x ^ n + y) + n) * y := by
    have e : x * (C * x ^ n + y) = C * (x * x ^ n) + x * y := by
      rw [mul_add, ← mul_assoc, ← hC2, mul_assoc]
    calc (x * y + n) * (C * x ^ n + y) = ((x * y + n) * C) * x ^ n + (x * y + n) * y := by
          noncomm_ring
      _ = C * ((x * y + n) * x ^ n) + (x * y + n) * y := by rw [← hC1]; noncomm_ring
      _ = C * (x ^ (n + 1) * y) + (x * y + n) * y := by rw [hP]
      _ = (x * (C * x ^ n + y) + n) * y := by rw [e, pow_succ']; noncomm_ring
  have m1 := congrArg f hR1
  have m2 := congrArg f hP
  have m3 := congrArg f hC2
  have m4 := congrArg f hC3
  simp only [hf.map_mul, hf.map_add_nat, hf.map_pow] at m1 m2 m3 m4
  set X := f x
  set Y := f y
  set F := f C
  set Z := f (C * x ^ n + y)
  have hDd : f (C * x ^ n) = F * X ^ n := by rw [hf.map_mul, hf.map_pow]
  rw [hDd]
  have hFn : (n : S) * F - F * n = 0 := by rw [(Nat.cast_commute n F).eq, sub_self]
  have hFX : X * F - F * X = 0 := by rw [m3, sub_self]
  have hFY : Y * F - F * Y = 0 := by rw [m4, sub_self]
  have hPS : (X * Y + n) * X ^ n - X ^ (n + 1) * Y = 0 := by rw [m2, sub_self]
  have hD : (X * Y + n) * (F * X ^ n) - X * (F * X ^ n) * Y = 0 := by
    have e : (X * Y + n) * (F * X ^ n) - X * (F * X ^ n) * Y
        = F * ((X * Y + n) * X ^ n - X ^ (n + 1) * Y) + X * (Y * F - F * Y) * X ^ n
          + (X * F - F * X) * Y * X ^ n + ((n : S) * F - F * n) * X ^ n
          - (X * F - F * X) * X ^ n * Y := by
      rw [pow_succ']; noncomm_ring
    rw [e, hPS, hFY, hFX, hFn]; simp
  calc (n : S) * (Z - F * X ^ n - Y) + X * (Y * (Z - F * X ^ n - Y) - (Z - F * X ^ n - Y) * Y)
      = ((X * Y + n) * Z - (X * Z + n) * Y)
        - ((X * Y + n) * (F * X ^ n) - X * (F * X ^ n) * Y) := by noncomm_ring
    _ = 0 := by rw [m1, sub_self, hD, sub_zero]

/-- **Theorem 1** (agy, Round 4), for any `K`-algebra: `(c xⁿ, y)` is summable whenever `x y = 1 + y x`. -/
theorem thm1 : ∀ (n : ℕ) (x y : R), x * y = 1 + y * x → ∀ c : K,
    f (algebraMap K R c * x ^ n + y) = f (algebraMap K R c * x ^ n) + f y := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
  intro x y hxy c
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    rw [pow_zero, mul_one]
    exact hf.map_add_of_commute (Algebra.commutes c y)
  -- peeling lower powers of `x`
  have hpeel : ∀ (s : Finset ℕ), (∀ k ∈ s, k < n) → ∀ (t : ℕ → K) (y' : R),
      x * y' = 1 + y' * x →
      f (y' + ∑ k ∈ s, algebraMap K R (t k) * x ^ k)
        = f y' + f (∑ k ∈ s, algebraMap K R (t k) * x ^ k) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _ t y' _; simp [hf.map_zero]
    | insert a s ha ih =>
      intro hs t y' hy'
      rw [Finset.sum_insert ha]
      set T := ∑ k ∈ s, algebraMap K R (t k) * x ^ k with hT
      have hxT : Commute x T := by
        refine Commute.sum_right _ _ _ (fun k _ => ?_)
        exact (Algebra.commute_algebraMap_left (t k) x).symm.mul_right (Commute.pow_right (Commute.refl x) k)
      have hy'' : x * (y' + T) = 1 + (y' + T) * x := by
        rw [mul_add, hy', hxT.eq, add_mul]; abel
      have hcomm : Commute (algebraMap K R (t a) * x ^ a) T :=
        Commute.sum_right _ _ _ (fun k _ => commute_xpoly x (t a) (t k) a k)
      calc f (y' + (algebraMap K R (t a) * x ^ a + T))
          = f (algebraMap K R (t a) * x ^ a + (y' + T)) := by congr 1; abel
        _ = f (algebraMap K R (t a) * x ^ a) + f (y' + T) :=
            IH a (hs a (Finset.mem_insert_self a s)) x (y' + T) hy'' (t a)
        _ = f (algebraMap K R (t a) * x ^ a) + (f y' + f T) := by
            rw [ih (fun k hk => hs k (Finset.mem_insert_of_mem hk)) t y' hy']
        _ = f y' + f (algebraMap K R (t a) * x ^ a + T) := by
            rw [hf.map_add_of_commute hcomm]; abel
  -- the binomial expansion of `c (x+1)^n`
  set r := ∑ k ∈ Finset.range n, algebraMap K R (c * (n.choose k : K)) * x ^ k with hr
  have hbin : algebraMap K R c * (x + 1) ^ n = algebraMap K R c * x ^ n + r := by
    rw [(Commute.one_right x).add_pow, Finset.sum_range_succ, Nat.choose_self, Nat.sub_self,
      pow_zero, mul_one, Nat.cast_one, mul_one, mul_add, add_comm, Finset.mul_sum, hr]
    congr 1
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [one_pow, mul_one, map_mul, map_natCast, mul_assoc, (Nat.cast_commute _ _).eq]
  have hxr : Commute (algebraMap K R c * x ^ n) r :=
    Commute.sum_right _ _ _ (fun k _ => commute_xpoly x c _ n k)
  have hyz : x * (y + algebraMap K R c * x ^ n) = 1 + (y + algebraMap K R c * x ^ n) * x := by
    rw [mul_add, hxy, ← mul_assoc, ← Algebra.commutes c x, mul_assoc, ← pow_succ',
      add_mul, mul_assoc, ← pow_succ]; abel
  have hpeel1 := hpeel (Finset.range n) (fun k hk => Finset.mem_range.mp hk)
    (fun k => c * (n.choose k : K)) (y + algebraMap K R c * x ^ n) hyz
  rw [← hr] at hpeel1
  -- the defect is unchanged by the shift `x ↦ x + 1`
  have hshift : f (algebraMap K R c * (x + 1) ^ n + y) - f (algebraMap K R c * (x + 1) ^ n) - f y
      = f (algebraMap K R c * x ^ n + y) - f (algebraMap K R c * x ^ n) - f y := by
    rw [hbin, hf.map_add_of_commute hxr,
      show algebraMap K R c * x ^ n + r + y = (y + algebraMap K R c * x ^ n) + r by abel, hpeel1,
      add_comm y]
    abel
  have hxy1 : (x + 1) * y = 1 + y * (x + 1) := by rw [add_mul, hxy]; noncomm_ring
  have E0 := thm1_rel hf x y hxy c n
  have E1 := thm1_rel hf (x + 1) y hxy1 c n
  rw [hshift, hf.map_add_one] at E1
  set Δ := f (algebraMap K R c * x ^ n + y) - f (algebraMap K R c * x ^ n) - f y with hΔ
  have hA : f y * Δ - Δ * f y = 0 := by
    have e : f y * Δ - Δ * f y = ((n : S) * Δ + (f x + 1) * (f y * Δ - Δ * f y))
        - ((n : S) * Δ + f x * (f y * Δ - Δ * f y)) := by noncomm_ring
    rw [e, E0, E1, sub_zero]
  rw [hA, mul_zero, add_zero] at E0
  have hinv : f (algebraMap K R (1 / (n : K))) * (n : S) = 1 := by
    have h1 : algebraMap K R (1 / (n : K)) * (n : R) = 1 := by
      rw [← map_natCast (algebraMap K R) n, ← map_mul, one_div,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), map_one]
    have h2 := congrArg f h1
    rwa [hf.map_mul, hf.map_natCast, hf.map_one] at h2
  have hΔ0 : Δ = 0 := by
    calc Δ = (f (algebraMap K R (1 / (n : K))) * (n : S)) * Δ := by rw [hinv, one_mul]
      _ = 0 := by rw [mul_assoc, E0, mul_zero]
  rw [hΔ, sub_sub, sub_eq_zero] at hΔ0
  exact hΔ0

end Weyl
end Brachy

/-! ## Degree bookkeeping: `XLt K x y d` = span of `x^j p(y)` with `j < d` -/

namespace Brachy
namespace Weyl
open Polynomial

def XLt (K : Type*) [Field K] {R : Type*} [Ring R] [Algebra K R] (x y : R) (d : ℕ) :
    Submodule K R :=
  Submodule.span K {w | ∃ j < d, ∃ p : K[X], w = x ^ j * aeval y p}

/-- `W = x^d t(y) + (terms of x-degree < d)`. -/
def XLead {K : Type*} [Field K] {R : Type*} [Ring R] [Algebra K R] (x y W : R) (d : ℕ)
    (t : K[X]) : Prop :=
  W - x ^ d * aeval y t ∈ XLt K x y d

section Calculus
variable {K : Type*} [Field K] {R : Type*} [Ring R] [Algebra K R] (x y : R)

theorem gen_mem {j d : ℕ} (h : j < d) (p : K[X]) : x ^ j * aeval y p ∈ XLt K x y d :=
  Submodule.subset_span ⟨j, h, p, rfl⟩

theorem XLt_mono {d e : ℕ} (h : d ≤ e) : XLt K x y d ≤ XLt K x y e :=
  Submodule.span_mono (fun _ ⟨j, hj, p, hw⟩ => ⟨j, lt_of_lt_of_le hj h, p, hw⟩)

theorem mul_aeval_right {w : R} {d : ℕ} (hw : w ∈ XLt K x y d) (q : K[X]) :
    w * aeval y q ∈ XLt K x y d := by
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨j, hj, p, rfl⟩ := hw
    rw [mul_assoc, ← map_mul]; exact gen_mem x y hj _
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [add_mul]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha

theorem x_mul {w : R} {d : ℕ} (hw : w ∈ XLt K x y d) : x * w ∈ XLt K x y (d + 1) := by
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨j, hj, p, rfl⟩ := hw
    rw [← mul_assoc, ← pow_succ']; exact gen_mem x y (by omega) _
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha

theorem xpow_mul {w : R} {d : ℕ} (hw : w ∈ XLt K x y d) (k : ℕ) :
    x ^ k * w ∈ XLt K x y (d + k) := by
  induction k with
  | zero => simpa using hw
  | succ k ih => rw [pow_succ', mul_assoc, ← add_assoc]; exact x_mul x y ih

theorem sum_mem_XLt (d : ℕ) (a : ℕ → K[X]) :
    ∑ j ∈ Finset.range d, x ^ j * aeval y (a j) ∈ XLt K x y d :=
  Submodule.sum_mem _ (fun j hj => gen_mem x y (Finset.mem_range.mp hj) _)

theorem rep_of_XLt {w : R} {d : ℕ} (hw : w ∈ XLt K x y d) :
    ∃ a : ℕ → K[X], w = ∑ j ∈ Finset.range d, x ^ j * aeval y (a j) := by
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨j, hj, p, rfl⟩ := hw
    refine ⟨fun i => if i = j then p else 0, ?_⟩
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [hij]
    · intro hj'; exact absurd (Finset.mem_range.mpr hj) hj'
  | zero => exact ⟨0, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨fa, rfl⟩ := ha
    obtain ⟨fb, rfl⟩ := hb
    exact ⟨fa + fb, by simp [map_add, mul_add, Finset.sum_add_distrib]⟩
  | smul c a _ ha =>
    obtain ⟨fa, rfl⟩ := ha
    exact ⟨c • fa, by simp [Finset.smul_sum, map_smul, mul_smul_comm]⟩

theorem rep_of_XLead {W : R} {m : ℕ} {t : K[X]} (h : XLead x y W m t) :
    ∃ a : ℕ → K[X], W = ∑ j ∈ Finset.range (m + 1), x ^ j * aeval y (a j) ∧ a m = t := by
  obtain ⟨a, ha⟩ := rep_of_XLt x y h
  refine ⟨Function.update a m t, ?_, by simp⟩
  rw [Finset.sum_range_succ]
  have e : ∑ j ∈ Finset.range m, x ^ j * aeval y (Function.update a m t j)
      = ∑ j ∈ Finset.range m, x ^ j * aeval y (a j) :=
    Finset.sum_congr rfl (fun j hj => by
      rw [Function.update_of_ne (Finset.mem_range.mp hj).ne])
  rw [e, ← ha]; simp

theorem XLead.mem_succ {W : R} {d : ℕ} {t : K[X]} (h : XLead x y W d t) :
    W ∈ XLt K x y (d + 1) := by
  have e : W = (W - x ^ d * aeval y t) + x ^ d * aeval y t := by abel
  rw [e]
  exact Submodule.add_mem _ (XLt_mono x y (Nat.le_succ d) h) (gen_mem x y (Nat.lt_succ_self d) t)

theorem XLead.add_lt {W V : R} {d : ℕ} {t : K[X]} (h : XLead x y W d t)
    (hV : V ∈ XLt K x y d) : XLead x y (W + V) d t := by
  unfold XLead
  rw [show W + V - x ^ d * aeval y t = (W - x ^ d * aeval y t) + V by abel]
  exact Submodule.add_mem _ h hV

theorem XLead.neg {W : R} {d : ℕ} {t : K[X]} (h : XLead x y W d t) : XLead x y (-W) d (-t) := by
  unfold XLead
  rw [show -W - x ^ d * aeval y (-t) = -(W - x ^ d * aeval y t) by rw [map_neg]; noncomm_ring]
  exact Submodule.neg_mem _ h

theorem XLead.xpow {W : R} {d : ℕ} {t : K[X]} (h : XLead x y W d t) (k : ℕ) :
    XLead x y (x ^ k * W) (d + k) t := by
  unfold XLead
  rw [show x ^ k * W - x ^ (d + k) * aeval y t = x ^ k * (W - x ^ d * aeval y t) by
    rw [add_comm, pow_add]; noncomm_ring]
  exact xpow_mul x y h k

theorem XLead.mul_aeval {W : R} {d : ℕ} {t : K[X]} (h : XLead x y W d t) (q : K[X]) :
    XLead x y (W * aeval y q) d (t * q) := by
  unfold XLead
  rw [show W * aeval y q - x ^ d * aeval y (t * q) = (W - x ^ d * aeval y t) * aeval y q by
    rw [map_mul]; noncomm_ring]
  exact mul_aeval_right x y h q

theorem XLead.of_eq {W : R} {d : ℕ} {t : K[X]} (h : XLead x y W d t) {t' : K[X]} (e : t = t') :
    XLead x y W d t' := e ▸ h

theorem xlead_xpow (k : ℕ) : XLead x y (x ^ k) k (1 : K[X]) := by
  unfold XLead; rw [map_one, mul_one, sub_self]; exact Submodule.zero_mem _

theorem xlead_aeval (p : K[X]) : XLead x y (aeval y p) 0 p := by
  unfold XLead; rw [pow_zero, one_mul, sub_self]; exact Submodule.zero_mem _

variable {x y} (hxy : x * y = 1 + y * x)
include hxy

theorem mul_x {w : R} {d : ℕ} (hw : w ∈ XLt K x y d) : w * x ∈ XLt K x y (d + 1) := by
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨j, hj, p, rfl⟩ := hw
    rw [mul_assoc, push x y hxy, mul_sub, ← mul_assoc, ← pow_succ]
    exact Submodule.sub_mem _ (gen_mem x y (by omega) _) (gen_mem x y (by omega) _)
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [add_mul]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha

theorem mul_xpow {w : R} {d : ℕ} (hw : w ∈ XLt K x y d) (l : ℕ) :
    w * x ^ l ∈ XLt K x y (d + l) := by
  induction l with
  | zero => simpa using hw
  | succ l ih => rw [pow_succ, ← mul_assoc, ← add_assoc]; exact mul_x hxy ih

theorem aeval_comm_XLt (q : K[X]) :
    ∀ j, aeval y q * x ^ j - x ^ j * aeval y q ∈ XLt K x y j := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    have hp := push x y hxy q
    have e : aeval y q * x ^ (j + 1) - x ^ (j + 1) * aeval y q
        = (aeval y q * x ^ j - x ^ j * aeval y q) * x - x ^ j * aeval y (derivative q) := by
      rw [pow_succ, sub_mul, mul_assoc (x ^ j) (aeval y q) x, hp]; noncomm_ring
    rw [e]
    exact Submodule.sub_mem _ (mul_x hxy ih) (gen_mem x y (by omega) _)

theorem aeval_mul {w : R} {d : ℕ} (hw : w ∈ XLt K x y d) (q : K[X]) :
    aeval y q * w ∈ XLt K x y d := by
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨j, hj, p, rfl⟩ := hw
    have e : aeval y q * (x ^ j * aeval y p)
        = (aeval y q * x ^ j - x ^ j * aeval y q) * aeval y p + x ^ j * aeval y (q * p) := by
      rw [map_mul]; noncomm_ring
    rw [e]
    exact Submodule.add_mem _
      (mul_aeval_right x y (XLt_mono x y hj.le (aeval_comm_XLt hxy q j)) p) (gen_mem x y hj _)
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha

theorem mul_mem_XLt {v w : R} {d e : ℕ} (hv : v ∈ XLt K x y d) (hw : w ∈ XLt K x y e) :
    v * w ∈ XLt K x y (d + e) := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨j, hj, p, rfl⟩ := hv
    rw [mul_assoc]
    exact XLt_mono x y (by omega) (xpow_mul x y (aeval_mul hxy hw p) j)
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [add_mul]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha

theorem XLead.mul_x {W : R} {d : ℕ} {t : K[X]} (h : XLead x y W d t) :
    XLead x y (W * x) (d + 1) t := by
  unfold XLead
  have e : W * x - x ^ (d + 1) * aeval y t
      = (W - x ^ d * aeval y t) * x - x ^ d * aeval y (derivative t) := by
    rw [sub_mul, mul_assoc (x ^ d), push x y hxy, pow_succ]; noncomm_ring
  rw [e]
  exact Submodule.sub_mem _ (Weyl.mul_x hxy h) (gen_mem x y (Nat.lt_succ_self d) _)

theorem XLead.mul_xpow {W : R} {d : ℕ} {t : K[X]} (h : XLead x y W d t) (l : ℕ) :
    XLead x y (W * x ^ l) (d + l) t := by
  induction l with
  | zero => simpa using h
  | succ l ih => rw [pow_succ, ← mul_assoc, ← add_assoc]; exact ih.mul_x hxy

/-- The `K`-subalgebra of elements with an `x`-left representation. -/
def spanAlg : Subalgebra K R where
  carrier := {w | ∃ d, w ∈ XLt K x y d}
  mul_mem' := fun ⟨d, hd⟩ ⟨e, he⟩ => ⟨d + e, mul_mem_XLt hxy hd he⟩
  add_mem' := fun ⟨d, hd⟩ ⟨e, he⟩ =>
    ⟨max d e, Submodule.add_mem _ (XLt_mono x y (le_max_left d e) hd)
      (XLt_mono x y (le_max_right d e) he)⟩
  algebraMap_mem' := fun c => ⟨1, by simpa using gen_mem x y Nat.zero_lt_one (C c)⟩

theorem exists_XLt {u v : R} (hgen : Algebra.adjoin K {u, v} = ⊤)
    (hu : ∃ d, u ∈ XLt K x y d) (hv : ∃ d, v ∈ XLt K x y d) (w : R) : ∃ d, w ∈ XLt K x y d := by
  have hle : Algebra.adjoin K {u, v} ≤ spanAlg hxy := Algebra.adjoin_le (by
    intro z hz
    rcases hz with rfl | rfl
    · exact hu
    · exact hv)
  have hw : w ∈ Algebra.adjoin K {u, v} := by rw [hgen]; trivial
  exact hle hw

end Calculus
end Weyl
end Brachy

namespace Brachy
namespace Weyl
open Polynomial

section Shear
variable {K : Type*} [Field K] {R : Type*} [Ring R] [Algebra K R]

theorem smul_xpow_eq (x : R) (c : K) (l : ℕ) : c • x ^ l = x ^ l * algebraMap K R c := by
  rw [Algebra.smul_def, Algebra.commutes]

theorem XLead.mul_xpoly {x y : R} (hxy : x * y = 1 + y * x) {W : R} {d : ℕ} {s : K[X]}
    (h : XLead x y W d s) (q : K[X]) :
    XLead x y (W * aeval x q) (d + q.natDegree) (s * C q.leadingCoeff) := by
  have hl : ∀ (l : ℕ) (c : K), W * (c • x ^ l) = (W * x ^ l) * aeval y (C c) := by
    intro l c; rw [aeval_C, smul_xpow_eq, ← mul_assoc]
  have e : W * aeval x q = (W * x ^ q.natDegree) * aeval y (C q.leadingCoeff)
      + ∑ l ∈ Finset.range q.natDegree, (W * x ^ l) * aeval y (C (q.coeff l)) := by
    rw [aeval_eq_sum_range, Finset.sum_range_succ, mul_add, Finset.mul_sum]
    simp only [hl]
    rw [add_comm]; rfl
  rw [e]
  refine ((h.mul_xpow hxy q.natDegree).mul_aeval x y (C q.leadingCoeff)).add_lt x y ?_
  refine Submodule.sum_mem _ (fun l hl => ?_)
  have hl' := Finset.mem_range.mp hl
  exact mul_aeval_right x y (XLt_mono x y (by omega) ((h.mul_xpow hxy l).mem_succ x y)) _

/-- Leading term of `(y' + ε x^k)^n T(x) + Σ_{i<n} (y' + ε x^k)^i B_i(x)` in the pair `(x, y')`. -/
theorem shear_lead {x y' : R} (hxy : x * y' = 1 + y' * x) (ε : K) {k : ℕ} (hk : 1 ≤ k) (n : ℕ)
    (T : K[X]) (B : ℕ → K[X]) (hB : ∀ i < n, (B i).natDegree < k) :
    XLead x y' ((y' + algebraMap K R ε * x ^ k) ^ n * aeval x T
        + ∑ i ∈ Finset.range n, (y' + algebraMap K R ε * x ^ k) ^ i * aeval x (B i))
      (n * k + T.natDegree) (C ε ^ n * C T.leadingCoeff) := by
  set Y := y' + algebraMap K R ε * x ^ k with hY
  have hpow : ∀ i, XLead x y' (Y ^ i) (i * k) (C ε ^ i) := by
    intro i
    induction i with
    | zero => simpa using xlead_aeval x y' (1 : K[X])
    | succ i ih =>
      have e : Y ^ (i + 1) = (x ^ k * Y ^ i) * aeval y' (C ε) + aeval y' (X : K[X]) * Y ^ i := by
        rw [pow_succ', aeval_C, aeval_X]
        generalize Y ^ i = Z
        rw [hY, add_mul, mul_assoc (algebraMap K R ε), Algebra.commutes ε (x ^ k * Z)]
        abel
      rw [e, Nat.succ_mul, pow_succ]
      refine ((ih.xpow x y' k).mul_aeval x y' (C ε)).add_lt x y' ?_
      exact XLt_mono x y' (by omega) (aeval_mul hxy (ih.mem_succ x y') X)
  refine ((hpow n).mul_xpoly hxy T).add_lt x y' ?_
  refine Submodule.sum_mem _ (fun i hi => ?_)
  have hi' := Finset.mem_range.mp hi
  have hdeg := hB i hi'
  have hle : (i + 1) * k ≤ n * k := Nat.mul_le_mul_right k (by omega)
  have hmem := ((hpow i).mul_xpoly hxy (B i)).mem_succ x y'
  refine XLt_mono x y' ?_ hmem
  calc i * k + (B i).natDegree + 1 ≤ i * k + k := by omega
    _ = (i + 1) * k := by ring
    _ ≤ n * k := hle
    _ ≤ n * k + T.natDegree := Nat.le_add_right _ _

/-- Strip zero top coefficients: every element of `XLt a b N` is `0` or has a nonzero leading term. -/
theorem top_exists (a b : R) : ∀ (N : ℕ) (W : R), W ∈ XLt K a b N →
    W = 0 ∨ ∃ (n : ℕ) (t : K[X]), t ≠ 0 ∧ XLead a b W n t := by
  intro N
  induction N with
  | zero =>
    intro W hW
    obtain ⟨c, hc⟩ := rep_of_XLt a b hW
    left; simpa using hc
  | succ N ih =>
    intro W hW
    obtain ⟨c, hc⟩ := rep_of_XLt a b hW
    rw [Finset.sum_range_succ] at hc
    by_cases h0 : c N = 0
    · rw [h0, map_zero, mul_zero, add_zero] at hc
      exact ih W (hc ▸ sum_mem_XLt a b N c)
    · right
      refine ⟨N, c N, h0, ?_⟩
      unfold XLead
      rw [hc, add_sub_cancel_right]
      exact sum_mem_XLt a b N c

end Shear

end Weyl
end Brachy

namespace Brachy
namespace Weyl
open Polynomial

section Main
variable {K : Type*} [Field K] [CharZero K] {R : Type*} [Ring R] [Algebra K R]
variable {S : Type*} [Ring S] {f : R → S} (hf : IsBrachy f)
include hf

theorem lemma_11_2' {x y : R} (hxy : x * y = 1 + y * x) {W0 : R} {m : ℕ} {t : K[X]}
    (h : XLead x y W0 m t) (hm : Even m) (ht : t ≠ 0) (P : K[X]) :
    f (W0 + aeval y P) = f W0 + f (aeval y P) := by
  obtain ⟨a, hW, ham⟩ := rep_of_XLead x y h
  rw [hW]
  exact lemma_11_2 x y hxy hf m hm a (by rw [ham]; exact ht) P

theorem thm1_sum (x : R) (s : Finset ℕ) (t : ℕ → K) : ∀ y : R, x * y = 1 + y * x →
    f (y + ∑ k ∈ s, algebraMap K R (t k) * x ^ k)
      = f y + f (∑ k ∈ s, algebraMap K R (t k) * x ^ k) := by
  induction s using Finset.induction_on with
  | empty => intro y _; simp [hf.map_zero]
  | insert a s ha ih =>
    intro y hxy
    rw [Finset.sum_insert ha]
    set T := ∑ k ∈ s, algebraMap K R (t k) * x ^ k with hT
    have hxT : Commute x T := Commute.sum_right _ _ _ (fun k _ =>
      (Algebra.commute_algebraMap_left (t k) x).symm.mul_right (Commute.pow_right (Commute.refl x) k))
    have hy'' : x * (y + T) = 1 + (y + T) * x := by rw [mul_add, hxy, hxT.eq, add_mul]; abel
    have hcomm : Commute (algebraMap K R (t a) * x ^ a) T :=
      Commute.sum_right _ _ _ (fun k _ => commute_xpoly x (t a) (t k) a k)
    calc f (y + (algebraMap K R (t a) * x ^ a + T))
        = f (algebraMap K R (t a) * x ^ a + (y + T)) := by congr 1; abel
      _ = f (algebraMap K R (t a) * x ^ a) + f (y + T) := thm1 hf a x (y + T) hy'' (t a)
      _ = f (algebraMap K R (t a) * x ^ a) + (f y + f T) := by rw [ih y hxy]
      _ = f y + f (algebraMap K R (t a) * x ^ a + T) := by rw [hf.map_add_of_commute hcomm]; abel

/-- Theorem 1 for every polynomial in `x`. -/
theorem thm1poly (x y : R) (hxy : x * y = 1 + y * x) (q : K[X]) :
    f (aeval x q + y) = f (aeval x q) + f y := by
  have e : aeval x q = ∑ k ∈ Finset.range (q.natDegree + 1), algebraMap K R (q.coeff k) * x ^ k := by
    rw [aeval_eq_sum_range]; simp only [Algebra.smul_def]
  rw [e, add_comm, thm1_sum hf x _ _ y hxy, add_comm]

/-- `(γ y, q(x))` is summable. -/
theorem scaled_thm1 (x y : R) (hxy : x * y = 1 + y * x) (γ : K) (q : K[X]) :
    f (algebraMap K R γ * y + aeval x q) = f (algebraMap K R γ * y) + f (aeval x q) := by
  by_cases hγ : γ = 0
  · subst hγ; simp [hf.map_zero]
  have hw : (γ⁻¹ • x) * (γ • y) = 1 + (γ • y) * (γ⁻¹ • x) := by
    rw [smul_mul_smul_comm, smul_mul_smul_comm, inv_mul_cancel₀ hγ, mul_inv_cancel₀ hγ, one_smul,
      one_smul, hxy]
  have hq : aeval x q = aeval (γ⁻¹ • x) (q.comp (C γ * X)) := by
    rw [aeval_comp]; congr 1
    rw [map_mul, aeval_C, aeval_X, ← Algebra.smul_def, smul_smul, mul_inv_cancel₀ hγ, one_smul]
  have h := thm1poly hf (γ⁻¹ • x) (γ • y) hw (q.comp (C γ * X))
  rw [← hq, ← Algebra.smul_def] at *
  rw [add_comm, h, add_comm]

include K in
theorem two_cancel {a b : S} (h : (2 : S) * a = 2 * b) : a = b := by
  have h1 : algebraMap K R (1 / 2) * (2 : R) = 1 := by
    rw [show (2 : R) = algebraMap K R 2 from (map_ofNat (algebraMap K R) 2).symm, ← map_mul]
    norm_num
  have h2 := congrArg f h1
  rw [hf.map_mul, hf.map_one, show (2 : R) = ((2 : ℕ) : R) by norm_num, hf.map_natCast] at h2
  norm_num at h2
  calc a = (f (algebraMap K R (1 / 2)) * 2) * a := by rw [h2, one_mul]
    _ = (f (algebraMap K R (1 / 2)) * 2) * b := by rw [mul_assoc, h, ← mul_assoc]
    _ = b := by rw [h2, one_mul]

/-- Case 4 core (odd `y`-degree `n`): with a big shear exponent `k` of the right parity,
`f(W + 2y) = f W + 2 f y`. -/
theorem case4_core (x y : R) (hxy : x * y = 1 + y * x) (n k : ℕ) (hn : Odd n) (hk1 : 1 ≤ k)
    (T : K[X]) (B : ℕ → K[X]) (hT : T ≠ 0) (hkB : ∀ i < n, (B i).natDegree < k)
    (hkpar : k % 2 = T.natDegree % 2) (hn1 : n = 1 → 1 ≤ T.natDegree) :
    f ((y ^ n * aeval x T + ∑ i ∈ Finset.range n, y ^ i * aeval x (B i)) + (y + y))
      = f (y ^ n * aeval x T + ∑ i ∈ Finset.range n, y ^ i * aeval x (B i)) + (f y + f y) := by
  set W := y ^ n * aeval x T + ∑ i ∈ Finset.range n, y ^ i * aeval x (B i) with hW
  have hc : ∀ ε : K, x * (algebraMap K R ε * x ^ k) = algebraMap K R ε * x ^ k * x := by
    intro ε
    rw [← mul_assoc, ← Algebra.commutes ε x, mul_assoc, ← pow_succ', pow_succ, ← mul_assoc]
  have hweyl : ∀ ε : K, x * (y - algebraMap K R ε * x ^ k)
      = 1 + (y - algebraMap K R ε * x ^ k) * x := by
    intro ε; rw [mul_sub, hxy, hc, sub_mul]; abel
  have hpar : Even (n * k + T.natDegree) := by
    rw [Nat.even_iff]
    have h1 := Nat.odd_iff.mp hn
    rw [Nat.add_mod, Nat.mul_mod, h1, hkpar]; omega
  have hlead : ∀ ε : K, XLead x (y - algebraMap K R ε * x ^ k) W (n * k + T.natDegree)
      (C ε ^ n * C T.leadingCoeff) := by
    intro ε
    have L := shear_lead (hweyl ε) ε hk1 n T B hkB
    rwa [sub_add_cancel] at L
  have hne : ∀ ε : K, ε ≠ 0 → C ε ^ n * C T.leadingCoeff ≠ 0 := fun ε hε =>
    mul_ne_zero (pow_ne_zero _ (C_ne_zero.mpr hε)) (C_ne_zero.mpr (leadingCoeff_ne_zero.mpr hT))
  -- step A: shear with ε = -1
  have sA := lemma_11_2' hf (hweyl (-1)) (hlead (-1)) hpar (hne (-1) (by norm_num)) (X : K[X])
  rw [aeval_X] at sA
  have hA : y - algebraMap K R (-1) * x ^ k = algebraMap K R 1 * x ^ k + y := by
    simp only [map_neg, map_one]; noncomm_ring
  rw [hA, thm1 hf k x y hxy 1, map_one, one_mul] at sA
  -- sA : f (W + (x^k + y)) = f W + (f (x^k) + f y)
  -- step B: shear with ε = 1
  have hk_lt : k < n * k + T.natDegree := by
    rcases (show n = 1 ∨ 3 ≤ n by obtain ⟨r, hr⟩ := hn; omega) with h1 | h3
    · have := hn1 h1; subst h1; omega
    · calc k < 3 * k := by omega
        _ ≤ n * k := Nat.mul_le_mul_right k h3
        _ ≤ n * k + T.natDegree := Nat.le_add_right _ _
  have hmem : x ^ k + y ∈ XLt K x (y - algebraMap K R 1 * x ^ k) (n * k + T.natDegree) := by
    have e : x ^ k + y = x ^ 0 * aeval (y - algebraMap K R 1 * x ^ k) (X : K[X])
        + x ^ k * aeval (y - algebraMap K R 1 * x ^ k) (C (2 : K)) := by
      simp only [aeval_X, aeval_C, map_one, one_mul, pow_zero, map_ofNat]; noncomm_ring
    rw [e]
    exact Submodule.add_mem _ (gen_mem x _ (by omega) _) (gen_mem x _ hk_lt _)
  have sB := lemma_11_2' hf (hweyl 1) ((hlead 1).add_lt x _ hmem) hpar (hne 1 one_ne_zero)
    (X : K[X])
  rw [aeval_X] at sB
  have hB1 : y - algebraMap K R 1 * x ^ k = algebraMap K R (-1) * x ^ k + y := by
    simp only [map_neg, map_one]; noncomm_ring
  have e2 : W + (x ^ k + y) + (y - algebraMap K R 1 * x ^ k) = W + (y + y) := by
    simp only [map_one, one_mul]; abel
  rw [e2, sA, hB1, thm1 hf k x y hxy (-1), map_neg, map_one, neg_one_mul, hf.map_neg] at sB
  rw [sB]; abel

theorem y_addable (x y : R) (hxy : x * y = 1 + y * x) (hgen : Algebra.adjoin K {x, y} = ⊤)
    (W : R) : f (W + y) = f W + f y := by
  have hyx : y * (-x) = 1 + (-x) * y := by rw [mul_neg, neg_mul, hxy]; abel
  have hxmem : x ∈ XLt K y (-x) 1 := by simpa using gen_mem y (-x) Nat.zero_lt_one (-X : K[X])
  have hymem : y ∈ XLt K y (-x) 2 := by simpa using gen_mem y (-x) (by norm_num : 1 < 2) (1 : K[X])
  have hspanY : ∀ w, ∃ d, w ∈ XLt K y (-x) d := exists_XLt hyx hgen ⟨1, hxmem⟩ ⟨2, hymem⟩
  have hyX : y ∈ XLt K x y 1 := by simpa using gen_mem x y Nat.zero_lt_one (X : K[X])
  have hxX : x ∈ XLt K x y 2 := by simpa using gen_mem x y (by norm_num : 1 < 2) (1 : K[X])
  have hspanX : ∀ w, ∃ d, w ∈ XLt K x y d := exists_XLt hxy hgen ⟨2, hxX⟩ ⟨1, hyX⟩
  have hcomp : ∀ p : K[X], aeval (-x) p = aeval x (p.comp (-X)) := by
    intro p; rw [aeval_comp]; simp
  obtain ⟨N, hN⟩ := hspanY W
  rcases top_exists y (-x) N W hN with h0 | ⟨n, t, ht, hlead⟩
  · rw [h0, zero_add, hf.map_zero, zero_add]
  rcases Nat.even_or_odd n with hn | hn
  · rcases Nat.eq_zero_or_pos n with hn0 | hn0
    · -- `W` is a polynomial in `x`
      subst hn0
      have hW : W = aeval (-x) t := by
        have h1 := hlead
        unfold XLead at h1
        obtain ⟨c, hc⟩ := rep_of_XLt y (-x) h1
        rw [Finset.sum_range_zero, pow_zero, one_mul, sub_eq_zero] at hc
        exact hc
      rw [hW, hcomp]
      exact thm1poly hf x y hxy _
    · -- Case 3: even `y`-degree `n ≥ 2`
      obtain ⟨M, hM⟩ := hspanX W
      have hev : Even (2 * M + 2) := ⟨M + 1, by omega⟩
      have hxe : aeval (-x) ((X : K[X]) ^ (2 * M + 2)) = x ^ (2 * M + 2) := by
        rw [map_pow, aeval_X, hev.neg_pow]
      have hle : XLead x y (W + x ^ (2 * M + 2)) (2 * M + 2) (1 : K[X]) := by
        unfold XLead
        rw [map_one, mul_one, add_sub_cancel_right]
        exact XLt_mono x y (by omega) hM
      have s1 := lemma_11_2' hf hyx hlead hn ht ((X : K[X]) ^ (2 * M + 2))
      have s2 := lemma_11_2' hf hxy hle hev one_ne_zero (X : K[X])
      obtain ⟨r, hr⟩ := hn
      have hlead2 : XLead y (-x) (W + y) n t :=
        hlead.add_lt y (-x) (XLt_mono y (-x) (by omega) hymem)
      have s3 := lemma_11_2' hf hyx hlead2 ⟨r, hr⟩ ht ((X : K[X]) ^ (2 * M + 2))
      rw [hxe] at s1 s3
      rw [aeval_X] at s2
      have key : f (W + y) + f (x ^ (2 * M + 2)) = f W + f (x ^ (2 * M + 2)) + f y := by
        rw [← s3, add_right_comm, s2, s1]
      calc f (W + y) = (f (W + y) + f (x ^ (2 * M + 2))) - f (x ^ (2 * M + 2)) := by abel
        _ = (f W + f (x ^ (2 * M + 2)) + f y) - f (x ^ (2 * M + 2)) := by rw [key]
        _ = f W + f y := by abel
  · -- Case 4: odd `y`-degree
    have hlow := hlead
    unfold XLead at hlow
    obtain ⟨b, hb⟩ := rep_of_XLt y (-x) hlow
    simp only [hcomp] at hb
    set T := t.comp (-X) with hTdef
    set B : ℕ → K[X] := fun i => (b i).comp (-X) with hBdef
    have hWrep : W = y ^ n * aeval x T + ∑ i ∈ Finset.range n, y ^ i * aeval x (B i) := by
      rw [sub_eq_iff_eq_add] at hb; rw [hb, add_comm]
    have hdegT : T.natDegree = t.natDegree := by
      rw [hTdef, natDegree_comp]; simp
    have hT : T ≠ 0 := by
      intro h0; apply ht
      have := congrArg (fun p => p.comp (-X)) h0
      simpa [hTdef, comp_assoc] using this
    by_cases hspec : n = 1 ∧ T.natDegree = 0
    · -- `W = τ y + q(x)`
      obtain ⟨hn1, hd0⟩ := hspec
      subst hn1
      obtain ⟨τ, hτ⟩ : ∃ τ, T = C τ := ⟨T.coeff 0, eq_C_of_natDegree_eq_zero hd0⟩
      have hW1 : W = algebraMap K R τ * y + aeval x (B 0) := by
        rw [hWrep, hτ, aeval_C, pow_one, Finset.sum_range_one, pow_zero, one_mul,
          ← Algebra.commutes]
      have hW2 : W + y = algebraMap K R (τ + 1) * y + aeval x (B 0) := by
        rw [hW1, map_add, map_one]; noncomm_ring
      rw [hW2, scaled_thm1 hf x y hxy, hW1, scaled_thm1 hf x y hxy, map_add, map_one, add_mul,
        one_mul, hf.map_add_of_commute ((Algebra.commute_algebraMap_left τ y).mul_left
          (Commute.refl y))]
      abel
    -- general odd case: choose the shear exponent
    set Dsum := ∑ i ∈ Finset.range n, (B i).natDegree
    set k := 2 * Dsum + 2 + T.natDegree % 2 with hk
    have hkB : ∀ i < n, (B i).natDegree < k := by
      intro i hi
      have := Finset.single_le_sum (f := fun i => (B i).natDegree) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr hi)
      omega
    have hkpar : k % 2 = T.natDegree % 2 := by omega
    have hn1 : n = 1 → 1 ≤ T.natDegree := by
      intro h1; by_contra hc; exact hspec ⟨h1, by omega⟩
    have core := case4_core hf x y hxy n k hn (by omega) T B hT hkB hkpar hn1
    have core2 := case4_core hf x y hxy n k hn (by omega) (C 2 * T) (fun i => C 2 * B i)
      (mul_ne_zero (C_ne_zero.mpr two_ne_zero) hT)
      (fun i hi => by rw [natDegree_C_mul two_ne_zero]; exact hkB i hi)
      (by rw [natDegree_C_mul two_ne_zero]; exact hkpar)
      (fun h => by rw [natDegree_C_mul two_ne_zero]; exact hn1 h)
    rw [← hWrep] at core
    have hdbl : y ^ n * aeval x (C 2 * T) + ∑ i ∈ Finset.range n, y ^ i * aeval x (C 2 * B i)
        = W + W := by
      have h2 : ∀ p : K[X], aeval x (C 2 * p) = aeval x p + aeval x p := by
        intro p; rw [show (C 2 * p : K[X]) = p + p by rw [C_ofNat]; ring, map_add]
      simp only [h2, mul_add, Finset.sum_add_distrib]
      rw [hWrep]; abel
    rw [hdbl] at core2
    have e1 : W + W + (y + y) = (2 : R) * (W + y) := by rw [two_mul]; abel
    have e2 : W + W = (2 : R) * W := by rw [two_mul]
    have h2R : f (2 : R) = 2 := by
      rw [show (2 : R) = ((2 : ℕ) : R) by norm_num, hf.map_natCast]; norm_num
    rw [e1, e2, hf.map_mul, hf.map_mul, h2R] at core2
    apply two_cancel (K := K) hf
    rw [core2, mul_add, two_mul (f y)]

end Main
end Weyl
end Brachy

namespace Brachy
namespace Weyl
open Polynomial

section Final
variable {K : Type*} [Field K] [CharZero K] {R : Type*} [Ring R] [Algebra K R]
variable {S : Type*} [Ring S] {f : R → S} (hf : IsBrachy f)
include hf

/-- `a` is addable: `(a, z)` is summable for every `z`. -/
def IsAdd (f : R → S) (a : R) : Prop := ∀ z, f (a + z) = f a + f z

omit [CharZero K] in
theorem IsAdd.zero : IsAdd f 0 := fun z => by rw [zero_add, hf.map_zero, zero_add]

omit [CharZero K] in
theorem IsAdd.add {a b : R} (ha : IsAdd f a) (hb : IsAdd f b) : IsAdd f (a + b) := by
  intro z
  rw [add_assoc, ha, hb, ha b, add_assoc]

omit [CharZero K] in
theorem IsAdd.sub {a b : R} (ha : IsAdd f a) (hb : IsAdd f b) : IsAdd f (a - b) := by
  have hneg : ∀ z, f (-b + z) = f z - f b := by
    intro z
    have h := hb (-b + z)
    rw [← add_assoc, add_neg_cancel, zero_add] at h
    rw [h]; abel
  have h0 := hneg 0
  rw [add_zero, hf.map_zero, zero_sub] at h0
  intro z
  rw [sub_eq_add_neg, add_assoc, ha, hneg, ha (-b), h0]; abel

/-- **Theorem 11** (agy, Round 7), formalized: let `K` be a field of characteristic `0`, `R` a
`K`-algebra generated by `x, y` with `x y = 1 + y x` (e.g. the first Weyl algebra `A₁(K)`).
Then every brachymorphism `f : R → S` (`f (a b) = f a f b`, `f (1 + a) = 1 + f a`) is additive. -/
theorem weyl_addable (x y : R) (hxy : x * y = 1 + y * x) (hgen : Algebra.adjoin K {x, y} = ⊤)
    (a b : R) : f (a + b) = f a + f b := by
  -- `y + c x^k` is addable for all `c, k`
  have hyk : ∀ (c : K) (k : ℕ), IsAdd f (y + algebraMap K R c * x ^ k) := by
    intro c k
    have hc : x * (algebraMap K R c * x ^ k) = algebraMap K R c * x ^ k * x := by
      rw [← mul_assoc, ← Algebra.commutes c x, mul_assoc, ← pow_succ', pow_succ, ← mul_assoc]
    have hw : x * (y + algebraMap K R c * x ^ k) = 1 + (y + algebraMap K R c * x ^ k) * x := by
      rw [mul_add, hxy, hc, add_mul]; abel
    have hgen' : Algebra.adjoin K {x, y + algebraMap K R c * x ^ k} = ⊤ := by
      rw [eq_top_iff, ← hgen]
      apply Algebra.adjoin_le
      intro z hz
      rcases hz with h | h
      · rw [h]; exact Algebra.subset_adjoin (Set.mem_insert _ _)
      · rw [Set.mem_singleton_iff.mp h]
        have h1 : y + algebraMap K R c * x ^ k ∈ Algebra.adjoin K {x, y + algebraMap K R c * x ^ k} :=
          Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)
        have h2 : x ∈ Algebra.adjoin K {x, y + algebraMap K R c * x ^ k} :=
          Algebra.subset_adjoin (Set.mem_insert _ _)
        have h3 : algebraMap K R c * x ^ k ∈ Algebra.adjoin K {x, y + algebraMap K R c * x ^ k} :=
          Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ c) (Subalgebra.pow_mem _ h2 k)
        have := Subalgebra.sub_mem _ h1 h3
        rwa [add_sub_cancel_right] at this
    intro z
    rw [add_comm, y_addable hf x _ hw hgen' z, add_comm]
  have hy : IsAdd f y := by
    have := hyk 0 0
    simpa using this
  -- every polynomial in `x` is addable
  have hxk : ∀ (c : K) (k : ℕ), IsAdd f (algebraMap K R c * x ^ k) := by
    intro c k
    have := (hyk c k).sub hf hy
    rwa [add_sub_cancel_left] at this
  have hpoly : ∀ q : K[X], IsAdd f (aeval x q) := by
    intro q
    rw [aeval_eq_sum_range]
    refine Finset.sum_induction _ (IsAdd f) (fun _ _ h1 h2 => h1.add hf h2) (IsAdd.zero hf) ?_
    intro k _
    rw [Algebra.smul_def]; exact hxk _ k
  have hcomp : ∀ p : K[X], aeval (-x) p = aeval x (p.comp (-X)) := by
    intro p; rw [aeval_comp]; simp
  -- `f (Σ y^i P_i(x)) = Σ f(y)^i f(P_i(x))`
  have hfpoly : ∀ (d : ℕ) (c : ℕ → K[X]),
      f (∑ i ∈ Finset.range d, y ^ i * aeval (-x) (c i))
        = ∑ i ∈ Finset.range d, f y ^ i * f (aeval (-x) (c i)) := by
    intro d
    induction d with
    | zero => intro c; simp [hf.map_zero]
    | succ d ih =>
      intro c
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      have e : ∑ i ∈ Finset.range d, y ^ (i + 1) * aeval (-x) (c (i + 1))
          = y * ∑ i ∈ Finset.range d, y ^ i * aeval (-x) (c (i + 1)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ => by rw [pow_succ', mul_assoc])
      rw [e]
      simp only [pow_zero, one_mul]
      rw [add_comm (y * _), hcomp (c 0), hpoly, ← hcomp, hf.map_mul, ih (fun i => c (i + 1)),
        Finset.mul_sum, add_comm]
      congr 1
      exact Finset.sum_congr rfl (fun i _ => by rw [pow_succ', mul_assoc])
  -- spanning by `y`-left representations
  have hyx : y * (-x) = 1 + (-x) * y := by rw [mul_neg, neg_mul, hxy]; abel
  have hxmem : x ∈ XLt K y (-x) 1 := by simpa using gen_mem y (-x) Nat.zero_lt_one (-X : K[X])
  have hymem : y ∈ XLt K y (-x) 2 := by simpa using gen_mem y (-x) (by norm_num : 1 < 2) (1 : K[X])
  obtain ⟨da, ha⟩ := exists_XLt hyx hgen ⟨1, hxmem⟩ ⟨2, hymem⟩ a
  obtain ⟨db, hb⟩ := exists_XLt hyx hgen ⟨1, hxmem⟩ ⟨2, hymem⟩ b
  obtain ⟨ca, hca⟩ := rep_of_XLt y (-x) (XLt_mono y (-x) (le_max_left da db) ha)
  obtain ⟨cb, hcb⟩ := rep_of_XLt y (-x) (XLt_mono y (-x) (le_max_right da db) hb)
  have hab : a + b = ∑ i ∈ Finset.range (max da db), y ^ i * aeval (-x) (ca i + cb i) := by
    rw [hca, hcb, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by rw [map_add, mul_add])
  rw [hab, hfpoly, hca, hcb, hfpoly, hfpoly, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_add, hcomp (ca i), hpoly, ← hcomp, mul_add]

end Final
end Weyl
end Brachy

/-! ## The first Weyl algebra itself -/

namespace Brachy

/-- The defining relation `x y = 1 + y x` of `A₁(K)` on the free algebra `K⟨x, y⟩`
(`x = ι true`, `y = ι false`). -/
def weylRel (K : Type*) [Field K] : FreeAlgebra K Bool → FreeAlgebra K Bool → Prop :=
  fun a b => a = FreeAlgebra.ι K true * FreeAlgebra.ι K false
    ∧ b = 1 + FreeAlgebra.ι K false * FreeAlgebra.ι K true

/-- The first Weyl algebra `A₁(K) = K⟨x, y⟩ / (x y - y x - 1)`. -/
abbrev WeylA1 (K : Type*) [Field K] := RingQuot (weylRel K)

/-- **Wehrung's open question (arXiv 2405.08364, line 1519), answered for characteristic 0:**
for every field `K` of characteristic `0`, the first Weyl algebra `A₁(K)` is addable: every map
`f : A₁(K) → S` into a ring with `f (a b) = f a f b` and `f (1 + a) = 1 + f a` is additive. -/
theorem weylA1_addable (K : Type*) [Field K] [CharZero K] {S : Type*} [Ring S]
    {f : WeylA1 K → S} (hf : IsBrachy f) (a b : WeylA1 K) : f (a + b) = f a + f b := by
  set π := RingQuot.mkAlgHom K (weylRel K)
  have hxy : π (FreeAlgebra.ι K true) * π (FreeAlgebra.ι K false)
      = 1 + π (FreeAlgebra.ι K false) * π (FreeAlgebra.ι K true) := by
    have h := RingQuot.mkAlgHom_rel K (s := weylRel K) (x := FreeAlgebra.ι K true * FreeAlgebra.ι K false)
      (y := 1 + FreeAlgebra.ι K false * FreeAlgebra.ι K true) ⟨rfl, rfl⟩
    simpa only [map_mul, map_add, map_one] using h
  have hgen : Algebra.adjoin K {π (FreeAlgebra.ι K true), π (FreeAlgebra.ι K false)} = ⊤ := by
    have h2 : ({π (FreeAlgebra.ι K true), π (FreeAlgebra.ι K false)} : Set (WeylA1 K))
        = π '' Set.range (FreeAlgebra.ι K : Bool → FreeAlgebra K Bool) := by
      ext z
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image, Set.mem_range]
      constructor
      · rintro (rfl | rfl)
        · exact ⟨_, ⟨true, rfl⟩, rfl⟩
        · exact ⟨_, ⟨false, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
        cases i
        · right; rfl
        · left; rfl
    rw [h2, Algebra.adjoin_image, FreeAlgebra.adjoin_range_ι, Algebra.map_top,
      AlgHom.range_eq_top]
    exact RingQuot.mkAlgHom_surjective K (weylRel K)
  exact Weyl.weyl_addable hf _ _ hxy hgen a b

end Brachy

#print axioms Brachy.weylA1_addable
