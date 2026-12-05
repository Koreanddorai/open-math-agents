import Mathlib

/-!
# Brachymorphisms and the pair `(x², y)` with `x y = 1 + y x`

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

/-- The basic step: if `a b = 1 + b a` and `Δ = f (a + b) - f a - f b`,
then `Δ + f a * [f b, Δ] = 0`. -/
theorem key_step (a b : R) (hab : a * b = 1 + b * a) (Δ : S)
    (hΔ : Δ = f (a + b) - f a - f b) :
    Δ + f a * (f b * Δ - Δ * f b) = 0 := by
  have hS := hf.comm_rel hab
  have hE : a * b - b * a - 1 = 0 := by rw [hab]; abel
  have hR : (1 + a * b) * (a + b) = (1 + a * (a + b)) * b := by
    rw [← sub_eq_zero]
    have h : (1 + a * b) * (a + b) - (1 + a * (a + b)) * b
        = -(a * (a * b - b * a - 1)) := by noncomm_ring
    rw [h, hE]; simp
  have hF := congrArg f hR
  simp only [hf.map_mul, hf.map_one_add] at hF
  subst hΔ
  have h : (f (a + b) - f a - f b)
        + f a * (f b * (f (a + b) - f a - f b) - (f (a + b) - f a - f b) * f b)
      = ((1 + f a * f b) * f (a + b) - (1 + f a * f (a + b)) * f b)
        + f a * (f a * f b - f b * f a - 1) := by noncomm_ring
  rw [h, hF, sub_self, hS]; simp

/-- If `a b = 1 + b a`, then `(a, b)` is summable. -/
theorem map_add_of_comm (a b : R) (hab : a * b = 1 + b * a) :
    f (a + b) = f a + f b := by
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = f (a + b) - f a - f b := ⟨_, rfl⟩
  have h1 := hf.key_step a b hab Δ hΔ
  have hab' : (a + 1) * b = 1 + b * (a + 1) := by rw [add_mul, hab]; noncomm_ring
  have h2 := hf.key_step (a + 1) b hab' Δ (by
    rw [hΔ, show a + 1 + b = (a + b) + 1 by abel, hf.map_add_one, hf.map_add_one]
    abel)
  rw [hf.map_add_one] at h2
  have hc : f b * Δ - Δ * f b = 0 := by
    have h : f b * Δ - Δ * f b
        = (Δ + (f a + 1) * (f b * Δ - Δ * f b)) - (Δ + f a * (f b * Δ - Δ * f b)) := by
      noncomm_ring
    rw [h, h1, h2, sub_zero]
  have h0 : Δ = 0 := by
    have h := h1
    rwa [hc, mul_zero, add_zero] at h
  have h := hΔ.symm.trans h0
  rw [sub_sub, sub_eq_zero] at h
  exact h

/-- Step 2 for the square: `2 Δ + f x * [f y, Δ] = 0`. -/
theorem sq_step (x y : R) (h : x * y = 1 + y * x) (Δ : S)
    (hΔ : Δ = f (x ^ 2 + y) - f x ^ 2 - f y) :
    2 * Δ + f x * (f y * Δ - Δ * f y) = 0 := by
  have hS := hf.comm_rel h
  have hE : x * y - y * x - 1 = 0 := by rw [h]; abel
  have hR : (2 + x * y) * (x ^ 2 + y) = (2 + x * (x ^ 2 + y)) * y := by
    rw [← sub_eq_zero]
    have h' : (2 + x * y) * (x ^ 2 + y) - (2 + x * (x ^ 2 + y)) * y
        = -(x * (x * (x * y - y * x - 1) + (x * y - y * x - 1) * x)) := by noncomm_ring
    rw [h', hE]; simp
  have hF := congrArg f hR
  simp only [hf.map_mul, hf.map_two_add] at hF
  subst hΔ
  have h' : 2 * (f (x ^ 2 + y) - f x ^ 2 - f y)
        + f x * (f y * (f (x ^ 2 + y) - f x ^ 2 - f y) - (f (x ^ 2 + y) - f x ^ 2 - f y) * f y)
      = ((2 + f x * f y) * f (x ^ 2 + y) - (2 + f x * f (x ^ 2 + y)) * f y)
        + f x * (f x * (f x * f y - f y * f x - 1) + (f x * f y - f y * f x - 1) * f x) := by
    noncomm_ring
  rw [h', hF, sub_self, hS]; simp

/-- **Main theorem.** In any ring, if `x y = 1 + y x` then every brachymorphism `f` satisfies
`f (x ^ 2 + y) = f (x ^ 2) + f y`. In particular `(x², y)` is summable in the Weyl algebra
`A₁(K)` over every commutative ring `K` (answering Wehrung's question for `K = ℚ`). -/
theorem map_sq_add (x y : R) (h : x * y = 1 + y * x) :
    f (x ^ 2 + y) = f (x ^ 2) + f y := by
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = f (x ^ 2 + y) - f x ^ 2 - f y := ⟨_, rfl⟩
  have hS := hf.comm_rel h
  have hE : x * y - y * x - 1 = 0 := by rw [h]; abel
  -- z = x² + y also satisfies x z = 1 + z x
  have hxz : x * (x ^ 2 + y) = 1 + (x ^ 2 + y) * x := by
    rw [← sub_eq_zero]
    have h' : x * (x ^ 2 + y) - (1 + (x ^ 2 + y) * x) = x * y - y * x - 1 := by noncomm_ring
    rw [h', hE]
  have hSz := hf.comm_rel hxz
  -- [f x, Δ] = 0
  have hXΔ : f x * Δ - Δ * f x = 0 := by
    have h' : f x * Δ - Δ * f x
        = (f x * f (x ^ 2 + y) - f (x ^ 2 + y) * f x - 1) - (f x * f y - f y * f x - 1) := by
      rw [hΔ]; noncomm_ring
    rw [h', hSz, hS, sub_zero]
  -- step 2 at x and at x + 1
  have h1 := hf.sq_step x y h Δ hΔ
  have hx1 : (x + 1) * y = 1 + y * (x + 1) := by rw [add_mul, h]; noncomm_ring
  have hxz2 : x * (x + (x ^ 2 + y)) = 1 + (x + (x ^ 2 + y)) * x := by
    rw [← sub_eq_zero]
    have h' : x * (x + (x ^ 2 + y)) - (1 + (x + (x ^ 2 + y)) * x) = x * y - y * x - 1 := by
      noncomm_ring
    rw [h', hE]
  have h2 := hf.sq_step (x + 1) y hx1 Δ (by
    rw [hΔ]
    have e : (x + 1) ^ 2 + y = 1 + (x + (x + (x ^ 2 + y))) := by noncomm_ring
    rw [e, hf.map_one_add, hf.map_add_of_comm x _ hxz2, hf.map_add_of_comm x _ hxz,
      hf.map_add_one]
    noncomm_ring)
  rw [hf.map_add_one] at h2
  have hYΔ : f y * Δ - Δ * f y = 0 := by
    have h' : f y * Δ - Δ * f y
        = (2 * Δ + (f x + 1) * (f y * Δ - Δ * f y)) - (2 * Δ + f x * (f y * Δ - Δ * f y)) := by
      noncomm_ring
    rw [h', h1, h2, sub_zero]
  have h2Δ : 2 * Δ = 0 := by
    have h' := h1
    rwa [hYΔ, mul_zero, add_zero] at h'
  -- step 4: the identity (1 + x A)((x+1) B - 2) = (1 + x B)((x+1) A - 2), A = y - x, B = x² + y
  have hA : f (y - x) = f y - f x := by
    have hxyx : x * (y - x) = 1 + (y - x) * x := by
      rw [← sub_eq_zero]
      have h' : x * (y - x) - (1 + (y - x) * x) = x * y - y * x - 1 := by noncomm_ring
      rw [h', hE]
    have h' := hf.map_add_of_comm x (y - x) hxyx
    rw [show x + (y - x) = y by abel] at h'
    rw [h']; abel
  have hR4 : (1 + x * (y - x)) * ((x + 1) * (x ^ 2 + y) - 2)
      = (1 + x * (x ^ 2 + y)) * ((x + 1) * (y - x) - 2) := by
    rw [← sub_eq_zero]
    have h' : (1 + x * (y - x)) * ((x + 1) * (x ^ 2 + y) - 2)
          - (1 + x * (x ^ 2 + y)) * ((x + 1) * (y - x) - 2)
        = x * (-((x + 1) * (x * (x * y - y * x - 1) + (x * y - y * x - 1) * x
              + (x * y - y * x - 1))) - (x * y - y * x - 1) * (x ^ 2 + x)) := by
      noncomm_ring
    rw [h', hE]; simp
  have hF4 := congrArg f hR4
  simp only [hf.map_mul, hf.map_one_add, hf.map_sub_two, hf.map_add_one, hA] at hF4
  have h2X : (2 * f x + 1) * Δ = 0 := by
    have h' : (2 * f x + 1) * Δ
        = ((1 + f x * (f y - f x)) * ((f x + 1) * f (x ^ 2 + y) - 2)
            - (1 + f x * f (x ^ 2 + y)) * ((f x + 1) * (f y - f x) - 2))
          - f x * (-((f x + 1) * (f x * (f x * f y - f y * f x - 1)
              + (f x * f y - f y * f x - 1) * f x + (f x * f y - f y * f x - 1)))
              - (f x * f y - f y * f x - 1) * (f x ^ 2 + f x))
          + f x * (f x * f y - f y * f x - 1) * Δ
          + f x * (-((f x * Δ - Δ * f x) * (f y - f x))
              + (f x + 1) * ((f x * Δ - Δ * f x) - (f y * Δ - Δ * f y))) := by
      rw [hΔ]; noncomm_ring
    rw [h', hF4, sub_self, hS, hXΔ, hYΔ]; simp
  have h0 : Δ = 0 := by
    have h' : Δ = (2 * f x + 1) * Δ - f x * (2 * Δ) := by noncomm_ring
    rw [h', h2X, h2Δ]; simp
  rw [hΔ, sub_sub, sub_eq_zero] at h0
  rw [h0, pow_two, pow_two, hf.map_mul]

end IsBrachy

end Brachy
