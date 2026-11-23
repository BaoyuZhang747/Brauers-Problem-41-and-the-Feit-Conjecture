import Feit.QuadraticFiniteFieldTensorSplitR7
import Mathlib.RingTheory.TensorProduct.Pi

/-! The SAME-e quadratic splitting over every commutative L-algebra, with
literal tensor Frobenius and naturality. This base-changes the constructed
field splitting, not an assumed isomorphism. -/

noncomputable section
open scoped TensorProduct
namespace Feit.QuadraticFiniteFieldTensorBaseChangeR7
open QuadraticFiniteFieldTraceOneR2

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K = 2)
    (L : Type*) [Field L] [Algebra F L] (e : K →ₐ[F] L)
    (A : Type*) [CommRing A] [Algebra L A] [Algebra F A] [IsScalarTower F L A]

/-- Base change of the actual two-embedding splitting. -/
def leftEquiv : A ⊗[F] K ≃ₐ[A] A × A :=
  ((Algebra.TensorProduct.cancelBaseChange F L A A K).symm.trans
    (Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[A] A)
      (QuadraticFiniteFieldTensorSplitR7.leftEquiv F K hquad L e))).trans
    ((Algebra.TensorProduct.prodRight L A A L L).trans
      (AlgEquiv.prodCongr (Algebra.TensorProduct.rid L A A)
        (Algebra.TensorProduct.rid L A A)))

@[simp] theorem leftEquiv_tmul (a : A) (u : K) :
    leftEquiv F K hquad L e A (a ⊗ₜ[F] u) =
      (algebraMap L A (e u) * a, algebraMap L A (e (sigma F K hquad u)) * a) := by
  simp [leftEquiv, Algebra.TensorProduct.prodRight_tmul, Algebra.smul_def]

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- The quadratic algebra split over an arbitrary commutative base algebra. -/
def equiv : K ⊗[F] A ≃ₐ[A] A × A :=
  (Algebra.TensorProduct.commRight F A K).symm.trans (leftEquiv F K hquad L e A)

@[simp] theorem equiv_tmul (u : K) (a : A) :
    equiv F K hquad L e A (u ⊗ₜ[F] a) =
      (algebraMap L A (e u) * a, algebraMap L A (e (sigma F K hquad u)) * a) := by
  exact leftEquiv_tmul F K hquad L e A a u

/-- The genuine quadratic Frobenius on the first tensor factor. -/
def involution : K ⊗[F] A ≃ₐ[A] K ⊗[F] A :=
  ((Algebra.TensorProduct.commRight F A K).symm.trans
    (Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[A] A) (sigma F K hquad))).trans
      (Algebra.TensorProduct.commRight F A K)

@[simp] theorem involution_tmul (u : K) (a : A) :
    involution F K hquad A (u ⊗ₜ[F] a) = sigma F K hquad u ⊗ₜ[F] a := rfl

/-- The actual scalar extension of Frobenius is exactly coordinate swap. -/
theorem equiv_involution (x : K ⊗[F] A) :
    equiv F K hquad L e A (involution F K hquad A x) =
      Prod.swap (equiv F K hquad L e A x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul u a =>
    simp only [involution_tmul, equiv_tmul, sigma_involutive F K hquad u,
      Prod.swap_prod_mk]
  | add x y hx hy =>
    simpa only [map_add, Prod.swap_add] using congrArg₂ (· + ·) hx hy

variable (B : Type*) [CommRing B] [Algebra L B] [Algebra F B] [IsScalarTower F L B]
    (f : A →ₐ[L] B)

/-- Scalar extension along the actual morphism of commutative L-algebras. -/
def tensorMap : K ⊗[F] A →ₐ[F] K ⊗[F] B :=
  Algebra.TensorProduct.map (AlgHom.id F K) (f.restrictScalars F)

omit [Finite F] in
@[simp] theorem tensorMap_tmul (u : K) (a : A) :
    tensorMap F K L A B f (u ⊗ₜ[F] a) = u ⊗ₜ[F] f a := rfl

/-- The constructed splitting is natural for every actual base-algebra map. -/
theorem equiv_natural (x : K ⊗[F] A) :
    equiv F K hquad L e B (tensorMap F K L A B f x) =
      (f (equiv F K hquad L e A x).1, f (equiv F K hquad L e A x).2) := by
  induction x using TensorProduct.induction_on with
  | zero => apply Prod.ext <;> simp
  | tmul u a => simp only [tensorMap_tmul, equiv_tmul, map_mul, AlgHom.commutes]
  | add x y hx hy =>
    simpa only [map_add, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk] using congrArg₂ (· + ·) hx hy

end Feit.QuadraticFiniteFieldTensorBaseChangeR7
