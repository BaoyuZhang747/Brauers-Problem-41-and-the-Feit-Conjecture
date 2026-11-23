import Feit.QuadraticFiniteFieldTensorBaseChangeR7
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! Finite free coordinates of the actual quadratic tensor algebra over any
commutative F-algebra. These coordinates will present the F-unitary Gram
relations by actual polynomial equations, without a splitting hypothesis. -/

noncomputable section
open scoped TensorProduct BigOperators
namespace Feit.QuadraticTensorCoordinatesR7

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K = 2)

def basis : Module.Basis (Fin 2) F K := by
  let : FiniteDimensional F K := QuadraticFiniteFieldTraceOneR2.finiteDimensional F K hquad
  exact Module.finBasisOfFinrankEq F K hquad

variable (A : Type*) [CommRing A] [Algebra F A]
attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- The scalar coordinates are those of the actual quadratic F-basis. -/
def coordinate (x : K ⊗[F] A) (c : Fin 2) : A :=
  ((basis F K hquad).baseChange A).repr ((Algebra.TensorProduct.commRight F A K).symm x) c

omit [Finite F] in
@[simp] theorem coordinate_tmul (u : K) (a : A) (c : Fin 2) :
    coordinate F K hquad A (u ⊗ₜ[F] a) c =
      algebraMap F A ((basis F K hquad).repr u c) * a := by
  change ((basis F K hquad).baseChange A).repr (a ⊗ₜ[F] u) c = _
  rw [Module.Basis.baseChange_repr_tmul, Algebra.smul_def]

omit [Finite F] in
@[simp] theorem coordinate_zero (c : Fin 2) :
    coordinate F K hquad A 0 c = 0 := by simp [coordinate]

omit [Finite F] in
@[simp] theorem coordinate_add (x y : K ⊗[F] A) (c : Fin 2) :
    coordinate F K hquad A (x+y) c = coordinate F K hquad A x c + coordinate F K hquad A y c := by
  simp [coordinate]

omit [Finite F] in
@[simp] theorem coordinate_sub (x y : K ⊗[F] A) (c : Fin 2) :
    coordinate F K hquad A (x-y) c = coordinate F K hquad A x c - coordinate F K hquad A y c := by
  simp [coordinate]

omit [Finite F] in
theorem coordinate_injective {x y : K ⊗[F] A}
    (h : ∀c,coordinate F K hquad A x c = coordinate F K hquad A y c) : x=y := by
  apply (Algebra.TensorProduct.commRight F A K).symm.injective
  apply ((basis F K hquad).baseChange A).repr.injective
  exact Finsupp.ext h

/-- Literal reconstruction, not an abstract comparison of dimensions. -/
theorem reconstruct (x : K ⊗[F] A) :
    ∑c : Fin 2,(basis F K hquad c) ⊗ₜ[F] coordinate F K hquad A x c = x := by
  apply (Algebra.TensorProduct.commRight F A K).symm.injective
  simp only [map_sum,Algebra.TensorProduct.commRight_symm_tmul]
  have h := ((basis F K hquad).baseChange A).sum_repr
    ((Algebra.TensorProduct.commRight F A K).symm x)
  simpa only [coordinate,Module.Basis.baseChange_apply,TensorProduct.smul_tmul',smul_eq_mul,mul_one]
    using h

@[simp] theorem coordinate_basis (u c : Fin 2) (a : A) :
    coordinate F K hquad A (basis F K hquad u ⊗ₜ[F] a) c = if c=u then a else 0 := by
  rw [coordinate_tmul,Module.Basis.repr_self]
  by_cases h : c=u
  · subst c
    simp
  · simp [h]

variable (B : Type*) [CommRing B] [Algebra F B] (f : A →ₐ[F] B)

/-- The actual tensor map preserves coordinates through the same algebra map. -/
theorem coordinate_map (x : K ⊗[F] A) (c : Fin 2) :
    coordinate F K hquad B (Algebra.TensorProduct.map (AlgHom.id F K) f x) c =
      f (coordinate F K hquad A x c) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul u a => simp only [Algebra.TensorProduct.map_tmul,AlgHom.id_apply,coordinate_tmul,
      map_mul,AlgHom.commutes]
  | add x y hx hy => simp only [map_add,coordinate_add,hx,hy]

end Feit.QuadraticTensorCoordinatesR7
