import Mathlib.Algebra.Algebra.Equiv
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! Small dependent output records, independent of any original group,
geometry, coinduced model or return witness. They retain supplied objects;
their constructors do not make choices. Generated fields are DATA, not new
mathematical results. -/
noncomputable section
open scoped TensorProduct
namespace Feit.RetainedScalarRealizationR22

structure FamilySeed (Shape : Type*) (Index : Shape → Type*)
    (Operator UnitCarrier : Type*) where
  shape : Shape
  A : Index shape → Operator
  param : Index shape → ℚ
  Q : UnitCarrier
  tau : Equiv.Perm (Index shape)

variable (K L : Type*) [Field K] [Field L] [Algebra K L]
  (H HC E EC : Type*)
  [Ring H] [Algebra K H] [Ring HC] [Algebra L HC]
  [Ring E] [Algebra K E] [Ring EC] [Algebra L EC]
  (scalar : L ⊗[K] H →ₗ[L] HC)
  (comparison : L ⊗[K] E →ₗ[L] EC)

/-- Two actual algebra realizations with their complete extension square. -/
structure Realizations where
  Phi : HC ≃ₐ[L] EC
  Psi : H ≃ₐ[K] E
  square : ∀ z : L ⊗[K] H,
    comparison (Psi.toLinearMap.baseChange L z) = Phi (scalar z)

end Feit.RetainedScalarRealizationR22
