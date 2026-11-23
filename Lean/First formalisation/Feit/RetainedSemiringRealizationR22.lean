import Feit.RetainedScalarRealizationR22

/-! The same retained realization square on semiring algebra carriers.
Actual representation self-intertwiners export Semiring and Algebra
instances. The passed FamilySeed is reused from the imported module. -/
noncomputable section
open scoped TensorProduct
namespace Feit.RetainedSemiringRealizationR22

variable (K L : Type*) [Field K] [Field L] [Algebra K L]
  (H HC E EC : Type*)
  [Semiring H] [Algebra K H] [Semiring HC] [Algebra L HC]
  [Semiring E] [Algebra K E] [Semiring EC] [Algebra L EC]
  (scalar : L ⊗[K] H →ₗ[L] HC)
  (comparison : L ⊗[K] E →ₗ[L] EC)

/-- Two actual algebra realizations with their complete extension square. -/
structure Realizations where
  Phi : HC ≃ₐ[L] EC
  Psi : H ≃ₐ[K] E
  square : ∀ z : L ⊗[K] H,
    comparison (Psi.toLinearMap.baseChange L z) = Phi (scalar z)

end Feit.RetainedSemiringRealizationR22
