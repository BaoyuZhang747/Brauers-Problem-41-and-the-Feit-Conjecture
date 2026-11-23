import Feit.TypeA4OriginalDiagonalExistenceR19

/-! The literal global swap/opposition hypothesis on a fixed representation.
This predicate introduces no action, realization or stability premise beyond
the displayed operator equality. -/
noncomputable section
open scoped TensorProduct
namespace Feit.RationalA4TensorActionR19
open CoxeterHeckePresentationR2

def Holds (r : ℚ) (hr : r ≠ 0)
    {K G V : Type*} [Field K] [CharZero K] [Group G]
    [AddCommGroup V] [Module K V] (rho : Representation K G V)
    (alpha : K ⊗[ℚ] (TypeA ℚ 5 (r ^ 2) ⊗[ℚ] TypeA ℚ 5 (r ^ 2)) ≃ₐ[K]
      Representation.IntertwiningMap rho rho)
    (D : (Module.End K V)ˣ) : Prop :=
  ∀ a b : TypeA ℚ 5 (r ^ 2),
    D.val.comp ((SourceHeckeCornerR2.image rho alpha (a ⊗ₜ[ℚ] b)).toLinearMap.comp D.inv) =
      (SourceHeckeCornerR2.image rho alpha
        (b ⊗ₜ[ℚ]
          ((TypeA4LongestWordUnitR13.deltaUnit (r ^ 2) (pow_ne_zero 2 hr)).val * a *
            (TypeA4LongestWordUnitR13.deltaUnit (r ^ 2) (pow_ne_zero 2 hr)).inv))).toLinearMap

end Feit.RationalA4TensorActionR19
