import Feit.EquivalenceInclusionValueR12

/-! The same transported hom carries the original inclusion square and
is injective when that original inclusion is injective. -/
noncomputable section
namespace Feit.EquivalenceInclusionSquareR12

variable {X Y M N : Type*} [Group X] [Group Y] [Group M] [Group N]
  (A : Subgroup X) (B : Subgroup Y)

theorem inclusion_square (eM : M ≃* A) (eG : N ≃* B) (incl : M →* N) (g : M) :
    EquivalenceInclusionValueR12.inclusion A B eM eG incl (eM g) = eG (incl g) := by
  change eG (incl (eM.symm (eM g))) = eG (incl g)
  rw [eM.symm_apply_apply]

theorem inclusion_injective (eM : M ≃* A) (eG : N ≃* B) (incl : M →* N)
    (hincl : Function.Injective incl) :
    Function.Injective (EquivalenceInclusionValueR12.inclusion A B eM eG incl) :=
  eG.injective.comp (hincl.comp eM.symm.injective)

end Feit.EquivalenceInclusionSquareR12
