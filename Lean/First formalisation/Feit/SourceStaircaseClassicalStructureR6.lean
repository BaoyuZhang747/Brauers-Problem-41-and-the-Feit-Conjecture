import Feit.FiniteClassicalQuasisimplicityInputR6
import Feit.StandardLinearCharacterCoordinatesR3
import Feit.SourceLinearStaircaseIsotypicR3
import Feit.StandardUnitaryStaircaseIsotypicR3
import Feit.StaircaseDimensionR3

/-! Classical-group hypotheses for the original staircase coordinates.
The centered SL is reindexed literally and its whole-center quotient is
transported along that equivalence. The standard SU staircase ambient group
already has the original triangular dimension. Only the registered universal
classical inputs and actual source rank/exception guards are used. -/

noncomputable section
namespace Feit.SourceStaircaseClassicalStructureR6
open CenteredUnipotentCharacterValuesR2 StaircaseInductionRestrictionR3

section Linear
variable (K : Type) [Field K] [Finite K] (a : ℕ)

def linearEquiv : SourceLinearStaircaseIsotypicR3.Ambient K (uniformLengths 1 a) ≃*
    Matrix.SpecialLinearGroup (Fin (dimension a)) K :=
  StandardLinearCharacterCoordinatesR3.specialEquiv K (uniformLengths 1 a) (dimension a) rfl

def linearCentralQuotientEquiv :
    (SourceLinearStaircaseIsotypicR3.Ambient K (uniformLengths 1 a) ⧸
      Subgroup.center (SourceLinearStaircaseIsotypicR3.Ambient K (uniformLengths 1 a))) ≃*
    StandardLinearQuotientGenerationInputR3.centralQuotient K (Fin (dimension a)) := by
  let e := linearEquiv K a
  apply QuotientGroup.congr _ _ e
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact MulEquivClass.apply_mem_center e hy
  · intro hx
    exact ⟨e.symm x,MulEquivClass.apply_mem_center e.symm hx,e.apply_symm_apply x⟩

theorem linear_structure
    (hClassical : FiniteClassicalQuasisimplicityInputR6.LinearQuasisimplicityInput)
    (ha : 2≤a) :
    Group.IsPerfect (SourceLinearStaircaseIsotypicR3.Ambient K (uniformLengths 1 a)) ∧
    IsSimpleGroup (SourceLinearStaircaseIsotypicR3.Ambient K (uniformLengths 1 a) ⧸
      Subgroup.center (SourceLinearStaircaseIsotypicR3.Ambient K (uniformLengths 1 a))) := by
  have h := hClassical K (dimension a) (StaircaseDimensionR3.dimension_ge_three ha)
  let : Group.IsPerfect (Matrix.SpecialLinearGroup (Fin (dimension a)) K) := h.1
  let : IsSimpleGroup (StandardLinearQuotientGenerationInputR3.centralQuotient K
    (Fin (dimension a))) := h.2
  exact ⟨Group.IsPerfect.ofSurjective (f := (linearEquiv K a).symm.toMonoidHom)
    (linearEquiv K a).symm.surjective, (linearCentralQuotientEquiv K a).isSimpleGroup⟩
end Linear

theorem unitary_structure (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K=2) (a : ℕ)
    (hClassical : FiniteClassicalQuasisimplicityInputR6.UnitaryQuasisimplicityInput)
    (ha : 2≤a) (hq : dimension a=3 → 2<Nat.card F) :
    Group.IsPerfect (StandardUnitaryStaircaseIsotypicR3.Ambient F K hquad (uniformLengths 1 a)) ∧
    IsSimpleGroup (StandardUnitaryStaircaseIsotypicR3.Ambient F K hquad (uniformLengths 1 a) ⧸
      Subgroup.center (StandardUnitaryStaircaseIsotypicR3.Ambient F K hquad (uniformLengths 1 a))) :=
  hClassical F K hquad (dimension a) (StaircaseDimensionR3.dimension_ge_three ha) hq

end Feit.SourceStaircaseClassicalStructureR6
