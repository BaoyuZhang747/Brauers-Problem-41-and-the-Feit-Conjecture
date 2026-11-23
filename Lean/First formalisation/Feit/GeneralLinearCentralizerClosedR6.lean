import Feit.GeneralLinearCentralizerSchemeR6
import Feit.GeneralLinearDiagonalSchemeR6
import Feit.ImportedAlgebraicGeometryMorphismsClosedImmersionR6

/-! The literal quotient-coordinate inclusion is a closed immersion.
Actual missing matrix points imply that it is not an isomorphism. The original
two-scalar-orbit construction supplies those missing points. This establishes
a proper closed subgroup, without a reductivity or Levi assertion. -/

noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.GeneralLinearCentralizerClosedR6
open GeneralLinearCentralizerSchemeR6 GeneralLinearCentralizerCoordinateR6

universe u
variable (K I : Type u) [CommRing K] [Fintype I] [DecidableEq I] (w : I → ℤ)

theorem inclusion_isClosedImmersion :
    IsClosedImmersion (inclusion K I w).hom.hom.left := by
  rw [inclusion_underlying]
  exact IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective

theorem inclusion_not_isIso_of_ne_top
    (h : GeneralLinearWeightCentralizerR6.centralizer I w K≠⊤) :
    ¬ IsIso (inclusion K I w).hom.hom := by
  intro hi
  letI := hi
  apply h
  apply top_unique
  intro g _
  let f := (GeneralLinearAffineGroupR6.pointEquiv K I (CommAlgCat.of K K)).symm g
  have hf : ∃ p : (algSpec (CommRingCat.of K)).obj (op (CommAlgCat.of K K)) ⟶
      (centralizerGroup K I w).X, p ≫ (inclusion K I w).hom.hom=f :=
    ⟨f ≫ inv (inclusion K I w).hom.hom,by simp⟩
  have hg := (factors_iff K I w (CommAlgCat.of K K) f).mp hf
  simpa only [f,MulEquiv.apply_symm_apply] using hg

end Feit.GeneralLinearCentralizerClosedR6

namespace Feit.ScalarLabelCentralizerClosedR6
open FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open ScalarLabelProjectiveCocharacterR6 GeneralLinearCentralizerSchemeR6
open GeneralLinearCentralizerClosedR6 WeightedScalarStabilizerR6

universe u
variable (L : Type u) [Field L] (phi : MulAut Lˣ) (d n : ℕ)
  [Finite (fixedTorus phi d)]
local instance torusFintype : Fintype (fixedTorus phi d) := Fintype.ofFinite _
variable (lam : ScalarLabels L phi d n)

theorem source_inclusion_isClosedImmersion (x : Lˣ) :
    IsClosedImmersion (inclusion L (Index L phi d n lam)
      (sourceWeights L phi d n lam x)).hom.hom.left :=
  inclusion_isClosedImmersion L _ _

theorem source_inclusion_not_isIso (x y : Lˣ)
    (hx : weight L phi d n lam x≠0) (hy : weight L phi d n lam y≠0)
    (hxy : x⁻¹*y∉stabilizer (weight L phi d n lam)) :
    ¬ IsIso (inclusion L (Index L phi d n lam)
      (sourceWeights L phi d n lam x)).hom.hom := by
  apply inclusion_not_isIso_of_ne_top
  have heq : GeneralLinearWeightCentralizerR6.centralizer (Index L phi d n lam)
      (sourceWeights L phi d n lam x) L=
      WeightedZeroGradeUnitsR3.degreeZeroUnits (sourceWeights L phi d n lam x) L :=
    IntegerWeightLaurentCentralizerR6.centralizer_comap L _
  rw [heq]
  exact source_two_orbits_proper L phi d n lam x y hx hy hxy

end Feit.ScalarLabelCentralizerClosedR6
