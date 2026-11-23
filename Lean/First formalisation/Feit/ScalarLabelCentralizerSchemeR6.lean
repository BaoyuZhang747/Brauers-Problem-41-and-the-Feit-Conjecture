import Feit.GeneralLinearCentralizerFunctorR6
import Feit.GeneralLinearCentralizerClosedR6

/-! Original field-valued full projective-centralizer matrices factor through
the same genuine source-weight centralizer scheme. Their base changes commute
with every point of the actual cocharacter. This is not a description of all
projective-centralizer points over arbitrary, possibly disconnected algebras. -/

noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.ScalarLabelCentralizerSchemeR6
open FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open ScalarLabelProjectiveCocharacterR6 FullProjectiveCentralizerR6
open GeneralLinearCentralizerSchemeR6 GeneralLinearCentralizerFunctorR6
open IntegerWeightSchemeCocharacterR6 ScalarLabelGeneralLinearCocharacterR6
open WeightedScalarStabilizerR6

universe u
variable (L : Type u) [Field L] (phi : MulAut Lˣ) (d n : ℕ)
  [Finite (fixedTorus phi d)]
local instance torusFintype : Fintype (fixedTorus phi d) := Fintype.ofFinite _
variable (lam : ScalarLabels L phi d n)

theorem fullCentralizer_factors (x : Lˣ)
    (g : fullCentralizer L (Index L phi d n lam) (matrix L phi d n lam)) :
    ∃ p : (algSpec (CommRingCat.of L)).obj (op (CommAlgCat.of L L)) ⟶
        (centralizerGroup L (Index L phi d n lam) (sourceWeights L phi d n lam x)).X,
      p ≫ (inclusion L (Index L phi d n lam) (sourceWeights L phi d n lam x)).hom.hom=
        (GeneralLinearAffineGroupR6.pointEquiv L (Index L phi d n lam)
          (CommAlgCat.of L L)).symm g.val := by
  apply (factors_iff L (Index L phi d n lam) (sourceWeights L phi d n lam x)
    (CommAlgCat.of L L) _).mpr
  rw [MulEquiv.apply_symm_apply]
  have heq : GeneralLinearWeightCentralizerR6.centralizer (Index L phi d n lam)
      (sourceWeights L phi d n lam x) L=
      WeightedZeroGradeUnitsR3.degreeZeroUnits (sourceWeights L phi d n lam x) L :=
    IntegerWeightLaurentCentralizerR6.centralizer_comap L _
  rw [heq]
  exact source_fullCentralizer_le L phi d n lam x g.property

theorem fullCentralizer_all_base_changes (x : Lˣ)
    (g : fullCentralizer L (Index L phi d n lam) (matrix L phi d n lam))
    (B : CommAlgCat.{u} L) (e : CommAlgCat.of L L ⟶ B)
    (t : (algSpec (CommRingCat.of L)).obj (op B) ⟶ (multiplicativeGroup L).X) :
    ((algSpec (CommRingCat.of L)).map e.op ≫
      (GeneralLinearAffineGroupR6.pointEquiv L (Index L phi d n lam)
        (CommAlgCat.of L L)).symm g.val) *
      (t ≫ (sourceGeneralLinearCocharacter L phi d n lam x).hom.hom)=
    (t ≫ (sourceGeneralLinearCocharacter L phi d n lam x).hom.hom) *
      ((algSpec (CommRingCat.of L)).map e.op ≫
        (GeneralLinearAffineGroupR6.pointEquiv L (Index L phi d n lam)
          (CommAlgCat.of L L)).symm g.val) :=
  (factors_iff_all_points L (Index L phi d n lam) (sourceWeights L phi d n lam x)
    (CommAlgCat.of L L) _).mp (fullCentralizer_factors L phi d n lam x g) B e t

/-- The original two-orbit hypothesis produces this same proper closed
subgroup containing every original full-projective-centralizer matrix point.
No algebraic Levi property or geometric semisimple parameter is assumed. -/
theorem two_orbits_closed_proper (x y : Lˣ)
    (hx : weight L phi d n lam x≠0) (hy : weight L phi d n lam y≠0)
    (hxy : x⁻¹*y∉stabilizer (weight L phi d n lam)) :
    IsClosedImmersion (inclusion L (Index L phi d n lam)
      (sourceWeights L phi d n lam x)).hom.hom.left ∧
    ¬ IsIso (inclusion L (Index L phi d n lam)
      (sourceWeights L phi d n lam x)).hom.hom ∧
    ∀ g : fullCentralizer L (Index L phi d n lam) (matrix L phi d n lam),
      ∃ p : (algSpec (CommRingCat.of L)).obj (op (CommAlgCat.of L L)) ⟶
          (centralizerGroup L (Index L phi d n lam) (sourceWeights L phi d n lam x)).X,
        p ≫ (inclusion L (Index L phi d n lam) (sourceWeights L phi d n lam x)).hom.hom=
          (GeneralLinearAffineGroupR6.pointEquiv L (Index L phi d n lam)
            (CommAlgCat.of L L)).symm g.val :=
  ⟨ScalarLabelCentralizerClosedR6.source_inclusion_isClosedImmersion L phi d n lam x,
    ScalarLabelCentralizerClosedR6.source_inclusion_not_isIso L phi d n lam x y hx hy hxy,
    fullCentralizer_factors L phi d n lam x⟩

end Feit.ScalarLabelCentralizerSchemeR6
