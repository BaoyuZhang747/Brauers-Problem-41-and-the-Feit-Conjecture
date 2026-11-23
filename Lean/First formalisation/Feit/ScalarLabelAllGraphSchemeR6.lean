import Feit.ScalarLabelAllGraphCocharacterR6
import Feit.GeneralLinearCentralizerIntegralR6
import Feit.GeneralLinearCentralizerClosedR6
import Feit.GeneralLinearCentralizerProductSchemeR6
import Feit.GeneralLinearCentralizerFunctorR6

/-! The SAME original all-pair graph weights define an actual integral,
connected proper closed centralizer scheme, with its genuine block product
isomorphism and original full-projective-centralizer point factorization.
This is not a geometric Levi or rational-descent assertion. -/

noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.ScalarLabelAllGraphSchemeR6
open FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open ScalarLabelAllGraphWeightsR6 ScalarLabelAllGraphCocharacterR6
open FullProjectiveCentralizerR6 WeightedScalarStabilizerR6
open GeneralLinearCentralizerSchemeR6 GeneralLinearCentralizerIntegralR6
open GeneralLinearCentralizerClosedR6 GeneralLinearCentralizerFunctorR6

universe u
variable (L : Type u) [Field L] (phi : MulAut Lˣ) (d n : ℕ)
  [Finite (fixedTorus phi d)]
local instance torusFintype : Fintype (fixedTorus phi d) := Fintype.ofFinite _
variable (lam : ScalarLabels L phi d n) (z : Lˣ)
  (hgraph : ∀x,weight L phi d n lam (z*x⁻¹)=weight L phi d n lam x)
include hgraph

def sourceProductIso :
    centralizerGroup L (Index L phi d n lam) (sourceWeights L phi d n lam z hgraph) ≅
      GeneralLinearCentralizerProductSchemeR6.blockProductGroup L (Index L phi d n lam)
        (sourceWeights L phi d n lam z hgraph) :=
  GeneralLinearCentralizerProductSchemeR6.centralizerProductIso L _ _

theorem fullCentralizer_factors
    (g : fullCentralizer L (Index L phi d n lam) (matrix L phi d n lam)) :
    ∃ p : (algSpec (CommRingCat.of L)).obj (op (CommAlgCat.of L L)) ⟶
        (centralizerGroup L (Index L phi d n lam) (sourceWeights L phi d n lam z hgraph)).X,
      p ≫ (inclusion L (Index L phi d n lam) (sourceWeights L phi d n lam z hgraph)).hom.hom=
        (GeneralLinearAffineGroupR6.pointEquiv L (Index L phi d n lam)
          (CommAlgCat.of L L)).symm g.val := by
  apply (factors_iff L (Index L phi d n lam) (sourceWeights L phi d n lam z hgraph)
    (CommAlgCat.of L L) _).mpr
  rw [MulEquiv.apply_symm_apply]
  exact fullCentralizer_le L phi d n lam z hgraph g.property

theorem fullCentralizer_all_base_changes
    (g : fullCentralizer L (Index L phi d n lam) (matrix L phi d n lam))
    (B : CommAlgCat.{u} L) (e : CommAlgCat.of L L ⟶ B)
    (t : (algSpec (CommRingCat.of L)).obj (op B) ⟶ (IntegerWeightSchemeCocharacterR6.multiplicativeGroup L).X) :
    ((algSpec (CommRingCat.of L)).map e.op ≫
      (GeneralLinearAffineGroupR6.pointEquiv L (Index L phi d n lam) (CommAlgCat.of L L)).symm g.val) *
      (t ≫ (GeneralLinearDiagonalSchemeR6.generalLinearCocharacter L (Index L phi d n lam)
        (sourceWeights L phi d n lam z hgraph)).hom.hom)=
    (t ≫ (GeneralLinearDiagonalSchemeR6.generalLinearCocharacter L (Index L phi d n lam)
      (sourceWeights L phi d n lam z hgraph)).hom.hom) *
      ((algSpec (CommRingCat.of L)).map e.op ≫
        (GeneralLinearAffineGroupR6.pointEquiv L (Index L phi d n lam) (CommAlgCat.of L L)).symm g.val) :=
  (factors_iff_all_points L (Index L phi d n lam) (sourceWeights L phi d n lam z hgraph)
    (CommAlgCat.of L L) _).mp (fullCentralizer_factors L phi d n lam z hgraph g) B e t

theorem integral_connected_closed_proper (a : Lˣ) (ha : weight L phi d n lam a≠0)
    (hne : a⁻¹*(z*a⁻¹)∉stabilizer (weight L phi d n lam)) :
    IsIntegral (centralizerGroup L (Index L phi d n lam) (sourceWeights L phi d n lam z hgraph)).X.left ∧
    ConnectedSpace (centralizerGroup L (Index L phi d n lam) (sourceWeights L phi d n lam z hgraph)).X.left ∧
    IsClosedImmersion (inclusion L (Index L phi d n lam) (sourceWeights L phi d n lam z hgraph)).hom.hom.left ∧
    ¬ IsIso (inclusion L (Index L phi d n lam) (sourceWeights L phi d n lam z hgraph)).hom.hom :=
  ⟨centralizer_isIntegral L _ _,centralizer_connected L _ _,inclusion_isClosedImmersion L _ _,
    inclusion_not_isIso_of_ne_top L _ _ (centralizer_ne_top L phi d n lam z hgraph a ha hne)⟩

end Feit.ScalarLabelAllGraphSchemeR6
