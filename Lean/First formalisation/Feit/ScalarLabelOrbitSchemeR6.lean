import Feit.ScalarLabelOrbitWeightsR6
import Feit.SpecialLinearCentralizerFunctorR6
import Feit.SpecialLinearCentralizerIntegralR6
import Feit.GeneralLinearCentralizerIntegralR6
import Feit.GeneralLinearCentralizerClosedR6

/-! The centralizer of all original scalar orbits is represented by actual
proper connected closed GL/SL subgroup schemes. Balanced separating weights
give an actual Gm to SL cocharacter and its full all-algebra centralizer functor.
No graph datum, rational descent or geometric Levi input is used here. -/

noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open scoped Classical BigOperators CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Feit.ScalarLabelOrbitSchemeR6
open FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open ScalarLabelOrbitWeightsR6 WeightedScalarStabilizerR6 FullProjectiveCentralizerR6
open SpecialLinearCentralizerSchemeR6 SpecialLinearAmbientSchemeR6
open SpecialLinearCentralizerIntegralR6 SpecialLinearWeightProperR6
open GeneralLinearCentralizerSchemeR6 GeneralLinearCentralizerIntegralR6
open GeneralLinearCentralizerClosedR6 IntegerWeightSchemeCocharacterR6

universe u
variable (L : Type u) [Field L] (phi : MulAut Lˣ) (d n : ℕ)
  [Finite (fixedTorus phi d)]
local instance torusFintype : Fintype (fixedTorus phi d) := Fintype.ofFinite _
variable (lam : ScalarLabels L phi d n)

def sourceCocharacter : multiplicativeGroup L ⟶
    specialGroup L (Index L phi d n lam) (fun _ => 0) :=
  SpecialLinearCocharacterSchemeR6.cocharacter L (Index L phi d n lam)
    (sourceWeights L phi d n lam) (sourceWeights_sum L phi d n lam)

theorem source_point :
    ambientPointEquiv L (Index L phi d n lam) (CommAlgCat.of L (LaurentPolynomial L))
      (sourceCocharacter L phi d n lam).hom.hom =
      SpecialLinearLaurentCentralizerR6.coordinates (Index L phi d n lam)
        (sourceWeights L phi d n lam) L (sourceWeights_sum L phi d n lam) :=
  SpecialLinearCocharacterSchemeR6.cocharacter_point L _ _ _

theorem source_factors_iff_all_points (A : CommAlgCat.{u} L)
    (f : (algSpec (CommRingCat.of L)).obj (op A) ⟶
      (specialGroup L (Index L phi d n lam) (fun _ => 0)).X) :
    (∃ g : (algSpec (CommRingCat.of L)).obj (op A) ⟶
        (specialGroup L (Index L phi d n lam) (sourceWeights L phi d n lam)).X,
      g ≫ (ambientInclusion L (Index L phi d n lam)
        (sourceWeights L phi d n lam)).hom.hom=f) ↔
    ∀ (B : CommAlgCat.{u} L) (e : A ⟶ B)
      (t : (algSpec (CommRingCat.of L)).obj (op B) ⟶ (multiplicativeGroup L).X),
      ((algSpec (CommRingCat.of L)).map e.op ≫ f) *
        (t ≫ (sourceCocharacter L phi d n lam).hom.hom)=
      (t ≫ (sourceCocharacter L phi d n lam).hom.hom) *
        ((algSpec (CommRingCat.of L)).map e.op ≫ f) :=
  SpecialLinearCentralizerFunctorR6.factors_iff_all_points L _ _ _ A f

theorem fullCentralizer_GL_factors
    (g : fullCentralizer L (Index L phi d n lam) (matrix L phi d n lam)) :
    ∃ p : (algSpec (CommRingCat.of L)).obj (op (CommAlgCat.of L L)) ⟶
        (centralizerGroup L (Index L phi d n lam) (sourceWeights L phi d n lam)).X,
      p ≫ (GeneralLinearCentralizerSchemeR6.inclusion L (Index L phi d n lam) (sourceWeights L phi d n lam)).hom.hom=
        (GeneralLinearAffineGroupR6.pointEquiv L (Index L phi d n lam)
          (CommAlgCat.of L L)).symm g.val := by
  apply (GeneralLinearCentralizerSchemeR6.factors_iff L (Index L phi d n lam)
    (sourceWeights L phi d n lam) (CommAlgCat.of L L) _).mpr
  rw [MulEquiv.apply_symm_apply]
  exact fullCentralizer_le L phi d n lam g.property

theorem fullCentralizer_SL_factors (s : Matrix.SpecialLinearGroup (Index L phi d n lam) L)
    (hs : Matrix.SpecialLinearGroup.toGL s ∈
      fullCentralizer L (Index L phi d n lam) (matrix L phi d n lam)) :
    ∃ p : (algSpec (CommRingCat.of L)).obj (op (CommAlgCat.of L L)) ⟶
        (specialGroup L (Index L phi d n lam) (sourceWeights L phi d n lam)).X,
      p ≫ (ambientInclusion L (Index L phi d n lam)
        (sourceWeights L phi d n lam)).hom.hom=
      (ambientPointEquiv L (Index L phi d n lam) (CommAlgCat.of L L)).symm s := by
  apply (SpecialLinearAmbientSchemeR6.factors_iff L (Index L phi d n lam)
    (sourceWeights L phi d n lam) (CommAlgCat.of L L) _).mpr
  rw [MulEquiv.apply_symm_apply]
  change Matrix.SpecialLinearGroup.toGL s ∈ GeneralLinearWeightCentralizerR6.centralizer
    (Index L phi d n lam) (sourceWeights L phi d n lam) L
  exact fullCentralizer_le L phi d n lam hs

theorem actual_SL_proper (x y : Lˣ)
    (hx : weight L phi d n lam x ≠ 0) (hy : weight L phi d n lam y ≠ 0)
    (hxy : x⁻¹*y ∉ stabilizer (weight L phi d n lam)) :
    SpecialLinearWeightBlocksR6.specialCentralizer (Index L phi d n lam)
      (sourceWeights L phi d n lam) L ≠ ⊤ := by
  obtain ⟨i,_⟩ := ScalarLabelGraphProperR6.supported_index L phi d n lam x hx
  exact special_ne_top _ _ L i (centralizer_ne_top L phi d n lam x y hx hy hxy)

theorem GL_integral_connected_closed_proper (x y : Lˣ)
    (hx : weight L phi d n lam x ≠ 0) (hy : weight L phi d n lam y ≠ 0)
    (hxy : x⁻¹*y ∉ stabilizer (weight L phi d n lam)) :
    IsIntegral (centralizerGroup L (Index L phi d n lam) (sourceWeights L phi d n lam)).X.left ∧
    ConnectedSpace (centralizerGroup L (Index L phi d n lam) (sourceWeights L phi d n lam)).X.left ∧
    IsClosedImmersion (GeneralLinearCentralizerSchemeR6.inclusion L (Index L phi d n lam) (sourceWeights L phi d n lam)).hom.hom.left ∧
    ¬IsIso (GeneralLinearCentralizerSchemeR6.inclusion L (Index L phi d n lam) (sourceWeights L phi d n lam)).hom.hom := by
  refine ⟨?_,?_,?_,?_⟩
  · exact centralizer_isIntegral L (Index L phi d n lam) (sourceWeights L phi d n lam)
  · exact centralizer_connected L (Index L phi d n lam) (sourceWeights L phi d n lam)
  · exact inclusion_isClosedImmersion L (Index L phi d n lam) (sourceWeights L phi d n lam)
  · exact inclusion_not_isIso_of_ne_top L (Index L phi d n lam) (sourceWeights L phi d n lam)
      (centralizer_ne_top L phi d n lam x y hx hy hxy)

theorem SL_integral_connected_closed_proper (x y : Lˣ)
    (hx : weight L phi d n lam x ≠ 0) (hy : weight L phi d n lam y ≠ 0)
    (hxy : x⁻¹*y ∉ stabilizer (weight L phi d n lam)) :
    IsIntegral (specialGroup L (Index L phi d n lam) (sourceWeights L phi d n lam)).X.left ∧
    ConnectedSpace (specialGroup L (Index L phi d n lam) (sourceWeights L phi d n lam)).X.left ∧
    IsClosedImmersion (ambientInclusion L (Index L phi d n lam)
      (sourceWeights L phi d n lam)).hom.hom.left ∧
    ¬IsIso (ambientInclusion L (Index L phi d n lam)
      (sourceWeights L phi d n lam)).hom.hom := by
  obtain ⟨i,_⟩ := ScalarLabelGraphProperR6.supported_index L phi d n lam x hx
  exact ⟨special_isIntegral L _ _ i,special_connected L _ _ i,
    ambientInclusion_isClosedImmersion L _ _,
    ambientInclusion_not_isIso L _ _ (actual_SL_proper L phi d n lam x y hx hy hxy)⟩

end Feit.ScalarLabelOrbitSchemeR6
