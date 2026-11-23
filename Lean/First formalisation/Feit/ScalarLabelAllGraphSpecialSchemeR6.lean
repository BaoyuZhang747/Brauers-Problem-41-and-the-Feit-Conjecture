import Feit.SpecialLinearAmbientSchemeR6
import Feit.SpecialLinearCentralizerIntegralR6
import Feit.ScalarLabelAllGraphCocharacterR6

/-! The SAME original all-pair graph cocharacter has an actual integral,
connected determinant-one centralizer, closed and proper in ambient SL.
Its all-algebra points are the literal SL Laurent centralizer, and every
original full-projective-centralizer SL point factors through its inclusion.
No reductivity, geometric Levi, radical, or rational-descent assertion. -/

noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.ScalarLabelAllGraphSpecialSchemeR6
open FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open ScalarLabelAllGraphWeightsR6 ScalarLabelAllGraphCocharacterR6
open FullProjectiveCentralizerR6 WeightedScalarStabilizerR6
open SpecialLinearCentralizerSchemeR6 SpecialLinearCentralizerIntegralR6
open SpecialLinearWeightProperR6 SpecialLinearAmbientSchemeR6

universe u
variable (L : Type u) [Field L] (phi : MulAut Lˣ) (d n : ℕ)
  [Finite (fixedTorus phi d)]
local instance torusFintype : Fintype (fixedTorus phi d) := Fintype.ofFinite _
variable (lam : ScalarLabels L phi d n) (z : Lˣ)
  (hgraph : ∀x,weight L phi d n lam (z*x⁻¹)=weight L phi d n lam x)
include hgraph

def sourcePointEquiv (A : CommAlgCat.{u} L) :
    ((algSpec (CommRingCat.of L)).obj (op A) ⟶
      (specialGroup L (Index L phi d n lam) (sourceWeights L phi d n lam z hgraph)).X) ≃*
    (Subgroup.centralizer ({coordinates L phi d n lam z hgraph A}:
      Set (Matrix.SpecialLinearGroup (Index L phi d n lam) (LaurentPolynomial A)))).comap
        (Matrix.SpecialLinearGroup.map LaurentPolynomial.C) :=
  balancedPointEquiv L (Index L phi d n lam) (sourceWeights L phi d n lam z hgraph)
    (sourceWeights_sum L phi d n lam z hgraph) A

theorem fullCentralizer_factors (s : Matrix.SpecialLinearGroup (Index L phi d n lam) L)
    (hs : Matrix.SpecialLinearGroup.toGL s∈
      fullCentralizer L (Index L phi d n lam) (matrix L phi d n lam)) :
    ∃ p : (algSpec (CommRingCat.of L)).obj (op (CommAlgCat.of L L)) ⟶
        (specialGroup L (Index L phi d n lam) (sourceWeights L phi d n lam z hgraph)).X,
      p ≫ (ambientInclusion L (Index L phi d n lam)
        (sourceWeights L phi d n lam z hgraph)).hom.hom=
      (ambientPointEquiv L (Index L phi d n lam) (CommAlgCat.of L L)).symm s := by
  apply (factors_iff L (Index L phi d n lam) (sourceWeights L phi d n lam z hgraph)
    (CommAlgCat.of L L) _).mpr
  rw [MulEquiv.apply_symm_apply]
  change Matrix.SpecialLinearGroup.toGL s∈GeneralLinearWeightCentralizerR6.centralizer
    (Index L phi d n lam) (sourceWeights L phi d n lam z hgraph) L
  exact fullCentralizer_le L phi d n lam z hgraph hs

theorem actual_SL_proper (a : Lˣ) (ha : weight L phi d n lam a≠0)
    (hne : a⁻¹*(z*a⁻¹)∉stabilizer (weight L phi d n lam)) :
    SpecialLinearWeightBlocksR6.specialCentralizer (Index L phi d n lam)
      (sourceWeights L phi d n lam z hgraph) L≠⊤ := by
  obtain ⟨i,_⟩ := ScalarLabelGraphProperR6.supported_index L phi d n lam a ha
  exact special_ne_top _ _ L i (centralizer_ne_top L phi d n lam z hgraph a ha hne)

theorem integral_connected_closed_proper (a : Lˣ) (ha : weight L phi d n lam a≠0)
    (hne : a⁻¹*(z*a⁻¹)∉stabilizer (weight L phi d n lam)) :
    IsIntegral (specialGroup L (Index L phi d n lam) (sourceWeights L phi d n lam z hgraph)).X.left ∧
    ConnectedSpace (specialGroup L (Index L phi d n lam) (sourceWeights L phi d n lam z hgraph)).X.left ∧
    IsClosedImmersion (ambientInclusion L (Index L phi d n lam)
      (sourceWeights L phi d n lam z hgraph)).hom.hom.left ∧
    ¬IsIso (ambientInclusion L (Index L phi d n lam)
      (sourceWeights L phi d n lam z hgraph)).hom.hom := by
  obtain ⟨i,_⟩ := ScalarLabelGraphProperR6.supported_index L phi d n lam a ha
  exact ⟨special_isIntegral L _ _ i,special_connected L _ _ i,
    ambientInclusion_isClosedImmersion L _ _,
    ambientInclusion_not_isIso L _ _ (actual_SL_proper L phi d n lam z hgraph a ha hne)⟩

end Feit.ScalarLabelAllGraphSpecialSchemeR6
