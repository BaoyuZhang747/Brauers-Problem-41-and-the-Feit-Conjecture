import Feit.SourceLinearGraphDatumR6
import Feit.ScalarLabelAllGraphSchemeR6
import Feit.ScalarLabelAllGraphSpecialCocharacterR6

/-! The actual original U-labelled character and a graph-fixed SL constituent
construct the SAME all-pair cocharacter centralizer. Its proper connected
closed GL/SL geometry and actual graph stability follow from the moved-orbit
condition. No weight invariance or geometric conclusion is assumed. -/

noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open scoped Classical BigOperators CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Feit.SourceLinearGraphGeometryR6
open Matrix ActualSourceScalarLabelsR5 FiniteTorusDualLabelsR3 FiniteMatrixPrimaryOrbitsR3
open NormalizedLinearSourceCharacterInterfaceR6 SourcePacketCriterionR6
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open SourceLinearGraphDatumR6 SpecialLinearCentralizerSchemeR6 SpecialLinearAmbientSchemeR6
open IntegerWeightSchemeCocharacterR6 WeightedScalarStabilizerR6

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGL : FullGreenCharacterFormulaInputR4.LinearCharacterFormulaInput h hb hJordan)
  (hsep : FullGreenFormulaClassificationInputR5.LinearFormulaInjectivityInput h hb hJordan)
  (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (U : LinearSourceMap F L p psi (actualLinearTorusCoordinates F L))
  (hE2 : LinearPublishedEvaluation F L p psi h hb hJordan (actualLinearTorusCoordinates F L) U)
  (n : ℕ) (hn : 0<n) (alpha : LinearScalarLabels F L n)
  (rho : Irr (Matrix (Fin n) (Fin n) F)ˣ) (hrho : rho=U.character n hn alpha)
  (chi : Irr (SpecialLinearGroup (Fin n) F))
  (hchi : Irr.LiesAbove SpecialLinearGroup.toGL chi rho)
  (gGamma : (Matrix (Fin n) (Fin n) F)ˣ)
  (hfixGamma : Irr.automorphism
    (LinearMatrixConjugationR3.specialLinear gGamma*StandardLinearAutomorphismsR3.graph F (Fin n)) chi=chi)


local instance torusFintype : Fintype (FiniteTorusCharacterFourierR3.fixedTorus
    (scalarFrobenius F L) (commonLevel n)) := Fintype.ofFinite _

def cocharacter : multiplicativeGroup L ⟶ specialGroup L (Index L (scalarFrobenius F L) (commonLevel n) n alpha) (fun _ => 0) :=
  SpecialLinearCocharacterSchemeR6.cocharacter L (Index L (scalarFrobenius F L) (commonLevel n) n alpha) (weights h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) (weights_sum h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma)

theorem cocharacter_point :
    ambientPointEquiv L (Index L (scalarFrobenius F L) (commonLevel n) n alpha) (CommAlgCat.of L (LaurentPolynomial L))
      (cocharacter h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma).hom.hom=
      SpecialLinearLaurentCentralizerR6.coordinates (Index L (scalarFrobenius F L) (commonLevel n) n alpha) (weights h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) L (weights_sum h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) :=
  SpecialLinearCocharacterSchemeR6.cocharacter_point L _ _ _

theorem graph_fixes_point (A : Type) [CommRing A] :
    SpecialLinearCorrectedGraphR6.corrected (Index L (scalarFrobenius F L) (commonLevel n) n alpha) (LaurentPolynomial A) (graphPermutation h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma)
      (SpecialLinearLaurentCentralizerR6.coordinates (Index L (scalarFrobenius F L) (commonLevel n) n alpha) (weights h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) A (weights_sum h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma))=
      SpecialLinearLaurentCentralizerR6.coordinates (Index L (scalarFrobenius F L) (commonLevel n) n alpha) (weights h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) A (weights_sum h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) :=
  SpecialLinearCorrectedGraphR6.corrected_coordinates _ A _ _ (weights_reverse h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) _

theorem graph_preserves_centralizers (A : Type) [CommRing A] :
    (∀g:GeneralLinearGroup (Index L (scalarFrobenius F L) (commonLevel n) n alpha) A,
      GeneralLinearCorrectedGraphR6.corrected (Index L (scalarFrobenius F L) (commonLevel n) n alpha) A (graphPermutation h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) g∈
        GeneralLinearWeightCentralizerR6.centralizer (Index L (scalarFrobenius F L) (commonLevel n) n alpha) (weights h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) A ↔
        g∈GeneralLinearWeightCentralizerR6.centralizer (Index L (scalarFrobenius F L) (commonLevel n) n alpha) (weights h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) A) ∧
    (∀g:SpecialLinearGroup (Index L (scalarFrobenius F L) (commonLevel n) n alpha) A,
      SpecialLinearCorrectedGraphR6.corrected (Index L (scalarFrobenius F L) (commonLevel n) n alpha) A (graphPermutation h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) g∈
        SpecialLinearWeightBlocksR6.specialCentralizer (Index L (scalarFrobenius F L) (commonLevel n) n alpha) (weights h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) A ↔
        g∈SpecialLinearWeightBlocksR6.specialCentralizer (Index L (scalarFrobenius F L) (commonLevel n) n alpha) (weights h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) A) :=
  ⟨fun _ => GeneralLinearCorrectedGraphR6.corrected_mem _ A _ _ (weights_reverse h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) _,
   fun _ => SpecialLinearCorrectedGraphR6.corrected_mem _ A _ _ (weights_reverse h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) _⟩

theorem proper_GL (a : Lˣ)
    (ha : weight L (scalarFrobenius F L) (commonLevel n) n alpha a≠0)
    (hmoved : a⁻¹*((graphScalar h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma)*a⁻¹)∉stabilizer
      (weight L (scalarFrobenius F L) (commonLevel n) n alpha)) :
    IsIntegral (GeneralLinearCentralizerSchemeR6.centralizerGroup L (Index L (scalarFrobenius F L) (commonLevel n) n alpha) (weights h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma)).X.left ∧
    ConnectedSpace (GeneralLinearCentralizerSchemeR6.centralizerGroup L (Index L (scalarFrobenius F L) (commonLevel n) n alpha) (weights h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma)).X.left ∧
    IsClosedImmersion (GeneralLinearCentralizerSchemeR6.inclusion L (Index L (scalarFrobenius F L) (commonLevel n) n alpha) (weights h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma)).hom.hom.left ∧
    ¬IsIso (GeneralLinearCentralizerSchemeR6.inclusion L (Index L (scalarFrobenius F L) (commonLevel n) n alpha) (weights h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma)).hom.hom :=
  ScalarLabelAllGraphSchemeR6.integral_connected_closed_proper L (scalarFrobenius F L)
    (commonLevel n) n alpha (graphScalar h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) (graphInvariant h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) a ha hmoved

theorem proper_SL (a : Lˣ)
    (ha : weight L (scalarFrobenius F L) (commonLevel n) n alpha a≠0)
    (hmoved : a⁻¹*((graphScalar h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma)*a⁻¹)∉stabilizer
      (weight L (scalarFrobenius F L) (commonLevel n) n alpha)) :
    IsIntegral (specialGroup L (Index L (scalarFrobenius F L) (commonLevel n) n alpha) (weights h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma)).X.left ∧
    ConnectedSpace (specialGroup L (Index L (scalarFrobenius F L) (commonLevel n) n alpha) (weights h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma)).X.left ∧
    IsClosedImmersion (ambientInclusion L (Index L (scalarFrobenius F L) (commonLevel n) n alpha) (weights h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma)).hom.hom.left ∧
    ¬IsIso (ambientInclusion L (Index L (scalarFrobenius F L) (commonLevel n) n alpha) (weights h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma)).hom.hom :=
  ScalarLabelAllGraphSpecialSchemeR6.integral_connected_closed_proper L (scalarFrobenius F L)
    (commonLevel n) n alpha (graphScalar h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) (graphInvariant h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) a ha hmoved

theorem cocharacter_nontrivial (a : Lˣ)
    (ha : weight L (scalarFrobenius F L) (commonLevel n) n alpha a≠0)
    (hmoved : a⁻¹*((graphScalar h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma)*a⁻¹)∉stabilizer
      (weight L (scalarFrobenius F L) (commonLevel n) n alpha)) :
    cocharacter h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma ≠ SpecialLinearCocharacterSchemeR6.cocharacter L (Index L (scalarFrobenius F L) (commonLevel n) n alpha)
      (fun _ => 0) (by simp) :=
  ScalarLabelAllGraphSpecialCocharacterR6.source_ne_zero_cocharacter L (scalarFrobenius F L)
    (commonLevel n) n alpha (graphScalar h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) (graphInvariant h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) a ha hmoved

theorem centralizer_functor (A : CommAlgCat L)
    (f : (algSpec (CommRingCat.of L)).obj (op A) ⟶ (specialGroup L (Index L (scalarFrobenius F L) (commonLevel n) n alpha) (fun _=>0)).X) :
    (∃g:(algSpec (CommRingCat.of L)).obj (op A) ⟶ (specialGroup L (Index L (scalarFrobenius F L) (commonLevel n) n alpha) (weights h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma)).X,
      g ≫ (ambientInclusion L (Index L (scalarFrobenius F L) (commonLevel n) n alpha) (weights h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma)).hom.hom=f) ↔
    ∀(B:CommAlgCat L)(e:A⟶B)
      (t:(algSpec (CommRingCat.of L)).obj (op B) ⟶ (multiplicativeGroup L).X),
      ((algSpec (CommRingCat.of L)).map e.op ≫ f)*(t ≫ (cocharacter h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma).hom.hom)=
      (t ≫ (cocharacter h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma).hom.hom)*((algSpec (CommRingCat.of L)).map e.op ≫ f) :=
  SpecialLinearCentralizerFunctorR6.factors_iff_all_points L _ _ (weights_sum h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) A f

end Feit.SourceLinearGraphGeometryR6
