import Feit.SourceUnitaryGraphDatumR6
import Feit.SourceUnitaryFrobeniusCentralizerR6
import Feit.ScalarLabelAllGraphSchemeR6
import Feit.ScalarLabelAllGraphSpecialCocharacterR6

/-! SAME original published GU and actual graph-fixed SU constituent
construct the original all-pair cocharacter centralizer over L. Its proper
connected closed GL/SL geometry follows under the literal moved-orbit
condition. The corrected inverse-q matrix action preserves the SAME
centralizers. This is algebraic geometry over L plus actual matrix actions;
no standard rational GU fixed-group identification or Lang descent is
claimed. -/

noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open scoped Classical BigOperators CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Feit.SourceUnitaryGraphGeometryR6
open Matrix ActualSourceScalarLabelsR5 FiniteTorusDualLabelsR3 FiniteMatrixPrimaryOrbitsR3
open NormalizedUnitarySourceCharacterInterfaceR6 SourcePacketCriterionR6
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open SourceUnitaryGraphDatumR6 SpecialLinearCentralizerSchemeR6 SpecialLinearAmbientSchemeR6
open IntegerWeightSchemeCocharacterR6 WeightedScalarStabilizerR6

open FiniteUnitaryEigenKernelProfilesR3 CenteredStandardUnitaryGroupR3
open CenteredStandardSpecialUnitaryR3

local instance specialFinite (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K=2) (n : ℕ) : Finite (standardSU F K hquad n) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGU : FullGreenCharacterFormulaInputR4.UnitaryCharacterFormulaInput h hb hJordan)
  (hsep : FullGreenFormulaClassificationInputR5.UnitaryFormulaInjectivityInput h hb hJordan)
  (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K=2) (e : K →ₐ[F] L)
  (hGrove : FiniteHermitianIsometryStatementR6.Statement F K hquad)
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (U : UnitarySourceMap F K L hquad e p psi (actualUnitaryTorusCoordinates F K L hquad e hGrove))
  (hE2 : UnitaryPublishedEvaluation F K L hquad e p psi h hb hJordan (actualUnitaryTorusCoordinates F K L hquad e hGrove) U)
  (n : ℕ) (hn : 0<n) (alpha : UnitaryScalarLabels F L n)
  (rho : Irr (standardGU F K hquad n)) (hrho : rho=U.character n hn alpha)
  (chi : Irr (standardSU F K hquad n))
  (hchi : Irr.LiesAbove (toGU F K hquad n) chi rho)
  (gGamma : standardGU F K hquad n)
  (hfixGamma : Irr.automorphism
    (StandardSpecialUnitaryAutomorphismsR3.conjugation F K hquad n gGamma*
      StandardSpecialUnitaryAutomorphismsR3.graph F K hquad n) chi=chi)


local instance torusFintype : Fintype (FiniteTorusCharacterFourierR3.fixedTorus
    (inverseFrobenius F L) (commonLevel n)) := Fintype.ofFinite _

def cocharacter : multiplicativeGroup L ⟶ specialGroup L (Index L (inverseFrobenius F L) (commonLevel n) n alpha) (fun _ => 0) :=
  SpecialLinearCocharacterSchemeR6.cocharacter L (Index L (inverseFrobenius F L) (commonLevel n) n alpha) (weights h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) (weights_sum h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma)

theorem cocharacter_point :
    ambientPointEquiv L (Index L (inverseFrobenius F L) (commonLevel n) n alpha) (CommAlgCat.of L (LaurentPolynomial L))
      (cocharacter h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma).hom.hom=
      SpecialLinearLaurentCentralizerR6.coordinates (Index L (inverseFrobenius F L) (commonLevel n) n alpha) (weights h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) L (weights_sum h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) :=
  SpecialLinearCocharacterSchemeR6.cocharacter_point L _ _ _

theorem graph_fixes_point (A : Type) [CommRing A] :
    SpecialLinearCorrectedGraphR6.corrected (Index L (inverseFrobenius F L) (commonLevel n) n alpha) (LaurentPolynomial A) (graphPermutation h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma)
      (SpecialLinearLaurentCentralizerR6.coordinates (Index L (inverseFrobenius F L) (commonLevel n) n alpha) (weights h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) A (weights_sum h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma))=
      SpecialLinearLaurentCentralizerR6.coordinates (Index L (inverseFrobenius F L) (commonLevel n) n alpha) (weights h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) A (weights_sum h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) :=
  SpecialLinearCorrectedGraphR6.corrected_coordinates _ A _ _ (weights_reverse h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) _

theorem graph_preserves_centralizers (A : Type) [CommRing A] :
    (∀g:GeneralLinearGroup (Index L (inverseFrobenius F L) (commonLevel n) n alpha) A,
      GeneralLinearCorrectedGraphR6.corrected (Index L (inverseFrobenius F L) (commonLevel n) n alpha) A (graphPermutation h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) g∈
        GeneralLinearWeightCentralizerR6.centralizer (Index L (inverseFrobenius F L) (commonLevel n) n alpha) (weights h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) A ↔
        g∈GeneralLinearWeightCentralizerR6.centralizer (Index L (inverseFrobenius F L) (commonLevel n) n alpha) (weights h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) A) ∧
    (∀g:SpecialLinearGroup (Index L (inverseFrobenius F L) (commonLevel n) n alpha) A,
      SpecialLinearCorrectedGraphR6.corrected (Index L (inverseFrobenius F L) (commonLevel n) n alpha) A (graphPermutation h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) g∈
        SpecialLinearWeightBlocksR6.specialCentralizer (Index L (inverseFrobenius F L) (commonLevel n) n alpha) (weights h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) A ↔
        g∈SpecialLinearWeightBlocksR6.specialCentralizer (Index L (inverseFrobenius F L) (commonLevel n) n alpha) (weights h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) A) :=
  ⟨fun _ => GeneralLinearCorrectedGraphR6.corrected_mem _ A _ _ (weights_reverse h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) _,
   fun _ => SpecialLinearCorrectedGraphR6.corrected_mem _ A _ _ (weights_reverse h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) _⟩

theorem frobenius_preserves_centralizers :
    (∀g:GeneralLinearGroup (Index L (inverseFrobenius F L) (commonLevel n) n alpha) L,
      SourceUnitaryFrobeniusCentralizerR6.corrected F L (commonLevel n) n alpha g ∈
        GeneralLinearWeightCentralizerR6.centralizer _ (weights h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) L ↔
      g ∈ GeneralLinearWeightCentralizerR6.centralizer _ (weights h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) L) ∧
    (∀g:SpecialLinearGroup (Index L (inverseFrobenius F L) (commonLevel n) n alpha) L,
      SourceUnitaryFrobeniusCentralizerR6.correctedSL F L (commonLevel n) n alpha g ∈
        SpecialLinearWeightBlocksR6.specialCentralizer _ (weights h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) L ↔
      g ∈ SpecialLinearWeightBlocksR6.specialCentralizer _ (weights h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) L) :=
  ⟨fun g => SourceUnitaryFrobeniusCentralizerR6.preserves_centralizer F L (commonLevel n) n alpha
      (graphScalar h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) (graphInvariant h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) g,
   fun g => SourceUnitaryFrobeniusCentralizerR6.preserves_specialCentralizer F L (commonLevel n) n alpha
      (graphScalar h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) (graphInvariant h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) g⟩

theorem proper_GL (a : Lˣ)
    (ha : weight L (inverseFrobenius F L) (commonLevel n) n alpha a≠0)
    (hmoved : a⁻¹*((graphScalar h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma)*a⁻¹)∉stabilizer
      (weight L (inverseFrobenius F L) (commonLevel n) n alpha)) :
    IsIntegral (GeneralLinearCentralizerSchemeR6.centralizerGroup L (Index L (inverseFrobenius F L) (commonLevel n) n alpha) (weights h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma)).X.left ∧
    ConnectedSpace (GeneralLinearCentralizerSchemeR6.centralizerGroup L (Index L (inverseFrobenius F L) (commonLevel n) n alpha) (weights h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma)).X.left ∧
    IsClosedImmersion (GeneralLinearCentralizerSchemeR6.inclusion L (Index L (inverseFrobenius F L) (commonLevel n) n alpha) (weights h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma)).hom.hom.left ∧
    ¬IsIso (GeneralLinearCentralizerSchemeR6.inclusion L (Index L (inverseFrobenius F L) (commonLevel n) n alpha) (weights h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma)).hom.hom :=
  ScalarLabelAllGraphSchemeR6.integral_connected_closed_proper L (inverseFrobenius F L)
    (commonLevel n) n alpha (graphScalar h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) (graphInvariant h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) a ha hmoved

theorem proper_SL (a : Lˣ)
    (ha : weight L (inverseFrobenius F L) (commonLevel n) n alpha a≠0)
    (hmoved : a⁻¹*((graphScalar h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma)*a⁻¹)∉stabilizer
      (weight L (inverseFrobenius F L) (commonLevel n) n alpha)) :
    IsIntegral (specialGroup L (Index L (inverseFrobenius F L) (commonLevel n) n alpha) (weights h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma)).X.left ∧
    ConnectedSpace (specialGroup L (Index L (inverseFrobenius F L) (commonLevel n) n alpha) (weights h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma)).X.left ∧
    IsClosedImmersion (ambientInclusion L (Index L (inverseFrobenius F L) (commonLevel n) n alpha) (weights h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma)).hom.hom.left ∧
    ¬IsIso (ambientInclusion L (Index L (inverseFrobenius F L) (commonLevel n) n alpha) (weights h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma)).hom.hom :=
  ScalarLabelAllGraphSpecialSchemeR6.integral_connected_closed_proper L (inverseFrobenius F L)
    (commonLevel n) n alpha (graphScalar h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) (graphInvariant h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) a ha hmoved

theorem cocharacter_nontrivial (a : Lˣ)
    (ha : weight L (inverseFrobenius F L) (commonLevel n) n alpha a≠0)
    (hmoved : a⁻¹*((graphScalar h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma)*a⁻¹)∉stabilizer
      (weight L (inverseFrobenius F L) (commonLevel n) n alpha)) :
    cocharacter h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma ≠ SpecialLinearCocharacterSchemeR6.cocharacter L (Index L (inverseFrobenius F L) (commonLevel n) n alpha)
      (fun _ => 0) (by simp) :=
  ScalarLabelAllGraphSpecialCocharacterR6.source_ne_zero_cocharacter L (inverseFrobenius F L)
    (commonLevel n) n alpha (graphScalar h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) (graphInvariant h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) a ha hmoved

theorem centralizer_functor (A : CommAlgCat L)
    (f : (algSpec (CommRingCat.of L)).obj (op A) ⟶ (specialGroup L (Index L (inverseFrobenius F L) (commonLevel n) n alpha) (fun _=>0)).X) :
    (∃g:(algSpec (CommRingCat.of L)).obj (op A) ⟶ (specialGroup L (Index L (inverseFrobenius F L) (commonLevel n) n alpha) (weights h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma)).X,
      g ≫ (ambientInclusion L (Index L (inverseFrobenius F L) (commonLevel n) n alpha) (weights h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma)).hom.hom=f) ↔
    ∀(B:CommAlgCat L)(fB:A⟶B)
      (t:(algSpec (CommRingCat.of L)).obj (op B) ⟶ (multiplicativeGroup L).X),
      ((algSpec (CommRingCat.of L)).map fB.op ≫ f)*(t ≫ (cocharacter h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma).hom.hom)=
      (t ≫ (cocharacter h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma).hom.hom)*((algSpec (CommRingCat.of L)).map fB.op ≫ f) :=
  SpecialLinearCentralizerFunctorR6.factors_iff_all_points L _ _ (weights_sum h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) A f

end Feit.SourceUnitaryGraphGeometryR6
