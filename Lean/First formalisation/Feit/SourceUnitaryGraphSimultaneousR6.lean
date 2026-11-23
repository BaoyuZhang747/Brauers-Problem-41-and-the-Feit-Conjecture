import Feit.SourceUnitaryGraphGeometryR6
import Feit.SpecialLinearCocharacterEqualityR6
import Feit.ScalarLabelGraphCorrectionIndependenceR6

/-! Simultaneous graph corrections for the ORIGINAL selected SU constituent.
Every actual conjugation-times-graph stabilizer derives its own scalar, but all
these scalars induce the SAME full-orbit involution, weights and cocharacter.
Every such graph correction, followed by an actual full-projective-centralizer
inner correction, fixes its points and preserves the same positive subgroup.
No arbitrary automorphism lift, rational descent or Ru assertion is assumed. -/

noncomputable section
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Feit.SourceUnitaryGraphSimultaneousR6
open Matrix ActualSourceScalarLabelsR5 FiniteTorusDualLabelsR3 FiniteMatrixPrimaryOrbitsR3
open NormalizedUnitarySourceCharacterInterfaceR6 SourcePacketCriterionR6
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open SourceUnitaryGraphDatumR6 SourceUnitaryGraphGeometryR6
open WeightedScalarStabilizerR6 FullProjectiveCentralizerR6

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

variable (gGamma2 : standardGU F K hquad n)
  (hfixGamma2 : Irr.automorphism
    (StandardSpecialUnitaryAutomorphismsR3.conjugation F K hquad n gGamma2*StandardSpecialUnitaryAutomorphismsR3.graph F K hquad n) chi=chi)

theorem graph_scalar_ratio : (graphScalar h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma2 hfixGamma2)*(graphScalar h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma)⁻¹∈stabilizer (weight L (inverseFrobenius F L) (commonLevel n) n alpha) :=
  ScalarLabelGraphCorrectionIndependenceR6.scalarRatio_mem L (inverseFrobenius F L) (commonLevel n) n alpha (graphScalar h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) (graphInvariant h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) (graphScalar h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma2 hfixGamma2) (graphInvariant h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma2 hfixGamma2)

theorem weights_independent : weights h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma2 hfixGamma2=weights h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma :=
  ScalarLabelGraphCorrectionIndependenceR6.all_weights_eq L (inverseFrobenius F L) (commonLevel n) n alpha (graphScalar h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) (graphInvariant h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) (graphScalar h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma2 hfixGamma2) (graphInvariant h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma2 hfixGamma2)

theorem cocharacter_independent : cocharacter h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma2 hfixGamma2=cocharacter h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma :=
  SpecialLinearCocharacterEqualityR6.cocharacter_eq L
    (Index L (inverseFrobenius F L) (commonLevel n) n alpha)
    (weights h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma2 hfixGamma2)
    (weights h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma)
    (weights_sum h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma2 hfixGamma2)
    (weights_sum h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma)
    (weights_independent h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma gGamma2 hfixGamma2)
theorem every_graph_fixes_point (A : Type) [CommRing A] :
    SpecialLinearCorrectedGraphR6.corrected (Index L (inverseFrobenius F L) (commonLevel n) n alpha) (LaurentPolynomial A) (graphPermutation h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma2 hfixGamma2)
      (SpecialLinearLaurentCentralizerR6.coordinates (Index L (inverseFrobenius F L) (commonLevel n) n alpha) (weights h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) A (weights_sum h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma))=
        SpecialLinearLaurentCentralizerR6.coordinates (Index L (inverseFrobenius F L) (commonLevel n) n alpha) (weights h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) A (weights_sum h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) :=
  ScalarLabelGraphCorrectionIndependenceR6.same_coordinates_fixed L (inverseFrobenius F L) (commonLevel n) n alpha (graphScalar h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) (graphInvariant h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) (graphScalar h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma2 hfixGamma2) (graphInvariant h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma2 hfixGamma2) A

theorem every_inner_graph_fixes_point (A : Type) [CommRing A] (f : L →+* A)
    (c : fullCentralizer L (Index L (inverseFrobenius F L) (commonLevel n) n alpha) (matrix L (inverseFrobenius F L) (commonLevel n) n alpha)) (t : Aˣ) :
    GeneralLinearGroup.map f c.val * GeneralLinearCorrectedGraphR6.corrected (Index L (inverseFrobenius F L) (commonLevel n) n alpha) A (graphPermutation h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma2 hfixGamma2)
      (GeneralLinearCocharacterPointsR6.pointCocharacter (Index L (inverseFrobenius F L) (commonLevel n) n alpha) (weights h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) A t)*
        (GeneralLinearGroup.map f c.val)⁻¹=
      GeneralLinearCocharacterPointsR6.pointCocharacter (Index L (inverseFrobenius F L) (commonLevel n) n alpha) (weights h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) A t :=
  ScalarLabelGraphCorrectionIndependenceR6.same_inner_corrected_point L (inverseFrobenius F L) (commonLevel n) n alpha (graphScalar h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) (graphInvariant h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) (graphScalar h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma2 hfixGamma2) (graphInvariant h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma2 hfixGamma2) A f c t

theorem every_inner_graph_preserves_positive (r : ℤ) (hr : 0<r)
    (c : fullCentralizer L (Index L (inverseFrobenius F L) (commonLevel n) n alpha) (matrix L (inverseFrobenius F L) (commonLevel n) n alpha)) (g : GeneralLinearGroup (Index L (inverseFrobenius F L) (commonLevel n) n alpha) L)
    (hg : g∈WeightedUnipotentSubgroupsR2.unitSubgroup L (weights h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) r hr) :
    c.val*GeneralLinearCorrectedGraphR6.corrected (Index L (inverseFrobenius F L) (commonLevel n) n alpha) L (graphPermutation h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma2 hfixGamma2) g*c.val⁻¹∈
      WeightedUnipotentSubgroupsR2.unitSubgroup L (weights h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) r hr :=
  ScalarLabelGraphCorrectionIndependenceR6.same_inner_corrected_positive L (inverseFrobenius F L) (commonLevel n) n alpha (graphScalar h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) (graphInvariant h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) (graphScalar h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma2 hfixGamma2) (graphInvariant h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma2 hfixGamma2) r hr c g hg

end Feit.SourceUnitaryGraphSimultaneousR6
