import Feit.SourceLinearGraphGeometryR6
import Feit.SpecialLinearCocharacterEqualityR6
import Feit.ScalarLabelGraphCorrectionIndependenceR6

/-! Simultaneous graph corrections for the ORIGINAL selected SL constituent.
Every actual conjugation-times-graph stabilizer derives its own scalar, but all
these scalars induce the SAME full-orbit involution, weights and cocharacter.
Every such graph correction, followed by an actual full-projective-centralizer
inner correction, fixes its points and preserves the same positive subgroup.
No arbitrary automorphism lift, rational descent or Ru assertion is assumed. -/

noncomputable section
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Feit.SourceLinearGraphSimultaneousR6
open Matrix ActualSourceScalarLabelsR5 FiniteTorusDualLabelsR3 FiniteMatrixPrimaryOrbitsR3
open NormalizedLinearSourceCharacterInterfaceR6 SourcePacketCriterionR6
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open SourceLinearGraphDatumR6 SourceLinearGraphGeometryR6
open WeightedScalarStabilizerR6 FullProjectiveCentralizerR6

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

variable (gGamma2 : (Matrix (Fin n) (Fin n) F)ˣ)
  (hfixGamma2 : Irr.automorphism
    (LinearMatrixConjugationR3.specialLinear gGamma2*StandardLinearAutomorphismsR3.graph F (Fin n)) chi=chi)

theorem graph_scalar_ratio : (graphScalar h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma2 hfixGamma2)*(graphScalar h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma)⁻¹∈stabilizer (weight L (scalarFrobenius F L) (commonLevel n) n alpha) :=
  ScalarLabelGraphCorrectionIndependenceR6.scalarRatio_mem L (scalarFrobenius F L) (commonLevel n) n alpha (graphScalar h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) (graphInvariant h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) (graphScalar h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma2 hfixGamma2) (graphInvariant h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma2 hfixGamma2)

theorem weights_independent : weights h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma2 hfixGamma2=weights h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma :=
  ScalarLabelGraphCorrectionIndependenceR6.all_weights_eq L (scalarFrobenius F L) (commonLevel n) n alpha (graphScalar h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) (graphInvariant h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) (graphScalar h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma2 hfixGamma2) (graphInvariant h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma2 hfixGamma2)

theorem cocharacter_independent : cocharacter h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma2 hfixGamma2=cocharacter h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma :=
  SpecialLinearCocharacterEqualityR6.cocharacter_eq L
    (Index L (scalarFrobenius F L) (commonLevel n) n alpha)
    (weights h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma2 hfixGamma2)
    (weights h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma)
    (weights_sum h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma2 hfixGamma2)
    (weights_sum h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma)
    (weights_independent h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma gGamma2 hfixGamma2)
theorem every_graph_fixes_point (A : Type) [CommRing A] :
    SpecialLinearCorrectedGraphR6.corrected (Index L (scalarFrobenius F L) (commonLevel n) n alpha) (LaurentPolynomial A) (graphPermutation h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma2 hfixGamma2)
      (SpecialLinearLaurentCentralizerR6.coordinates (Index L (scalarFrobenius F L) (commonLevel n) n alpha) (weights h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) A (weights_sum h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma))=
        SpecialLinearLaurentCentralizerR6.coordinates (Index L (scalarFrobenius F L) (commonLevel n) n alpha) (weights h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) A (weights_sum h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) :=
  ScalarLabelGraphCorrectionIndependenceR6.same_coordinates_fixed L (scalarFrobenius F L) (commonLevel n) n alpha (graphScalar h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) (graphInvariant h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) (graphScalar h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma2 hfixGamma2) (graphInvariant h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma2 hfixGamma2) A

theorem every_inner_graph_fixes_point (A : Type) [CommRing A] (f : L →+* A)
    (c : fullCentralizer L (Index L (scalarFrobenius F L) (commonLevel n) n alpha) (matrix L (scalarFrobenius F L) (commonLevel n) n alpha)) (t : Aˣ) :
    GeneralLinearGroup.map f c.val * GeneralLinearCorrectedGraphR6.corrected (Index L (scalarFrobenius F L) (commonLevel n) n alpha) A (graphPermutation h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma2 hfixGamma2)
      (GeneralLinearCocharacterPointsR6.pointCocharacter (Index L (scalarFrobenius F L) (commonLevel n) n alpha) (weights h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) A t)*
        (GeneralLinearGroup.map f c.val)⁻¹=
      GeneralLinearCocharacterPointsR6.pointCocharacter (Index L (scalarFrobenius F L) (commonLevel n) n alpha) (weights h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) A t :=
  ScalarLabelGraphCorrectionIndependenceR6.same_inner_corrected_point L (scalarFrobenius F L) (commonLevel n) n alpha (graphScalar h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) (graphInvariant h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) (graphScalar h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma2 hfixGamma2) (graphInvariant h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma2 hfixGamma2) A f c t

theorem every_inner_graph_preserves_positive (r : ℤ) (hr : 0<r)
    (c : fullCentralizer L (Index L (scalarFrobenius F L) (commonLevel n) n alpha) (matrix L (scalarFrobenius F L) (commonLevel n) n alpha)) (g : GeneralLinearGroup (Index L (scalarFrobenius F L) (commonLevel n) n alpha) L)
    (hg : g∈WeightedUnipotentSubgroupsR2.unitSubgroup L (weights h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) r hr) :
    c.val*GeneralLinearCorrectedGraphR6.corrected (Index L (scalarFrobenius F L) (commonLevel n) n alpha) L (graphPermutation h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma2 hfixGamma2) g*c.val⁻¹∈
      WeightedUnipotentSubgroupsR2.unitSubgroup L (weights h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) r hr :=
  ScalarLabelGraphCorrectionIndependenceR6.same_inner_corrected_positive L (scalarFrobenius F L) (commonLevel n) n alpha (graphScalar h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) (graphInvariant h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) (graphScalar h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma2 hfixGamma2) (graphInvariant h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma2 hfixGamma2) r hr c g hg

end Feit.SourceLinearGraphSimultaneousR6
