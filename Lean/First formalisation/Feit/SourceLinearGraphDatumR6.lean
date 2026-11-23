import Feit.SourceLinearConstituentWeightsR6
import Feit.ScalarLabelAllGraphWeightsR6

/-! Original-source character data determines a corrected graph scalar.
The literal partition multiplicity invariance is derived from the actual fixed
SL constituent. It then defines the SAME original all-pair integer weights.
No graph covariance, arbitrary lift, or geometric conclusion is assumed. -/

noncomputable section
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceLinearGraphDatumR6
open Matrix ActualSourceScalarLabelsR5 FiniteTorusDualLabelsR3 FiniteMatrixPrimaryOrbitsR3
open NormalizedLinearSourceCharacterInterfaceR6 SourcePacketCriterionR6
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6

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

def graphScalar : Lˣ :=
  Classical.choose (SourceLinearConstituentWeightsR6.graph_weight
    h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma)

theorem graphInvariant :
    ∀x,weight L (scalarFrobenius F L) (commonLevel n) n alpha
      (graphScalar h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma*x⁻¹)=
      weight L (scalarFrobenius F L) (commonLevel n) n alpha x :=
  Classical.choose_spec (SourceLinearConstituentWeightsR6.graph_weight
    h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma)

def weights : Index L (scalarFrobenius F L) (commonLevel n) n alpha → ℤ :=
  ScalarLabelAllGraphWeightsR6.sourceWeights L (scalarFrobenius F L) (commonLevel n) n alpha
    (graphScalar h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma)
    (graphInvariant h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma)

def graphPermutation : Equiv.Perm (Index L (scalarFrobenius F L) (commonLevel n) n alpha) :=
  ScalarLabelGraphPermutationR6.permutation L (scalarFrobenius F L) (commonLevel n) n alpha
    (graphScalar h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma)
    (graphInvariant h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma)

theorem weights_sum :
    ∑i,weights h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma i=0 :=
  ScalarLabelAllGraphWeightsR6.sourceWeights_sum L (scalarFrobenius F L) (commonLevel n) n alpha _ _

theorem weights_reverse (i : Index L (scalarFrobenius F L) (commonLevel n) n alpha) :
    weights h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma
      (graphPermutation h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma i)=
      -weights h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma i :=
  ScalarLabelAllGraphWeightsR6.sourceWeights_reverse L (scalarFrobenius F L) (commonLevel n) n alpha _ _ i

end Feit.SourceLinearGraphDatumR6
