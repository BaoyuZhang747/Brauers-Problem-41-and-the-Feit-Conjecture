import Feit.SourceUnitaryConstituentWeightsR6
import Feit.ScalarLabelAllGraphWeightsR6

/-! The SAME original published GU character and its actual graph-fixed
SU constituent yield a degree-one inverse-Frobenius torus scalar and the
original all-pair balanced weights. Old registered U/E2 and Grove remain
explicit. No weight-invariance, rational-descent or geometric conclusion
is assumed. -/

noncomputable section
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUnitaryGraphDatumR6
open Matrix ActualSourceScalarLabelsR5 FiniteTorusDualLabelsR3 FiniteMatrixPrimaryOrbitsR3
open NormalizedUnitarySourceCharacterInterfaceR6 SourcePacketCriterionR6
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6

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

def graphTorusScalar : FiniteTorusCharacterFourierR3.fixedTorus (inverseFrobenius F L) 1 :=
  Classical.choose (SourceUnitaryConstituentWeightsR6.graph_weight
    h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma)

def graphScalar : Lˣ := (graphTorusScalar h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma).val

theorem graphScalar_fixed :
    inverseFrobenius F L (graphScalar h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) = graphScalar h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma := by
  have hz := (graphTorusScalar h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma).property
  change (inverseFrobenius F L)^[1]
    (graphScalar h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) = _ at hz
  simpa only [Function.iterate_one, graphScalar] using hz

theorem graphInvariant :
    ∀x,weight L (inverseFrobenius F L) (commonLevel n) n alpha
      (graphScalar h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma*x⁻¹)=
      weight L (inverseFrobenius F L) (commonLevel n) n alpha x :=
  Classical.choose_spec (SourceUnitaryConstituentWeightsR6.graph_weight
    h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma)

def weights : Index L (inverseFrobenius F L) (commonLevel n) n alpha → ℤ :=
  ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) (commonLevel n) n alpha
    (graphScalar h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma)
    (graphInvariant h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma)

def graphPermutation : Equiv.Perm (Index L (inverseFrobenius F L) (commonLevel n) n alpha) :=
  ScalarLabelGraphPermutationR6.permutation L (inverseFrobenius F L) (commonLevel n) n alpha
    (graphScalar h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma)
    (graphInvariant h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma)

theorem weights_sum :
    ∑i,weights h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma i=0 :=
  ScalarLabelAllGraphWeightsR6.sourceWeights_sum L (inverseFrobenius F L) (commonLevel n) n alpha _ _

theorem weights_reverse (i : Index L (inverseFrobenius F L) (commonLevel n) n alpha) :
    weights h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma
      (graphPermutation h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma i)=
      -weights h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma i :=
  ScalarLabelAllGraphWeightsR6.sourceWeights_reverse L (inverseFrobenius F L) (commonLevel n) n alpha _ _ i

end Feit.SourceUnitaryGraphDatumR6
