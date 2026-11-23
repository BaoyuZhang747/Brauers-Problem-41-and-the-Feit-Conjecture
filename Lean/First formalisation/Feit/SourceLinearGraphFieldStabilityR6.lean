import Feit.SourceLinearGraphGeometryR6
import Feit.ScalarLabelFieldAllAlgebrasR6

/-! Field stabilizers of the ORIGINAL selected SL constituent preserve the
SAME graph-chosen all-pair GL/SL geometric subgroup. The closure extension,
scalar correction and exact source multiplicity invariance are all derived.
The literal corrected matrix and all-coefficient-ring stability are retained;
this does not assert Frobenius descent or a projective-centralizer functor. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Feit.SourceLinearGraphFieldStabilityR6
open Matrix ActualSourceScalarLabelsR5 FiniteTorusDualLabelsR3 FiniteMatrixPrimaryOrbitsR3
open NormalizedLinearSourceCharacterInterfaceR6 SourcePacketCriterionR6
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open SourceLinearGraphDatumR6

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


theorem coefficients_stabilize (g : (Matrix (Fin n) (Fin n) F)ˣ) (tau : F ≃+* F)
    (hfix : Irr.automorphism
      (LinearMatrixConjugationR3.specialLinear g*LinearCoefficientAutomorphismsR3.specialLinear tau) chi=chi) :
    ∃ sigma : L ≃+* L, (∀x,sigma (algebraMap F L x)=algebraMap F L (tau x)) ∧
    ∃ c : Lˣ, ∃ hfield : ∀x,weight L (scalarFrobenius F L) (commonLevel n) n alpha
      (c*ScalarLabelFieldCentralizerR6.unitAction L sigma x)=
      weight L (scalarFrobenius F L) (commonLevel n) n alpha x,
    (ScalarLabelFieldCentralizerR6.corrected L (scalarFrobenius F L) (commonLevel n) n alpha sigma c hfield
      (ScalarLabelProjectiveCentralizerR6.matrix L (scalarFrobenius F L) (commonLevel n) n alpha)=
      GeneralLinearGroup.scalar (Index L (scalarFrobenius F L) (commonLevel n) n alpha) c⁻¹*
        ScalarLabelProjectiveCentralizerR6.matrix L (scalarFrobenius F L) (commonLevel n) n alpha) ∧
    (∀x:GeneralLinearGroup (Index L (scalarFrobenius F L) (commonLevel n) n alpha) L,
      ScalarLabelFieldCentralizerR6.corrected L (scalarFrobenius F L) (commonLevel n) n alpha sigma c hfield x∈
        GeneralLinearWeightCentralizerR6.centralizer (Index L (scalarFrobenius F L) (commonLevel n) n alpha) (weights h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) L ↔
        x∈GeneralLinearWeightCentralizerR6.centralizer (Index L (scalarFrobenius F L) (commonLevel n) n alpha) (weights h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) L) ∧
    (∀x:SpecialLinearGroup (Index L (scalarFrobenius F L) (commonLevel n) n alpha) L,
      ScalarLabelFieldCentralizerR6.correctedSL L (scalarFrobenius F L) (commonLevel n) n alpha sigma c hfield x∈
        SpecialLinearWeightBlocksR6.specialCentralizer (Index L (scalarFrobenius F L) (commonLevel n) n alpha) (weights h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) L ↔
        x∈SpecialLinearWeightBlocksR6.specialCentralizer (Index L (scalarFrobenius F L) (commonLevel n) n alpha) (weights h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) L) ∧
    (∀ (A : Type) [CommRing A] (f : A ≃+* A),
      (∀x:GeneralLinearGroup (Index L (scalarFrobenius F L) (commonLevel n) n alpha) A,
        WeightCentralizerSemilinearR6.reindex (Index L (scalarFrobenius F L) (commonLevel n) n alpha) A
          (ScalarLabelFieldCentralizerR6.fieldIndex L (scalarFrobenius F L) (commonLevel n) n alpha sigma c hfield)
          (GeneralLinearGroup.map f.toRingHom x)∈GeneralLinearWeightCentralizerR6.centralizer (Index L (scalarFrobenius F L) (commonLevel n) n alpha) (weights h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) A ↔
          x∈GeneralLinearWeightCentralizerR6.centralizer (Index L (scalarFrobenius F L) (commonLevel n) n alpha) (weights h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) A) ∧
      (∀x:SpecialLinearGroup (Index L (scalarFrobenius F L) (commonLevel n) n alpha) A,
        SpecialLinearCorrectedGraphR6.reindex (Index L (scalarFrobenius F L) (commonLevel n) n alpha) A
          (ScalarLabelFieldCentralizerR6.fieldIndex L (scalarFrobenius F L) (commonLevel n) n alpha sigma c hfield)
          (SpecialLinearGroup.map f.toRingHom x)∈SpecialLinearWeightBlocksR6.specialCentralizer (Index L (scalarFrobenius F L) (commonLevel n) n alpha) (weights h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) A ↔
          x∈SpecialLinearWeightBlocksR6.specialCentralizer (Index L (scalarFrobenius F L) (commonLevel n) n alpha) (weights h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) A)) := by
  obtain ⟨sigma,hs,c,hc⟩ := SourceLinearConstituentWeightsR6.coefficients_weight
    h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi g tau hfix
  refine ⟨sigma,hs,c,hc,?_,?_,?_,?_⟩
  · exact ScalarLabelFieldCentralizerR6.corrected_source_matrix L (scalarFrobenius F L)
      (commonLevel n) n alpha sigma c hc
  · intro x
    exact ScalarLabelFieldCentralizerR6.preserves_centralizer L (scalarFrobenius F L)
      (commonLevel n) n alpha sigma c hc (graphScalar h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) (graphInvariant h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) x
  · intro x
    exact ScalarLabelFieldCentralizerR6.preserves_SLcentralizer L (scalarFrobenius F L)
      (commonLevel n) n alpha sigma c hc (graphScalar h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) (graphInvariant h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) x
  · intro A inst f
    exact ⟨fun x => ScalarLabelFieldAllAlgebrasR6.preserves_GL L (scalarFrobenius F L)
      (commonLevel n) n alpha sigma c hc (graphScalar h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) (graphInvariant h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) A f x,
      fun x => ScalarLabelFieldAllAlgebrasR6.preserves_SL L (scalarFrobenius F L)
      (commonLevel n) n alpha sigma c hc (graphScalar h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) (graphInvariant h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) A f x⟩

end Feit.SourceLinearGraphFieldStabilityR6
