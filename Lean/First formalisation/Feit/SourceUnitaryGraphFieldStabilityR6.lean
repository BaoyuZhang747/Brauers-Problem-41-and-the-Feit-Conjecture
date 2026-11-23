import Feit.SourceUnitaryGraphGeometryR6
import Feit.ScalarLabelFieldAllAlgebrasR6

/-! Field stabilizers of the SAME original published GU/SU constituent
preserve its graph-chosen geometric centralizers. The genuine same-e
extension and degree-one inverse-Frobenius scalar are derived. Literal
matrix and all-coefficient-algebra stability are retained. Separate graph
and field fixedness hypotheses remain visible; no mixed-word fixedness,
rational descent or standard-GU fixed-group identification is inferred. -/

noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open scoped Classical BigOperators CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Feit.SourceUnitaryGraphFieldStabilityR6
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

theorem coefficients_stabilize (g : standardGU F K hquad n) (tau : K ≃+* K)
    (hfix : Irr.automorphism
      (StandardSpecialUnitaryAutomorphismsR3.conjugation F K hquad n g*
        StandardSpecialUnitaryAutomorphismsR3.coefficientAutomorphism F K hquad n tau) chi=chi) :
    ∃ sigma : L ≃+* L, (∀x,sigma (e x)=e (tau x)) ∧
    ∃ c : FiniteTorusCharacterFourierR3.fixedTorus (inverseFrobenius F L) 1, ∃ hfield : ∀x,weight L (inverseFrobenius F L) (commonLevel n) n alpha
      (c.val*ScalarLabelFieldCentralizerR6.unitAction L sigma x)=
      weight L (inverseFrobenius F L) (commonLevel n) n alpha x,
    (ScalarLabelFieldCentralizerR6.corrected L (inverseFrobenius F L) (commonLevel n) n alpha sigma c.val hfield
      (ScalarLabelProjectiveCentralizerR6.matrix L (inverseFrobenius F L) (commonLevel n) n alpha)=
      GeneralLinearGroup.scalar (Index L (inverseFrobenius F L) (commonLevel n) n alpha) c.val⁻¹*
        ScalarLabelProjectiveCentralizerR6.matrix L (inverseFrobenius F L) (commonLevel n) n alpha) ∧
    (∀x:GeneralLinearGroup (Index L (inverseFrobenius F L) (commonLevel n) n alpha) L,
      ScalarLabelFieldCentralizerR6.corrected L (inverseFrobenius F L) (commonLevel n) n alpha sigma c.val hfield x∈
        GeneralLinearWeightCentralizerR6.centralizer (Index L (inverseFrobenius F L) (commonLevel n) n alpha) (weights h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) L ↔
        x∈GeneralLinearWeightCentralizerR6.centralizer (Index L (inverseFrobenius F L) (commonLevel n) n alpha) (weights h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) L) ∧
    (∀x:SpecialLinearGroup (Index L (inverseFrobenius F L) (commonLevel n) n alpha) L,
      ScalarLabelFieldCentralizerR6.correctedSL L (inverseFrobenius F L) (commonLevel n) n alpha sigma c.val hfield x∈
        SpecialLinearWeightBlocksR6.specialCentralizer (Index L (inverseFrobenius F L) (commonLevel n) n alpha) (weights h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) L ↔
        x∈SpecialLinearWeightBlocksR6.specialCentralizer (Index L (inverseFrobenius F L) (commonLevel n) n alpha) (weights h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) L) ∧
    (∀ (A : Type) [CommRing A] (f : A ≃+* A),
      (∀x:GeneralLinearGroup (Index L (inverseFrobenius F L) (commonLevel n) n alpha) A,
        WeightCentralizerSemilinearR6.reindex (Index L (inverseFrobenius F L) (commonLevel n) n alpha) A
          (ScalarLabelFieldCentralizerR6.fieldIndex L (inverseFrobenius F L) (commonLevel n) n alpha sigma c.val hfield)
          (GeneralLinearGroup.map f.toRingHom x)∈GeneralLinearWeightCentralizerR6.centralizer (Index L (inverseFrobenius F L) (commonLevel n) n alpha) (weights h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) A ↔
          x∈GeneralLinearWeightCentralizerR6.centralizer (Index L (inverseFrobenius F L) (commonLevel n) n alpha) (weights h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) A) ∧
      (∀x:SpecialLinearGroup (Index L (inverseFrobenius F L) (commonLevel n) n alpha) A,
        SpecialLinearCorrectedGraphR6.reindex (Index L (inverseFrobenius F L) (commonLevel n) n alpha) A
          (ScalarLabelFieldCentralizerR6.fieldIndex L (inverseFrobenius F L) (commonLevel n) n alpha sigma c.val hfield)
          (SpecialLinearGroup.map f.toRingHom x)∈SpecialLinearWeightBlocksR6.specialCentralizer (Index L (inverseFrobenius F L) (commonLevel n) n alpha) (weights h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) A ↔
          x∈SpecialLinearWeightBlocksR6.specialCentralizer (Index L (inverseFrobenius F L) (commonLevel n) n alpha) (weights h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) A)) := by
  obtain ⟨sigma,hs,c,hc⟩ := SourceUnitaryConstituentWeightsR6.coefficients_weight
    h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi g tau hfix
  refine ⟨sigma,hs,c,hc,?_,?_,?_,?_⟩
  · exact ScalarLabelFieldCentralizerR6.corrected_source_matrix L (inverseFrobenius F L)
      (commonLevel n) n alpha sigma c.val hc
  · intro x
    exact ScalarLabelFieldCentralizerR6.preserves_centralizer L (inverseFrobenius F L)
      (commonLevel n) n alpha sigma c.val hc (graphScalar h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) (graphInvariant h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) x
  · intro x
    exact ScalarLabelFieldCentralizerR6.preserves_SLcentralizer L (inverseFrobenius F L)
      (commonLevel n) n alpha sigma c.val hc (graphScalar h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) (graphInvariant h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) x
  · intro A inst f
    exact ⟨fun x => ScalarLabelFieldAllAlgebrasR6.preserves_GL L (inverseFrobenius F L)
      (commonLevel n) n alpha sigma c.val hc (graphScalar h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) (graphInvariant h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) A f x,
      fun x => ScalarLabelFieldAllAlgebrasR6.preserves_SL L (inverseFrobenius F L)
      (commonLevel n) n alpha sigma c.val hc (graphScalar h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) (graphInvariant h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) A f x⟩

end Feit.SourceUnitaryGraphFieldStabilityR6
