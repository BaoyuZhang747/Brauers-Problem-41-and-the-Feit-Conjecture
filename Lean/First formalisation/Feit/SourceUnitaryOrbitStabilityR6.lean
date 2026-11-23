import Feit.SourceGraphFieldConstituentWeightsR6
import Feit.ScalarLabelFieldCentralizerR6
import Feit.ScalarLabelInverseFieldR6
import Feit.ScalarLabelOrbitSchemeR6

/-! Original Unitary source-character stabilizers act on the SAME full-orbit
centralizer, without any separately fixed graph datum. Genuine coefficient
or combined graph-field fixedness derives the scalar correction and original
source comparison. Every coefficient-ring GL/SL centralizer is preserved.
The literal two-supported-orbit condition gives proper connected closed
geometric centralizers; no rational descent or finite GU identification. -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Feit.SourceUnitaryOrbitStabilityR6
open Matrix ActualSourceScalarLabelsR5 FiniteTorusCharacterFourierR3 FiniteTorusDualLabelsR3
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open NormalizedUnitarySourceCharacterInterfaceR6
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6 ScalarLabelOrbitWeightsR6
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open WeightedScalarStabilizerR6 FullProjectiveCentralizerR6

local instance specialFinite (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K=2) (n : ℕ) : Finite (standardSU F K hquad n) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

variable
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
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
  (hE2 : UnitaryPublishedEvaluation F K L hquad e p psi h hb hJordan
    (actualUnitaryTorusCoordinates F K L hquad e hGrove) U)
  (n : ℕ) (hn : 0<n) (alpha : UnitaryScalarLabels F L n)
  (rho : Irr (standardGU F K hquad n)) (hrho : rho=U.character n hn alpha)
  (chi : Irr (standardSU F K hquad n)) (hchi : Irr.LiesAbove (toGU F K hquad n) chi rho)

local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) (commonLevel n)) := Fintype.ofFinite _
local notation "I" => Index L (inverseFrobenius F L) (commonLevel n) n alpha
local notation "w" => sourceWeights L (inverseFrobenius F L) (commonLevel n) n alpha
local notation "src" => ScalarLabelProjectiveCentralizerR6.matrix L (inverseFrobenius F L) (commonLevel n) n alpha
local notation "GLM" => GeneralLinearCentralizerSchemeR6.centralizerGroup L I w
local notation "GLj" => GeneralLinearCentralizerSchemeR6.inclusion L I w
local notation "SLM" => SpecialLinearCentralizerSchemeR6.specialGroup L I w
local notation "SLj" => SpecialLinearAmbientSchemeR6.ambientInclusion L I w

include hE2 hrho hchi hsep hGU in
theorem coefficients_stabilize (g : standardGU F K hquad n) (tau : K ≃+* K)
    (hfix : Irr.automorphism (StandardSpecialUnitaryAutomorphismsR3.conjugation F K hquad n g*StandardSpecialUnitaryAutomorphismsR3.coefficientAutomorphism F K hquad n tau) chi=chi)
    (x y : Lˣ) (hx : weight L (inverseFrobenius F L) (commonLevel n) n alpha x≠0) (hy : weight L (inverseFrobenius F L) (commonLevel n) n alpha y≠0)
    (hxy : x⁻¹*y∉stabilizer (weight L (inverseFrobenius F L) (commonLevel n) n alpha)) :
    ∃ sigma : L ≃+* L, (∀x,sigma (e x)=e (tau x)) ∧
    ∃ c : fixedTorus (inverseFrobenius F L) 1, ∃ hinv : ∀t,weight L (inverseFrobenius F L) (commonLevel n) n alpha
      (c.val*ScalarLabelFieldCentralizerR6.unitAction L sigma t)=weight L (inverseFrobenius F L) (commonLevel n) n alpha t,
    (ScalarLabelFieldCentralizerR6.corrected L (inverseFrobenius F L) (commonLevel n) n alpha sigma c.val hinv src=
      GeneralLinearGroup.scalar I (c.val)⁻¹*src) ∧
    (∀ (A : Type) [CommRing A] (f : A ≃+* A),
      (∀t:GeneralLinearGroup I A,
        WeightCentralizerSemilinearR6.reindex I A (ScalarLabelFieldCentralizerR6.fieldIndex L (inverseFrobenius F L) (commonLevel n) n alpha sigma c.val hinv)
          (GeneralLinearGroup.map f.toRingHom t)∈GeneralLinearWeightCentralizerR6.centralizer I w A ↔
        t∈GeneralLinearWeightCentralizerR6.centralizer I w A) ∧
      (∀t:SpecialLinearGroup I A,
        SpecialLinearCorrectedGraphR6.reindex I A (ScalarLabelFieldCentralizerR6.fieldIndex L (inverseFrobenius F L) (commonLevel n) n alpha sigma c.val hinv)
          (SpecialLinearGroup.map f.toRingHom t)∈SpecialLinearWeightBlocksR6.specialCentralizer I w A ↔
        t∈SpecialLinearWeightBlocksR6.specialCentralizer I w A)) ∧
    (fullCentralizer L I src≤GeneralLinearWeightCentralizerR6.centralizer I w L) ∧
    (IsIntegral (GLM).X.left ∧ ConnectedSpace (GLM).X.left ∧
      IsClosedImmersion (GLj).hom.hom.left ∧ ¬IsIso (GLj).hom.hom) ∧
    (IsIntegral (SLM).X.left ∧ ConnectedSpace (SLM).X.left ∧
      IsClosedImmersion (SLj).hom.hom.left ∧ ¬IsIso (SLj).hom.hom) := by
  obtain ⟨sigma,hs,c,hc⟩ := SourceUnitaryConstituentWeightsR6.coefficients_weight
    h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi g tau hfix
  refine ⟨sigma,hs,c,hc,?_,?_,?_,?_,?_⟩
  · exact ScalarLabelFieldCentralizerR6.corrected_source_matrix L (inverseFrobenius F L) (commonLevel n) n alpha sigma c.val hc
  · intro A inst f
    exact ⟨fun t => ScalarLabelOrbitSemilinearR6.coefficients_GL L (inverseFrobenius F L) (commonLevel n) n alpha
      (ScalarLabelFieldCentralizerR6.unitAction L sigma) c.val hc A f t,
      fun t => ScalarLabelOrbitSemilinearR6.coefficients_SL L (inverseFrobenius F L) (commonLevel n) n alpha
      (ScalarLabelFieldCentralizerR6.unitAction L sigma) c.val hc A f t⟩
  · exact ScalarLabelOrbitWeightsR6.fullCentralizer_le L (inverseFrobenius F L) (commonLevel n) n alpha
  · exact ScalarLabelOrbitSchemeR6.GL_integral_connected_closed_proper L (inverseFrobenius F L) (commonLevel n) n alpha x y hx hy hxy
  · exact ScalarLabelOrbitSchemeR6.SL_integral_connected_closed_proper L (inverseFrobenius F L) (commonLevel n) n alpha x y hx hy hxy

include hE2 hrho hchi hsep hGU in
theorem graph_coefficients_stabilize (g : standardGU F K hquad n) (tau : K ≃+* K)
    (hfix : Irr.automorphism (StandardSpecialUnitaryAutomorphismsR3.conjugation F K hquad n g*(StandardSpecialUnitaryAutomorphismsR3.graph F K hquad n*StandardSpecialUnitaryAutomorphismsR3.coefficientAutomorphism F K hquad n tau)) chi=chi)
    (x y : Lˣ) (hx : weight L (inverseFrobenius F L) (commonLevel n) n alpha x≠0) (hy : weight L (inverseFrobenius F L) (commonLevel n) n alpha y≠0)
    (hxy : x⁻¹*y∉stabilizer (weight L (inverseFrobenius F L) (commonLevel n) n alpha)) :
    ∃ sigma : L ≃+* L, (∀x,sigma (e x)=e (tau x)) ∧
    ∃ c : fixedTorus (inverseFrobenius F L) 1, ∃ hinv : ∀t,weight L (inverseFrobenius F L) (commonLevel n) n alpha
      (c.val*ScalarLabelInverseFieldR6.inverseUnitAction L sigma t)=weight L (inverseFrobenius F L) (commonLevel n) n alpha t,
    (ScalarLabelInverseFieldR6.corrected L (inverseFrobenius F L) (commonLevel n) n alpha sigma c.val hinv src=
      GeneralLinearGroup.scalar I (c.val)⁻¹*src) ∧
    (∀ (A : Type) [CommRing A] (f : A ≃+* A),
      (∀t:GeneralLinearGroup I A,
        GeneralLinearCorrectedGraphR6.corrected I A (ScalarLabelInverseFieldR6.inverseIndex L (inverseFrobenius F L) (commonLevel n) n alpha sigma c.val hinv)
          (GeneralLinearGroup.map f.toRingHom t)∈GeneralLinearWeightCentralizerR6.centralizer I w A ↔
        t∈GeneralLinearWeightCentralizerR6.centralizer I w A) ∧
      (∀t:SpecialLinearGroup I A,
        SpecialLinearCorrectedGraphR6.corrected I A (ScalarLabelInverseFieldR6.inverseIndex L (inverseFrobenius F L) (commonLevel n) n alpha sigma c.val hinv)
          (SpecialLinearGroup.map f.toRingHom t)∈SpecialLinearWeightBlocksR6.specialCentralizer I w A ↔
        t∈SpecialLinearWeightBlocksR6.specialCentralizer I w A)) ∧
    (fullCentralizer L I src≤GeneralLinearWeightCentralizerR6.centralizer I w L) ∧
    (IsIntegral (GLM).X.left ∧ ConnectedSpace (GLM).X.left ∧
      IsClosedImmersion (GLj).hom.hom.left ∧ ¬IsIso (GLj).hom.hom) ∧
    (IsIntegral (SLM).X.left ∧ ConnectedSpace (SLM).X.left ∧
      IsClosedImmersion (SLj).hom.hom.left ∧ ¬IsIso (SLj).hom.hom) := by
  obtain ⟨sigma,hs,c,hc⟩ := SourceGraphFieldConstituentWeightsR6.Unitary.weight
    h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi g tau hfix
  refine ⟨sigma,hs,c,hc,?_,?_,?_,?_,?_⟩
  · exact ScalarLabelInverseFieldR6.corrected_source_matrix L (inverseFrobenius F L) (commonLevel n) n alpha sigma c.val hc
  · intro A inst f
    exact ⟨fun t => ScalarLabelInverseFieldR6.preserves_centralizer L (inverseFrobenius F L) (commonLevel n) n alpha sigma c.val hc A f t,
      fun t => ScalarLabelInverseFieldR6.preserves_SLcentralizer L (inverseFrobenius F L) (commonLevel n) n alpha sigma c.val hc A f t⟩
  · exact ScalarLabelOrbitWeightsR6.fullCentralizer_le L (inverseFrobenius F L) (commonLevel n) n alpha
  · exact ScalarLabelOrbitSchemeR6.GL_integral_connected_closed_proper L (inverseFrobenius F L) (commonLevel n) n alpha x y hx hy hxy
  · exact ScalarLabelOrbitSchemeR6.SL_integral_connected_closed_proper L (inverseFrobenius F L) (commonLevel n) n alpha x y hx hy hxy

end Feit.SourceUnitaryOrbitStabilityR6
