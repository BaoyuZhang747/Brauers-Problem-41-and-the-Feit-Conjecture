import Feit.SourceUnitaryRationalInverseFieldR6
import Feit.SourceGraphFieldConstituentWeightsR6

/-! The SAME original published GU character and its fixed SU constituent
derive the actual degree-one corrections preserving the SAME rational
full-orbit GU/SU subgroups. The resulting actions are explicitly the
same-h Lang transports of source-coordinate corrections. No arbitrary
weight invariance, separately fixed graph in the mixed case, or preferred
uncorrected standard-action identification is supplied or inferred. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUnitaryRationalOrbitStabilityR6
open Matrix ActualSourceScalarLabelsR5 FiniteTorusCharacterFourierR3 FiniteTorusDualLabelsR3
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open NormalizedUnitarySourceCharacterInterfaceR6 ScalarLabelWeightedSupportR6
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open SourceUnitaryRationalOrbitSubgroupR6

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
  (hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L)
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (U : UnitarySourceMap F K L hquad e p psi (actualUnitaryTorusCoordinates F K L hquad e hGrove))
  (hE2 : UnitaryPublishedEvaluation F K L hquad e p psi h hb hJordan
    (actualUnitaryTorusCoordinates F K L hquad e hGrove) U)
  (n : ℕ) (hn : 0<n) (alpha : UnitaryScalarLabels F L n)
  (rho : Irr (standardGU F K hquad n)) (hrho : rho=U.character n hn alpha)
  (chi : Irr (standardSU F K hquad n)) (hchi : Irr.LiesAbove (toGU F K hquad n) chi rho)

local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) (commonLevel n)) := Fintype.ofFinite _

include hE2 hrho hchi hsep hGU in
theorem coefficients_stabilize (g : standardGU F K hquad n) (tau : K ≃+* K)
    (hfix : Irr.automorphism (StandardSpecialUnitaryAutomorphismsR3.conjugation F K hquad n g*
      StandardSpecialUnitaryAutomorphismsR3.coefficientAutomorphism F K hquad n tau) chi=chi) :
    ∃sigma:L≃+*L,(∀x,sigma (e x)=e (tau x)) ∧
    ∃c:fixedTorus (inverseFrobenius F L) 1,
    ∃hc:∀x,weight L (inverseFrobenius F L) (commonLevel n) n alpha
      (c.val*ScalarLabelFieldCentralizerR6.unitAction L sigma x)=
        weight L (inverseFrobenius F L) (commonLevel n) n alpha x,
    (∀t:standardGU F K hquad n,
      SourceUnitaryRationalGraphSubgroupR6.fieldAction F L (commonLevel n) n alpha hn hLang K hquad e sigma c hc t∈
        subgroupL F L (commonLevel n) n alpha hn hLang K hquad e ↔
      t∈subgroupL F L (commonLevel n) n alpha hn hLang K hquad e) ∧
    (∀t:standardSU F K hquad n,
      SourceUnitaryRationalSpecialActionsR6.fieldSpecial F L (commonLevel n) n alpha hn hLang K hquad e sigma c hc t∈
        subgroupM F L (commonLevel n) n alpha hn hLang K hquad e ↔
      t∈subgroupM F L (commonLevel n) n alpha hn hLang K hquad e) := by
  obtain ⟨sigma,hs,c,hc⟩ := SourceUnitaryConstituentWeightsR6.coefficients_weight
    h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi g tau hfix
  exact ⟨sigma,hs,c,hc,
    SourceUnitaryRationalInverseFieldR6.field_mem F L (commonLevel n) n alpha hn hLang K hquad e sigma c hc,
    SourceUnitaryRationalInverseFieldR6.fieldSpecial_mem F L (commonLevel n) n alpha hn hLang K hquad e sigma c hc⟩

include hE2 hrho hchi hsep hGU in
theorem graph_coefficients_stabilize (g : standardGU F K hquad n) (tau : K ≃+* K)
    (hfix : Irr.automorphism (StandardSpecialUnitaryAutomorphismsR3.conjugation F K hquad n g*
      (StandardSpecialUnitaryAutomorphismsR3.graph F K hquad n*
        StandardSpecialUnitaryAutomorphismsR3.coefficientAutomorphism F K hquad n tau)) chi=chi) :
    ∃sigma:L≃+*L,(∀x,sigma (e x)=e (tau x)) ∧
    ∃c:fixedTorus (inverseFrobenius F L) 1,
    ∃hc:∀x,weight L (inverseFrobenius F L) (commonLevel n) n alpha
      (c.val*ScalarLabelInverseFieldR6.inverseUnitAction L sigma x)=
        weight L (inverseFrobenius F L) (commonLevel n) n alpha x,
    (∀t:standardGU F K hquad n,
      SourceUnitaryRationalInverseFieldR6.action F L (commonLevel n) n alpha hn hLang K hquad e sigma c hc t∈
        subgroupL F L (commonLevel n) n alpha hn hLang K hquad e ↔
      t∈subgroupL F L (commonLevel n) n alpha hn hLang K hquad e) ∧
    (∀t:standardSU F K hquad n,
      SourceUnitaryRationalInverseFieldR6.specialAction F L (commonLevel n) n alpha hn hLang K hquad e sigma c hc t∈
        subgroupM F L (commonLevel n) n alpha hn hLang K hquad e ↔
      t∈subgroupM F L (commonLevel n) n alpha hn hLang K hquad e) := by
  obtain ⟨sigma,hs,c,hc⟩ := SourceGraphFieldConstituentWeightsR6.Unitary.weight
    h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi g tau hfix
  exact ⟨sigma,hs,c,hc,
    SourceUnitaryRationalInverseFieldR6.action_mem F L (commonLevel n) n alpha hn hLang K hquad e sigma c hc,
    SourceUnitaryRationalInverseFieldR6.specialAction_mem F L (commonLevel n) n alpha hn hLang K hquad e sigma c hc⟩

end Feit.SourceUnitaryRationalOrbitStabilityR6
