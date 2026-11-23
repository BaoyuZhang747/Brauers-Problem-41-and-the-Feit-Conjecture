import Feit.SourceUnitaryRationalOrbitStabilityR6
import Feit.SourceUnitaryActionOuterR7
import Feit.SourceUnitaryCorrectedWordsR7

/-! The original published rho and its actual fixed SU constituent produce
subgroup-preserving corrected representatives with exactly the original
outer class. The same e, psi, alpha and Lang h are retained. No free weight
correction, normalizer premise, preferred-action stability or chosen outer
section is supplied. The representative need not itself fix chi. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUnitaryPublishedActionRepresentativesR7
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
theorem coefficient_representative (g : standardGU F K hquad n) (tau : K≃+*K)
    (hfix : Irr.automorphism (StandardSpecialUnitaryAutomorphismsR3.conjugation F K hquad n g*
      StandardSpecialUnitaryAutomorphismsR3.coefficientAutomorphism F K hquad n tau) chi=chi) :
    ∃a:SourceUnitaryCorrectedWordsR7.words F L (commonLevel n) n alpha hn hLang K hquad e,
    ∃t:standardGU F K hquad n,
      a.val.1=MulAut.conj t*StandardGeneralUnitaryAutomorphismsR3.coefficientAutomorphism F K hquad n tau ∧
      a.val.2=StandardSpecialUnitaryAutomorphismsR3.conjugation F K hquad n t*
        StandardSpecialUnitaryAutomorphismsR3.coefficientAutomorphism F K hquad n tau ∧
      SourceUnitaryActionOuterR7.projection F K hquad n a.val.2=
        SourceUnitaryActionOuterR7.projection F K hquad n
          (StandardSpecialUnitaryAutomorphismsR3.conjugation F K hquad n g*
            StandardSpecialUnitaryAutomorphismsR3.coefficientAutomorphism F K hquad n tau) := by
  obtain ⟨sigma,hs,c,hc⟩ := SourceUnitaryConstituentWeightsR6.coefficients_weight
    h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi g tau hfix
  let a := (SourceUnitaryRationalGraphSubgroupR6.fieldAction F L (commonLevel n) n alpha hn hLang K hquad e sigma c hc,
    SourceUnitaryRationalSpecialActionsR6.fieldSpecial F L (commonLevel n) n alpha hn hLang K hquad e sigma c hc)
  have ha : a∈SourceUnitaryCorrectedWordsR7.words F L (commonLevel n) n alpha hn hLang K hquad e :=
    Subgroup.subset_closure (Or.inl ⟨sigma,c,hc,rfl⟩)
  refine ⟨⟨a,ha⟩,SourceUnitaryPreferredActionsR7.fieldInner F L (commonLevel n) n alpha hn hLang K hquad e sigma c hc,
    SourceUnitaryPreferredActionsR7.field_recognition F L (commonLevel n) n alpha hn hLang K hquad e sigma c hc tau hs,
    SourceUnitaryPreferredActionsR7.field_special_recognition F L (commonLevel n) n alpha hn hLang K hquad e sigma c hc tau hs,?_⟩
  change SourceUnitaryActionOuterR7.projection F K hquad n
    (SourceUnitaryRationalSpecialActionsR6.fieldSpecial F L (commonLevel n) n alpha hn hLang K hquad e sigma c hc)=_
  rw [SourceUnitaryActionOuterR7.field_projection F L (commonLevel n) n alpha hn hLang K hquad e sigma c hc tau hs]
  simp only [map_mul,SourceUnitaryActionOuterR7.conjugation_projection,one_mul]

include hE2 hrho hchi hsep hGU in
theorem inverse_representative (g : standardGU F K hquad n) (tau : K≃+*K)
    (hfix : Irr.automorphism (StandardSpecialUnitaryAutomorphismsR3.conjugation F K hquad n g*
      (StandardSpecialUnitaryAutomorphismsR3.graph F K hquad n*
        StandardSpecialUnitaryAutomorphismsR3.coefficientAutomorphism F K hquad n tau)) chi=chi) :
    ∃a:SourceUnitaryCorrectedWordsR7.words F L (commonLevel n) n alpha hn hLang K hquad e,
    ∃t:standardGU F K hquad n,
      a.val.1=MulAut.conj t*(StandardGeneralUnitaryAutomorphismsR3.graph F K hquad n*
        StandardGeneralUnitaryAutomorphismsR3.coefficientAutomorphism F K hquad n tau) ∧
      a.val.2=StandardSpecialUnitaryAutomorphismsR3.conjugation F K hquad n t*
        (StandardSpecialUnitaryAutomorphismsR3.graph F K hquad n*
          StandardSpecialUnitaryAutomorphismsR3.coefficientAutomorphism F K hquad n tau) ∧
      SourceUnitaryActionOuterR7.projection F K hquad n a.val.2=
        SourceUnitaryActionOuterR7.projection F K hquad n
          (StandardSpecialUnitaryAutomorphismsR3.conjugation F K hquad n g*
            (StandardSpecialUnitaryAutomorphismsR3.graph F K hquad n*
              StandardSpecialUnitaryAutomorphismsR3.coefficientAutomorphism F K hquad n tau)) := by
  obtain ⟨sigma,hs,c,hc⟩ := SourceGraphFieldConstituentWeightsR6.Unitary.weight
    h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi g tau hfix
  let a := (SourceUnitaryRationalInverseFieldR6.action F L (commonLevel n) n alpha hn hLang K hquad e sigma c hc,
    SourceUnitaryRationalInverseFieldR6.specialAction F L (commonLevel n) n alpha hn hLang K hquad e sigma c hc)
  have ha : a∈SourceUnitaryCorrectedWordsR7.words F L (commonLevel n) n alpha hn hLang K hquad e :=
    Subgroup.subset_closure (Or.inr ⟨sigma,c,hc,rfl⟩)
  refine ⟨⟨a,ha⟩,SourceUnitaryPreferredActionsR7.inverseInner F L (commonLevel n) n alpha hn hLang K hquad e sigma c hc,
    SourceUnitaryPreferredActionsR7.inverse_recognition F L (commonLevel n) n alpha hn hLang K hquad e sigma c hc tau hs,
    SourceUnitaryPreferredActionsR7.inverse_special_recognition F L (commonLevel n) n alpha hn hLang K hquad e sigma c hc tau hs,?_⟩
  change SourceUnitaryActionOuterR7.projection F K hquad n
    (SourceUnitaryRationalInverseFieldR6.specialAction F L (commonLevel n) n alpha hn hLang K hquad e sigma c hc)=_
  rw [SourceUnitaryActionOuterR7.inverse_projection F L (commonLevel n) n alpha hn hLang K hquad e sigma c hc tau hs]
  simp only [map_mul,SourceUnitaryActionOuterR7.conjugation_projection,one_mul]

end Feit.SourceUnitaryPublishedActionRepresentativesR7
