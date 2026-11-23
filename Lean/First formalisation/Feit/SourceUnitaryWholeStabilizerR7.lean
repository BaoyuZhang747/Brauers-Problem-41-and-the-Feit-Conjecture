import Feit.StandardUnitaryStabilizerImageR7
import Feit.SourceUnitaryConstituentWeightsR6

/-! Whole original SU character-stabilizer and actual outer-image constraints.
The actual coefficient extension retains the SAME quadratic embedding e and
source psi. Every element derives a degree-one inverse-Frobenius scalar and
literal full point-label invariance; standard graph-class membership derives
an actual compensated graph fixing the original constituent. No supplied
scalar invariance or separately fixed factor is used. -/

noncomputable section
open scoped Classical
namespace Feit.SourceUnitaryWholeStabilizerR7
open FiniteTorusCharacterFourierR3 ActualSourceScalarLabelsR5 FiniteTorusDualLabelsR3
open FiniteUnitaryEigenKernelProfilesR3 NormalizedUnitarySourceCharacterInterfaceR6
open ScalarLabelPointExtensionR6 CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open StandardSpecialUnitaryAutomorphismsR3 SourceUnitaryActionOuterR7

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
  (hE2 : UnitaryPublishedEvaluation F K L hquad e p psi h hb hJordan
    (actualUnitaryTorusCoordinates F K L hquad e hGrove) U)
  (n : ℕ) (hn : 0<n) (alpha : UnitaryScalarLabels F L n)
  (rho : Irr (standardGU F K hquad n)) (hrho : rho=U.character n hn alpha)
  (chi : Irr (standardSU F K hquad n)) (hchi : Irr.LiesAbove (toGU F K hquad n) chi rho)


variable (hKL : StandardUnitaryQuotientGenerationInputR3.QuotientGenerationInput)
  [Group.IsPerfect (standardSU F K hquad n)]
  [IsSimpleGroup (StandardUnitaryQuotientGenerationInputR3.centralQuotient F K hquad n)]
  (hn3 : 3≤n)

include hE2 hrho hchi hsep hGU hKL hn3 in
theorem automorphism_points (a : SelectorStabilizerGeometryR2.automorphisms chi) :
    ∃g : standardGU F K hquad n,∃tau : K≃+*K,∃sigma : L≃+*L,
      (∀x,sigma (e x)=e (tau x)) ∧ ∃c : fixedTorus (inverseFrobenius F L) 1,
      a.val=conjugation F K hquad n g*coefficientAutomorphism F K hquad n tau ∧
      ∀x,pointLabel L (inverseFrobenius F L) (commonLevel n) n alpha
        (c.val*Units.mapEquiv sigma.toMulEquiv x)=
          pointLabel L (inverseFrobenius F L) (commonLevel n) n alpha x := by
  obtain ⟨g,tau,he⟩ := StandardUnitaryOuterFactorsR7.full_normal_form F K hquad n hKL hn3 a.val
  have hfix : Irr.automorphism (conjugation F K hquad n g*coefficientAutomorphism F K hquad n tau) chi=chi := by
    rw [←he]
    exact a.property
  obtain ⟨sigma,hs,c,hc⟩ := SourceUnitaryConstituentWeightsR6.coefficients_points
    h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi g tau hfix
  exact ⟨g,tau,sigma,hs,c,he,hc⟩

include hE2 hrho hchi hsep hGU hKL hn3 in
theorem image_points (x : StandardUnitaryStabilizerImageR7.image F K hquad n chi) :
    ∃g : standardGU F K hquad n,∃tau : K≃+*K,∃sigma : L≃+*L,
      (∀x,sigma (e x)=e (tau x)) ∧ ∃c : fixedTorus (inverseFrobenius F L) 1,
      Irr.automorphism (conjugation F K hquad n g*coefficientAutomorphism F K hquad n tau) chi=chi ∧
      projection F K hquad n (coefficientAutomorphism F K hquad n tau)=x.val ∧
      ∀x,pointLabel L (inverseFrobenius F L) (commonLevel n) n alpha
        (c.val*Units.mapEquiv sigma.toMulEquiv x)=
          pointLabel L (inverseFrobenius F L) (commonLevel n) n alpha x := by
  obtain ⟨g,tau,hfix,hproj⟩ := StandardUnitaryStabilizerImageR7.image_representative
    F K hquad n hKL hn3 chi x
  obtain ⟨sigma,hs,c,hc⟩ := SourceUnitaryConstituentWeightsR6.coefficients_points
    h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi g tau hfix
  exact ⟨g,tau,sigma,hs,c,hfix,hproj,hc⟩

include hE2 hrho hchi hsep hGU hKL hn3 in
theorem pure_graph_points
    (hgraph : projection F K hquad n (graph F K hquad n)∈StandardUnitaryStabilizerImageR7.image F K hquad n chi) :
    ∃g : standardGU F K hquad n,Irr.automorphism (conjugation F K hquad n g*graph F K hquad n) chi=chi ∧
      ∃z : fixedTorus (inverseFrobenius F L) 1,
        ∀x,pointLabel L (inverseFrobenius F L) (commonLevel n) n alpha (z.val*x⁻¹)=
          pointLabel L (inverseFrobenius F L) (commonLevel n) n alpha x := by
  obtain ⟨g,hg⟩ := (StandardUnitaryStabilizerImageR7.pure_graph_mem_iff F K hquad n hKL hn3 chi).mp hgraph
  obtain ⟨z,hz⟩ := SourceUnitaryConstituentWeightsR6.graph_points h hb hJordan hGU hsep
    F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi g hg
  exact ⟨g,hg,z,hz⟩

end Feit.SourceUnitaryWholeStabilizerR7
