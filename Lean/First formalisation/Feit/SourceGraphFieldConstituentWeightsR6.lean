import Feit.SourceGraphFieldCharacterReturnR6
import Feit.SourceLinearCharacterIdentificationR6
import Feit.SourceUnitaryConstituentWeightsR6
import Feit.StandardLinearAutomorphismsR3

/-! A combined graph-field word fixing the ORIGINAL SL/SU constituent
implies original inverse-affine partition and weight invariance. Neither
factor is assumed to fix that constituent. Actual conjugation, determinant
restriction, same-psi covariance and source transpose are all retained. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceGraphFieldConstituentWeightsR6
open Matrix ActualSourceScalarLabelsR5 FiniteTorusCharacterFourierR3 FiniteTorusDualLabelsR3
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3 SourcePacketCriterionR6
open ScalarLabelPointExtensionR6 ScalarLabelWeightedSupportR6
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open CenteredUnitaryScalarCentralizerR3 StandardUnitaryDeterminantQuotientR3

private theorem twist_of_conjugate_fixed
    {G H A : Type} [Group G] [Group H] [Group A] [Finite G] [Finite H] [IsCyclic A]
    (delta : G →* A) (j : H →* G) (hj : Function.Injective j)
    (hker : delta.ker=j.range) (hsurj : Function.Surjective delta)
    (rho : Irr G) (chi : Irr H) (hchi : Irr.LiesAbove j chi rho)
    (g : G) (b0 : MulAut H) (hb0 : ∀x,j (b0 x)=g*j x*g⁻¹)
    (b : MulAut H) (E : MulAut G) (hE : ∀x,E (j x)=j (b x))
    (hfix : Irr.automorphism (b0*b) chi=chi) :
    ∃ ell : A →* ℂˣ, Irr.automorphism E rho=rho.twist (ell.comp delta) := by
  have hs : ∀x,(MulAut.conj g*E) (j x)=j ((b0*b) x) := by
    intro x
    change g*E (j x)*g⁻¹=j (b0 (b x))
    rw [hE,hb0]
  obtain ⟨ell,he,_⟩ := OrdinaryLiftFixedConstituentR6.lift_fixed_constituent
    delta j hj hker hsurj rho chi hchi (b0*b) (MulAut.conj g*E) hs hfix
  have hi (theta : Irr G) : Irr.automorphism (MulAut.conj g) theta=theta := by
    apply Irr.ext
    intro x
    rw [Irr.automorphism_apply]
    change theta (g⁻¹*x*g)=theta x
    simpa only [inv_inv] using theta.apply_conj x g⁻¹
  rw [Irr.automorphism_mul,hi] at he
  exact ⟨ell,he⟩

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})

namespace Linear
open NormalizedLinearSourceCharacterInterfaceR6
variable (hGL : FullGreenCharacterFormulaInputR4.LinearCharacterFormulaInput h hb hJordan)
  (hsep : FullGreenFormulaClassificationInputR5.LinearFormulaInjectivityInput h hb hJordan)
  (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (U : LinearSourceMap F L p psi (actualLinearTorusCoordinates F L))
  (hE2 : LinearPublishedEvaluation F L p psi h hb hJordan (actualLinearTorusCoordinates F L) U)
  (n : ℕ) (hn : 0<n) (alpha : LinearScalarLabels F L n)
  (rho : Irr (Matrix (Fin n) (Fin n) F)ˣ) (hrho : rho=U.character n hn alpha)
  (chi : Irr (SpecialLinearGroup (Fin n) F)) (hchi : Irr.LiesAbove SpecialLinearGroup.toGL chi rho)

local notation "alphaW" => ScalarLabelTransposeR6.transpose L (scalarFrobenius F L) (commonLevel n) n alpha

include hE2 hrho hchi hsep hGL in
theorem points (g : (Matrix (Fin n) (Fin n) F)ˣ) (tau : F ≃+* F)
    (hfix : Irr.automorphism (LinearMatrixConjugationR3.specialLinear g*
      (StandardLinearAutomorphismsR3.graph F (Fin n)*LinearCoefficientAutomorphismsR3.specialLinear tau))
      chi=chi) :
    ∃ sigma : L ≃+* L, (∀x,sigma (algebraMap F L x)=algebraMap F L (tau x)) ∧
      ∃ z : fixedTorus (scalarFrobenius F L) 1, ∀x,
        pointLabel L (scalarFrobenius F L) (commonLevel n) n alpha
          (z.val*(Units.mapEquiv sigma.toMulEquiv x)⁻¹)=
        pointLabel L (scalarFrobenius F L) (commonLevel n) n alpha x := by
  let : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have hs : ∀x : SpecialLinearGroup (Fin n) F,
      (MatrixGraphFrobeniusR3.inverseTranspose*MatrixGraphFrobeniusR3.coefficients tau :
        MulAut (Matrix (Fin n) (Fin n) F)ˣ)
      (SpecialLinearGroup.toGL x)=SpecialLinearGroup.toGL
        ((StandardLinearAutomorphismsR3.graph F (Fin n)*LinearCoefficientAutomorphismsR3.specialLinear tau :
          MulAut (SpecialLinearGroup (Fin n) F)) x) := by
    intro x
    change MatrixGraphFrobeniusR3.inverseTranspose (MatrixGraphFrobeniusR3.coefficients tau
      (SpecialLinearGroup.toGL x))=SpecialLinearGroup.toGL
        (StandardLinearAutomorphismsR3.graph F (Fin n) (LinearCoefficientAutomorphismsR3.specialLinear tau x))
    rw [StandardLinearAutomorphismsR3.toGL_graph]
    apply congrArg MatrixGraphFrobeniusR3.inverseTranspose
    apply Units.ext
    rfl
  obtain ⟨ell,he⟩ := twist_of_conjugate_fixed GeneralLinearGroup.det SpecialLinearGroup.toGL
    SpecialLinearGroup.toGL_injective (GeneralLinearDeterminantQuotientR3.determinant_ker F (Fin n))
    GeneralLinearGroup.det_surjective rho chi hchi g (LinearMatrixConjugationR3.specialLinear g)
    (LinearMatrixConjugationR3.toGL_specialLinear g)
    (StandardLinearAutomorphismsR3.graph F (Fin n)*LinearCoefficientAutomorphismsR3.specialLinear tau)
    (MatrixGraphFrobeniusR3.inverseTranspose*MatrixGraphFrobeniusR3.coefficients tau) hs hfix
  have hcan := SourceLinearCharacterIdentificationR6.original_eq_canonical
    h hb hJordan hGL F L p psi U hE2 n hn alpha rho hrho
  rw [GreenAllRankCharactersR6.linearFull_pos h hb hJordan hGL F L n hn] at hcan
  rw [hcan] at he
  obtain ⟨sigma,hsigma⟩ := FiniteFieldAutomorphismExtensionR6.exists_extension F L (algebraMap F L) tau
  obtain ⟨z,hz⟩ := SourceGraphFieldCharacterReturnR6.linear_points
    h hb hJordan hGL hsep F L p psi n hn alphaW tau sigma hsigma ell he
  refine ⟨sigma,hsigma,z,?_⟩
  intro x
  have hp := congrArg YoungDiagram.transpose (hz x)
  simpa only [ScalarLabelTransposeR6.pointLabel_transpose,YoungDiagram.transpose_transpose] using hp

include hE2 hrho hchi hsep hGL in
theorem weight (g : (Matrix (Fin n) (Fin n) F)ˣ) (tau : F ≃+* F)
    (hfix : Irr.automorphism (LinearMatrixConjugationR3.specialLinear g*
      (StandardLinearAutomorphismsR3.graph F (Fin n)*LinearCoefficientAutomorphismsR3.specialLinear tau))
      chi=chi) :
    ∃ sigma : L ≃+* L, (∀x,sigma (algebraMap F L x)=algebraMap F L (tau x)) ∧
      ∃ z : fixedTorus (scalarFrobenius F L) 1, ∀x,
        ScalarLabelWeightedSupportR6.weight L (scalarFrobenius F L) (commonLevel n) n alpha
          (z.val*(Units.mapEquiv sigma.toMulEquiv x)⁻¹)=
        ScalarLabelWeightedSupportR6.weight L (scalarFrobenius F L) (commonLevel n) n alpha x := by
  obtain ⟨sigma,hs,z,hz⟩ := points h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi g tau hfix
  exact ⟨sigma,hs,z,fun x => congrArg YoungDiagram.card (hz x)⟩
end Linear

namespace Unitary
open NormalizedUnitarySourceCharacterInterfaceR6
local instance specialFinite (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K=2) (n : ℕ) : Finite (standardSU F K hquad n) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

variable (hGU : FullGreenCharacterFormulaInputR4.UnitaryCharacterFormulaInput h hb hJordan)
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

local notation "alphaW" => ScalarLabelTransposeR6.transpose L (inverseFrobenius F L) (commonLevel n) n alpha

include hE2 hrho hchi hsep hGU in
theorem points (g : standardGU F K hquad n) (tau : K ≃+* K)
    (hfix : Irr.automorphism (StandardSpecialUnitaryAutomorphismsR3.conjugation F K hquad n g*
      (StandardSpecialUnitaryAutomorphismsR3.graph F K hquad n*
        StandardSpecialUnitaryAutomorphismsR3.coefficientAutomorphism F K hquad n tau)) chi=chi) :
    ∃ sigma : L ≃+* L, (∀x,sigma (e x)=e (tau x)) ∧
      ∃ z : fixedTorus (inverseFrobenius F L) 1, ∀x,
        pointLabel L (inverseFrobenius F L) (commonLevel n) n alpha
          (z.val*(Units.mapEquiv sigma.toMulEquiv x)⁻¹)=
        pointLabel L (inverseFrobenius F L) (commonLevel n) n alpha x := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  obtain ⟨ell,he⟩ := twist_of_conjugate_fixed
    (determinantHom F K hquad n) (toGU F K hquad n)
    (UnitaryDeterminantRestrictionR4.toGU_injective F K hquad n)
    (determinantHom_ker F K hquad n) (determinantHom_surjective F K hquad n hn)
    rho chi hchi g (StandardSpecialUnitaryAutomorphismsR3.conjugation F K hquad n g)
    (fun _ => Subtype.ext rfl)
    (StandardSpecialUnitaryAutomorphismsR3.graph F K hquad n*
      StandardSpecialUnitaryAutomorphismsR3.coefficientAutomorphism F K hquad n tau)
    (StandardGeneralUnitaryAutomorphismsR3.graph F K hquad n*
      StandardGeneralUnitaryAutomorphismsR3.coefficientAutomorphism F K hquad n tau)
    (fun _ => Subtype.ext rfl) hfix
  have hcan : rho=unitaryRho h hb hJordan hGU F K L hquad e n hn p psi alphaW := by
    rw [hrho]
    unfold unitaryRho
    rw [SourceScalarTransposeDualityR6.unitary_dual_transpose]
    exact character_eq_canonical F K L hquad e p psi h hb hJordan hGU
      (actualUnitaryTorusCoordinates F K L hquad e hGrove) U hE2 n hn alpha
  rw [hcan] at he
  obtain ⟨sigma,hsigma⟩ := FiniteFieldAutomorphismExtensionR6.exists_extension K L e.toRingHom tau
  obtain ⟨z,hz⟩ := SourceGraphFieldCharacterReturnR6.unitary_points
    h hb hJordan hGU hsep F K L hquad e p psi n hn alphaW tau sigma hsigma ell he
  refine ⟨sigma,hsigma,z,?_⟩
  intro x
  have hp := congrArg YoungDiagram.transpose (hz x)
  simpa only [ScalarLabelTransposeR6.pointLabel_transpose,YoungDiagram.transpose_transpose] using hp

include hE2 hrho hchi hsep hGU in
theorem weight (g : standardGU F K hquad n) (tau : K ≃+* K)
    (hfix : Irr.automorphism (StandardSpecialUnitaryAutomorphismsR3.conjugation F K hquad n g*
      (StandardSpecialUnitaryAutomorphismsR3.graph F K hquad n*
        StandardSpecialUnitaryAutomorphismsR3.coefficientAutomorphism F K hquad n tau)) chi=chi) :
    ∃ sigma : L ≃+* L, (∀x,sigma (e x)=e (tau x)) ∧
      ∃ z : fixedTorus (inverseFrobenius F L) 1, ∀x,
        ScalarLabelWeightedSupportR6.weight L (inverseFrobenius F L) (commonLevel n) n alpha
          (z.val*(Units.mapEquiv sigma.toMulEquiv x)⁻¹)=
        ScalarLabelWeightedSupportR6.weight L (inverseFrobenius F L) (commonLevel n) n alpha x := by
  obtain ⟨sigma,hs,z,hz⟩ := points h hb hJordan hGU hsep F K L hquad e hGrove
    p psi U hE2 n hn alpha rho hrho chi hchi g tau hfix
  exact ⟨sigma,hs,z,fun x => congrArg YoungDiagram.card (hz x)⟩
end Unitary

end Feit.SourceGraphFieldConstituentWeightsR6
