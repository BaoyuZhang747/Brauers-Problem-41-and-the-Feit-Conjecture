import Feit.SourceUnitaryCharacterWeightReturnR6
import Feit.NormalizedUnitarySourceCharacterInterfaceR6
import Feit.SourceScalarTransposeDualityR6
import Feit.OrdinaryLiftFixedConstituentR6
import Feit.StandardSpecialUnitaryAutomorphismsR3

/-! A fixed ORIGINAL SU constituent under a genuine field/graph action,
allowing actual GU conjugation, forces a corrected action preserving the
full original source partition function and hence its multiplicities.
The same e and psi are retained. Clifford theory supplies the determinant
return; no ambient fixedness, free covariance or weight premise is used.
The registered universal GU U/E2 and Grove inputs remain explicit. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUnitaryConstituentWeightsR6
open FiniteTorusCharacterFourierR3
open ActualSourceScalarLabelsR5 FiniteTorusDualLabelsR3 FiniteUnitaryEigenKernelProfilesR3
open NormalizedUnitarySourceCharacterInterfaceR6 SourcePacketCriterionR6
open ScalarLabelPointExtensionR6 ScalarLabelWeightedSupportR6
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open CenteredUnitaryScalarCentralizerR3 StandardUnitaryDeterminantQuotientR3

local instance specialFinite (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K=2) (n : ℕ) : Finite (standardSU F K hquad n) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

private theorem twist_of_fixed_conjugate
    (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K=2) (n : ℕ) (hn : 0<n)
    (rho : Irr (standardGU F K hquad n)) (chi : Irr (standardSU F K hquad n))
    (hchi : Irr.LiesAbove (toGU F K hquad n) chi rho)
    (g : standardGU F K hquad n) (b : MulAut (standardSU F K hquad n))
    (E : MulAut (standardGU F K hquad n))
    (hE : ∀x,E (toGU F K hquad n x)=toGU F K hquad n (b x))
    (hfix : Irr.automorphism (StandardSpecialUnitaryAutomorphismsR3.conjugation F K hquad n g*b) chi=chi) :
    ∃ ell : normOneUnits F K hquad →* ℂˣ,
      Irr.automorphism E rho=rho.twist (ell.comp (determinantHom F K hquad n)) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  have hs : ∀x,(MulAut.conj g*E) (toGU F K hquad n x)=
      toGU F K hquad n ((StandardSpecialUnitaryAutomorphismsR3.conjugation F K hquad n g*b) x) := by
    intro x
    change g*E (toGU F K hquad n x)*g⁻¹=
      toGU F K hquad n (StandardSpecialUnitaryAutomorphismsR3.conjugation F K hquad n g (b x))
    rw [hE]
    apply Subtype.ext
    rfl
  obtain ⟨ell,he,_⟩ := OrdinaryLiftFixedConstituentR6.lift_fixed_constituent
    (determinantHom F K hquad n) (toGU F K hquad n)
    (UnitaryDeterminantRestrictionR4.toGU_injective F K hquad n)
    (determinantHom_ker F K hquad n) (determinantHom_surjective F K hquad n hn)
    rho chi hchi (StandardSpecialUnitaryAutomorphismsR3.conjugation F K hquad n g*b)
    (MulAut.conj g*E) hs hfix
  have hi (theta : Irr (standardGU F K hquad n)) : Irr.automorphism (MulAut.conj g) theta=theta := by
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

local notation "alphaW" => ScalarLabelTransposeR6.transpose L (inverseFrobenius F L) (commonLevel n) n alpha

include hE2 hrho in
private theorem canonical_original : rho=unitaryRho h hb hJordan hGU F K L hquad e n hn p psi alphaW := by
  rw [hrho]
  unfold unitaryRho
  rw [SourceScalarTransposeDualityR6.unitary_dual_transpose]
  exact character_eq_canonical F K L hquad e p psi h hb hJordan hGU
    (actualUnitaryTorusCoordinates F K L hquad e hGrove) U hE2 n hn alpha

include hE2 hrho hchi hsep hGU in
theorem coefficients_points (g : standardGU F K hquad n) (tau : K ≃+* K)
    (hfix : Irr.automorphism
      (StandardSpecialUnitaryAutomorphismsR3.conjugation F K hquad n g*
        StandardSpecialUnitaryAutomorphismsR3.coefficientAutomorphism F K hquad n tau) chi=chi) :
    ∃ sigma : L ≃+* L, (∀x,sigma (e x)=e (tau x)) ∧
      ∃ c : fixedTorus (inverseFrobenius F L) 1, ∀x,pointLabel L (inverseFrobenius F L) (commonLevel n) n alpha
        (c.val*Units.mapEquiv sigma.toMulEquiv x)=
        pointLabel L (inverseFrobenius F L) (commonLevel n) n alpha x := by
  obtain ⟨ell,he⟩ := twist_of_fixed_conjugate F K hquad n hn rho chi hchi g
    (StandardSpecialUnitaryAutomorphismsR3.coefficientAutomorphism F K hquad n tau)
    (StandardGeneralUnitaryAutomorphismsR3.coefficientAutomorphism F K hquad n tau)
    (fun _ => Subtype.ext rfl) hfix
  rw [canonical_original h hb hJordan hGU F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho] at he
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  obtain ⟨sigma,hs⟩ := FiniteFieldAutomorphismExtensionR6.exists_extension K L e.toRingHom tau
  obtain ⟨c,hc⟩ := SourceUnitaryCharacterWeightReturnR6.coefficients_points
    h hb hJordan hGU hsep F K L hquad e p psi n hn alphaW tau sigma hs ell he
  refine ⟨sigma,hs,c,?_⟩
  intro x
  have hp := congrArg YoungDiagram.transpose (hc x)
  simpa only [ScalarLabelTransposeR6.pointLabel_transpose,YoungDiagram.transpose_transpose] using hp

include hE2 hrho hchi hsep hGU in
theorem coefficients_weight (g : standardGU F K hquad n) (tau : K ≃+* K)
    (hfix : Irr.automorphism
      (StandardSpecialUnitaryAutomorphismsR3.conjugation F K hquad n g*
        StandardSpecialUnitaryAutomorphismsR3.coefficientAutomorphism F K hquad n tau) chi=chi) :
    ∃ sigma : L ≃+* L, (∀x,sigma (e x)=e (tau x)) ∧
      ∃ c : fixedTorus (inverseFrobenius F L) 1, ∀x,weight L (inverseFrobenius F L) (commonLevel n) n alpha
        (c.val*Units.mapEquiv sigma.toMulEquiv x)=
        weight L (inverseFrobenius F L) (commonLevel n) n alpha x := by
  obtain ⟨sigma,hs,c,hc⟩ := coefficients_points h hb hJordan hGU hsep F K L hquad e hGrove
    p psi U hE2 n hn alpha rho hrho chi hchi g tau hfix
  exact ⟨sigma,hs,c,fun x => congrArg YoungDiagram.card (hc x)⟩

include hE2 hrho hchi hsep hGU in
theorem graph_points (g : standardGU F K hquad n)
    (hfix : Irr.automorphism
      (StandardSpecialUnitaryAutomorphismsR3.conjugation F K hquad n g*
        StandardSpecialUnitaryAutomorphismsR3.graph F K hquad n) chi=chi) :
    ∃ z : fixedTorus (inverseFrobenius F L) 1, ∀x,pointLabel L (inverseFrobenius F L) (commonLevel n) n alpha (z.val*x⁻¹)=
      pointLabel L (inverseFrobenius F L) (commonLevel n) n alpha x := by
  obtain ⟨ell,he⟩ := twist_of_fixed_conjugate F K hquad n hn rho chi hchi g
    (StandardSpecialUnitaryAutomorphismsR3.graph F K hquad n)
    (StandardGeneralUnitaryAutomorphismsR3.graph F K hquad n) (fun _ => Subtype.ext rfl) hfix
  rw [canonical_original h hb hJordan hGU F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho] at he
  obtain ⟨z,hz⟩ := SourceUnitaryCharacterWeightReturnR6.graph_points
    h hb hJordan hGU hsep F K L hquad e p psi n hn alphaW ell he
  refine ⟨z,?_⟩
  intro x
  have hp := congrArg YoungDiagram.transpose (hz x)
  simpa only [ScalarLabelTransposeR6.pointLabel_transpose,YoungDiagram.transpose_transpose] using hp

include hE2 hrho hchi hsep hGU in
theorem graph_weight (g : standardGU F K hquad n)
    (hfix : Irr.automorphism
      (StandardSpecialUnitaryAutomorphismsR3.conjugation F K hquad n g*
        StandardSpecialUnitaryAutomorphismsR3.graph F K hquad n) chi=chi) :
    ∃ z : fixedTorus (inverseFrobenius F L) 1, ∀x,weight L (inverseFrobenius F L) (commonLevel n) n alpha (z.val*x⁻¹)=
      weight L (inverseFrobenius F L) (commonLevel n) n alpha x := by
  obtain ⟨z,hz⟩ := graph_points h hb hJordan hGU hsep F K L hquad e hGrove
    p psi U hE2 n hn alpha rho hrho chi hchi g hfix
  exact ⟨z,fun x => congrArg YoungDiagram.card (hz x)⟩

end Feit.SourceUnitaryConstituentWeightsR6
