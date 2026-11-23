import Feit.SourceLinearCharacterWeightReturnR6
import Feit.SourceScalarDomainWeightReturnR6

/-! Actual coefficient-field and graph returns of the original canonical
GL character imply multiplicity invariance of its same-psi scalar support.
The actual degree-one correction is retained rather than forgotten;
label injectivity and all action comparisons are existing proved theorems. -/

noncomputable section
namespace Feit.SourceLinearDegreeOneReturnR7
open ActualSourceScalarLabelsR5 SourcePacketCriterionR6
open FiniteTorusCharacterFourierR3 FiniteTorusDualLabelsR3 FiniteMatrixPrimaryOrbitsR3
open FullGreenCharacterInjectivityR5 FullGreenCharacterDeterminantR5
open FullGreenFormulaCharactersR4 DeterminantTorusCharactersR5 SourceFullGreenDomainR6
open SourceScalarDomainLabelsR6 ScalarLabelPointExtensionR6 ScalarLabelWeightedSupportR6

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGL : FullGreenCharacterFormulaInputR4.LinearCharacterFormulaInput h hb hJordan)
  (hsep : FullGreenFormulaClassificationInputR5.LinearFormulaInjectivityInput h hb hJordan)
  (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (n : ℕ) (hn : 0<n)

include hsep in
theorem coefficients_points (lam : LinearScalarLabels F L n)
    (tau : F ≃+* F) (sigma : L ≃+* L)
    (hs : ∀x,sigma (algebraMap F L x)=algebraMap F L (tau x))
    (ell : Fˣ →* ℂˣ)
    (hr : Irr.automorphism (MatrixGraphFrobeniusR3.coefficients tau)
      (linearRho h hb hJordan hGL F L n hn p psi lam)=
      (linearRho h hb hJordan hGL F L n hn p psi lam).twist
        (ell.comp Matrix.GeneralLinearGroup.det)) :
    ∃ c : fixedTorus (scalarFrobenius F L) 1, ∀x,pointLabel L (scalarFrobenius F L) (commonLevel n) n lam
      (c.val*Units.mapEquiv sigma.toMulEquiv x)=
      pointLabel L (scalarFrobenius F L) (commonLevel n) n lam x := by
  rw [← linearRho_coefficients F L p psi h hb hJordan hGL n hn tau sigma hs] at hr
  obtain ⟨c,hc⟩ := SourceLinearCharacterWeightReturnR6.scalar_of_twist h hb hJordan hGL hsep F L p psi n hn lam _ ell hr
  refine ⟨FiniteTorusDomainActionR6.torusEquiv (scalarFrobenius F L)
    (Units.mapEquiv sigma.toMulEquiv) (MatrixPrimaryDomainR6.units_commute_frobenius F L sigma) 1 c,?_⟩
  exact SourceScalarDomainWeightReturnR6.corrected_points L (scalarFrobenius F L)
    (Units.mapEquiv sigma.toMulEquiv) (MatrixPrimaryDomainR6.units_commute_frobenius F L sigma)
    (commonLevel n) n F p psi (Nat.card F : ℤ) (linear_power F L) (linear_cast_zero F L)
    (commonLevel_pos n) lam c hc

include hsep in
theorem coefficients_weight (lam : LinearScalarLabels F L n)
    (tau : F ≃+* F) (sigma : L ≃+* L)
    (hs : ∀x,sigma (algebraMap F L x)=algebraMap F L (tau x))
    (ell : Fˣ →* ℂˣ)
    (hr : Irr.automorphism (MatrixGraphFrobeniusR3.coefficients tau)
      (linearRho h hb hJordan hGL F L n hn p psi lam)=
      (linearRho h hb hJordan hGL F L n hn p psi lam).twist
        (ell.comp Matrix.GeneralLinearGroup.det)) :
    ∃ c : fixedTorus (scalarFrobenius F L) 1, ∀x,weight L (scalarFrobenius F L) (commonLevel n) n lam
      (c.val*Units.mapEquiv sigma.toMulEquiv x)=
      weight L (scalarFrobenius F L) (commonLevel n) n lam x := by
  obtain ⟨c,hc⟩ := coefficients_points h hb hJordan hGL hsep F L p psi n hn lam tau sigma hs ell hr
  exact ⟨c,fun x => congrArg YoungDiagram.card (hc x)⟩

include hsep in
theorem graph_points (lam : LinearScalarLabels F L n) (ell : Fˣ →* ℂˣ)
    (hr : Irr.automorphism MatrixGraphFrobeniusR3.inverseTranspose
      (linearRho h hb hJordan hGL F L n hn p psi lam)=
      (linearRho h hb hJordan hGL F L n hn p psi lam).twist
        (ell.comp Matrix.GeneralLinearGroup.det)) :
    ∃ z : fixedTorus (scalarFrobenius F L) 1, ∀x,pointLabel L (scalarFrobenius F L) (commonLevel n) n lam (z.val*x⁻¹)=
      pointLabel L (scalarFrobenius F L) (commonLevel n) n lam x := by
  rw [← linearRho_graph F L p psi h hb hJordan hGL n hn] at hr
  obtain ⟨c,hc⟩ := SourceLinearCharacterWeightReturnR6.scalar_of_twist h hb hJordan hGL hsep F L p psi n hn lam _ ell hr
  refine ⟨c⁻¹,?_⟩
  exact SourceScalarDomainWeightReturnR6.corrected_points L (scalarFrobenius F L)
    (MulEquiv.inv Lˣ) (MatrixPrimaryDomainR6.inverse_commute_frobenius F L)
    (commonLevel n) n F p psi (Nat.card F : ℤ) (linear_power F L) (linear_cast_zero F L)
    (commonLevel_pos n) lam c hc

include hsep in
theorem graph_weight (lam : LinearScalarLabels F L n) (ell : Fˣ →* ℂˣ)
    (hr : Irr.automorphism MatrixGraphFrobeniusR3.inverseTranspose
      (linearRho h hb hJordan hGL F L n hn p psi lam)=
      (linearRho h hb hJordan hGL F L n hn p psi lam).twist
        (ell.comp Matrix.GeneralLinearGroup.det)) :
    ∃ z : fixedTorus (scalarFrobenius F L) 1, ∀x,weight L (scalarFrobenius F L) (commonLevel n) n lam (z.val*x⁻¹)=
      weight L (scalarFrobenius F L) (commonLevel n) n lam x := by
  obtain ⟨c,hc⟩ := graph_points h hb hJordan hGL hsep F L p psi n hn lam ell hr
  exact ⟨c,fun x => congrArg YoungDiagram.card (hc x)⟩

end Feit.SourceLinearDegreeOneReturnR7
