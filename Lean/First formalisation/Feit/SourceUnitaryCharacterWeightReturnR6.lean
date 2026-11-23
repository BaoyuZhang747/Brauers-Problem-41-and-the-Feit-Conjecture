import Feit.SourceFullGreenDomainR6
import Feit.SourceScalarDomainWeightReturnR6

/-! Actual field and graph returns of a standard GU canonical character
give corrected invariance of its full same-psi partition function. The
degree-one norm-one determinant line, label covariance and injectivity
are proved existing interfaces. Cardinality gives the weighted action. -/

noncomputable section
namespace Feit.SourceUnitaryCharacterWeightReturnR6
open ActualSourceScalarLabelsR5 SourcePacketCriterionR6
open FiniteTorusCharacterFourierR3 FiniteTorusDualLabelsR3 FiniteUnitaryEigenKernelProfilesR3
open FullGreenCharacterInjectivityR5 FullGreenCharacterDeterminantR5
open FullGreenFormulaCharactersR4 DeterminantTorusCharactersR5 SourceFullGreenDomainR6
open SourceScalarDomainLabelsR6 ScalarLabelPointExtensionR6 ScalarLabelWeightedSupportR6
open CenteredUnitaryScalarCentralizerR3 StandardUnitaryDeterminantQuotientR3

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGU : FullGreenCharacterFormulaInputR4.UnitaryCharacterFormulaInput h hb hJordan)
  (hsep : FullGreenFormulaClassificationInputR5.UnitaryFormulaInjectivityInput h hb hJordan)
  (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K=2) (e : K →ₐ[F] L)
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (n : ℕ) (hn : 0<n)

include hsep in
theorem scalar_of_twist (lam mu : UnitaryScalarLabels F L n)
    (ell : normOneUnits F K hquad →* ℂˣ)
    (he : unitaryRho h hb hJordan hGU F K L hquad e n hn p psi mu=
      (unitaryRho h hb hJordan hGU F K L hquad e n hn p psi lam).twist
        (ell.comp (determinantHom F K hquad n))) :
    ∃ c : fixedTorus (inverseFrobenius F L) 1, mu=unitaryScalarAction F L p psi n c lam := by
  obtain ⟨eta,rfl⟩ := (unitaryCharactersEquiv F K L hquad e).surjective ell
  obtain ⟨c,rfl⟩ := (unitaryPairing F L p psi 1 Nat.one_pos).surjective eta
  refine ⟨c,(unitaryLabelsEquiv F L p psi n).injective ?_⟩
  apply unitaryCharacter_injective h hb hJordan hGU hsep F K L hquad e n hn
  rw [unitaryLabelsEquiv_scalar,unitaryCharacter_twist]
  exact he

include hsep in
theorem coefficients_points (lam : UnitaryScalarLabels F L n)
    (tau : K ≃+* K) (sigma : L ≃+* L) (hs : ∀x,sigma (e x)=e (tau x))
    (ell : normOneUnits F K hquad →* ℂˣ)
    (hr : Irr.automorphism (StandardGeneralUnitaryAutomorphismsR3.coefficientAutomorphism F K hquad n tau)
      (unitaryRho h hb hJordan hGU F K L hquad e n hn p psi lam)=
      (unitaryRho h hb hJordan hGU F K L hquad e n hn p psi lam).twist
        (ell.comp (determinantHom F K hquad n))) :
    ∃ c : fixedTorus (inverseFrobenius F L) 1, ∀x,pointLabel L (inverseFrobenius F L) (commonLevel n) n lam
      (c.val*Units.mapEquiv sigma.toMulEquiv x)=
      pointLabel L (inverseFrobenius F L) (commonLevel n) n lam x := by
  rw [← unitaryRho_coefficients F L p psi h hb hJordan K hquad e hGU n hn tau sigma hs] at hr
  obtain ⟨c,hc⟩ := scalar_of_twist h hb hJordan hGU hsep F K L hquad e p psi n hn lam _ ell hr
  refine ⟨FiniteTorusDomainActionR6.torusEquiv (inverseFrobenius F L)
    (Units.mapEquiv sigma.toMulEquiv) (FullGreenUnitaryDomainR6.units_commute_inverseFrobenius F L sigma) 1 c,?_⟩
  exact SourceScalarDomainWeightReturnR6.corrected_points L (inverseFrobenius F L)
    (Units.mapEquiv sigma.toMulEquiv) (FullGreenUnitaryDomainR6.units_commute_inverseFrobenius F L sigma)
    (commonLevel n) n F p psi (-(Nat.card F : ℤ)) (unitary_power F L) (unitary_cast_zero F L)
    (commonLevel_pos n) lam c hc

include hsep in
theorem coefficients_weight (lam : UnitaryScalarLabels F L n)
    (tau : K ≃+* K) (sigma : L ≃+* L) (hs : ∀x,sigma (e x)=e (tau x))
    (ell : normOneUnits F K hquad →* ℂˣ)
    (hr : Irr.automorphism (StandardGeneralUnitaryAutomorphismsR3.coefficientAutomorphism F K hquad n tau)
      (unitaryRho h hb hJordan hGU F K L hquad e n hn p psi lam)=
      (unitaryRho h hb hJordan hGU F K L hquad e n hn p psi lam).twist
        (ell.comp (determinantHom F K hquad n))) :
    ∃ c : fixedTorus (inverseFrobenius F L) 1, ∀x,weight L (inverseFrobenius F L) (commonLevel n) n lam
      (c.val*Units.mapEquiv sigma.toMulEquiv x)=
      weight L (inverseFrobenius F L) (commonLevel n) n lam x := by
  obtain ⟨c,hc⟩ := coefficients_points h hb hJordan hGU hsep F K L hquad e p psi n hn
    lam tau sigma hs ell hr
  exact ⟨c,fun x => congrArg YoungDiagram.card (hc x)⟩

include hsep in
theorem graph_points (lam : UnitaryScalarLabels F L n) (ell : normOneUnits F K hquad →* ℂˣ)
    (hr : Irr.automorphism (StandardGeneralUnitaryAutomorphismsR3.graph F K hquad n)
      (unitaryRho h hb hJordan hGU F K L hquad e n hn p psi lam)=
      (unitaryRho h hb hJordan hGU F K L hquad e n hn p psi lam).twist
        (ell.comp (determinantHom F K hquad n))) :
    ∃ z : fixedTorus (inverseFrobenius F L) 1, ∀x,pointLabel L (inverseFrobenius F L) (commonLevel n) n lam (z.val*x⁻¹)=
      pointLabel L (inverseFrobenius F L) (commonLevel n) n lam x := by
  rw [← unitaryRho_graph F L p psi h hb hJordan K hquad e hGU n hn] at hr
  obtain ⟨c,hc⟩ := scalar_of_twist h hb hJordan hGU hsep F K L hquad e p psi n hn lam _ ell hr
  refine ⟨c⁻¹,?_⟩
  exact SourceScalarDomainWeightReturnR6.corrected_points L (inverseFrobenius F L)
    (MulEquiv.inv Lˣ) (FullGreenUnitaryDomainR6.inverse_commute_inverseFrobenius F L)
    (commonLevel n) n F p psi (-(Nat.card F : ℤ)) (unitary_power F L) (unitary_cast_zero F L)
    (commonLevel_pos n) lam c hc

include hsep in
theorem graph_weight (lam : UnitaryScalarLabels F L n) (ell : normOneUnits F K hquad →* ℂˣ)
    (hr : Irr.automorphism (StandardGeneralUnitaryAutomorphismsR3.graph F K hquad n)
      (unitaryRho h hb hJordan hGU F K L hquad e n hn p psi lam)=
      (unitaryRho h hb hJordan hGU F K L hquad e n hn p psi lam).twist
        (ell.comp (determinantHom F K hquad n))) :
    ∃ z : fixedTorus (inverseFrobenius F L) 1, ∀x,weight L (inverseFrobenius F L) (commonLevel n) n lam (z.val*x⁻¹)=
      weight L (inverseFrobenius F L) (commonLevel n) n lam x := by
  obtain ⟨z,hz⟩ := graph_points h hb hJordan hGU hsep F K L hquad e p psi n hn lam ell hr
  exact ⟨z,fun x => congrArg YoungDiagram.card (hz x)⟩

end Feit.SourceUnitaryCharacterWeightReturnR6
