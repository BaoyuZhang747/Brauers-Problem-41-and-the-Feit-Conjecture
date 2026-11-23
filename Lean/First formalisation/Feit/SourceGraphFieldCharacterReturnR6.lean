import Feit.SourceLinearCharacterWeightReturnR6
import Feit.SourceUnitaryCharacterWeightReturnR6

/-! The actual COMBINED graph-field return, with no separate graph or
field return hypothesis. Two genuine domain pullbacks give the inverse
affine correction. The correction remains in the actual degree-one torus. -/

noncomputable section
namespace Feit.SourceGraphFieldCharacterReturnR6
open ActualSourceScalarLabelsR5 SourcePacketCriterionR6 SourceFullGreenDomainR6
open FiniteTorusCharacterFourierR3 FiniteTorusDualLabelsR3 FiniteMatrixPrimaryOrbitsR3
open FiniteUnitaryEigenKernelProfilesR3 SourceScalarDualOrbitsR5 SourceScalarDomainLabelsR6
open ScalarLabelPointExtensionR6 ScalarLabelWeightedSupportR6
open CenteredUnitaryScalarCentralizerR3 StandardUnitaryDeterminantQuotientR3

section Generic
variable (L : Type*) [Field L] (phi a b : MulAut Lˣ)
  (ha : Commute phi a) (hb : Commute phi b) (d n : ℕ) [Finite (fixedTorus phi d)]
  (F : Type*) [Field F] [Finite F] [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (Q : ℤ) (hphi : ∀x,phi x=x^Q) (hQ : (Q:L)=0) (hd : 0<d)

theorem double_corrected_points (lam : ScalarLabels L phi d n) (c : fixedTorus phi 1)
    (hr : scalarLabelDomain phi a ha d n (scalarLabelDomain phi b hb d n lam)=
      SourceScalarLabelActionR5.scalarLabelAction F L p psi phi Q hphi hQ d hd n c lam)
    (x : Lˣ) :
    pointLabel L phi d n lam (b (a c.val)*b (a x))=pointLabel L phi d n lam x := by
  rw [← map_mul,← map_mul]
  rw [← SourceScalarDomainWeightReturnR6.pointLabel_domain_apply L phi b hb d n,
    ← SourceScalarDomainWeightReturnR6.pointLabel_domain_apply L phi a ha d n,hr]
  exact SourceScalarClosurePointsR6.pointLabel_scalar F L p psi phi Q hphi hQ d hd n c lam x
end Generic

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})

section Linear
variable (hGL : FullGreenCharacterFormulaInputR4.LinearCharacterFormulaInput h hb hJordan)
  (hsep : FullGreenFormulaClassificationInputR5.LinearFormulaInjectivityInput h hb hJordan)
  (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p) (n : ℕ) (hn : 0<n)

include hsep in
theorem linear_points (lam : LinearScalarLabels F L n) (tau : F ≃+* F) (sigma : L ≃+* L)
    (hs : ∀x,sigma (algebraMap F L x)=algebraMap F L (tau x)) (ell : Fˣ →* ℂˣ)
    (hr : Irr.automorphism
      (MatrixGraphFrobeniusR3.inverseTranspose*MatrixGraphFrobeniusR3.coefficients tau)
      (linearRho h hb hJordan hGL F L n hn p psi lam)=
      (linearRho h hb hJordan hGL F L n hn p psi lam).twist
        (ell.comp Matrix.GeneralLinearGroup.det)) :
    ∃ z : fixedTorus (scalarFrobenius F L) 1, ∀x,
      pointLabel L (scalarFrobenius F L) (commonLevel n) n lam
        (z.val*(Units.mapEquiv sigma.toMulEquiv x)⁻¹)=
      pointLabel L (scalarFrobenius F L) (commonLevel n) n lam x := by
  rw [Irr.automorphism_mul,
    ← linearRho_coefficients F L p psi h hb hJordan hGL n hn tau sigma hs,
    ← linearRho_graph F L p psi h hb hJordan hGL n hn] at hr
  obtain ⟨c,hc⟩ := SourceLinearCharacterWeightReturnR6.scalar_of_twist
    h hb hJordan hGL hsep F L p psi n hn lam _ ell hr
  refine ⟨(FiniteTorusDomainActionR6.torusEquiv (scalarFrobenius F L)
    (Units.mapEquiv sigma.toMulEquiv) (MatrixPrimaryDomainR6.units_commute_frobenius F L sigma) 1 c)⁻¹,?_⟩
  intro x
  have hp := double_corrected_points L (scalarFrobenius F L) (MulEquiv.inv Lˣ)
    (Units.mapEquiv sigma.toMulEquiv) (MatrixPrimaryDomainR6.inverse_commute_frobenius F L)
    (MatrixPrimaryDomainR6.units_commute_frobenius F L sigma) (commonLevel n) n
    F p psi (Nat.card F : ℤ) (linear_power F L) (linear_cast_zero F L) (commonLevel_pos n) lam c hc x
  change pointLabel L (scalarFrobenius F L) (commonLevel n) n lam
    (Units.mapEquiv sigma.toMulEquiv (c.val⁻¹)*Units.mapEquiv sigma.toMulEquiv (x⁻¹))=_ at hp
  simpa only [map_inv,Subgroup.coe_inv,FiniteTorusDomainActionR6.torusEquiv_val] using hp
end Linear

section Unitary
variable (hGU : FullGreenCharacterFormulaInputR4.UnitaryCharacterFormulaInput h hb hJordan)
  (hsep : FullGreenFormulaClassificationInputR5.UnitaryFormulaInjectivityInput h hb hJordan)
  (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K=2) (e : K →ₐ[F] L)
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p) (n : ℕ) (hn : 0<n)

include hsep in
theorem unitary_points (lam : UnitaryScalarLabels F L n) (tau : K ≃+* K) (sigma : L ≃+* L)
    (hs : ∀x,sigma (e x)=e (tau x)) (ell : normOneUnits F K hquad →* ℂˣ)
    (hr : Irr.automorphism
      (StandardGeneralUnitaryAutomorphismsR3.graph F K hquad n*
        StandardGeneralUnitaryAutomorphismsR3.coefficientAutomorphism F K hquad n tau)
      (unitaryRho h hb hJordan hGU F K L hquad e n hn p psi lam)=
      (unitaryRho h hb hJordan hGU F K L hquad e n hn p psi lam).twist
        (ell.comp (determinantHom F K hquad n))) :
    ∃ z : fixedTorus (inverseFrobenius F L) 1, ∀x,
      pointLabel L (inverseFrobenius F L) (commonLevel n) n lam
        (z.val*(Units.mapEquiv sigma.toMulEquiv x)⁻¹)=
      pointLabel L (inverseFrobenius F L) (commonLevel n) n lam x := by
  rw [Irr.automorphism_mul,
    ← unitaryRho_coefficients F L p psi h hb hJordan K hquad e hGU n hn tau sigma hs,
    ← unitaryRho_graph F L p psi h hb hJordan K hquad e hGU n hn] at hr
  obtain ⟨c,hc⟩ := SourceUnitaryCharacterWeightReturnR6.scalar_of_twist
    h hb hJordan hGU hsep F K L hquad e p psi n hn lam _ ell hr
  refine ⟨(FiniteTorusDomainActionR6.torusEquiv (inverseFrobenius F L)
    (Units.mapEquiv sigma.toMulEquiv) (FullGreenUnitaryDomainR6.units_commute_inverseFrobenius F L sigma) 1 c)⁻¹,?_⟩
  intro x
  have hp := double_corrected_points L (inverseFrobenius F L) (MulEquiv.inv Lˣ)
    (Units.mapEquiv sigma.toMulEquiv) (FullGreenUnitaryDomainR6.inverse_commute_inverseFrobenius F L)
    (FullGreenUnitaryDomainR6.units_commute_inverseFrobenius F L sigma) (commonLevel n) n
    F p psi (-(Nat.card F : ℤ)) (unitary_power F L) (unitary_cast_zero F L) (commonLevel_pos n) lam c hc x
  change pointLabel L (inverseFrobenius F L) (commonLevel n) n lam
    (Units.mapEquiv sigma.toMulEquiv (c.val⁻¹)*Units.mapEquiv sigma.toMulEquiv (x⁻¹))=_ at hp
  simpa only [map_inv,Subgroup.coe_inv,FiniteTorusDomainActionR6.torusEquiv_val] using hp
end Unitary

end Feit.SourceGraphFieldCharacterReturnR6
