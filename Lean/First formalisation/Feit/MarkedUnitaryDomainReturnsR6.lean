import Feit.MarkedUnitaryCanonicalDomainReturnsR6
import Feit.MarkedUnitaryRankDomainR6
import Feit.FiniteFieldAutomorphismExtensionR6

/-! The original canonical GU character at the actual block total rank and
the original paired Levi character have the SAME coefficient-domain return
with the SAME determinant line. The field automorphism is extended along
the original e; no extension, covariance or return hypothesis is supplied. -/

noncomputable section
set_option quotPrecheck false
namespace Feit.MarkedUnitaryDomainReturnsR6
open FiniteTorusDualLabelsR3 FiniteTorusDualOrbitsR3 FiniteTorusCharacterFourierR3
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3 ActualSourceScalarLabelsR5
open MarkedScalarLabelsR6 MarkedUnitaryLeviCharactersR6 MarkedUnitaryLeviLinesR6
open GreenAllRankCharactersR6 GreenAllRankActionsR6 CenteredStandardUnitaryGroupR3
open MarkedUnitaryPacketReturnsR6 MarkedUnitaryStandardProjectionR6

private theorem pullback_injective {A B : Type} [Group A] [Group B] (e : A ≃* B) :
    Function.Injective (VirtualFiberProduct.pullbackIrr e) := by
  intro rho tau he
  apply Irr.ext
  intro b
  obtain ⟨a,rfl⟩ := e.surjective b
  simpa only [VirtualFiberProduct.pullbackIrr_apply] using
    congrArg (fun chi : Irr A => chi a) he

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGL : FullGreenCharacterFormulaInputR4.LinearCharacterFormulaInput h hb hJordan)
  (hGU : FullGreenCharacterFormulaInputR4.UnitaryCharacterFormulaInput h hb hJordan)
  (hsepGL : FullGreenFormulaClassificationInputR5.LinearFormulaInjectivityInput h hb hJordan)
  (hsepGU : FullGreenFormulaClassificationInputR5.UnitaryFormulaInjectivityInput h hb hJordan)
  (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K=2) (e : K →ₐ[F] L)
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (n : ℕ) (Lambda mu : YoungDiagram) (lam : UnitaryScalarLabels F L n)
  (hdom : YoungDiagramRemovableDominoR6.RemovableDomino Lambda mu)

local notation "l" => outsideRank L (inverseFrobenius F L) (commonLevel n) n Lambda lam
local notation "v" => middleRank L (inverseFrobenius F L) (commonLevel n) n Lambda mu lam
local notation "balance" => Eq.symm (rank_balance L (inverseFrobenius F L) (commonLevel n) n Lambda mu lam hdom)
local notation "chiN" => unitaryFull h hb hJordan hGU F K L hquad e n (unitaryLabelsEquiv F L p psi n lam)
local notation "chiL" => leviCharacter h hb hJordan hGL hGU F K L hquad e p psi n Lambda mu lam hdom

def standardCharacter : Irr (standardGU F K hquad (2*l+v)) :=
  VirtualFiberProduct.pullbackIrr (rankEquiv F K hquad balance) chiN

theorem standard_twist (ell : Characters (inverseFrobenius F L) 1 ℂ) :
    VirtualFiberProduct.pullbackIrr (rankEquiv F K hquad balance)
      ((chiN).twist (DeterminantTorusCharactersR5.unitaryLine F K L hquad e n ell)) =
    (standardCharacter h hb hJordan hGU F K L hquad e p psi n Lambda mu lam hdom).twist
      (DeterminantTorusCharactersR5.unitaryLine F K L hquad e (2*l+v) ell) := by
  apply Irr.ext
  intro g
  simp only [VirtualFiberProduct.pullbackIrr_apply,Irr.twist_apply,standardCharacter]
  change (ell (DeterminantScalarTorusR5.unitaryUnitsEquiv F L K hquad e
      (StandardUnitaryDeterminantQuotientR3.determinantHom F K hquad n (rankEquiv F K hquad balance g))) : ℂ) * _ =
    (ell (DeterminantScalarTorusR5.unitaryUnitsEquiv F L K hquad e
      (StandardUnitaryDeterminantQuotientR3.determinantHom F K hquad (2*l+v) g)) : ℂ) * _
  rw [rankEquiv_det]

include hsepGL hsepGU in
theorem coefficients_twist_iff (tau : K ≃+* K) (ell : Characters (inverseFrobenius F L) 1 ℂ) :
    Irr.automorphism (StandardGeneralUnitaryAutomorphismsR3.coefficientAutomorphism F K hquad (2*l+v) tau)
      (standardCharacter h hb hJordan hGU F K L hquad e p psi n Lambda mu lam hdom) =
      (standardCharacter h hb hJordan hGU F K L hquad e p psi n Lambda mu lam hdom).twist
        (DeterminantTorusCharactersR5.unitaryLine F K L hquad e (2*l+v) ell) ↔
    Irr.automorphism (coefficientLevi F K hquad l v tau) chiL =
      (chiL).twist (leviLine F K L hquad e l v ell) := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  obtain ⟨sigma,hs⟩ := FiniteFieldAutomorphismExtensionR6.exists_extension K L e.toRingHom tau
  change Irr.automorphism _ (VirtualFiberProduct.pullbackIrr (rankEquiv F K hquad balance) chiN) = _ ↔ _
  rw [MarkedUnitaryRankDomainR6.pullback_coefficients,← standard_twist,
    (pullback_injective (rankEquiv F K hquad balance)).eq_iff]
  exact MarkedUnitaryCanonicalDomainReturnsR6.coefficients_twist_iff h hb hJordan hGL hGU hsepGL hsepGU
    F K L hquad e p psi n Lambda mu lam hdom tau sigma hs ell

end Feit.MarkedUnitaryDomainReturnsR6
