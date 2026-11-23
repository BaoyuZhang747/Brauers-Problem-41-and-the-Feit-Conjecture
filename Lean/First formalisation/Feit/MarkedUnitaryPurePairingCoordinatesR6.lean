import Feit.MarkedUnitaryPureSourceCoordinatesR6

/-! Exact determinant-twist pairing and selftwist transport from the same
original canonical GU character to its marked standard block coordinates.
The lower character is the original marked Levi inflation. No HC coefficient
or multiplicity premise is used in these coordinate identities. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace Feit.MarkedUnitaryPurePairingCoordinatesR6
open CenteredStandardUnitaryGroupR3 CenteredUnitaryScalarCentralizerR3
open StandardUnitaryDeterminantQuotientR3 MarkedUnitaryParabolicSupplementR6
open MarkedUnitaryRetainedLiftR6 MarkedUnitaryLeviCharactersR6
open MarkedUnitaryDomainReturnsR6 MarkedUnitaryPureSourceCoordinatesR6
open FiniteTorusDualLabelsR3 FiniteUnitaryEigenKernelProfilesR3
open ActualSourceScalarLabelsR5 MarkedScalarLabelsR6

private theorem pullback_injective {G H : Type} [Group G] [Group H] (E : G ≃* H) :
    Function.Injective (VirtualFiberProduct.pullbackIrr E) := by
  intro rho tau he
  apply Irr.ext
  intro g
  obtain ⟨x,rfl⟩ := E.surjective g
  simpa only [VirtualFiberProduct.pullbackIrr_apply] using congrArg (fun chi => chi x) he

variable (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K=2) (e : K →ₐ[F] L)
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGL : FullGreenCharacterFormulaInputR4.LinearCharacterFormulaInput h hb hJordan)
  (hGU : FullGreenCharacterFormulaInputR4.UnitaryCharacterFormulaInput h hb hJordan)
  (a : ℕ) (Lambda mu : YoungDiagram) (lam : UnitaryScalarLabels F L (2*a))
  (hdom : YoungDiagramRemovableDominoR6.RemovableDomino Lambda mu)

local instance finiteAmbient (n : ℕ) : Finite (standardGU F K hquad n) := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

local notation "l" => outsideRank L (inverseFrobenius F L) (commonLevel (2*a)) (2*a) Lambda lam
local notation "v" => middleRank L (inverseFrobenius F L) (commonLevel (2*a)) (2*a) Lambda mu lam
local notation "balance" => Eq.symm (rank_balance L (inverseFrobenius F L) (commonLevel (2*a)) (2*a) Lambda mu lam hdom)
local notation "E" => MarkedUnitaryPacketReturnsR6.rankEquiv F K hquad balance
local notation "rho" => standardCharacter h hb hJordan hGU F K L hquad e p psi (2*a) Lambda mu lam hdom
local notation "chi" => GreenAllRankCharactersR6.unitaryFull h hb hJordan hGU F K L hquad e (2*a) (unitaryLabelsEquiv F L p psi (2*a) lam)
local notation "Psi" => leviCharacter h hb hJordan hGL hGU F K L hquad e p psi (2*a) Lambda mu lam hdom

theorem pullback_twist (ell : normOneUnits F K hquad →* ℂˣ) :
    VirtualFiberProduct.pullbackIrr E ((chi).twist (ell.comp (determinantHom F K hquad (2*a)))) =
      (rho).twist (ell.comp (determinantHom F K hquad (2*l+v))) := by
  apply Irr.ext
  intro g
  simp only [VirtualFiberProduct.pullbackIrr_apply,Irr.twist_apply,MonoidHom.comp_apply,
    standardCharacter,MarkedUnitaryPacketReturnsR6.rankEquiv_det]

theorem selftwist_iff (ell : normOneUnits F K hquad →* ℂˣ) :
    (rho).twist (ell.comp (determinantHom F K hquad (2*l+v)))=rho ↔
      (chi).twist (ell.comp (determinantHom F K hquad (2*a)))=chi := by
  rw [← pullback_twist F K L hquad e p psi h hb hJordan hGU a Lambda mu lam hdom ell]
  exact (pullback_injective E).eq_iff

variable (hzero : middleRank L (inverseFrobenius F L) (commonLevel (2*a)) (2*a) Lambda mu lam=0)

theorem pairing_transport (ell : normOneUnits F K hquad →* ℂˣ) :
    characterInnerProduct
      ((rho).twist (ell.comp (determinantHom F K hquad (2*l+v))) : _ → ℂ)
      (inducedCharacterFunction (standardParabolic F K hquad l v)
        (fun u => Psi (standardProjection F K hquad l v u))) =
    characterInnerProduct
      ((chi).twist (ell.comp (determinantHom F K hquad (2*a))) : _ → ℂ)
      (inducedCharacterFunction (standardParabolic F K hquad a 0)
        (UnitaryPureHCStatementR6.inflated F K L hquad e h hb hJordan hGL a
          (MarkedUnitaryPureFoldR6.outsideLabel F K L hquad e p psi a Lambda mu lam hdom hzero))) := by
  have hfun : ((rho).twist (ell.comp (determinantHom F K hquad (2*l+v))) : _ → ℂ) =
      fun g => (chi).twist (ell.comp (determinantHom F K hquad (2*a))) (E g) := by
    rw [← pullback_twist F K L hquad e p psi h hb hJordan hGU a Lambda mu lam hdom ell]
    exact funext (VirtualFiberProduct.pullbackIrr_apply E _)
  have hind := funext (induced_original F K hquad L e p psi h hb hJordan hGL hGU
    a Lambda mu lam hdom hzero)
  rw [hfun,hind]
  exact VirtualFiberProduct.pairing_comp_equiv E _ _

end Feit.MarkedUnitaryPurePairingCoordinatesR6
