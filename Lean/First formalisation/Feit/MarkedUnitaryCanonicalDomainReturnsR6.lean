import Feit.MarkedUnitaryLeviActionFactorsR6
import Feit.MarkedUnitaryOutsideReturnsR6
import Feit.MarkedUnitaryLeviCharactersR6
import Feit.MarkedScalarFixedRankDomainR6
import Feit.MarkedUnitaryLeviDomainR6
import Feit.MarkedUnitaryOutsideDomainR6
import Feit.SourceUnitaryCommonLevelDomainR6
import Feit.SourceUnitaryCommonLevelReturnsR6

/-! The same original canonical GU and paired Levi have equivalent
returns under the same literal coefficient-domain action and determinant
line. Outside GL(K) uses its actual quadratic norm; middle rank zero is
retained. No character return or covariance is assumed. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.MarkedUnitaryCanonicalDomainReturnsR6
open FiniteTorusDualLabelsR3 FiniteTorusDualOrbitsR3 FiniteTorusCharacterFourierR3
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ActualSourceScalarLabelsR5 SourceScalarDualOrbitsR5 MarkedScalarLabelsR6
open MarkedUnitaryLeviFactorsR6 MarkedUnitaryLeviCharactersR6
open MarkedUnitaryLeviLinesR6 MarkedUnitaryLeviActionFactorsR6
open GreenAllRankCharactersR6 GreenAllRankActionsR6 GreenAllRankDomainR6 SourceUnitaryCommonLevelReturnsR6
open MarkedUnitaryStandardProjectionR6 MatrixPrimaryDomainR6
open FullGreenUnitaryDomainR6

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

local instance finiteLevi (a b : ℕ) : Finite (unitaryLevi F K hquad a b) := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

local instance finiteStandard (r : ℕ) : Finite (CenteredStandardUnitaryGroupR3.standardGU F K hquad r) := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

include hsepGL hsepGU

theorem levi_coefficients_scalar_iff (tau : K ≃+* K) (sigma : L ≃+* L)
    (hs : ∀x,sigma (e x)=e (tau x)) (c : fixedTorus (inverseFrobenius F L) 1) :
    Irr.automorphism (coefficientLevi F K hquad l v tau)
      (leviCharacter h hb hJordan hGL hGU F K L hquad e p psi n Lambda mu lam hdom) =
      (leviCharacter h hb hJordan hGL hGU F K L hquad e p psi n Lambda mu lam hdom).twist
        (leviLine F K L hquad e l v (unitaryPairing F L p psi 1 Nat.one_pos c)) ↔
    SourceScalarDomainLabelsR6.scalarLabelDomain (inverseFrobenius F L) (Units.mapEquiv sigma.toMulEquiv)
      (units_commute_inverseFrobenius F L sigma) (commonLevel n) n lam =
        unitaryScalarAction F L p psi n c lam := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  letI : Algebra K L := QuadraticScalarFrobeniusR6.embeddingAlgebra F K L e
  letI : IsScalarTower F K L := IsScalarTower.of_algHom e
  letI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.tower_top (K:=F) K
  change Irr.automorphism (coefficientLevi F K hquad l v tau)
    (canonical F K L hquad e l v h hb hJordan hGL hGU _ _) =
    (canonical F K L hquad e l v h hb hJordan hGL hGU _ _).twist _ ↔ _
  rw [← MarkedUnitaryLeviDomainR6.canonical_coefficients F K hquad l v L e h hb hJordan hGL hGU tau sigma hs hs,
    ← canonical_twist,canonical_eq_iff F K L hquad e l v h hb hJordan hGL hGU hsepGL hsepGU,
    MarkedUnitaryOutsideDomainR6.outside_domain_iff F K L hquad e p psi n Lambda mu lam hdom]
  change (_ ∧ FiniteDualGreenDomainR6.unitaryLabels F L (Units.mapEquiv sigma.toMulEquiv)
      (units_commute_inverseFrobenius F L sigma) v
      (ownLevel F L p psi n v (middleRank_le L _ _ _ Lambda mu lam hdom) (middleLabels L _ _ _ Lambda mu lam)) =
    FiniteTorusDeterminantLabelsR5.unitaryLabels F L v (unitaryPairing F L p psi 1 Nat.one_pos c)
      (ownLevel F L p psi n v (middleRank_le L _ _ _ Lambda mu lam hdom) (middleLabels L _ _ _ Lambda mu lam))) ↔ _
  rw [SourceUnitaryCommonLevelDomainR6.ownLevel_domain_return_iff]
  exact (MarkedScalarFixedRankDomainR6.domain_eq_scalar_iff L (inverseFrobenius F L)
    (Units.mapEquiv sigma.toMulEquiv) (units_commute_inverseFrobenius F L sigma)
    (commonLevel n) n Lambda mu lam F p psi (-(Nat.card F:ℤ)) (unitary_power F L)
    (unitary_cast_zero F L) (commonLevel_pos n) c).symm

theorem coefficients_twist_iff (tau : K ≃+* K) (sigma : L ≃+* L)
    (hs : ∀x,sigma (e x)=e (tau x)) (ell : Characters (inverseFrobenius F L) 1 ℂ) :
    Irr.automorphism (StandardGeneralUnitaryAutomorphismsR3.coefficientAutomorphism F K hquad n tau)
      (unitaryFull h hb hJordan hGU F K L hquad e n (unitaryLabelsEquiv F L p psi n lam)) =
      (unitaryFull h hb hJordan hGU F K L hquad e n (unitaryLabelsEquiv F L p psi n lam)).twist
        (DeterminantTorusCharactersR5.unitaryLine F K L hquad e n ell) ↔
    Irr.automorphism (coefficientLevi F K hquad l v tau)
      (leviCharacter h hb hJordan hGL hGU F K L hquad e p psi n Lambda mu lam hdom) =
      (leviCharacter h hb hJordan hGL hGU F K L hquad e p psi n Lambda mu lam hdom).twist
        (leviLine F K L hquad e l v ell) := by
  obtain ⟨c,rfl⟩ := (unitaryPairing F L p psi 1 Nat.one_pos).surjective ell
  rw [← unitaryFull_coefficients h hb hJordan hGU F K L hquad e n tau sigma hs,
    ← unitaryFull_twist,(unitaryFull_injective h hb hJordan hGU F K L hquad e hsepGU n).eq_iff,
    levi_coefficients_scalar_iff h hb hJordan hGL hGU hsepGL hsepGU F K L hquad e p psi n Lambda mu lam hdom tau sigma hs]
  change FiniteTorusDomainLabelsR6.labelsEquiv _ _ _ _ _ _ = _ ↔ _
  have hD : unitaryLabelsEquiv F L p psi n
      (SourceScalarDomainLabelsR6.scalarLabelDomain (inverseFrobenius F L) (Units.mapEquiv sigma.toMulEquiv)
        (units_commute_inverseFrobenius F L sigma) (commonLevel n) n lam) =
      FiniteTorusDomainLabelsR6.labelsEquiv (inverseFrobenius F L) (Units.mapEquiv sigma.toMulEquiv)
        (units_commute_inverseFrobenius F L sigma) (commonLevel n) n (unitaryLabelsEquiv F L p psi n lam) :=
    SourceScalarDomainLabelsR6.labelsEquiv_domain (inverseFrobenius F L) (Units.mapEquiv sigma.toMulEquiv)
      (units_commute_inverseFrobenius F L sigma) (commonLevel n) F p psi (-(Nat.card F:ℤ))
      (unitary_power F L) (unitary_cast_zero F L) (commonLevel_pos n) n lam
  rw [← hD,← unitaryLabelsEquiv_scalar]
  exact (unitaryLabelsEquiv F L p psi n).injective.eq_iff

end Feit.MarkedUnitaryCanonicalDomainReturnsR6
