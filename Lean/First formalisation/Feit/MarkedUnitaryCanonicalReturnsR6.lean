import Feit.MarkedUnitaryLeviActionFactorsR6
import Feit.MarkedUnitaryOutsideReturnsR6
import Feit.MarkedUnitaryLeviCharactersR6
import Feit.MarkedScalarFixedRankReturnsR6
import Feit.SourceUnitaryCommonLevelReturnsR6

/-! The actual original canonical GU character and its paired marked Levi
have the same coefficient returns and determinant selftwists. The outside
GL(K) factor uses squared Frobenius and the genuine quadratic norm. The
original psi and embedding e are retained; the middle rank may be zero.
No Harish-Chandra coefficient, selftwist count or return premise is used. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.MarkedUnitaryCanonicalReturnsR6
open FiniteTorusDualLabelsR3 FiniteTorusDualOrbitsR3 FiniteTorusCharacterFourierR3
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ActualSourceScalarLabelsR5 SourceScalarDualOrbitsR5 MarkedScalarLabelsR6
open MarkedUnitaryLeviFactorsR6 MarkedUnitaryLeviCharactersR6
open MarkedUnitaryLeviLinesR6 MarkedUnitaryLeviActionFactorsR6
open GreenAllRankCharactersR6 GreenAllRankActionsR6 SourceUnitaryCommonLevelReturnsR6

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

theorem levi_return_scalar_iff
    (hLevi : BrauerRealisationInput (unitaryLevi F K hquad
      (outsideRank L (inverseFrobenius F L) (commonLevel n) n Lambda lam)
      (middleRank L (inverseFrobenius F L) (commonLevel n) n Lambda mu lam)))
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (c : fixedTorus (inverseFrobenius F L) 1) :
    Irr.galoisConjugate hLevi sigma (leviCharacter h hb hJordan hGL hGU F K L hquad e p psi n Lambda mu lam hdom) =
      (leviCharacter h hb hJordan hGL hGU F K L hquad e p psi n Lambda mu lam hdom).twist
        (leviLine F K L hquad e l v (unitaryPairing F L p psi 1 Nat.one_pos c)) ↔
      SourceScalarCyclotomicLabelsR6.unitaryScalarPower F L p psi n sigma lam =
        unitaryScalarAction F L p psi n c lam := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  letI : Algebra K L := QuadraticScalarFrobeniusR6.embeddingAlgebra F K L e
  letI : IsScalarTower F K L := IsScalarTower.of_algHom e
  letI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.tower_top (K:=F) K
  change Irr.galoisConjugate hLevi sigma (canonical F K L hquad e l v h hb hJordan hGL hGU _ _) =
    (canonical F K L hquad e l v h hb hJordan hGL hGU _ _).twist _ ↔ _
  rw [canonical_return_iff F K L hquad e l v h hb hJordan hGL hGU hsepGL hsepGU,
    MarkedUnitaryOutsideReturnsR6.outside_return_iff F K L hquad e p psi n Lambda mu lam hdom]
  change (_ ∧ FiniteTorusCyclotomicLabelsR6.unitaryLabels F L v sigma
      (ownLevel F L p psi n v (middleRank_le L _ _ _ Lambda mu lam hdom) (middleLabels L _ _ _ Lambda mu lam)) =
    FiniteTorusDeterminantLabelsR5.unitaryLabels F L v (unitaryPairing F L p psi 1 Nat.one_pos c)
      (ownLevel F L p psi n v (middleRank_le L _ _ _ Lambda mu lam hdom) (middleLabels L _ _ _ Lambda mu lam))) ↔ _
  rw [ownLevel_return_iff]
  exact (MarkedScalarFixedRankReturnsR6.power_eq_scalar_iff F L p psi (inverseFrobenius F L)
    (-(Nat.card F:ℤ)) (unitary_power F L) (unitary_cast_zero F L)
    (commonLevel n) (commonLevel_pos n) n Lambda mu lam sigma c).symm

theorem levi_selftwist_scalar_iff (c : fixedTorus (inverseFrobenius F L) 1) :
    (leviCharacter h hb hJordan hGL hGU F K L hquad e p psi n Lambda mu lam hdom).twist
      (leviLine F K L hquad e l v (unitaryPairing F L p psi 1 Nat.one_pos c)) =
      leviCharacter h hb hJordan hGL hGU F K L hquad e p psi n Lambda mu lam hdom ↔
      unitaryScalarAction F L p psi n c lam = lam := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  letI : Algebra K L := QuadraticScalarFrobeniusR6.embeddingAlgebra F K L e
  letI : IsScalarTower F K L := IsScalarTower.of_algHom e
  letI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.tower_top (K:=F) K
  change (canonical F K L hquad e l v h hb hJordan hGL hGU _ _).twist _ =
    canonical F K L hquad e l v h hb hJordan hGL hGU _ _ ↔ _
  rw [canonical_selftwist_iff F K L hquad e l v h hb hJordan hGL hGU hsepGL hsepGU,
    MarkedUnitaryOutsideReturnsR6.outside_selftwist_iff F K L hquad e p psi n Lambda mu lam hdom]
  change (_ ∧ FiniteTorusDeterminantLabelsR5.unitaryLabels F L v (unitaryPairing F L p psi 1 Nat.one_pos c)
      (ownLevel F L p psi n v (middleRank_le L _ _ _ Lambda mu lam hdom) (middleLabels L _ _ _ Lambda mu lam)) =
      ownLevel F L p psi n v (middleRank_le L _ _ _ Lambda mu lam hdom) (middleLabels L _ _ _ Lambda mu lam)) ↔ _
  rw [ownLevel_selftwist_iff]
  exact (MarkedScalarFixedRankReturnsR6.scalar_eq_self_iff F L p psi (inverseFrobenius F L)
    (-(Nat.card F:ℤ)) (unitary_power F L) (unitary_cast_zero F L)
    (commonLevel n) (commonLevel_pos n) n Lambda mu lam c).symm

theorem return_iff
    (hG : BrauerRealisationInput (CenteredStandardUnitaryGroupR3.standardGU F K hquad n))
    (hLevi : BrauerRealisationInput (unitaryLevi F K hquad
      (outsideRank L (inverseFrobenius F L) (commonLevel n) n Lambda lam)
      (middleRank L (inverseFrobenius F L) (commonLevel n) n Lambda mu lam)))
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (ell : Characters (inverseFrobenius F L) 1 ℂ) :
    Irr.galoisConjugate hG sigma
        (unitaryFull h hb hJordan hGU F K L hquad e n (unitaryLabelsEquiv F L p psi n lam)) =
      (unitaryFull h hb hJordan hGU F K L hquad e n (unitaryLabelsEquiv F L p psi n lam)).twist
        (DeterminantTorusCharactersR5.unitaryLine F K L hquad e n ell) ↔
    Irr.galoisConjugate hLevi sigma (leviCharacter h hb hJordan hGL hGU F K L hquad e p psi n Lambda mu lam hdom) =
      (leviCharacter h hb hJordan hGL hGU F K L hquad e p psi n Lambda mu lam hdom).twist
        (leviLine F K L hquad e l v ell) := by
  obtain ⟨c,rfl⟩ := (unitaryPairing F L p psi 1 Nat.one_pos).surjective ell
  rw [unitaryFull_return_iff h hb hJordan hGU F K L hquad e hsepGU,
    levi_return_scalar_iff h hb hJordan hGL hGU hsepGL hsepGU F K L hquad e p psi n Lambda mu lam hdom]
  rw [← SourceScalarCyclotomicLabelsR6.unitaryLabelsEquiv_power,← unitaryLabelsEquiv_scalar]
  exact (unitaryLabelsEquiv F L p psi n).injective.eq_iff

theorem selftwist_iff (ell : Characters (inverseFrobenius F L) 1 ℂ) :
    (unitaryFull h hb hJordan hGU F K L hquad e n (unitaryLabelsEquiv F L p psi n lam)).twist
      (DeterminantTorusCharactersR5.unitaryLine F K L hquad e n ell) =
      unitaryFull h hb hJordan hGU F K L hquad e n (unitaryLabelsEquiv F L p psi n lam) ↔
    (leviCharacter h hb hJordan hGL hGU F K L hquad e p psi n Lambda mu lam hdom).twist
      (leviLine F K L hquad e l v ell) =
      leviCharacter h hb hJordan hGL hGU F K L hquad e p psi n Lambda mu lam hdom := by
  obtain ⟨c,rfl⟩ := (unitaryPairing F L p psi 1 Nat.one_pos).surjective ell
  rw [unitaryFull_twist_eq_self_iff h hb hJordan hGU F K L hquad e hsepGU,
    levi_selftwist_scalar_iff h hb hJordan hGL hGU hsepGL hsepGU F K L hquad e p psi n Lambda mu lam hdom]
  rw [← unitaryLabelsEquiv_scalar]
  exact (unitaryLabelsEquiv F L p psi n).injective.eq_iff

end Feit.MarkedUnitaryCanonicalReturnsR6
