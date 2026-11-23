import Feit.MarkedLinearCanonicalReturnsR6
import Feit.MarkedScalarFixedRankDomainR6
import Feit.SourceLinearCommonLevelDomainR6

/-! Exact original marked labels reconstruct actual domain-versus-determinant
returns on the canonical Levi. Both one and two successive domain actions
are retained literally, without a character covariance premise. -/

noncomputable section
namespace Feit.MarkedLinearCanonicalDomainReturnsR6
open FiniteTorusDualLabelsR3 FiniteTorusCharacterFourierR3
open FiniteMatrixPrimaryOrbitsR3 ActualSourceScalarLabelsR5 SourceScalarDualOrbitsR5
open MarkedScalarLabelsR6 MarkedLinearLeviCharactersR6 MarkedLinearLeviActionFactorsR6
open SourceLinearCommonLevelReturnsR6 SourceLinearCommonLevelDomainR6 SourceScalarDomainLabelsR6

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGL : FullGreenCharacterFormulaInputR4.LinearCharacterFormulaInput h hb hJordan)
  (hsep : FullGreenFormulaClassificationInputR5.LinearFormulaInjectivityInput h hb hJordan)
  (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (n : ℕ) (Lambda mu : YoungDiagram) (lam : LinearScalarLabels F L n)
  (hdom : YoungDiagramRemovableDominoR6.RemovableDomino Lambda mu)

local notation "l" => outsideRank L (scalarFrobenius F L) (commonLevel n) n Lambda lam
local notation "v" => middleRank L (scalarFrobenius F L) (commonLevel n) n Lambda mu lam
local notation "o" => MarkedLowerDualLabelsR6.Linear.outside F L p psi n Lambda mu lam hdom
local notation "m" => MarkedLowerDualLabelsR6.Linear.middle F L p psi n Lambda mu lam hdom

include hsep in
theorem levi_domain_scalar_iff (a : MulAut Lˣ) (hc : Commute (scalarFrobenius F L) a)
    (c : fixedTorus (scalarFrobenius F L) 1) :
    canonical F L l v h hb hJordan hGL
      (FiniteDualGreenDomainR6.linearLabels F L a hc l o)
      (FiniteDualGreenDomainR6.linearLabels F L a hc v m) =
      (leviCharacter h hb hJordan hGL F L p psi n Lambda mu lam hdom).twist
        (leviLine F L l v (linearPairing F L p psi 1 Nat.one_pos c)) ↔
    scalarLabelDomain (scalarFrobenius F L) a hc (commonLevel n) n lam =
      linearScalarAction F L p psi n c lam := by
  change canonical F L l v h hb hJordan hGL _ _ =
    (canonical F L l v h hb hJordan hGL o m).twist _ ↔ _
  rw [← canonical_twist,canonical_eq_iff F L l v h hb hJordan hGL hsep]
  change (FiniteDualGreenDomainR6.linearLabels F L a hc l
      (ownLevel F L p psi n l (outsideRank_le L _ _ _ Lambda mu lam hdom) (outsideLabels L _ _ _ Lambda lam)) =
      FiniteTorusDeterminantLabelsR5.linearLabels F L l _
        (ownLevel F L p psi n l (outsideRank_le L _ _ _ Lambda mu lam hdom) (outsideLabels L _ _ _ Lambda lam)) ∧
    FiniteDualGreenDomainR6.linearLabels F L a hc v
      (ownLevel F L p psi n v (middleRank_le L _ _ _ Lambda mu lam hdom) (middleLabels L _ _ _ Lambda mu lam)) =
      FiniteTorusDeterminantLabelsR5.linearLabels F L v _
        (ownLevel F L p psi n v (middleRank_le L _ _ _ Lambda mu lam hdom) (middleLabels L _ _ _ Lambda mu lam))) ↔ _
  rw [ownLevel_domain_return_iff,ownLevel_domain_return_iff]
  exact (MarkedScalarFixedRankDomainR6.domain_eq_scalar_iff L (scalarFrobenius F L) a hc
    (commonLevel n) n Lambda mu lam F p psi (Nat.card F : ℤ) (linear_power F L)
    (linear_cast_zero F L) (commonLevel_pos n) c).symm

private theorem nested_ownLevel_return_iff (t : ℕ) (ht : t≤n)
    (a b : MulAut Lˣ) (ha : Commute (scalarFrobenius F L) a)
    (hb' : Commute (scalarFrobenius F L) b) (c : fixedTorus (scalarFrobenius F L) 1)
    (lab : ScalarLabels L (scalarFrobenius F L) (commonLevel n) t) :
    FiniteDualGreenDomainR6.linearLabels F L a ha t
      (FiniteDualGreenDomainR6.linearLabels F L b hb' t (ownLevel F L p psi n t ht lab)) =
      FiniteTorusDeterminantLabelsR5.linearLabels F L t (linearPairing F L p psi 1 Nat.one_pos c)
        (ownLevel F L p psi n t ht lab) ↔
    scalarLabelDomain (scalarFrobenius F L) a ha (commonLevel n) t
      (scalarLabelDomain (scalarFrobenius F L) b hb' (commonLevel n) t lab) =
      SourceScalarLabelActionR5.scalarLabelAction F L p psi (scalarFrobenius F L) (Nat.card F : ℤ)
        (linear_power F L) (linear_cast_zero F L) (commonLevel n) (commonLevel_pos n) t c lab := by
  rw [← (FiniteTorusCommonLevelLabelsR3.linearLabelsEquiv F L t (commonLevel n)
    (commonLevel_pos n) (Nat.factorial_dvd_factorial ht)).injective.eq_iff]
  rw [commonLevel_domain F L n t ht,commonLevel_domain F L n t ht,
    commonLevel_twist F L n t ht,ownLevel_at]
  rw [← labelsEquiv_domain,← labelsEquiv_domain]
  change _ = FiniteTorusDeterminantLabelsR5.labelsEquiv _ _ _ _
    (SourceScalarDeterminantBridgeR5.dualCharacter F L p psi (scalarFrobenius F L) (Nat.card F : ℤ)
      (linear_power F L) (linear_cast_zero F L) 1 Nat.one_pos c) _ ↔ _
  rw [← SourceScalarLabelActionR5.labelsEquiv_scalar]
  exact (labelsEquiv F L p psi (scalarFrobenius F L) (Nat.card F : ℤ)
    (linear_power F L) (linear_cast_zero F L) (commonLevel n) (commonLevel_pos n) t).injective.eq_iff

include hsep in
theorem levi_domain_domain_scalar_iff (a b : MulAut Lˣ)
    (ha : Commute (scalarFrobenius F L) a) (hb' : Commute (scalarFrobenius F L) b)
    (c : fixedTorus (scalarFrobenius F L) 1) :
    canonical F L l v h hb hJordan hGL
      (FiniteDualGreenDomainR6.linearLabels F L a ha l (FiniteDualGreenDomainR6.linearLabels F L b hb' l o))
      (FiniteDualGreenDomainR6.linearLabels F L a ha v (FiniteDualGreenDomainR6.linearLabels F L b hb' v m)) =
      (leviCharacter h hb hJordan hGL F L p psi n Lambda mu lam hdom).twist
        (leviLine F L l v (linearPairing F L p psi 1 Nat.one_pos c)) ↔
    scalarLabelDomain (scalarFrobenius F L) a ha (commonLevel n) n
      (scalarLabelDomain (scalarFrobenius F L) b hb' (commonLevel n) n lam) =
      linearScalarAction F L p psi n c lam := by
  change canonical F L l v h hb hJordan hGL _ _ =
    (canonical F L l v h hb hJordan hGL o m).twist _ ↔ _
  rw [← canonical_twist,canonical_eq_iff F L l v h hb hJordan hGL hsep]
  change (FiniteDualGreenDomainR6.linearLabels F L a ha l (FiniteDualGreenDomainR6.linearLabels F L b hb' l
      (ownLevel F L p psi n l (outsideRank_le L _ _ _ Lambda mu lam hdom) (outsideLabels L _ _ _ Lambda lam))) =
      FiniteTorusDeterminantLabelsR5.linearLabels F L l _
        (ownLevel F L p psi n l (outsideRank_le L _ _ _ Lambda mu lam hdom) (outsideLabels L _ _ _ Lambda lam)) ∧
    FiniteDualGreenDomainR6.linearLabels F L a ha v (FiniteDualGreenDomainR6.linearLabels F L b hb' v
      (ownLevel F L p psi n v (middleRank_le L _ _ _ Lambda mu lam hdom) (middleLabels L _ _ _ Lambda mu lam))) =
      FiniteTorusDeterminantLabelsR5.linearLabels F L v _
        (ownLevel F L p psi n v (middleRank_le L _ _ _ Lambda mu lam hdom) (middleLabels L _ _ _ Lambda mu lam))) ↔ _
  rw [nested_ownLevel_return_iff,nested_ownLevel_return_iff]
  exact (MarkedScalarFixedRankDomainR6.domain_domain_eq_scalar_iff L (scalarFrobenius F L) a ha
    (commonLevel n) n Lambda mu lam F p psi (Nat.card F : ℤ) (linear_power F L)
    (linear_cast_zero F L) (commonLevel_pos n) b hb' c).symm

end Feit.MarkedLinearCanonicalDomainReturnsR6
