import Feit.SourceLinearCommonLevelReturnsR6
import Feit.FiniteTorusCommonLevelDomainR6
import Feit.SourceScalarDomainLabelsR6
import Feit.FiniteDualGreenDomainR6

/-! Actual domain action commutes with own-rank norm descent of the original
same-psi scalar labels, including rank zero. -/

noncomputable section
namespace Feit.SourceLinearCommonLevelDomainR6
open FiniteTorusDualLabelsR3 FiniteTorusCharacterFourierR3
open FiniteMatrixPrimaryOrbitsR3 ActualSourceScalarLabelsR5 SourceScalarDualOrbitsR5
open SourceLinearCommonLevelReturnsR6 SourceScalarDomainLabelsR6

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (n t : ℕ) (ht : t ≤ n) (a : MulAut Lˣ)
  (hc : Commute (scalarFrobenius F L) a)

theorem commonLevel_domain (lab : LinearLabels F L t) :
    FiniteTorusCommonLevelLabelsR3.linearLabelsEquiv F L t (commonLevel n)
      (commonLevel_pos n) (Nat.factorial_dvd_factorial ht)
      (FiniteDualGreenDomainR6.linearLabels F L a hc t lab) =
    FiniteTorusDomainLabelsR6.labelsEquiv (scalarFrobenius F L) a hc (commonLevel n) t
      (FiniteTorusCommonLevelLabelsR3.linearLabelsEquiv F L t (commonLevel n)
        (commonLevel_pos n) (Nat.factorial_dvd_factorial ht) lab) :=
  FiniteTorusCommonLevelDomainR6.labels_domain L (scalarFrobenius F L) a hc (Nat.card F : ℤ)
    (linear_power F L) (FiniteDualOrbitPowersR3.linear_power_conditions F)
    (commonLevel t) (commonLevel n) t (commonLevel_pos t) (commonLevel_pos n)
    (Nat.factorial_dvd_factorial ht) (fun _ hd hdt => Nat.dvd_factorial hd hdt) lab

variable (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)

theorem ownLevel_domain (lam : ScalarLabels L (scalarFrobenius F L) (commonLevel n) t) :
    ownLevel F L p psi n t ht
      (scalarLabelDomain (scalarFrobenius F L) a hc (commonLevel n) t lam) =
    FiniteDualGreenDomainR6.linearLabels F L a hc t (ownLevel F L p psi n t ht lam) := by
  apply (FiniteTorusCommonLevelLabelsR3.linearLabelsEquiv F L t (commonLevel n)
    (commonLevel_pos n) (Nat.factorial_dvd_factorial ht)).injective
  rw [ownLevel_at,commonLevel_domain F L n t ht,ownLevel_at,labelsEquiv_domain]

theorem ownLevel_domain_return_iff (c : fixedTorus (scalarFrobenius F L) 1)
    (lam : ScalarLabels L (scalarFrobenius F L) (commonLevel n) t) :
    FiniteDualGreenDomainR6.linearLabels F L a hc t (ownLevel F L p psi n t ht lam) =
      FiniteTorusDeterminantLabelsR5.linearLabels F L t
        (linearPairing F L p psi 1 Nat.one_pos c) (ownLevel F L p psi n t ht lam) ↔
    scalarLabelDomain (scalarFrobenius F L) a hc (commonLevel n) t lam =
      SourceScalarLabelActionR5.scalarLabelAction F L p psi (scalarFrobenius F L) (Nat.card F : ℤ)
        (linear_power F L) (linear_cast_zero F L) (commonLevel n) (commonLevel_pos n) t c lam := by
  rw [← (FiniteTorusCommonLevelLabelsR3.linearLabelsEquiv F L t (commonLevel n)
    (commonLevel_pos n) (Nat.factorial_dvd_factorial ht)).injective.eq_iff]
  rw [commonLevel_domain F L n t ht,commonLevel_twist F L n t ht,ownLevel_at]
  rw [← labelsEquiv_domain]
  change _ = FiniteTorusDeterminantLabelsR5.labelsEquiv _ _ _ _
    (SourceScalarDeterminantBridgeR5.dualCharacter F L p psi (scalarFrobenius F L) (Nat.card F : ℤ)
      (linear_power F L) (linear_cast_zero F L) 1 Nat.one_pos c) _ ↔ _
  rw [← SourceScalarLabelActionR5.labelsEquiv_scalar]
  exact (labelsEquiv F L p psi (scalarFrobenius F L) (Nat.card F : ℤ)
    (linear_power F L) (linear_cast_zero F L) (commonLevel n) (commonLevel_pos n) t).injective.eq_iff

end Feit.SourceLinearCommonLevelDomainR6
