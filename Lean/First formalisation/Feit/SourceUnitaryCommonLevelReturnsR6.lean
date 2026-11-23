import Feit.FiniteTorusCommonLevelActionsR6
import Feit.SourceScalarCyclotomicLabelsR6

/-! Convert an actual same-psi scalar label at the original n! level to its
own rank level and derive its exact coefficient-return and selftwist tests.
The comparison is genuine norm transport, with no supplied return relation. -/

noncomputable section
namespace Feit.SourceUnitaryCommonLevelReturnsR6
open FiniteTorusDualLabelsR3 FiniteTorusDualOrbitsR3 FiniteTorusCharacterFourierR3
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3 ActualSourceScalarLabelsR5 SourceScalarDualOrbitsR5

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (n t : ℕ) (ht : t ≤ n)

def ownLevel (lam : ScalarLabels L (inverseFrobenius F L) (commonLevel n) t) :
    UnitaryLabels F L t :=
  (FiniteTorusCommonLevelLabelsR3.unitaryLabelsEquiv F L t (commonLevel n)
    (commonLevel_pos n) (Nat.factorial_dvd_factorial ht)).symm
    (labelsEquiv F L p psi (inverseFrobenius F L) (-(Nat.card F : ℤ))
      (unitary_power F L) (unitary_cast_zero F L) (commonLevel n) (commonLevel_pos n) t lam)

theorem ownLevel_at (lam : ScalarLabels L (inverseFrobenius F L) (commonLevel n) t) :
    FiniteTorusCommonLevelLabelsR3.unitaryLabelsEquiv F L t (commonLevel n)
      (commonLevel_pos n) (Nat.factorial_dvd_factorial ht)
      (ownLevel F L p psi n t ht lam) =
    labelsEquiv F L p psi (inverseFrobenius F L) (-(Nat.card F : ℤ))
      (unitary_power F L) (unitary_cast_zero F L) (commonLevel n) (commonLevel_pos n) t lam :=
  Equiv.apply_symm_apply _ _

theorem commonLevel_twist (ell : Characters (inverseFrobenius F L) 1 ℂ)
    (a : UnitaryLabels F L t) :
    FiniteTorusCommonLevelLabelsR3.unitaryLabelsEquiv F L t (commonLevel n)
      (commonLevel_pos n) (Nat.factorial_dvd_factorial ht)
      (FiniteTorusDeterminantLabelsR5.unitaryLabels F L t ell a) =
    FiniteTorusDeterminantLabelsR5.labelsEquiv (inverseFrobenius F L) (commonLevel n) ℂ t ell
      (FiniteTorusCommonLevelLabelsR3.unitaryLabelsEquiv F L t (commonLevel n)
        (commonLevel_pos n) (Nat.factorial_dvd_factorial ht) a) :=
  FiniteTorusCommonLevelActionsR6.labels_twist L (inverseFrobenius F L) (-(Nat.card F : ℤ))
    (unitary_power F L) (FiniteDualOrbitPowersR3.unitary_power_conditions F)
    (commonLevel t) (commonLevel n) t (commonLevel_pos t) (commonLevel_pos n)
    (Nat.factorial_dvd_factorial ht) (fun _ hd hdt => Nat.dvd_factorial hd hdt) ell a

theorem commonLevel_cyclotomic (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (a : UnitaryLabels F L t) :
    FiniteTorusCommonLevelLabelsR3.unitaryLabelsEquiv F L t (commonLevel n)
      (commonLevel_pos n) (Nat.factorial_dvd_factorial ht)
      (FiniteTorusCyclotomicLabelsR6.unitaryLabels F L t sigma a) =
    FiniteTorusCyclotomicLabelsR6.labelsEquiv (inverseFrobenius F L) (commonLevel n) t sigma
      (FiniteTorusCommonLevelLabelsR3.unitaryLabelsEquiv F L t (commonLevel n)
        (commonLevel_pos n) (Nat.factorial_dvd_factorial ht) a) :=
  FiniteTorusCommonLevelActionsR6.labels_cyclotomic L (inverseFrobenius F L) (-(Nat.card F : ℤ))
    (unitary_power F L) (FiniteDualOrbitPowersR3.unitary_power_conditions F)
    (commonLevel t) (commonLevel n) t (commonLevel_pos t) (commonLevel_pos n)
    (Nat.factorial_dvd_factorial ht) (fun _ hd hdt => Nat.dvd_factorial hd hdt) sigma a

theorem ownLevel_return_iff (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (c : fixedTorus (inverseFrobenius F L) 1)
    (lam : ScalarLabels L (inverseFrobenius F L) (commonLevel n) t) :
    FiniteTorusCyclotomicLabelsR6.unitaryLabels F L t sigma (ownLevel F L p psi n t ht lam) =
      FiniteTorusDeterminantLabelsR5.unitaryLabels F L t
        (unitaryPairing F L p psi 1 Nat.one_pos c) (ownLevel F L p psi n t ht lam) ↔
    SourceScalarCyclotomicLabelsR6.scalarLabelPower F L p psi (inverseFrobenius F L) (-(Nat.card F : ℤ))
        (unitary_power F L) (unitary_cast_zero F L) (commonLevel n) (commonLevel_pos n) t sigma lam =
      SourceScalarLabelActionR5.scalarLabelAction F L p psi (inverseFrobenius F L) (-(Nat.card F : ℤ))
        (unitary_power F L) (unitary_cast_zero F L) (commonLevel n) (commonLevel_pos n) t c lam := by
  rw [← (FiniteTorusCommonLevelLabelsR3.unitaryLabelsEquiv F L t (commonLevel n)
    (commonLevel_pos n) (Nat.factorial_dvd_factorial ht)).injective.eq_iff]
  rw [commonLevel_cyclotomic F L n t ht, commonLevel_twist F L n t ht,
    ownLevel_at F L p psi n t ht]
  rw [← SourceScalarCyclotomicLabelsR6.labelsEquiv_power]
  change _ = FiniteTorusDeterminantLabelsR5.labelsEquiv _ _ _ _
    (SourceScalarDeterminantBridgeR5.dualCharacter F L p psi (inverseFrobenius F L) (-(Nat.card F : ℤ))
      (unitary_power F L) (unitary_cast_zero F L) 1 Nat.one_pos c) _ ↔ _
  rw [← SourceScalarLabelActionR5.labelsEquiv_scalar]
  exact (labelsEquiv F L p psi (inverseFrobenius F L) (-(Nat.card F : ℤ))
    (unitary_power F L) (unitary_cast_zero F L) (commonLevel n) (commonLevel_pos n) t).injective.eq_iff

theorem ownLevel_selftwist_iff (c : fixedTorus (inverseFrobenius F L) 1)
    (lam : ScalarLabels L (inverseFrobenius F L) (commonLevel n) t) :
    FiniteTorusDeterminantLabelsR5.unitaryLabels F L t
        (unitaryPairing F L p psi 1 Nat.one_pos c) (ownLevel F L p psi n t ht lam) =
      ownLevel F L p psi n t ht lam ↔
    SourceScalarLabelActionR5.scalarLabelAction F L p psi (inverseFrobenius F L) (-(Nat.card F : ℤ))
        (unitary_power F L) (unitary_cast_zero F L) (commonLevel n) (commonLevel_pos n) t c lam = lam := by
  rw [← (FiniteTorusCommonLevelLabelsR3.unitaryLabelsEquiv F L t (commonLevel n)
    (commonLevel_pos n) (Nat.factorial_dvd_factorial ht)).injective.eq_iff]
  rw [commonLevel_twist F L n t ht, ownLevel_at F L p psi n t ht]
  change FiniteTorusDeterminantLabelsR5.labelsEquiv _ _ _ _
    (SourceScalarDeterminantBridgeR5.dualCharacter F L p psi (inverseFrobenius F L) (-(Nat.card F : ℤ))
      (unitary_power F L) (unitary_cast_zero F L) 1 Nat.one_pos c) _ = _ ↔ _
  rw [← SourceScalarLabelActionR5.labelsEquiv_scalar]
  exact (labelsEquiv F L p psi (inverseFrobenius F L) (-(Nat.card F : ℤ))
    (unitary_power F L) (unitary_cast_zero F L) (commonLevel n) (commonLevel_pos n) t).injective.eq_iff

end Feit.SourceUnitaryCommonLevelReturnsR6
