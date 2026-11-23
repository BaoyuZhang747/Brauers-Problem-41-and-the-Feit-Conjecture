import Feit.SourceScalarLabelActionR5

/-! Fixed-psi labels on the actual split and inverse-Frobenius tori at
common level n!. The signed exponent, its vanishing image in L,
and every generic Frobenius premise are discharged from finite-field
facts. Scalar orbit labels retain their literal Young diagrams.
This does not construct manuscript staircase support or classify ambient
semisimple conjugacy classes. -/

noncomputable section
open scoped BigOperators
namespace Feit.ActualSourceScalarLabelsR5
open FiniteTorusCharacterFourierR3 FiniteTorusDualOrbitsR3 FiniteTorusDualLabelsR3
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open BoundedPermutationOrbitsR3 SourceScalarDualOrbitsR5 SourceScalarDeterminantBridgeR5

variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]

theorem linear_power (x : Lˣ) : scalarFrobenius F L x = x ^ (Nat.card F : ℤ) := by
  simpa only [zpow_natCast] using FiniteFrobeniusPowerTransformR3.linear_apply F L x

theorem unitary_power (x : Lˣ) :
    inverseFrobenius F L x = x ^ (-(Nat.card F : ℤ)) :=
  FiniteFrobeniusPowerTransformR3.unitary_apply F L x

omit [Algebra.IsAlgebraic F L] in
theorem linear_cast_zero : ((Nat.card F : ℤ) : L) = 0 := by
  simpa only [Int.cast_natCast] using ScalarTorusCardinalityR3.card_cast_zero L F

omit [Algebra.IsAlgebraic F L] in
theorem unitary_cast_zero : ((-(Nat.card F : ℤ) : ℤ) : L) = 0 := by
  simpa only [Int.cast_neg, Int.cast_natCast, neg_eq_zero] using
    ScalarTorusCardinalityR3.card_cast_zero L F

abbrev LinearScalarOrbits (n : ℕ) :=
  BoundedOrbits (torusAutomorphism (scalarFrobenius F L) (commonLevel n)).toEquiv n

abbrev UnitaryScalarOrbits (n : ℕ) :=
  BoundedOrbits (torusAutomorphism (inverseFrobenius F L) (commonLevel n)).toEquiv n

abbrev LinearScalarLabels (n : ℕ) :=
  ScalarLabels L (scalarFrobenius F L) (commonLevel n) n

abbrev UnitaryScalarLabels (n : ℕ) :=
  ScalarLabels L (inverseFrobenius F L) (commonLevel n) n

variable (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)

def linearPairing (d : ℕ) (hd : 0 < d) :
    fixedTorus (scalarFrobenius F L) d ≃* Characters (scalarFrobenius F L) d ℂ :=
  dualCharacter F L p ψ (scalarFrobenius F L) (Nat.card F : ℤ)
    (linear_power F L) (linear_cast_zero F L) d hd

def unitaryPairing (d : ℕ) (hd : 0 < d) :
    fixedTorus (inverseFrobenius F L) d ≃* Characters (inverseFrobenius F L) d ℂ :=
  dualCharacter F L p ψ (inverseFrobenius F L) (-(Nat.card F : ℤ))
    (unitary_power F L) (unitary_cast_zero F L) d hd

def linearOrbitEquiv (n : ℕ) : LinearScalarOrbits F L n ≃ LinearDualOrbits F L n :=
  boundedOrbitEquiv F L p ψ (scalarFrobenius F L) (Nat.card F : ℤ)
    (linear_power F L) (linear_cast_zero F L) (commonLevel n) (commonLevel_pos n) n

def unitaryOrbitEquiv (n : ℕ) : UnitaryScalarOrbits F L n ≃ UnitaryDualOrbits F L n :=
  boundedOrbitEquiv F L p ψ (inverseFrobenius F L) (-(Nat.card F : ℤ))
    (unitary_power F L) (unitary_cast_zero F L) (commonLevel n) (commonLevel_pos n) n

theorem linearOrbitEquiv_degree (n : ℕ) (o : LinearScalarOrbits F L n) :
    FiniteTorusDualLabelsR3.degree (scalarFrobenius F L) (commonLevel n) ℂ n
      (linearOrbitEquiv F L p ψ n o) =
    BoundedPermutationOrbitsR3.degree
      (torusAutomorphism (scalarFrobenius F L) (commonLevel n)).toEquiv o :=
  boundedOrbitEquiv_degree F L p ψ (scalarFrobenius F L) (Nat.card F : ℤ)
    (linear_power F L) (linear_cast_zero F L) (commonLevel n) (commonLevel_pos n) n o

theorem unitaryOrbitEquiv_degree (n : ℕ) (o : UnitaryScalarOrbits F L n) :
    FiniteTorusDualLabelsR3.degree (inverseFrobenius F L) (commonLevel n) ℂ n
      (unitaryOrbitEquiv F L p ψ n o) =
    BoundedPermutationOrbitsR3.degree
      (torusAutomorphism (inverseFrobenius F L) (commonLevel n)).toEquiv o :=
  boundedOrbitEquiv_degree F L p ψ (inverseFrobenius F L) (-(Nat.card F : ℤ))
    (unitary_power F L) (unitary_cast_zero F L) (commonLevel n) (commonLevel_pos n) n o

def linearLabelsEquiv (n : ℕ) : LinearScalarLabels F L n ≃ LinearLabels F L n :=
  labelsEquiv F L p ψ (scalarFrobenius F L) (Nat.card F : ℤ)
    (linear_power F L) (linear_cast_zero F L) (commonLevel n) (commonLevel_pos n) n

def unitaryLabelsEquiv (n : ℕ) : UnitaryScalarLabels F L n ≃ UnitaryLabels F L n :=
  labelsEquiv F L p ψ (inverseFrobenius F L) (-(Nat.card F : ℤ))
    (unitary_power F L) (unitary_cast_zero F L) (commonLevel n) (commonLevel_pos n) n

theorem linearLabelsEquiv_apply (n : ℕ) (lam : LinearScalarLabels F L n)
    (o : LinearScalarOrbits F L n) :
    (linearLabelsEquiv F L p ψ n lam).val (linearOrbitEquiv F L p ψ n o) = lam.val o :=
  labelsEquiv_apply F L p ψ (scalarFrobenius F L) (Nat.card F : ℤ)
    (linear_power F L) (linear_cast_zero F L) (commonLevel n) (commonLevel_pos n) n lam o

theorem unitaryLabelsEquiv_apply (n : ℕ) (lam : UnitaryScalarLabels F L n)
    (o : UnitaryScalarOrbits F L n) :
    (unitaryLabelsEquiv F L p ψ n lam).val (unitaryOrbitEquiv F L p ψ n o) = lam.val o :=
  labelsEquiv_apply F L p ψ (inverseFrobenius F L) (-(Nat.card F : ℤ))
    (unitary_power F L) (unitary_cast_zero F L) (commonLevel n) (commonLevel_pos n) n lam o

theorem linearLabelsEquiv_total (n : ℕ) (lam : LinearScalarLabels F L n) :
    ∑ o, FiniteTorusDualLabelsR3.degree (scalarFrobenius F L) (commonLevel n) ℂ n o *
      ((linearLabelsEquiv F L p ψ n lam).val o).card = n :=
  (linearLabelsEquiv F L p ψ n lam).property

theorem unitaryLabelsEquiv_total (n : ℕ) (lam : UnitaryScalarLabels F L n) :
    ∑ o, FiniteTorusDualLabelsR3.degree (inverseFrobenius F L) (commonLevel n) ℂ n o *
      ((unitaryLabelsEquiv F L p ψ n lam).val o).card = n :=
  (unitaryLabelsEquiv F L p ψ n lam).property

def linearScalarAction (n : ℕ) (c : fixedTorus (scalarFrobenius F L) 1)
    (lam : LinearScalarLabels F L n) : LinearScalarLabels F L n :=
  SourceScalarLabelActionR5.scalarLabelAction F L p ψ (scalarFrobenius F L) (Nat.card F : ℤ)
    (linear_power F L) (linear_cast_zero F L) (commonLevel n) (commonLevel_pos n) n c lam

def unitaryScalarAction (n : ℕ) (c : fixedTorus (inverseFrobenius F L) 1)
    (lam : UnitaryScalarLabels F L n) : UnitaryScalarLabels F L n :=
  SourceScalarLabelActionR5.scalarLabelAction F L p ψ (inverseFrobenius F L) (-(Nat.card F : ℤ))
    (unitary_power F L) (unitary_cast_zero F L) (commonLevel n) (commonLevel_pos n) n c lam

theorem linearLabelsEquiv_scalar (n : ℕ) (c : fixedTorus (scalarFrobenius F L) 1)
    (lam : LinearScalarLabels F L n) :
    linearLabelsEquiv F L p ψ n (linearScalarAction F L p ψ n c lam) =
    FiniteTorusDeterminantLabelsR5.linearLabels F L n (linearPairing F L p ψ 1 Nat.one_pos c)
      (linearLabelsEquiv F L p ψ n lam) :=
  SourceScalarLabelActionR5.labelsEquiv_scalar F L p ψ (scalarFrobenius F L) (Nat.card F : ℤ)
    (linear_power F L) (linear_cast_zero F L) (commonLevel n) (commonLevel_pos n) n c lam

theorem unitaryLabelsEquiv_scalar (n : ℕ) (c : fixedTorus (inverseFrobenius F L) 1)
    (lam : UnitaryScalarLabels F L n) :
    unitaryLabelsEquiv F L p ψ n (unitaryScalarAction F L p ψ n c lam) =
    FiniteTorusDeterminantLabelsR5.unitaryLabels F L n (unitaryPairing F L p ψ 1 Nat.one_pos c)
      (unitaryLabelsEquiv F L p ψ n lam) :=
  SourceScalarLabelActionR5.labelsEquiv_scalar F L p ψ (inverseFrobenius F L) (-(Nat.card F : ℤ))
    (unitary_power F L) (unitary_cast_zero F L) (commonLevel n) (commonLevel_pos n) n c lam

end Feit.ActualSourceScalarLabelsR5
