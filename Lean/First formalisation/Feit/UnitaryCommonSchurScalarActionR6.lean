import Feit.UnitaryCommonSchurLabelsR6
import Feit.ScalarOrbitSchurActionsR6
import Feit.FiniteTorusCommonLevelActionsR6

/-! Scalar permutation of genuine Schur indices at any common alphabet
bound induces the determinant action on the original own-rank GU label.
The actual norm map and same-psi duality are used, with no action premise. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.UnitaryCommonSchurScalarActionR6
open FiniteTorusCharacterFourierR3 FiniteTorusDualLabelsR3
open FiniteUnitaryEigenKernelProfilesR3 ActualSourceScalarLabelsR5
open SourceScalarLabelActionR5 UnitaryCommonSchurLabelsR6 BoundedPermutationOrbitsR3

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p) (N n : ℕ) (hn : n≤N)
local notation "phi" => inverseFrobenius F L
local notation "f" => permutation F L N

def scalarPermutation (c : fixedTorus phi 1) : Equiv.Perm (Orbits f) :=
  scalarOrbitPermutation F L p psi phi (-(Nat.card F:ℤ))
    (unitary_power F L) (unitary_cast_zero F L) (period N) (period_pos N) c

theorem scalarPermutation_degree (c : fixedTorus phi 1) (o : Orbits f) :
    orbitDegree f (scalarPermutation F L p psi N c o)=orbitDegree f o :=
  scalarOrbitAction_degree F L p psi phi (-(Nat.card F:ℤ))
    (unitary_power F L) (unitary_cast_zero F L) (period N) (period_pos N) c o

def scalarIndex (c : fixedTorus phi 1) (i : Index F L N n) : Index F L N n :=
  MultialphabetPermutationR6.indexMap (orbitDegree f) N n
    (scalarPermutation F L p psi N c) (scalarPermutation_degree F L p psi N c) i

theorem labelEquiv_scalar (c : fixedTorus phi 1) (i : Index F L N n) :
    labelEquiv F L p psi N n hn (scalarIndex F L p psi N n c i)=
      FiniteTorusDeterminantLabelsR5.unitaryLabels F L n
        (unitaryPairing F L p psi 1 Nat.one_pos c)
        (labelEquiv F L p psi N n hn i) := by
  apply (FiniteTorusCommonLevelLabelsR3.unitaryLabelsEquiv F L n (period N)
    (period_pos N) (factorial_dvd_period N n hn)).injective
  rw [labelEquiv_at]
  have ha := ScalarOrbitSchurActionsR6.dual_ofIndex_scalar F L p psi phi (-(Nat.card F:ℤ))
    (unitary_power F L) (unitary_cast_zero F L) (period N) (period_pos N) N n c i
  change SourceScalarDualOrbitsR5.labelsEquiv F L p psi phi (-(Nat.card F:ℤ))
      (unitary_power F L) (unitary_cast_zero F L) (period N) (period_pos N) n
      (ScalarOrbitSchurLabelsR6.ofIndex f N n (scalarIndex F L p psi N n c i)) = _ at ha
  rw [ha]
  letI : Finite (fixedTorus phi (commonLevel n)) :=
    (FiniteScalarFrobeniusOrbitsR3.unitary_finite_periodic F L _ (commonLevel_pos n)).to_subtype
  have he := FiniteTorusCommonLevelActionsR6.labels_twist L phi (-(Nat.card F:ℤ))
    (unitary_power F L) (FiniteDualOrbitPowersR3.unitary_power_conditions F)
    (commonLevel n) (period N) n (commonLevel_pos n) (period_pos N)
    (factorial_dvd_period N n hn) (fun _ hd hm => Nat.dvd_factorial hd hm)
    (unitaryPairing F L p psi 1 Nat.one_pos c) (labelEquiv F L p psi N n hn i)
  exact (congrArg (FiniteTorusDeterminantLabelsR5.labelsEquiv phi (period N) ℂ n
    (unitaryPairing F L p psi 1 Nat.one_pos c))
    (labelEquiv_at F L p psi N n hn i)).symm.trans he.symm

end Feit.UnitaryCommonSchurScalarActionR6
