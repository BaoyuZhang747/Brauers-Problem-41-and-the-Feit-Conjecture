import Feit.UnitaryPureHCLabelsR6
import Feit.ScalarOrbitSchurActionsR6
import Feit.FiniteTorusCommonLevelActionsR6

/-! The literal scalar permutation of pure unitary Schur indices induces
the original own-rank determinant label action. The doubled common period,
same source psi and actual norm inflation are retained. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.UnitaryPureHCScalarActionR6
open FiniteTorusCharacterFourierR3 FiniteTorusDualLabelsR3
open FiniteUnitaryEigenKernelProfilesR3 ActualSourceScalarLabelsR5
open SourceScalarLabelActionR5 UnitaryPureHCLabelsR6 BoundedPermutationOrbitsR3

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p) (l : ℕ)

local notation "phi" => inverseFrobenius F L
local notation "d" => level l
local notation "f" => upperPermutation F L l
local instance newFinite : Finite (fixedTorus phi (2*d)) :=
  (FiniteScalarFrobeniusOrbitsR3.unitary_finite_periodic F L _
    (Nat.mul_pos (by decide) (commonLevel_pos (2*l)))).to_subtype
local instance oldFinite : Finite (fixedTorus phi d) :=
  (FiniteScalarFrobeniusOrbitsR3.unitary_finite_periodic F L _ (commonLevel_pos (2*l))).to_subtype
local instance orbitFintype : Fintype (Orbits f) := Fintype.ofFinite _

def scalarPermutation (c : fixedTorus phi 1) : Equiv.Perm (Orbits f) :=
  scalarOrbitPermutation F L p psi phi (-(Nat.card F:ℤ))
    (unitary_power F L) (unitary_cast_zero F L) (2*d)
    (Nat.mul_pos (by decide) (commonLevel_pos (2*l))) c

theorem scalarPermutation_degree (c : fixedTorus phi 1) (o : Orbits f) :
    orbitDegree f (scalarPermutation F L p psi l c o)=orbitDegree f o :=
  scalarOrbitAction_degree F L p psi phi (-(Nat.card F:ℤ))
    (unitary_power F L) (unitary_cast_zero F L) (2*d)
    (Nat.mul_pos (by decide) (commonLevel_pos (2*l))) c o

def scalarIndex (c : fixedTorus phi 1) (i : Index F L l) : Index F L l :=
  MultialphabetPermutationR6.indexMap (orbitDegree f) (2*l) (2*l)
    (scalarPermutation F L p psi l c) (scalarPermutation_degree F L p psi l c) i

theorem upperAt_scalar (c : fixedTorus phi 1) (i : Index F L l) :
    upperAt F L p psi l (scalarIndex F L p psi l c i)=
      FiniteTorusDeterminantLabelsR5.labelsEquiv phi (2*d) ℂ (2*l)
        (SourceScalarDeterminantBridgeR5.dualCharacter F L p psi phi (-(Nat.card F:ℤ))
          (unitary_power F L) (unitary_cast_zero F L) 1 Nat.one_pos c)
        (upperAt F L p psi l i) :=
  ScalarOrbitSchurActionsR6.dual_ofIndex_scalar F L p psi phi (-(Nat.card F:ℤ))
    (unitary_power F L) (unitary_cast_zero F L) (2*d)
    (Nat.mul_pos (by decide) (commonLevel_pos (2*l))) (2*l) (2*l) c i

theorem upperLabel_scalar (c : fixedTorus phi 1) (i : Index F L l) :
    upperLabel F L p psi l (scalarIndex F L p psi l c i)=
      FiniteTorusDeterminantLabelsR5.unitaryLabels F L (2*l)
        (SourceScalarDeterminantBridgeR5.dualCharacter F L p psi phi (-(Nat.card F:ℤ))
          (unitary_power F L) (unitary_cast_zero F L) 1 Nat.one_pos c)
        (upperLabel F L p psi l i) := by
  apply (FiniteTorusCommonLevelLabelsR3.unitaryLabelsEquiv F L (2*l) (2*d)
    (Nat.mul_pos (by decide) (commonLevel_pos (2*l))) (dvd_mul_left _ _)).injective
  rw [upperLabel_at,upperAt_scalar]
  have he := FiniteTorusCommonLevelActionsR6.labels_twist L phi (-(Nat.card F:ℤ))
    (unitary_power F L) (FiniteDualOrbitPowersR3.unitary_power_conditions F)
    d (2*d) (2*l) (commonLevel_pos (2*l))
    (Nat.mul_pos (by decide) (commonLevel_pos (2*l))) (dvd_mul_left _ _)
    (fun _ hd hn => Nat.dvd_factorial hd hn)
    (SourceScalarDeterminantBridgeR5.dualCharacter F L p psi phi (-(Nat.card F:ℤ))
      (unitary_power F L) (unitary_cast_zero F L) 1 Nat.one_pos c)
    (upperLabel F L p psi l i)
  change FiniteTorusCommonLevelLabelsR3.unitaryLabelsEquiv F L (2*l) (2*d)
    (Nat.mul_pos (by decide) (commonLevel_pos (2*l))) (dvd_mul_left _ _) _ = _ at he
  exact (congrArg (FiniteTorusDeterminantLabelsR5.labelsEquiv phi (2*d) ℂ (2*l)
    (SourceScalarDeterminantBridgeR5.dualCharacter F L p psi phi (-(Nat.card F:ℤ))
      (unitary_power F L) (unitary_cast_zero F L) 1 Nat.one_pos c))
    (upperLabel_at F L p psi l i)).symm.trans he.symm

end Feit.UnitaryPureHCScalarActionR6
