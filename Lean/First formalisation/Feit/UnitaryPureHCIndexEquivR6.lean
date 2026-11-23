import Feit.UnitaryPureHCLabelsR6
import Feit.ScalarOrbitSchurLabelsEquivR6

/-! The pure HC Schur sum ranges over every original upper canonical label,
exactly once. The map is the actual full-orbit index, same-psi scalar duality,
and already proved own/common-level norm equivalence. -/

noncomputable section
open scoped Classical
namespace Feit.UnitaryPureHCIndexEquivR6
open UnitaryPureHCLabelsR6 FiniteTorusCharacterFourierR3 FiniteTorusDualLabelsR3
open FiniteUnitaryEigenKernelProfilesR3 BoundedPermutationOrbitsR3
open ActualSourceScalarLabelsR5

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p) (l : ℕ)

local instance upperFinite : Finite (fixedTorus (inverseFrobenius F L) (2*level l)) :=
  (FiniteScalarFrobeniusOrbitsR3.unitary_finite_periodic F L _
    (Nat.mul_pos (by decide) (commonLevel_pos (2*l)))).to_subtype
local instance upperOrbitFintype : Fintype (Orbits (upperPermutation F L l)) :=
  Fintype.ofFinite _

def upperEquiv : Index F L l ≃ UnitaryLabels F L (2*l) :=
  ((ScalarOrbitSchurLabelsEquivR6.equiv (upperPermutation F L l) (2*l) (2*l) le_rfl).trans
    (SourceScalarDualOrbitsR5.labelsEquiv F L p psi (inverseFrobenius F L) (-(Nat.card F:ℤ))
      (unitary_power F L) (unitary_cast_zero F L)
      (2*level l) (Nat.mul_pos (by decide) (commonLevel_pos (2*l))) (2*l))).trans
    (FiniteTorusCommonLevelLabelsR3.unitaryLabelsEquiv F L (2*l) (2*level l)
      (Nat.mul_pos (by decide) (commonLevel_pos (2*l))) (dvd_mul_left _ _)).symm

theorem upperEquiv_apply (i : Index F L l) :
    upperEquiv F L p psi l i=upperLabel F L p psi l i := rfl

theorem upperLabel_surjective : Function.Surjective (upperLabel F L p psi l) :=
  (upperEquiv F L p psi l).surjective

end Feit.UnitaryPureHCIndexEquivR6
