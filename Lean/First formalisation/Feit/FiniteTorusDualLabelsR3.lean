import Feit.FiniteTorusDualOrbitsR3
import Feit.FinitePrimaryBasisIndicesR3
import Mathlib.Data.Nat.Factorial.Basic

/-! Finite partition-valued labels on genuine dual Frobenius orbits.
The common level for total degree n is n!. The alphabet consists of actual
Frobenius orbits of actual complex characters of that fixed torus, with
period at most n. Labels are actual Young diagrams with weighted total n.
Finiteness is derived from finite torus characters and bounded partitions.

This constructs concrete finite-level objects toward Thiem--Vinroot (2007),
Section2 and Eq.(4.5), and Schaeffer Fry--Vinroot (2019), Section2B. Their
comparison with the norm direct limit additionally requires fixed-character
descent. No character parametrization or Green comparison is assumed here. -/

noncomputable section
open scoped BigOperators
namespace Feit.FiniteTorusDualLabelsR3
open FiniteTorusCharacterFourierR3 FiniteTorusDualOrbitsR3
open BoundedPermutationOrbitsR3

section Generic
variable {T : Type*} [Group T] (φ : MulAut T) (r : ℕ)
  (R : Type*) [CommRing R] [IsDomain R] [Finite (fixedTorus φ r)] (n : ℕ)

/-- Degree-bounded genuine character orbits, not scalar-side orbits. -/
abbrev BoundedDualOrbits := BoundedOrbits (characterFrobenius φ r R).toEquiv n

instance boundedDual_finite : Finite (BoundedDualOrbits φ r R n) := by
  have : Finite (DualOrbits φ r R) := inferInstance
  exact Finite.of_injective (fun o : BoundedDualOrbits φ r R n => o.val)
    Subtype.val_injective

instance boundedDual_fintype : Fintype (BoundedDualOrbits φ r R n) := Fintype.ofFinite _

def degree (o : BoundedDualOrbits φ r R n) : ℕ :=
  BoundedPermutationOrbitsR3.degree (characterFrobenius φ r R).toEquiv o

omit [IsDomain R] [Finite (fixedTorus φ r)] in
theorem degree_bounds (o : BoundedDualOrbits φ r R n) :
    0 < degree φ r R n o ∧ degree φ r R n o ≤ n := o.property

omit [IsDomain R] [Finite (fixedTorus φ r)] in
theorem degree_dvd_level (o : BoundedDualOrbits φ r R n) :
    degree φ r R n o ∣ r := dualDegree_dvd φ r R o.val

/-- Actual partition-valued functions of the prescribed weighted degree. -/
abbrev Labels := {lam : BoundedDualOrbits φ r R n → YoungDiagram //
  ∑ o, degree φ r R n o * (lam o).card = n}

def labelIndex (lam : Labels φ r R n) :
    FinitePrimaryBasisIndicesR3.Index (degree φ r R n) n :=
  FinitePrimaryBasisIndicesR3.index _ _ lam.val
    (fun o => (degree_bounds φ r R n o).1) lam.property

@[simp] theorem labelIndex_labels (lam : Labels φ r R n) :
    FinitePrimaryBasisIndicesR3.labels _ _ (labelIndex φ r R n lam) = lam.val :=
  FinitePrimaryBasisIndicesR3.labels_index _ _ _ _ _

theorem labelIndex_injective : Function.Injective (labelIndex φ r R n) := by
  intro lam mu h
  apply Subtype.ext
  have he := congrArg (FinitePrimaryBasisIndicesR3.labels (degree φ r R n) n) h
  simpa only [labelIndex_labels] using he

instance labels_finite : Finite (Labels φ r R n) := by
  classical
  exact Finite.of_injective (labelIndex φ r R n) (labelIndex_injective φ r R n)

instance labels_fintype : Fintype (Labels φ r R n) := Fintype.ofFinite _

theorem label_total (lam : Labels φ r R n) :
    ∑ o, degree φ r R n o * (lam.val o).card = n := lam.property

theorem label_card_le (lam : Labels φ r R n) (o : BoundedDualOrbits φ r R n) :
    (lam.val o).card ≤ n :=
  FinitePrimaryShapeCoordinatesR3.card_le_of_weighted_sum _ _ _
    (fun o => (degree_bounds φ r R n o).1) lam.property o

theorem degree_dvd_factorial (o : BoundedDualOrbits φ r R n) :
    degree φ r R n o ∣ n.factorial :=
  Nat.dvd_factorial (degree_bounds φ r R n o).1 (degree_bounds φ r R n o).2

end Generic

section Scalar
open FiniteScalarFrobeniusOrbitsR3 FiniteMatrixPrimaryOrbitsR3
open FiniteUnitaryEigenKernelProfilesR3
variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]

/-- A fixed explicit common multiple of every positive degree at most n. -/
abbrev commonLevel (n : ℕ) := n.factorial

theorem commonLevel_pos (n : ℕ) : 0 < commonLevel n := Nat.factorial_pos n

instance linear_fixedTorus_finite (n : ℕ) :
    Finite (fixedTorus (scalarFrobenius F L) (commonLevel n)) :=
  (linear_finite_periodic F L _ (commonLevel_pos n)).to_subtype

instance unitary_fixedTorus_finite (n : ℕ) :
    Finite (fixedTorus (inverseFrobenius F L) (commonLevel n)) :=
  (unitary_finite_periodic F L _ (commonLevel_pos n)).to_subtype

abbrev LinearDualOrbits (n : ℕ) :=
  BoundedDualOrbits (scalarFrobenius F L) (commonLevel n) ℂ n

abbrev UnitaryDualOrbits (n : ℕ) :=
  BoundedDualOrbits (inverseFrobenius F L) (commonLevel n) ℂ n

abbrev LinearLabels (n : ℕ) := Labels (scalarFrobenius F L) (commonLevel n) ℂ n

abbrev UnitaryLabels (n : ℕ) := Labels (inverseFrobenius F L) (commonLevel n) ℂ n

theorem linear_labels_finite (n : ℕ) : Finite (LinearLabels F L n) := inferInstance

theorem unitary_labels_finite (n : ℕ) : Finite (UnitaryLabels F L n) := inferInstance

end Scalar
end Feit.FiniteTorusDualLabelsR3
