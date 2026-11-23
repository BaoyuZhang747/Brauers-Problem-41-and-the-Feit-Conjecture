import Feit.TypeA4PairPositiveGeneratedHeightR23
import Feit.StrictHeightMatrixR23
import Mathlib.GroupTheory.PGroup
import Mathlib.Algebra.GroupWithZero.Units.Fintype

/-! The literal positive-simple generated subgroup of the original matrix
group is a p-group in prime characteristic. Its height support and the
generic finite-height nilpotence theorem supply all required hypotheses. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairPositivePGroupR23
open TypeA4PairIntegralRootMatricesR21 TypeA4PairPositiveRootHeightR23
open TypeA4PairPositiveGeneratedHeightR23 StrictHeightMatrixR23

attribute [local instance] rootFintype

variable (k : Type*) [CommRing k]

theorem positiveGenerated_isNilpotent (u : positiveGenerated k) :
    IsNilpotent (u.val.val - 1) :=
  isNilpotent_of_height height (u.val.val - 1) (positiveGenerated_sub_one k u)

theorem positiveGenerated_isPGroup (p : ℕ) [Fact p.Prime] [CharP k p] :
    IsPGroup p (positiveGenerated k) := by
  intro u
  obtain ⟨n, hn⟩ := exists_unit_prime_power_eq_one p height u.val
    (positiveGenerated_sub_one k u)
  refine ⟨n, ?_⟩
  apply Subtype.ext
  change u.val ^ (p ^ n) = 1
  exact hn

theorem positiveGenerated_card [Finite k] (p : ℕ) [Fact p.Prime] [CharP k p] :
    ∃ n : ℕ, Nat.card (positiveGenerated k) = p ^ n :=
  IsPGroup.iff_card.mp (positiveGenerated_isPGroup k p)

end Feit.TypeA4PairPositivePGroupR23
