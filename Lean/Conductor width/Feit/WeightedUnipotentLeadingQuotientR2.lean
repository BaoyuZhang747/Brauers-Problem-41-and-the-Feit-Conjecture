import Feit.WeightedMatrixComponentsR2
import Feit.WeightedUnipotentLeadingTermsR2
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Index
import Mathlib.FieldTheory.Finiteness

/-! The actual leading quotient of each positive weighted matrix subgroup.
The homomorphism is literal homogeneous entry projection of u-1; the kernel
is exactly the next subgroup and every homogeneous matrix lifts as 1+X. -/

noncomputable section
namespace Feit.WeightedUnipotentSubgroupsR2

open WeightedMatrixFiltrationR2 MatrixWeightTracePairingR2

variable (K : Type*) {n : Type*} [Field K] [Fintype n] [DecidableEq n]

/-- Leading homogeneous matrix, regarded as an additive group. -/
def leadingHom (w : n → ℤ) (a : ℤ) (ha : 0 < a) :
    unitSubgroup K w a ha →* Multiplicative (grade K w a) where
  toFun u := Multiplicative.ofAdd (component K w a ((u.val : Matrix n n K) - 1))
  map_one' := by simp
  map_mul' u v := by
    apply Multiplicative.toAdd.injective
    change component K w a (((u.val * v.val : (Matrix n n K)ˣ) : Matrix n n K) - 1) =
      component K w a ((u.val : Matrix n n K) - 1) +
        component K w a ((v.val : Matrix n n K) - 1)
    rw [mul_sub_one_identity, map_add, map_add]
    have hprod := mul_mem_filtration w a a _ _ u.property v.property
    have hz := component_zero_of_mem_next K w a _
      (filtration_antitone w (by omega : a + 1 ≤ a + a) hprod)
    rw [hz, add_zero]

@[simp] theorem leadingHom_apply (w : n → ℤ) (a : ℤ) (ha : 0 < a)
    (u : unitSubgroup K w a ha) :
    (leadingHom K w a ha u).toAdd = component K w a ((u.val : Matrix n n K) - 1) := rfl

/-- Every actual homogeneous matrix has the literal lift 1+X. -/
def leadingLift (w : n → ℤ) (a : ℤ) (ha : 0 < a) (x : grade K w a) :
    unitSubgroup K w a ha :=
  ⟨oneAddUnit w a ha x.val (grade_le_filtration w a a le_rfl x.property),
    oneAddUnit_mem w a ha x.val (grade_le_filtration w a a le_rfl x.property)⟩

@[simp] theorem leadingLift_val (w : n → ℤ) (a : ℤ) (ha : 0 < a) (x : grade K w a) :
    ((leadingLift K w a ha x).val : Matrix n n K) = 1 + x.val :=
  oneAddUnit_val w a ha x.val (grade_le_filtration w a a le_rfl x.property)

@[simp] theorem leadingHom_lift (w : n → ℤ) (a : ℤ) (ha : 0 < a) (x : grade K w a) :
    leadingHom K w a ha (leadingLift K w a ha x) = Multiplicative.ofAdd x := by
  apply Multiplicative.toAdd.injective
  simp only [leadingHom_apply, leadingLift_val, add_sub_cancel_left,
    component_grade, toAdd_ofAdd]

theorem leadingHom_surjective (w : n → ℤ) (a : ℤ) (ha : 0 < a) :
    Function.Surjective (leadingHom K w a ha) := by
  intro x
  exact ⟨leadingLift K w a ha x.toAdd, leadingHom_lift K w a ha x.toAdd⟩

/-- The next actual subgroup, as a subgroup of the current one. -/
def nextSubgroup (w : n → ℤ) (a : ℤ) (ha : 0 < a) : Subgroup (unitSubgroup K w a ha) :=
  (unitSubgroup K w (a + 1) (by omega)).subgroupOf (unitSubgroup K w a ha)

instance nextSubgroup_normal (w : n → ℤ) (a : ℤ) (ha : 0 < a) :
    (nextSubgroup K w a ha).Normal := normal_subgroupOf w a (a + 1) ha (by omega) (by omega)

theorem leadingHom_eq_one_iff (w : n → ℤ) (a : ℤ) (ha : 0 < a)
    (u : unitSubgroup K w a ha) :
    leadingHom K w a ha u = 1 ↔ u ∈ nextSubgroup K w a ha := by
  change Multiplicative.ofAdd (component K w a ((u.val : Matrix n n K) - 1)) = 1 ↔
    (u.val : Matrix n n K) - 1 ∈ filtration K w (a + 1)
  rw [ofAdd_eq_one]
  exact component_eq_zero_iff_mem_next K w a _ u.property

theorem leadingHom_ker (w : n → ℤ) (a : ℤ) (ha : 0 < a) :
    (leadingHom K w a ha).ker = nextSubgroup K w a ha := by
  ext u
  exact leadingHom_eq_one_iff K w a ha u

/-- The actual quotient is the additive homogeneous grade. -/
def leadingQuotientEquiv (w : n → ℤ) (a : ℤ) (ha : 0 < a) :
    (unitSubgroup K w a ha) ⧸ nextSubgroup K w a ha ≃* Multiplicative (grade K w a) :=
  (QuotientGroup.quotientMulEquivOfEq (leadingHom_ker K w a ha).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (leadingHom K w a ha)
      (leadingHom_surjective K w a ha))

theorem leading_nonzero_of_not_next (w : n → ℤ) (a : ℤ) (ha : 0 < a)
    (u : unitSubgroup K w a ha) (hu : u ∉ nextSubgroup K w a ha) :
    component K w a ((u.val : Matrix n n K) - 1) ≠ 0 := by
  intro hz
  apply hu
  apply (leadingHom_eq_one_iff K w a ha u).mp
  change Multiplicative.ofAdd (component K w a ((u.val : Matrix n n K) - 1)) = 1
  rw [hz]
  rfl

/-- The index is computed from the actual leading quotient, with no order
or dimension formula supplied as an input. -/
theorem leading_index_eq (w : n → ℤ) (a : ℤ) (ha : 0 < a) :
    (nextSubgroup K w a ha).index = Nat.card K ^ Module.finrank K (grade K w a) := by
  calc
    (nextSubgroup K w a ha).index =
        Nat.card ((unitSubgroup K w a ha) ⧸ nextSubgroup K w a ha) := Subgroup.index_eq_card _
    _ = Nat.card (Multiplicative (grade K w a)) :=
      Nat.card_congr (leadingQuotientEquiv K w a ha).toEquiv
    _ = Nat.card (grade K w a) := Nat.card_congr Multiplicative.toAdd
    _ = Nat.card K ^ Module.finrank K (grade K w a) := Module.natCard_eq_pow_finrank

end Feit.WeightedUnipotentSubgroupsR2
