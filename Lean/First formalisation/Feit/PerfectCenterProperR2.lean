import Feit.PerfectCentralDefect

/-!
# Proper centre without a simplicity hypothesis

This records the elementary properness needed in the trivial outer-action
branch of `central_defect.tex`. A perfect group with centre of order two
already has a nontrivial central quotient. In fact, finiteness of the
ambient group is unnecessary. This is evidence for the manuscript review's
redundancy candidate, not a modification of the frozen source theorem.
-/

namespace Feit.PerfectCenterProperR2

variable {T : Type*} [Group T] [Group.IsPerfect T]

/-- If a perfect group has a centre whose cardinality is not one, its
centre is proper. The ambient group need not be finite. -/
theorem center_lt_top_of_card_ne_one (hcenter : Nat.card (Subgroup.center T) ≠ 1) :
    Subgroup.center T < ⊤ := by
  apply lt_top_iff_ne_top.mpr
  intro heq
  let : IsMulCommutative T := Subgroup.center_eq_top_iff.mp heq
  exact hcenter (Nat.card_unique (α := Subgroup.center T))

/-- The source centre of order two is proper without central-quotient simplicity. -/
theorem center_lt_top (hcenter : Nat.card (Subgroup.center T) = 2) :
    Subgroup.center T < ⊤ :=
  center_lt_top_of_card_ne_one (hcenter ▸ (by decide : 2 ≠ 1))

/-- The actual central quotient is nontrivial under the same elementary hypotheses. -/
theorem quotient_nontrivial (hcenter : Nat.card (Subgroup.center T) = 2) :
    Nontrivial (T ⧸ Subgroup.center T) :=
  QuotientGroup.nontrivial_iff.mpr (center_lt_top hcenter).ne

end Feit.PerfectCenterProperR2
