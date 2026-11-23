import Feit.SkewLeviCosetAction

/-! The Lang-condition coset set is precisely the quotient of its raw locus by
the actual right-radical relation, rather than an arbitrary supplied carrier. -/

noncomputable section
namespace Feit.SkewFixedPointAction.Data

variable {B X : Type*} [Group B] [Group X]
variable {H : Subgroup B} [H.Normal] {a : B} {r : ℕ}
variable (D : Data (X := X) H a r) (U : Subgroup X)

/-- Equality of point-cosets is exactly right multiplication by the radical. -/
theorem pointCosetMk_eq_iff (x y : Fin (r + 1) → X)
    (hx : D.pointCondition U x) (hy : D.pointCondition U y) :
    D.pointCosetMk U x hx = D.pointCosetMk U y hy ↔
      x⁻¹ * y ∈ D.uniformSubgroup U := by
  constructor
  · intro h
    exact QuotientGroup.leftRel_apply.mp (Quotient.exact (congrArg Subtype.val h))
  · intro h
    apply Subtype.ext
    exact Quotient.sound (QuotientGroup.leftRel_apply.mpr h)

def rawPointSetoid : Setoid {x // D.pointCondition U x} :=
  Setoid.comap Subtype.val (QuotientGroup.leftRel (D.uniformSubgroup U))

/-- The quotient of the actual raw locus by its actual coset relation. -/
abbrev RawPointQuotient := Quotient (D.rawPointSetoid U)

def rawPointToCoset : D.RawPointQuotient U → D.PointCosets U :=
  Quotient.lift (fun x => D.pointCosetMk U x.val x.property) (fun x y h => by
    apply Subtype.ext
    exact Quotient.sound h)

@[simp] theorem rawPointToCoset_mk (x : {x // D.pointCondition U x}) :
    D.rawPointToCoset U (Quotient.mk _ x) = D.pointCosetMk U x.val x.property := rfl

theorem rawPointToCoset_injective : Function.Injective (D.rawPointToCoset U) := by
  intro q q'
  induction q using Quotient.inductionOn with
  | h x =>
    induction q' using Quotient.inductionOn with
    | h y =>
      intro h
      apply Quotient.sound
      change QuotientGroup.leftRel (D.uniformSubgroup U) x.val y.val
      exact Quotient.exact (congrArg Subtype.val h)

theorem rawPointToCoset_surjective : Function.Surjective (D.rawPointToCoset U) := by
  intro q
  obtain ⟨x, hx⟩ := D.pointCosetMk_surjective U q
  exact ⟨Quotient.mk _ x, hx⟩

/-- Canonical identification with the explicit Lang-condition subset of all cosets. -/
def rawPointQuotientEquiv : D.RawPointQuotient U ≃ D.PointCosets U :=
  Equiv.ofBijective (D.rawPointToCoset U)
    ⟨D.rawPointToCoset_injective U, D.rawPointToCoset_surjective U⟩

@[simp] theorem rawPointQuotientEquiv_mk (x : {x // D.pointCondition U x}) :
    D.rawPointQuotientEquiv U (Quotient.mk _ x) = D.pointCosetMk U x.val x.property := rfl

theorem rawPointQuotientEquiv_action
    (hU : ∀ h : H, ∀ x ∈ U, D.K h x ∈ U) (g : D.Semidirect)
    (x : {x // D.pointCondition U x}) :
    D.rawPointQuotientEquiv U (Quotient.mk _ (D.pointAction U hU g x)) =
      D.pointCosetAction U hU g (D.rawPointQuotientEquiv U (Quotient.mk _ x)) := rfl

end Feit.SkewFixedPointAction.Data
