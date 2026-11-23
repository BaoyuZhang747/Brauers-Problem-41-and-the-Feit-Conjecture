import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.SetTheory.Cardinal.Finite

/-! Grouping a genuinely finitely supported function along a surjective map.
Each weight is the cardinality of the entire actual fiber, not a supplied
multiplicity. Applied later to scalar Frobenius orbit quotients. -/

noncomputable section
namespace Feit.FiniteSupportFiberSumR3
open scoped BigOperators
variable {X Y : Type*} (π : X → Y) (f : Y → ℕ)
  (hπ : Function.Surjective π) (hfin : Set.Finite {x | f (π x) ≠ 0})

abbrev Source := {x : X // f (π x) ≠ 0}
abbrev Target := {y : Y // f y ≠ 0}
abbrev Fiber (y : Y) := {x : X // π x = y}

abbrev sourceFintype : Fintype (Source π f) := hfin.fintype

include hπ hfin in
theorem finite_target : Set.Finite {y | f y ≠ 0} := by
  have heq : {y | f y ≠ 0} = π '' {x | f (π x) ≠ 0} := by
    ext y
    constructor
    · intro hy
      obtain ⟨x, rfl⟩ := hπ y
      exact ⟨x, hy, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact hx
  rw [heq]
  exact hfin.image π

abbrev targetFintype : Fintype (Target f) := (finite_target π f hπ hfin).fintype

variable [Fintype (Source π f)] [Fintype (Target f)]

instance fiberFintype (y : Target f) : Fintype (Fiber π y.val) :=
  Fintype.ofInjective (fun x : Fiber π y.val =>
    (⟨x.val, by rw [x.property]; exact y.property⟩ : Source π f))
      (fun x z h => Subtype.ext (congrArg (fun a : Source π f => a.val) h))

def fiberEquiv : (Σ y : Target f, Fiber π y.val) ≃ Source π f where
  toFun x := ⟨x.2.val, by rw [x.2.property]; exact x.1.property⟩
  invFun x := ⟨⟨π x.val, x.property⟩, ⟨x.val, rfl⟩⟩
  left_inv x := by rcases x with ⟨⟨y, hy⟩, ⟨x, hx⟩⟩; cases hx; rfl
  right_inv _ := rfl

theorem weighted_sum :
    (∑ y : Target f, Nat.card (Fiber π y.val) * f y.val) =
      ∑ x : Source π f, f (π x.val) := by
  calc
    _ = ∑ y : Target f, ∑ _x : Fiber π y.val, f y.val := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card,
        Nat.cast_id]
    _ = ∑ x : (Σ y : Target f, Fiber π y.val), f x.1.val :=
      (Fintype.sum_sigma (fun x : (Σ y : Target f, Fiber π y.val) => f x.1.val)).symm
    _ = ∑ x : Source π f, f (π x.val) :=
      Fintype.sum_equiv (fiberEquiv π f) _ _ (fun x => by
        change f x.1.val = f (π x.2.val)
        rw [x.2.property])

end Feit.FiniteSupportFiberSumR3
