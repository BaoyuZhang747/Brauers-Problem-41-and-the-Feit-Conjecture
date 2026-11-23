import Mathlib.CategoryTheory.Iso

/-! A quotient-compatible lift square, composed over abstract objects before
specializing its maps to concrete scheme geometry. -/
namespace Feit.CategoryLiftSquareR10
open CategoryTheory
universe u v
variable {C : Type u} [Category.{v} C]
variable {T X Y G H Q R : C}
variable {e : X ⟶ Y} {pX : X ⟶ Q} {pY : Y ⟶ R}
  {a : G ⟶ H} {q : G ⟶ Q} {q' : H ⟶ R} {u : Q ⟶ R}
  {y : T ⟶ X} {g : T ⟶ G}

theorem lift_square (he : e ≫ pY = pX ≫ u)
    (hs : q ≫ u = a ≫ q') (hy : y ≫ pX = g ≫ q) :
    (y ≫ e) ≫ pY = (g ≫ a) ≫ q' := by
  rw [Category.assoc, he, ← Category.assoc, hy, Category.assoc, hs,
    ← Category.assoc]

end Feit.CategoryLiftSquareR10
