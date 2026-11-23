import Mathlib.CategoryTheory.Iso

/-! Join an already proved point-composed quotient law with the actual
quotient-isomorphism point square and the original lift equation. -/
namespace Feit.CategoryPointLiftSquareR11
open CategoryTheory
universe u v
variable {C : Type u} [Category.{v} C]
variable {T X Y G H Q R : C}
variable {e : X ⟶ Y} {pX : X ⟶ Q} {pY : Y ⟶ R}
  {a : G ⟶ H} {q : G ⟶ Q} {q' : H ⟶ R} {u : Q ⟶ R}
  {y : T ⟶ X} {g : T ⟶ G}

theorem lift_square_of_point (he : y ≫ (e ≫ pY) = y ≫ (pX ≫ u))
    (hs : (g ≫ q) ≫ u = (g ≫ a) ≫ q') (hy : y ≫ pX = g ≫ q) :
    (y ≫ e) ≫ pY = (g ≫ a) ≫ q' := by
  calc
    (y ≫ e) ≫ pY = y ≫ (e ≫ pY) := Category.assoc y e pY
    _ = y ≫ (pX ≫ u) := he
    _ = (y ≫ pX) ≫ u := (Category.assoc y pX u).symm
    _ = (g ≫ q) ≫ u := congrArg (fun f => f ≫ u) hy
    _ = (g ≫ a) ≫ q' := hs

end Feit.CategoryPointLiftSquareR11
