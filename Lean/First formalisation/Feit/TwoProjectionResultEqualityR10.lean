import Feit.TwoProjectionTransportR9

/-! Unfold the exact two-projection result at abstract objects and maps,
before substituting concrete scheme carriers. -/
noncomputable section
open CategoryTheory
set_option maxHeartbeats 800000
namespace Feit.TwoProjectionResultEqualityR10
universe v u
variable {C : Type u} [Category.{v} C]

theorem result_eq (X Y Q Q' W W' : C)
    (xq : X ⟶ Q) (yq : Y ⟶ Q') (xw : X ⟶ W) (yw : Y ⟶ W')
    (qiso : Q ≅ Q') (wiso : W ≅ W') :
    TwoProjectionTransportR9.Result X Y Q Q' W W' xq yq xw yw qiso wiso =
      { E : X ≅ Y // E.hom ≫ yq = xq ≫ qiso.hom ∧
        E.hom ≫ yw = xw ≫ wiso.hom } := rfl

end Feit.TwoProjectionResultEqualityR10
