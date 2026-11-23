import Feit.TwoProjectionTransportR9

/-! Generic data and equation projections from the constructed two-projection
result. Concrete callers retain the named Result at the argument boundary. -/
noncomputable section
open CategoryTheory
namespace Feit.TwoProjectionResultAccessorsR10
universe v u
variable {C : Type u} [Category.{v} C]
  {X Y Q Q' W W' : C}
  {xq : X ⟶ Q} {yq : Y ⟶ Q'} {xw : X ⟶ W} {yw : Y ⟶ W'}
  {qiso : Q ≅ Q'} {wiso : W ≅ W'}

def iso (r : TwoProjectionTransportR9.Result X Y Q Q' W W' xq yq xw yw qiso wiso) :
    X ≅ Y := r.val

theorem quotient (r : TwoProjectionTransportR9.Result X Y Q Q' W W' xq yq xw yw qiso wiso) :
    (iso r).hom ≫ yq = xq ≫ qiso.hom :=
  r.property.1

theorem orbit (r : TwoProjectionTransportR9.Result X Y Q Q' W W' xq yq xw yw qiso wiso) :
    (iso r).hom ≫ yw = xw ≫ wiso.hom :=
  r.property.2

end Feit.TwoProjectionResultAccessorsR10
