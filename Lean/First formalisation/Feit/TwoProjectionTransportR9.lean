import Mathlib.CategoryTheory.Iso

/-! WORK-ONLY generic transport from six raw objects to six original
objects. The four projections and two target isomorphisms are retained by
HEq witnesses. Equality elimination constructs the comparison; no geometric
comparison premise is added beyond the already constructed raw result. -/
noncomputable section
open CategoryTheory
namespace Feit.TwoProjectionTransportR9
universe v u
variable {C : Type u} [Category.{v} C]

def Result (X Y Q Q' W W' : C)
    (xq : X⟶Q) (yq : Y⟶Q') (xw : X⟶W) (yw : Y⟶W')
    (qiso : Q≅Q') (wiso : W≅W') :=
  {E : X≅Y // E.hom≫yq=xq≫qiso.hom ∧ E.hom≫yw=xw≫wiso.hom}

/-- Every equality is oriented from the raw endpoint to the original
endpoint. Each HEq likewise identifies the raw datum with the original
datum; after eliminating object equalities all six become ordinary
equalities and the original result is exactly the constructed raw result. -/
def transport
    {X Y Q Q' W W' Xo Yo Qo Qo' Wo Wo' : C}
    (hX : X=Xo) (hY : Y=Yo) (hQ : Q=Qo) (hQ' : Q'=Qo')
    (hW : W=Wo) (hW' : W'=Wo')
    (xq : X⟶Q) (yq : Y⟶Q') (xw : X⟶W) (yw : Y⟶W')
    (qiso : Q≅Q') (wiso : W≅W')
    (xqo : Xo⟶Qo) (yqo : Yo⟶Qo') (xwo : Xo⟶Wo) (ywo : Yo⟶Wo')
    (qisoo : Qo≅Qo') (wisoo : Wo≅Wo')
    (hxq : HEq xq xqo) (hyq : HEq yq yqo)
    (hxw : HEq xw xwo) (hyw : HEq yw ywo)
    (hqiso : HEq qiso qisoo) (hwiso : HEq wiso wisoo)
    (raw : Result X Y Q Q' W W' xq yq xw yw qiso wiso) :
    Result Xo Yo Qo Qo' Wo Wo' xqo yqo xwo ywo qisoo wisoo := by
  cases hX
  cases hY
  cases hQ
  cases hQ'
  cases hW
  cases hW'
  cases eq_of_heq hxq
  cases eq_of_heq hyq
  cases eq_of_heq hxw
  cases eq_of_heq hyw
  cases eq_of_heq hqiso
  cases eq_of_heq hwiso
  exact raw

end Feit.TwoProjectionTransportR9
