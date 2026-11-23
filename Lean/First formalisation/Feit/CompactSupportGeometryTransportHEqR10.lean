import Feit.CompactSupportGeometryTransportR9

/-! Individual morphism correspondences for the existing equality transports.
No geometric or Euler premise is introduced. -/
noncomputable section
open CategoryTheory
namespace Feit.CompactSupportGeometryTransportHEqR10
open ClassicalCompactSupportInterfaceR8 CompactSupportGeometryTransportR9
variable {K : Type} [Field K] {A : Type} [Group A]

theorem action_hom_heq (X X' : Geometry K) (hX : X=X')
    (a : A →* Aut X.obj) (g : A) :
    HEq (action X X' hX a g).hom (a g).hom := by
  cases hX
  rfl

theorem iso_hom_heq (X Y X' Y' : Geometry K) (hX : X=X') (hY : Y=Y')
    (e : X.obj ≅ Y.obj) : HEq (iso X Y X' Y' hX hY e).hom e.hom := by
  cases hX
  cases hY
  rfl

end Feit.CompactSupportGeometryTransportHEqR10
