import Feit.CompactSupportEquivariantContextR9

/-! Transport actual compact-support geometry data along equality of the
geometries. These small dependent transports introduce no new geometric or
Euler premise. They let concrete callers keep geometry carriers opaque. -/
noncomputable section
open CategoryTheory
namespace Feit.CompactSupportGeometryTransportR9
open ClassicalCompactSupportInterfaceR8
variable {K : Type} [Field K] {A : Type} [Group A]

def action (X X' : Geometry K) (hX : X=X')
    (a : A →* Aut X.obj) : A →* Aut X'.obj := hX ▸ a

def iso (X Y X' Y' : Geometry K) (hX : X=X') (hY : Y=Y')
    (e : X.obj ≅ Y.obj) : X'.obj ≅ Y'.obj := by
  cases hX
  cases hY
  exact e

theorem square (X Y X' Y' : Geometry K) (hX : X=X') (hY : Y=Y')
    (e : X.obj ≅ Y.obj) (a : A →* Aut X.obj) (b : A →* Aut Y.obj)
    (h : ∀ g, (a g).hom ≫ e.hom=e.hom ≫ (b g).hom) :
    ∀ g, (action X X' hX a g).hom ≫ (iso X Y X' Y' hX hY e).hom=
      (iso X Y X' Y' hX hY e).hom ≫ (action Y Y' hY b g).hom := by
  cases hX
  cases hY
  exact h

theorem eulerTrace_eq {p : ℕ} (C : PublishedCompactSupport K p)
    (ell : CoefficientPrime p) (X X' : Geometry K) (hX : X=X')
    (a : A →* Aut X.obj) (g : A) :
    eulerTrace C X ell a g=eulerTrace C X' ell (action X X' hX a) g := by
  cases hX
  rfl

end Feit.CompactSupportGeometryTransportR9
