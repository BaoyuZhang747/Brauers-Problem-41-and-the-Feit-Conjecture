import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Submonoid.Operations

/-! Restrict the original ambient homomorphism using an established square
with the SAME two equivalences. The resulting map has the literal ambient
value, rather than being defined by transporting a homomorphism. -/
noncomputable section
namespace Feit.SubgroupRestrictionSquareR12

variable {X Y M N : Type*} [Group X] [Group Y] [Group M] [Group N]
  (A : Subgroup X) (B : Subgroup Y) (f : X →* Y)
  (eM : M ≃* A) (eG : N ≃* B) (incl : M →* N)
  (h : ∀ g : M, f (eM g).val = (eG (incl g)).val)

include h in
theorem mapsTo (q : A) : f q.val ∈ B := by
  obtain ⟨g, rfl⟩ := eM.surjective q
  rw [h g]
  exact (eG (incl g)).property

def restriction : A →* B :=
  (f.domRestrict A).codRestrict B (mapsTo A B f eM eG incl h)

theorem restriction_value (q : A) :
    (restriction A B f eM eG incl h q).val = f q.val := rfl

theorem restriction_square (g : M) :
    restriction A B f eM eG incl h (eM g) = eG (incl g) :=
  Subtype.ext (h g)

theorem restriction_comp :
    (restriction A B f eM eG incl h).comp eM.toMonoidHom =
      eG.toMonoidHom.comp incl := by
  apply MonoidHom.ext
  exact restriction_square A B f eM eG incl h

theorem restriction_injective (hincl : Function.Injective incl) :
    Function.Injective (restriction A B f eM eG incl h) := by
  intro q q' he
  obtain ⟨g, rfl⟩ := eM.surjective q
  obtain ⟨g', rfl⟩ := eM.surjective q'
  have hv : eG (incl g) = eG (incl g') :=
    (restriction_square A B f eM eG incl h g).symm.trans
      (he.trans (restriction_square A B f eM eG incl h g'))
  exact congrArg eM (hincl (eG.injective hv))

end Feit.SubgroupRestrictionSquareR12
