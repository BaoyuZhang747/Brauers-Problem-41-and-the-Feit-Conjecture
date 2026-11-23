import Feit.ImportedAlgebraicGeometryMorphismsClosedImmersionR6

/-! An actual automorphism of a scheme restricts to a specified closed
schematic image whenever the source morphism is equivariant. The exact
kernel equality is retained; no pointwise density or normalizer premise
is substituted for schematic-image preservation. -/

noncomputable section
open CategoryTheory AlgebraicGeometry
namespace Feit.SchemeImageAutomorphismR8
universe u
variable {X Y V : Scheme.{u}} (f : X ⟶ Y) (j : V ⟶ Y)
variable [IsClosedImmersion j] (hf : f.ker = j.ker)
variable (a : Y ≅ Y) (s : X ≅ X) (hs : f ≫ a.hom = s.hom ≫ f)

include hs in
theorem inverse_square : f ≫ a.inv = s.inv ≫ f := by
  apply (cancel_epi s.hom).mp
  calc
    s.hom ≫ (f ≫ a.inv) = (s.hom ≫ f) ≫ a.inv := (Category.assoc _ _ _).symm
    _ = (f ≫ a.hom) ≫ a.inv := congrArg (fun g => g ≫ a.inv) hs.symm
    _ = f := by simp
    _ = s.hom ≫ (s.inv ≫ f) := by simp

include hf hs in
theorem kernel_le : (j ≫ a.hom).ker ≤ j.ker := by
  let q := IsClosedImmersion.lift j f hf.symm.le
  have hq : q ≫ j = f := IsClosedImmersion.lift_fac j f hf.symm.le
  calc
    (j ≫ a.hom).ker ≤ (q ≫ (j ≫ a.hom)).ker := Scheme.Hom.le_ker_comp q _
    _ = (f ≫ a.hom).ker := congrArg Scheme.Hom.ker (by rw [←Category.assoc,hq])
    _ = (s.hom ≫ f).ker := congrArg Scheme.Hom.ker hs
    _ = f.ker := Scheme.Hom.ker_comp_of_isIso s.hom f
    _ = j.ker := hf

def restriction : V ⟶ V :=
  IsClosedImmersion.lift (j ≫ a.inv) j
    (kernel_le f j hf a.symm s.symm (inverse_square f a s hs))

theorem restriction_square : restriction f j hf a s hs ≫ j = j ≫ a.hom := by
  calc
    restriction f j hf a s hs ≫ j =
        (restriction f j hf a s hs ≫ (j ≫ a.inv)) ≫ a.hom := by simp
    _ = j ≫ a.hom := congrArg (fun g => g ≫ a.hom)
      (IsClosedImmersion.lift_fac (j ≫ a.inv) j
        (kernel_le f j hf a.symm s.symm (inverse_square f a s hs)))

private theorem comp_eq_id (r t : V ⟶ V)
    (hr : r ≫ j = j ≫ a.hom) (ht : t ≫ j = j ≫ a.inv) : r ≫ t = 𝟙 V := by
  apply (cancel_mono j).mp
  calc
    (r ≫ t) ≫ j = r ≫ (j ≫ a.inv) := by rw [Category.assoc,ht]
    _ = (j ≫ a.hom) ≫ a.inv := by rw [←Category.assoc,hr]
    _ = (𝟙 V) ≫ j := by simp

def automorphism : V ≅ V where
  hom := restriction f j hf a s hs
  inv := restriction f j hf a.symm s.symm (inverse_square f a s hs)
  hom_inv_id := comp_eq_id j a _ _ (restriction_square f j hf a s hs)
    (restriction_square f j hf a.symm s.symm (inverse_square f a s hs))
  inv_hom_id := comp_eq_id j a.symm _ _
    (restriction_square f j hf a.symm s.symm (inverse_square f a s hs))
    (restriction_square f j hf a s hs)

theorem automorphism_square :
    (automorphism f j hf a s hs).hom ≫ j = j ≫ a.hom :=
  restriction_square f j hf a s hs

theorem automorphism_unique (b : V ≅ V) (hb : b.hom ≫ j = j ≫ a.hom) :
    b = automorphism f j hf a s hs := by
  apply Iso.ext
  apply (cancel_mono j).mp
  exact hb.trans (automorphism_square f j hf a s hs).symm

end Feit.SchemeImageAutomorphismR8
