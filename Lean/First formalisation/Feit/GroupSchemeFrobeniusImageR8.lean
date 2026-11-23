import Feit.GroupSchemeImageAutomorphismR8

/-! Actual automorphisms commuting with a group-scheme endomorphism and
preserving its specified source subgroup act on the specified schematic
image. The image is supplied by a literal equality of ideal-sheaf kernels;
its restriction square is proved, not postulated. -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.GroupSchemeFrobeniusImageR8
universe u
variable (k : Type u) [Field k]
variable {G H V : Grp (Over (Spec (CommRingCat.of k)))}
variable (i : H ⟶ G) (j : V ⟶ G) (F : G ⟶ G)
variable [IsClosedImmersion j.hom.hom.left]
variable (hImage : (i ≫ F).hom.hom.left.ker = j.hom.hom.left.ker)

private theorem composite_square (a : G ≅ G) (s : H ≅ H)
    (hs : i ≫ a.hom = s.hom ≫ i) (hc : a.hom ≫ F = F ≫ a.hom) :
    (i ≫ F) ≫ a.hom = s.hom ≫ (i ≫ F) := by
  calc
    (i ≫ F) ≫ a.hom = i ≫ (F ≫ a.hom) := Category.assoc _ _ _
    _ = i ≫ (a.hom ≫ F) := congrArg (fun g => i ≫ g) hc.symm
    _ = (s.hom ≫ i) ≫ F := by rw [←Category.assoc,hs]
    _ = s.hom ≫ (i ≫ F) := Category.assoc _ _ _

def automorphism (a : G ≅ G) (s : H ≅ H)
    (hs : i ≫ a.hom = s.hom ≫ i) (hc : a.hom ≫ F = F ≫ a.hom) : V ≅ V :=
  GroupSchemeImageAutomorphismR8.automorphism k (i ≫ F) j hImage a s
    (composite_square k i F a s hs hc)

theorem automorphism_square (a : G ≅ G) (s : H ≅ H)
    (hs : i ≫ a.hom = s.hom ≫ i) (hc : a.hom ≫ F = F ≫ a.hom) :
    j ≫ a.hom = (automorphism k i j F hImage a s hs hc).hom ≫ j :=
  (GroupSchemeImageAutomorphismR8.automorphism_square k (i ≫ F) j hImage a s
    (composite_square k i F a s hs hc)).symm

variable {B : Type*} [Group B]

def action (a : B →* CategoryTheory.Aut G) (s : B → CategoryTheory.Aut H)
    (hs : ∀ b, i ≫ (a b).hom = (s b).hom ≫ i)
    (hc : ∀ b, (a b).hom ≫ F = F ≫ (a b).hom) : B →* CategoryTheory.Aut V :=
  GroupSchemeImageAutomorphismR8.action k (i ≫ F) j hImage a s
    (fun b => composite_square k i F (a b) (s b) (hs b) (hc b))

theorem action_square (a : B →* CategoryTheory.Aut G) (s : B → CategoryTheory.Aut H)
    (hs : ∀ b, i ≫ (a b).hom = (s b).hom ≫ i)
    (hc : ∀ b, (a b).hom ≫ F = F ≫ (a b).hom) (b : B) :
    j ≫ (a b).hom = (action k i j F hImage a s hs hc b).hom ≫ j :=
  GroupSchemeImageAutomorphismR8.action_square k (i ≫ F) j hImage a s
    (fun b => composite_square k i F (a b) (s b) (hs b) (hc b)) b

end Feit.GroupSchemeFrobeniusImageR8
