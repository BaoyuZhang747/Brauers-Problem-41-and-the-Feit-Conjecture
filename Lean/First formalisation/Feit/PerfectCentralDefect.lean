import Mathlib.GroupTheory.IsPerfect

/-!
# Central defects on perfect groups

This is the elementary perfect-group argument used twice in round08
`red:components` and `red:perfect-chief`. A homomorphism whose pointwise defect
from the identity is central must be the identity. In particular, passing to
a central quotient cannot hide a nontrivial automorphism of a perfect group.
The larger wreath-product and character constructions are not included here.
-/

namespace Feit

variable {G : Type*} [Group G]

/-- Every homomorphism from a perfect group to an abelian group is trivial. -/
theorem perfect_hom_to_abelian_eq_one [Group.IsPerfect G]
    {A : Type*} [Group A] [IsMulCommutative A] (f : G →* A) (g : G) : f g = 1 := by
  let : Group.IsPerfect f.range := Group.IsPerfect.range f
  have h : f.rangeRestrict g = 1 := Subsingleton.elim _ _
  exact congrArg Subtype.val h

/-- A central defect is itself a homomorphism. Centrality is the reason the
usual crossed-homomorphism product becomes an ordinary product. -/
def centralDefectHom (α : G →* G)
    (hcentral : ∀ g, g⁻¹ * α g ∈ Subgroup.center G) : G →* Subgroup.center G where
  toFun g := ⟨g⁻¹ * α g, hcentral g⟩
  map_one' := by
    apply Subtype.ext
    simp
  map_mul' g h := by
    apply Subtype.ext
    change (g * h)⁻¹ * α (g * h) = (g⁻¹ * α g) * (h⁻¹ * α h)
    have hc := (Subgroup.mem_center_iff.mp (hcentral g)) h⁻¹
    calc
      _ = (h⁻¹ * (g⁻¹ * α g)) * α h := by simp only [mul_inv_rev, map_mul, mul_assoc]
      _ = ((g⁻¹ * α g) * h⁻¹) * α h := by rw [hc]
      _ = _ := mul_assoc _ _ _

/-- A homomorphism of a perfect group with central pointwise defect is the
identity. This proves the manuscript's central-defect argument independently
of finiteness, representation choices, and the size of the central subgroup. -/
theorem perfect_hom_eq_self_of_central_defect [Group.IsPerfect G]
    (α : G →* G) (hcentral : ∀ g, g⁻¹ * α g ∈ Subgroup.center G) (g : G) :
    α g = g := by
  have h := perfect_hom_to_abelian_eq_one (centralDefectHom α hcentral) g
  have hd : g⁻¹ * α g = 1 := congrArg Subtype.val h
  exact (inv_mul_eq_one.mp hd).symm

/-- Equality as homomorphisms, with no hidden faithfulness assumption. -/
theorem perfect_hom_eq_id_of_central_defect [Group.IsPerfect G]
    (α : G →* G) (hcentral : ∀ g, g⁻¹ * α g ∈ Subgroup.center G) :
    α = MonoidHom.id G := by
  ext g
  exact perfect_hom_eq_self_of_central_defect α hcentral g

end Feit
