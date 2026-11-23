import Feit.SchemeAutomorphismNormalizerR8
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic

/-! Closure of literal scheme inclusion squares under the actual generated
group. The same full corrected generator is retained. -/
namespace Feit.SchemeGeneratedNormalizerR8
open CategoryTheory SchemeAutomorphismNormalizerR8
set_option backward.isDefEq.respectTransparency false
universe v u
variable {C : Type u} [Category.{v} C] {U G : C} (i : U ⟶ G)
  {B : Type*} [Group B]

theorem generated_mem (P : Subgroup B) (t : B)
    (a : ↥(P⊔Subgroup.zpowers t)→*CategoryTheory.Aut G)
    (hP : ∀x (hx : x∈P),a ⟨x,Subgroup.mem_sup_left hx⟩∈normalizer i)
    (ht : a ⟨t,Subgroup.mem_sup_right (Subgroup.mem_zpowers t)⟩∈normalizer i)
    (x : ↥(P⊔Subgroup.zpowers t)) : a x∈normalizer i := by
  let S := (normalizer i).comap a
  have hs : P⊔Subgroup.zpowers t≤S.map (P⊔Subgroup.zpowers t).subtype := by
    apply sup_le
    · intro y hy
      exact ⟨⟨y,Subgroup.mem_sup_left hy⟩,hP y hy,rfl⟩
    · apply Subgroup.zpowers_le.mpr
      exact ⟨⟨t,Subgroup.mem_sup_right (Subgroup.mem_zpowers t)⟩,ht,rfl⟩
  obtain ⟨y,hy,he⟩ := hs x.property
  have hxy : y=x := Subtype.ext he
  exact hxy ▸ hy

end Feit.SchemeGeneratedNormalizerR8
