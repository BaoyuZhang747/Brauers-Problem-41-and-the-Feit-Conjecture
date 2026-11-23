import Mathlib.CategoryTheory.Endomorphism
import Mathlib.Algebra.Group.Subgroup.Basic

/-! The actual compatible automorphisms of a specified morphism form a
subgroup. This is used for closure of already constructed scheme squares;
it adds neither an existence hypothesis nor a geometric interpretation. -/
namespace Feit.SchemeAutomorphismNormalizerR8
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
universe v u
variable {C : Type u} [Category.{v} C] {U G : C} (i : U ⟶ G)

def normalizer : Subgroup (CategoryTheory.Aut G) where
  carrier := {a | ∃ b : CategoryTheory.Aut U,i ≫ a.hom=b.hom ≫ i}
  one_mem' := ⟨1,by
    change i ≫ 𝟙 G=𝟙 U ≫ i
    rw [Category.comp_id,Category.id_comp]⟩
  mul_mem' := by
    rintro a c ⟨b,hb⟩ ⟨d,hd⟩
    refine ⟨b*d,?_⟩
    change i ≫ (c.hom ≫ a.hom)=(d.hom ≫ b.hom) ≫ i
    rw [←Category.assoc,hd,Category.assoc,hb,←Category.assoc]
  inv_mem' := by
    rintro a ⟨b,hb⟩
    refine ⟨b⁻¹,?_⟩
    change i ≫ a.inv=b.inv ≫ i
    calc
      i ≫ a.inv=((b.inv ≫ b.hom) ≫ i) ≫ a.inv := by
        rw [b.inv_hom_id,Category.id_comp]
      _=b.inv ≫ ((b.hom ≫ i) ≫ a.inv) := by simp only [Category.assoc]
      _=b.inv ≫ ((i ≫ a.hom) ≫ a.inv) := by rw [hb]
      _=b.inv ≫ i := by rw [Category.assoc,a.hom_inv_id,Category.comp_id]

theorem mem_normalizer (a : CategoryTheory.Aut G) :
    a∈normalizer i ↔ ∃b : CategoryTheory.Aut U,i ≫ a.hom=b.hom ≫ i := Iff.rfl

theorem map_le {H : Type*} [Group H] (action : H→*CategoryTheory.Aut G)
    (S : Subgroup H) (hS : ∀s∈S,action s∈normalizer i) :
    S.map action≤normalizer i := by
  rintro a ⟨s,hs,rfl⟩
  exact hS s hs

theorem generated_le {H : Type*} [Group H] (action : H→*CategoryTheory.Aut G)
    (S : Set H) (hS : ∀s∈S,action s∈normalizer i) :
    Subgroup.closure S≤(normalizer i).comap action :=
  (Subgroup.closure_le _).mpr hS

end Feit.SchemeAutomorphismNormalizerR8
