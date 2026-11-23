import Feit.SchemeAutomorphismNormalizerR8

/-! Transport of an actual automorphism square through a fixed ambient
coordinate isomorphism. The same restricted automorphism is retained. -/
namespace Feit.SchemeConjugateNormalizerR8
open CategoryTheory SchemeAutomorphismNormalizerR8
set_option backward.isDefEq.respectTransparency false
universe v u
variable {C : Type u} [Category.{v} C] {U G : C} (i : U ⟶ G)
  (H : CategoryTheory.Aut G)

theorem conjugation_square (a : CategoryTheory.Aut G) (b : CategoryTheory.Aut U)
    (h : i ≫ a.hom=b.hom ≫ i) :
    (i ≫ H.hom) ≫ (H*a*H⁻¹).hom=b.hom ≫ (i ≫ H.hom) := by
  change (i ≫ H.hom) ≫ (H.inv ≫ (a.hom ≫ H.hom))=_
  simp only [Category.assoc]
  rw [H.hom_inv_id_assoc,←Category.assoc,h,Category.assoc]

theorem conjugation_mem (a : CategoryTheory.Aut G) (ha : a∈normalizer i) :
    H*a*H⁻¹∈normalizer (i ≫ H.hom) := by
  obtain ⟨b,hb⟩ := ha
  exact ⟨b,conjugation_square i H a b hb⟩

end Feit.SchemeConjugateNormalizerR8
