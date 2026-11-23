import Feit.SchemeAutomorphismNormalizerR8

/-! Restriction along a genuine monomorphism is unique, hence the already
constructed compatible automorphisms form an actual group action on the
subobject. No coherence of chosen lifts is assumed. -/
noncomputable section
namespace Feit.SchemeAutomorphismRestrictionR8
open CategoryTheory SchemeAutomorphismNormalizerR8
set_option backward.isDefEq.respectTransparency false
universe v u
variable {C : Type u} [Category.{v} C] {U G : C} (i : U ⟶ G) [Mono i]

def restriction (a : normalizer i) : CategoryTheory.Aut U := Classical.choose a.property

theorem restriction_square (a : normalizer i) :
    i ≫ a.val.hom=(restriction i a).hom ≫ i := Classical.choose_spec a.property

theorem restriction_unique (a : normalizer i) (b : CategoryTheory.Aut U)
    (hb : i ≫ a.val.hom=b.hom ≫ i) : restriction i a=b := by
  apply CategoryTheory.Aut.ext
  apply (cancel_mono i).mp
  exact (restriction_square i a).symm.trans hb

def restrictionHom : normalizer i →* CategoryTheory.Aut U where
  toFun := restriction i
  map_one' := restriction_unique i 1 1 (by
    change i ≫ 𝟙 G=𝟙 U ≫ i
    rw [Category.comp_id,Category.id_comp])
  map_mul' a b := restriction_unique i (a*b) (restriction i a*restriction i b) (by
    change i ≫ (b.val.hom ≫ a.val.hom)=
      ((restriction i b).hom ≫ (restriction i a).hom) ≫ i
    rw [←Category.assoc,restriction_square,Category.assoc,restriction_square,←Category.assoc])

variable {B : Type*} [Group B]

def action (a : B→*CategoryTheory.Aut G) (ha : ∀b,a b∈normalizer i) :
    B→*CategoryTheory.Aut U :=
  (restrictionHom i).comp (a.codRestrict (normalizer i) ha)

theorem action_square (a : B→*CategoryTheory.Aut G) (ha : ∀b,a b∈normalizer i) (b : B) :
    i ≫ (a b).hom=(action i a ha b).hom ≫ i :=
  restriction_square i ⟨a b,ha b⟩

end Feit.SchemeAutomorphismRestrictionR8
