import Feit.GroupSchemeIntersectionR8
import Feit.HomogeneousQuotientTranslationsR8

/-! Actual conjugation squares on two subgroup schemes induce the SAME
conjugation square on their scheme-theoretic intersection. The intersection
automorphism is constructed by the group pullback universal property.
No reduced-point detection or independently chosen intersection action is used.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.GroupSchemeIntersectionNormalizerR8
open AlgebraicSchemeActionR8 HomogeneousQuotientTranslationsR8
open GroupSchemeIntersectionR8
universe u
variable (k : Type u) [Field k]
variable {G H J : Grp (Over (Spec (CommRingCat.of k)))} (i : H ⟶ G) (j : J ⟶ G)
variable (b : base k ⟶ G.X) (s : H ⟶ H) (t : J ⟶ J)
variable (hs : Normalizes k (i:=i) b s) (ht : Normalizes k (i:=j) b t)

include hs ht in
private theorem compatibility : (first k i j ≫ s) ≫ i = (second k i j ≫ t) ≫ j := by
  apply Grp.hom_ext
  change (((first k i j).hom.hom ≫ s.hom.hom) ≫ i.hom.hom) =
    (((second k i j).hom.hom ≫ t.hom.hom) ≫ j.hom.hom)
  rw [normalizes_point k b s hs,normalizes_point k b t ht]
  exact congrArg (fun f => (baseMap k (group k i j).X ≫ b) * f *
      (baseMap k (group k i j).X ≫ b)⁻¹)
    (congrArg (fun f : group k i j ⟶ G => f.hom.hom) (inclusion_second k i j))

def map : group k i j ⟶ group k i j :=
  pullback.lift (first k i j ≫ s) (second k i j ≫ t) (compatibility k i j b s t hs ht)

theorem map_first : map k i j b s t hs ht ≫ first k i j = first k i j ≫ s :=
  pullback.lift_fst _ _ _

theorem map_second : map k i j b s t hs ht ≫ second k i j = second k i j ≫ t :=
  pullback.lift_snd _ _ _

theorem map_normalizes : Normalizes k (i:=inclusion k i j) b (map k i j b s t hs ht) := by
  have he := congrArg (fun f : group k i j ⟶ H => f.hom.hom)
    (map_first k i j b s t hs ht)
  simp only [Grp.comp_hom_hom] at he
  change (map k i j b s t hs ht).hom.hom ≫
    ((first k i j).hom.hom ≫ i.hom.hom) = _
  rw [←Category.assoc,he]
  exact normalizes_point k b s hs (group k i j).X (first k i j).hom.hom

private theorem comp_eq_id (a₁ a₂ : group k i j ⟶ group k i j)
    (s₁ s₂ : H ⟶ H) (t₁ t₂ : J ⟶ J)
    (hf₁ : a₁ ≫ first k i j=first k i j ≫ s₁)
    (hf₂ : a₂ ≫ first k i j=first k i j ≫ s₂)
    (hg₁ : a₁ ≫ second k i j=second k i j ≫ t₁)
    (hg₂ : a₂ ≫ second k i j=second k i j ≫ t₂)
    (hs₀ : s₁ ≫ s₂=𝟙 H) (ht₀ : t₁ ≫ t₂=𝟙 J) : a₁ ≫ a₂=𝟙 (group k i j) := by
  apply pullback.hom_ext
  · change (a₁ ≫ a₂) ≫ first k i j=𝟙 _ ≫ first k i j
    rw [Category.assoc,hf₂,←Category.assoc,hf₁,Category.assoc,hs₀,
      Category.comp_id,Category.id_comp]
  · change (a₁ ≫ a₂) ≫ second k i j=𝟙 _ ≫ second k i j
    rw [Category.assoc,hg₂,←Category.assoc,hg₁,Category.assoc,ht₀,
      Category.comp_id,Category.id_comp]

def automorphism (s : CategoryTheory.Aut H) (t : CategoryTheory.Aut J)
    (hs : Normalizes k (i:=i) b s.hom) (ht : Normalizes k (i:=j) b t.hom) :
    CategoryTheory.Aut (group k i j) where
  hom := map k i j b s.hom t.hom hs ht
  inv := map k i j b⁻¹ s.inv t.inv (normalizes_inv k b s hs) (normalizes_inv k b t ht)
  hom_inv_id := comp_eq_id k i j _ _ s.hom s.inv t.hom t.inv
    (map_first k i j b s.hom t.hom hs ht)
    (map_first k i j b⁻¹ s.inv t.inv (normalizes_inv k b s hs) (normalizes_inv k b t ht))
    (map_second k i j b s.hom t.hom hs ht)
    (map_second k i j b⁻¹ s.inv t.inv (normalizes_inv k b s hs) (normalizes_inv k b t ht))
    s.hom_inv_id t.hom_inv_id
  inv_hom_id := comp_eq_id k i j _ _ s.inv s.hom t.inv t.hom
    (map_first k i j b⁻¹ s.inv t.inv (normalizes_inv k b s hs) (normalizes_inv k b t ht))
    (map_first k i j b s.hom t.hom hs ht)
    (map_second k i j b⁻¹ s.inv t.inv (normalizes_inv k b s hs) (normalizes_inv k b t ht))
    (map_second k i j b s.hom t.hom hs ht)
    s.inv_hom_id t.inv_hom_id

theorem automorphism_normalizes (s : CategoryTheory.Aut H) (t : CategoryTheory.Aut J)
    (hs : Normalizes k (i:=i) b s.hom) (ht : Normalizes k (i:=j) b t.hom) :
    Normalizes k (i:=inclusion k i j) b (automorphism k i j b s t hs ht).hom :=
  map_normalizes k i j b s.hom t.hom hs ht

end Feit.GroupSchemeIntersectionNormalizerR8
