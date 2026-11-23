import Feit.GroupSchemeIntersectionR8
import Feit.HomogeneousQuotientAutomorphismsR8

/-! A genuine ambient automorphism preserving two specified subgroup
schemes induces an automorphism of their full scheme-theoretic intersection.
All squares are equations of group-scheme maps, on the actual pullback. -/

noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.GroupSchemeIntersectionCovarianceR8
open GroupSchemeIntersectionR8
universe u
variable (k : Type u) [Field k]
variable {G H J : Grp (Over (Spec (CommRingCat.of k)))} (i : H ⟶ G) (j : J ⟶ G)
variable (a : G ⟶ G) (s : H ⟶ H) (t : J ⟶ J)
variable (hs : i ≫ a = s ≫ i) (ht : j ≫ a = t ≫ j)

include hs ht in
private theorem compatibility : (first k i j ≫ s) ≫ i = (second k i j ≫ t) ≫ j := by
  have hi : first k i j ≫ i = second k i j ≫ j := inclusion_second k i j
  rw [Category.assoc,←hs,←Category.assoc,hi,
    Category.assoc,ht,←Category.assoc]

def map : group k i j ⟶ group k i j :=
  pullback.lift (first k i j ≫ s) (second k i j ≫ t) (compatibility k i j a s t hs ht)

theorem map_first : map k i j a s t hs ht ≫ first k i j = first k i j ≫ s :=
  pullback.lift_fst _ _ _

theorem map_second : map k i j a s t hs ht ≫ second k i j = second k i j ≫ t :=
  pullback.lift_snd _ _ _

theorem map_square : inclusion k i j ≫ a = map k i j a s t hs ht ≫ inclusion k i j := by
  change (first k i j ≫ i) ≫ a = map k i j a s t hs ht ≫ (first k i j ≫ i)
  rw [Category.assoc,hs,←Category.assoc,←map_first,Category.assoc]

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

def automorphism (a : CategoryTheory.Aut G) (s : CategoryTheory.Aut H)
    (t : CategoryTheory.Aut J) (hs : i ≫ a.hom = s.hom ≫ i)
    (ht : j ≫ a.hom = t.hom ≫ j) : CategoryTheory.Aut (group k i j) where
  hom := map k i j a.hom s.hom t.hom hs ht
  inv := map k i j a.inv s.inv t.inv
    (HomogeneousQuotientAutomorphismsR8.inverse_square k a s hs)
    (HomogeneousQuotientAutomorphismsR8.inverse_square k a t ht)
  hom_inv_id := comp_eq_id k i j _ _ s.hom s.inv t.hom t.inv
    (map_first k i j a.hom s.hom t.hom hs ht)
    (map_first k i j a.inv s.inv t.inv _ _)
    (map_second k i j a.hom s.hom t.hom hs ht)
    (map_second k i j a.inv s.inv t.inv _ _)
    s.hom_inv_id t.hom_inv_id
  inv_hom_id := comp_eq_id k i j _ _ s.inv s.hom t.inv t.hom
    (map_first k i j a.inv s.inv t.inv _ _)
    (map_first k i j a.hom s.hom t.hom hs ht)
    (map_second k i j a.inv s.inv t.inv _ _)
    (map_second k i j a.hom s.hom t.hom hs ht)
    s.inv_hom_id t.inv_hom_id

theorem automorphism_square (a : CategoryTheory.Aut G) (s : CategoryTheory.Aut H)
    (t : CategoryTheory.Aut J) (hs : i ≫ a.hom = s.hom ≫ i)
    (ht : j ≫ a.hom = t.hom ≫ j) :
    inclusion k i j ≫ a.hom = (automorphism k i j a s t hs ht).hom ≫ inclusion k i j :=
  map_square k i j a.hom s.hom t.hom hs ht

end Feit.GroupSchemeIntersectionCovarianceR8
