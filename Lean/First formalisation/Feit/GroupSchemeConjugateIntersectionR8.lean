import Feit.GroupSchemeIntersectionR8

/-! Common ambient isomorphisms preserve the actual scheme-theoretic
intersection. This retains the full pullback and its two subgroup projections,
including nonreduced test schemes; it is not an intersection of finite points. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.GroupSchemeConjugateIntersectionR8
open GroupSchemeIntersectionR8
universe u
variable (k : Type u) [Field k]
variable {G G' H J : Grp (Over (Spec (CommRingCat.of k)))}
  (i : H ⟶ G) (j : J ⟶ G) (a : G ≅ G')

private theorem forward_compatibility :
    first k i j ≫ (i ≫ a.hom)=second k i j ≫ (j ≫ a.hom) := by
  rw [←Category.assoc,←Category.assoc]
  exact congrArg (fun f : group k i j ⟶ G => f ≫ a.hom) (inclusion_second k i j)

def forward : group k i j ⟶ group k (i ≫ a.hom) (j ≫ a.hom) :=
  pullback.lift (first k i j) (second k i j) (forward_compatibility k i j a)

theorem forward_first : forward k i j a ≫ first k (i ≫ a.hom) (j ≫ a.hom)=first k i j :=
  pullback.lift_fst _ _ _

theorem forward_second : forward k i j a ≫ second k (i ≫ a.hom) (j ≫ a.hom)=second k i j :=
  pullback.lift_snd _ _ _

private theorem backward_compatibility :
    first k (i ≫ a.hom) (j ≫ a.hom) ≫ i=
      second k (i ≫ a.hom) (j ≫ a.hom) ≫ j := by
  apply (cancel_mono a.hom).mp
  simpa only [GroupSchemeIntersectionR8.inclusion,Category.assoc] using inclusion_second k (i ≫ a.hom) (j ≫ a.hom)

def backward : group k (i ≫ a.hom) (j ≫ a.hom) ⟶ group k i j :=
  pullback.lift (first k (i ≫ a.hom) (j ≫ a.hom))
    (second k (i ≫ a.hom) (j ≫ a.hom)) (backward_compatibility k i j a)

theorem backward_first : backward k i j a ≫ first k i j=first k (i ≫ a.hom) (j ≫ a.hom) :=
  pullback.lift_fst _ _ _

theorem backward_second : backward k i j a ≫ second k i j=second k (i ≫ a.hom) (j ≫ a.hom) :=
  pullback.lift_snd _ _ _

def iso : group k i j ≅ group k (i ≫ a.hom) (j ≫ a.hom) where
  hom := forward k i j a
  inv := backward k i j a
  hom_inv_id := by
    apply pullback.hom_ext
    · change (forward k i j a ≫ backward k i j a) ≫ first k i j=𝟙 _ ≫ first k i j
      rw [Category.assoc,backward_first,forward_first,Category.id_comp]
    · change (forward k i j a ≫ backward k i j a) ≫ second k i j=𝟙 _ ≫ second k i j
      rw [Category.assoc,backward_second,forward_second,Category.id_comp]
  inv_hom_id := by
    apply pullback.hom_ext
    · change (backward k i j a ≫ forward k i j a) ≫ first k (i ≫ a.hom) (j ≫ a.hom)=
        𝟙 _ ≫ first k (i ≫ a.hom) (j ≫ a.hom)
      rw [Category.assoc,forward_first,backward_first,Category.id_comp]
    · change (backward k i j a ≫ forward k i j a) ≫ second k (i ≫ a.hom) (j ≫ a.hom)=
        𝟙 _ ≫ second k (i ≫ a.hom) (j ≫ a.hom)
      rw [Category.assoc,forward_second,backward_second,Category.id_comp]

theorem inclusion_square : inclusion k i j ≫ a.hom=
    (iso k i j a).hom ≫ inclusion k (i ≫ a.hom) (j ≫ a.hom) := by
  change (first k i j ≫ i) ≫ a.hom=
    forward k i j a ≫ (first k (i ≫ a.hom) (j ≫ a.hom) ≫ (i ≫ a.hom))
  rw [←Category.assoc,forward_first,Category.assoc]

end Feit.GroupSchemeConjugateIntersectionR8
