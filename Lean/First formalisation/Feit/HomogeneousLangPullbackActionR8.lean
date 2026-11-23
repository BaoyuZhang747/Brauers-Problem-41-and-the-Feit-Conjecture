import Feit.HomogeneousLangPullbackIsoR8

/-! The actual Lang-scheme action agrees with the literal action on the
categorical pullback of the same diagram. The target map is identified by
both projections, rather than an independently supplied equivariance
equation. This applies in particular to the constructed N times M action. -/

noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.HomogeneousLangPullbackActionR8
open AlgebraicHomogeneousQuotientStatementR8 HomogeneousLangFiberR8
open HomogeneousLangPullbackIsoR8
universe u
variable (k : Type u) [Field k]
variable {G H J : Grp (Over (Spec (CommRingCat.of k)))} {i : H ⟶ G} {j : J ⟶ G}
variable (Q : QuotientData k G H i) (R : QuotientData k G J j)
variable (F : G ⟶ G) (s : H ⟶ J) (hs : i ≫ F = s ≫ j)
variable {Z : Over (Spec (CommRingCat.of k))} (orbit : Z ⟶ Q.quotient ⨯ R.quotient)

def map (a : Q.quotient ⟶ Q.quotient) (b : Z ⟶ Z)
    (c : Q.quotient ⨯ R.quotient ⟶ Q.quotient ⨯ R.quotient)
    (ha : a ≫ graphMap k Q R F s hs = graphMap k Q R F s hs ≫ c)
    (hb : b ≫ orbit = orbit ≫ c) :
    pullback orbit (graphMap k Q R F s hs) ⟶ pullback orbit (graphMap k Q R F s hs) :=
  pullback.lift (pullback.fst orbit (graphMap k Q R F s hs) ≫ b)
    (pullback.snd orbit (graphMap k Q R F s hs) ≫ a) (by
      rw [Category.assoc,hb,←Category.assoc,pullback.condition,
        Category.assoc,←ha,←Category.assoc])

theorem map_first (a : Q.quotient ⟶ Q.quotient) (b : Z ⟶ Z)
    (c : Q.quotient ⨯ R.quotient ⟶ Q.quotient ⨯ R.quotient)
    (ha : a ≫ graphMap k Q R F s hs = graphMap k Q R F s hs ≫ c)
    (hb : b ≫ orbit = orbit ≫ c) :
    map k Q R F s hs orbit a b c ha hb ≫ pullback.fst orbit (graphMap k Q R F s hs) =
      pullback.fst orbit (graphMap k Q R F s hs) ≫ b :=
  pullback.lift_fst _ _ _

theorem map_second (a : Q.quotient ⟶ Q.quotient) (b : Z ⟶ Z)
    (c : Q.quotient ⨯ R.quotient ⟶ Q.quotient ⨯ R.quotient)
    (ha : a ≫ graphMap k Q R F s hs = graphMap k Q R F s hs ≫ c)
    (hb : b ≫ orbit = orbit ≫ c) :
    map k Q R F s hs orbit a b c ha hb ≫ pullback.snd orbit (graphMap k Q R F s hs) =
      pullback.snd orbit (graphMap k Q R F s hs) ≫ a :=
  pullback.lift_snd _ _ _

theorem comparison_map (a : Q.quotient ⟶ Q.quotient) (b : Z ⟶ Z)
    (c : Q.quotient ⨯ R.quotient ⟶ Q.quotient ⨯ R.quotient)
    (ha : a ≫ graphMap k Q R F s hs = graphMap k Q R F s hs ≫ c)
    (hb : b ≫ orbit = orbit ≫ c) :
    HomogeneousLangDiagramActionR8.map k Q R F s hs orbit a b c ha hb ≫
      (comparison k Q R F s hs orbit).hom =
    (comparison k Q R F s hs orbit).hom ≫ map k Q R F s hs orbit a b c ha hb := by
  apply pullback.hom_ext
  · rw [Category.assoc,comparison_first,HomogeneousLangDiagramActionR8.map_toOrbit,
      Category.assoc,map_first,←Category.assoc,comparison_first]
  · rw [Category.assoc,comparison_second,HomogeneousLangDiagramActionR8.map_toQuotient,
      Category.assoc,map_second,←Category.assoc,comparison_second]

variable {B : Type*} [Group B]
variable (a : B →* CategoryTheory.Aut Q.quotient) (b : B →* CategoryTheory.Aut Z)
variable (c : B →* CategoryTheory.Aut (Q.quotient ⨯ R.quotient))
variable (ha : ∀ x, (a x).hom ≫ graphMap k Q R F s hs = graphMap k Q R F s hs ≫ (c x).hom)
variable (hb : ∀ x, (b x).hom ≫ orbit = orbit ≫ (c x).hom)

def action : B →* CategoryTheory.Aut (pullback orbit (graphMap k Q R F s hs)) :=
  (CategoryTheory.Aut.autMulEquivOfIso (comparison k Q R F s hs orbit)).toMonoidHom.comp
    (HomogeneousLangDiagramActionR8.action k Q R F s hs orbit a b c ha hb)

theorem action_equivariant (x : B) :
    (HomogeneousLangDiagramActionR8.action k Q R F s hs orbit a b c ha hb x).hom ≫
      (comparison k Q R F s hs orbit).hom =
    (comparison k Q R F s hs orbit).hom ≫ (action k Q R F s hs orbit a b c ha hb x).hom := by
  change _ = (comparison k Q R F s hs orbit).hom ≫
    ((comparison k Q R F s hs orbit).inv ≫
      (HomogeneousLangDiagramActionR8.action k Q R F s hs orbit a b c ha hb x).hom ≫
        (comparison k Q R F s hs orbit).hom)
  simp only [←Category.assoc,Iso.hom_inv_id,Category.id_comp]

theorem action_hom (x : B) :
    (action k Q R F s hs orbit a b c ha hb x).hom =
      map k Q R F s hs orbit (a x).hom (b x).hom (c x).hom (ha x) (hb x) := by
  apply (cancel_epi (comparison k Q R F s hs orbit).hom).mp
  rw [←action_equivariant]
  exact comparison_map k Q R F s hs orbit (a x).hom (b x).hom (c x).hom (ha x) (hb x)

theorem action_first (x : B) :
    (action k Q R F s hs orbit a b c ha hb x).hom ≫
      pullback.fst orbit (graphMap k Q R F s hs) =
    pullback.fst orbit (graphMap k Q R F s hs) ≫ (b x).hom := by
  rw [action_hom,map_first]

theorem action_second (x : B) :
    (action k Q R F s hs orbit a b c ha hb x).hom ≫
      pullback.snd orbit (graphMap k Q R F s hs) =
    pullback.snd orbit (graphMap k Q R F s hs) ≫ (a x).hom := by
  rw [action_hom,map_second]

end Feit.HomogeneousLangPullbackActionR8
