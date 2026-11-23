import Feit.HomogeneousLangFiberR8
import Mathlib.CategoryTheory.Endomorphism

/-! Actual scheme actions on the literal homogeneous Lang fiber product
from commuting actions on its defining diagram. This is constructive
pullback functoriality. The diagram equalities remain visible here and
must be proved for the concrete translations in a later application.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.HomogeneousLangDiagramActionR8
open AlgebraicHomogeneousQuotientStatementR8 HomogeneousLangFiberR8
universe u
variable (k : Type u) [Field k]
variable {G H J : Grp (Over (Spec (CommRingCat.of k)))} {i : H ⟶ G} {j : J ⟶ G}
variable (Q : QuotientData k G H i) (R : QuotientData k G J j)
variable (F : G ⟶ G) (s : H ⟶ J) (hs : i ≫ F = s ≫ j)
variable {Z : Over (Spec (CommRingCat.of k))} (orbit : Z ⟶ Q.quotient ⨯ R.quotient)

theorem hom_ext (T : Over (Spec (CommRingCat.of k)))
    (a b : T ⟶ locus k Q R F s hs orbit)
    (ha : a ≫ toOrbit k Q R F s hs orbit = b ≫ toOrbit k Q R F s hs orbit)
    (hb : a ≫ toQuotient k Q R F s hs orbit = b ≫ toQuotient k Q R F s hs orbit) : a=b := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · exact congrArg (fun f => f.left) ha
  · exact congrArg (fun f => f.left) hb

def map (a : Q.quotient ⟶ Q.quotient) (b : Z ⟶ Z)
    (c : Q.quotient ⨯ R.quotient ⟶ Q.quotient ⨯ R.quotient)
    (ha : a ≫ graphMap k Q R F s hs = graphMap k Q R F s hs ≫ c)
    (hb : b ≫ orbit = orbit ≫ c) : locus k Q R F s hs orbit ⟶ locus k Q R F s hs orbit :=
  lift k Q R F s hs orbit _ (toOrbit k Q R F s hs orbit ≫ b)
    (toQuotient k Q R F s hs orbit ≫ a) (by
      rw [Category.assoc,hb,← Category.assoc,square,Category.assoc,
        ← ha,← Category.assoc])

theorem map_toOrbit (a : Q.quotient ⟶ Q.quotient) (b : Z ⟶ Z)
    (c : Q.quotient ⨯ R.quotient ⟶ Q.quotient ⨯ R.quotient)
    (ha : a ≫ graphMap k Q R F s hs = graphMap k Q R F s hs ≫ c)
    (hb : b ≫ orbit = orbit ≫ c) :
    map k Q R F s hs orbit a b c ha hb ≫ toOrbit k Q R F s hs orbit =
      toOrbit k Q R F s hs orbit ≫ b :=
  lift_toOrbit k Q R F s hs orbit _ _ _ _

theorem map_toQuotient (a : Q.quotient ⟶ Q.quotient) (b : Z ⟶ Z)
    (c : Q.quotient ⨯ R.quotient ⟶ Q.quotient ⨯ R.quotient)
    (ha : a ≫ graphMap k Q R F s hs = graphMap k Q R F s hs ≫ c)
    (hb : b ≫ orbit = orbit ≫ c) :
    map k Q R F s hs orbit a b c ha hb ≫ toQuotient k Q R F s hs orbit =
      toQuotient k Q R F s hs orbit ≫ a :=
  lift_toQuotient k Q R F s hs orbit _ _ _ _

private theorem inverse_square {X Y : Over (Spec (CommRingCat.of k))}
    (a : CategoryTheory.Aut X) (b : CategoryTheory.Aut Y) (f : X ⟶ Y)
    (h : a.hom ≫ f = f ≫ b.hom) : a.inv ≫ f = f ≫ b.inv := by
  calc
    a.inv ≫ f = (a.inv ≫ (f ≫ b.hom)) ≫ b.inv := by
      simp only [Category.assoc,b.hom_inv_id,Category.comp_id]
    _ = (a.inv ≫ (a.hom ≫ f)) ≫ b.inv := by rw [h]
    _ = f ≫ b.inv := by
      simp only [← Category.assoc,a.inv_hom_id,Category.id_comp]

def automorphism (a : CategoryTheory.Aut Q.quotient) (b : CategoryTheory.Aut Z)
    (c : CategoryTheory.Aut (Q.quotient ⨯ R.quotient))
    (ha : a.hom ≫ graphMap k Q R F s hs = graphMap k Q R F s hs ≫ c.hom)
    (hb : b.hom ≫ orbit = orbit ≫ c.hom) : CategoryTheory.Aut (locus k Q R F s hs orbit) where
  hom := map k Q R F s hs orbit a.hom b.hom c.hom ha hb
  inv := map k Q R F s hs orbit a.inv b.inv c.inv
    (inverse_square k a c _ ha) (inverse_square k b c _ hb)
  hom_inv_id := by
    apply hom_ext k Q R F s hs orbit
    · rw [Category.assoc,map_toOrbit,← Category.assoc,map_toOrbit,
        Category.assoc,b.hom_inv_id,Category.comp_id,Category.id_comp]
    · rw [Category.assoc,map_toQuotient,← Category.assoc,map_toQuotient,
        Category.assoc,a.hom_inv_id,Category.comp_id,Category.id_comp]
  inv_hom_id := by
    apply hom_ext k Q R F s hs orbit
    · rw [Category.assoc,map_toOrbit,← Category.assoc,map_toOrbit,
        Category.assoc,b.inv_hom_id,Category.comp_id,Category.id_comp]
    · rw [Category.assoc,map_toQuotient,← Category.assoc,map_toQuotient,
        Category.assoc,a.inv_hom_id,Category.comp_id,Category.id_comp]

variable {A : Type*} [Group A]
variable (a : A →* CategoryTheory.Aut Q.quotient) (b : A →* CategoryTheory.Aut Z)
variable (c : A →* CategoryTheory.Aut (Q.quotient ⨯ R.quotient))
variable (ha : ∀ t, (a t).hom ≫ graphMap k Q R F s hs = graphMap k Q R F s hs ≫ (c t).hom)
variable (hb : ∀ t, (b t).hom ≫ orbit = orbit ≫ (c t).hom)

def action : A →* CategoryTheory.Aut (locus k Q R F s hs orbit) where
  toFun t := automorphism k Q R F s hs orbit (a t) (b t) (c t) (ha t) (hb t)
  map_one' := by
    apply CategoryTheory.Aut.ext
    apply hom_ext k Q R F s hs orbit
    · change map k Q R F s hs orbit (a 1).hom (b 1).hom (c 1).hom (ha 1) (hb 1) ≫ _ = _
      rw [map_toOrbit,map_one]
      change toOrbit k Q R F s hs orbit ≫ 𝟙 Z = 𝟙 _ ≫ toOrbit k Q R F s hs orbit
      rw [Category.comp_id,Category.id_comp]
    · change map k Q R F s hs orbit (a 1).hom (b 1).hom (c 1).hom (ha 1) (hb 1) ≫ _ = _
      rw [map_toQuotient,map_one]
      change toQuotient k Q R F s hs orbit ≫ 𝟙 Q.quotient = 𝟙 _ ≫ toQuotient k Q R F s hs orbit
      rw [Category.comp_id,Category.id_comp]
  map_mul' x y := by
    apply CategoryTheory.Aut.ext
    apply hom_ext k Q R F s hs orbit
    · change map k Q R F s hs orbit (a (x*y)).hom (b (x*y)).hom (c (x*y)).hom (ha (x*y)) (hb (x*y)) ≫ _ =
        (map k Q R F s hs orbit (a y).hom (b y).hom (c y).hom (ha y) (hb y) ≫
          map k Q R F s hs orbit (a x).hom (b x).hom (c x).hom (ha x) (hb x)) ≫ _
      simp only [Category.assoc,map_toOrbit]
      simp only [← Category.assoc,map_toOrbit,map_mul,
        CategoryTheory.Aut.Aut_mul_def]
      change _ ≫ (_ ≫ _) = (_ ≫ _) ≫ _
      exact (Category.assoc _ _ _).symm
    · change map k Q R F s hs orbit (a (x*y)).hom (b (x*y)).hom (c (x*y)).hom (ha (x*y)) (hb (x*y)) ≫ _ =
        (map k Q R F s hs orbit (a y).hom (b y).hom (c y).hom (ha y) (hb y) ≫
          map k Q R F s hs orbit (a x).hom (b x).hom (c x).hom (ha x) (hb x)) ≫ _
      simp only [Category.assoc,map_toQuotient]
      simp only [← Category.assoc,map_toQuotient,map_mul,
        CategoryTheory.Aut.Aut_mul_def]
      change _ ≫ (_ ≫ _) = (_ ≫ _) ≫ _
      exact (Category.assoc _ _ _).symm

theorem action_toQuotient (t : A) :
    (action k Q R F s hs orbit a b c ha hb t).hom ≫ toQuotient k Q R F s hs orbit =
      toQuotient k Q R F s hs orbit ≫ (a t).hom :=
  map_toQuotient k Q R F s hs orbit (a t).hom (b t).hom (c t).hom (ha t) (hb t)

theorem action_toOrbit (t : A) :
    (action k Q R F s hs orbit a b c ha hb t).hom ≫ toOrbit k Q R F s hs orbit =
      toOrbit k Q R F s hs orbit ≫ (b t).hom :=
  map_toOrbit k Q R F s hs orbit (a t).hom (b t).hom (c t).hom (ha t) (hb t)

end Feit.HomogeneousLangDiagramActionR8
