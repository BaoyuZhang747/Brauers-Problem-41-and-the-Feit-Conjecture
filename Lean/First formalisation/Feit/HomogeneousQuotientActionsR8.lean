import Feit.AlgebraicSchemeActionR8
import Feit.HomogeneousQuotientFiberR8

/-! Actual homogeneous-quotient actions and their full identity stabilizers.
This is input-free reuse of genuine QuotientData, without consuming the
proposed reduced-orbit Statement. Product actions are actual scheme maps,
with action laws over every test scheme.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.HomogeneousQuotientActionsR8
open AlgebraicSchemeActionR8 AlgebraicHomogeneousQuotientStatementR8
open HomogeneousQuotientFiberR8
universe u
variable (k : Type u) [Field k]
variable {G H : Grp (Over (Spec (CommRingCat.of k)))} {i : H ⟶ G}

def quotientAction (Q : QuotientData k G H i) : Action k G Q.quotient where
  action := Q.action
  one := Q.action_one
  mul := Q.action_mul

def identityCoset (Q : QuotientData k G H i) : base k ⟶ Q.quotient :=
  (1 : base k ⟶ G.X) ≫ Q.quotientMap

theorem identityCoset_baseMap (Q : QuotientData k G H i)
    (T : Over (Spec (CommRingCat.of k))) :
    baseMap k T ≫ identityCoset k Q = (1 : T ⟶ G.X) ≫ Q.quotientMap := by
  simp only [identityCoset, MonObj.comp_one_assoc]

theorem quotientAction_identity (Q : QuotientData k G H i)
    (T : Over (Spec (CommRingCat.of k))) (g : T ⟶ G.X) :
    prod.lift g (baseMap k T ≫ identityCoset k Q) ≫ (quotientAction k Q).action =
      g ≫ Q.quotientMap := by
  rw [identityCoset_baseMap]
  exact (Q.action_quotientMap T g 1).symm.trans (by rw [mul_one])

theorem quotientAction_orbitMap (Q : QuotientData k G H i) :
    orbitMap k (quotientAction k Q) (identityCoset k Q) = Q.quotientMap := by
  exact (quotientAction_identity k Q G.X (𝟙 G.X)).trans (Category.id_comp _)

/-- The original closed subgroup, including nonreduced structure, is the
full stabilizer. Uniqueness is actual categorical monicity of its inclusion. -/
theorem quotientAction_fullStabilizer (Q : QuotientData k G H i)
    (hi : IsClosedImmersion i.hom.hom.left) :
    IsFullStabilizer k (quotientAction k Q) (identityCoset k Q) i := by
  letI := hi
  letI : Mono i.hom.hom := Over.mono_of_mono_left i.hom.hom
  intro T g
  rw [quotientAction_identity, identityCoset_baseMap, identity_fiber_iff]
  constructor
  · rintro ⟨h,hh⟩
    refine ⟨h,hh,?_⟩
    intro h' hh'
    exact (cancel_mono i.hom.hom).mp (hh'.trans hh.symm)
  · rintro ⟨h,hh,_⟩
    exact ⟨h,hh⟩

/-- Diagonal action on an actual product of schemes. -/
def productAction {X Y : Over (Spec (CommRingCat.of k))}
    (a : Action k G X) (b : Action k G Y) : Action k G (X ⨯ Y) where
  action := prod.lift
    (prod.lift prod.fst (prod.snd ≫ prod.fst) ≫ a.action)
    (prod.lift prod.fst (prod.snd ≫ prod.snd) ≫ b.action)
  one := by
    intro T x
    apply prod.hom_ext
    · simpa only [Category.assoc, prod.lift_fst, prod.lift_snd,
        prod.lift_fst_assoc, prod.lift_snd_assoc, prod.comp_lift, prod.comp_lift_assoc] using a.one T (x ≫ prod.fst)
    · simpa only [Category.assoc, prod.lift_fst, prod.lift_snd,
        prod.lift_fst_assoc, prod.lift_snd_assoc, prod.comp_lift, prod.comp_lift_assoc] using b.one T (x ≫ prod.snd)
  mul := by
    intro T g g' x
    apply prod.hom_ext
    · simpa only [Category.assoc, prod.lift_fst, prod.lift_snd,
        prod.lift_fst_assoc, prod.lift_snd_assoc, prod.comp_lift, prod.comp_lift_assoc] using a.mul T g g' (x ≫ prod.fst)
    · simpa only [Category.assoc, prod.lift_fst, prod.lift_snd,
        prod.lift_fst_assoc, prod.lift_snd_assoc, prod.comp_lift, prod.comp_lift_assoc] using b.mul T g g' (x ≫ prod.snd)

theorem productAction_orbitMap {X Y : Over (Spec (CommRingCat.of k))}
    (a : Action k G X) (b : Action k G Y) (o : base k ⟶ X) (o' : base k ⟶ Y) :
    orbitMap k (productAction k a b) (prod.lift o o') =
      prod.lift (orbitMap k a o) (orbitMap k b o') := by
  apply prod.hom_ext <;>
    simp only [orbitMap, productAction, Category.assoc, prod.lift_fst, prod.lift_snd,
      prod.lift_fst_assoc, prod.lift_snd_assoc, prod.comp_lift, prod.comp_lift_assoc]

end Feit.HomogeneousQuotientActionsR8
