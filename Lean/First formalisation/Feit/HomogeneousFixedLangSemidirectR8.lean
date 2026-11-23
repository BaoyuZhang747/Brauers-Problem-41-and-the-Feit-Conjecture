import Feit.GroupSchemeFixedPointActionR8
import Feit.HomogeneousLangSemidirectActionR8
import Feit.HomogeneousLangImageActionR8

/-! The full affine action on the Lang locus for the actual rational
fixed group semidirect the commuting ambient automorphisms. The fixed
point covariance and target radical action are derived, not assumed. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.HomogeneousFixedLangSemidirectR8
open AlgebraicSchemeActionR8 AlgebraicHomogeneousQuotientStatementR8
open HomogeneousLangFiberR8 GroupSchemeFixedPointActionR8
variable (k : Type) [Field k]
variable {G H J : Grp (Over (Spec (CommRingCat.of k)))} (i : H ⟶ G) (j : J ⟶ G)
variable [IsClosedImmersion j.hom.hom.left]
variable (Q : QuotientData k G H i) (R : QuotientData k G J j)
variable (W : QuotientData k G (GroupSchemeIntersectionR8.group k i j)
  (GroupSchemeIntersectionR8.inclusion k i j))
variable (orbit : W.quotient ⟶ Q.quotient ⨯ R.quotient)
variable (ho : W.quotientMap ≫ orbit=prod.lift Q.quotientMap R.quotientMap)
variable (F : End G) (u : H ⟶ J) (hu : i ≫ F=u ≫ j)
variable (hImage : (i ≫ F).hom.hom.left.ker=j.hom.hom.left.ker)
variable {B : Type} [Group B] (c : B →* Aut G)
variable (s : B → Aut H) (hs : ∀b,i ≫ (c b).hom=(s b).hom ≫ i)
variable (hcF : ∀b,(c b).hom ≫ F=F ≫ (c b).hom)

abbrev Delta := fixedPoints k F ⋊[fixedAction k c F hcF] B

def action : Delta k F c hcF →* Aut (locus k Q R F u hu orbit) :=
  HomogeneousLangSemidirectActionR8.action k i j Q R W orbit ho F u hu
    (inclusion k F) c s
    (HomogeneousLangImageActionR8.targetRestriction k i j F hImage c s hs hcF)
    hs (HomogeneousLangImageActionR8.target_square k i j F hImage c s hs hcF)
    (fixedAction k c F hcF) (inclusion_covariance k c F hcF)
    (inclusion_fixed k F) hcF

theorem action_on_lift (x : Delta k F c hcF) (T : Over (Spec (CommRingCat.of k)))
    (y : T ⟶ locus k Q R F u hu orbit) (g : T ⟶ G.X)
    (hy : y ≫ toQuotient k Q R F u hu orbit=g ≫ Q.quotientMap) :
    (y ≫ (action k i j Q R W orbit ho F u hu hImage c s hs hcF x).hom) ≫
      toQuotient k Q R F u hu orbit =
      ((baseMap k T ≫ inclusion k F x.left)*(g ≫ (c x.right).hom.hom.hom)) ≫ Q.quotientMap :=
  HomogeneousLangSemidirectActionR8.action_on_lift k i j Q R W orbit ho F u hu
    (inclusion k F) c s
    (HomogeneousLangImageActionR8.targetRestriction k i j F hImage c s hs hcF)
    hs (HomogeneousLangImageActionR8.target_square k i j F hImage c s hs hcF)
    (fixedAction k c F hcF) (inclusion_covariance k c F hcF)
    (inclusion_fixed k F) hcF x T y g hy

end Feit.HomogeneousFixedLangSemidirectR8
