import Feit.GroupSchemeFrobeniusImageR8
import Feit.HomogeneousLangAutomorphismActionR8

/-! The actual Lang-locus action with target-subgroup covariance derived
from the literal schematic-image equality. Only source-subgroup covariance
and ambient commutation with the endomorphism are needed; the target action
and its scheme inclusion square are constructed. -/

noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.HomogeneousLangImageActionR8
open AlgebraicHomogeneousQuotientStatementR8 HomogeneousLangFiberR8
universe u
variable (k : Type u) [Field k]
variable {G H J : Grp (Over (Spec (CommRingCat.of k)))} (i : H ⟶ G) (j : J ⟶ G)
variable [IsClosedImmersion j.hom.hom.left]
variable (Q : QuotientData k G H i) (R : QuotientData k G J j)
variable (W : QuotientData k G (GroupSchemeIntersectionR8.group k i j)
  (GroupSchemeIntersectionR8.inclusion k i j))
variable (orbit : W.quotient ⟶ Q.quotient ⨯ R.quotient)
variable (ho : W.quotientMap ≫ orbit = prod.lift Q.quotientMap R.quotientMap)
variable (F : G ⟶ G) (u : H ⟶ J) (hu : i ≫ F = u ≫ j)
variable (hImage : (i ≫ F).hom.hom.left.ker = j.hom.hom.left.ker)
variable {B : Type*} [Group B] (a : B →* CategoryTheory.Aut G)
variable (s : B → CategoryTheory.Aut H)
variable (hs : ∀ b, i ≫ (a b).hom = (s b).hom ≫ i)
variable (haF : ∀ b, (a b).hom ≫ F = F ≫ (a b).hom)

def targetRestriction : B →* CategoryTheory.Aut J :=
  GroupSchemeFrobeniusImageR8.action k i j F hImage a s hs haF

theorem target_square (b : B) :
    j ≫ (a b).hom = (targetRestriction k i j F hImage a s hs haF b).hom ≫ j :=
  GroupSchemeFrobeniusImageR8.action_square k i j F hImage a s hs haF b

def action : B →* CategoryTheory.Aut (locus k Q R F u hu orbit) :=
  HomogeneousLangAutomorphismActionR8.action k i j Q R W orbit ho F u hu a s
    (targetRestriction k i j F hImage a s hs haF)
    hs (target_square k i j F hImage a s hs haF) haF

theorem action_toQuotient (b : B) :
    (action k i j Q R W orbit ho F u hu hImage a s hs haF b).hom ≫
      toQuotient k Q R F u hu orbit =
    toQuotient k Q R F u hu orbit ≫
      (HomogeneousQuotientAutomorphismsR8.action k Q a s hs b).hom :=
  HomogeneousLangAutomorphismActionR8.action_toQuotient k i j Q R W orbit ho F u hu a s
    (targetRestriction k i j F hImage a s hs haF)
    hs (target_square k i j F hImage a s hs haF) haF b

theorem action_on_lift (b : B) (T : Over (Spec (CommRingCat.of k)))
    (y : T ⟶ locus k Q R F u hu orbit) (g : T ⟶ G.X)
    (hy : y ≫ toQuotient k Q R F u hu orbit = g ≫ Q.quotientMap) :
    (y ≫ (action k i j Q R W orbit ho F u hu hImage a s hs haF b).hom) ≫
      toQuotient k Q R F u hu orbit = (g ≫ (a b).hom.hom.hom) ≫ Q.quotientMap :=
  HomogeneousLangAutomorphismActionR8.action_on_lift k i j Q R W orbit ho F u hu a s
    (targetRestriction k i j F hImage a s hs haF)
    hs (target_square k i j F hImage a s hs haF) haF b T y g hy

end Feit.HomogeneousLangImageActionR8
