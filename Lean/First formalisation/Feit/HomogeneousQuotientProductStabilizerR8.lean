import Feit.GroupSchemeIntersectionR8
import Feit.HomogeneousQuotientActionsR8
import Feit.AlgebraicSchemeOrbitMapR8

/-! The full stabilizer of the identity pair in two actual homogeneous
quotients is their actual scheme-theoretic subgroup intersection. The proof
uses the torsor fibers on every test scheme, not reduced-point detection.
No orbit-immersion input is imported or consumed.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.HomogeneousQuotientProductStabilizerR8
open AlgebraicSchemeActionR8 AlgebraicHomogeneousQuotientStatementR8
open HomogeneousQuotientActionsR8 HomogeneousQuotientFiberR8
open AlgebraicSchemeOrbitMapR8
universe u
variable (k : Type u) [Field k]
variable {G H J : Grp (Over (Spec (CommRingCat.of k)))} {i : H ⟶ G} {j : J ⟶ G}
variable (Q : QuotientData k G H i) (R : QuotientData k G J j)

def action : Action k G (Q.quotient ⨯ R.quotient) :=
  productAction k (quotientAction k Q) (quotientAction k R)

def identityPair : base k ⟶ Q.quotient ⨯ R.quotient :=
  prod.lift (identityCoset k Q) (identityCoset k R)

theorem orbitMap_eq : orbitMap k (action k Q R) (identityPair k Q R) =
    prod.lift Q.quotientMap R.quotientMap := by
  rw [action, identityPair, productAction_orbitMap,
    quotientAction_orbitMap, quotientAction_orbitMap]

theorem fixed_iff (T : Over (Spec (CommRingCat.of k))) (g : T ⟶ G.X) :
    prod.lift g (baseMap k T ≫ identityPair k Q R) ≫ (action k Q R).action =
      baseMap k T ≫ identityPair k Q R ↔
      (g ≫ Q.quotientMap = (1 : T ⟶ G.X) ≫ Q.quotientMap ∧
       g ≫ R.quotientMap = (1 : T ⟶ G.X) ≫ R.quotientMap) := by
  rw [← orbitMap_comp, orbitMap_eq]
  simp only [identityPair, prod.comp_lift, identityCoset_baseMap]
  constructor
  · intro h
    constructor
    · simpa only [prod.lift_fst] using congrArg (fun f => f ≫ prod.fst) h
    · simpa only [prod.lift_snd] using congrArg (fun f => f ≫ prod.snd) h
  · rintro ⟨h,h'⟩
    rw [h,h']

theorem fullStabilizer (hi : IsClosedImmersion i.hom.hom.left)
    (hj : IsClosedImmersion j.hom.hom.left) :
    IsFullStabilizer k (action k Q R) (identityPair k Q R)
      (GroupSchemeIntersectionR8.inclusion k i j) := by
  intro T g
  rw [fixed_iff, identity_pair_fiber_iff]
  exact GroupSchemeIntersectionR8.factorization_iff k i j hi hj T g

/-- The registered quotient theorem applies to the actual intersection,
with closedness and finite type derived from its literal pullback carrier. -/
theorem intersectionQuotient_nonempty
    (hi : IsClosedImmersion i.hom.hom.left) (hj : IsClosedImmersion j.hom.hom.left)
    (hft : LocallyOfFiniteType G.X.hom) (hqc : QuasiCompact G.X.hom)
    (haff : IsAffine G.X.left) (hQuotient : Statement k) :
    Nonempty (QuotientData k G (GroupSchemeIntersectionR8.group k i j)
      (GroupSchemeIntersectionR8.inclusion k i j)) :=
  hQuotient G (GroupSchemeIntersectionR8.group k i j)
    (GroupSchemeIntersectionR8.inclusion k i j) hft hqc haff
    (GroupSchemeIntersectionR8.locallyOfFiniteType k i j hi hj hft)
    (GroupSchemeIntersectionR8.quasiCompact k i j hi hj hqc)
    (GroupSchemeIntersectionR8.inclusion_isClosedImmersion k i j hi hj)

end Feit.HomogeneousQuotientProductStabilizerR8
