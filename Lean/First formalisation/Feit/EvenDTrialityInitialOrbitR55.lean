import Feit.EvenDTrialityVaryingRegularityR55
import Feit.HomogeneousQuotientOrbitR8
import Feit.HomogeneousLangFiberR8

/-! Local closedness on the SAME already chosen initial intersection quotient
and its actual Lang pullback. The registered reduced-orbit clause is applied
directly to this quotient; no second canonical choice is substituted. Its
map is identified by the quotient universal property, not by field points.
Actual ambient reducedness and algebraic closedness are explicit structural
conditions. Reduced DL recognition and ordinary/radical/BDR comparison remain
INTERNAL; this construction does not assert that the Lang locus is closed. -/
noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.EvenDTrialityInitialOrbitR55
open AlgebraicHomogeneousQuotientStatementR8 AlgebraicSchemeActionR8
open HomogeneousQuotientProductStabilizerR8 HomogeneousQuotientProductGeometryR8
open EvenDTrialityVaryingImagesR55 EvenDTrialityVaryingQuotientsR55
open HomogeneousQuotientSkewOrbitR8 HomogeneousQuotientSkewOrbitCoordinatesR8
local instance overFiniteLimits (k : Type) [Field k] :
    HasFiniteLimits (Over (Spec (CommRingCat.of k))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits (k : Type) [Field k] :
    HasFiniteLimits (Grp (Over (Spec (CommRingCat.of k)))) where
  out _ := inferInstance

private def chosenFactor (k : Type) [Field k] [IsAlgClosed k]
    {G H J : Grp (Over (Spec (CommRingCat.of k)))}
    (i : H ⟶ G) (j : J ⟶ G)
    (hi : IsClosedImmersion i.hom.hom.left) (hj : IsClosedImmersion j.hom.hom.left)
    (hft : LocallyOfFiniteType G.X.hom) (hqc : QuasiCompact G.X.hom)
    (haff : IsAffine G.X.left) (hred : IsReduced G.X.left)
    (Q : QuotientData k G H i) (R : QuotientData k G J j)
    (P : QuotientData k G (pullback i j) (pullback.fst i j ≫ i))
    (hOrbit : ReducedOrbitImmersionInputR8.Statement k) :
    LocallyClosedSchemeFactorR8.Factorization
      (HomogeneousQuotientIntersectionMapR8.orbit k i j Q R P).left := by
  let pres := Classical.choice (hOrbit inferInstance G
    (GroupSchemeIntersectionR8.group k i j) (GroupSchemeIntersectionR8.inclusion k i j)
    (Q.quotient ⨯ R.quotient) (action k Q R) (identityPair k Q R)
    hft hqc haff hred
    (GroupSchemeIntersectionR8.locallyOfFiniteType k i j hi hj hft)
    (GroupSchemeIntersectionR8.quasiCompact k i j hi hj hqc)
    (GroupSchemeIntersectionR8.inclusion_isClosedImmersion k i j hi hj)
    (product_locallyOfFiniteType k Q.quotient R.quotient
      Q.quotient_locallyOfFiniteType R.quotient_locallyOfFiniteType)
    (product_quasiCompact k Q.quotient R.quotient
      Q.quotient_quasiCompact R.quotient_quasiCompact)
    (product_closedDiagonal k Q.quotient R.quotient
      Q.quotient_closedDiagonal R.quotient_closedDiagonal)
    (fullStabilizer k Q R hi hj) P)
  have he : pres.immersion = HomogeneousQuotientIntersectionMapR8.orbit k i j Q R P := by
    apply HomogeneousQuotientDescentR8.hom_ext k P
    exact pres.quotient_square.trans ((orbitMap_eq k Q R).trans
      (HomogeneousQuotientIntersectionMapR8.orbit_square k i j Q R P).symm)
  exact congrArg (fun f => f.left) he ▸ pres.locallyClosed

variable {k : Type} [Field k] [IsAlgClosed k]

/-- The actual initial orbit is locally closed for the existing quotient. -/
def initialOrbitFactor (D : Data k) (r : ℕ)
    (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement k)
    (hred : IsReduced D.G.X.left) (hOrbit : ReducedOrbitImmersionInputR8.Statement k) :
    LocallyClosedSchemeFactorR8.Factorization (initialOrbit k r D.G (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J
      (fun d : Fin (r+1) => (image D d.val).j) (image D (r+1)).j
      (fun d : Fin (r+1) => (image D d.val).closed) (image D (r+1)).closed
      D.hft D.hqc D.haff hQuotient (quotientQ D r hQuotient) (quotientR0 D r hQuotient)).left :=
  chosenFactor k (image D 0).j (image D (r+1)).j
    (image D 0).closed (image D (r+1)).closed D.hft D.hqc D.haff hred
    (quotientQ D r hQuotient 0) (quotientR0 D r hQuotient)
    (factorQuotient k r D.G (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J
      (fun d : Fin (r+1) => (image D d.val).j) (image D (r+1)).j
      (fun d : Fin (r+1) => (image D d.val).closed) (image D (r+1)).closed
      D.hft D.hqc D.haff hQuotient 0) hOrbit

/-- Base change produces the actual initial Lang-locus factorization. -/
def initialLocusFactor (D : Data k) (r : ℕ) (F : End D.G)
    (hpower : D.psi ^ (r+1) = F)
    (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement k)
    (hred : IsReduced D.G.X.left) (hOrbit : ReducedOrbitImmersionInputR8.Statement k) :
    LocallyClosedSchemeFactorR8.Factorization
      (HomogeneousLangFiberR8.toQuotient k (quotientQ D r hQuotient 0)
        (quotientR0 D r hQuotient) F (image D (r+1)).step
        (target_square D (r+1) F hpower) (initialOrbit k r D.G (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J
      (fun d : Fin (r+1) => (image D d.val).j) (image D (r+1)).j
      (fun d : Fin (r+1) => (image D d.val).closed) (image D (r+1)).closed
      D.hft D.hqc D.haff hQuotient (quotientQ D r hQuotient) (quotientR0 D r hQuotient))).left :=
  HomogeneousLangFiberR8.locallyClosedFactor k (quotientQ D r hQuotient 0)
    (quotientR0 D r hQuotient) F (image D (r+1)).step
    (target_square D (r+1) F hpower) (initialOrbit k r D.G (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J
      (fun d : Fin (r+1) => (image D d.val).j) (image D (r+1)).j
      (fun d : Fin (r+1) => (image D d.val).closed) (image D (r+1)).closed
      D.hft D.hqc D.haff hQuotient (quotientQ D r hQuotient) (quotientR0 D r hQuotient))
    (initialOrbitFactor D r hQuotient hred hOrbit)

end Feit.EvenDTrialityInitialOrbitR55
