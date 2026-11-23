import Feit.EvenDNormalReductionContextR44

/-! Supply the reduction context's two orbit factorizations from the exact
registered reduced-orbit input. This works for the already selected actual
intersection quotient P, not only a separately chosen canonical quotient.
Uniqueness after its quotient map identifies the supplied orbit immersion
with the retained actual intersection orbit. No factorization, geometry
isomorphism, equivariance or character conclusion is a premise. -/

noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.EvenDReductionOrbitFactorR44
open AlgebraicSchemeActionR8 AlgebraicHomogeneousQuotientStatementR8
open AlgebraicSchemeOrbitMapR8 HomogeneousQuotientProductStabilizerR8
open HomogeneousQuotientProductGeometryR8

variable (k : Type) [Field k] [IsAlgClosed k]
local instance overFiniteLimits : HasFiniteLimits (Over (Spec (CommRingCat.of k))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits : HasFiniteLimits (Grp (Over (Spec (CommRingCat.of k)))) where
  out _ := inferInstance

variable {G H J : Grp (Over (Spec (CommRingCat.of k)))} (i : H ⟶ G) (j : J ⟶ G)
  (hi : IsClosedImmersion i.hom.hom.left) (hj : IsClosedImmersion j.hom.hom.left)
  (hft : LocallyOfFiniteType G.X.hom) (hqc : QuasiCompact G.X.hom)
  (haff : IsAffine G.X.left) (hred : IsReduced G.X.left)
  (Q : QuotientData k G H i) (R : QuotientData k G J j)
  (P : QuotientData k G (pullback i j) (pullback.fst i j ≫ i))
  (hOrbit : ReducedOrbitImmersionInputR8.Statement k)

/-- The original quotient's orbit presentation is supplied by the precise
reduced-orbit theorem with its full scheme stabilizer already proved. -/
def presentation : ReducedOrbitImmersionStatementR8.OrbitPresentation k
    (action k Q R) (identityPair k Q R) P :=
  Classical.choice (hOrbit inferInstance G (GroupSchemeIntersectionR8.group k i j)
    (GroupSchemeIntersectionR8.inclusion k i j) (Q.quotient ⨯ R.quotient)
    (action k Q R) (identityPair k Q R)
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

local notation "pres" => presentation k i j hi hj hft hqc haff hred Q R P hOrbit

theorem immersion_eq_actual_orbit : (pres).immersion =
    HomogeneousQuotientIntersectionMapR8.orbit k i j Q R P := by
  apply HomogeneousQuotientDescentR8.hom_ext k P
  rw [(pres).quotient_square, HomogeneousQuotientIntersectionMapR8.orbit_square]
  exact HomogeneousQuotientProductStabilizerR8.orbitMap_eq k Q R

/-- Therefore the exact source and target intersection orbits in the
reduction context have the required locally closed factorizations. -/
def factor : LocallyClosedSchemeFactorR8.Factorization
    (HomogeneousQuotientIntersectionMapR8.orbit k i j Q R P).left := by
  have he := congrArg (fun f => f.left)
    (immersion_eq_actual_orbit k i j hi hj hft hqc haff hred Q R P hOrbit)
  exact he ▸ (pres).locallyClosed

end Feit.EvenDReductionOrbitFactorR44
