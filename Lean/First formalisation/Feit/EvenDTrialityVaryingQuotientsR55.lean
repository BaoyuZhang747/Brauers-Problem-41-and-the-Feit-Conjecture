import Feit.EvenDOriginalVaryingOperatorR55
import Feit.EvenDTrialityA1CubedQuotientSourceR55
import Feit.GroupSchemeFiniteProductGeometryR8
import Feit.GroupSchemeIntersectionR8

/-! Six actual homogeneous quotient choices on the SAME positive varying
images. Closed immersions and finite-product geometry supply all subgroup
finite-type/quasicompactness conditions for the already registered universal
quotient theorem. No quotient witness is an input. The remaining locus
regularity is indexed by these exact choices, then fills the existing
VaryingGeometry consumed by the original operator application.
Ordinary DL/radical/BDR comparisons and actual model/series population remain
INTERNAL. The terminal image is F(U); no F(U)=U identification is asserted. -/
noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.EvenDTrialityVaryingQuotientsR55
open AlgebraicSchemeActionR8 AlgebraicHomogeneousQuotientStatementR8
open HomogeneousQuotientTranslationsR8 HomogeneousQuotientDescentR8
open GroupSchemeProductNormalizerR8 HomogeneousLangFiberR8
open HomogeneousQuotientFiniteProductR8 HomogeneousQuotientProductNaturalityR8
open HomogeneousQuotientSkewWordR8 HomogeneousQuotientSkewOrbitR8
open HomogeneousQuotientSkewOrbitCoordinatesR8 HomogeneousQuotientIntersectionProductR8
open EvenDTrialityVaryingImagesR55
open EvenDTrialityVaryingSkewSourceR55 (wrap_square)
open EvenDTrialityA1CubedQuotientSourceR55 (closedQuotient)
local instance overFiniteLimits (k : Type) [Field k] :
    HasFiniteLimits (Over (Spec (CommRingCat.of k))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits (k : Type) [Field k] :
    HasFiniteLimits (Grp (Over (Spec (CommRingCat.of k)))) where
  out _ := inferInstance
variable {k : Type} [Field k]

private theorem product_finiteType (D : Data k) (r : ℕ) :
    LocallyOfFiniteType (∏ᶜ (fun _ : Fin (r+1) => D.G)).X.hom :=
  GroupSchemeFiniteProductGeometryR8.locallyOfFiniteType k (Fin (r+1)) (fun _ : Fin (r+1) => D.G) (fun _ => D.hft)

private theorem product_quasiCompact (D : Data k) (r : ℕ) :
    QuasiCompact (∏ᶜ (fun _ : Fin (r+1) => D.G)).X.hom :=
  GroupSchemeFiniteProductGeometryR8.quasiCompact k (Fin (r+1)) (fun _ : Fin (r+1) => D.G) (fun _ => D.hqc)

private theorem product_affine (D : Data k) (r : ℕ) :
    IsAffine (∏ᶜ (fun _ : Fin (r+1) => D.G)).X.left :=
  GroupSchemeFiniteProductGeometryR8.isAffine k (Fin (r+1)) (fun _ : Fin (r+1) => D.G) (fun _ => D.haff)

private theorem current_closed (D : Data k) (r : ℕ) :
    IsClosedImmersion (inclusion k (Fin (r+1)) (fun _ : Fin (r+1) => D.G) (fun d : Fin (r+1) => (image D d.val).J) (fun d : Fin (r+1) => (image D d.val).j)).hom.hom.left :=
  GroupSchemeFiniteProductGeometryR8.inclusion_isClosedImmersion
    k (Fin (r+1)) (fun _ : Fin (r+1) => D.G) (fun d : Fin (r+1) => (image D d.val).J) (fun d : Fin (r+1) => (image D d.val).j) (fun d => (image D d.val).closed)

private theorem target_factor_closed (D : Data k) (r : ℕ) (d : Fin (r+1)) :
    IsClosedImmersion ((targetInclusion k r D.G (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J (fun d : Fin (r+1) => (image D d.val).j) (image D (r+1)).j) d).hom.hom.left := by
  refine Fin.cases ?_ (fun n => ?_) d
  · exact (image D (r+1)).closed
  · exact (image D n.succ.val).closed

private theorem target_closed (D : Data k) (r : ℕ) :
    IsClosedImmersion (inclusion k (Fin (r+1)) (fun _ : Fin (r+1) => D.G) (targetGroup k r (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J) (targetInclusion k r D.G (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J (fun d : Fin (r+1) => (image D d.val).j) (image D (r+1)).j)).hom.hom.left :=
  GroupSchemeFiniteProductGeometryR8.inclusion_isClosedImmersion
    k (Fin (r+1)) (fun _ : Fin (r+1) => D.G) (targetGroup k r (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J) (targetInclusion k r D.G (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J (fun d : Fin (r+1) => (image D d.val).j) (image D (r+1)).j) (target_factor_closed D r)

/-- The actual Q quotient, chosen once from the registered universal input. -/
def quotientQ (D : Data k) (r : ℕ)
    (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement k) :
    ∀d,QuotientData k D.G ((fun d : Fin (r+1) => (image D d.val).J) d) ((fun d : Fin (r+1) => (image D d.val).j) d) :=
  fun d => closedQuotient k (image D d.val).j (image D d.val).closed D.hft D.hqc D.haff hQuotient

/-- The actual R0 quotient, chosen once from the registered universal input. -/
def quotientR0 (D : Data k) (r : ℕ)
    (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement k) :
    QuotientData k D.G (image D (r+1)).J (image D (r+1)).j :=
  closedQuotient k (image D (r+1)).j (image D (r+1)).closed D.hft D.hqc D.haff hQuotient

/-- The actual QG quotient, chosen once from the registered universal input. -/
def quotientQG (D : Data k) (r : ℕ)
    (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement k) :
    QuotientData k (∏ᶜ (fun _ : Fin (r+1)=>D.G)) (∏ᶜ (fun d : Fin (r+1) => (image D d.val).J)) (inclusion k (Fin (r+1)) (fun _ : Fin (r+1)=>D.G) (fun d : Fin (r+1) => (image D d.val).J) (fun d : Fin (r+1) => (image D d.val).j)) :=
  closedQuotient k (inclusion k (Fin (r+1)) (fun _ : Fin (r+1) => D.G) (fun d : Fin (r+1) => (image D d.val).J) (fun d : Fin (r+1) => (image D d.val).j)) (current_closed D r) (product_finiteType D r) (product_quasiCompact D r) (product_affine D r) hQuotient

/-- The actual RG quotient, chosen once from the registered universal input. -/
def quotientRG (D : Data k) (r : ℕ)
    (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement k) :
    QuotientData k (∏ᶜ (fun _ : Fin (r+1)=>D.G)) (∏ᶜ (targetGroup k r (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J)) (inclusion k (Fin (r+1)) (fun _ : Fin (r+1)=>D.G) (targetGroup k r (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J) (targetInclusion k r D.G (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J (fun d : Fin (r+1) => (image D d.val).j) (image D (r+1)).j)) :=
  closedQuotient k (inclusion k (Fin (r+1)) (fun _ : Fin (r+1) => D.G) (targetGroup k r (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J) (targetInclusion k r D.G (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J (fun d : Fin (r+1) => (image D d.val).j) (image D (r+1)).j)) (target_closed D r) (product_finiteType D r) (product_quasiCompact D r) (product_affine D r) hQuotient

/-- The actual P quotient, chosen once from the registered universal input. -/
def quotientP (D : Data k) (r : ℕ)
    (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement k) :
    QuotientData k (∏ᶜ (fun _ : Fin (r+1)=>D.G)) (pullback (inclusion k (Fin (r+1)) (fun _ : Fin (r+1)=>D.G) (fun d : Fin (r+1) => (image D d.val).J) (fun d : Fin (r+1) => (image D d.val).j)) (inclusion k (Fin (r+1)) (fun _ : Fin (r+1)=>D.G) (targetGroup k r (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J) (targetInclusion k r D.G (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J (fun d : Fin (r+1) => (image D d.val).j) (image D (r+1)).j))) (pullback.fst (inclusion k (Fin (r+1)) (fun _ : Fin (r+1)=>D.G) (fun d : Fin (r+1) => (image D d.val).J) (fun d : Fin (r+1) => (image D d.val).j)) (inclusion k (Fin (r+1)) (fun _ : Fin (r+1)=>D.G) (targetGroup k r (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J) (targetInclusion k r D.G (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J (fun d : Fin (r+1) => (image D d.val).j) (image D (r+1)).j)) ≫ (inclusion k (Fin (r+1)) (fun _ : Fin (r+1)=>D.G) (fun d : Fin (r+1) => (image D d.val).J) (fun d : Fin (r+1) => (image D d.val).j))) :=
  closedQuotient k _
    (GroupSchemeIntersectionR8.inclusion_isClosedImmersion k (inclusion k (Fin (r+1)) (fun _ : Fin (r+1) => D.G) (fun d : Fin (r+1) => (image D d.val).J) (fun d : Fin (r+1) => (image D d.val).j)) (inclusion k (Fin (r+1)) (fun _ : Fin (r+1) => D.G) (targetGroup k r (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J) (targetInclusion k r D.G (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J (fun d : Fin (r+1) => (image D d.val).j) (image D (r+1)).j))
      (current_closed D r) (target_closed D r)) (product_finiteType D r) (product_quasiCompact D r) (product_affine D r) hQuotient

/-- The actual S quotient, chosen once from the registered universal input. -/
def quotientS (D : Data k) (r : ℕ)
    (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement k) :
    QuotientData k (∏ᶜ (fun _ : Fin (r+1)=>D.G)) (∏ᶜ fun d=>pullback ((fun d : Fin (r+1) => (image D d.val).j) d) ((targetInclusion k r D.G (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J (fun d : Fin (r+1) => (image D d.val).j) (image D (r+1)).j) d))
    (inclusion k (Fin (r+1)) (fun _ : Fin (r+1)=>D.G) (fun d=>pullback ((fun d : Fin (r+1) => (image D d.val).j) d) ((targetInclusion k r D.G (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J (fun d : Fin (r+1) => (image D d.val).j) (image D (r+1)).j) d))
      (fun d=>pullback.fst ((fun d : Fin (r+1) => (image D d.val).j) d) ((targetInclusion k r D.G (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J (fun d : Fin (r+1) => (image D d.val).j) (image D (r+1)).j) d) ≫ (fun d : Fin (r+1) => (image D d.val).j) d)) := by
  apply closedQuotient k _ ?_ (product_finiteType D r) (product_quasiCompact D r) (product_affine D r) hQuotient
  exact GroupSchemeFiniteProductGeometryR8.inclusion_isClosedImmersion k (Fin (r+1))
    _ _ _ (fun d => GroupSchemeIntersectionR8.inclusion_isClosedImmersion k _ _
      (image D d.val).closed (target_factor_closed D r d))

/-- Residual regularity on the constructed quotients; no quotient field. -/
structure LocusInput (D : Data k) (r : ℕ) (F : End D.G)
    (hpower : D.psi ^ (r+1) = F)
    (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement k) where
  hProduct : HomogeneousQuotientFiniteProductInputR8.Statement k
  hXft : LocallyOfFiniteType (locus k (quotientQG D r hQuotient) (quotientRG D r hQuotient) (groupMap k (Fin (r+1)) ((fun _ : Fin (r+1)=>D.G)) ((fun _ : Fin (r+1)=>D.G)) (predecessor r) (ambientStep k r D.G (Iso.refl D.G) D.psi)) (groupMap k (Fin (r+1)) (fun d : Fin (r+1) => (image D d.val).J) (targetGroup k r (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J) (predecessor r) (subgroupStep k r (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J (transition D r) (fun d : Fin r => transition D d.val))) (inclusion_square k (Fin (r+1)) ((fun _ : Fin (r+1)=>D.G)) (fun d : Fin (r+1) => (image D d.val).J) ((fun _ : Fin (r+1)=>D.G)) (targetGroup k r (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J) (fun d : Fin (r+1) => (image D d.val).j) (targetInclusion k r D.G (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J (fun d : Fin (r+1) => (image D d.val).j) (image D (r+1)).j) (predecessor r) (ambientStep k r D.G (Iso.refl D.G) D.psi) (subgroupStep k r (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J (transition D r) (fun d : Fin r => transition D d.val)) (step_square k r D.G (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J (fun d : Fin (r+1) => (image D d.val).j) (image D (r+1)).j (Iso.refl D.G) D.psi (transition D r) (fun d : Fin r => transition D d.val) (wrap_square D r) (fun d : Fin r => transition_square D d.val)))
        (HomogeneousQuotientIntersectionMapR8.orbit k (inclusion k (Fin (r+1)) ((fun _ : Fin (r+1)=>D.G)) (fun d : Fin (r+1) => (image D d.val).J) (fun d : Fin (r+1) => (image D d.val).j)) (inclusion k (Fin (r+1)) ((fun _ : Fin (r+1)=>D.G)) (targetGroup k r (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J) (targetInclusion k r D.G (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J (fun d : Fin (r+1) => (image D d.val).j) (image D (r+1)).j)) (quotientQG D r hQuotient) (quotientRG D r hQuotient) (quotientP D r hQuotient))).hom
  hXqc : QuasiCompact (locus k (quotientQG D r hQuotient) (quotientRG D r hQuotient) (groupMap k (Fin (r+1)) ((fun _ : Fin (r+1)=>D.G)) ((fun _ : Fin (r+1)=>D.G)) (predecessor r) (ambientStep k r D.G (Iso.refl D.G) D.psi)) (groupMap k (Fin (r+1)) (fun d : Fin (r+1) => (image D d.val).J) (targetGroup k r (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J) (predecessor r) (subgroupStep k r (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J (transition D r) (fun d : Fin r => transition D d.val))) (inclusion_square k (Fin (r+1)) ((fun _ : Fin (r+1)=>D.G)) (fun d : Fin (r+1) => (image D d.val).J) ((fun _ : Fin (r+1)=>D.G)) (targetGroup k r (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J) (fun d : Fin (r+1) => (image D d.val).j) (targetInclusion k r D.G (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J (fun d : Fin (r+1) => (image D d.val).j) (image D (r+1)).j) (predecessor r) (ambientStep k r D.G (Iso.refl D.G) D.psi) (subgroupStep k r (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J (transition D r) (fun d : Fin r => transition D d.val)) (step_square k r D.G (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J (fun d : Fin (r+1) => (image D d.val).j) (image D (r+1)).j (Iso.refl D.G) D.psi (transition D r) (fun d : Fin r => transition D d.val) (wrap_square D r) (fun d : Fin r => transition_square D d.val)))
        (HomogeneousQuotientIntersectionMapR8.orbit k (inclusion k (Fin (r+1)) ((fun _ : Fin (r+1)=>D.G)) (fun d : Fin (r+1) => (image D d.val).J) (fun d : Fin (r+1) => (image D d.val).j)) (inclusion k (Fin (r+1)) ((fun _ : Fin (r+1)=>D.G)) (targetGroup k r (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J) (targetInclusion k r D.G (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J (fun d : Fin (r+1) => (image D d.val).j) (image D (r+1)).j)) (quotientQG D r hQuotient) (quotientRG D r hQuotient) (quotientP D r hQuotient))).hom
  hXd : IsClosedImmersion (pullback.diagonal (locus k (quotientQG D r hQuotient) (quotientRG D r hQuotient) (groupMap k (Fin (r+1)) ((fun _ : Fin (r+1)=>D.G)) ((fun _ : Fin (r+1)=>D.G)) (predecessor r) (ambientStep k r D.G (Iso.refl D.G) D.psi)) (groupMap k (Fin (r+1)) (fun d : Fin (r+1) => (image D d.val).J) (targetGroup k r (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J) (predecessor r) (subgroupStep k r (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J (transition D r) (fun d : Fin r => transition D d.val))) (inclusion_square k (Fin (r+1)) ((fun _ : Fin (r+1)=>D.G)) (fun d : Fin (r+1) => (image D d.val).J) ((fun _ : Fin (r+1)=>D.G)) (targetGroup k r (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J) (fun d : Fin (r+1) => (image D d.val).j) (targetInclusion k r D.G (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J (fun d : Fin (r+1) => (image D d.val).j) (image D (r+1)).j) (predecessor r) (ambientStep k r D.G (Iso.refl D.G) D.psi) (subgroupStep k r (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J (transition D r) (fun d : Fin r => transition D d.val)) (step_square k r D.G (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J (fun d : Fin (r+1) => (image D d.val).j) (image D (r+1)).j (Iso.refl D.G) D.psi (transition D r) (fun d : Fin r => transition D d.val) (wrap_square D r) (fun d : Fin r => transition_square D d.val)))
        (HomogeneousQuotientIntersectionMapR8.orbit k (inclusion k (Fin (r+1)) ((fun _ : Fin (r+1)=>D.G)) (fun d : Fin (r+1) => (image D d.val).J) (fun d : Fin (r+1) => (image D d.val).j)) (inclusion k (Fin (r+1)) ((fun _ : Fin (r+1)=>D.G)) (targetGroup k r (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J) (targetInclusion k r D.G (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J (fun d : Fin (r+1) => (image D d.val).j) (image D (r+1)).j)) (quotientQG D r hQuotient) (quotientRG D r hQuotient) (quotientP D r hQuotient))).hom)
  hYft : LocallyOfFiniteType (locus k ((quotientQ D r hQuotient) 0) (quotientR0 D r hQuotient) F (image D (r+1)).step (target_square D (r+1) F hpower) (initialOrbit k r D.G (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J (fun d : Fin (r+1) => (image D d.val).j) (image D (r+1)).j (fun d : Fin (r+1) => (image D d.val).closed) (image D (r+1)).closed D.hft D.hqc D.haff hQuotient (quotientQ D r hQuotient) (quotientR0 D r hQuotient))).hom
  hYqc : QuasiCompact (locus k ((quotientQ D r hQuotient) 0) (quotientR0 D r hQuotient) F (image D (r+1)).step (target_square D (r+1) F hpower) (initialOrbit k r D.G (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J (fun d : Fin (r+1) => (image D d.val).j) (image D (r+1)).j (fun d : Fin (r+1) => (image D d.val).closed) (image D (r+1)).closed D.hft D.hqc D.haff hQuotient (quotientQ D r hQuotient) (quotientR0 D r hQuotient))).hom
  hYd : IsClosedImmersion (pullback.diagonal (locus k ((quotientQ D r hQuotient) 0) (quotientR0 D r hQuotient) F (image D (r+1)).step (target_square D (r+1) F hpower) (initialOrbit k r D.G (fun d : Fin (r+1) => (image D d.val).J) (image D (r+1)).J (fun d : Fin (r+1) => (image D d.val).j) (image D (r+1)).j (fun d : Fin (r+1) => (image D d.val).closed) (image D (r+1)).closed D.hft D.hqc D.haff hQuotient (quotientQ D r hQuotient) (quotientR0 D r hQuotient))).hom)

/-- Supply the existing original operator geometry with all six quotient
objects constructed; the same residual locus predicates retain their indices. -/
def toGeometry {D : Data k} {r : ℕ} {F : End D.G}
    {hpower : D.psi ^ (r+1) = F}
    {hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement k}
    (E : LocusInput D r F hpower hQuotient) :
    EvenDOriginalVaryingOperatorR55.VaryingGeometry D r F hpower where
  hQuotient := hQuotient
  Q := quotientQ D r hQuotient
  R0 := quotientR0 D r hQuotient
  QG := quotientQG D r hQuotient
  RG := quotientRG D r hQuotient
  P := quotientP D r hQuotient
  S := quotientS D r hQuotient
  hProduct := E.hProduct
  hXft := E.hXft
  hXqc := E.hXqc
  hXd := E.hXd
  hYft := E.hYft
  hYqc := E.hYqc
  hYd := E.hYd

end Feit.EvenDTrialityVaryingQuotientsR55
