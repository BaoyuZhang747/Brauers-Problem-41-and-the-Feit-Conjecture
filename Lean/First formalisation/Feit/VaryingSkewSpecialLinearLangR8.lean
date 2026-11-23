import Feit.SpecialLinearVaryingImageNormalizerR8
import Feit.HomogeneousSkewLangTranslationR8
import Feit.ConstantSkewLangAmbientR8

/-! The actual varying-image Lang carrier and its original N times M action.
Every radical is the checked schematic image psi^d(U0), the head is the
actual F(U0), and the intersection is the full group-scheme pullback.
Only the original U0 conjugation square is supplied; all image normalizers
and the scheme translation action are derived. No inverse Frobenius,
constant-to-varying isomorphism or cohomological comparison is asserted. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option quotPrecheck false
namespace Feit.VaryingSkewSpecialLinearLangR8
open AlgebraicHomogeneousQuotientStatementR8 AlgebraicSchemeActionR8
open HomogeneousQuotientFiniteProductR8 HomogeneousQuotientProductNaturalityR8
open HomogeneousQuotientTranslationsR8
variable (L I : Type) [Field L] [IsAlgClosed L] [Fintype I] [DecidableEq I]
variable (p : ℕ) [Fact p.Prime] [CharP L p] (w : I → ℤ)
variable (k : ℕ) (b : Bool) (e : Equiv.Perm I)
variable (Y C0 : Matrix.GeneralLinearGroup I L) (f : ℕ) (c : Bool) (v : Equiv.Perm I)
variable (r : ℕ)
local instance overFiniteLimits : HasFiniteLimits (Over (Spec (CommRingCat.of L))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits : HasFiniteLimits (Grp (Over (Spec (CommRingCat.of L)))) where
  out _ := inferInstance

abbrev ambient := SpecialLinearStrictAlgebraicR8.ambientGroup L I
abbrev ambientFactors : Fin (r+1) → Grp (Over (Spec (CommRingCat.of L))) := fun _=>ambient L I
abbrev radicals : Fin (r+1) → Grp (Over (Spec (CommRingCat.of L))) :=
  fun d=>SpecialLinearSkewStrictFamilyR8.group L I w b e d.val
abbrev inclusions (d : Fin (r+1)) :=
  SpecialLinearSkewStrictFamilyR8.inclusion L I p w k b e Y C0 d.val
abbrev head := SpecialLinearSkewStrictWrapR8.targetGroup L I w c v
abbrev headInclusion := SpecialLinearSkewStrictWrapR8.targetInclusion L I p w C0 f c v
abbrev targets := HomogeneousQuotientSkewWordR8.targetGroup L r (radicals L I w b e r) (head L I w c v)
abbrev targetInclusions := HomogeneousQuotientSkewWordR8.targetInclusion L r (ambient L I)
  (radicals L I w b e r) (head L I w c v) (inclusions L I p w k b e Y C0 r)
  (headInclusion L I p w C0 f c v)
abbrev psi := End.of (SpecialLinearCorrectedPrimeSchemeR8.morphism L I p k b e Y)
abbrev F := End.of (SpecialLinearPolynomialSchemeR8.word L I p f c v)

def radicalInclusion := inclusion L (Fin (r+1)) (ambientFactors L I r) (radicals L I w b e r)
  (inclusions L I p w k b e Y C0 r)
def targetInclusion := inclusion L (Fin (r+1)) (ambientFactors L I r) (targets L I w b e c v r)
  (targetInclusions L I p w k b e Y C0 f c v r)

variable (sigma : Aut (ambient L I))
variable (hpower : (End.of (SpecialLinearCorrectedPrimeSchemeR8.morphism L I p k b e Y))^(r+1)=
  SpecialLinearPolynomialSchemeR8.word L I p f c v ≫ sigma.hom)

abbrev wrap := SpecialLinearSkewStrictWrapR8.wrap L I p w k b e Y C0 f c v r sigma hpower
abbrev steps (d : Fin r) := SpecialLinearSkewStrictFamilyR8.transition L I p w k b e d.val

def skewWord := groupMap L (Fin (r+1)) (ambientFactors L I r) (ambientFactors L I r)
  (HomogeneousQuotientSkewWordR8.predecessor r)
  (HomogeneousQuotientSkewWordR8.ambientStep L r (ambient L I) sigma (psi L I p k b e Y))
def radicalStep := groupMap L (Fin (r+1)) (radicals L I w b e r) (targets L I w b e c v r)
  (HomogeneousQuotientSkewWordR8.predecessor r)
  (HomogeneousQuotientSkewWordR8.subgroupStep L r (radicals L I w b e r) (head L I w c v)
    (wrap L I p w k b e Y C0 f c v r sigma hpower) (steps L I p w k b e r))

theorem radical_square :
    radicalInclusion L I p w k b e Y C0 r ≫ skewWord L I p k b e Y r sigma =
      radicalStep L I p w k b e Y C0 f c v r sigma hpower ≫
        targetInclusion L I p w k b e Y C0 f c v r :=
  inclusion_square L (Fin (r+1)) (ambientFactors L I r) (radicals L I w b e r)
    (ambientFactors L I r) (targets L I w b e c v r)
    (inclusions L I p w k b e Y C0 r) (targetInclusions L I p w k b e Y C0 f c v r)
    (HomogeneousQuotientSkewWordR8.predecessor r)
    (HomogeneousQuotientSkewWordR8.ambientStep L r (ambient L I) sigma (psi L I p k b e Y))
    (HomogeneousQuotientSkewWordR8.subgroupStep L r (radicals L I w b e r) (head L I w c v)
      (wrap L I p w k b e Y C0 f c v r sigma hpower) (steps L I p w k b e r))
    (HomogeneousQuotientSkewWordR8.step_square L r (ambient L I) (radicals L I w b e r)
      (head L I w c v) (inclusions L I p w k b e Y C0 r) (headInclusion L I p w C0 f c v)
      sigma (psi L I p k b e Y) (wrap L I p w k b e Y C0 f c v r sigma hpower)
      (steps L I p w k b e r)
      (SpecialLinearSkewStrictWrapR8.wrap_square L I p w k b e Y C0 f c v r sigma hpower)
      (fun d=>SpecialLinearSkewStrictFamilyR8.transition_square L I p w k b e Y C0 d.val))

theorem radicalInclusion_closed : IsClosedImmersion
    (radicalInclusion L I p w k b e Y C0 r).hom.hom.left :=
  GroupSchemeFiniteProductGeometryR8.inclusion_isClosedImmersion L (Fin (r+1))
    (ambientFactors L I r) (radicals L I w b e r) (inclusions L I p w k b e Y C0 r)
    (fun d=>SpecialLinearSkewStrictFamilyR8.inclusion_closed L I p w k b e Y C0 d.val)

theorem targetInclusion_closed : IsClosedImmersion
    (targetInclusion L I p w k b e Y C0 f c v r).hom.hom.left :=
  GroupSchemeFiniteProductGeometryR8.inclusion_isClosedImmersion L (Fin (r+1))
    (ambientFactors L I r) (targets L I w b e c v r) (targetInclusions L I p w k b e Y C0 f c v r)
    (HomogeneousQuotientSkewOrbitR8.targetClosed L r (ambient L I) (radicals L I w b e r)
      (head L I w c v) (inclusions L I p w k b e Y C0 r) (headInclusion L I p w C0 f c v)
      (fun d=>SpecialLinearSkewStrictFamilyR8.inclusion_closed L I p w k b e Y C0 d.val)
      (SpecialLinearSkewStrictFamilyR8.inclusion_closed L I p w f c v 1 C0 1))

local notation "Gs" => ambientFactors L I r
local notation "Hs" => radicals L I w b e r
local notation "Js" => targets L I w b e c v r
local notation "iH" => radicalInclusion L I p w k b e Y C0 r
local notation "iJ" => targetInclusion L I p w k b e Y C0 f c v r
local notation "hH" => radicalInclusion_closed L I p w k b e Y C0 r
local notation "hJ" => targetInclusion_closed L I p w k b e Y C0 f c v r
local notation "hft" => ConstantSkewSpecialLinearLangR8.ambient_finiteType L I r
local notation "hqc" => ConstantSkewSpecialLinearLangR8.ambient_quasiCompact L I r
local notation "haff" => ConstantSkewSpecialLinearLangR8.ambient_affine L I r
local notation "Skew" => skewWord L I p k b e Y r sigma
local notation "Step" => radicalStep L I p w k b e Y C0 f c v r sigma hpower
local notation "Square" => radical_square L I p w k b e Y C0 f c v r sigma hpower
variable (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement L)

def sourceQuotient : QuotientData L (∏ᶜ Gs) (∏ᶜ Hs) iH :=
  Classical.choice (hQuotient (∏ᶜ Gs) (∏ᶜ Hs) iH hft hqc haff
    (GroupSchemeFiniteProductGeometryR8.locallyOfFiniteType L (Fin (r+1)) Hs
      (fun d=>SpecialLinearSkewStrictFamilyR8.group_locallyOfFiniteType L I w b e d.val))
    (GroupSchemeFiniteProductGeometryR8.quasiCompact L (Fin (r+1)) Hs
      (fun d=>SpecialLinearSkewStrictFamilyR8.group_quasiCompact L I w b e d.val)) hH)

def targetQuotient : QuotientData L (∏ᶜ Gs) (∏ᶜ Js) iJ :=
  Classical.choice (hQuotient (∏ᶜ Gs) (∏ᶜ Js) iJ hft hqc haff
    (GroupSchemeFiniteProductGeometryR8.locallyOfFiniteType L (Fin (r+1)) Js
      (fun d=>Fin.cases
        (SpecialLinearSkewStrictFamilyR8.group_locallyOfFiniteType L I w c v 1)
        (fun q=>SpecialLinearSkewStrictFamilyR8.group_locallyOfFiniteType L I w b e q.succ.val) d))
    (GroupSchemeFiniteProductGeometryR8.quasiCompact L (Fin (r+1)) Js
      (fun d=>Fin.cases
        (SpecialLinearSkewStrictFamilyR8.group_quasiCompact L I w c v 1)
        (fun q=>SpecialLinearSkewStrictFamilyR8.group_quasiCompact L I w b e q.succ.val) d)) hJ)

def intersectionQuotient := HomogeneousQuotientOrbitR8.intersectionQuotient
  L iH iJ hH hJ hft hqc haff hQuotient
local notation "Q" => sourceQuotient L I p w k b e Y C0 r hQuotient
local notation "Tq" => targetQuotient L I p w k b e Y C0 f c v r hQuotient
local notation "Pq" => intersectionQuotient L I p w k b e Y C0 f c v r hQuotient

def orbit := HomogeneousQuotientIntersectionMapR8.orbit L iH iJ Q Tq Pq
local notation "O" => orbit L I p w k b e Y C0 f c v r hQuotient

theorem orbit_square : (Pq).quotientMap ≫ O=prod.lift (Q).quotientMap (Tq).quotientMap :=
  HomogeneousQuotientIntersectionMapR8.orbit_square L iH iJ Q Tq Pq

def locus := HomogeneousLangFiberR8.locus L Q Tq Skew Step Square O
abbrev toQuotient := HomogeneousLangFiberR8.toQuotient L Q Tq Skew Step Square O

/-- The canonical separated finite-type geometry on this exact varying locus.
Ambient reducedness is constructed; reducedness of the locus is not asserted. -/
def geometry (i₀ : I) (hOrbit : ReducedOrbitImmersionInputR8.Statement L) :
    ClassicalCompactSupportInterfaceR8.Geometry L where
  obj := locus L I p w k b e Y C0 f c v r sigma hpower hQuotient
  locallyOfFiniteType := HomogeneousLangFiniteTypeR8.locus_locallyOfFiniteType
    L Q Tq Skew Step Square O (Pq).quotient_locallyOfFiniteType
  quasiCompact := HomogeneousLangFiniteTypeR8.locus_quasiCompact
    L Q Tq Skew Step Square O (Pq).quotient_quasiCompact
  closedDiagonal := HomogeneousLangFiniteTypeR8.locus_closedDiagonal L Q Tq Skew Step Square O (by
    have ho := HomogeneousQuotientIntersectionMapR8.canonicalOrbit_eq L iH iJ Q Tq
      hH hJ hft hqc haff hQuotient
    have he : HomogeneousQuotientOrbitR8.canonicalOrbit L iH iJ hH hJ hft hqc haff
        hQuotient Q Tq=O := ho
    exact he ▸ HomogeneousQuotientOrbitR8.canonicalFactor L iH iJ hH hJ hft hqc haff
      hQuotient Q Tq (SpecialLinearFiniteProductIntegralR8.product_reduced L I i₀ (Fin (r+1))) hOrbit)

variable {N M : Type*} [Group N] [Group M]
variable (a : N →* (base L ⟶ (ambient L I).X))
variable (eta : M →* (base L ⟶ (ambient L I).X))
variable (ha : ∀n,a n ≫ (SpecialLinearPolynomialSchemeR8.word L I p f c v).hom.hom=a n)
variable (heta : ∀m,eta m ≫ (SpecialLinearPolynomialSchemeR8.word L I p f c v).hom.hom=eta m)
variable (s : M → Aut (SpecialLinearSkewStrictFamilyR8.group L I w b e 0))
variable (hs : ∀m,Normalizes L (i:=SpecialLinearSkewStrictFamilyR8.inclusion L I p w k b e Y C0 0)
  (eta m) (s m).hom)

abbrev tuple := HomogeneousSkewLangTranslationR8.pointTuple L r (ambient L I) (psi L I p k b e Y)
local notation "aa" => (tuple L I p k b e Y r).comp a
local notation "bb" => (tuple L I p k b e Y r).comp eta
local notation "cH" => (fun d : Fin (r+1)=>fun m=>SpecialLinearVaryingImageNormalizerR8.action L I p w k b e Y C0 eta s hs d.val m)
local notation "c0" => (fun m=>SpecialLinearVaryingImageNormalizerR8.targetAction L I p w k b e Y C0 eta s hs f c v m)
local notation "hcH" => (fun d : Fin (r+1)=>SpecialLinearVaryingImageNormalizerR8.normalizes L I p w k b e Y C0 eta s hs d.val)
local notation "hc0" => SpecialLinearVaryingImageNormalizerR8.target_normalizes_fixed L I p w k b e Y C0 eta s hs f c v heta
local notation "cc" => HomogeneousSkewLangTranslationR8.targetRestriction L r Hs (head L I w c v) cH c0
local notation "ch" => HomogeneousSkewLangTranslationR8.component_normalizes L r (ambient L I) Hs (inclusions L I p w k b e Y C0 r) (psi L I p k b e Y) eta cH hcH
local notation "cj" => HomogeneousSkewLangTranslationR8.target_normalizes L r (ambient L I) Hs (head L I w c v) (inclusions L I p w k b e Y C0 r) (headInclusion L I p w C0 f c v) (psi L I p k b e Y) eta cH c0 hcH hc0
local notation "cs" => HomogeneousLangProductTranslationDataR8.sourceRestriction L (Fin (r+1)) Hs cH
local notation "ct" => HomogeneousLangProductTranslationDataR8.targetRestriction L (Fin (r+1)) Js cc
local notation "hcs" => HomogeneousLangProductTranslationDataR8.source_normalizes L (Fin (r+1)) Gs Hs (inclusions L I p w k b e Y C0 r) bb cH ch
local notation "hct" => HomogeneousLangProductTranslationDataR8.target_normalizes L (Fin (r+1)) Gs Js (targetInclusions L I p w k b e Y C0 f c v r) bb cc cj
local notation "haT" => (fun n=>HomogeneousSkewLangTranslationR8.pointTuple_fixed L r (ambient L I) (psi L I p k b e Y) sigma (F L I p f c v) hpower (a n) (ha n))
local notation "hbT" => (fun m=>HomogeneousSkewLangTranslationR8.pointTuple_fixed L r (ambient L I) (psi L I p k b e Y) sigma (F L I p f c v) hpower (eta m) (heta m))
local notation "OSquare" => orbit_square L I p w k b e Y C0 f c v r hQuotient

def action : (N × M) →* Aut (locus L I p w k b e Y C0 f c v r sigma hpower hQuotient) :=
  HomogeneousLangTranslationActionR8.action L iH iJ Q Tq Pq O OSquare Skew Step Square
    aa bb cs ct hcs hct haT hbT

theorem action_on_lift (n : N) (m : M) (A : Over (Spec (CommRingCat.of L)))
    (y : A ⟶ locus L I p w k b e Y C0 f c v r sigma hpower hQuotient)
    (g : A ⟶ (∏ᶜ Gs).X)
    (hy : y ≫ toQuotient L I p w k b e Y C0 f c v r sigma hpower hQuotient=g ≫ (Q).quotientMap) :
    (y ≫ (action L I p w k b e Y C0 f c v r sigma hpower hQuotient a eta ha heta s hs (n,m)).hom) ≫
      toQuotient L I p w k b e Y C0 f c v r sigma hpower hQuotient =
      ((baseMap L A ≫ tuple L I p k b e Y r (a n))*g*
        (baseMap L A ≫ tuple L I p k b e Y r (eta m))⁻¹) ≫ (Q).quotientMap :=
  HomogeneousLangTranslationActionR8.action_on_lift L iH iJ Q Tq Pq O OSquare Skew Step Square
    aa bb cs ct hcs hct haT hbT n m A y g hy

theorem tuple_coordinate (x : base L ⟶ (ambient L I).X) (d : Fin (r+1)) :
    GroupSchemeProductNormalizerR8.pointProjection L (Fin (r+1)) Gs d
      (tuple L I p k b e Y r x)=x ≫ (psi L I p k b e Y^d.val : End (ambient L I)).hom.hom :=
  HomogeneousSkewLangTranslationR8.pointTuple_coordinate L r (ambient L I) (psi L I p k b e Y) x d

theorem tuple_zero (x : base L ⟶ (ambient L I).X) :
    GroupSchemeProductNormalizerR8.pointProjection L (Fin (r+1)) Gs 0
      (tuple L I p k b e Y r x)=x :=
  HomogeneousSkewLangTranslationR8.pointTuple_zero L r (ambient L I) (psi L I p k b e Y) x

end Feit.VaryingSkewSpecialLinearLangR8
