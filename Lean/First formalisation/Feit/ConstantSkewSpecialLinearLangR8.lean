import Feit.SpecialLinearSkewStrictFamilyR8
import Feit.SpecialLinearConjugateAmbientSchemeR8
import Feit.GroupSchemeFiniteProductGeometryR8
import Feit.HomogeneousQuotientSkewWordR8
import Feit.HomogeneousLangGeometryR8

/-! The actual constant-product Lang carrier, constructed from the checked
C0-general strict family and the registered homogeneous quotient/orbit inputs.
The radical is the constant product U0^(r+1). The image has head inclusion
j1 followed by sigma.inv, and tail inclusions j1. In particular it is not
the varying product of iterated images used in the forward graph reduction.
The automorphism sigma remains arbitrary; reducedness of the Lang locus and
identification of the schematic image are separate obligations.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.ConstantSkewSpecialLinearLangR8
open AlgebraicHomogeneousQuotientStatementR8
open HomogeneousQuotientFiniteProductR8 HomogeneousQuotientProductNaturalityR8

variable (L I : Type) [Field L] [IsAlgClosed L] [Fintype I] [DecidableEq I]
variable (p : ℕ) [Fact p.Prime] [CharP L p]
variable (w : I → ℤ) (k : ℕ) (b : Bool) (e : Equiv.Perm I)
variable (Y C0 : Matrix.GeneralLinearGroup I L) (r : ℕ)

local instance overFiniteLimits : HasFiniteLimits (Over (Spec (CommRingCat.of L))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits : HasFiniteLimits (Grp (Over (Spec (CommRingCat.of L)))) where
  out _ := inferInstance

abbrev ambient := SpecialLinearStrictAlgebraicR8.ambientGroup L I
abbrev radical (n : ℕ) := SpecialLinearSkewStrictFamilyR8.group L I w b e n
abbrev radicalInclusion (n : ℕ) :=
  SpecialLinearSkewStrictFamilyR8.inclusion L I p w k b e Y C0 n
abbrev firstStep := SpecialLinearSkewStrictFamilyR8.transition L I p w k b e 0
abbrev correctedWord := SpecialLinearCorrectedPrimeSchemeR8.morphism L I p k b e Y

abbrev ambientFactors : Fin (r+1) → Grp (Over (Spec (CommRingCat.of L))) :=
  fun _ => ambient L I
abbrev radicalFactors : Fin (r+1) → Grp (Over (Spec (CommRingCat.of L))) :=
  fun _ => radical L I w b e 0
abbrev imageFactors : Fin (r+1) → Grp (Over (Spec (CommRingCat.of L))) :=
  fun _ => radical L I w b e 1

def constantInclusion : (∏ᶜ radicalFactors L I w b e r) ⟶
    ∏ᶜ ambientFactors L I r :=
  inclusion L (Fin (r+1)) (ambientFactors L I r) (radicalFactors L I w b e r)
    (fun _ => radicalInclusion L I p w k b e Y C0 0)

variable (sigma : Aut (ambient L I))

def imageInclusionAt : ∀ d : Fin (r+1), imageFactors L I w b e r d ⟶ ambient L I :=
  Fin.cases (radicalInclusion L I p w k b e Y C0 1 ≫ sigma.inv)
    (fun _ => radicalInclusion L I p w k b e Y C0 1)

def imageInclusion : (∏ᶜ imageFactors L I w b e r) ⟶ ∏ᶜ ambientFactors L I r :=
  inclusion L (Fin (r+1)) (ambientFactors L I r) (imageFactors L I w b e r)
    (imageInclusionAt L I p w k b e Y C0 r sigma)

def skewWord : End (∏ᶜ ambientFactors L I r) :=
  SkewGroupSchemeFixedR8.skewEnd (ambient L I) sigma
    (End.of (correctedWord L I p k b e Y)) (r+1)

def radicalStep : (∏ᶜ radicalFactors L I w b e r) ⟶ ∏ᶜ imageFactors L I w b e r :=
  groupMap L (Fin (r+1)) (radicalFactors L I w b e r) (imageFactors L I w b e r)
    (HomogeneousQuotientSkewWordR8.predecessor r) (fun _ => firstStep L I p w k b e)

theorem radical_square :
    constantInclusion L I p w k b e Y C0 r ≫ skewWord L I p k b e Y r sigma =
      radicalStep L I p w k b e r ≫ imageInclusion L I p w k b e Y C0 r sigma := by
  have hs (d : Fin (r+1)) :
      radicalInclusion L I p w k b e Y C0 0 ≫
        HomogeneousQuotientSkewWordR8.ambientStep L r (ambient L I) sigma
          (End.of (correctedWord L I p k b e Y)) d =
      firstStep L I p w k b e ≫ imageInclusionAt L I p w k b e Y C0 r sigma d := by
    refine Fin.cases ?_ (fun _ => ?_) d
    · simpa only [HomogeneousQuotientSkewWordR8.ambientStep, imageInclusionAt,
        Fin.cases_zero, Category.assoc] using
        congrArg (fun f => f ≫ sigma.inv)
          (SpecialLinearSkewStrictFamilyR8.transition_square L I p w k b e Y C0 0)
    · exact SpecialLinearSkewStrictFamilyR8.transition_square L I p w k b e Y C0 0
  simpa only [constantInclusion, imageInclusion, radicalStep, skewWord,
    HomogeneousQuotientSkewWordR8.groupMap_eq_skew] using
    inclusion_square L (Fin (r+1)) (ambientFactors L I r) (radicalFactors L I w b e r)
      (ambientFactors L I r) (imageFactors L I w b e r)
      (fun _ => radicalInclusion L I p w k b e Y C0 0)
      (imageInclusionAt L I p w k b e Y C0 r sigma)
      (HomogeneousQuotientSkewWordR8.predecessor r)
      (HomogeneousQuotientSkewWordR8.ambientStep L r (ambient L I) sigma
        (End.of (correctedWord L I p k b e Y)))
      (fun _ => firstStep L I p w k b e) hs

theorem constantInclusion_closed :
    IsClosedImmersion (constantInclusion L I p w k b e Y C0 r).hom.hom.left :=
  GroupSchemeFiniteProductGeometryR8.inclusion_isClosedImmersion L (Fin (r+1))
    (ambientFactors L I r) (radicalFactors L I w b e r)
    (fun _ => radicalInclusion L I p w k b e Y C0 0)
    (fun _ => SpecialLinearSkewStrictFamilyR8.inclusion_closed L I p w k b e Y C0 0)

theorem imageInclusion_closed :
    IsClosedImmersion (imageInclusion L I p w k b e Y C0 r sigma).hom.hom.left := by
  apply GroupSchemeFiniteProductGeometryR8.inclusion_isClosedImmersion
  intro d
  refine Fin.cases ?_ (fun _ => ?_) d
  · letI : IsClosedImmersion
        (radicalInclusion L I p w k b e Y C0 1).hom.hom.left :=
      SpecialLinearSkewStrictFamilyR8.inclusion_closed L I p w k b e Y C0 1
    letI : IsIso sigma.inv.hom.hom.left := by
      change IsIso (((Grp.forget (Over (Spec (CommRingCat.of L)))) ⋙
        Over.forget _).mapIso sigma).inv
      infer_instance
    change IsClosedImmersion
      ((radicalInclusion L I p w k b e Y C0 1).hom.hom.left ≫ sigma.inv.hom.hom.left)
    infer_instance
  · exact SpecialLinearSkewStrictFamilyR8.inclusion_closed L I p w k b e Y C0 1

theorem ambient_affine : IsAffine (∏ᶜ ambientFactors L I r).X.left :=
  GroupSchemeFiniteProductGeometryR8.isAffine L (Fin (r+1)) (ambientFactors L I r)
    (fun _ => SpecialLinearStrictAlgebraicR8.ambient_isAffine L I)

theorem ambient_finiteType : LocallyOfFiniteType (∏ᶜ ambientFactors L I r).X.hom :=
  GroupSchemeFiniteProductGeometryR8.locallyOfFiniteType L (Fin (r+1)) (ambientFactors L I r)
    (fun _ => SpecialLinearStrictAlgebraicR8.ambient_locallyOfFiniteType L I)

theorem ambient_quasiCompact : QuasiCompact (∏ᶜ ambientFactors L I r).X.hom :=
  GroupSchemeFiniteProductGeometryR8.quasiCompact L (Fin (r+1)) (ambientFactors L I r)
    (fun _ => SpecialLinearStrictAlgebraicR8.ambient_quasiCompact L I)

variable (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement L)
variable (Q : QuotientData L (∏ᶜ ambientFactors L I r) (∏ᶜ radicalFactors L I w b e r)
    (constantInclusion L I p w k b e Y C0 r))
variable (T : QuotientData L (∏ᶜ ambientFactors L I r) (∏ᶜ imageFactors L I w b e r)
    (imageInclusion L I p w k b e Y C0 r sigma))

def canonicalOrbit :=
  HomogeneousQuotientOrbitR8.canonicalOrbit L
    (constantInclusion L I p w k b e Y C0 r)
    (imageInclusion L I p w k b e Y C0 r sigma)
    (constantInclusion_closed L I p w k b e Y C0 r)
    (imageInclusion_closed L I p w k b e Y C0 r sigma)
    (ambient_finiteType L I r) (ambient_quasiCompact L I r) (ambient_affine L I r)
    hQuotient Q T

/-- Exact canonical full-intersection pullback; no reducedness is built into it. -/
def locus : Over (Spec (CommRingCat.of L)) :=
  HomogeneousLangFiberR8.locus L Q T (skewWord L I p k b e Y r sigma)
    (radicalStep L I p w k b e r) (radical_square L I p w k b e Y C0 r sigma)
    (canonicalOrbit L I p w k b e Y C0 r sigma hQuotient Q T)

/-- Ambient product reducedness is visible here. It is not reducedness of the
Lang locus, and no product reducedness theorem is claimed by this draft. -/
def geometry (hAmbient : IsReduced (∏ᶜ ambientFactors L I r).X.left)
    (hOrbit : ReducedOrbitImmersionInputR8.Statement L) :
    ClassicalCompactSupportInterfaceR8.Geometry L :=
  HomogeneousLangGeometryR8.geometry L
    (constantInclusion L I p w k b e Y C0 r)
    (imageInclusion L I p w k b e Y C0 r sigma)
    (constantInclusion_closed L I p w k b e Y C0 r)
    (imageInclusion_closed L I p w k b e Y C0 r sigma)
    (ambient_finiteType L I r) (ambient_quasiCompact L I r) (ambient_affine L I r)
    hAmbient hQuotient hOrbit Q T (skewWord L I p k b e Y r sigma)
    (radicalStep L I p w k b e r) (radical_square L I p w k b e Y C0 r sigma)

abbrev leviFactors : Fin (r+1) → Grp (Over (Spec (CommRingCat.of L))) :=
  fun _ => SpecialLinearCentralizerSchemeR6.specialGroup L I w

def leviInclusion : (∏ᶜ leviFactors L I w r) ⟶ ∏ᶜ ambientFactors L I r :=
  inclusion L (Fin (r+1)) (ambientFactors L I r) (leviFactors L I w r)
    (fun _ => SpecialLinearConjugateAmbientSchemeR8.inclusion L I w C0)

/-- Literal positive coordinatewise polynomial Frobenius; the exponent is a
separate natural number, never an arbitrary endomorphism named Frobenius. -/
def productPower (t : ℕ) : End (∏ᶜ ambientFactors L I r) :=
  End.of (groupMap L (Fin (r+1)) (ambientFactors L I r) (ambientFactors L I r)
    id (fun _ => SpecialLinearPolynomialSchemeR8.power L I p t))

end Feit.ConstantSkewSpecialLinearLangR8
