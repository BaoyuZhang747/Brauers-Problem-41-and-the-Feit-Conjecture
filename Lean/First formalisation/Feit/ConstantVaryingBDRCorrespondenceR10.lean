import Feit.ConstantSkewSpecialLinearLangR8
import Feit.VaryingSkewSpecialLinearLangR8

/-! WORK ONLY. The actual two-edge incidence correspondence for the constant
and varying radicals in the SAME product special-linear group. The middle
quotient is the already constructed varying quotient. Both edge relations
are constructed from full scheme-theoretic intersections and the registered
homogeneous quotient clause. The closing graph uses the actual constant
skew word and its already proved subgroup square.

The deletion object is a literal pullback over the first quotient. Its map
to the original constant Lang locus forgets the middle coset. No closedness,
affine-fibre theorem, open-complement vanishing, scheme isomorphism or
cohomological comparison is assumed or proved here. In particular the name
`deletionLocus` does not assert the BDR closedness theorem.

Source target: BDR2017, section6.A, printed649, Lemma6.1, for sequence
(V1,V2)=(Uconstant,Uvarying), j=2, V3=S(Uconstant). Exact parabolic/common-Levi
recognition and fixed-C cohomological applicability remain separate.
-/
noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option quotPrecheck false
namespace Feit.ConstantVaryingBDRCorrespondenceR10
open AlgebraicHomogeneousQuotientStatementR8

variable (L I : Type) [Field L] [IsAlgClosed L] [Fintype I] [DecidableEq I]
  (p : ℕ) [Fact p.Prime] [CharP L p] (w : I → ℤ)
  (k : ℕ) (b : Bool) (e : Equiv.Perm I)
  (Y C0 : Matrix.GeneralLinearGroup I L) (r : ℕ)
local instance overFiniteLimits : HasFiniteLimits (Over (Spec (CommRingCat.of L))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits : HasFiniteLimits (Grp (Over (Spec (CommRingCat.of L)))) where
  out _ := inferInstance
variable (sigma : Aut (SpecialLinearStrictAlgebraicR8.ambientGroup L I))
  (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement L)

local notation "Gs" => ConstantSkewSpecialLinearLangR8.ambientFactors L I r
local notation "Cs" => ConstantSkewSpecialLinearLangR8.radicalFactors L I w b e r
local notation "Ts" => ConstantSkewSpecialLinearLangR8.imageFactors L I w b e r
local notation "ci" => ConstantSkewSpecialLinearLangR8.constantInclusion L I p w k b e Y C0 r
local notation "vi" => VaryingSkewSpecialLinearLangR8.radicalInclusion L I p w k b e Y C0 r
local notation "ti" => ConstantSkewSpecialLinearLangR8.imageInclusion L I p w k b e Y C0 r sigma
local notation "hc" => ConstantSkewSpecialLinearLangR8.constantInclusion_closed L I p w k b e Y C0 r
local notation "hv" => VaryingSkewSpecialLinearLangR8.radicalInclusion_closed L I p w k b e Y C0 r
local notation "ht" => ConstantSkewSpecialLinearLangR8.imageInclusion_closed L I p w k b e Y C0 r sigma
local notation "hft" => ConstantSkewSpecialLinearLangR8.ambient_finiteType L I r
local notation "hqc" => ConstantSkewSpecialLinearLangR8.ambient_quasiCompact L I r
local notation "haff" => ConstantSkewSpecialLinearLangR8.ambient_affine L I r
local notation "Qv" => VaryingSkewSpecialLinearLangR8.sourceQuotient L I p w k b e Y C0 r hQuotient
local notation "S" => ConstantSkewSpecialLinearLangR8.skewWord L I p k b e Y r sigma
local notation "step" => ConstantSkewSpecialLinearLangR8.radicalStep L I p w k b e r
local notation "square" => ConstantSkewSpecialLinearLangR8.radical_square L I p w k b e Y C0 r sigma

variable (Qc : QuotientData L
  (∏ᶜ ConstantSkewSpecialLinearLangR8.ambientFactors L I r)
  (∏ᶜ ConstantSkewSpecialLinearLangR8.radicalFactors L I w b e r)
  (ConstantSkewSpecialLinearLangR8.constantInclusion L I p w k b e Y C0 r))
  (Tc : QuotientData L
    (∏ᶜ ConstantSkewSpecialLinearLangR8.ambientFactors L I r)
    (∏ᶜ ConstantSkewSpecialLinearLangR8.imageFactors L I w b e r)
    (ConstantSkewSpecialLinearLangR8.imageInclusion L I p w k b e Y C0 r sigma))

def firstIntersection :=
  HomogeneousQuotientOrbitR8.intersectionQuotient L ci vi hc hv hft hqc haff hQuotient

def secondIntersection :=
  HomogeneousQuotientOrbitR8.intersectionQuotient L vi ti hv ht hft hqc haff hQuotient

def firstOrbit :
    (firstIntersection L I p w k b e Y C0 r hQuotient).quotient ⟶ Qc.quotient ⨯ (Qv).quotient :=
  HomogeneousQuotientOrbitR8.canonicalOrbit L ci vi hc hv hft hqc haff hQuotient Qc Qv

def secondOrbit :
    (secondIntersection L I p w k b e Y C0 r sigma hQuotient).quotient ⟶ (Qv).quotient ⨯ Tc.quotient :=
  HomogeneousQuotientOrbitR8.canonicalOrbit L vi ti hv ht hft hqc haff hQuotient Qv Tc


/-- Composable actual incidence edges, matched at the varying quotient. -/
def paths : Over (Spec (CommRingCat.of L)) :=
  pullback ((firstOrbit L I p w k b e Y C0 r hQuotient Qc) ≫ prod.snd) ((secondOrbit L I p w k b e Y C0 r sigma hQuotient Tc) ≫ prod.fst)

def boundary : paths L I p w k b e Y C0 r sigma hQuotient Qc Tc ⟶
    Qc.quotient ⨯ Tc.quotient :=
  prod.lift
    (pullback.fst ((firstOrbit L I p w k b e Y C0 r hQuotient Qc) ≫ prod.snd) ((secondOrbit L I p w k b e Y C0 r sigma hQuotient Tc) ≫ prod.fst) ≫ (firstOrbit L I p w k b e Y C0 r hQuotient Qc) ≫ prod.fst)
    (pullback.snd ((firstOrbit L I p w k b e Y C0 r hQuotient Qc) ≫ prod.snd) ((secondOrbit L I p w k b e Y C0 r sigma hQuotient Tc) ≫ prod.fst) ≫ (secondOrbit L I p w k b e Y C0 r sigma hQuotient Tc) ≫ prod.snd)


/-- The two-edge incidence locus with the original closing skew graph. -/
def twoEdgeLocus : Over (Spec (CommRingCat.of L)) :=
  HomogeneousLangFiberR8.locus L Qc Tc S step square (boundary L I p w k b e Y C0 r sigma hQuotient Qc Tc)

def twoEdgeToQuotient : twoEdgeLocus L I p w k b e Y C0 r sigma hQuotient Qc Tc ⟶
    Qc.quotient :=
  HomogeneousLangFiberR8.toQuotient L Qc Tc S step square (boundary L I p w k b e Y C0 r sigma hQuotient Qc Tc)

local notation "Xc" => ConstantSkewSpecialLinearLangR8.locus L I p w k b e Y C0 r sigma hQuotient Qc Tc
local notation "O02" => ConstantSkewSpecialLinearLangR8.canonicalOrbit L I p w k b e Y C0 r sigma hQuotient Qc Tc

/-- Literal projection of the SAME existing constant Lang locus. -/
def constantToQuotient : Xc ⟶ Qc.quotient :=
  HomogeneousLangFiberR8.toQuotient L Qc Tc S step square O02


/-- The additional direct incidence condition, expressed by an actual pullback. -/
def deletionLocus : Over (Spec (CommRingCat.of L)) := pullback (twoEdgeToQuotient L I p w k b e Y C0 r sigma hQuotient Qc Tc) (constantToQuotient L I p w k b e Y C0 r sigma hQuotient Qc Tc)

def deletionToTwoEdge : deletionLocus L I p w k b e Y C0 r sigma hQuotient Qc Tc ⟶
    twoEdgeLocus L I p w k b e Y C0 r sigma hQuotient Qc Tc :=
  pullback.fst (twoEdgeToQuotient L I p w k b e Y C0 r sigma hQuotient Qc Tc) (constantToQuotient L I p w k b e Y C0 r sigma hQuotient Qc Tc)

def forgetMiddle : deletionLocus L I p w k b e Y C0 r sigma hQuotient Qc Tc ⟶ Xc :=
  pullback.snd (twoEdgeToQuotient L I p w k b e Y C0 r sigma hQuotient Qc Tc) (constantToQuotient L I p w k b e Y C0 r sigma hQuotient Qc Tc)

theorem deletion_square :
    deletionToTwoEdge L I p w k b e Y C0 r sigma hQuotient Qc Tc ≫ (twoEdgeToQuotient L I p w k b e Y C0 r sigma hQuotient Qc Tc) =
      forgetMiddle L I p w k b e Y C0 r sigma hQuotient Qc Tc ≫ (constantToQuotient L I p w k b e Y C0 r sigma hQuotient Qc Tc) :=
  pullback.condition

end Feit.ConstantVaryingBDRCorrespondenceR10
