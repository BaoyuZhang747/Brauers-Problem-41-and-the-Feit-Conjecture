import Feit.VaryingSkewSpecialLinearLangR8

/-! The actual varying-image carrier reduces to the original one-factor
Lang carrier, with its original N times M action. All factor quotients and
the quotient by the product of full intersections are constructed from the
registered homogeneous quotient input. The finite-product quotient clause
is used only for its canonical comparison. There is no constant-family
comparison, inverse Frobenius or supplied equivariance in these endpoints. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
set_option quotPrecheck false
namespace Feit.VaryingSkewLangReductionR8
open AlgebraicHomogeneousQuotientStatementR8 AlgebraicSchemeActionR8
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
local notation "G" => VaryingSkewSpecialLinearLangR8.ambient L I
local notation "Gs" => VaryingSkewSpecialLinearLangR8.ambientFactors L I r
local notation "Hs" => VaryingSkewSpecialLinearLangR8.radicals L I w b e r
local notation "J0" => VaryingSkewSpecialLinearLangR8.head L I w c v
local notation "Js" => VaryingSkewSpecialLinearLangR8.targets L I w b e c v r
local notation "ii" => VaryingSkewSpecialLinearLangR8.inclusions L I p w k b e Y C0 r
local notation "j0" => VaryingSkewSpecialLinearLangR8.headInclusion L I p w C0 f c v
local notation "jj" => VaryingSkewSpecialLinearLangR8.targetInclusions L I p w k b e Y C0 f c v r
local notation "hi" => (fun d : Fin (r+1)=>SpecialLinearSkewStrictFamilyR8.inclusion_closed L I p w k b e Y C0 d.val)
local notation "hj0" => SpecialLinearSkewStrictFamilyR8.inclusion_closed L I p w f c v 1 C0 1
local notation "hj" => HomogeneousQuotientSkewOrbitR8.targetClosed L r G Hs J0 ii j0 hi hj0
local notation "hft" => SpecialLinearStrictAlgebraicR8.ambient_locallyOfFiniteType L I
local notation "hqc" => SpecialLinearStrictAlgebraicR8.ambient_quasiCompact L I
local notation "haff" => SpecialLinearStrictAlgebraicR8.ambient_isAffine L I
local notation "hHft" => (fun d : Fin (r+1)=>SpecialLinearSkewStrictFamilyR8.group_locallyOfFiniteType L I w b e d.val)
local notation "hHqc" => (fun d : Fin (r+1)=>SpecialLinearSkewStrictFamilyR8.group_quasiCompact L I w b e d.val)
local notation "hJft" => SpecialLinearSkewStrictFamilyR8.group_locallyOfFiniteType L I w c v 1
local notation "hJqc" => SpecialLinearSkewStrictFamilyR8.group_quasiCompact L I w c v 1
local notation "psi" => VaryingSkewSpecialLinearLangR8.psi L I p k b e Y
local notation "Frob" => VaryingSkewSpecialLinearLangR8.F L I p f c v
variable (sigma : Aut (VaryingSkewSpecialLinearLangR8.ambient L I))
variable (hpower : (End.of (SpecialLinearCorrectedPrimeSchemeR8.morphism L I p k b e Y))^(r+1)=
  SpecialLinearPolynomialSchemeR8.word L I p f c v ≫ sigma.hom)
variable (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement L)
local notation "s0" => VaryingSkewSpecialLinearLangR8.wrap L I p w k b e Y C0 f c v r sigma hpower
local notation "ss" => VaryingSkewSpecialLinearLangR8.steps L I p w k b e r
local notation "h0" => SpecialLinearSkewStrictWrapR8.wrap_square L I p w k b e Y C0 f c v r sigma hpower
local notation "hss" => (fun d : Fin r=>SpecialLinearSkewStrictFamilyR8.transition_square L I p w k b e Y C0 d.val)

def radicalQuotient (d : Fin (r+1)) : QuotientData L G (Hs d) (ii d) :=
  Classical.choice (hQuotient G (Hs d) (ii d) hft hqc haff (hHft d) (hHqc d) (hi d))

def headQuotient : QuotientData L G J0 j0 :=
  Classical.choice (hQuotient G J0 j0 hft hqc haff hJft hJqc hj0)
local notation "Q" => radicalQuotient L I p w k b e Y C0 r hQuotient
local notation "R0" => headQuotient L I p w C0 f c v hQuotient
local notation "Tq" => HomogeneousQuotientSkewOrbitR8.factorQuotient L r G Hs J0 ii j0 hi hj0 hft hqc haff hQuotient
local notation "KHs" => (fun d : Fin (r+1)=>pullback (ii d) (jj d))
local notation "ki" => (fun d : Fin (r+1)=>pullback.fst (ii d) (jj d) ≫ ii d)
local notation "prodki" => HomogeneousQuotientFiniteProductR8.inclusion L (Fin (r+1)) Gs KHs ki

def intersectionProductQuotient : QuotientData L (∏ᶜ Gs) (∏ᶜ KHs) prodki :=
  Classical.choice (hQuotient (∏ᶜ Gs) (∏ᶜ KHs) prodki
    (ConstantSkewSpecialLinearLangR8.ambient_finiteType L I r)
    (ConstantSkewSpecialLinearLangR8.ambient_quasiCompact L I r)
    (ConstantSkewSpecialLinearLangR8.ambient_affine L I r)
    (GroupSchemeFiniteProductGeometryR8.locallyOfFiniteType L (Fin (r+1)) KHs
      (fun d=>GroupSchemeIntersectionR8.locallyOfFiniteType L (ii d) (jj d) (hi d) (hj d) hft))
    (GroupSchemeFiniteProductGeometryR8.quasiCompact L (Fin (r+1)) KHs
      (fun d=>GroupSchemeIntersectionR8.quasiCompact L (ii d) (jj d) (hi d) (hj d) hqc))
    (GroupSchemeFiniteProductGeometryR8.inclusion_isClosedImmersion L (Fin (r+1)) Gs KHs ki
      (fun d=>GroupSchemeIntersectionR8.inclusion_isClosedImmersion L (ii d) (jj d) (hi d) (hj d))))

/-- The actual F map on U0 factors through its already-proved full image. -/
def originalStep : Hs 0 ⟶ J0 :=
  ClosedGroupSchemeFactorR8.lift L j0 (ii 0 ≫ Frob) hj0
    (SpecialLinearSkewStrictWrapR8.target_kernel L I p w k b e Y C0 f c v).symm.le

theorem original_square : ii 0 ≫ Frob =
    originalStep L I p w k b e Y C0 f c v r ≫ j0 :=
  (ClosedGroupSchemeFactorR8.lift_fac L _ _ _ _).symm
local notation "sF" => originalStep L I p w k b e Y C0 f c v r
local notation "hF" => original_square L I p w k b e Y C0 f c v r
local notation "O0" => HomogeneousQuotientSkewOrbitCoordinatesR8.initialOrbit L r G Hs J0 ii j0 hi hj0 hft hqc haff hQuotient Q R0
local notation "QG" => VaryingSkewSpecialLinearLangR8.sourceQuotient L I p w k b e Y C0 r hQuotient
local notation "RG" => VaryingSkewSpecialLinearLangR8.targetQuotient L I p w k b e Y C0 f c v r hQuotient
local notation "Pq" => VaryingSkewSpecialLinearLangR8.intersectionQuotient L I p w k b e Y C0 f c v r hQuotient
local notation "Sq" => intersectionProductQuotient L I p w k b e Y C0 f c v r hQuotient
local notation "Xv" => VaryingSkewSpecialLinearLangR8.locus L I p w k b e Y C0 f c v r sigma hpower hQuotient

def originalLocus : Over (Spec (CommRingCat.of L)) :=
  HomogeneousLangFiberR8.locus L (Q 0) R0 Frob sF hF O0
local notation "X0" => originalLocus L I p w k b e Y C0 f c v r hQuotient
variable (hProduct : HomogeneousQuotientFiniteProductInputR8.Statement L)

include hpower in
def reductionIso : Xv ≅ X0 :=
  HomogeneousSkewLangProductR8.reductionIso L r G Hs J0 ii j0 hi hj0 hft hqc haff
    hHft hHqc hJft hJqc hQuotient Q R0 sigma psi s0 ss h0 hss Frob sF hF hpower QG RG Pq Sq hProduct

variable {N M : Type*} [Group N] [Group M]
variable (a : N →* (base L ⟶ (VaryingSkewSpecialLinearLangR8.ambient L I).X)) (eta : M →* (base L ⟶ (VaryingSkewSpecialLinearLangR8.ambient L I).X))
variable (ha : ∀n,a n ≫ (SpecialLinearPolynomialSchemeR8.word L I p f c v).hom.hom=a n)
variable (heta : ∀m,eta m ≫ (SpecialLinearPolynomialSchemeR8.word L I p f c v).hom.hom=eta m)
variable (s : M → Aut (SpecialLinearSkewStrictFamilyR8.group L I w b e 0))
variable (hs : ∀m,Normalizes L (i:=SpecialLinearSkewStrictFamilyR8.inclusion L I p w k b e Y C0 0)
  (eta m) (s m).hom)
local notation "cH" => (fun d : Fin (r+1)=>fun m=>SpecialLinearVaryingImageNormalizerR8.action L I p w k b e Y C0 eta s hs d.val m)
local notation "c0" => (fun m=>SpecialLinearVaryingImageNormalizerR8.targetAction L I p w k b e Y C0 eta s hs f c v m)
local notation "hcH" => (fun d : Fin (r+1)=>SpecialLinearVaryingImageNormalizerR8.normalizes L I p w k b e Y C0 eta s hs d.val)
local notation "hc0" => SpecialLinearVaryingImageNormalizerR8.target_normalizes_fixed L I p w k b e Y C0 eta s hs f c v heta

/-- Original one-factor action, with the SAME N, M and point embeddings. -/
def originalAction : (N × M) →* Aut X0 :=
  HomogeneousSkewLangTranslationR8.originalAction L r G Hs J0 ii j0 hi hj0 hft hqc haff
    hQuotient Q R0 psi Frob sF hF a eta ha heta cH c0 hcH hc0
local notation "red" => reductionIso L I p w k b e Y C0 f c v r sigma hpower hQuotient hProduct
local notation "av" => VaryingSkewSpecialLinearLangR8.action L I p w k b e Y C0 f c v r sigma hpower hQuotient a eta ha heta s hs
local notation "a0" => originalAction L I p w k b e Y C0 f c v r hQuotient a eta ha heta s hs

private def isoSource {C : Type*} [Category C] {X Y : C} (_ : X ≅ Y) : C := X
private def isoTarget {C : Type*} [Category C] {X Y : C} (_ : X ≅ Y) : C := Y

local notation "redRaw" => HomogeneousSkewLangProductR8.reductionIso L r G Hs J0 ii j0 hi hj0 hft hqc haff
  hHft hHqc hJft hJqc hQuotient Q R0 sigma psi s0 ss h0 hss Frob sF hF hpower QG RG Pq Sq hProduct
local notation "avRaw" => HomogeneousSkewLangTranslationR8.productAction L r G Hs J0 ii j0 sigma psi s0 ss h0 hss
  Frob hpower QG RG Pq a eta ha heta cH c0 hcH hc0
local notation "a0Raw" => HomogeneousSkewLangTranslationR8.originalAction L r G Hs J0 ii j0 hi hj0 hft hqc haff
  hQuotient Q R0 psi Frob sF hF a eta ha heta cH c0 hcH hc0

include hpower hProduct in
private theorem source_object_eq : Xv = isoSource redRaw := rfl

include hpower hProduct in
private theorem target_object_eq : X0 = isoTarget redRaw := rfl

include hpower in
private theorem action_hom_heq (x : N × M) : HEq (av x).hom (avRaw x).hom := by rfl

include hpower hProduct in
private theorem reduction_hom_heq : HEq (red).hom (redRaw).hom := by rfl

private theorem original_action_hom_heq (x : N × M) : HEq (a0 x).hom (a0Raw x).hom := by rfl

include hpower hProduct in
private theorem raw_equivariance (x : N × M) :
    (avRaw x).hom ≫ (redRaw).hom = (redRaw).hom ≫ (a0Raw x).hom :=
  HomogeneousSkewLangTranslationR8.reduction_equivariant L r G Hs J0 ii j0 hi hj0 hft hqc haff
    hHft hHqc hJft hJqc hQuotient Q R0 sigma psi s0 ss h0 hss Frob sF hF hpower QG RG Pq Sq hProduct
    a eta ha heta cH c0 hcH hc0 x

private theorem transfer_square_heq {C : Type*} [Category C] {X Y X' Y' : C}
    (a : X ⟶ X) (r : X ⟶ Y) (b : Y ⟶ Y)
    (a' : X' ⟶ X') (r' : X' ⟶ Y') (b' : Y' ⟶ Y')
    (hX : X=X') (hY : Y=Y')
    (ha : HEq a a') (hr : HEq r r') (hb : HEq b b')
    (h : a' ≫ r'=r' ≫ b') : a ≫ r=r ≫ b := by
  cases hX
  cases hY
  rw [eq_of_heq ha,eq_of_heq hr,eq_of_heq hb]
  exact h

include hpower hProduct in
/-- Equivariance is derived from the canonical quotient projections. -/
theorem reduction_equivariant (x : N × M) :
    (av x).hom ≫ (red).hom = (red).hom ≫ (a0 x).hom :=
  transfer_square_heq (av x).hom (red).hom (a0 x).hom
    (avRaw x).hom (redRaw).hom (a0Raw x).hom
    (source_object_eq L I p w k b e Y C0 f c v r sigma hpower hQuotient hProduct)
    (target_object_eq L I p w k b e Y C0 f c v r sigma hpower hQuotient hProduct)
    (action_hom_heq L I p w k b e Y C0 f c v r sigma hpower hQuotient a eta ha heta s hs x)
    (reduction_hom_heq L I p w k b e Y C0 f c v r sigma hpower hQuotient hProduct)
    (original_action_hom_heq L I p w k b e Y C0 f c v r hQuotient a eta ha heta s hs x)
    (raw_equivariance L I p w k b e Y C0 f c v r sigma hpower hQuotient hProduct a eta ha heta s hs x)

include hpower hProduct in
theorem reduction_zero : (red).hom ≫ HomogeneousLangFiberR8.toQuotient L (Q 0) R0 Frob sF hF O0 =
    VaryingSkewSpecialLinearLangR8.toQuotient L I p w k b e Y C0 f c v r sigma hpower hQuotient ≫
      HomogeneousQuotientFiniteProductR8.comparison L (Fin (r+1)) Gs Hs ii Q QG ≫
        Pi.π (fun d=>(Q d).quotient) 0 :=
  HomogeneousSkewLangProductR8.reductionIso_zero L r G Hs J0 ii j0 hi hj0 hft hqc haff
    hHft hHqc hJft hJqc hQuotient Q R0 sigma psi s0 ss h0 hss Frob sF hF hpower QG RG Pq Sq hProduct

end Feit.VaryingSkewLangReductionR8
