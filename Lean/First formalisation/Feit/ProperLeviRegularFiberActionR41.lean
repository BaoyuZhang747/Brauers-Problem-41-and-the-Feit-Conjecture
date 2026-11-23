import Feit.HomogeneousSkewOriginalSemidirectR8
import Feit.HomogeneousLangFiberProductActionR8
import Feit.HomogeneousSkewFiberSchemeIdentitiesR8

/-! The constant-skew action construction with an arbitrary original group
scheme. Only B0/H is required to be cyclic. The actual lower stabilizer B
is a subgroup of B0, and restriction preserves the same scheme, normal
pair and full diagonal centralizer. No matrix realization is assumed. -/
noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.ProperLeviRegularFiberActionR41
open AlgebraicSchemeActionR8 AlgebraicHomogeneousQuotientStatementR8
open HomogeneousLangFiberR8 CyclicQuotientActionExtension
open CyclicEndomorphismFixedR8 (product)
open SkewEndomorphismNaturalityR8 SkewGroupSchemeFixedR8

variable (k : Type) [Field k]
local instance overFiniteLimits : HasFiniteLimits (Over (Spec (CommRingCat.of k))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits : HasFiniteLimits (Grp (Over (Spec (CommRingCat.of k)))) where
  out _ := inferInstance
variable {U G J : Grp (Over (Spec (CommRingCat.of k)))} (i : U ⟶ G)
variable {A : Type} [Group A] (N B0 : Subgroup A) [N.Normal]
variable (H : Subgroup B0) [H.Normal] (a : B0)
  (K : H →* Aut G) (s : H → Aut U)
  (hs : ∀ h, i ≫ (K h).hom = (s h).hom ≫ i) (r : ℕ)
  (horder : orderOf (QuotientGroup.mk' H a) = r + 1)
  (hgen : Subgroup.zpowers (QuotientGroup.mk' H a) = ⊤)
  (psi : End G)
  (hpsi : ∀ h, (K h).hom ≫ psi = psi ≫ (K (conjugationAction H a h)).hom)
variable (j : J ⟶ product G (r + 1)) [IsClosedImmersion j.hom.hom.left]
variable (Q : QuotientData k (product G (r + 1)) (product U (r + 1)) (productMap i (r + 1)))
  (R : QuotientData k (product G (r + 1)) J j)
  (W : QuotientData k (product G (r + 1))
    (GroupSchemeIntersectionR8.group k (productMap i (r + 1)) j)
    (GroupSchemeIntersectionR8.inclusion k (productMap i (r + 1)) j))
  (orbit : W.quotient ⟶ Q.quotient ⨯ R.quotient)
  (ho : W.quotientMap ≫ orbit = prod.lift Q.quotientMap R.quotientMap)
  (step : product U (r + 1) ⟶ J)
  (hstep : productMap i (r + 1) ≫ skewEnd G (K (powerElement H a)) psi (r + 1) = step ≫ j)
  (hImage : (productMap i (r + 1) ≫
    skewEnd G (K (powerElement H a)) psi (r + 1)).hom.hom.left.ker = j.hom.hom.left.ker)
variable (eta : N →* (base k ⟶ G.X)) (F : End G)
  (hF : ∀ n, eta n ≫ F.hom.hom = eta n)
  (hpower : (psi ^ (r + 1) : End G) = F ≫ (K (powerElement H a)).hom)
  (hK : ∀ (h : H) n, eta n ≫ (K h).hom.hom.hom = eta (SkewLeviFiberProduct.action N B0 h n))
  (ha : ∀ n, eta n ≫ psi.hom.hom = eta (SkewLeviFiberProduct.action N B0 a n))

local notation "inc" => productMap i (r + 1)
local notation "Phi" => skewEnd G (K (powerElement H a)) psi (r + 1)
local notation "X" => locus k Q R Phi step hstep orbit
local notation "etaT" => HomogeneousSkewOriginalPointCovarianceR8.tuple k r G psi eta
local notation "c" => CategoricalSkewAmbientActionR8.ambientAction G H a K r horder hgen
local notation "cU" => CategoricalSkewRadicalActionR8.radicalRestriction i H a K s hs r horder hgen
local notation "hcU" => CategoricalSkewRadicalActionR8.radical_square i H a K s hs r horder hgen
local notation "hcF" => CategoricalSkewAmbientCommutationR8.ambient_commutes G H a K r horder hgen psi hpsi
local notation "cJ" => HomogeneousLangImageActionR8.targetRestriction k inc j Phi hImage c cU hcU hcF
local notation "hcJ" => HomogeneousLangImageActionR8.target_square k inc j Phi hImage c cU hcU hcF
local notation "hcov" => HomogeneousSkewOriginalPointCovarianceR8.covariance k r G psi eta
  (SkewLeviFiberProduct.action N B0) H a K horder hgen hK ha
local notation "htF" => HomogeneousSkewOriginalSemidirectR8.tuple_fixed k H a K r psi eta F hF hpower

/-- The fiber action is constructed from the original scheme maps and field
generator; an action on the full product is not an input. -/
def action : OddDualityFiberGeometryR2.Ambient N B0 →* Aut X :=
  HomogeneousLangFiberProductActionR8.action k inc j Q R W orbit ho Phi step hstep
    N B0 etaT c cU cJ hcU hcJ hcov htF hcF

local notation "act" => action k i N B0 H a K s hs r horder hgen psi hpsi
  j Q R W orbit ho step hstep hImage eta F hF hpower hK ha

variable (hNH : N.subgroupOf B0 ≤ H)
  (hi : ∀ m : (N ⊓ B0 : Subgroup A),
    (K (HomogeneousSkewFiberSchemeIdentitiesR8.intersectionIntoH N B0 H hNH m)).hom.hom.hom =
      SchemeGroupTranslationsR8.translate k G
        (eta (HomogeneousSkewFiberSchemeIdentitiesR8.intersectionToN N B0 m))
        (eta (HomogeneousSkewFiberSchemeIdentitiesR8.intersectionToN N B0 m)))

include hNH ha hi in
private theorem product_inner (m : (N ⊓ B0 : Subgroup A)) :
    (c (HomogeneousLangFiberProductActionR8.normalToB N B0 m)).hom.hom.hom =
      SchemeGroupTranslationsR8.translate k (product G (r + 1))
        (etaT (HomogeneousLangFiberProductActionR8.normalToN N B0 m))
        (etaT (HomogeneousLangFiberProductActionR8.normalToN N B0 m)) :=
  HomogeneousSkewFiberSchemeIdentitiesR8.product_inner k r G psi N B0 H a K
    horder hgen hNH eta ha hi m

local notation "hinner" => product_inner k N B0 H a K r horder hgen psi eta ha hNH hi

def normalAction : (N × (N ⊓ B0 : Subgroup A)) →* Aut X :=
  HomogeneousLangFiberProductActionR8.normalAction k inc j Q R W orbit ho Phi step hstep
    N B0 etaT c cU cJ hcU hcJ htF hinner

variable (hC0 : VirtualDiagonalCentralizer.centralizer N ≤ B0)
  (hCH : (VirtualDiagonalCentralizer.centralizer N).subgroupOf B0 ≤ H)
  (hzero : ∀ m : (VirtualDiagonalCentralizer.centralizer N ⊓ B0 : Subgroup A),
    K (HomogeneousSkewFiberSchemeIdentitiesR8.intersectionIntoH
      (VirtualDiagonalCentralizer.centralizer N) B0 H hCH m) = 1)

include hzero in
private theorem product_centralizer (d : VirtualDiagonalCentralizer.centralizer N) :
    c ⟨d.val, hC0 d.property⟩ = 1 :=
  HomogeneousSkewFiberSchemeIdentitiesR8.product_kernel k r G
    (VirtualDiagonalCentralizer.centralizer N) B0 H a K horder hgen hCH hzero
      ⟨d.val, d.property, hC0 d.property⟩

variable (B : Subgroup A) (hB : B ≤ B0)

private def ambientInclusion : OddDualityFiberGeometryR2.Ambient N B →*
    OddDualityFiberGeometryR2.Ambient N B0 where
  toFun z := ⟨(z.val.1, ⟨z.val.2.val, hB z.val.2.property⟩), z.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Restrict to the actual beta stabilizer; the quotient A/N is unrestricted. -/
def restrictedAction : OddDualityFiberGeometryR2.Ambient N B →* Aut X :=
  (act).comp (ambientInclusion N B0 B hB)

local notation "restricted" => restrictedAction k i N B0 H a K s hs r horder hgen psi hpsi
  j Q R W orbit ho step hstep hImage eta F hF hpower hK ha B hB

/-- The same normal pair, with its literal lower inclusion, acts by the
original two-sided translation action on this same skew Lang scheme. -/
theorem normal_restriction (x : N × (N ⊓ B : Subgroup A)) :
    restricted (OddDualityFiberGeometryR2.normalInclusion N B x) =
      normalAction k i N B0 H a K s hs r horder hgen psi hpsi
        j Q R W orbit ho step hstep hImage eta F hF hpower ha hNH hi
          (x.1, ⟨x.2.val, x.2.property.1, hB x.2.property.2⟩) :=
  HomogeneousLangFiberProductActionR8.normal_restriction k inc j Q R W orbit ho Phi step hstep
    N B0 etaT c cU cJ hcU hcJ hcov htF hcF hinner
      (x.1, ⟨x.2.val, x.2.property.1, hB x.2.property.2⟩)

include hNH hi in
theorem normal_on_lift (n : N) (m : (N ⊓ B : Subgroup A))
    (T : Over (Spec (CommRingCat.of k))) (y : T ⟶ X) (g : T ⟶ (product G (r + 1)).X)
    (hy : y ≫ toQuotient k Q R Phi step hstep orbit = g ≫ Q.quotientMap) :
    (y ≫ (restricted (OddDualityFiberGeometryR2.normalInclusion N B (n, m))).hom) ≫
      toQuotient k Q R Phi step hstep orbit =
        ((baseMap k T ≫ etaT n) * g *
          (baseMap k T ≫ etaT ⟨m.val, m.property.1⟩)⁻¹) ≫ Q.quotientMap :=
  HomogeneousLangFiberProductActionR8.normal_on_lift k inc j Q R W orbit ho Phi step hstep
    N B0 etaT c cU cJ hcU hcJ hcov htF hcF hinner n
      ⟨m.val, m.property.1, hB m.property.2⟩ T y g hy

include hzero in
/-- The complete diagonal centralizer acts trivially as a scheme
automorphism, before taking cohomology or characters. -/
theorem diagonal_identity (hC : VirtualDiagonalCentralizer.centralizer N ≤ B)
    (d : VirtualDiagonalCentralizer.centralizer N) :
    restricted (VirtualDiagonalCentralizer.diagonalInclusion N B hC d) = 1 :=
  HomogeneousLangFiberProductActionR8.diagonal_identity k inc j Q R W orbit ho Phi step hstep
    N B0 etaT c cU cJ hcU hcJ hcov htF hcF (hC.trans hB)
    (product_centralizer k N B0 H a K r horder hgen (hC.trans hB) hCH hzero) d

end Feit.ProperLeviRegularFiberActionR41
