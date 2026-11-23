import Feit.ConstantSkewLangActionR8
import Feit.HomogeneousLangFiberProductActionR8
import Feit.HomogeneousSkewFiberSchemeIdentitiesR8
import Feit.SkewLeviCompactSupportR8

/-! The exact constant skew carrier carries the original fibre action.
The normal restriction and diagonal identity are derived from actual
base-scheme inner/scalar actions; compact support uses this derived
diagonal identity. Cohomological contraction remains separate. -/
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.ConstantSkewLangFiberActionR8
open AlgebraicHomogeneousQuotientStatementR8 AlgebraicSchemeActionR8
open ConstantSkewSpecialLinearLangR8 ConstantSkewLangActionR8 HomogeneousLangFiberR8
open CyclicQuotientActionExtension
variable (L I : Type) [Field L] [IsAlgClosed L] [Fintype I] [DecidableEq I]
variable (p : ℕ) [Fact p.Prime] [CharP L p]
variable (w : I → ℤ) (k : ℕ) (b : Bool) (e : Equiv.Perm I)
variable (Y C0 : Matrix.GeneralLinearGroup I L) (r : ℕ)
local instance overFiniteLimits : HasFiniteLimits (Over (Spec (CommRingCat.of L))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits : HasFiniteLimits (Grp (Over (Spec (CommRingCat.of L)))) where
  out _ := inferInstance

variable {A : Type} [Group A] (N B : Subgroup A) [N.Normal] (H : Subgroup B) [H.Normal] (a : B)
variable (K : H →* Aut (ambient L I)) (s : H → Aut (radical L I w b e 0))
variable (hs : ∀ h, radicalInclusion L I p w k b e Y C0 0 ≫ (K h).hom =
    (s h).hom ≫ radicalInclusion L I p w k b e Y C0 0)
variable (horder : orderOf (QuotientGroup.mk' H a)=r+1)
variable (hgen : Subgroup.zpowers (QuotientGroup.mk' H a)=⊤)
variable (hpsi : ∀ h, (K h).hom ≫ correctedWord L I p k b e Y =
    correctedWord L I p k b e Y ≫ (K (conjugationAction H a h)).hom)
variable (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement L)
variable (Q : QuotientData L (∏ᶜ ambientFactors L I r) (∏ᶜ radicalFactors L I w b e r)
    (constantInclusion L I p w k b e Y C0 r))
variable (T : QuotientData L (∏ᶜ ambientFactors L I r) (∏ᶜ imageFactors L I w b e r)
    (imageInclusion L I p w k b e Y C0 r (K (powerElement H a))))
variable (eta : N →* (base L ⟶ (ambient L I).X))
local notation "phi" => SkewLeviFiberProduct.action N B
variable (F : End (ambient L I)) (hF : ∀ n, eta n ≫ F.hom.hom=eta n)
variable (hpower : ((End.of (correctedWord L I p k b e Y))^(r+1) : End (ambient L I)) =
    F ≫ (K (powerElement H a)).hom)
variable (hK : ∀ (h : H) n, eta n ≫ (K h).hom.hom.hom=eta (SkewLeviFiberProduct.action N B h n))
variable (ha : ∀ n, eta n ≫ (correctedWord L I p k b e Y).hom.hom=eta (SkewLeviFiberProduct.action N B a n))

local notation "sigma" => K (powerElement H a)
local notation "W" => ConstantSkewLangActionR8.intersectionQuotient L I p w k b e Y C0 r sigma hQuotient
local notation "O" => canonicalOrbit L I p w k b e Y C0 r sigma hQuotient Q T
local notation "hO" => ConstantSkewLangActionR8.canonicalOrbit_square L I p w k b e Y C0 r sigma hQuotient Q T
local notation "X" => ConstantSkewSpecialLinearLangR8.locus L I p w k b e Y C0 r sigma hQuotient Q T


local notation "G" => ambient L I
local notation "PG" => (∏ᶜ ambientFactors L I r)
local notation "i0" => radicalInclusion L I p w k b e Y C0 0
local notation "inc" => constantInclusion L I p w k b e Y C0 r
local notation "j0" => imageInclusion L I p w k b e Y C0 r sigma
local notation "psi" => correctedWord L I p k b e Y
local notation "Phi" => skewWord L I p k b e Y r sigma
local notation "step" => radicalStep L I p w k b e r
local notation "hstep" => radical_square L I p w k b e Y C0 r sigma
local notation "hImage" => ConstantSkewLangActionR8.image_kernel L I p w k b e Y C0 r sigma
local instance imageClosed : IsClosedImmersion
    (imageInclusion L I p w k b e Y C0 r sigma).hom.hom.left :=
  imageInclusion_closed L I p w k b e Y C0 r sigma
local notation "etaT" => HomogeneousSkewOriginalPointCovarianceR8.tuple L r G psi eta
local notation "c" => CategoricalSkewAmbientActionR8.ambientAction G H a K r horder hgen
local notation "cU" => CategoricalSkewRadicalActionR8.radicalRestriction i0 H a K s hs r horder hgen
local notation "hcU" => CategoricalSkewRadicalActionR8.radical_square i0 H a K s hs r horder hgen
local notation "hcF" => CategoricalSkewAmbientCommutationR8.ambient_commutes G H a K r horder hgen psi hpsi
local notation "cJ" => HomogeneousLangImageActionR8.targetRestriction L inc j0 Phi hImage c cU hcU hcF
local notation "hcJ" => HomogeneousLangImageActionR8.target_square L inc j0 Phi hImage c cU hcU hcF
local notation "hcov" => HomogeneousSkewOriginalPointCovarianceR8.covariance L r G psi eta phi H a K horder hgen hK ha
local notation "htF" => HomogeneousSkewOriginalSemidirectR8.tuple_fixed L H a K r psi eta F hF hpower

def action : OddDualityFiberGeometryR2.Ambient N B →* Aut X :=
  (ConstantSkewLangActionR8.action L I p w k b e Y C0 r H a K s hs horder hgen
    hpsi hQuotient Q T eta phi F hF hpower hK ha).comp
      (SkewLeviFiberProduct.equivalence N B).symm.toMonoidHom

local notation "act" => action L I p w k b e Y C0 r N B H a K s hs horder hgen hpsi hQuotient Q T eta F hF hpower hK ha

theorem action_eq : act=
    HomogeneousLangFiberProductActionR8.action L inc j0 Q T W O hO Phi step hstep N B
      etaT c cU cJ hcU hcJ hcov htF hcF := by
  letI := imageInclusion_closed L I p w k b e Y C0 r sigma
  rfl

variable (hNH : N.subgroupOf B≤H)
variable (hi : ∀m : (N ⊓ B : Subgroup A),
  (K (HomogeneousSkewFiberSchemeIdentitiesR8.intersectionIntoH N B H hNH m)).hom.hom.hom=
    SchemeGroupTranslationsR8.translate L (ambient L I)
      (eta (HomogeneousSkewFiberSchemeIdentitiesR8.intersectionToN N B m))
      (eta (HomogeneousSkewFiberSchemeIdentitiesR8.intersectionToN N B m)))

include hNH ha hi in
theorem product_inner (m : (N ⊓ B : Subgroup A)) :
    (c (HomogeneousLangFiberProductActionR8.normalToB N B m)).hom.hom.hom=
      SchemeGroupTranslationsR8.translate L PG
        (etaT (HomogeneousLangFiberProductActionR8.normalToN N B m))
        (etaT (HomogeneousLangFiberProductActionR8.normalToN N B m)) :=
  HomogeneousSkewFiberSchemeIdentitiesR8.product_inner L r G psi N B H a K horder hgen hNH eta ha hi m

local notation "hinner" => product_inner L I p k b e Y r N B H a K horder hgen eta ha hNH hi

include hNH ha hi in
def normalAction : (N × (N ⊓ B : Subgroup A)) →* Aut X := by
  letI := imageInclusion_closed L I p w k b e Y C0 r sigma
  exact HomogeneousLangFiberProductActionR8.normalAction L inc j0 Q T W O hO Phi step hstep
    N B etaT c cU cJ hcU hcJ htF hinner

theorem normal_restriction (x : N × (N ⊓ B : Subgroup A)) :
    act (OddDualityFiberGeometryR2.normalInclusion N B x)=
      normalAction L I p w k b e Y C0 r N B H a K s hs horder hgen hpsi hQuotient Q T eta F hF hpower ha hNH hi x := by
  letI := imageInclusion_closed L I p w k b e Y C0 r sigma
  rw [action_eq]
  exact HomogeneousLangFiberProductActionR8.normal_restriction L inc j0 Q T W O hO Phi step hstep
    N B etaT c cU cJ hcU hcJ hcov htF hcF hinner x

include hNH hi in
theorem normal_on_lift (n : N) (m : (N ⊓ B : Subgroup A))
    (Z : Over (Spec (CommRingCat.of L))) (y : Z ⟶ X) (g : Z ⟶ (PG).X)
    (hy : y ≫ toQuotient L Q T Phi step hstep O=g ≫ Q.quotientMap) :
    (y ≫ (act (OddDualityFiberGeometryR2.normalInclusion N B (n,m))).hom) ≫
      toQuotient L Q T Phi step hstep O=
        ((baseMap L Z ≫ etaT n)*g*(baseMap L Z ≫ etaT
          (HomogeneousLangFiberProductActionR8.normalToN N B m))⁻¹) ≫ Q.quotientMap := by
  letI := imageInclusion_closed L I p w k b e Y C0 r sigma
  rw [action_eq]
  exact HomogeneousLangFiberProductActionR8.normal_on_lift L inc j0 Q T W O hO Phi step hstep
    N B etaT c cU cJ hcU hcJ hcov htF hcF hinner n m Z y g hy

variable (hC : VirtualDiagonalCentralizer.centralizer N≤B)
variable (hCH : (VirtualDiagonalCentralizer.centralizer N).subgroupOf B≤H)
variable (hzero : ∀m : (VirtualDiagonalCentralizer.centralizer N ⊓ B : Subgroup A),
  K (HomogeneousSkewFiberSchemeIdentitiesR8.intersectionIntoH
    (VirtualDiagonalCentralizer.centralizer N) B H hCH m)=1)

include hzero in
theorem product_centralizer (d : VirtualDiagonalCentralizer.centralizer N) :
    c ⟨d.val,hC d.property⟩=1 :=
  HomogeneousSkewFiberSchemeIdentitiesR8.product_kernel L r G
    (VirtualDiagonalCentralizer.centralizer N) B H a K horder hgen hCH hzero
      ⟨d.val,d.property,hC d.property⟩

include hzero in
theorem diagonal_identity (d : VirtualDiagonalCentralizer.centralizer N) :
    act (VirtualDiagonalCentralizer.diagonalInclusion N B hC d)=1 := by
  letI := imageInclusion_closed L I p w k b e Y C0 r sigma
  rw [action_eq]
  exact HomogeneousLangFiberProductActionR8.diagonal_identity L inc j0 Q T W O hO Phi step hstep
    N B etaT c cU cJ hcU hcJ hcov htF hcF hC
    (product_centralizer L I r N B H a K horder hgen hC hCH hzero) d

variable (hAmbient : IsReduced (∏ᶜ ambientFactors L I r).X.left)
  (hOrbit : ReducedOrbitImmersionInputR8.Statement L)
  (C : ClassicalCompactSupportInterfaceR8.PublishedCompactSupport L p)
  (ell : ClassicalCompactSupportInterfaceR8.CoefficientPrime p) [Finite A]

def quotientVirtual : VirtualCharacter (VirtualDiagonalCentralizer.Quotient N B hC) :=
  SkewLeviCompactSupportR8.quotientVirtual C
    (geometry L I p w k b e Y C0 r sigma hQuotient Q T hAmbient hOrbit) ell N B hC act
    (diagonal_identity L I p w k b e Y C0 r N B H a K s hs horder hgen hpsi hQuotient Q T
      eta F hF hpower hK ha hC hCH hzero)

end Feit.ConstantSkewLangFiberActionR8
