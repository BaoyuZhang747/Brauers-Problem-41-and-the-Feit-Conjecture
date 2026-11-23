import Feit.ConstantSkewSpecialLinearLangR8
import Feit.SpecialLinearSkewProductImageR8
import Feit.HomogeneousSkewOriginalSemidirectR8

/-! The literal constant-product carrier and its original-group semidirect
scheme action. The actual full image theorem supplies the target radical;
the orbit and geometry are precisely the constructor's full-intersection
objects. This does not compare constant and varying radical families. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.ConstantSkewLangActionR8
open AlgebraicHomogeneousQuotientStatementR8 AlgebraicSchemeActionR8
open ConstantSkewSpecialLinearLangR8 HomogeneousLangFiberR8
open CyclicQuotientActionExtension
variable (L I : Type) [Field L] [IsAlgClosed L] [Fintype I] [DecidableEq I]
variable (p : ℕ) [Fact p.Prime] [CharP L p]
variable (w : I → ℤ) (k : ℕ) (b : Bool) (e : Equiv.Perm I)
variable (Y C0 : Matrix.GeneralLinearGroup I L) (r : ℕ)
local instance overFiniteLimits : HasFiniteLimits (Over (Spec (CommRingCat.of L))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits : HasFiniteLimits (Grp (Over (Spec (CommRingCat.of L)))) where
  out _ := inferInstance

section Carrier
variable (sigma : Aut (ambient L I))

theorem radicalStep_eq_productTransition :
    radicalStep L I p w k b e r =
      SpecialLinearSkewProductImageR8.productTransition L I p w k b e r :=
  (SpecialLinearSkewProductImageR8.transition_groupMap L I p w k b e r).symm

theorem image_kernel :
    (constantInclusion L I p w k b e Y C0 r ≫
      skewWord L I p k b e Y r sigma).hom.hom.left.ker =
      (imageInclusion L I p w k b e Y C0 r sigma).hom.hom.left.ker := by
  exact SpecialLinearSkewProductImageR8.image_kernel L I p w k b e Y C0 r sigma

variable (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement L)
variable (Q : QuotientData L (∏ᶜ ambientFactors L I r) (∏ᶜ radicalFactors L I w b e r)
    (constantInclusion L I p w k b e Y C0 r))
variable (T : QuotientData L (∏ᶜ ambientFactors L I r) (∏ᶜ imageFactors L I w b e r)
    (imageInclusion L I p w k b e Y C0 r sigma))

def intersectionQuotient :=
  HomogeneousQuotientOrbitR8.intersectionQuotient L
    (constantInclusion L I p w k b e Y C0 r)
    (imageInclusion L I p w k b e Y C0 r sigma)
    (constantInclusion_closed L I p w k b e Y C0 r)
    (imageInclusion_closed L I p w k b e Y C0 r sigma)
    (ambient_finiteType L I r) (ambient_quasiCompact L I r) (ambient_affine L I r)
    hQuotient

theorem canonicalOrbit_square :
    (intersectionQuotient L I p w k b e Y C0 r sigma hQuotient).quotientMap ≫
      canonicalOrbit L I p w k b e Y C0 r sigma hQuotient Q T =
      prod.lift Q.quotientMap T.quotientMap :=
  HomogeneousQuotientOrbitR8.canonicalOrbit_square L
    (constantInclusion L I p w k b e Y C0 r)
    (imageInclusion L I p w k b e Y C0 r sigma)
    (constantInclusion_closed L I p w k b e Y C0 r)
    (imageInclusion_closed L I p w k b e Y C0 r sigma)
    (ambient_finiteType L I r) (ambient_quasiCompact L I r) (ambient_affine L I r)
    hQuotient Q T

theorem geometry_obj (hAmbient : IsReduced (∏ᶜ ambientFactors L I r).X.left)
    (hOrbit : ReducedOrbitImmersionInputR8.Statement L) :
    (geometry L I p w k b e Y C0 r sigma hQuotient Q T hAmbient hOrbit).obj =
      ConstantSkewSpecialLinearLangR8.locus L I p w k b e Y C0 r sigma hQuotient Q T := rfl
end Carrier

section OriginalAction
variable {B : Type} [Group B] (H : Subgroup B) [H.Normal] (a : B)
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
variable {N : Type} [Group N]
variable (eta : N →* (base L ⟶ (ambient L I).X)) (phi : B →* MulAut N)
variable (F : End (ambient L I)) (hF : ∀ n, eta n ≫ F.hom.hom=eta n)
variable (hpower : ((End.of (correctedWord L I p k b e Y))^(r+1) : End (ambient L I)) =
    F ≫ (K (powerElement H a)).hom)
variable (hK : ∀ (h : H) n, eta n ≫ (K h).hom.hom.hom=eta (phi h n))
variable (ha : ∀ n, eta n ≫ (correctedWord L I p k b e Y).hom.hom=eta (phi a n))

local notation "sigma" => K (powerElement H a)
local notation "W" => intersectionQuotient L I p w k b e Y C0 r sigma hQuotient
local notation "O" => canonicalOrbit L I p w k b e Y C0 r sigma hQuotient Q T
local notation "hO" => canonicalOrbit_square L I p w k b e Y C0 r sigma hQuotient Q T
local notation "X" => ConstantSkewSpecialLinearLangR8.locus L I p w k b e Y C0 r sigma hQuotient Q T

/-- Original N semidirect the actual nonsplit B acts on the exact constant carrier. -/
def action : (N ⋊[phi] B) →* Aut X := by
  letI := imageInclusion_closed L I p w k b e Y C0 r sigma
  exact HomogeneousSkewOriginalSemidirectR8.action L
    (radicalInclusion L I p w k b e Y C0 0) H a K s hs r horder hgen
    (correctedWord L I p k b e Y) hpsi
    (imageInclusion L I p w k b e Y C0 r sigma) Q T W O hO
    (radicalStep L I p w k b e r) (radical_square L I p w k b e Y C0 r sigma)
    (image_kernel L I p w k b e Y C0 r sigma) eta phi F hF hpower hK ha

local notation "act" => action L I p w k b e Y C0 r H a K s hs horder hgen hpsi hQuotient Q T eta phi F hF hpower hK ha

theorem action_on_lift (x : N ⋊[phi] B) (Z : Over (Spec (CommRingCat.of L)))
    (y : Z ⟶ X) (g : Z ⟶ (∏ᶜ ambientFactors L I r).X)
    (hy : y ≫ toQuotient L Q T (skewWord L I p k b e Y r sigma)
      (radicalStep L I p w k b e r) (radical_square L I p w k b e Y C0 r sigma) O =
      g ≫ Q.quotientMap) :
    (y ≫ (act x).hom) ≫ toQuotient L Q T (skewWord L I p k b e Y r sigma)
      (radicalStep L I p w k b e r) (radical_square L I p w k b e Y C0 r sigma) O =
      ((baseMap L Z ≫ HomogeneousSkewOriginalPointCovarianceR8.tuple L r
        (ambient L I) (correctedWord L I p k b e Y) eta x.left) *
        (g ≫ (CategoricalSkewAmbientActionR8.ambientAction (ambient L I) H a K r
          horder hgen x.right).hom.hom.hom)) ≫ Q.quotientMap := by
  letI := imageInclusion_closed L I p w k b e Y C0 r sigma
  exact HomogeneousSkewOriginalSemidirectR8.action_on_lift L
    (radicalInclusion L I p w k b e Y C0 0) H a K s hs r horder hgen
    (correctedWord L I p k b e Y) hpsi
    (imageInclusion L I p w k b e Y C0 r sigma) Q T W O hO
    (radicalStep L I p w k b e r) (radical_square L I p w k b e Y C0 r sigma)
    (image_kernel L I p w k b e Y C0 r sigma) eta phi F hF hpower hK ha x Z y g hy

/-- The action is on the very object of the separated finite-type geometry. -/
def geometryAction (hAmbient : IsReduced (∏ᶜ ambientFactors L I r).X.left)
    (hOrbit : ReducedOrbitImmersionInputR8.Statement L) :
    (N ⋊[phi] B) →* Aut
      (geometry L I p w k b e Y C0 r sigma hQuotient Q T hAmbient hOrbit).obj := act
end OriginalAction
end Feit.ConstantSkewLangActionR8
