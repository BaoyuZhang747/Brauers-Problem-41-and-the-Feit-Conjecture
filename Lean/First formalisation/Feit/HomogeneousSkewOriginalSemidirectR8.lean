import Feit.CategoricalSkewRadicalActionR8
import Feit.HomogeneousLangSemidirectActionR8
import Feit.HomogeneousLangImageActionR8
import Feit.HomogeneousSkewOriginalPointCovarianceR8

/-! The original finite group semidirect B acts on the actual constant-radical
skew Lang scheme through forward-power tuples. Fixedness and the full B
covariance follow from the original F fixedness and the actual source
subgroup/generator maps. No fixed-product identification is an input. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.HomogeneousSkewOriginalSemidirectR8
open AlgebraicHomogeneousQuotientStatementR8 HomogeneousLangFiberR8
open CyclicEndomorphismFixedR8 (product)
open CyclicQuotientActionExtension CategoricalSkewAmbientActionR8
open CategoricalSkewAmbientCommutationR8 CategoricalSkewRadicalActionR8
open SkewEndomorphismNaturalityR8 SkewGroupSchemeFixedR8
variable (k : Type) [Field k]
local instance overFiniteLimits : HasFiniteLimits (Over (Spec (CommRingCat.of k))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits : HasFiniteLimits (Grp (Over (Spec (CommRingCat.of k)))) where
  out _ := inferInstance
variable {U G J : Grp (Over (Spec (CommRingCat.of k)))} (i : U ⟶ G)
variable {B : Type} [Group B] (H : Subgroup B) [H.Normal] (a : B)
  (K : H →* Aut G) (s : H → Aut U)
  (hs : ∀h,i ≫ (K h).hom=(s h).hom ≫ i) (r : ℕ)
  (horder : orderOf (QuotientGroup.mk' H a)=r+1)
  (hgen : Subgroup.zpowers (QuotientGroup.mk' H a)=⊤)
  (psi : End G)
  (hpsi : ∀h,(K h).hom ≫ psi=psi ≫ (K (conjugationAction H a h)).hom)
local notation "sigma" => K (powerElement H a)
local notation "PG" => product G (r+1)
local notation "PU" => product U (r+1)
local notation "inc" => productMap i (r+1)
local notation "Phi" => skewEnd G sigma psi (r+1)
variable (j : J ⟶ product G (r+1)) [IsClosedImmersion j.hom.hom.left]
variable (Q : QuotientData k (product G (r+1)) (product U (r+1)) (productMap i (r+1)))
  (R : QuotientData k (product G (r+1)) J j)
variable (W : QuotientData k (product G (r+1))
  (GroupSchemeIntersectionR8.group k (productMap i (r+1)) j)
  (GroupSchemeIntersectionR8.inclusion k (productMap i (r+1)) j))
variable (orbit : W.quotient ⟶ Q.quotient ⨯ R.quotient)
variable (ho : W.quotientMap ≫ orbit=prod.lift Q.quotientMap R.quotientMap)
variable (step : product U (r+1) ⟶ J)
  (hstep : productMap i (r+1) ≫ skewEnd G (K (powerElement H a)) psi (r+1)=step ≫ j)
variable (hImage : (productMap i (r+1) ≫
  skewEnd G (K (powerElement H a)) psi (r+1)).hom.hom.left.ker=j.hom.hom.left.ker)

variable {N : Type} [Group N]
variable (eta : N →* (AlgebraicSchemeActionR8.base k ⟶ G.X)) (phi : B →* MulAut N)
variable (F : End G) (hF : ∀n,eta n ≫ F.hom.hom=eta n)
variable (hpower : (psi^(r+1) : End G)=F ≫ (K (powerElement H a)).hom)
variable (hK : ∀ (h : H) n,eta n ≫ (K h).hom.hom.hom=eta (phi h n))
variable (ha : ∀n,eta n ≫ psi.hom.hom=eta (phi a n))
local notation "etaT" => HomogeneousSkewOriginalPointCovarianceR8.tuple k r G psi eta
local notation "c" => ambientAction G H a K r horder hgen
local notation "cU" => radicalRestriction i H a K s hs r horder hgen
local notation "hcU" => radical_square i H a K s hs r horder hgen
local notation "hcF" => ambient_commutes G H a K r horder hgen psi hpsi
local notation "cJ" => HomogeneousLangImageActionR8.targetRestriction k inc j Phi hImage c cU hcU hcF
local notation "hcJ" => HomogeneousLangImageActionR8.target_square k inc j Phi hImage c cU hcU hcF
local notation "hcov" => HomogeneousSkewOriginalPointCovarianceR8.covariance k r G psi eta phi H a K horder hgen hK ha

include hF hpower in
 theorem tuple_fixed (n : N) : etaT n ≫ (Phi).hom.hom=etaT n := by
  have h := HomogeneousSkewLangTranslationR8.pointTuple_fixed k r G psi sigma F hpower (eta n) (hF n)
  rw [HomogeneousQuotientSkewWordR8.groupMap_eq_skew] at h
  exact h

local notation "htF" => tuple_fixed k H a K r psi eta F hF hpower

def action : (N ⋊[phi] B) →* Aut (locus k Q R Phi step hstep orbit) :=
  HomogeneousLangSemidirectActionR8.action k inc j Q R W orbit ho Phi step hstep
    etaT c cU cJ hcU hcJ phi hcov htF hcF

theorem action_on_lift (x : N ⋊[phi] B)
    (T : Over (Spec (CommRingCat.of k)))
    (y : T ⟶ locus k Q R Phi step hstep orbit) (g : T ⟶ (PG).X)
    (hy : y ≫ toQuotient k Q R Phi step hstep orbit=g ≫ Q.quotientMap) :
    (y ≫ (action k i H a K s hs r horder hgen psi hpsi j Q R W orbit ho step hstep hImage
      eta phi F hF hpower hK ha x).hom) ≫ toQuotient k Q R Phi step hstep orbit =
    ((AlgebraicSchemeActionR8.baseMap k T ≫ etaT x.left)*
      (g ≫ (c x.right).hom.hom.hom)) ≫ Q.quotientMap :=
  HomogeneousLangSemidirectActionR8.action_on_lift k inc j Q R W orbit ho Phi step hstep
    etaT c cU cJ hcU hcJ phi hcov htF hcF x T y g hy

end Feit.HomogeneousSkewOriginalSemidirectR8
