import Feit.CategoricalSkewRadicalActionR8
import Feit.HomogeneousLangImageActionR8

/-! The full nonsplit group acts on the actual constant-radical skew
Lang pullback. Its ambient action, constant-radical preservation and skew
commutation are constructed; the image-radical action is derived from the
full schematic-image equation. Quotient formulas hold on every test scheme. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.HomogeneousSkewAmbientLangActionR8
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

def action : B →* Aut (locus k Q R Phi step hstep orbit) :=
  HomogeneousLangImageActionR8.action k inc j Q R W orbit ho Phi step hstep hImage
    (ambientAction G H a K r horder hgen)
    (radicalRestriction i H a K s hs r horder hgen)
    (radical_square i H a K s hs r horder hgen)
    (ambient_commutes G H a K r horder hgen psi hpsi)

theorem action_on_lift (b : B) (T : Over (Spec (CommRingCat.of k)))
    (y : T ⟶ locus k Q R Phi step hstep orbit) (g : T ⟶ (PG).X)
    (hy : y ≫ toQuotient k Q R Phi step hstep orbit=g ≫ Q.quotientMap) :
    (y ≫ (action k i H a K s hs r horder hgen psi hpsi j Q R W orbit ho step hstep hImage b).hom) ≫
      toQuotient k Q R Phi step hstep orbit =
      (g ≫ (ambientAction G H a K r horder hgen b).hom.hom.hom) ≫ Q.quotientMap :=
  HomogeneousLangImageActionR8.action_on_lift k inc j Q R W orbit ho Phi step hstep hImage
    (ambientAction G H a K r horder hgen)
    (radicalRestriction i H a K s hs r horder hgen)
    (radical_square i H a K s hs r horder hgen)
    (ambient_commutes G H a K r horder hgen psi hpsi) b T y g hy

theorem generator_on_lift (T : Over (Spec (CommRingCat.of k)))
    (y : T ⟶ locus k Q R Phi step hstep orbit) (g : T ⟶ (PG).X)
    (hy : y ≫ toQuotient k Q R Phi step hstep orbit=g ≫ Q.quotientMap) :
    (y ≫ (action k i H a K s hs r horder hgen psi hpsi j Q R W orbit ho step hstep hImage a).hom) ≫
      toQuotient k Q R Phi step hstep orbit =
      (g ≫ (CategoricalSkewRotationR8.rotation G sigma r).hom.hom.hom) ≫ Q.quotientMap := by
  rw [action_on_lift k i H a K s hs r horder hgen psi hpsi j Q R W orbit ho step hstep hImage a T y g hy,
    ambient_generator]

theorem subgroup_on_lift (h : H) (T : Over (Spec (CommRingCat.of k)))
    (y : T ⟶ locus k Q R Phi step hstep orbit) (g : T ⟶ (PG).X)
    (hy : y ≫ toQuotient k Q R Phi step hstep orbit=g ≫ Q.quotientMap) :
    (y ≫ (action k i H a K s hs r horder hgen psi hpsi j Q R W orbit ho step hstep hImage h).hom) ≫
      toQuotient k Q R Phi step hstep orbit =
      (g ≫ (subgroupAction G H a K r h).hom.hom.hom) ≫ Q.quotientMap := by
  rw [action_on_lift k i H a K s hs r horder hgen psi hpsi j Q R W orbit ho step hstep hImage h T y g hy,
    ambient_subgroup]

end Feit.HomogeneousSkewAmbientLangActionR8
