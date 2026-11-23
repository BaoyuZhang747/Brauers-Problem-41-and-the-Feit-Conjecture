import Feit.TrialityOriginalStableRadicalActionR51
import Feit.TrialityOriginalPrimarySchemeSourceR50

/-! Assemble primitive scheme data on the SAME selected stable radical.
The input is a closed radical family, its original ambient image covariance,
and the counted fixed label. Radical and Frobenius-image actions and the
Frobenius restriction are derived. Only actual quotient geometry and original
rational-point equations remain inputs; no primary action or independent
SchemeData is supplied, and no inverse scheme Frobenius is used. -/
noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.TrialityOriginalChosenSchemeR51
open AlgebraicSchemeActionR8 AlgebraicHomogeneousQuotientStatementR8
open HomogeneousLangFiberR8 E6O7AlgebraicSeriesPairR45
open TrialityOriginalStableRadicalActionR51 TrialityOriginalPrimarySchemeSourceR50

variable (k : Type) [Field k]
local instance overFiniteLimits : HasFiniteLimits (Over (Spec (CommRingCat.of k))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits : HasFiniteLimits (Grp (Over (Spec (CommRingCat.of k)))) where
  out _ := inferInstance

def imageStep {U V G : Grp (Over (Spec (CommRingCat.of k)))}
    (i : U ⟶ G) (F : End G) (j : V ⟶ G)
    [IsClosedImmersion j.hom.hom.left]
    (hF : (i ≫ F).hom.hom.left.ker = j.hom.hom.left.ker) : U ⟶ V :=
  ClosedGroupSchemeFactorR8.lift k j (i ≫ F) inferInstance hF.symm.le

theorem imageStep_square {U V G : Grp (Over (Spec (CommRingCat.of k)))}
    (i : U ⟶ G) (F : End G) (j : V ⟶ G)
    [IsClosedImmersion j.hom.hom.left]
    (hF : (i ≫ F).hom.hom.left.ker = j.hom.hom.left.ker) :
    i ≫ F = imageStep k i F j hF ≫ j :=
  (ClosedGroupSchemeFactorR8.lift_fac k j (i ≫ F) inferInstance hF.symm.le).symm

def originalChosenScheme
    {A X : Type} [Group A] (N B : Subgroup A) [N.Normal] [MulAction B X]
    (G : Grp (Over (Spec (CommRingCat.of k))))
    (D : LeviImages k G (X := X)) (ambient : B →* Aut G)
    (himage : ∀ b y, (D.inclusion (b • y)).hom.hom.left.ker =
      (D.inclusion y ≫ (ambient b).hom).hom.hom.left.ker)
    (x : X) (hx : ∀ b : B, b • x = x)
    (F : End G) (hcomm : ∀ b, (ambient b).hom ≫ F = F ≫ (ambient b).hom)
    {V : Grp (Over (Spec (CommRingCat.of k)))} (j : V ⟶ G)
    [IsClosedImmersion j.hom.hom.left]
    (hF : (D.inclusion x ≫ F).hom.hom.left.ker = j.hom.hom.left.ker)
    (Q : QuotientData k G (D.group x) (D.inclusion x))
    (R : QuotientData k G V j)
    (W : QuotientData k G (GroupSchemeIntersectionR8.group k (D.inclusion x) j)
      (GroupSchemeIntersectionR8.inclusion k (D.inclusion x) j))
    (orbit : W.quotient ⟶ Q.quotient ⨯ R.quotient)
    (horbit : W.quotientMap ≫ orbit = prod.lift Q.quotientMap R.quotientMap)
    (hfinite : LocallyOfFiniteType (locus k Q R F
      (imageStep k (D.inclusion x) F j hF) (imageStep_square k (D.inclusion x) F j hF) orbit).hom)
    (hqc : QuasiCompact (locus k Q R F
      (imageStep k (D.inclusion x) F j hF) (imageStep_square k (D.inclusion x) F j hF) orbit).hom)
    (hdiag : IsClosedImmersion (pullback.diagonal (locus k Q R F
      (imageStep k (D.inclusion x) F j hF) (imageStep_square k (D.inclusion x) F j hF) orbit).hom))
    (point : N →* (base k ⟶ G.X))
    (hcov : ∀ b n, point n ≫ (ambient b).hom.hom.hom =
      point (SkewLeviFiberProduct.action N B b n))
    (hfixed : ∀ n, point n ≫ F.hom.hom = point n)
    (hinner : ∀ m : (N ⊓ B : Subgroup A),
      (ambient (Subgroup.inclusion inf_le_right m)).hom.hom.hom =
        SchemeGroupTranslationsR8.translate k G
          (point (Subgroup.inclusion inf_le_left m))
          (point (Subgroup.inclusion inf_le_left m))) : SchemeData k N B where
  G := G
  U := D.group x
  V := V
  i := D.inclusion x
  j := j
  Q := Q
  R := R
  W := W
  orbit := orbit
  orbit_square := horbit
  F := F
  step := imageStep k (D.inclusion x) F j hF
  step_square := imageStep_square k (D.inclusion x) F j hF
  finiteType := hfinite
  quasiCompact := hqc
  closedDiagonal := hdiag
  point := point
  ambient := ambient
  radical := radicalAction k G D ambient himage x hx
  image := imageAction k G D ambient himage x hx F hcomm j hF
  radical_square := radicalAction_square k G D ambient himage x hx
  image_square := imageAction_square k G D ambient himage x hx F hcomm j hF
  covariance := hcov
  fixed_point := hfixed
  commutes := hcomm
  inner := hinner

#check imageStep
#check imageStep_square
set_option pp.maxSteps 20000 in
#check originalChosenScheme
end Feit.TrialityOriginalChosenSchemeR51
