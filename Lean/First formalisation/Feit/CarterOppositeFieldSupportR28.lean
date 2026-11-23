import Feit.CarterOppositeTwoSourceAttachmentR28
import Feit.CarterAssociatedSourceSupportInputR28

/-! The same field pullback transports an original induced endomorphism to
the literal field-twisted inducing source. Its support at the original chosen
Weyl lift is preserved by the original field action. No operator covariance
or support compatibility is supplied as an extra premise. -/
noncomputable section
namespace Feit.CarterOppositeFieldSupportR28
open Representation CoinductionSupport
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterArbitraryMovingThetaR15 CarterAssociatedSourceSupportInputR28
open CarterOppositeTwoSourceAttachmentR28

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin) (hgeo : StandardLeviSplits C)
  (J : Finset I) (hJ : J ⊆ b.support) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))

local notation "R" => induced C hgeo J hJ rho
local notation "Rphi" => induced C hgeo J hJ (F.fieldRho J rho)
local notation "V" => standardInducedSpace C hgeo J hJ rho
local notation "Vphi" => standardInducedSpace C hgeo J hJ (F.fieldRho J rho)
local notation "D0" => fieldPullback C F J (hgeo.full J hJ) rho

private theorem fieldPullback_right (g : G) (f : V) :
    D0 (R g f) = Rphi (F.phi g) (D0 f) := by
  apply Subtype.ext
  funext x
  change f.val (F.phi.symm x * g) = f.val (F.phi.symm (x * F.phi g))
  rw [map_mul, F.phi.symm_apply_apply]

def fieldConjugate (A : IntertwiningMap R R) : IntertwiningMap Rphi Rphi where
  toLinearMap := (D0).toLinearEquiv.toLinearMap.comp
    (A.toLinearMap.comp (D0).symm.toLinearEquiv.toLinearMap)
  isIntertwining' g := by
    apply LinearMap.ext
    intro f
    change D0 (A ((D0).symm (Rphi g f))) = Rphi g (D0 (A ((D0).symm f)))
    have hi : (D0).symm (Rphi g f) = R (F.phi.symm g) ((D0).symm f) :=
      fieldPullback_inverse_right C F J (hgeo.full J hJ) rho g f
    have ha := IntertwiningMap.isIntertwining R R A (F.phi.symm g) ((D0).symm f)
    have hr : D0 (R (F.phi.symm g) (A ((D0).symm f))) =
        Rphi g (D0 (A ((D0).symm f))) := by
      simpa only [F.phi.apply_symm_apply] using
        fieldPullback_right C F hgeo J hJ rho (F.phi.symm g) (A ((D0).symm f))
    exact (congrArg (fun z : V => D0 (A z)) hi).trans
      ((congrArg (fun z : V => D0 z) ha).trans hr)

theorem fieldConjugate_value (A : IntertwiningMap R R) (f : Vphi) (x : G) :
    (fieldConjugate C F hgeo J hJ rho A f).val x =
      (A ((D0).symm f)).val (F.phi.symm x) := rfl

theorem fieldConjugate_supported (A : IntertwiningMap R R) (w : D.W)
    (hA : SupportedBetween C hgeo J J hJ hJ rho rho A (C.representative w)) :
    SupportedBetween C hgeo J J hJ hJ (F.fieldRho J rho) (F.fieldRho J rho)
      (fieldConjugate C F hgeo J hJ rho A) (C.representative w) := by
  intro v x hx
  rw [fieldConjugate_value]
  have hi : (D0).symm (supportedUnit (C.parabolic b J)
      (standardInflated C hgeo J hJ (F.fieldRho J rho)) v) =
      supportedUnit (C.parabolic b J) (standardInflated C hgeo J hJ rho) v :=
    fieldPullback_inverse_supportedUnit C F J (hgeo.full J hJ) rho v
  refine (congrArg (fun z : V => (A z).val (F.phi.symm x)) hi).trans (hA v (F.phi.symm x) ?_)
  rintro ⟨a, c, h⟩
  apply hx
  refine ⟨F.phiParabolic b J a, F.phiParabolic b J c, ?_⟩
  have he := congrArg F.phi h
  simpa only [F.phi.apply_symm_apply, map_mul, F.fixes_representatives,
    F.phiParabolic_val] using he

end Feit.CarterOppositeFieldSupportR28
