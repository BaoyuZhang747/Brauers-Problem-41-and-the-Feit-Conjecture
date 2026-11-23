import Feit.CarterOppositeAssociatedUnitR28
import Feit.CarterAdditiveGalleryR15

/-! The companion source at the literal lift n*m inverse. Its lower
equivalence is the original Xi source unit after the inverse of the same
t-coefficient. Field fixing is used only for the chosen m, never for n.
The associated-source input then supplies its supported induced equivalence.
No commutation, scalar rigidity, or nonzero corrected operator is assumed. -/
noncomputable section
namespace Feit.CarterOppositeCompanionSourceR28
open Representation CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterOppositionQuotientR24 CarterOppositionRadicalExchangeR25
open CarterArbitraryMovingThetaR15 CarterAssociatedSourceSupportInputR28
open CarterOppositeAssociatedUnitR28 CyclicLiftQuotientR14

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin) (J : Finset I) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
  (longest : StandardLongestChoices C) (hJ : J ⊆ b.support)
  (hminus : ∀ a : I, P.root (C.act C.longest a) = -P.root a)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  (n : D.N) (hn : QuotientGroup.mk' (D.B.subgroupOf D.N) n = opposition C longest J)
  (Xi : Representation ℂ (carrier F.phi (C.levi J) (n : G)) (Fin d → ℂ))
  (hext : ∀ l : C.levi J, Xi (CyclicLiftSourceTransportR14.lowerHom F.phi (C.levi J) (n : G) l) = rho l)
  (t : D.W) (ht : C.imageSimple t J = J)

local notation "opp" => opposition C longest J
local notation "m" => C.lift t
local notation "a0" => n * (C.lift t)⁻¹

include ht hJ hminus in
theorem companion_image : C.imageSimple (opp * t⁻¹) J = J := by
  have hi : C.imageSimple t⁻¹ J = J := by
    simpa only [ht] using CarterLongestConjugationR15.imageSimple_inv C t J
  rw [CarterAdditiveGalleryR15.imageSimple_mul, hi]
  exact opposition_imageSimple C longest J hJ hminus

include hn in
theorem companion_quotient :
    QuotientGroup.mk' (D.B.subgroupOf D.N) a0 = opp * t⁻¹ := by
  rw [map_mul, map_inv, hn, C.lift_quotient]

local notation "hmback" => inverse_levi_mem C hBN hroot J J t ht m (C.lift_quotient t)
local notation "hnback" => inverse_levi_mem C hBN hroot J J opp
  (opposition_imageSimple C longest J hJ hminus) n hn
local notation "haback" => inverse_levi_mem C hBN hroot J J (opp * t⁻¹)
  (companion_image C J longest hJ hminus t ht) a0
  (companion_quotient C J longest n hn t)
local notation "En" => lowerSourceEquiv C F J rho longest hJ hminus hBN hroot n hn Xi hext

variable (S : Representation.Equiv
  (transportedRho C J J ((C.lift t : D.N) : G)
    (inverse_levi_mem C hBN hroot J J t ht (C.lift t) (C.lift_quotient t)) rho) rho)

def companionLowerEquiv : Representation.Equiv
    (transportedRho C J J (a0 : G) haback (F.fieldRho J rho)) rho where
  toLinearEquiv := S.toLinearEquiv.symm.trans (En).toLinearEquiv
  isIntertwining' l := by
    apply LinearMap.ext
    intro v
    let z : C.levi J := (F.phiLevi J).symm (conjugateLeviMap C J J (n : G) hnback l)
    let z' : C.levi J := (F.phiLevi J).symm (conjugateLeviMap C J J (a0 : G) haback l)
    have hfix : F.phi.symm (m : G) = (m : G) := by
      apply F.phi.injective
      exact (F.phi.apply_symm_apply _).trans (F.fixes_representatives t).symm
    have hz : conjugateLeviMap C J J (m : G) hmback z' = z := by
      apply Subtype.ext
      change (m : G)⁻¹ * F.phi.symm ((a0 : G)⁻¹ * (l : G) * ((a0 : G)⁻¹)⁻¹) *
          ((m : G)⁻¹)⁻¹ = F.phi.symm ((n : G)⁻¹ * (l : G) * ((n : G)⁻¹)⁻¹)
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_rev, inv_inv, map_mul, map_inv, hfix]
      group
    have hs := LinearMap.congr_fun (S.isIntertwining' z') (S.toLinearEquiv.symm v)
    change S (rho (conjugateLeviMap C J J (m : G) hmback z') (S.toLinearEquiv.symm v)) =
      rho z' (S (S.toLinearEquiv.symm v)) at hs
    have hcancel : S (S.toLinearEquiv.symm v) = v := S.toLinearEquiv.apply_symm_apply v
    rw [hz, hcancel] at hs
    have hi : S.toLinearEquiv.symm (rho z' v) = rho z (S.toLinearEquiv.symm v) := by
      have hh := congrArg S.toLinearEquiv.symm hs
      exact hh.symm.trans (S.toLinearEquiv.symm_apply_apply _)
    have he := LinearMap.congr_fun ((En).isIntertwining' l) (S.toLinearEquiv.symm v)
    change (En) (rho z (S.toLinearEquiv.symm v)) = rho l ((En) (S.toLinearEquiv.symm v)) at he
    change (En) (S.toLinearEquiv.symm (rho z' v)) = rho l ((En) (S.toLinearEquiv.symm v))
    exact (congrArg (fun x => (En) x) hi).trans he

variable (hgeo : StandardLeviSplits C)
  (hinput : AssociatedSourceSupportInput C hgeo hBN hroot)
  (hirr : IsIrreducible rho) (hcusp : Cuspidal C J rho)

include longest hminus hBN hroot hn Xi hext ht S hinput hirr hcusp in
theorem exists_companion_supported_equiv :
    ∃ E : Representation.Equiv (induced C hgeo J hJ (F.fieldRho J rho))
      (induced C hgeo J hJ rho),
      SupportedBetween C hgeo J J hJ hJ (F.fieldRho J rho) rho E.toIntertwiningMap (a0 : G) :=
  hinput.associated_equiv J J hJ hJ d d (F.fieldRho J rho) rho
    (fieldRho_irreducible C F J rho hirr) (fieldRho_cuspidal C F J rho hcusp) hirr hcusp
    (opp * t⁻¹) (companion_image C J longest hJ hminus t ht) a0
    (companion_quotient C J longest n hn t)
    (companionLowerEquiv C F J rho longest hJ hminus hBN hroot n hn Xi hext t ht S)

end Feit.CarterOppositeCompanionSourceR28
