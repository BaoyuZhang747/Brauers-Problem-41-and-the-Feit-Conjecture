import Feit.CarterOppositeTwoSourceAttachmentR28
import Feit.CarterAssociatedSourceSupportInputR28
import Feit.CarterTransportedIrreducibleR15

/-! Attach associated-source support theory to the original Xi and n.
The lower equivalence is derived from the prescribed source generator.
Its supported induced equivalence and the actual K0 line then follow from
the precise independent support input. No nonzero scalar or centrality is
asserted, and the input's original finite-reductive interpretation stays U.
-/
noncomputable section
open scoped Classical
namespace Feit.CarterOppositeAssociatedUnitR28
open Representation CoinductionSupport
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterOppositionQuotientR24 CarterOppositionRadicalExchangeR25
open CarterOppositeSourceEvenPowerR27 CarterOppositeTwoSourceAttachmentR28
open CarterAssociatedSourceSupportInputR28 CarterArbitraryMovingThetaR15
open CyclicLiftQuotientR14 CyclicLiftSourceTransportR14
open CyclicLiftInflatedSourceR14

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin) (J : Finset I) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))

theorem fieldRho_irreducible (hirr : IsIrreducible rho) :
    IsIrreducible (F.fieldRho J rho) :=
  (Feit.isIrreducible_comp_iff_of_surjective rho (F.phiLevi J).symm.toMonoidHom
    (F.phiLevi J).symm.surjective).mpr hirr

theorem fieldRho_cuspidal (hcusp : Cuspidal C J rho) :
    Cuspidal C J (F.fieldRho J rho) := by
  intro K hK v hv
  apply hcusp K hK v
  intro u
  let u' : (C.radical b K).subgroupOf (C.levi J) :=
    ⟨F.phiLevi J u.val, (F.stable_mem_iff (C.radical b K) (F.radical_map b K) _).mpr u.property⟩
  have h := hv u'
  change rho ((F.phiLevi J).symm (F.phiLevi J u.val)) v = v at h
  simpa only [MulEquiv.symm_apply_apply] using h

variable (longest : StandardLongestChoices C) (hJ : J ⊆ b.support)
  (hminus : ∀ a : I, P.root (C.act C.longest a) = -P.root a)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  (n : D.N) (hn : QuotientGroup.mk' (D.B.subgroupOf D.N) n = opposition C longest J)
  (Xi : Representation ℂ (carrier F.phi (C.levi J) (n : G)) (Fin d → ℂ))
  (hext : ∀ l : C.levi J, Xi (lowerHom F.phi (C.levi J) (n : G) l) = rho l)

local notation "L" => C.levi J
local notation "hopp" => opposition_imageSimple C longest J hJ hminus
local notation "hback" => inverse_levi_mem C hBN hroot J J (opposition C longest J) hopp n hn
local notation "hnorm" => lift_normalizes_levi C longest J hJ hminus hBN hroot n hn
local notation "T" => sourceUnit F.phi L (n : G) Xi

def lowerSourceEquiv : Representation.Equiv
    (transportedRho C J J (n : G) hback (F.fieldRho J rho)) rho where
  toLinearEquiv := LinearMap.GeneralLinearGroup.toLinearEquiv T
  isIntertwining' l := by
    apply LinearMap.ext
    intro v
    let z : L := (F.phiLevi J).symm (conjugateLeviMap C J J (n : G) hback l)
    have hz : lowerAction F.phi L (n : G) (F.levi_map J) hnorm z = l := by
      apply Subtype.ext
      change (action F.phi (CyclicLiftGeometryR14.lift F.phi (n : G))) (z : G) = (l : G)
      rw [action_lift]
      change (n : G) * F.phi (F.phi.symm ((n : G)⁻¹ * (l : G) * ((n : G)⁻¹)⁻¹)) *
        (n : G)⁻¹ = (l : G)
      rw [F.phi.apply_symm_apply]
      group
    have h := LinearMap.congr_fun
      (source_lower_covariance F.phi L (n : G) (F.levi_map J) hnorm Xi rho hext z) v
    change (T).val (rho z v) = rho (lowerAction F.phi L (n : G) (F.levi_map J) hnorm z) ((T).val v) at h
    rw [hz] at h
    exact h

variable (hgeo : StandardLeviSplits C)
  (hinput : AssociatedSourceSupportInput C hgeo hBN hroot)
  (hirr : IsIrreducible rho) (hcusp : Cuspidal C J rho)

include longest hminus hBN hroot hn Xi hext hinput hirr hcusp in
theorem exists_supported_equiv :
    ∃ E : Representation.Equiv (induced C hgeo J hJ (F.fieldRho J rho))
      (induced C hgeo J hJ rho),
      SupportedBetween C hgeo J J hJ hJ (F.fieldRho J rho) rho E.toIntertwiningMap (n : G) :=
  hinput.associated_equiv J J hJ hJ d d (F.fieldRho J rho) rho
    (fieldRho_irreducible C F J rho hirr) (fieldRho_cuspidal C F J rho hcusp) hirr hcusp
    (opposition C longest J) hopp n hn
    (lowerSourceEquiv C F J rho longest hJ hminus hBN hroot n hn Xi hext)

include hinput hirr hcusp in
theorem exists_original_scalar_equiv :
    ∃ E : Representation.Equiv (induced C hgeo J hJ (F.fieldRho J rho))
      (induced C hgeo J hJ rho),
      SupportedBetween C hgeo J J hJ hJ (F.fieldRho J rho) rho E.toIntertwiningMap (n : G) ∧
      ∃ c : ℂ, ∀ f : standardInducedSpace C hgeo J hJ rho,
        rawCorrected C longest J hJ hminus hBN hroot n hn F (hgeo.full J hJ) Xi rho hext f =
          c • E (fieldPullback C F J (hgeo.full J hJ) rho f) := by
  obtain ⟨E, hE⟩ := exists_supported_equiv C F J rho longest hJ hminus hBN hroot n hn Xi hext
    hgeo hinput hirr hcusp
  letI : IsIrreducible rho := hirr
  letI : Nontrivial rho.asModule := IsSimpleModule.nontrivial (MonoidAlgebra ℂ L) rho.asModule
  letI : Nontrivial (Fin d → ℂ) := rho.asModuleEquiv.symm.toEquiv.nontrivial
  have hEnz : E.toIntertwiningMap ≠ 0 := by
    intro hz
    obtain ⟨v, hv⟩ := exists_ne (0 : Fin d → ℂ)
    let f := supportedUnit (C.parabolic b J) (standardInflated C hgeo J hJ (F.fieldRho J rho)) v
    have he0 : E f = 0 := congrArg (fun A : IntertwiningMap
      (induced C hgeo J hJ (F.fieldRho J rho)) (induced C hgeo J hJ rho) => A f) hz
    have hf0 : f = 0 := E.injective (he0.trans (map_zero E).symm)
    have hv0 := congrArg (fun x => x.val (1 : G)) hf0
    exact hv (by simpa only [f, supportedUnit_one, Submodule.coe_zero, Pi.zero_apply] using hv0)
  let Q := untwisted C F J (hgeo.full J hJ) rho longest hJ hminus hBN hroot n hn Xi hext
  have hQ : SupportedBetween C hgeo J J hJ hJ (F.fieldRho J rho) rho Q (n : G) := by
    intro v x hx
    exact untwisted_supportedUnit_eq_zero C F J (hgeo.full J hJ) rho
      longest hJ hminus hBN hroot n hn Xi hext v x hx
  obtain ⟨c, hc⟩ := hinput.line J J hJ hJ d d (F.fieldRho J rho) rho
    (fieldRho_irreducible C F J rho hirr) (fieldRho_cuspidal C F J rho hcusp) hirr hcusp
    (opposition C longest J) hopp n hn Q E.toIntertwiningMap hQ hE hEnz
  refine ⟨E, hE, c, ?_⟩
  intro f
  have h := congrArg (fun A : IntertwiningMap (induced C hgeo J hJ (F.fieldRho J rho))
    (induced C hgeo J hJ rho) => A (fieldPullback C F J (hgeo.full J hJ) rho f)) hc
  change Q (fieldPullback C F J (hgeo.full J hJ) rho f) =
    c • E (fieldPullback C F J (hgeo.full J hJ) rho f) at h
  exact (untwisted_factorization C F J (hgeo.full J hJ) rho
    longest hJ hminus hBN hroot n hn Xi hext f).symm.trans h

end Feit.CarterOppositeAssociatedUnitR28
