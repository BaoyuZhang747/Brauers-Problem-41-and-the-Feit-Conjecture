import Feit.CarterOppositeLiteralSupportR28
import Feit.CarterFieldRankOneTransportR14
import Feit.CoinducedCoefficientTransportR13
import Feit.ParabolicInflationCovarianceR13

/-! The original corrected operator between its two actual inducing sources.
Pure inverse field pullback changes rho to fieldRho rho. Removing that
pullback from the SAME K0 produces a genuine G-map with its original n-support.
No source equivalence, invertibility, centrality or support premise is added.
-/
noncomputable section
open scoped Classical
namespace Feit.CarterOppositeTwoSourceAttachmentR28
open Representation CoinductionSupport
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14 CarterNegativeBaseR16
open CarterOppositionQuotientR24 CarterOppositionRadicalExchangeR25
open CarterOppositeSourceEvenPowerR27 CarterOppositeLiteralSupportR28
open CyclicLiftQuotientR14 CyclicLiftSourceTransportR14
open CoinducedAutomorphismTransportR13 (subgroupEquiv)
open CarterCoefficientSupportR15 ParabolicLeviProjectionR13

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin) (J : Finset I)
  (hpos : LeviSplit (C.levi J) (C.radical b J)) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))

local notation "L" => C.levi J
local notation "Uplus" => C.radical b J
local notation "Pplus" => C.parabolic b J
local notation "Z" => rho.comp hpos.projection
local notation "Zphi" => MonoidHom.comp (F.fieldRho J rho) hpos.projection
local notation "CP" => coindV (Subgroup.subtype Pplus) Z
local notation "CPphi" => coindV (Subgroup.subtype Pplus) Zphi
local notation "RP" => coind (Subgroup.subtype Pplus) Z
local notation "RPphi" => coind (Subgroup.subtype Pplus) Zphi

private theorem inflated_covariance (p : Pplus) (v : Fin d → ℂ) :
    Z p v = Zphi (subgroupEquiv F.phi Pplus Pplus (F.parabolic_map b J) p) v := by
  letI : (Subgroup.subgroupOf Uplus Pplus).Normal := hpos.normal
  have hL : ∀ x ∈ L, F.phi x ∈ L := fun x hx => (F.levi_mem_iff J x).mpr hx
  have hU : ∀ x ∈ Uplus, F.phi x ∈ Uplus :=
    fun x hx => (F.stable_mem_iff Uplus (F.radical_map b J) x).mpr hx
  apply ParabolicInflationCovarianceR13.inflate_automorphism_covariance
    Pplus L Uplus Pplus L Uplus le_sup_left le_sup_right hpos.disjoint hpos.product
    le_sup_left le_sup_right hpos.disjoint hpos.product
    F.phi (F.parabolic_map b J) hL hU rho (F.fieldRho J rho) (LinearMap.id) ?_ p v
  intro l x
  have he : restrictMap F.phi.toMonoidHom L L hL l = F.phiLevi J l := Subtype.ext rfl
  change rho l x = rho ((F.phiLevi J).symm (restrictMap F.phi.toMonoidHom L L hL l)) x
  rw [he, MulEquiv.symm_apply_apply]

def fieldPullback : Representation.Equiv RP (MonoidHom.comp RPphi F.phi.toMonoidHom) :=
  CoinducedCoefficientTransportR13.equiv F.phi Pplus Pplus (F.parabolic_map b J)
    Z Zphi (LinearEquiv.refl ℂ (Fin d → ℂ)) (inflated_covariance C F J hpos rho)

local notation "E" => fieldPullback C F J hpos rho

theorem fieldPullback_value (f : CP) (x : G) :
    (E f).val x = f.val (F.phi.symm x) := rfl

theorem fieldPullback_supportedUnit (v : Fin d → ℂ) :
    E (supportedUnit Pplus Z v) = supportedUnit Pplus Zphi v := by
  apply Subtype.ext
  funext x
  rw [fieldPullback_value]
  by_cases hx : x ∈ Pplus
  · obtain ⟨p, hp⟩ := (subgroupEquiv F.phi Pplus Pplus (F.parabolic_map b J)).surjective ⟨x, hx⟩
    have hpx : F.phi (p : G) = x := congrArg Subtype.val hp
    have hback : F.phi.symm x = (p : G) := by rw [← hpx, F.phi.symm_apply_apply]
    rw [hback, supportedUnit_apply, dif_pos p.property, supportedUnit_apply, dif_pos hx]
    exact (inflated_covariance C F J hpos rho p v).trans
      (congrArg (fun q : Pplus => Zphi q v) hp)
  · have hback : F.phi.symm x ∉ Pplus := by
      intro hp
      apply hx
      have hm := (F.parabolic_mem_iff b J (F.phi.symm x)).mpr hp
      simpa only [F.phi.apply_symm_apply] using hm
    rw [supportedUnit_apply, dif_neg hback, supportedUnit_apply, dif_neg hx]

theorem fieldPullback_inverse_supportedUnit (v : Fin d → ℂ) :
    (E).symm (supportedUnit Pplus Zphi v) = supportedUnit Pplus Z v := by
  have h := congrArg (fun f : CPphi => (E).symm f) (fieldPullback_supportedUnit C F J hpos rho v)
  exact h.symm.trans ((E).symm_apply_apply _)

theorem fieldPullback_inverse_right (g : G) (f : CPphi) :
    (E).symm (RPphi g f) = RP (F.phi.symm g) ((E).symm f) := by
  apply Subtype.ext
  funext x
  change f.val (F.phi x * g) = f.val (F.phi (x * F.phi.symm g))
  rw [map_mul, F.phi.apply_symm_apply]

variable (longest : StandardLongestChoices C) (hJ : J ⊆ b.support)
  (hminus : ∀ a : I, P.root (C.act C.longest a) = -P.root a)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  (n : D.N) (hn : QuotientGroup.mk' (D.B.subgroupOf D.N) n = opposition C longest J)
  (Xi : Representation ℂ (carrier F.phi (C.levi J) (n : G)) (Fin d → ℂ))
  (hext : ∀ l : C.levi J, Xi (lowerHom F.phi (C.levi J) (n : G) l) = rho l)

local notation "Uminus" => C.radical (negativeBase P b) J
local notation "Pminus" => C.parabolic (negativeBase P b) J
local notation "hneg" => negative_split C longest J hJ hminus hBN hroot n hn hpos
local notation "hnorm" => lift_normalizes_levi C longest J hJ hminus hBN hroot n hn
local notation "K0" => rawCorrected C longest J hJ hminus hBN hroot n hn F hpos Xi rho hext

private theorem raw_covariance (g : G) (f : CP) : K0 (RP g f) = RP (F.phi g) (K0 f) := by
  letI : (Subgroup.subgroupOf Uplus Pplus).Normal := hpos.normal
  letI : (Subgroup.subgroupOf Uminus Pminus).Normal := LeviSplit.normal hneg
  exact CyclicLiftCorrectedCarrierR14.corrected_right
    L Pplus Uplus Pminus Uminus le_sup_left le_sup_right hpos.disjoint hpos.product
    le_sup_left le_sup_right (LeviSplit.disjoint hneg) (LeviSplit.product hneg)
    rho F.phi (n : G) (F.levi_map J) (hnorm) Xi hext
    (by simpa only [action_lift] using
      action_positive_parabolic_map C longest J hJ hminus hBN hroot n hn F)
    (by
      intro x hx
      rw [action_lift, ← action_positive_radical_map C longest J hJ hminus hBN hroot n hn F]
      exact ⟨x, hx, rfl⟩)
    (Nat.card Uplus : ℚ) g f

def untwisted : IntertwiningMap RPphi RP where
  toLinearMap := LinearMap.comp K0 (E).symm.toLinearEquiv.toLinearMap
  isIntertwining' g := by
    apply LinearMap.ext
    intro f
    change K0 ((E).symm (RPphi g f)) = RP g (K0 ((E).symm f))
    rw [fieldPullback_inverse_right]
    simpa only [F.phi.apply_symm_apply] using
      raw_covariance C F J hpos rho longest hJ hminus hBN hroot n hn Xi hext
        (F.phi.symm g) ((E).symm f)

local notation "Q" => untwisted C F J hpos rho longest hJ hminus hBN hroot n hn Xi hext

theorem untwisted_factorization (f : CP) : Q (E f) = K0 f := by
  change K0 ((E).symm ((E) f)) = K0 f
  rw [(E).symm_apply_apply]

theorem untwisted_supportedUnit_eq_zero (v : Fin d → ℂ) (x : G)
    (hx : ¬ ∃ a : Pplus, ∃ c : Pplus, x = (a : G) * (n : G) * (c : G)) :
    (Q (supportedUnit Pplus Zphi v)).val x = 0 := by
  change (K0 ((E).symm (supportedUnit Pplus Zphi v))).val x = 0
  rw [fieldPullback_inverse_supportedUnit]
  exact rawCorrected_supportedUnit_eq_zero
    C longest J hJ hminus hBN hroot n hn F hpos Xi rho hext v x hx

end Feit.CarterOppositeTwoSourceAttachmentR28
