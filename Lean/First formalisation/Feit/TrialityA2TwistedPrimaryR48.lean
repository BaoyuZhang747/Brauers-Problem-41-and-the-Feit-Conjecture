import Feit.TrialityA2PrimaryLineR48
import Feit.OddDualityTheorem

/-! T4 even-f lower primary extension of the SAME theta=eta0*rho.
The actual split primary lift constructs etaHat, while odd duality gives
an original rational extension of rho. Their literal twist extends theta
and remains in theta's field. No lower extension or field bound for an
extension is assumed. Rationality of the published unipotent rho and its
original actor invariance remain source inputs to this internal consumer. -/
noncomputable section
set_option Elab.async false
namespace Feit.TrialityA2TwistedPrimaryR48
open CharacterExtensions TrialityCoprimeOriginalComplementR45
open TrialityCoprimeOriginalTransportR45 TrialityCoprimeOriginalLowerR47
open TrialityA2PrimaryLineR48

variable {A : Type} [Group A] [Finite A]
  (N H : Subgroup A) [N.Normal] [IsCyclic (A ⧸ N)]
  (E : Subgroup (A ⧸ N)) (hcover : N ⊔ H=⊤)
  (u : actualUpper N E) (huH : (u : A)∈H)
  (m : ℕ) (hperiod : u^m=1) (horder : orderOf (preimageMap N E u)=m)
  (hgen : Subgroup.zpowers (preimageMap N E u)=⊤)
  (eta : N.subgroupOf H →* ℂˣ)
  (hEta : ∀ c t, eta (torusOriginal N H E (lowerAction N H E u huH c t))=
    eta (torusOriginal N H E t))

local notation "MN" => Subgroup.subgroupOf N H
local notation "EL" => Subgroup.comap (MulEquiv.toMonoidHom (commonQuotientEquiv N H hcover)) E
local notation "HE" => canonicalLower N H E hcover

include huH hperiod horder hgen hEta in
theorem original_twisted_primary_extension
    (rho theta : Irr MN) (htheta : theta=rho.twist eta)
    (hrational : rho.field=⊥)
    (hrho : ∀ h t, rho (conjugationAction MN h t)=rho t)
    (hEtaValues : ∀ t, (eta t : ℂ)∈theta.field)
    (hodd : Odd (Nat.card E)) (hB : BrauerRealisationInput HE) :
    ∃ Y : OnPreimage MN theta EL, Y.val.field≤theta.field := by
  let leM := le_quotientPreimage MN EL
  let rhoE := normalCharacter MN rho HE leM
  let e := (preimageQuotientEquiv MN EL).trans
    (ComplementTransport.factorEquiv (commonQuotientEquiv N H hcover) E)
  letI : IsCyclic (HE ⧸ Subgroup.subgroupOf MN HE) := e.isCyclic.mpr inferInstance
  have hoddL : Odd (Nat.card (HE ⧸ Subgroup.subgroupOf MN HE)) := by
    rw [Nat.card_congr e.toEquiv]
    exact hodd
  have hrhoE : rhoE.field=⊥ := (normalCharacter_field MN rho HE leM).trans hrational
  have hreal (n : Subgroup.subgroupOf MN HE) : star (rhoE n)=rhoE n := by
    have hn : rhoE n∈(⊥ : IntermediateField ℚ ℂ) := hrhoE ▸ mem_characterField rhoE n
    obtain ⟨r,hr⟩ := IntermediateField.mem_bot.mp hn
    rw [← hr]
    simp
  have hinv (h : HE) (n : Subgroup.subgroupOf MN HE) :
      rhoE (conjugationAction (Subgroup.subgroupOf MN HE) h n)=rhoE n := by
    rw [normalCharacter_apply,normalCharacter_apply]
    exact hrho (h : H) (Subgroup.subgroupOfEquivOfLe leM n)
  obtain ⟨Z,_,hZ,_⟩ := unique_real_extension (Subgroup.subgroupOf MN HE) rhoE hoddL hB hinv hreal
  have hZfield : Z.val.field=⊥ := hZ.trans hrhoE
  let etaHat := primaryLine N H E hcover u huH m hperiod horder hgen eta hEta
  let Yirr := Z.val.twist etaHat
  have hY (n : Subgroup.subgroupOf MN HE) :
      Yirr n.val=normalCharacter MN theta HE leM n := by
    let n0 := Subgroup.subgroupOfEquivOfLe leM n
    have heta : etaHat n.val=eta n0 :=
      primaryLine_normal N H E hcover u huH m hperiod horder hgen eta hEta n0
    change (Z.val.twist etaHat) n.val=_
    rw [Irr.twist_apply,Z.property,normalCharacter_apply,normalCharacter_apply,htheta,Irr.twist_apply]
    rw [heta]
  let Y : OnPreimage MN theta EL := ⟨Yirr,hY⟩
  refine ⟨Y,?_⟩
  apply characterField_le_iff.mpr
  intro h
  change (Z.val.twist etaHat) h∈theta.field
  rw [Irr.twist_apply]
  apply theta.field.mul_mem
  · exact primaryLine_values N H E hcover u huH m hperiod horder hgen eta hEta
      theta.field hEtaValues h
  · have hz : Z.val h∈(⊥ : IntermediateField ℚ ℂ) := hZfield ▸ mem_characterField Z.val h
    exact (bot_le : (⊥ : IntermediateField ℚ ℂ)≤theta.field) hz

#check original_twisted_primary_extension
end Feit.TrialityA2TwistedPrimaryR48
