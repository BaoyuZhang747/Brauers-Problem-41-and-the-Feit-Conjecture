import Feit.EvenDOriginalAmbientFibreR44
import Feit.CommonVirtualMatchedR43
import Feit.OuterSemidirectCentralizerR38
import Feit.MatchedRealizationOriginalCoordinatesR2

/-! Consume the triality tensor/correction on its original carrier to obtain
a matched pair on the original S. The actual semidirect ambient, lower
subgroup, original normal coordinates, supplement, properness, and individual
normal-character invariance are derived. The centralizer is calculated from
the original centreless group and its given outer complement; B is never
replaced by an automorphism image. This outer-complement specialization is
used only where the manuscript supplies that exact structural input.

The geometric virtual character, its actual normal pairing and value field
are outputs of the separately constructed torus/cohomology/correction chain.
They are explicit unfinished original obligations here, not cited background
or a claim that the whole triality case has been instantiated. -/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.EvenDOriginalVirtualMatchedR44
open EvenDOriginalAmbientFibreR44 VirtualFiberProduct

variable {S B : Type} [Group S] [Group B]
  (a : B →* MulAut S) (M : Subgroup S) (b : B →* MulAut M)
  (hab : ∀ z m, (b z m : S) = a z m)

private theorem conjugate_left (x : A a) (s : S) :
    (x * SemidirectProduct.inl s * x⁻¹).left = x.left * a x.right s * x.left⁻¹ := by
  have h : a x.right (a x.right⁻¹ x.left⁻¹) = x.left⁻¹ := by
    rw [map_inv a x.right]
    exact (a x.right).apply_symm_apply _
  simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right,
    SemidirectProduct.left_inl, SemidirectProduct.right_inl,
    SemidirectProduct.inv_left, mul_one, h]

local notation "N" => EvenDOriginalAmbientFibreR44.normal a
local notation "H" => lower a M b hab
local notation "ne" => normalEquiv a
local notation "me" => lowerNormalEquiv a M b hab

def upper (chi : Irr S) : Irr N := pullbackIrr (ne).symm chi
def lowerCharacter (theta : Irr M) : Irr ((N).subgroupOf H) := pullbackIrr (me).symm theta

theorem upper_invariant (chi : Irr S)
    (hinv : ∀ z s, chi (a z s) = chi s) (x : A a) (n : N) :
    upper a chi (conjugationAction N x n) = upper a chi n := by
  obtain ⟨s, rfl⟩ := (ne).surjective n
  simp only [upper, pullbackIrr_apply]
  change chi (x * SemidirectProduct.inl s * x⁻¹).left = chi s
  rw [conjugate_left, Irr.apply_conj, hinv]

theorem lower_invariant (theta : Irr M)
    (hinv : ∀ z m, theta (b z m) = theta m) (x : H) (m : (N).subgroupOf H) :
    lowerCharacter a M b hab theta (conjugationAction ((N).subgroupOf H) x m) =
      lowerCharacter a M b hab theta m := by
  obtain ⟨t, rfl⟩ := (me).surjective m
  simp only [lowerCharacter, pullbackIrr_apply]
  let y : M := ⟨x.val.left, x.property⟩
  have he : (me).symm (conjugationAction ((N).subgroupOf H) x ((me) t)) =
      y * b x.val.right t * y⁻¹ := by
    apply Subtype.ext
    change (x.val * SemidirectProduct.inl t.val * x.val⁻¹).left =
      y.val * (b x.val.right t : S) * y.val⁻¹
    rw [conjugate_left, hab]
  change theta ((me).symm (conjugationAction ((N).subgroupOf H) x ((me) t))) =
    theta ((me).symm ((me) t))
  rw [he, MulEquiv.symm_apply_apply, Irr.apply_conj, hinv]

theorem centralizer_eq_bot
    (hcentre : Subgroup.center S = ⊥)
    (houter : ∀ z, a z ∈ (MulAut.conj : S →* MulAut S).range → z = 1) :
    VirtualDiagonalCentralizer.centralizer N = ⊥ := by
  have h := OuterSemidirectCentralizerR38.centralizer_normal a houter
  rw [SemidirectProduct.range_inl_eq_ker_rightHom, hcentre, Subgroup.map_bot] at h
  exact h

variable [Finite S] [Finite B]
local instance ambientFinite : Finite (A a) :=
  Finite.of_equiv (S × B) SemidirectProduct.equivProd.symm
local instance tensorFinite : Finite (D a M b) :=
  Finite.of_equiv ((S × M) × B) SemidirectProduct.equivProd.symm

include hab in
/-- The constructed original virtual character supplies the retained
finite-cover theorem, with the exact lower field and original action image. -/
theorem exists_original_matched
    (hM : M ≠ ⊤) (hcentre : Subgroup.center S = ⊥)
    (houter : ∀ z, a z ∈ (MulAut.conj : S →* MulAut S).range → z = 1)
    (chi : Irr S) (theta : Irr M)
    (hchi : ∀ z s, chi (a z s) = chi s)
    (htheta : ∀ z m, theta (b z m) = theta m)
    (hfields : chi.field ≤ theta.field)
    (v : VirtualCharacter (D a M b))
    (hvalues : ∀ x, VirtualCharacter.character v x ∈ theta.field)
    (hpair : characterInnerProduct
      (fun x : S × M => VirtualCharacter.character v (SemidirectProduct.inl x))
      (fun x => chi x.1 * star (theta x.2)) = 1)
    (hBrauer : ∀ (G : Type) [Group G] [Finite G], BrauerRealisationInput G) :
    ∃ P : CyclotomicMatchedPairRealization S chi.realization
        ((conjugationImage N).map (MulAut.congr (ne).symm).toMonoidHom),
      P.pair.alpha.field = theta.field := by
  have htriv := centralizer_eq_bot a hcentre houter
  have hC : VirtualDiagonalCentralizer.centralizer N ≤ H := by rw [htriv]; exact bot_le
  let e := EvenDTrialityCommonFibreR43.diagonalQuotientEquiv N H hC htriv
  let vf := fibreVirtual a M b hab v
  let vq := pullbackVirtual e.symm vf
  have hvq (x : VirtualDiagonalCentralizer.Quotient N H hC) :
      VirtualCharacter.character vq x ∈ (lowerCharacter a M b hab theta).field := by
    simp only [lowerCharacter, VirtualCentralizer.pullbackIrr_field]
    rw [pullbackVirtual_character]
    exact fibreVirtual_field a M b hab v theta.field hvalues _
  have hpq : characterInnerProduct
      (fun x : N × (N).subgroupOf H => VirtualCharacter.character
        (VirtualCharacter.inflate (VirtualDiagonalCentralizer.quotientMap N H hC)
          (VirtualDiagonalCentralizer.quotientMap_surjective N H hC) vq)
        (VirtualDiagonalCentralizer.normalProductInclusion N H x))
      (fun x => upper a chi x.1 * star (lowerCharacter a M b hab theta x.2)) = 1 := by
    have heq (x : VirtualDiagonalCentralizer.Ambient N H) :
        VirtualCharacter.character
          (VirtualCharacter.inflate (VirtualDiagonalCentralizer.quotientMap N H hC)
            (VirtualDiagonalCentralizer.quotientMap_surjective N H hC) vq) x =
          VirtualCharacter.character vf x := by
      rw [VirtualCharacter.character_inflate, pullbackVirtual_character]
      change VirtualCharacter.character vf (e.symm (e x)) = _
      rw [MulEquiv.symm_apply_apply]
    simp_rw [heq]
    exact (fibreVirtual_pairing a M b hab v chi theta).trans hpair
  have hfields' : (upper a chi).field ≤ (lowerCharacter a M b hab theta).field := by
    simpa only [upper, lowerCharacter, VirtualCentralizer.pullbackIrr_field] using hfields
  obtain ⟨Z, cZ, fZ, alpha, _, _, _, _, _, _, haction, Q, _, hfield⟩ :=
    CommonVirtualMatchedR43.exists_matched_from_virtual N H
      (supplement a M b hab) (proper a M b hab hM) hC
      (upper a chi) (lowerCharacter a M b hab theta)
      (upper_invariant a chi hchi) (lower_invariant a M b hab theta htheta)
      hfields' vq hvq hpq hBrauer
  letI : CommGroup Z := cZ
  letI : Finite Z := fZ
  let P : CyclotomicMatchedPairRealization N (upper a chi).realization (conjugationImage N) := {
    ambient := CentralCocycleExtension.Extension N alpha
    normal := CentralCocycleExtension.normal N alpha
    lower := CentralCocycleExtension.lower N alpha H
    normalEquiv := (CentralCocycleExtension.normalEquiv N alpha).symm
    actionGroup := conjugationImage (CentralCocycleExtension.normal N alpha)
    pair := Q
    action_image := haction }
  refine ⟨P.originalCoordinates (ne).symm chi.realization _ ?_ rfl, ?_⟩
  · intro n
    simp only [Irr.realization_character, upper, pullbackIrr_apply]
  · simpa only [CyclotomicMatchedPairRealization.originalCoordinates_alpha, P,
      lowerCharacter, VirtualCentralizer.pullbackIrr_field] using hfield

end Feit.EvenDOriginalVirtualMatchedR44
