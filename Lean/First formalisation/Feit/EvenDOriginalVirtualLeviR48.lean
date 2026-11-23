import Feit.CommonVirtualOriginalIntersectionR48
import Feit.EvenDOriginalBranchEmbeddingR46

/-! Original even-D virtual conclusion with the exact Levi intersection.
The existing fibre/diagonal-quotient transport is reused. The SAME finite
cocycle cover now exports the identification of its lower intersection with
M, compatible with original S coordinates and the literal theta character.
This is an internal virtual consumer; original geometric callers construct
its virtual and pairing, as in the existing R44 endpoint. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.EvenDOriginalVirtualLeviR48
open EvenDOriginalAmbientFibreR44 EvenDOriginalVirtualMatchedR44 VirtualFiberProduct
open EvenDOriginalBranchEmbeddingR46 CoprimeMultiplicitySourceGeometryR2
variable {S B : Type} [Group S] [Group B] [Finite S] [Finite B]
  (a : B →* MulAut S) (M : Subgroup S) (b : B →* MulAut M)
  (hab : ∀ z m, (b z m : S)=a z m)
local instance : Finite (S ⋊[a] B) :=
  Finite.of_equiv (S × B) SemidirectProduct.equivProd.symm
local instance : Finite (D a M b) :=
  Finite.of_equiv ((S × M) × B) SemidirectProduct.equivProd.symm
local notation "N" => EvenDOriginalAmbientFibreR44.normal a
local notation "H" => lower a M b hab
local notation "ne" => EvenDOriginalAmbientFibreR44.normalEquiv a
local notation "me" => lowerNormalEquiv a M b hab

include hab in
theorem exists_original_Levi_matched
    (hM : M≠⊤) (hcentre : Subgroup.center S=⊥)
    (houter : ∀ z, a z∈(MulAut.conj : S →* MulAut S).range → z=1)
    (chi : Irr S) (theta : Irr M)
    (hchi : ∀ z x, chi (a z x)=chi x)
    (htheta : ∀ z x, theta (b z x)=theta x)
    (hfields : chi.field≤theta.field)
    (v : VirtualCharacter (D a M b))
    (hvalues : ∀ x, VirtualCharacter.character v x∈theta.field)
    (hpair : characterInnerProduct
      (fun x : S × M => VirtualCharacter.character v (SemidirectProduct.inl x))
      (fun x => chi x.1 * star (theta x.2))=1)
    (hBrauer : ∀ (G : Type) [Group G] [Finite G], BrauerRealisationInput G) :
    ∃ P : CyclotomicMatchedPairRealization S chi.realization
        ((conjugationImage N).map (MulAut.congr (ne).symm).toMonoidHom),
      ∃ f : M ≃* (P.normal ⊓ P.lower : Subgroup P.ambient),
        (∀ m, P.normalEquiv ⟨(f m).val,(f m).property.1⟩=(m : S)) ∧
        (∀ m, P.pair.alpha.character (f m)=theta.realization.character m) ∧
        P.pair.alpha.field=theta.field := by
  have htriv := centralizer_eq_bot a hcentre houter
  have hC : VirtualDiagonalCentralizer.centralizer N ≤ H := by rw [htriv]; exact bot_le
  let e := EvenDTrialityCommonFibreR43.diagonalQuotientEquiv N H hC htriv
  let vf := fibreVirtual a M b hab v
  let vq := pullbackVirtual e.symm vf
  have hvq (x : VirtualDiagonalCentralizer.Quotient N H hC) :
      VirtualCharacter.character vq x ∈ (EvenDOriginalVirtualMatchedR44.lowerCharacter a M b hab theta).field := by
    simp only [EvenDOriginalVirtualMatchedR44.lowerCharacter, VirtualCentralizer.pullbackIrr_field]
    rw [pullbackVirtual_character]
    exact fibreVirtual_field a M b hab v theta.field hvalues _
  have hpq : characterInnerProduct
      (fun x : N × (N).subgroupOf H => VirtualCharacter.character
        (VirtualCharacter.inflate (VirtualDiagonalCentralizer.quotientMap N H hC)
          (VirtualDiagonalCentralizer.quotientMap_surjective N H hC) vq)
        (VirtualDiagonalCentralizer.normalProductInclusion N H x))
      (fun x => upper a chi x.1 * star (EvenDOriginalVirtualMatchedR44.lowerCharacter a M b hab theta x.2)) = 1 := by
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
  have hfields' : (upper a chi).field ≤ (EvenDOriginalVirtualMatchedR44.lowerCharacter a M b hab theta).field := by
    simpa only [upper, EvenDOriginalVirtualMatchedR44.lowerCharacter, VirtualCentralizer.pullbackIrr_field] using hfields
  obtain ⟨P0,f0,hcoord,hlow,hfield⟩ :=
    CommonVirtualOriginalIntersectionR48.exists_original_intersection N H
      (supplement a M b hab) (proper a M b hab hM) hC
      (upper a chi) (EvenDOriginalVirtualMatchedR44.lowerCharacter a M b hab theta)
      (upper_invariant a chi hchi) (lower_invariant a M b hab theta htheta)
      hfields' vq hvq hpq hBrauer
  let P := P0.originalCoordinates (ne).symm chi.realization
    ((conjugationImage N).map (MulAut.congr (ne).symm).toMonoidHom)
    (by intro n; simp only [Irr.realization_character,upper,pullbackIrr_apply]) rfl
  let em : M ≃* (N ⊓ H : Subgroup (S ⋊[a] B)) :=
    (me).trans (intersectionEquiv N H)
  let f : M ≃* (P.normal ⊓ P.lower : Subgroup P.ambient) := em.trans f0
  refine ⟨P,f,?_,?_,?_⟩
  · intro m
    change (ne).symm (P0.normalEquiv ⟨(f0 (em m)).val,(f0 (em m)).property.1⟩)=(m : S)
    rw [hcoord]
    rfl
  · intro m
    change P0.pair.alpha.character (f0 (em m))=theta.realization.character m
    rw [hlow]
    simp only [em,MulEquiv.trans_apply,MulEquiv.symm_apply_apply,
      Irr.realization_character,EvenDOriginalVirtualMatchedR44.lowerCharacter,pullbackIrr_apply]
  · change P0.pair.alpha.field=theta.field
    exact hfield.trans (VirtualCentralizer.pullbackIrr_field _ theta)

end Feit.EvenDOriginalVirtualLeviR48
