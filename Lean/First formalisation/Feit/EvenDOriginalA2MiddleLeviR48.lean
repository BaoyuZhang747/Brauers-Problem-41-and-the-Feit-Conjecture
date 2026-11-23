import Feit.EvenDOriginalA2MiddleVirtualR48
import Feit.EvenDOriginalVirtualLeviR48

/-! Exact original Case2 lower-Levi endpoint. The retained raw producer
constructs the same virtual and normal coefficient, then the original-Levi
return exports the exact intersection with M, original S coordinates and
literal beta character. Full-stabilizer image and all geometric/source
qualifications are unchanged; no matched outcome is an input. -/

noncomputable section
set_option Elab.async false
open scoped Classical BigOperators
namespace Feit.EvenDOriginalA2MiddleLeviR48
open VirtualFiberProduct F4EqualVirtualProjectorR35 IsotypicStabilizerTraceR2
open EvenDOriginalBranchEmbeddingR46

variable {S B GU CohLower : Type} [Group S] [Group B] [Group GU] [Group CohLower]
  [Finite S] [Finite B] [Finite GU] [Finite CohLower]
  (a : B →* MulAut S) (M : Subgroup S) (b : B →* MulAut M)
  (hab : ∀ z m, (b z m : S)=a z m)
  (TU : Subgroup GU) (TL : Subgroup CohLower) (etaU : Irr TU) (etaL : Irr TL)
  (jU : S ⋊[a] B →* stabilizer TU etaU)
  (jL : M ⋊[b] B →* stabilizer TL etaL)
  (omegaU : VirtualCharacter GU) (omegaL : VirtualCharacter CohLower)

local instance : Fintype TU := Fintype.ofFinite _
local instance : Fintype TL := Fintype.ofFinite _
local instance : Finite (S ⋊[a] B) :=
  Finite.of_equiv (S × B) SemidirectProduct.equivProd.symm
local instance : Finite (M ⋊[b] B) :=
  Finite.of_equiv (M × B) SemidirectProduct.equivProd.symm

local notation "U" => projected TU etaU jU omegaU
local notation "W" => projected TL etaL jL omegaL
local notation "N" => EvenDOriginalAmbientFibreR44.normal a
local notation "L" => EvenDOriginalAmbientFibreR44.lower a M b hab
local notation "betaN" => EvenDOriginalVirtualMatchedR44.lowerCharacter a M b hab

include hab in
theorem original_middle_full_stabilizer_Levi
    (hdegreeU : etaU.degree=1) (hdegreeL : etaL.degree=1)
    (RU : VirtualCharacter S) (RL : VirtualCharacter M)
    (htraceU : ∀ n : S, (Nat.card TU : ℂ)⁻¹ * ∑ t : TU, etaU t⁻¹ *
      VirtualCharacter.character omegaU (inclusion TU etaU (jU (SemidirectProduct.inl n)) * t)=
        VirtualCharacter.character RU n)
    (htraceL : ∀ m : M, (Nat.card TL : ℂ)⁻¹ * ∑ t : TL, etaL t⁻¹ *
      VirtualCharacter.character omegaL (inclusion TL etaL (jL (SemidirectProduct.inl m)) * t)=
        VirtualCharacter.character RL m)
    (chi : Irr S) (beta : Irr M) (epsilon : ℤ) (hepsilon : epsilon*epsilon=1)
    (hupper : RU chi=epsilon*2) (hlower : RL beta=2)
    (hintsU : ∀ g, ∃ z : ℤ, VirtualCharacter.character omegaU g=(z : ℂ))
    (hintsL : ∀ g, ∃ z : ℤ, VirtualCharacter.character omegaL g=(z : ℂ))
    (hetaU : etaU.field ≤ beta.field) (hetaL : etaL.field ≤ beta.field)
    (Actor : Subgroup ((S ⋊[a] B) ⧸ N)) (hindex : Actor.index=3)
    (G2 : EvenDOriginalPreimageSourceR48.Source N L Actor
      (EvenDOriginalVirtualMatchedR44.upper a chi) (betaN beta))
    (hproper : M ≠ ⊤) (hcentre : Subgroup.center S=⊥)
    (houter : ∀ z, a z ∈ (MulAut.conj : S →* MulAut S).range → z=1)
    (hchi : ∀ z s, chi (a z s)=chi s)
    (hbeta : ∀ z n, beta (b z n)=beta n)
    (hfields : chi.field ≤ beta.field)
    (hfull : ∀ f : fullAmbient chi, ∃ s : S, ∃ z : B,
      f.val=MulAut.conj s * a z)
    (hBrauer : ∀ (G : Type) [Group G] [Finite G], BrauerRealisationInput G) :
    ∃ P : CyclotomicMatchedPairRealization S chi.realization (fullAmbient chi),
      ∃ f : M ≃* (P.normal ⊓ P.lower : Subgroup P.ambient),
        (∀ m, P.normalEquiv ⟨(f m).val,(f m).property.1⟩=(m : S)) ∧
        (∀ m, P.pair.alpha.character (f m)=beta.realization.character m) ∧
        P.pair.alpha.field=beta.field := by
  obtain ⟨v,hv,hp⟩ := EvenDOriginalA2MiddleVirtualR48.exists_original_middle_virtual
    a M b hab TU TL etaU etaL jU jL omegaU omegaL hdegreeU hdegreeL RU RL
    htraceU htraceL chi beta epsilon hepsilon hupper hlower hintsU hintsL hetaU hetaL
    Actor hindex G2 hchi hbeta
  let e := EvenDOriginalAmbientFibreR44.fibreEquiv a M b hab
  let w : VirtualCharacter (EvenDOriginalActorTensorR44.D a b) := pullbackVirtual e v
  have hw (x : EvenDOriginalActorTensorR44.D a b) : VirtualCharacter.character w x ∈ beta.field := by
    change VirtualCharacter.character (pullbackVirtual e v) x ∈ beta.field
    rw [pullbackVirtual_character]
    have hx := hv (e x)
    simpa only [EvenDOriginalVirtualMatchedR44.lowerCharacter,
      VirtualCentralizer.pullbackIrr_field] using hx
  have hback (x : VirtualDiagonalCentralizer.Ambient N L) :
      VirtualCharacter.character (EvenDOriginalAmbientFibreR44.fibreVirtual a M b hab w) x=
      VirtualCharacter.character v x := by
    rw [EvenDOriginalAmbientFibreR44.fibreVirtual,pullbackVirtual_character]
    change VirtualCharacter.character (pullbackVirtual e v) (e.symm x)=_
    rw [pullbackVirtual_character]
    exact congrArg (VirtualCharacter.character v) (e.apply_symm_apply x)
  have hpw : characterInnerProduct
      (fun x : S × M => VirtualCharacter.character w (SemidirectProduct.inl x))
      (fun x => chi x.1 * star (beta x.2))=1 := by
    rw [← EvenDOriginalAmbientFibreR44.fibreVirtual_pairing a M b hab w chi beta]
    simpa only [hback,EvenDOriginalVirtualMatchedR44.upper,
      EvenDOriginalVirtualMatchedR44.lowerCharacter] using hp
  have hresult := EvenDOriginalVirtualLeviR48.exists_original_Levi_matched
    a M b hab hproper hcentre houter chi beta hchi hbeta hfields w hw hpw hBrauer
  have haction : (conjugationImage N).map
      (MulAut.congr (EvenDOriginalAmbientFibreR44.normalEquiv a).symm).toMonoidHom=
      fullAmbient chi := by
    change (conjugationAction N).range.map _ = _
    rw [← MonoidHom.range_comp]
    change (action a).range=fullAmbient chi
    ext f
    constructor
    · rintro ⟨x,rfl⟩
      apply (Irr.automorphism_eq_self_iff _ chi).mpr
      intro n
      rw [action_apply,Irr.apply_conj,hchi]
    · intro hf
      obtain ⟨s,z,hf⟩ := hfull ⟨f,hf⟩
      refine ⟨⟨s,z⟩,?_⟩
      rw [action_eq]
      exact hf.symm
  rw [← haction]
  exact hresult

end Feit.EvenDOriginalA2MiddleLeviR48
