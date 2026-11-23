import Feit.EvenDOriginalPreimageSourceR48
import Feit.EvenDOriginalVirtualLeviR48

/-! Original one-graph conclusion from the retained NONSPLIT skew source.
The full quotient preimage is identified with the same ambient fibre. Its
raw geometry constructs the virtual and coefficient one; the original-Levi
return keeps the literal M, beta and full stabilizer. In particular the
source retains psi^(r+1)=F*K(a^(r+1)), allowing the twisted graph relation
a^t=gamma, including t=1. No split root, virtual, pairing or matched output
is an input. Actual geometric/source applicability remains explicit. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.EvenDOriginalOneGraphLeviR48
open VirtualFiberProduct EvenDTrialityCommonFibreR43
open EvenDOriginalBranchEmbeddingR46

variable {S B : Type} [Group S] [Group B] [Finite S] [Finite B]
  (a : B →* MulAut S) (M : Subgroup S) (b : B →* MulAut M)
  (hab : ∀ z m, (b z m : S)=a z m)
local instance : Finite (S ⋊[a] B) :=
  Finite.of_equiv (S × B) SemidirectProduct.equivProd.symm
local notation "N" => EvenDOriginalAmbientFibreR44.normal a
local notation "L" => EvenDOriginalAmbientFibreR44.lower a M b hab

/-- This is the actual full preimage; no abstract replacement actor. -/
def fullPreimageEquiv :
    preimageActor N L ⊤ ≃* VirtualDiagonalCentralizer.Ambient N L where
  toFun x := x.val
  invFun x := ⟨x,by trivial⟩
  left_inv x := by apply Subtype.ext; rfl
  right_inv x := rfl
  map_mul' x y := rfl

include hab in
theorem original_one_graph_full_stabilizer_Levi
    (chi : Irr S) (beta : Irr M)
    (G : EvenDOriginalPreimageSourceR48.Source N L ⊤
      (EvenDOriginalVirtualMatchedR44.upper a chi)
      (EvenDOriginalVirtualMatchedR44.lowerCharacter a M b hab beta))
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
  obtain ⟨vt,hvt,hpt⟩ := G.exists_virtual
  let et := fullPreimageEquiv a M b hab
  let v := pullbackVirtual et.symm vt
  have hv (x : VirtualDiagonalCentralizer.Ambient N L) :
      VirtualCharacter.character v x∈
        (EvenDOriginalVirtualMatchedR44.lowerCharacter a M b hab beta).field := by
    change VirtualCharacter.character (pullbackVirtual et.symm vt) x∈_
    rw [pullbackVirtual_character]
    exact hvt _
  have hp : characterInnerProduct
      (fun x : N × (N).subgroupOf L => VirtualCharacter.character v
        (VirtualDiagonalCentralizer.normalProductInclusion N L x))
      (fun x => EvenDOriginalVirtualMatchedR44.upper a chi x.1 *
        star (EvenDOriginalVirtualMatchedR44.lowerCharacter a M b hab beta x.2))=1 := by
    have he (x : N × (N).subgroupOf L) :
        et.symm (VirtualDiagonalCentralizer.normalProductInclusion N L x)=
          intoSubgroup N L (preimageActor N L ⊤) (normal_le_preimageActor N L ⊤) x := by
      apply Subtype.ext
      rfl
    change characterInnerProduct
      (fun x : N × (N).subgroupOf L => VirtualCharacter.character (pullbackVirtual et.symm vt)
        (VirtualDiagonalCentralizer.normalProductInclusion N L x)) _=1
    simpa only [pullbackVirtual_character,he] using hpt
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


#check original_one_graph_full_stabilizer_Levi
end Feit.EvenDOriginalOneGraphLeviR48
