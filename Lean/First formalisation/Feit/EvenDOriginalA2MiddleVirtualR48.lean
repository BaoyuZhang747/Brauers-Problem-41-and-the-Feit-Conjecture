import Feit.EvenDOriginalA2ProjectedFourR48
import Feit.EvenDOriginalPreimageSourceR48

/-! Original Case2 middle label: construct BOTH terms in the manuscript's
4 minus3 using the SAME original chi and beta. The torus-projected tensor
has coefficient4; raw one-graph geometry constructs an integral virtual on
the actual index-three common-fibre preimage. Existing induction and full
normal-character invariance give coefficient3, so their literal difference
has coefficient1. No desired virtual, pairing or induction coefficient is
an input. The original geometry/source application remains precise. -/

noncomputable section
set_option Elab.async false
open scoped Classical BigOperators
namespace Feit.EvenDOriginalA2MiddleVirtualR48
open VirtualFiberProduct F4EqualVirtualProjectorR35 IsotypicStabilizerTraceR2
open VirtualDiagonalCentralizer EvenDTrialityCommonFibreR43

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

theorem exists_original_middle_virtual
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
    (hchi : ∀ z n, chi (a z n)=chi n)
    (hbeta : ∀ z m, beta (b z m)=beta m) :
    ∃ v : VirtualCharacter (VirtualDiagonalCentralizer.Ambient N L),
      (∀ z, VirtualCharacter.character v z ∈ (betaN beta).field) ∧
      characterInnerProduct
        (fun x : N × (N).subgroupOf L => VirtualCharacter.character v
          (VirtualDiagonalCentralizer.normalProductInclusion N L x))
        (fun x => EvenDOriginalVirtualMatchedR44.upper a chi x.1 * star (betaN beta x.2))=1 := by
  obtain ⟨v4,hv4,hp4⟩ := EvenDOriginalA2ProjectedFourR48.exists_original_projected_four
    a M b hab TU TL etaU etaL jU jL omegaU omegaL hdegreeU hdegreeL RU RL
    htraceU htraceL chi beta epsilon hepsilon hupper hlower hintsU hintsL hetaU hetaL
  obtain ⟨v2,hv2,hp2⟩ := G2.exists_virtual
  let D2 := preimageActor N L Actor
  let hn := normal_le_preimageActor N L Actor
  let tau := normalConstituent N L (EvenDOriginalVirtualMatchedR44.upper a chi) (betaN beta)
  letI : Fintype (N × (N).subgroupOf L) := Fintype.ofFinite _
  have h4 : characterInnerProduct tau
      (fun n : fibreNormal N L => VirtualCharacter.character v4 n.val)=4 := by
    rw [← VirtualFiberProduct.pairing_comp_equiv (normalProductEquiv N L)]
    simpa only [tau,normalConstituent,MulEquiv.symm_apply_apply,normalProductInclusion,
      MonoidHom.comp_apply,Subgroup.subtype_apply,MulEquiv.coe_toMonoidHom]
      using (characterInnerProduct_comm _ _).trans hp4
  have h2 : characterInnerProduct tau
      (fun n : fibreNormal N L => VirtualCharacter.character v2 ⟨n.val,hn n.property⟩)=1 := by
    rw [← VirtualFiberProduct.pairing_comp_equiv (normalProductEquiv N L)]
    simpa only [tau,normalConstituent,MulEquiv.symm_apply_apply,intoSubgroup,
      MonoidHom.codRestrict_apply,normalProductInclusion,MonoidHom.comp_apply,
      Subgroup.subtype_apply,MulEquiv.coe_toMonoidHom]
      using (characterInnerProduct_comm _ _).trans hp2
  have hd : D2.index=3 :=
    (preimageActor_index N L (EvenDOriginalAmbientFibreR44.supplement a M b hab) Actor).trans hindex
  have hinv := normalConstituent_invariant N L
    (EvenDOriginalVirtualMatchedR44.upper a chi) (betaN beta)
    (EvenDOriginalVirtualMatchedR44.upper_invariant a chi hchi)
    (EvenDOriginalVirtualMatchedR44.lower_invariant a M b hab beta hbeta)
  have hi := EvenDCommonFibreInductionR43.normal_pairing_induced
    (fibreNormal N L) D2 hn tau hinv (VirtualCharacter.character v2)
  rw [hd,h2] at hi
  let v := v4 - EvenDCommonFibreInductionR43.induce D2 v2
  have hv (x : VirtualDiagonalCentralizer.Ambient N L) :
      VirtualCharacter.character v x ∈ (betaN beta).field := by
    change VirtualCharacter.characterAddHom
      (v4 - EvenDCommonFibreInductionR43.induce D2 v2) x ∈ (betaN beta).field
    rw [map_sub]
    exact (betaN beta).field.sub_mem (hv4 x)
      (EvenDCommonFibreInductionR43.induce_values D2 v2 (betaN beta).field hv2 x)
  have hp : characterInnerProduct tau
      (fun n : fibreNormal N L => VirtualCharacter.character v n.val)=1 := by
    have hs : characterInnerProduct tau
        (fun n : fibreNormal N L => VirtualCharacter.character v n.val)=
        characterInnerProduct tau
          (fun n : fibreNormal N L => VirtualCharacter.character v4 n.val) -
        characterInnerProduct tau
          (fun n : fibreNormal N L => VirtualCharacter.character
            (EvenDCommonFibreInductionR43.induce D2 v2) n.val) := by
      change characterInnerProduct tau
        (fun n : fibreNormal N L => VirtualCharacter.characterAddHom
          (v4 - EvenDCommonFibreInductionR43.induce D2 v2) n.val)=_
      rw [map_sub]
      unfold characterInnerProduct
      simp only [Pi.sub_apply,sub_mul,Finset.sum_sub_distrib,mul_sub]
      rfl
    rw [hs,h4,EvenDCommonFibreInductionR43.induce_character,hi]
    norm_num
  refine ⟨v,hv,?_⟩
  rw [characterInnerProduct_comm]
  have he := VirtualFiberProduct.pairing_comp_equiv (normalProductEquiv N L) tau
    (fun n : fibreNormal N L => VirtualCharacter.character v n.val)
  simp only [tau,normalConstituent,MulEquiv.symm_apply_apply] at he
  exact he.trans hp

end Feit.EvenDOriginalA2MiddleVirtualR48
