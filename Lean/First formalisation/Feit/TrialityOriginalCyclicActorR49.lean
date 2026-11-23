import Feit.TrialitySelectedActorAtR48

/-! Internal original-S actor transport depends on the generated cyclic
subgroup, not the spelling of its generator. This connects the actual
Steinberg-root generator to the canonical selected actor without changing
S, its character, the ambient matrices or the lower character/field.
Source callers must construct P internally; this helper gives no source
inhabitation or whole-proposition credit by itself. -/
noncomputable section
set_option Elab.async false
namespace Feit.TrialityOriginalCyclicActorR49
open CyclicAutomorphismAmbient TrialityOriginalFullRealizationR48

variable {S : Type} [Group S]

def ambientMap (psi eta : MulAut S)
    (hle : Subgroup.zpowers psi≤Subgroup.zpowers eta) : Ambient psi →* Ambient eta :=
  SemidirectProduct.map (MonoidHom.id S) (Subgroup.inclusion hle) (fun _ => rfl)

theorem ambientMap_injective (psi eta : MulAut S)
    (hle : Subgroup.zpowers psi≤Subgroup.zpowers eta) :
    Function.Injective (ambientMap psi eta hle) := by
  intro x y h
  apply SemidirectProduct.ext
  · exact congrArg (fun z : Ambient eta => z.left) h
  · apply Subtype.ext
    exact congrArg (fun z : Ambient eta => (z.right : MulAut S)) h

theorem action_map [Fintype S] (psi eta : MulAut S)
    (hle : Subgroup.zpowers psi≤Subgroup.zpowers eta) :
    CyclicLiftSourceTransportR14.action psi=
      (CyclicLiftSourceTransportR14.action eta).comp (ambientMap psi eta hle) := by
  apply MonoidHom.ext
  intro x
  apply MulEquiv.ext
  intro s
  rw [MonoidHom.comp_apply,CyclicLiftSourceTransportR14.action_apply,
    CyclicLiftSourceTransportR14.action_apply]
  rfl

theorem action_range_eq [Fintype S] (psi eta : MulAut S)
    (heq : Subgroup.zpowers psi=Subgroup.zpowers eta) :
    (CyclicLiftSourceTransportR14.action psi).range=
      (CyclicLiftSourceTransportR14.action eta).range := by
  apply le_antisymm
  · rintro f ⟨x,rfl⟩
    refine ⟨ambientMap psi eta (le_of_eq heq) x,?_⟩
    exact (DFunLike.congr_fun (action_map psi eta (le_of_eq heq)) x).symm
  · rintro f ⟨x,rfl⟩
    refine ⟨ambientMap eta psi (le_of_eq heq.symm) x,?_⟩
    exact (DFunLike.congr_fun (action_map eta psi (le_of_eq heq.symm)) x).symm

variable [Fintype S] (phi : MulAut S) (period : ℕ)
  (recognition : G2OriginalIsolatedOddR29.FieldRecognition phi period)
  (chi : Irr S) (psi : MulAut S)
  (hsub : Subgroup.zpowers psi=Subgroup.zpowers (phi^selectedPower phi chi))

include hsub in
theorem generator_fixed : Irr.automorphism psi chi=chi := by
  have hm : psi∈Subgroup.zpowers (phi^selectedPower phi chi) :=
    (le_of_eq hsub) (Subgroup.mem_zpowers psi)
  have hs := (CyclicCharacterStabilizerR12.selected_data phi chi).2.1
  have hm' : psi∈(CyclicCharacterStabilizerR12.stabilizer phi chi).map
      (Subgroup.zpowers phi).subtype := (le_of_eq hs.symm) hm
  have hi : psi∈Subgroup.zpowers phi ⊓ SelectorStabilizerGeometryR2.automorphisms chi :=
    (le_of_eq (CyclicCharacterStabilizerR12.stabilizer_image phi chi)) hm'
  exact hi.2

include hsub in
theorem normal_invariant (a : Ambient psi) (n : normal psi) :
    originalCharacter psi chi (conjugationAction (normal psi) a n)=
      originalCharacter psi chi n := by
  have hfix := generator_fixed phi chi psi hsub
  have h := CyclicAutomorphismAmbient.normalCharacter_invariant psi chi
    ((Irr.automorphism_eq_self_iff _ chi).mp hfix) a n
  simpa only [originalCharacter,VirtualFiberProduct.pullbackIrr_apply,
    CyclicAutomorphismAmbient.normalCharacter_apply] using h

include recognition hsub in
theorem centralizer_bot : Subgroup.centralizer (normal psi : Set (Ambient psi))=⊥ := by
  have hcanonical : Function.Injective
      (CyclicLiftSourceTransportR14.action (phi^selectedPower phi chi)) := by
    rw [G2OriginalSelectedAmbientR31.action_power,
      G2OriginalIsolatedOddR29.action_eq phi period recognition]
    exact recognition.equivalence.injective.comp
      (G2OriginalSelectedAmbientR31.inclusion_injective phi (selectedPower phi chi))
  have hfaithful : Function.Injective (CyclicLiftSourceTransportR14.action psi) := by
    rw [action_map psi (phi^selectedPower phi chi) (le_of_eq hsub)]
    exact hcanonical.comp (ambientMap_injective psi (phi^selectedPower phi chi) (le_of_eq hsub))
  calc
    Subgroup.centralizer (normal psi : Set (Ambient psi))=
        (conjugationAction (normal psi)).ker := (conjugationAction_ker _).symm
    _=(CyclicLiftSourceTransportR14.action psi).ker :=
      (MonoidHom.ker_mulEquiv_comp (conjugationAction (normal psi))
        (MulAut.congr (normalEquiv psi).symm)).symm
    _=⊥ := MonoidHom.ker_eq_bot _ hfaithful

include recognition hsub in
theorem action_image : (conjugationImage (normal psi)).map
    (MulAut.congr (normalEquiv psi).symm).toMonoidHom=characterStabilizer chi := by
  rw [←MonoidHom.range_comp]
  change (CyclicLiftSourceTransportR14.action psi).range=characterStabilizer chi
  have hc := G2OriginalSelectedAmbientR31.selected_action_image phi period recognition chi
  rw [←MonoidHom.range_comp] at hc
  exact (action_range_eq psi (phi^selectedPower phi chi) hsub).trans hc

def realization (H : Subgroup (Ambient psi))
    (P : CyclotomicMatchedPairData (normal psi) H
      (originalCharacter psi chi).realization (conjugationImage (normal psi))) :
    CyclotomicMatchedPairRealization S chi.realization (characterStabilizer chi) :=
  P.realizationOfUpperTrace chi.realization (characterStabilizer chi) (normalEquiv psi).symm
    (by
      intro n
      simpa only [originalCharacter,Irr.realization_character,
        VirtualFiberProduct.pullbackIrr_apply] using P.upper_affords n)
    (action_image phi period recognition chi psi hsub)

@[simp] theorem realization_alpha (H : Subgroup (Ambient psi))
    (P : CyclotomicMatchedPairData (normal psi) H
      (originalCharacter psi chi).realization (conjugationImage (normal psi))) :
    (realization phi period recognition chi psi hsub H P).pair.alpha=P.alpha := rfl

#check generator_fixed
#check normal_invariant
#check centralizer_bot
#check action_image
#check realization
end Feit.TrialityOriginalCyclicActorR49
