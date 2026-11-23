import Feit.G2OriginalSelectedAmbientR31
import Feit.CyclotomicMatchedRealization
import Feit.VirtualFiberProductTransport

/-! Reuse original cyclic-field recognition to identify the actual matched
pair's full character stabilizer. No full action-image equality is an input.
Selected and full cyclic ambients are kept separate. These are internal
transport maps; source callers must construct their matched pairs. The
ambient, lower intersection, lower character and all matrices are unchanged. -/
noncomputable section
set_option Elab.async false
namespace Feit.TrialityOriginalFullRealizationR48
open CyclicAutomorphismAmbient VirtualFiberProduct

variable {S : Type} [Group S] [Fintype S]
  (phi : MulAut S) (f : ℕ) (recognition : G2OriginalIsolatedOddR29.FieldRecognition phi f)

def originalCharacter (psi : MulAut S) (chi : Irr S) : Irr (normal psi) :=
  pullbackIrr (normalEquiv psi).symm chi

def selectedPower (chi : Irr S) : ℕ :=
  orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi)

/-- The selected subgroup fixes the original character by construction. -/
theorem selected_invariant (chi : Irr S)
    (a : Ambient (phi ^ selectedPower phi chi))
    (n : normal (phi ^ selectedPower phi chi)) :
    originalCharacter (phi ^ selectedPower phi chi) chi
      (conjugationAction (normal (phi ^ selectedPower phi chi)) a n)=
        originalCharacter (phi ^ selectedPower phi chi) chi n := by
  have hfix : Irr.automorphism (phi ^ selectedPower phi chi) chi=chi :=
    (CyclicCharacterStabilizerR12.selected_data phi chi).2.2.2
  have h := CyclicAutomorphismAmbient.normalCharacter_invariant
    (phi ^ selectedPower phi chi) chi ((Irr.automorphism_eq_self_iff _ chi).mp hfix) a n
  simpa only [originalCharacter,pullbackIrr_apply,
    CyclicAutomorphismAmbient.normalCharacter_apply] using h

def selectedRealization (chi : Irr S)
    (H : Subgroup (Ambient (phi ^ selectedPower phi chi)))
    (P : CyclotomicMatchedPairData (normal (phi ^ selectedPower phi chi)) H
      (originalCharacter (phi ^ selectedPower phi chi) chi).realization
      (conjugationImage (normal (phi ^ selectedPower phi chi)))) :
    CyclotomicMatchedPairRealization S chi.realization (characterStabilizer chi) :=
  P.realizationOfUpperTrace chi.realization (characterStabilizer chi)
    (normalEquiv (phi ^ selectedPower phi chi)).symm
    (by
      intro n
      simpa only [originalCharacter,Irr.realization_character,pullbackIrr_apply] using
        P.upper_affords n)
    (G2OriginalSelectedAmbientR31.selected_action_image phi f recognition chi)

@[simp] theorem selectedRealization_alpha (chi : Irr S)
    (H : Subgroup (Ambient (phi ^ selectedPower phi chi)))
    (P : CyclotomicMatchedPairData (normal (phi ^ selectedPower phi chi)) H
      (originalCharacter (phi ^ selectedPower phi chi) chi).realization
      (conjugationImage (normal (phi ^ selectedPower phi chi)))) :
    (selectedRealization phi f recognition chi H P).pair.alpha=P.alpha := rfl

def fullRealization (chi : Irr S) (hinv : ∀ s, chi (phi s)=chi s)
    (H : Subgroup (Ambient phi))
    (P : CyclotomicMatchedPairData (normal phi) H (originalCharacter phi chi).realization
      (conjugationImage (normal phi))) :
    CyclotomicMatchedPairRealization S chi.realization (characterStabilizer chi) :=
  P.realizationOfUpperTrace chi.realization (characterStabilizer chi) (normalEquiv phi).symm
    (by
      intro n
      simpa only [originalCharacter,Irr.realization_character,pullbackIrr_apply] using
        P.upper_affords n)
    ((G2OriginalIsolatedOddR29.action_image phi f recognition).trans
      (G2OriginalIsolatedOddR29.stabilizer_eq_top phi f recognition chi hinv).symm)

@[simp] theorem fullRealization_alpha (chi : Irr S) (hinv : ∀ s, chi (phi s)=chi s)
    (H : Subgroup (Ambient phi))
    (P : CyclotomicMatchedPairData (normal phi) H (originalCharacter phi chi).realization
      (conjugationImage (normal phi))) :
    (fullRealization phi f recognition chi hinv H P).pair.alpha=P.alpha := rfl

/-- Original ambient invariance gives the original field-generator invariance. -/
theorem generator_invariant (chi : Irr S)
    (hinv : ∀ a n, originalCharacter phi chi (conjugationAction (normal phi) a n)=
      originalCharacter phi chi n) (s : S) : chi (phi s)=chi s := by
  have h := hinv (SemidirectProduct.inr (generatorAut phi)) (normalEquiv phi s)
  rw [conjugation_generator] at h
  simpa only [originalCharacter,pullbackIrr_apply,MulEquiv.symm_apply_apply] using h

#check selectedRealization
#check fullRealization
#check generator_invariant
end Feit.TrialityOriginalFullRealizationR48
