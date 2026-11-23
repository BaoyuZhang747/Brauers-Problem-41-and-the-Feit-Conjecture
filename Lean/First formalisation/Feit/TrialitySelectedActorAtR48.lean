import Feit.TrialityOriginalFullRealizationR48

/-! A compact name for the SAME selected field generator keeps its computed
stabilizer out of source telescopes. The defining equality is explicit and
can be instantiated by rfl. Existing selected invariance/image/faithfulness
are reused, without another actor theorem or a replacement source group. -/
noncomputable section
set_option Elab.async false
namespace Feit.TrialitySelectedActorAtR48
open CyclicAutomorphismAmbient TrialityOriginalFullRealizationR48 VirtualFiberProduct

variable {S : Type} [Group S] [Fintype S]
  (phi : MulAut S) (f : ℕ) (recognition : G2OriginalIsolatedOddR29.FieldRecognition phi f)
  (chi : Irr S) (psi : MulAut S) (hpsi : psi=phi ^ selectedPower phi chi)

include hpsi in
theorem invariant (a : Ambient psi) (n : normal psi) :
    originalCharacter psi chi (conjugationAction (normal psi) a n)=originalCharacter psi chi n := by
  subst psi
  exact selected_invariant phi chi a n

include recognition hpsi in
theorem centralizer : Subgroup.centralizer (normal psi : Set (Ambient psi))=⊥ := by
  rw [hpsi]
  exact G2OriginalSelectedAmbientR31.centralizer_eq_bot phi f recognition (selectedPower phi chi)

include recognition hpsi in
theorem action_image : (conjugationImage (normal psi)).map
    (MulAut.congr (normalEquiv psi).symm).toMonoidHom=characterStabilizer chi := by
  rw [hpsi]
  exact G2OriginalSelectedAmbientR31.selected_action_image phi f recognition chi

def realization (H : Subgroup (Ambient psi))
    (P : CyclotomicMatchedPairData (normal psi) H (originalCharacter psi chi).realization
      (conjugationImage (normal psi))) :
    CyclotomicMatchedPairRealization S chi.realization (characterStabilizer chi) :=
  P.realizationOfUpperTrace chi.realization (characterStabilizer chi) (normalEquiv psi).symm
    (by
      intro n
      simpa only [originalCharacter,Irr.realization_character,pullbackIrr_apply] using P.upper_affords n)
    (action_image phi f recognition chi psi hpsi)

@[simp] theorem realization_alpha (H : Subgroup (Ambient psi))
    (P : CyclotomicMatchedPairData (normal psi) H (originalCharacter psi chi).realization
      (conjugationImage (normal psi))) :
    (realization phi f recognition chi psi hpsi H P).pair.alpha=P.alpha := rfl

#check invariant
#check centralizer
#check realization
end Feit.TrialitySelectedActorAtR48
