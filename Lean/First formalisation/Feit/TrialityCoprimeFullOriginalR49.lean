import Feit.TrialityCoprimeFullQuotientMatchedR49
import Feit.TrialitySelectedActorAtR48

/-! Original selected full-stabilizer conclusion from T2 alone when the
coprime factor is the whole selected quotient. The precise source is attached
at E=top; no three-primary pair or primary splitting is required. The same
source-built lower character and field are preserved. -/
noncomputable section
set_option Elab.async false
namespace Feit.TrialityCoprimeFullOriginalR49
open CharacterExtensions TrialityCoprimeOriginalComplementR45 CoprimeMultiplicitySourceGeometryR2
open CyclicAutomorphismAmbient TrialityOriginalFullRealizationR48
attribute [local irreducible] TrialityOriginalFullRealizationR48.selectedPower
attribute [local irreducible] TrialityOriginalFullRealizationR48.originalCharacter

theorem original_coprime_full_stabilizer
    {S : Type} [Group S] [Fintype S]
  (phi : MulAut S) (f : ℕ) (recognition : G2OriginalIsolatedOddR29.FieldRecognition phi f)
  (chi : Irr S) (psi : MulAut S) (hpsi : psi=phi ^ selectedPower phi chi)
    (H : Subgroup (CyclicAutomorphismAmbient.Ambient psi)) (hcover : (CyclicAutomorphismAmbient.normal psi) ⊔ H=⊤)
  (theta : Irr (Subgroup.subgroupOf (CyclicAutomorphismAmbient.normal psi) H))
    {k : Type} [Field k] [IsAlgClosed k] {p : ℕ} [CharP k p]
    (u : actualUpper (CyclicAutomorphismAmbient.normal psi) (⊤ : Subgroup ((CyclicAutomorphismAmbient.Ambient psi) ⧸ (CyclicAutomorphismAmbient.normal psi)))) (huH : (u : (CyclicAutomorphismAmbient.Ambient psi))∈H)
    (m : ℕ) (hperiod : u^m=1) (horder : orderOf (preimageMap (CyclicAutomorphismAmbient.normal psi) (⊤ : Subgroup ((CyclicAutomorphismAmbient.Ambient psi) ⧸ (CyclicAutomorphismAmbient.normal psi))) u)=m)
    (hgen : Subgroup.zpowers (preimageMap (CyclicAutomorphismAmbient.normal psi) (⊤ : Subgroup ((CyclicAutomorphismAmbient.Ambient psi) ⧸ (CyclicAutomorphismAmbient.normal psi))) u)=⊤)
    (Dm : TrialityFiniteLeviOriginalLocalR48.Source
      («N» := (CyclicAutomorphismAmbient.normal psi)) (H := H) (E := (⊤ : Subgroup ((CyclicAutomorphismAmbient.Ambient psi) ⧸ (CyclicAutomorphismAmbient.normal psi)))) (u := u) (huH := huH)
      (k := k) (p := p) (chi := (originalCharacter psi chi)) (theta := theta))
    (hinvTheta : ∀ h t, theta (conjugationAction (Subgroup.subgroupOf (CyclicAutomorphismAmbient.normal psi) H) h t)=theta t)
    (hproper : (CyclicAutomorphismAmbient.normal psi) ⊓ H<(CyclicAutomorphismAmbient.normal psi)) :
    ∃ Q : CyclotomicMatchedPairRealization S chi.realization (characterStabilizer chi),
      Q.pair.alpha.field=theta.field := by
  obtain ⟨P,hP,hfield⟩ :=
    TrialityCoprimeFullQuotientMatchedR49.original_coprime_full_quotient_matched
      (CyclicAutomorphismAmbient.normal psi) H hcover (originalCharacter psi chi) theta u huH m hperiod horder hgen Dm
      (TrialitySelectedActorAtR48.invariant phi chi psi hpsi) hinvTheta hproper
      (TrialitySelectedActorAtR48.centralizer phi f recognition chi psi hpsi)
  let Q := TrialitySelectedActorAtR48.realization phi f recognition chi psi hpsi H P
  exact ⟨Q,hfield⟩

#check original_coprime_full_stabilizer
end Feit.TrialityCoprimeFullOriginalR49
