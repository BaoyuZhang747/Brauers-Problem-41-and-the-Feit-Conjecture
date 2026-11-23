import Feit.TrialityNontoralOriginalMatchedR48
import Feit.TrialitySelectedActorAtR48

/-! Original T3 conclusion on the actual selected cyclic ambient, with the
full original character stabilizer and source-built lower field. The
same compact-support sources construct the pair internally. Existing field
recognition derives faithfulness and the full actor image; no image equality
or upper invariance is assumed. Exact published geometry remains explicit.
The stronger coordinate display is retained separately as unfinished WORK;
it is not required by the manuscript proposition. -/
noncomputable section
set_option Elab.async false
namespace Feit.TrialityNontoralFullOriginalR48
open CharacterExtensions TrialityCoprimeOriginalComplementR45 CoprimeMultiplicitySourceGeometryR2
open CyclicAutomorphismAmbient TrialityOriginalFullRealizationR48
attribute [local irreducible] TrialityOriginalFullRealizationR48.selectedPower
attribute [local irreducible] TrialityOriginalFullRealizationR48.originalCharacter

theorem original_nontoral_full_stabilizer
    {S : Type} [Group S] [Fintype S]
  (phi : MulAut S) (f : ℕ) (recognition : G2OriginalIsolatedOddR29.FieldRecognition phi f)
  (chi : Irr S) (psi : MulAut S) (hpsi : psi=phi ^ selectedPower phi chi)
    (H : Subgroup (CyclicAutomorphismAmbient.Ambient psi)) (hcover : (CyclicAutomorphismAmbient.normal psi) ⊔ H=⊤)
  (theta : Irr (Subgroup.subgroupOf (CyclicAutomorphismAmbient.normal psi) H)) (Em E3 : Subgroup ((CyclicAutomorphismAmbient.Ambient psi) ⧸ (CyclicAutomorphismAmbient.normal psi)))
    {k : Type} [Field k] [IsAlgClosed k] {p : ℕ} [CharP k p]
    (u : actualUpper (CyclicAutomorphismAmbient.normal psi) Em) (huH : (u : (CyclicAutomorphismAmbient.Ambient psi))∈H)
    (m : ℕ) (hperiod : u^m=1) (horder : orderOf (preimageMap (CyclicAutomorphismAmbient.normal psi) Em u)=m)
    (hgen : Subgroup.zpowers (preimageMap (CyclicAutomorphismAmbient.normal psi) Em u)=⊤)
    (Dm : TrialityFiniteLeviOriginalLocalR48.Source
      («N» := (CyclicAutomorphismAmbient.normal psi)) (H := H) (E := Em) (u := u) (huH := huH)
      (k := k) (p := p) (chi := (originalCharacter psi chi)) (theta := theta))
    (D3 : TrialityPrimaryFiniteLeviLocalR48.Source (CyclicAutomorphismAmbient.normal psi) H E3 (originalCharacter psi chi) theta (k := k) (p := p))
    (hinvTheta : ∀ h t, theta (conjugationAction (Subgroup.subgroupOf (CyclicAutomorphismAmbient.normal psi) H) h t)=theta t)
    (hcomp : Em.IsComplement' E3) (hproper : (CyclicAutomorphismAmbient.normal psi) ⊓ H<(CyclicAutomorphismAmbient.normal psi)) :
    ∃ Q : CyclotomicMatchedPairRealization S chi.realization (characterStabilizer chi),
      Q.pair.alpha.field=theta.field := by
  obtain ⟨P,hP,hfield⟩ :=
    TrialityNontoralOriginalMatchedR48.original_nontoral_matched_from_compact_support
      (CyclicAutomorphismAmbient.normal psi) H hcover (originalCharacter psi chi) theta Em E3 u huH m hperiod horder hgen Dm D3
      (TrialitySelectedActorAtR48.invariant phi chi psi hpsi) hinvTheta hcomp hproper
      (TrialitySelectedActorAtR48.centralizer phi f recognition chi psi hpsi)
  let Q := TrialitySelectedActorAtR48.realization phi f recognition chi psi hpsi H P
  exact ⟨Q,hfield⟩

#check original_nontoral_full_stabilizer
end Feit.TrialityNontoralFullOriginalR48
