import Feit.TrialityOriginalCyclicDataR49

/-! Consume ONE already constructed R49 OriginalData packet and its exact
finite-Levi Source. This exposes only the final retained full-quotient and
full-actor composition, without repeating the original scheme/normalization
telescope. The original application must construct this same data and Source;
neither a matched pair nor a new original outcome premise is introduced.
This independent narrow stage has no asserted performance advantage. -/
noncomputable section
set_option Elab.async false
namespace Feit.TrialityOriginalPacketCoprimeR56
open CyclicAutomorphismAmbient TrialityCoprimeOriginalPairSeedR45
open TrialityOriginalFullRealizationR48 TrialityCoprimeOriginalComplementR45
open VirtualFiberProduct CharacterExtensions

/-- The same packet supplies the lower coordinate, corrected upper word and
finite quotient. Only its exact Source and finite properness are additionally
used by the retained original coprime/full-stabilizer composition. -/
theorem original_packet_full_stabilizer
    {S L : Type} [Group S] [Group L] [Fintype S] [Finite L]
    (phi : MulAut S) (period : ℕ)
    (recognition : G2OriginalIsolatedOddR29.FieldRecognition phi period)
    (chi : Irr S) (psi : MulAut S)
    (hsub : Subgroup.zpowers psi=Subgroup.zpowers (phi^selectedPower phi chi))
    (H : Subgroup (Ambient psi)) (theta : Irr L) (f : L →* S) (m : ℕ)
    (data : TrialityOriginalCyclicDataR49.OriginalData psi H theta f m)
    {k : Type} [Field k] [IsAlgClosed k] {p : ℕ} [CharP k p]
    (Dm : TrialityFiniteLeviOriginalLocalR48.Source
      (N := normal psi) (H := H) (E := (⊤ : Subgroup (Ambient psi ⧸ normal psi)))
      (u := data.upper) (huH := data.upper_mem)
      (k := k) (p := p) (chi := originalCharacter psi chi)
      (theta := pullbackIrr data.lower theta))
    (hproper : normal psi ⊓ H < normal psi) :
    ∃ Q : CyclotomicMatchedPairRealization S chi.realization (characterStabilizer chi),
      Q.pair.alpha.field=theta.field := by
  obtain ⟨P,hP,hfield⟩ :=
    TrialityCoprimeFullQuotientMatchedR49.original_coprime_full_quotient_matched
      (normal psi) H data.cover (originalCharacter psi chi) (pullbackIrr data.lower theta)
      data.upper data.upper_mem m data.upper_period data.quotient_order data.quotient_gen Dm
      (TrialityOriginalCyclicActorR49.normal_invariant phi chi psi hsub)
      data.lower_invariant hproper
      (TrialityOriginalCyclicActorR49.centralizer_bot phi period recognition chi psi hsub)
  let Q := TrialityOriginalCyclicActorR49.realization phi period recognition chi psi hsub H P
  exact ⟨Q,hfield.trans (VirtualCentralizer.pullbackIrr_field data.lower theta)⟩

end Feit.TrialityOriginalPacketCoprimeR56
