import Feit.TrialityNontoralOriginalSkewMatchedR50
import Feit.TrialitySelectedActorAtR48

/-! The same selected original actor supplies upper invariance on its actual
primary preimage. Literal lower coordinates transport the already original
theta invariance to that same primary preimage. The final raw-skew caller
therefore needs neither primary invariance outcome as a separate premise.
No new group, local pair, cohomology or geometric identification is supplied.
Original field, finite properness and precise source applications remain. -/
noncomputable section
set_option Elab.async false
namespace Feit.TrialityNontoralOriginalInvariantMatchedR50
open CharacterExtensions TrialityCoprimeOriginalComplementR45
open CyclicAutomorphismAmbient TrialityOriginalFullRealizationR48

theorem original_upper_primary_invariant
    {S : Type} [Group S] [Fintype S]
    (phi : MulAut S) (chi : Irr S) (psi : MulAut S)
    (hpsi : psi=phi ^ selectedPower phi chi)
    (E : Subgroup (Ambient psi ⧸ normal psi))
    (a : actualUpper (normal psi) E) (n : actualNormal (normal psi) E) :
    normalCharacter (normal psi) (originalCharacter psi chi)
        (actualUpper (normal psi) E) (le_quotientPreimage (normal psi) E)
        (conjugationAction (actualNormal (normal psi) E) a n) =
      normalCharacter (normal psi) (originalCharacter psi chi)
        (actualUpper (normal psi) E) (le_quotientPreimage (normal psi) E) n := by
  simp only [CharacterExtensions.normalCharacter_apply]
  exact TrialitySelectedActorAtR48.invariant phi chi psi hpsi (a : Ambient psi)
    (Subgroup.subgroupOfEquivOfLe (le_quotientPreimage (normal psi) E) n)

theorem original_lower_primary_invariant
    {A : Type} [Group A] [Finite A]
    (N H : Subgroup A) [N.Normal] (E : Subgroup (A ⧸ N))
    (theta : Irr (N.subgroupOf H))
    (hinvTheta : ∀ h t, theta (conjugationAction (N.subgroupOf H) h t)=theta t)
    (h : actualLower N H E)
    (t : (actualNormal N E).subgroupOf (actualLower N H E)) :
    VirtualFiberProduct.pullbackIrr (TrialityPrimaryFiniteLeviLocalR48.lowerNormalOriginal N H E) theta
        (conjugationAction ((actualNormal N E).subgroupOf (actualLower N H E)) h t) =
      VirtualFiberProduct.pullbackIrr (TrialityPrimaryFiniteLeviLocalR48.lowerNormalOriginal N H E) theta t := by
  simp only [VirtualFiberProduct.pullbackIrr_apply]
  exact hinvTheta ⟨(h.val : A),h.property⟩
    (TrialityPrimaryFiniteLeviLocalR48.lowerNormalOriginal N H E t)

attribute [local irreducible] TrialityOriginalFullRealizationR48.selectedPower
attribute [local irreducible] TrialityOriginalFullRealizationR48.originalCharacter

theorem original_nontoral_from_original_invariance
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
    (G3 : TrialityOriginalPrimarySchemeSourceR50.SchemeData k (actualNormal (CyclicAutomorphismAmbient.normal psi) E3) (actualLower (CyclicAutomorphismAmbient.normal psi) H E3))
    (C : ClassicalCompactSupportInterfaceR8.PublishedCompactSupport k p)
    (ell : ClassicalCompactSupportInterfaceR8.CoefficientPrime p)
    (sign : ℕ) (hp : p.Prime)
    (hInt : ClassicalCompactSupportInterfaceR8.IntegerTraceInput C)
    (hfields : (originalCharacter psi chi).field ≤ theta.field)
    (skew : TrialityOriginalSkewSourceR50.SkewData k (actualNormal (CyclicAutomorphismAmbient.normal psi) E3) (Subgroup.subgroupOf (actualNormal (CyclicAutomorphismAmbient.normal psi) E3) (actualLower (CyclicAutomorphismAmbient.normal psi) H E3)))
    (hSupport : ClassicalCompactSupportInterfaceR8.SupportInput C)
    (hIso : ClassicalCompactSupportInterfaceR8.IsomorphismTransportInput C)
    (series : Set (Irr (Subgroup.subgroupOf (actualNormal (CyclicAutomorphismAmbient.normal psi) E3) (actualLower (CyclicAutomorphismAmbient.normal psi) H E3)))) (hthetaSeries : (VirtualFiberProduct.pullbackIrr (TrialityPrimaryFiniteLeviLocalR48.lowerNormalOriginal (CyclicAutomorphismAmbient.normal psi) H E3) theta) ∈ series)
    (ordinary : Irr (Subgroup.subgroupOf (actualNormal (CyclicAutomorphismAmbient.normal psi) E3) (actualLower (CyclicAutomorphismAmbient.normal psi) H E3)) → (actualNormal (CyclicAutomorphismAmbient.normal psi) E3) → ℂ)
    (hOrdinary : ∀ beta ∈ series, FiniteBimoduleContractionR8.contract
      (ClassicalCompactSupportInterfaceR8.eulerTrace C (TrialityOriginalSkewSourceR50.comparisonData skew).target ell (TrialityOriginalSkewSourceR50.comparisonData skew).targetAction)
      (beta : _ → ℂ)=ordinary beta)
    (hRadical : ∀ beta ∈ series, ∃ shift : ℕ, FiniteBimoduleContractionR8.contract
      (ClassicalCompactSupportInterfaceR8.eulerTrace C
        (TrialityOriginalPrimarySchemeSourceR50.geometry (actualNormal (CyclicAutomorphismAmbient.normal psi) E3) (actualLower (CyclicAutomorphismAmbient.normal psi) H E3) G3) ell
        (TrialityOriginalNormalDLR50.originalTranslation (actualNormal (CyclicAutomorphismAmbient.normal psi) E3) (actualLower (CyclicAutomorphismAmbient.normal psi) H E3) G3))
      (beta : _ → ℂ)=fun n => (-1 : ℂ)^shift * FiniteBimoduleContractionR8.contract
        (ClassicalCompactSupportInterfaceR8.eulerTrace C (TrialityOriginalSkewSourceR50.comparisonData skew).source ell (TrialityOriginalSkewSourceR50.comparisonData skew).sourceAction)
        (beta : _ → ℂ) n)
    (hselected : ordinary (VirtualFiberProduct.pullbackIrr (TrialityPrimaryFiniteLeviLocalR48.lowerNormalOriginal (CyclicAutomorphismAmbient.normal psi) H E3) theta)=fun n => (-1 : ℂ)^sign * (normalCharacter (CyclicAutomorphismAmbient.normal psi) (originalCharacter psi chi) (actualUpper (CyclicAutomorphismAmbient.normal psi) E3) (le_quotientPreimage (CyclicAutomorphismAmbient.normal psi) E3)) n)
    (hBrauer : ∀ (J : Type) [Group J] [Finite J], BrauerRealisationInput J)
    (hinvTheta : ∀ h t, theta (conjugationAction (Subgroup.subgroupOf (CyclicAutomorphismAmbient.normal psi) H) h t)=theta t)
    (hcomp : Em.IsComplement' E3) (hproper : (CyclicAutomorphismAmbient.normal psi) ⊓ H<(CyclicAutomorphismAmbient.normal psi)) :
    ∃ Q : CyclotomicMatchedPairRealization S chi.realization (characterStabilizer chi),
      Q.pair.alpha.field=theta.field := by
  exact TrialityNontoralOriginalSkewMatchedR50.original_nontoral_from_skew_maps
    phi f recognition chi psi hpsi H hcover theta Em E3 u huH m hperiod horder hgen
    Dm G3 C ell sign hp hInt
    (original_upper_primary_invariant phi chi psi hpsi E3)
    (original_lower_primary_invariant (normal psi) H E3 theta hinvTheta)
    hfields skew hSupport hIso series hthetaSeries ordinary hOrdinary hRadical hselected
    hBrauer hinvTheta hcomp hproper

set_option pp.maxSteps 20000 in
#check original_upper_primary_invariant
set_option pp.maxSteps 20000 in
#check original_lower_primary_invariant
set_option pp.maxSteps 20000 in
#check original_nontoral_from_original_invariance
end Feit.TrialityNontoralOriginalInvariantMatchedR50
