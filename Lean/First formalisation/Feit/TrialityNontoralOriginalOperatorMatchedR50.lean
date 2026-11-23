import Feit.TrialityNontoralOriginalSchemeMatchedR50
import Feit.TrialityOriginalNormalDLR50

/-! Original T3 full-stabilizer conclusion from the SAME primary scheme
maps and precise normal-only ordinary/radical operator inputs. The varying
product context is constructed by the retained skew comparison; the stable
radical variety is kept separate. A sign is derived internally before the
actual original SchemeMatched consumer is called. No signed hDL, primary
Source, local extension pair or matched conclusion is an input. Actual
same-series, geometric dictionaries and original case applicability remain
explicit; no full-primary equivariance is inferred from radical independence. -/
noncomputable section
set_option Elab.async false
namespace Feit.TrialityNontoralOriginalOperatorMatchedR50
open CharacterExtensions TrialityCoprimeOriginalComplementR45
open CyclicAutomorphismAmbient TrialityOriginalFullRealizationR48
attribute [local irreducible] TrialityOriginalFullRealizationR48.selectedPower
attribute [local irreducible] TrialityOriginalFullRealizationR48.originalCharacter

theorem original_nontoral_from_normal_operators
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
    (hchi3 : ∀ a n, (normalCharacter (CyclicAutomorphismAmbient.normal psi) (originalCharacter psi chi) (actualUpper (CyclicAutomorphismAmbient.normal psi) E3) (le_quotientPreimage (CyclicAutomorphismAmbient.normal psi) E3)) (conjugationAction (actualNormal (CyclicAutomorphismAmbient.normal psi) E3) a n) = (normalCharacter (CyclicAutomorphismAmbient.normal psi) (originalCharacter psi chi) (actualUpper (CyclicAutomorphismAmbient.normal psi) E3) (le_quotientPreimage (CyclicAutomorphismAmbient.normal psi) E3)) n)
    (htheta3 : ∀ h t, (VirtualFiberProduct.pullbackIrr (TrialityPrimaryFiniteLeviLocalR48.lowerNormalOriginal (CyclicAutomorphismAmbient.normal psi) H E3) theta)
      (conjugationAction (Subgroup.subgroupOf (actualNormal (CyclicAutomorphismAmbient.normal psi) E3) (actualLower (CyclicAutomorphismAmbient.normal psi) H E3)) h t) = (VirtualFiberProduct.pullbackIrr (TrialityPrimaryFiniteLeviLocalR48.lowerNormalOriginal (CyclicAutomorphismAmbient.normal psi) H E3) theta) t)
    (hfields : (originalCharacter psi chi).field ≤ theta.field)
    (D : CompactSupportEquivariantContextR9.Input k ((actualNormal (CyclicAutomorphismAmbient.normal psi) E3) × (Subgroup.subgroupOf (actualNormal (CyclicAutomorphismAmbient.normal psi) E3) (actualLower (CyclicAutomorphismAmbient.normal psi) H E3))))
    (hSupport : ClassicalCompactSupportInterfaceR8.SupportInput C)
    (hIso : ClassicalCompactSupportInterfaceR8.IsomorphismTransportInput C)
    (series : Set (Irr (Subgroup.subgroupOf (actualNormal (CyclicAutomorphismAmbient.normal psi) E3) (actualLower (CyclicAutomorphismAmbient.normal psi) H E3)))) (hthetaSeries : (VirtualFiberProduct.pullbackIrr (TrialityPrimaryFiniteLeviLocalR48.lowerNormalOriginal (CyclicAutomorphismAmbient.normal psi) H E3) theta) ∈ series)
    (ordinary : Irr (Subgroup.subgroupOf (actualNormal (CyclicAutomorphismAmbient.normal psi) E3) (actualLower (CyclicAutomorphismAmbient.normal psi) H E3)) → (actualNormal (CyclicAutomorphismAmbient.normal psi) E3) → ℂ)
    (hOrdinary : ∀ beta ∈ series, FiniteBimoduleContractionR8.contract
      (ClassicalCompactSupportInterfaceR8.eulerTrace C D.target ell D.targetAction)
      (beta : _ → ℂ)=ordinary beta)
    (hRadical : ∀ beta ∈ series, ∃ shift : ℕ, FiniteBimoduleContractionR8.contract
      (ClassicalCompactSupportInterfaceR8.eulerTrace C
        (TrialityOriginalPrimarySchemeSourceR50.geometry (actualNormal (CyclicAutomorphismAmbient.normal psi) E3) (actualLower (CyclicAutomorphismAmbient.normal psi) H E3) G3) ell
        (TrialityOriginalNormalDLR50.originalTranslation (actualNormal (CyclicAutomorphismAmbient.normal psi) E3) (actualLower (CyclicAutomorphismAmbient.normal psi) H E3) G3))
      (beta : _ → ℂ)=fun n => (-1 : ℂ)^shift * FiniteBimoduleContractionR8.contract
        (ClassicalCompactSupportInterfaceR8.eulerTrace C D.source ell D.sourceAction)
        (beta : _ → ℂ) n)
    (hselected : ordinary (VirtualFiberProduct.pullbackIrr (TrialityPrimaryFiniteLeviLocalR48.lowerNormalOriginal (CyclicAutomorphismAmbient.normal psi) H E3) theta)=fun n => (-1 : ℂ)^sign * (normalCharacter (CyclicAutomorphismAmbient.normal psi) (originalCharacter psi chi) (actualUpper (CyclicAutomorphismAmbient.normal psi) E3) (le_quotientPreimage (CyclicAutomorphismAmbient.normal psi) E3)) n)
    (hBrauer : ∀ (J : Type) [Group J] [Finite J], BrauerRealisationInput J)
    (hinvTheta : ∀ h t, theta (conjugationAction (Subgroup.subgroupOf (CyclicAutomorphismAmbient.normal psi) H) h t)=theta t)
    (hcomp : Em.IsComplement' E3) (hproper : (CyclicAutomorphismAmbient.normal psi) ⊓ H<(CyclicAutomorphismAmbient.normal psi)) :
    ∃ Q : CyclotomicMatchedPairRealization S chi.realization (characterStabilizer chi),
      Q.pair.alpha.field=theta.field := by
  obtain ⟨totalSign,hDL⟩ := TrialityOriginalNormalDLR50.original_signed_normal_DL
    (actualNormal (CyclicAutomorphismAmbient.normal psi) E3) (actualLower (CyclicAutomorphismAmbient.normal psi) H E3) G3 C ell D hp hSupport hIso series ordinary hOrdinary hRadical
    (normalCharacter (CyclicAutomorphismAmbient.normal psi) (originalCharacter psi chi) (actualUpper (CyclicAutomorphismAmbient.normal psi) E3) (le_quotientPreimage (CyclicAutomorphismAmbient.normal psi) E3)) (VirtualFiberProduct.pullbackIrr (TrialityPrimaryFiniteLeviLocalR48.lowerNormalOriginal (CyclicAutomorphismAmbient.normal psi) H E3) theta) hthetaSeries sign hselected
  exact TrialityNontoralOriginalSchemeMatchedR50.original_nontoral_from_scheme_maps
    phi f recognition chi psi hpsi H hcover theta Em E3 u huH m hperiod horder hgen
    Dm G3 C ell totalSign hp hInt hchi3 htheta3 hfields hDL hBrauer hinvTheta hcomp hproper

set_option pp.maxSteps 20000 in
#check original_nontoral_from_normal_operators
end Feit.TrialityNontoralOriginalOperatorMatchedR50
