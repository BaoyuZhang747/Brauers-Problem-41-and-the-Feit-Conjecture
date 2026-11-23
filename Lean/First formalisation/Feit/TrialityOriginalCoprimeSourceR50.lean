import Feit.TrialityNontoralOriginalOrdinaryMatchedR50
import Feit.SignedGaloisOperatorFieldR7

/-! Construct the coprime finite-Levi source on the SAME literal semidirect
model from primitive scheme/skew maps and universal ordinary/radical clauses.
The original selected actor and literal lower coordinates supply invariance;
the same original signed coefficient operator supplies field containment.
The full fibre action is constructed by the retained scheme API. Its normal
restriction is compared to a distinct varying-radical variety only through
the normal-only series clause. Actual original geometric/source attachment
remains explicit; no source, extension, field or normal-DL outcome is assumed. -/
noncomputable section
set_option Elab.async false
namespace Feit.TrialityOriginalCoprimeSourceR50
open CharacterExtensions VirtualFiberProduct CyclicAutomorphismAmbient
open TrialityOriginalFullRealizationR48 TrialityCoprimeOriginalComplementR45
open TrialityCoprimeOriginalLowerR47 TrialityCoprimeOriginalTransportR45
open ClassicalCompactSupportInterfaceR8 TrialityOriginalPrimarySchemeSourceR50

variable {S L : Type} [Group S] [Fintype S] [Group L] [Finite L]
  (psi : MulAut S) (H : Subgroup (Ambient psi))
  (E : Subgroup (Ambient psi ⧸ normal psi))
  (u : actualUpper (normal psi) E) (huH : (u : Ambient psi) ∈ H)
  (eLower : (normal psi).subgroupOf H ≃* L)

local notation "N" => normal psi
local notation "a" => action N E u
local notation "b" => lowerAction N H E u huH
local notation "hab" => lowerAction_val N H E u huH
local notation "M" => actualTorus N H E
local notation "Raw" => (actualNormal N E) ⋊[a] (complement N E u)
local notation "RN" => EvenDOriginalAmbientFibreR44.normal a
local notation "RH" => EvenDOriginalAmbientFibreR44.lower a M b hab

local instance rawFinite : Finite Raw :=
  Finite.of_equiv ((actualNormal N E) × complement N E u) SemidirectProduct.equivProd.symm

def originalLabel (beta : Irr ((RN).subgroupOf RH)) : Irr L :=
  pullbackIrr eLower.symm
    (pullbackIrr (torusOriginal N H E).symm
      (pullbackIrr (EvenDOriginalAmbientFibreR44.lowerNormalEquiv a M b hab) beta))

def coprimeSeries (series : Set (Irr L)) : Set (Irr ((RN).subgroupOf RH)) :=
  {beta | originalLabel psi H E u huH eLower beta ∈ series}

def originalPoint (n : RN) : S :=
  TrialityOriginalPrimaryOrdinaryR50.originalPoint psi E
    ((EvenDOriginalAmbientFibreR44.normalEquiv a).symm n)

def ordinary
    (R : (L → cyclotomicClosure) →ₗ[cyclotomicClosure] (S → cyclotomicClosure))
    (beta : Irr ((RN).subgroupOf RH)) : RN → ℂ :=
  fun n => (R (originalLabel psi H E u huH eLower beta).closureValue
    (originalPoint psi E u n) : ℂ)

theorem original_selected_label (theta : Irr L) :
    originalLabel psi H E u huH eLower
      (EvenDOriginalVirtualMatchedR44.lowerCharacter a M b hab
        (pullbackIrr (torusOriginal N H E) (pullbackIrr eLower theta)))=theta := by
  apply Irr.ext
  intro l
  simp only [originalLabel,EvenDOriginalVirtualMatchedR44.lowerCharacter,
    pullbackIrr_apply,MulEquiv.symm_apply_apply,MulEquiv.apply_symm_apply]

theorem original_selected_series (series : Set (Irr L))
    (theta : Irr L) (htheta : theta ∈ series) :
    EvenDOriginalVirtualMatchedR44.lowerCharacter a M b hab
      (pullbackIrr (torusOriginal N H E) (pullbackIrr eLower theta)) ∈
        coprimeSeries psi H E u huH eLower series := by
  change originalLabel psi H E u huH eLower _ ∈ series
  rw [original_selected_label]
  exact htheta

theorem original_upper_value (chi : Irr S) (n : RN) :
    EvenDOriginalVirtualMatchedR44.upper a
      (normalCharacter N (originalCharacter psi chi) (actualUpper N E)
        (le_quotientPreimage N E)) n = chi (originalPoint psi E u n) := by
  simp only [EvenDOriginalVirtualMatchedR44.upper,pullbackIrr_apply,originalPoint]
  exact TrialityOriginalPrimaryOrdinaryR50.original_upper_value psi E chi _

theorem original_selected_ordinary
    (R : (L → cyclotomicClosure) →ₗ[cyclotomicClosure] (S → cyclotomicClosure))
    (chi : Irr S) (theta : Irr L) (sign : ℕ)
    (heq : ∀ n, chi n=((-1 : cyclotomicClosure)^sign*R theta.closureValue n : ℂ)) :
    ordinary psi H E u huH eLower R
      (EvenDOriginalVirtualMatchedR44.lowerCharacter a M b hab
        (pullbackIrr (torusOriginal N H E) (pullbackIrr eLower theta)))=
      fun n => (-1 : ℂ)^sign * EvenDOriginalVirtualMatchedR44.upper a
        (normalCharacter N (originalCharacter psi chi) (actualUpper N E)
          (le_quotientPreimage N E)) n := by
  funext n
  simp only [ordinary,original_selected_label,original_upper_value]
  have hn : chi (originalPoint psi E u n)=
      (-1 : ℂ)^sign*(R theta.closureValue (originalPoint psi E u n) : ℂ) := by
    simpa using heq (originalPoint psi E u n)
  have hs : (-1 : ℂ)^sign * (-1 : ℂ)^sign=1 := by
    rw [← mul_pow]
    simp
  rw [hn,← mul_assoc,hs,one_mul]

theorem original_lower_invariant
    (theta : Irr L)
    (hinvTheta : ∀ (h : H) (t : (normal psi).subgroupOf H),
      pullbackIrr eLower theta (conjugationAction ((normal psi).subgroupOf H) h t)=
        pullbackIrr eLower theta t)
    (z : complement N E u) (t : M) :
    pullbackIrr (torusOriginal N H E) (pullbackIrr eLower theta) (b z t)=
      pullbackIrr (torusOriginal N H E) (pullbackIrr eLower theta) t := by
  let h : H := ⟨(z.val : Ambient psi),complement_le_lower N H E u huH z.property⟩
  have hcoord : torusOriginal N H E (b z t)=
      conjugationAction ((N).subgroupOf H) h (torusOriginal N H E t) := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  simp only [pullbackIrr_apply]
  rw [hcoord]
  simpa only [pullbackIrr_apply] using hinvTheta h (torusOriginal N H E t)

def originalSource
    {k : Type} [Field k] [IsAlgClosed k] {p : ℕ} [CharP k p]
    (phi : MulAut S) (chi : Irr S) (hpsi : psi=phi ^ selectedPower phi chi)
    (theta : Irr L) (series : Set (Irr L)) (htheta : theta ∈ series)
    (R : (L → cyclotomicClosure) →ₗ[cyclotomicClosure] (S → cyclotomicClosure))
    (sign : ℕ)
    (heq : ∀ n, chi n=((-1 : cyclotomicClosure)^sign*R theta.closureValue n : ℂ))
    (hGalois : ∀ (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (n : S),
      R (fun l => sigma (theta.closureValue l)) n=sigma (R theta.closureValue n))
    (hinvTheta : ∀ (h : H) (t : (normal psi).subgroupOf H),
      pullbackIrr eLower theta (conjugationAction ((normal psi).subgroupOf H) h t)=
        pullbackIrr eLower theta t)
    (Gm : SchemeData k RN RH)
    (C : PublishedCompactSupport k p) (ell : CoefficientPrime p)
    (hp : p.Prime) (hInt : IntegerTraceInput C)
    (skew : TrialityOriginalSkewSourceR50.SkewData k RN ((RN).subgroupOf RH))
    (hSupport : SupportInput C) (hIso : IsomorphismTransportInput C)
    (hOrdinary : ∀ beta ∈ coprimeSeries psi H E u huH eLower series,
      FiniteBimoduleContractionR8.contract
        (eulerTrace C (TrialityOriginalSkewSourceR50.comparisonData skew).target ell
          (TrialityOriginalSkewSourceR50.comparisonData skew).targetAction)
        (beta : _ → ℂ)=ordinary psi H E u huH eLower R beta)
    (hRadical : ∀ beta ∈ coprimeSeries psi H E u huH eLower series, ∃ shift : ℕ,
      FiniteBimoduleContractionR8.contract
        (eulerTrace C (geometry RN RH Gm) ell
          (TrialityOriginalNormalDLR50.originalTranslation RN RH Gm))
        (beta : _ → ℂ)=fun n => (-1 : ℂ)^shift * FiniteBimoduleContractionR8.contract
          (eulerTrace C (TrialityOriginalSkewSourceR50.comparisonData skew).source ell
            (TrialityOriginalSkewSourceR50.comparisonData skew).sourceAction)
          (beta : _ → ℂ) n)
    (hBrauer : ∀ (J : Type) [Group J] [Finite J], BrauerRealisationInput J) :
    TrialityFiniteLeviOriginalLocalR48.Source
      («N» := N) (H := H) (E := E) (u := u) (huH := huH)
      (k := k) (p := p) (chi := originalCharacter psi chi)
      (theta := pullbackIrr eLower theta) := by
  let chi0 := normalCharacter N (originalCharacter psi chi) (actualUpper N E)
    (le_quotientPreimage N E)
  let theta0 := pullbackIrr (torusOriginal N H E) (pullbackIrr eLower theta)
  let chiR := EvenDOriginalVirtualMatchedR44.upper a chi0
  let thetaR := EvenDOriginalVirtualMatchedR44.lowerCharacter a M b hab theta0
  have hNormalDL := TrialityOriginalNormalDLR50.original_signed_normal_DL
    RN RH Gm C ell (TrialityOriginalSkewSourceR50.comparisonData skew)
    hp hSupport hIso (coprimeSeries psi H E u huH eLower series)
    (ordinary psi H E u huH eLower R) hOrdinary hRadical chiR thetaR
    (original_selected_series psi H E u huH eLower series theta htheta) sign
    (original_selected_ordinary psi H E u huH eLower R chi theta sign heq)
  let totalSign := Classical.choose hNormalDL
  have hDL := Classical.choose_spec hNormalDL
  refine {
    cohomology := C
    variety := geometry RN RH Gm
    prime := ell
    action := fibreAction RN RH Gm
    sign := totalSign
    char_prime := hp
    integerTrace := hInt
    upperInvariant := ?_
    lowerInvariant := original_lower_invariant psi H E u huH eLower theta hinvTheta
    fields := ?_
    normalDL := ?_
    brauer := hBrauer }
  · intro z n
    exact TrialityNontoralOriginalInvariantMatchedR50.original_upper_primary_invariant
      phi chi psi hpsi E z.val n
  · simpa only [originalCharacter,VirtualCentralizer.pullbackIrr_field] using
      SignedGaloisOperatorFieldR7.field_le R chi theta sign heq hGalois
  · have hn : (fun x => eulerTrace C (geometry RN RH Gm) ell (fibreAction RN RH Gm)
          (VirtualDiagonalCentralizer.normalProductInclusion RN RH x))=
        eulerTrace C (geometry RN RH Gm) ell (normalAction RN RH Gm) := by
      funext x
      exact original_normal_trace RN RH Gm C ell x
    rw [hn]
    exact hDL

set_option pp.maxSteps 20000 in
#check Feit.TrialityOriginalCoprimeSourceR50.originalLabel
set_option pp.maxSteps 20000 in
#check Feit.TrialityOriginalCoprimeSourceR50.coprimeSeries
set_option pp.maxSteps 20000 in
#check Feit.TrialityOriginalCoprimeSourceR50.originalPoint
set_option pp.maxSteps 20000 in
#check Feit.TrialityOriginalCoprimeSourceR50.ordinary
set_option pp.maxSteps 20000 in
#check Feit.TrialityOriginalCoprimeSourceR50.original_selected_label
set_option pp.maxSteps 20000 in
#check Feit.TrialityOriginalCoprimeSourceR50.original_selected_series
set_option pp.maxSteps 20000 in
#check Feit.TrialityOriginalCoprimeSourceR50.original_upper_value
set_option pp.maxSteps 20000 in
#check Feit.TrialityOriginalCoprimeSourceR50.original_selected_ordinary
set_option pp.maxSteps 20000 in
#check Feit.TrialityOriginalCoprimeSourceR50.original_lower_invariant
set_option pp.maxSteps 20000 in
#check Feit.TrialityOriginalCoprimeSourceR50.originalSource
end Feit.TrialityOriginalCoprimeSourceR50
