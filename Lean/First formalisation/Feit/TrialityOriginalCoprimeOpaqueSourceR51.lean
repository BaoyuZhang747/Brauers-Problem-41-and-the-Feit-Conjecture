import Feit.TrialityOriginalCoprimeSourceR50

/-! The same proved primitive coprime source behind an opaque implementation
boundary, to avoid expanding the dependent constructor in each original caller.
No input, source clause, or mathematical conclusion is added or weakened. -/
noncomputable section
set_option Elab.async false
namespace Feit.TrialityOriginalCoprimeOpaqueSourceR51
open CharacterExtensions VirtualFiberProduct CyclicAutomorphismAmbient
open TrialityOriginalCoprimeSourceR50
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

opaque originalSource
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
      (theta := pullbackIrr eLower theta) :=
  TrialityOriginalCoprimeSourceR50.originalSource psi H E u huH eLower
    phi chi hpsi theta series htheta R sign heq hGalois hinvTheta Gm C ell hp hInt
    skew hSupport hIso hOrdinary hRadical hBrauer

-- The kernel checks the exact retained constructor once at this interface.
-- Calling proofs use an opaque value of the same source type.
run_cmd do
  let .opaqueInfo _ ← Lean.getConstInfo
    `Feit.TrialityOriginalCoprimeOpaqueSourceR51.originalSource
    | throwError "Missing opaque coprime source export"
  Lean.logInfo "FEIT_EXPORT_EXISTS originalSource"
end Feit.TrialityOriginalCoprimeOpaqueSourceR51
