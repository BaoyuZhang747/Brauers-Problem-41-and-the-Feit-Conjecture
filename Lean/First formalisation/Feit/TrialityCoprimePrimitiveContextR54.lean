import Feit.TrialityOriginalCoprimeOpaqueSourceR51

/-! Exact primitive antecedents for the retained coprime finite-Levi constructor.
This internal Context constructs Dm for original toral/A2 callers; it does not
accept Dm, a matched pair or a source condition as an input. Ordinary signed
series and exact normal-only geometric comparison still require original
instantiation. No background proof or existing constructor is reproduced. -/
noncomputable section
set_option Elab.async false
namespace Feit.TrialityCoprimePrimitiveContextR54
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

variable {k : Type} [Field k] [IsAlgClosed k] {p : ℕ} [CharP k p]

/-- Raw normal-only geometry, elaborated before choosing the actual semidirect model. -/
structure PrimitiveGeometry {A0 : Type} [Group A0] [Finite A0]
    (N0 H0 : Subgroup A0) [N0.Normal]
    (series : Set (Irr (N0.subgroupOf H0)))
    (ordinary : Irr (N0.subgroupOf H0) → N0 → ℂ) where
  Gm : SchemeData k N0 H0
  C : PublishedCompactSupport k p
  ell : CoefficientPrime p
  hp : p.Prime
  hInt : IntegerTraceInput C
  skew : TrialityOriginalSkewSourceR50.SkewData k N0 ((N0).subgroupOf H0)
  hSupport : SupportInput C
  hIso : IsomorphismTransportInput C
  hOrdinary : ∀ beta ∈ series,
      FiniteBimoduleContractionR8.contract
        (eulerTrace C (TrialityOriginalSkewSourceR50.comparisonData skew).target ell
          (TrialityOriginalSkewSourceR50.comparisonData skew).targetAction)
        (beta : _ → ℂ)=ordinary beta
  hRadical : ∀ beta ∈ series, ∃ shift : ℕ,
      FiniteBimoduleContractionR8.contract
        (eulerTrace C (geometry N0 H0 Gm) ell
          (TrialityOriginalNormalDLR50.originalTranslation N0 H0 Gm))
        (beta : _ → ℂ)=fun n => (-1 : ℂ)^shift * FiniteBimoduleContractionR8.contract
          (eulerTrace C (TrialityOriginalSkewSourceR50.comparisonData skew).source ell
            (TrialityOriginalSkewSourceR50.comparisonData skew).sourceAction)
          (beta : _ → ℂ) n

structure Context
    (phi : MulAut S)
    (chi : Irr S)
    (hpsi : psi=phi ^ selectedPower phi chi)
    (theta : Irr L) where
  series : Set (Irr L)
  htheta : theta ∈ series
  R : (L → cyclotomicClosure) →ₗ[cyclotomicClosure] (S → cyclotomicClosure)
  sign : ℕ
  heq : ∀ n, chi n=((-1 : cyclotomicClosure)^sign*R theta.closureValue n : ℂ)
  hGalois : ∀ (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (n : S),
      R (fun l => sigma (theta.closureValue l)) n=sigma (R theta.closureValue n)
  hinvTheta : ∀ (h : H) (t : (normal psi).subgroupOf H),
      pullbackIrr eLower theta (conjugationAction ((normal psi).subgroupOf H) h t)=
        pullbackIrr eLower theta t
  geometric : PrimitiveGeometry (k := k) (p := p) RN RH
    (coprimeSeries psi H E u huH eLower series)
    (ordinary psi H E u huH eLower R)
  hBrauer : ∀ (J : Type) [Group J] [Finite J], BrauerRealisationInput J

/-- Use the checked opaque implementation on these exact original inputs. -/
def Context.source
    {phi : MulAut S}
    {chi : Irr S}
    {hpsi : psi=phi ^ selectedPower phi chi}
    {theta : Irr L}
    (D : Context psi H E u huH eLower (k := k) (p := p) phi chi hpsi theta) :
    TrialityFiniteLeviOriginalLocalR48.Source
      («N» := N) (H := H) (E := E) (u := u) (huH := huH)
      (k := k) (p := p) (chi := originalCharacter psi chi)
      (theta := pullbackIrr eLower theta) :=
  TrialityOriginalCoprimeOpaqueSourceR51.originalSource psi H E u huH eLower
    phi chi hpsi theta
    D.series D.htheta D.R D.sign D.heq D.hGalois D.hinvTheta D.geometric.Gm D.geometric.C D.geometric.ell D.geometric.hp D.geometric.hInt D.geometric.skew D.geometric.hSupport D.geometric.hIso D.geometric.hOrdinary D.geometric.hRadical D.hBrauer

end Feit.TrialityCoprimePrimitiveContextR54
