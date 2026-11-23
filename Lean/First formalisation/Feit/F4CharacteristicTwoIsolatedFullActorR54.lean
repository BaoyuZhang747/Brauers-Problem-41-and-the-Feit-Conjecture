import Feit.F4EqualOriginalConclusionR35
import Feit.F4UnequalOriginalConclusionR44
import Feit.TypeASourceTransportR43

/-! Same-character raw callers for the two characteristic-two isolated
label branches. Every raw parameter/comparison is copied from its retained
original endpoint. Neither a derived pair nor a supplied finish is an input.
Concrete geometry, canonical Jordan data, covers and exhaustive population
remain internal original application obligations. -/
noncomputable section
open scoped Classical BigOperators
set_option Elab.async false
namespace Feit.F4CharacteristicTwoIsolatedFullActorR54
namespace Equal
open EndomorphismFixedPeriodR11 CyclicAutomorphismAmbient
open ClassicalCompactSupportInterfaceR8 IsotypicStabilizerTraceR2
open CharacterExtensions F4EqualOriginalPeriodR34
open LangFixedTransporterR3 G2IsolatedRationalInversionR30

variable {X : Type} [Group X] (sigma : X →* X) (f : ℕ) (hf : 0 < f)
  [Fintype (fixed sigma (2 * f))]

local notation "hr" => Nat.mul_pos (by decide : 0 < (2 : ℕ)) hf
local notation "S" => fixed sigma (2 * f)
local notation "gamma" => automorphism sigma (2 * f) hr
local notation "A0" => Ambient gamma
local notation "N" => normal gamma
local notation "E0" => Subgroup.zpowers (generator gamma ^ threePart f)
local notation "E3" => Subgroup.zpowers (generator gamma ^ (2 * cofactor f))
local notation "B0" => quotientPreimage N E0
local notation "N0" => Subgroup.subgroupOf N B0
local notation "K3" => cyclotomicField 3
local notation "normalTrace" chi => CharacterExtensions.normalCharacter N
  (CyclicAutomorphismAmbient.normalCharacter gamma chi) B0 (le_quotientPreimage N E0)

attribute [local instance] F4EqualOriginalConclusionR35.torusFintype

theorem relation
    (A : G2OriginalPrincipalInterfacesR28.AutomorphismRecognition sigma f hr)
    {D : Type} [Group D] (q : ℕ) (hq : 2 ≤ q) (F : MulAut D)
    (s : fixedSubgroup F) (hs : orderOf s = 3) (phi : MulAut S)
    (degree : Fin 3 → ℕ)
    (hshape : degree = G2SplitJordanRationalityR31.splitDegree q ∨
      degree = G2IsolatedJordanAdapterR30.unitaryDegree q)
    (J : F4IsolatedJordanAdapterR34.JordanSource s phi 3
      (fun p : Fin 3 × Fin 3 => (degree p.1, degree p.2)))
    (w : D) (hw : w * (s : D) * w⁻¹ = (s : D)⁻¹)
    (hLang : Function.Surjective (lang (centralizerFrobenius F s)))
    (hswap : ∀ a b : Fin 3, ∀ g : S,
      J.character s (b, a) (gamma g) = J.character s (a, b) g)
    (label : Fin 3)
    {k : Type} [Field k] [IsAlgClosed k] [CharP k 2]
    (C : PublishedCompactSupport k 2) (Y Yvarying : Geometry k)
    (ell : CoefficientPrime 2) {H : Type} [Group H] [Finite H]
    (action : H →* CategoryTheory.Aut Y.obj)
    (T : Subgroup H) (eta : Irr T)
    (hetaDegree : eta.degree = 1) (hetaField : eta.field ≤ K3)
    (j : B0 →* stabilizer T eta)
    (varyingAction : (N0 × T) →* CategoryTheory.Aut Yvarying.obj)
    (R : VirtualCharacter N0)
    (hBorel : ∀ n : N0,
      (Nat.card T : ℂ)⁻¹ * ∑ t : T, eta t *
        eulerTrace C Y ell action (inclusion T eta (j (n : B0)) * t⁻¹) =
      (Nat.card T : ℂ)⁻¹ * ∑ t : T, eta t *
        eulerTrace C Yvarying ell varyingAction (n, t⁻¹))
    (hTaylor : ∀ n : N0,
      (Nat.card T : ℂ)⁻¹ * ∑ t : T, eta t⁻¹ *
        eulerTrace C Yvarying ell varyingAction (n, t) = VirtualCharacter.character R n)
    (hInt : IntegerTraceInput C)
    {W : Type} [Group W] (e : W ≃* Equiv.Perm (Fin 3))
    (weyl : W) (hweyl : orderOf weyl = 3) (c d : Fin 3 → ℤ)
    (hc : ∑ i, (c i) ^ 2 =
      (Nat.card (Subgroup.centralizer ({weyl ^ cofactor f} : Set W)) : ℤ))
    (hd : ∑ i, (d i) ^ 2 =
      (Nat.card (Subgroup.centralizer ({(weyl⁻¹) ^ cofactor f} : Set W)) : ℤ))
    (ec ed epsilon : ℤ) (hec : ec ^ 2 = 1) (hed : ed ^ 2 = 1)
    (hepsilon : epsilon ^ 2 = 1)
    (hc0 : c 0 = 1) (hc2 : c 2 = ec) (hd0 : d 0 = 1) (hd2 : d 2 = ed)
    (hcomparison : ∀ a b : Fin 3,
      R (normalTrace (J.character s (a, b))) = epsilon * (c a * d b))
    (z12 : fixed sigma 1) (hz12 : orderOf z12 = 12)
    (hBA : BrauerRealisationInput A0)
    (hBH : ∀ U : Subgroup A0, BrauerRealisationInput U)
    (hBN0 : BrauerRealisationInput N0)
    (hBQ0 : BrauerRealisationInput (B0 ⧸ N0)) :
    Nonempty (CyclotomicMatchedPairRealization S
      (J.character s (label, label)).realization
      (J.character s (label, label)).realization.automorphismStabilizer) := by
  obtain ⟨_, Z, _, _, ⟨P⟩⟩ := F4EqualOriginalConclusionR35.exists_original_equal_conclusions
    sigma f hf A q hq F s hs phi degree hshape J w hw hLang hswap label
    C Y Yvarying ell action T eta hetaDegree hetaField j varyingAction R
    hBorel hTaylor hInt e weyl hweyl c d hc hd ec ed epsilon hec hed hepsilon
    hc0 hc2 hd0 hd2 hcomparison z12 hz12 hBA hBH hBN0 hBQ0
  exact ⟨TypeASourceTransportR43.restrictAction P
    (J.character s (label, label)).realization.automorphismStabilizer le_top
    (fun x => (J.character s (label, label)).realization.inner_le_automorphismStabilizer
      ⟨x, rfl⟩)⟩

end Equal
namespace Unequal
open EndomorphismFixedPeriodR11 CyclicAutomorphismAmbient LangFixedTransporterR3
open G2IsolatedRationalInversionR30 G2IsolatedFieldParameterR30
open F4IsolatedOriginalSourceBindingR44

variable {X : Type} [Group X] (sigma : X →* X) (f : ℕ) (hr : 0 < 2 * f)
  [Fintype (fixed sigma (2 * f))] [Nontrivial (fixed sigma (2 * f))]
local notation "S" => fixed sigma (2 * f)
local notation "gamma" => automorphism sigma (2 * f) hr

theorem relation
    (A : G2OriginalPrincipalInterfacesR28.AutomorphismRecognition sigma f hr)
    {D : Type} [Group D] (psi delta : MulAut D)
    (hcomm : ∀ x, (psi ^ f) (delta x) = delta ((psi ^ f) x))
    (t : fixedSubgroup (psi ^ f)) (hq : 2 ≤ 2 ^ f) (degree : Fin 3 → ℕ)
    (hshape : degree = G2SplitJordanRationalityR31.splitDegree (2 ^ f) ∨
      degree = G2IsolatedJordanAdapterR30.unitaryDegree (2 ^ f))
    (J : F4IsolatedJordanAdapterR34.JordanSource t (gamma ^ 2) 3
      (fun j : Fin 3 × Fin 3 => (degree j.1,degree j.2)))
    (geometric : D) (hgeometric : geometric * (t : D) * geometric⁻¹ = delta (t : D))
    (hLang : Function.Surjective (lang (centralizerFrobenius (psi ^ f) t)))
    (gammaLabel : Equiv.Perm (Fin 3 × Fin 3))
    (hdegree : ∀ j, (degree (gammaLabel j).1,degree (gammaLabel j).2) =
      (degree j.2,degree j.1))
    (hcovariance : ∀ j x, J.character t j x =
      J.character (fieldParameter (psi ^ f) delta hcomm t) (gammaLabel j) ((gamma).symm x))
    (isolated : fixedSubgroup (psi ^ f) → Prop)
    (centralizerClass : fixedSubgroup (psi ^ f) → Option IsolatedClass)
    (series : fixedSubgroup (psi ^ f) → Set (Irr S))
    (hseries : ∀ v x, series (v * x * v⁻¹) = series x)
    (jordan : (Fin 3 × Fin 3) ≃ series t)
    (htrace : ∀ j x, (jordan j).val x = J.character t j x)
    (C : ParameterClassification 2 (fixedSubgroup (psi ^ f)) isolated centralizerClass)
    (B : OriginalSources (gamma ^ 2) 2 f psi isolated centralizerClass series)
    (ht : isolated t) (hne : t ≠ 1)
    (chi : Irr S) (hchi : chi ∈ series t)
    (hunequal : (jordan.symm ⟨chi,hchi⟩).1 ≠ (jordan.symm ⟨chi,hchi⟩).2)
    (hBrauer : ∀ (T : Type) [Group T] [Finite T], BrauerRealisationInput T) :
    Nonempty (CyclotomicMatchedPairRealization S chi.realization
      chi.realization.automorphismStabilizer) := by
  have hactor : characterStabilizer chi = chi.realization.automorphismStabilizer := by
    ext a
    change (∀ x, chi (a x) = chi x) ↔
      (∀ x, chi.realization.character (a x) = chi.realization.character x)
    rw [Irr.realization_character]
  rw [← hactor]
  exact (F4UnequalOriginalConclusionR44.original_unequal_conclusion
    sigma f hr A psi delta hcomm t hq degree hshape J geometric hgeometric hLang
    gammaLabel hdegree hcovariance isolated centralizerClass series hseries jordan
    htrace C B ht hne chi hchi hunequal hBrauer).2.2

end Unequal
end Feit.F4CharacteristicTwoIsolatedFullActorR54
