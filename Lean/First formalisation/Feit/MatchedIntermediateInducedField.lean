import Feit.MatchedIntermediateInducingCharacters
import Feit.MatchedIntermediateConjugationFamily

/-!
# Induced field equality for every exact image of the fixed intermediate map

The prescribed character and its exact image receive a common coefficient
parameter from the actual Clifford correspondence. The tensor systems use
the original restricted matrices. Their realizations and both return
families are constructed. The theorem applies to actual induced ordinary
irreducibles supplied by the separate central-constituent/inertia construction.
-/

noncomputable section
namespace Feit.MatchedIntermediateInducedField

open Feit.ProjectiveCochains Feit.MatchedTensorCompositum
open Feit.MatchedIntermediateInducingCharacters

variable {G Ω : Type} [Group G] [Finite G] [Group Ω] [Finite Ω]
  (V Z : Subgroup G) [V.Normal] [Z.Normal]
  {N H : Subgroup Ω} [N.Normal] {theta : OrdinaryIrreducibleCharacter N}
  {A : Subgroup (MulAut N)} {N' : Subgroup V} [N'.Normal]
  (P : CyclotomicMatchedPairData N H theta A) (e : N' ≃* N) (c : V →* A)
  (hc : MatchedPullbackData.ConjugationCompatible e c) (J : Subgroup V) (hNJ : N' ≤ J)
  (hCJ : V ⊓ Z ≤ J.map V.subtype)
  (hZ : Z ≤ Subgroup.centralizer (N'.map V.subtype : Set G))

local notation "U" => MatchedPullbackData.lowerSubgroup P c
local notation "UJ" => (J ⊓ U : Subgroup V)
local notation "Jₐ" => Subgroup.map V.subtype J
local notation "UJₐ" => Subgroup.map V.subtype (J ⊓ MatchedPullbackData.lowerSubgroup P c)
local notation "AJ" => (Jₐ ⊔ Z : Subgroup G)
local notation "DJ" => (UJₐ ⊔ Z : Subgroup G)
local notation "Jᴬ" => Subgroup.subgroupOf Jₐ AJ
local notation "UJᴰ" => Subgroup.subgroupOf UJₐ DJ

section Coefficient

variable {κ : Type} [Fintype κ] [DecidableEq κ]
  (B : J ⧸ N'.subgroupOf J → (Matrix κ κ cyclotomicClosure)ˣ)
  (hB : HasMatrixFactor (fun q r => (MatchedIntermediateCharacters.factor P e c hc J q r)⁻¹)
    (fun q => (B q : Matrix κ κ cyclotomicClosure)))
  (hirr : MatchedIntermediateCharacters.ParameterIrreducible J B)
  (χ : OrdinaryIrreducibleCharacter J)
  (ψ : OrdinaryIrreducibleCharacter (J ⊓ MatchedPullbackData.lowerSubgroup P c : Subgroup V))
  (hχ : χ.character = (MatchedIntermediateCharacters.upperRepresentation P e c hc J B hB).character)
  (hψ : ψ.character = (MatchedIntermediateCharacters.lowerRepresentation P e c hc J B hB).character)

include e hc hNJ hCJ hZ B hB hirr hχ hψ in
/-- The field step for an actual coefficient parameter, retaining the original
restricted common lift throughout the two ambient product groups. -/
theorem induced_field_of_coefficient
    (Ξ : OrdinaryIrreducibleCharacter AJ) (Ψ : OrdinaryIrreducibleCharacter DJ)
    (hΞ : Ξ.character = inducedCharacterFunction Jᴬ (upperProductCharacter V Z J χ).character)
    (hΨ : Ψ.character = inducedCharacterFunction UJᴰ (lowerProductCharacter V Z P c J ψ).character) :
    Ψ.field = P.alpha.field ⊔ Ξ.field := by
  let : Jᴬ.Normal := MatchedIntermediateConjugationFamily.upper_normal V Z J hCJ
  let : UJᴰ.Normal := MatchedIntermediateConjugationFamily.lower_normal V Z P e c hc J hCJ hZ
  let := MatchedTensorNormal.upper_dimension_nonempty P
  let := MatchedTensorNormal.lower_dimension_nonempty P
  let := MatchedTensorCharacters.parameter_nonempty B hirr
  let C := inducingCharacters V Z P e c hc J hNJ B hB hirr χ ψ hχ hψ
  rw [← MatchedTensorSystems.lowerCharacter_field P e c hc]
  apply NormalBaseCompositum.induced_field_compositum
    (upperSystem V Z P e c hc J hNJ B hB hirr)
    (lowerSystem V Z P e c hc J hNJ B hB hirr) C
    (MatchedIntermediateConjugationFamily.conjugationFamily V Z P e c hc J hCJ hZ hNJ B hB hirr)
    (MatchedIntermediateCharacters.parameter_one P e c hc J B hB) ?_ Ξ Ψ hΞ hΨ
  intro σ hσ
  change FixesFieldInCyclotomicClosure (MatchedTensorSystems.lowerCharacter P e c hc).field σ at hσ
  rw [MatchedTensorSystems.lowerCharacter_field] at hσ
  exact ⟨coefficientReturn V Z P e c hc J hNJ B hB hirr σ hσ⟩

end Coefficient

include hCJ hZ in
/-- For the prescribed upper character and its exact image under the fixed
intermediate character bijection, the induced field identity follows without
an assumed coefficient presentation, realization, or return family. The
ordinary irreducibles and literal induction formulas are the interface to the
separately proved central-constituent/inertia induction construction. -/
theorem induced_field_compositum
    (hBrauer : BrauerRealisationInput J)
    (χ : MatchedIntermediateClifford.UpperCharacters (theta := theta) e J hNJ)
    (Ξ : OrdinaryIrreducibleCharacter AJ) (Ψ : OrdinaryIrreducibleCharacter DJ)
    (hΞ : Ξ.character = inducedCharacterFunction Jᴬ
      (upperProductCharacter V Z J χ.val.realization).character)
    (hΨ : Ψ.character = inducedCharacterFunction UJᴰ
      (lowerProductCharacter V Z P c J
        (MatchedIntermediateClifford.characterEquiv P e c hc J hNJ χ).val.realization).character) :
    Ψ.field = P.alpha.field ⊔ Ξ.field := by
  obtain ⟨b, B, hB, hirr, hχ, hψ⟩ :=
    MatchedIntermediateCompositum.exists_coefficient_parameter P e c hc J hNJ hBrauer χ
  exact induced_field_of_coefficient V Z P e c hc J hNJ hCJ hZ B hB hirr
    χ.val.realization (MatchedIntermediateClifford.characterEquiv P e c hc J hNJ χ).val.realization
    (χ.val.realization_character.trans hχ)
    ((MatchedIntermediateClifford.characterEquiv P e c hc J hNJ χ).val.realization_character.trans hψ)
    Ξ Ψ hΞ hΨ

end Feit.MatchedIntermediateInducedField
