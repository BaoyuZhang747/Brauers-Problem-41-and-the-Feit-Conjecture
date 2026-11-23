import Feit.NormalBaseMatchedIntermediateGeometry
import Feit.NormalBaseIntermediateInduction

/-!
# Normal-base induction for every exact image of the fixed correspondence

For each intermediate J containing NC, the prescribed character and its
exact image under the original matched-pair bijection have actual irreducible
inductions. Both lie above the one original eta = Ind_C^Z nu. The induced
field, exact original index, and full centralizer restriction are derived.
The published Brauer realization input is explicit; no lower constituent,
coefficient parameter, return, or induced irreducibility is a premise.
-/

noncomputable section
namespace Feit.NormalBaseMatchedIntermediate

open Feit.NormalBaseIntermediate Feit.NormalInductionCriterion
open Feit.MatchedIntermediateInducingCharacters

variable {G Ω : Type} [Group G] [Fintype G] [Group Ω] [Finite Ω]
  (V Z : Subgroup G) [V.Normal] [Z.Normal]
  {N H : Subgroup Ω} [N.Normal] {theta : OrdinaryIrreducibleCharacter N}
  {A : Subgroup (MulAut N)} {N' : Subgroup V} [N'.Normal]
  (P : CyclotomicMatchedPairData N H theta A) (e : N' ≃* N) (c : V →* A)
  (hc : MatchedPullbackData.ConjugationCompatible e c) (J : Subgroup V)
  (hNJ : N' ≤ J) (hCJ : V ⊓ Z ≤ J.map V.subtype)
  (hZ : Z ≤ Subgroup.centralizer (N'.map V.subtype : Set G))

local notation "U" => MatchedPullbackData.lowerSubgroup P c
local notation "L" => (J ⊓ U : Subgroup V)
local notation "Jₐ" => Subgroup.map V.subtype J
local notation "Lₐ" => Subgroup.map V.subtype (J ⊓ MatchedPullbackData.lowerSubgroup P c)
local notation "Nₐ" => N'.map V.subtype
local notation "AJ" => (Jₐ ⊔ Z : Subgroup G)
local notation "DJ" => (Lₐ ⊔ Z : Subgroup G)
local notation "hD" => centralizer_le_lower_image V P e c hc J

/-- The full source-shaped normal-base conclusion at arbitrary J, for the
exact character-bijection image selected by the same original matched pair.
All subgroup and character conclusions are constructed from source data. -/
theorem exists_induced_pair
    (hBrauer : BrauerRealisationInput J)
    (χ : MatchedIntermediateClifford.UpperCharacters (theta := theta) e J hNJ)
    (ν : OrdinaryIrreducibleCharacter (V ⊓ Z : Subgroup G))
    (hcentral : ∀ x : (V ⊓ Z : Subgroup G),
      Subgroup.inclusion inf_le_left x ∈ Subgroup.center V)
    (hAbove : ∃ f : Representation.IntertwiningMap ν.representation
      ((ambientCharacter V J χ.val.realization).representation.comp (Subgroup.inclusion hCJ)), f ≠ 0)
    (hinertia : ∀ x : G,
      (∀ k : (V ⊓ Z : Subgroup G),
        ν.character (normalConjugation (V ⊓ Z) x k) = ν.character k) → x ∈ V) :
    DJ ≤ AJ ∧
    (DJ).relIndex AJ = (N ⊓ H).relIndex N ∧ 1 < (DJ).relIndex AJ ∧
    commonCentralizer Z Jₐ Nₐ ≤ DJ ∧
    ∃ Ξ : OrdinaryIrreducibleCharacter AJ, ∃ Ψ : OrdinaryIrreducibleCharacter DJ,
      Ξ.character = inducedCharacterFunction ((Jₐ).subgroupOf AJ)
        (upperProductCharacter V Z J χ.val.realization).character ∧
      Ψ.character = inducedCharacterFunction ((Lₐ).subgroupOf DJ)
        (lowerProductCharacter V Z P c J
          (MatchedIntermediateClifford.characterEquiv P e c hc J hNJ χ).val.realization).character ∧
      Irr.LiesAbove (supplementEmbedding Z Jₐ)
        (Irr.ofOrdinary (MackeyConsequences.intersectionInduced V Z ν hinertia)) (Irr.ofOrdinary Ξ) ∧
      Irr.LiesAbove (supplementEmbedding Z Lₐ)
        (Irr.ofOrdinary (MackeyConsequences.intersectionInduced V Z ν hinertia)) (Irr.ofOrdinary Ψ) ∧
      Ψ.field = P.alpha.field ⊔ Ξ.field ∧
      ∀ t : commonCentralizer Z Jₐ Nₐ,
        Ξ.character (centralizerUpper Z Jₐ Nₐ t) / (Ξ.degree : ℂ) =
          Ψ.character (centralizerLower Z Jₐ Lₐ Nₐ hZ hD t) / (Ψ.degree : ℂ) := by
  let ξ := χ.val.realization
  let β := (MatchedIntermediateClifford.characterEquiv P e c hc J hNJ χ).val.realization
  let ξₐ := ambientCharacter V J ξ
  let βₐ := ambientCharacter V L β
  have hJV : Jₐ ≤ V := MatchedIntermediateConjugationFamily.image_le V J
  have hLJ : Lₐ ≤ Jₐ := Subgroup.map_mono inf_le_left
  have hCL : V ⊓ Z ≤ Lₐ := central_le_lower_image V Z P e c hc J hCJ hZ
  have hn : ∀ u : L, (u : V) ∈ Subgroup.centralizer (N' : Set V) →
      ξ.character ⟨(u : V), u.property.1⟩ / ξ.character 1 = β.character u / β.character 1 := by
    simpa only [ξ, β, Irr.realization_character] using
      (MatchedIntermediateCompositum.characterEquiv_properties P e c hc J hNJ hBrauer χ).2
  have hnA := normalized_ambient V P e c hc J ξ β hn
  have hAboveβ : ∃ f : Representation.IntertwiningMap ν.representation
      (βₐ.representation.comp (Subgroup.inclusion hCL)), f ≠ 0 := by
    apply lower_above V Z Jₐ hJV hCJ Lₐ hCL ξₐ βₐ ν hcentral hAbove
    intro x
    exact hnA ⟨(x : G), hCJ x.property, hZ x.property.2⟩
  let Ξ := inducedFromOriginal V Z Jₐ hJV hCJ ξₐ ν hcentral hAbove hinertia
  let Ψ := inducedFromOriginal V Z Lₐ (hLJ.trans hJV) hCL βₐ ν hcentral hAboveβ hinertia
  have hΞ : Ξ.character = inducedCharacterFunction ((Jₐ).subgroupOf AJ)
      (upperProductCharacter V Z J ξ).character :=
    inducedFromOriginal_character V Z Jₐ hJV hCJ ξₐ ν hcentral hAbove hinertia
  have hΨ : Ψ.character = inducedCharacterFunction ((Lₐ).subgroupOf DJ)
      (lowerProductCharacter V Z P c J β).character :=
    inducedFromOriginal_character V Z Lₐ (hLJ.trans hJV) hCL βₐ ν hcentral hAboveβ hinertia
  refine ⟨sup_le_sup_right hLJ Z, product_index V Z P e c hc J hCJ hZ hNJ,
    product_index_gt_one V Z P e c hc J hCJ hZ hNJ,
    commonCentralizer_le_lower Z Jₐ Lₐ Nₐ hZ hD, Ξ, Ψ, hΞ, hΨ, ?_, ?_, ?_, ?_⟩
  · exact inducedFromOriginal_liesAbove V Z Jₐ hJV hCJ ξₐ ν hcentral hAbove hinertia
  · exact inducedFromOriginal_liesAbove V Z Lₐ (hLJ.trans hJV) hCL βₐ ν hcentral hAboveβ hinertia
  · exact MatchedIntermediateInducedField.induced_field_compositum
      V Z P e c hc J hNJ hCJ hZ hBrauer χ Ξ Ψ hΞ hΨ
  · exact normalized_induced V Z Jₐ Lₐ Nₐ hJV hCJ hLJ hCL hZ hD ξₐ βₐ hnA Ξ Ψ hΞ hΨ

end Feit.NormalBaseMatchedIntermediate
