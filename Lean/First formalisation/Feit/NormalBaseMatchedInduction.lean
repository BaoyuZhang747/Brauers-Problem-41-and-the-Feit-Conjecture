import Feit.MatchedInducingCharacters
import Feit.NormalBaseConstituent
import Feit.MatchedCompositum

/-!
# Actual induced fields for the prescribed matched character and its image

The coefficient parameter is obtained for the prescribed character from the
actual Clifford bijection. The same parameter supplies the realizations and
both kinds of returns. Centrality and the stated upper constituent/inertia
hypotheses construct both induced irreducibles; the lower constituent is
derived from normalized restrictions.
-/

noncomputable section
namespace Feit.NormalBaseMatchedInduction

open Feit.MatchedTensorSystems Feit.ProjectiveCochains Feit.MatchedTensorCompositum
open Feit.NormalBaseConjugation Feit.MatchedInducingCharacters
open Feit.NormalInductionCriterion Feit.MatchedCliffordBijection

variable {G Ω : Type} [Group G] [Fintype G] [Group Ω] [Finite Ω]
  (V Z : Subgroup G) [V.Normal] [Z.Normal]
  {N H : Subgroup Ω} [N.Normal] {theta : OrdinaryIrreducibleCharacter N}
  {A : Subgroup (MulAut N)} {N' : Subgroup V} [N'.Normal]
  (P : CyclotomicMatchedPairData N H theta A) (e : N' ≃* N) (c : V →* A)
  (hc : MatchedPullbackData.ConjugationCompatible e c)
  (hZ : Z ≤ Subgroup.centralizer (N'.map V.subtype : Set G)) (hA : V ⊔ Z = ⊤)

local notation "U" => MatchedPullbackData.lowerSubgroup P c
local notation "Uₐ" => Subgroup.map V.subtype (MatchedPullbackData.lowerSubgroup P c)
local notation "D" => (Uₐ ⊔ Z : Subgroup G)
local notation "Uᴰ" => Subgroup.subgroupOf Uₐ D
local notation "hD" => centralizer_inf_le_ambientLower V P e c hc

include e hc in
omit [Fintype G] [V.Normal] in
/-- Normalized restrictions expressed in the original ambient subgroup,
with the lower character transported through its literal image. -/
theorem normalized_ambient
    (ξ : OrdinaryIrreducibleCharacter V) (β : OrdinaryIrreducibleCharacter U)
    (hnormalized : ∀ u : U, (u : V) ∈ Subgroup.centralizer (N' : Set V) →
      ξ.character (u : V) / ξ.character 1 = β.character u / β.character 1) :
    ∀ d : (V ⊓ Subgroup.centralizer (N'.map V.subtype : Set G) : Subgroup G),
      ξ.character ⟨(d : G), d.property.1⟩ / (ξ.degree : ℂ) =
        (ambientLowerCharacter V P c β).character ⟨(d : G), hD d.property⟩ /
          ((ambientLowerCharacter V P c β).degree : ℂ) := by
  intro d
  let E := (U).equivMapOfInjective V.subtype Subtype.val_injective
  let u : U := E.symm ⟨(d : G), hD d.property⟩
  have hu : ((u : V) : G) = (d : G) :=
    congrArg (fun x : Uₐ => (x : G)) (E.apply_symm_apply ⟨(d : G), hD d.property⟩)
  have huV : (u : V) = ⟨(d : G), d.property.1⟩ := Subtype.ext hu
  have huN : (u : V) ∈ Subgroup.centralizer (N' : Set V) := by
    apply Subgroup.mem_centralizer_iff.mpr
    intro n hn
    apply Subtype.ext
    change (n : G) * ((u : V) : G) = ((u : V) : G) * (n : G)
    rw [hu]
    exact Subgroup.mem_centralizer_iff.mp d.property.2 _ ⟨n, hn, rfl⟩
  change ξ.character ⟨(d : G), d.property.1⟩ / (ξ.degree : ℂ) =
    β.character u / (β.degree : ℂ)
  simpa only [huV, ξ.character_one, β.character_one] using hnormalized u huN

section Coefficient

variable {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ]
  (B : V ⧸ N' → (Matrix κ κ cyclotomicClosure)ˣ)
  (hB : HasMatrixFactor (fun q r => (factor P e c hc q r)⁻¹)
    (fun q => (B q : Matrix κ κ cyclotomicClosure)))
  (hupper : Representation.IsIrreducible (upperRepresentation P e c hc B hB))
  (hlower : Representation.IsIrreducible (lowerRepresentation P e c hc B hB))
  (ξ : OrdinaryIrreducibleCharacter V)
  (β : OrdinaryIrreducibleCharacter (MatchedPullbackData.lowerSubgroup P c))
  (hξ : ξ.character = (upperRepresentation P e c hc B hB).character)
  (hβ : β.character = (lowerRepresentation P e c hc B hB).character)

include e hc hZ hA B hB hupper hlower hξ hβ in
/-- Field equality with both return families and the inducing realizations
constructed from the original matched data and the actual coefficient pair. -/
theorem induced_field_of_coefficient
    (Ξ : OrdinaryIrreducibleCharacter G) (Ψ : OrdinaryIrreducibleCharacter D)
    (hΞ : Ξ.character = inducedCharacterFunction V ξ.character)
    (hΨ : Ψ.character = inducedCharacterFunction Uᴰ
      (productLowerCharacter V Z P c β).character) :
    Ψ.field = P.alpha.field ⊔ Ξ.field := by
  let : Uᴰ.Normal := ambientLower_normal V Z P e c hc hZ
  let := MatchedTensorNormal.upper_dimension_nonempty P
  let := MatchedTensorNormal.lower_dimension_nonempty P
  let C := inducingCharacters V Z P e c hc B hB hupper hlower ξ β hξ hβ
  rw [← lowerCharacter_field P e c hc]
  apply NormalBaseCompositum.induced_field_compositum
    (upperSystem P e c hc B hB hupper)
    (lowerProductSystem V Z P e c hc B hB hlower) C
    (conjugationFamily V Z P e c hc hZ B hB hupper hlower hA)
    (parameter_one P e c hc B hB) ?_ Ξ Ψ hΞ hΨ
  intro σ hσ
  change FixesFieldInCyclotomicClosure (lowerCharacter P e c hc).field σ at hσ
  rw [lowerCharacter_field] at hσ
  exact ⟨coefficientReturn V Z P e c hc B hB hupper hlower σ hσ⟩

end Coefficient

include hZ hA in
/-- For each prescribed upper character, the exact matched image has actual
irreducible inductions and the asserted induced field compositum. The only
realization input is the published splitting theorem used to recover the
upper coefficient parameter. The lower constituent, lower realization,
both induced representations and both return families are constructed. -/
theorem exists_induced_pair
    (hBrauer : BrauerRealisationInput V) (χ : UpperCharacters (theta := theta) e)
    (ν : OrdinaryIrreducibleCharacter ↥(V ⊓ Z))
    (hcentral : ∀ k : ↥(V ⊓ Z), Subgroup.inclusion inf_le_left k ∈ Subgroup.center V)
    (hAbove : ∃ f : Representation.IntertwiningMap ν.representation
      (χ.val.realization.representation.comp (Subgroup.inclusion (show V ⊓ Z ≤ V from inf_le_left))),
      f ≠ 0)
    (hinertia : ∀ x : G, (∀ k : ↥(V ⊓ Z),
      ν.character (normalConjugation (V ⊓ Z) x k) = ν.character k) → x ∈ V) :
    ∃ Ξ : OrdinaryIrreducibleCharacter G, ∃ Ψ : OrdinaryIrreducibleCharacter D,
      Ξ.character = inducedCharacterFunction V χ.val.realization.character ∧
      Ψ.character = inducedCharacterFunction Uᴰ
        (productLowerCharacter V Z P c (characterEquiv P e c hc χ).val.realization).character ∧
      Ψ.field = P.alpha.field ⊔ Ξ.field := by
  let ξ := χ.val.realization
  let β := (characterEquiv P e c hc χ).val.realization
  have hn : ∀ u : U, (u : V) ∈ Subgroup.centralizer (N' : Set V) →
      ξ.character (u : V) / ξ.character 1 = β.character u / β.character 1 := by
    simpa only [ξ, β, Irr.realization_character] using
      (MatchedCompositum.characterEquiv_properties P e c hc hBrauer χ).2
  have hnA := normalized_ambient V P e c hc ξ β hn
  let Ξ := ordinaryInducedOfCentralAbove V (V ⊓ Z) inf_le_left hcentral ξ ν hAbove hinertia
  let Ψ := NormalBase.lowerProductInducedOfNormalized V Uₐ Z (N'.map V.subtype)
    hD hZ (ambientLower_le V P c) ξ (ambientLowerCharacter V P c β) ν
    hcentral hAbove hinertia hnA
  have hΞ : Ξ.character = inducedCharacterFunction V ξ.character :=
    ordinaryInducedOfCentralAbove_character _ _ _ _ _ _ _ _
  have hΨ : Ψ.character = inducedCharacterFunction Uᴰ
      (productLowerCharacter V Z P c β).character :=
    NormalBase.lowerProductInducedOfNormalized_character V Uₐ Z (N'.map V.subtype)
      hD hZ (ambientLower_le V P c) ξ (ambientLowerCharacter V P c β) ν
      hcentral hAbove hinertia hnA
  refine ⟨Ξ, Ψ, hΞ, hΨ, ?_⟩
  obtain ⟨b, B, hB, hirr, hξ, hβ⟩ :=
    MatchedCompositum.exists_coefficient_parameter P e c hc hBrauer χ
  let := MatchedTensorCharacters.parameter_nonempty B hirr
  exact induced_field_of_coefficient V Z P e c hc hZ hA B hB
    (MatchedTensorCharacters.upper_irreducible P e c hc B hB hirr)
    (MatchedTensorCharacters.lower_irreducible P e c hc B hB hirr)
    ξ β (χ.val.realization_character.trans hξ)
    ((characterEquiv P e c hc χ).val.realization_character.trans hβ) Ξ Ψ hΞ hΨ

end Feit.NormalBaseMatchedInduction
