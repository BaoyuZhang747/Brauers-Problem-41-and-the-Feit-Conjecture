import Feit.LocalGlobalSourceAmbient
import Feit.LocalGlobalFromCompletions
import Feit.LocalGlobalDyadicFromCompletions
import Feit.FinitePlaceLocalModels

/-! All three alternatives in `exc:local-global-extension`, with the common
finite ambient constructed from the source fields and quotient order. The
local condition is the literal character equation in a fixed compatible
local algebraic closure. The extra dyadic place may belong to the excluded
finite set. No pointwise global return or dyadic-image premise is supplied. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace Feit.LocalGlobalExtensionTheorem

open NumberField IsDedekindDomain LocalGlobalFiniteCharacterReturns
open LocalGlobalSourceAmbient

variable {A : Type*} [Group A] [Finite A]
  (N : Subgroup A) [N.Normal] [IsCyclic (A ⧸ N)] (θ : Irr N)
  (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
  (hK : K ≤ cyclotomicClosure) (hθ : θ.field ≤ K)
  (g : A ⧸ N) (hg : ∀ x : A ⧸ N, x ∈ Subgroup.zpowers g)
  (t : cyclotomicClosureˣ)
  (ht : ((t : cyclotomicClosure) ^ Nat.card (A ⧸ N) : ℂ) ∈ K)
  (hcase : FieldCase (Nat.card (A ⧸ N)) K)

local notation "D" => ambient A K hK (t : cyclotomicClosure) (Nat.card (A ⧸ N)) Nat.card_pos hcase
local notation "E" => (D).toAmbient.field
local notation "B" => IntermediateField.restrict (D).base_le
local notation "Places" => HeightOneSpectrum (𝓞 B)

def LocalCondition (models : ∀ v : Places, CyclotomicLocalKummer.LocalModel B E v)
    (v : Places) : Prop :=
  (models v).LocalReturns
    (fun X : CharacterExtensions N θ => value E X.val ((D).toAmbient.character_field_le X.val))
    (unit E t (D).parameter_mem : E) (CyclicKummerCharacterEquations.exponent N g hg)

def AdditionalCase (models : ∀ v : Places, CyclotomicLocalKummer.LocalModel B E v) : Prop :=
  Regular (Nat.card (A ⧸ N)) K ∨
    ∃ v : Places, v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)}) ∧
      LocalCondition N θ K hK g hg t hcase models v

include hθ in
/-- Arbitrary fixed compatible local models, one simultaneous global character. -/
theorem exists_returns
    (h : BrauerRealisationInput A)
    (hinv : ∀ a : A, ∀ x : N, θ (conjugationAction N a x) = θ x)
    (S : Finset Places)
    (models : ∀ v : Places, CyclotomicLocalKummer.LocalModel B E v)
    (hlocal : ∀ v ∉ S, LocalCondition N θ K hK g hg t hcase models v)
    (hadditional : AdditionalCase N θ K hK g hg t hcase models) :
    ∃ X : CharacterExtensions N θ,
      ∀ σ : (IntermediateField.restrict hK).fixingSubgroup,
        Irr.galoisConjugate h σ.val X.val = X.val.twist
          ((CyclotomicKummerCocycle.line hg K hK t ht σ).comp
            (QuotientGroup.mk' N)) := by
  classical
  by_cases hregular : Regular (Nat.card (A ⧸ N)) K
  · let : NeZero (D).index := ⟨(D).index_pos.ne'⟩
    let : IsCyclotomicExtension {(D).index} ℚ E :=
      cyclotomicField_isCyclotomicExtension (D).index
    exact LocalGlobalFromCompletions.exists_returns_odd_or_I
      N θ (D).index E K (D).base_le (D).toAmbient.field_le_closure hθ
      (D).toAmbient.character_field_le g hg t (D).parameter_mem ht h hinv
      S models hlocal hregular
  · obtain ⟨v₂, hv₂, hlocal₂⟩ := hadditional.resolve_left hregular
    obtain ⟨hr, hKr⟩ := alternative_odd_of_not_regular hcase hregular
    exact (D).exists_returns N θ K hθ g hg t ht hr hKr h hinv
      S models hlocal v₂ hv₂ hlocal₂

/-- The only extra arithmetic background is the reviewed completion theorem.
Its models are selected once, before the local hypotheses are imposed. -/
def chosenModels (hcompletion : FinitePlaceGalois.CompletionInput B E) :
    ∀ v : Places, CyclotomicLocalKummer.LocalModel B E v := by
  let : IsGalois ℚ E := (D).toAmbient.field_isGalois
  exact CyclotomicLocalKummer.LocalModel.chooseModels hcompletion

include hθ in
theorem exists_returns_of_completionInput
    (h : BrauerRealisationInput A)
    (hinv : ∀ a : A, ∀ x : N, θ (conjugationAction N a x) = θ x)
    (hcompletion : FinitePlaceGalois.CompletionInput B E)
    (S : Finset Places)
    (hlocal : ∀ v ∉ S, LocalCondition N θ K hK g hg t hcase
      (chosenModels N K hK t hcase hcompletion) v)
    (hadditional : AdditionalCase N θ K hK g hg t hcase
      (chosenModels N K hK t hcase hcompletion)) :
    ∃ X : CharacterExtensions N θ,
      ∀ σ : (IntermediateField.restrict hK).fixingSubgroup,
        Irr.galoisConjugate h σ.val X.val = X.val.twist
          ((CyclotomicKummerCocycle.line hg K hK t ht σ).comp
            (QuotientGroup.mk' N)) :=
  exists_returns N θ K hK hθ g hg t ht hcase h hinv S
    (chosenModels N K hK t hcase hcompletion) hlocal hadditional

end Feit.LocalGlobalExtensionTheorem
