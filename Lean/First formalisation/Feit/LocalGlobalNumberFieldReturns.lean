import Feit.LocalGlobalNumberFieldAmbient
import Feit.LocalGlobalFromCompletions

/-! The odd-order and fourth-root local-global branches with the finite
cyclotomic ambient constructed internally. The local coefficient models are
indexed by the canonical inclusion copy of the prescribed number field in that
ambient; `IntermediateField.restrictAlgEquiv` identifies it with the original. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.LocalGlobalNumberFieldReturns

open NumberField IsDedekindDomain LocalGlobalFiniteCharacterReturns
open LocalGlobalCyclotomicAmbient

variable {A : Type*} [Group A] [Finite A]
  (N : Subgroup A) [N.Normal] [IsCyclic (A ⧸ N)] (θ : Irr N)
  (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
  (hK : K ≤ cyclotomicClosure) (hθ : θ.field ≤ K)
  (g : A ⧸ N) (hg : ∀ x : A ⧸ N, x ∈ Subgroup.zpowers g)
  (t : cyclotomicClosureˣ)
  (ht : ((t : cyclotomicClosure) ^ Nat.card (A ⧸ N) : ℂ) ∈ K)

/-- The actual common ambient for this source instance, without a supplied
conductor or character-value containment. -/
def ambient : Ambient A K (t : cyclotomicClosure) (Nat.card (A ⧸ N)) :=
  chooseNumberFieldAmbient A K (t : cyclotomicClosure) (Nat.card (A ⧸ N))
    hK Nat.card_pos

local notation "D" => ambient N K hK t

instance ambient_numberField : NumberField (D).field where
  to_charZero := inferInstance
  to_finiteDimensional := (D).field_finiteDimensional

include hθ in
theorem exists_returns_odd_or_I
    (h : BrauerRealisationInput A)
    (hinv : ∀ a : A, ∀ x : N, θ (conjugationAction N a x) = θ x)
    (S : Finset (HeightOneSpectrum (𝓞 (IntermediateField.restrict (D).base_le))))
    (models : ∀ v : HeightOneSpectrum (𝓞 (IntermediateField.restrict (D).base_le)),
      CyclotomicLocalKummer.LocalModel (IntermediateField.restrict (D).base_le) (D).field v)
    (hlocal : ∀ v ∉ S, (models v).LocalReturns
      (fun X : CharacterExtensions N θ => value (D).field X.val ((D).character_field_le X.val))
      (unit (D).field t (D).parameter_mem : (D).field)
      (CyclicKummerCharacterEquations.exponent N g hg))
    (hcase : Odd (Nat.card (A ⧸ N)) ∨ Complex.I ∈ K) :
    ∃ X : CharacterExtensions N θ,
      ∀ σ : (IntermediateField.restrict hK).fixingSubgroup,
        Irr.galoisConjugate h σ.val X.val = X.val.twist
          ((CyclotomicKummerCocycle.line hg K hK t ht σ).comp
            (QuotientGroup.mk' N)) := by
  let : NeZero (D).index := ⟨(D).index_pos.ne'⟩
  let : IsCyclotomicExtension {(D).index} ℚ (D).field :=
    cyclotomicField_isCyclotomicExtension (D).index
  exact LocalGlobalFromCompletions.exists_returns_odd_or_I
    N θ (D).index (D).field K (D).base_le (D).field_le_closure hθ
    (D).character_field_le g hg t (D).parameter_mem ht h hinv S models hlocal hcase

end Feit.LocalGlobalNumberFieldReturns
