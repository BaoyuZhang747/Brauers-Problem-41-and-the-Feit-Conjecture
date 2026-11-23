import Feit.LocalGlobalFiniteCharacterReturns
import Feit.LocalGlobalCharacterCases
import Feit.CyclotomicLocalKummer

/-! The odd-order and fourth-root branches of the manuscript's local-global
extension argument, now from actual local completions and fixed compatible
embeddings. The finite ambient is specified explicitly here; its existence
and the third cyclotomic/dyadic branch are separate proved constructions. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.LocalGlobalFromCompletions

open NumberField IsDedekindDomain
open LocalGlobalFiniteCharacterReturns

variable {A : Type*} [Group A] [Finite A]
  (N : Subgroup A) [N.Normal] [IsCyclic (A ⧸ N)] (θ : Irr N)
  (n : ℕ) [NeZero n] (E : IntermediateField ℚ ℂ) [NumberField E]
  [hcyclo : IsCyclotomicExtension {n} ℚ E]
  (K : IntermediateField ℚ ℂ) (hKE : K ≤ E) (hE : E ≤ cyclotomicClosure)
  (hθ : θ.field ≤ K) (hvalues : ∀ X : Irr A, X.field ≤ E)
  (g : A ⧸ N) (hg : ∀ x : A ⧸ N, x ∈ Subgroup.zpowers g)
  (t : cyclotomicClosureˣ) (htE : (t : cyclotomicClosure).val ∈ E)
  (ht : ((t : cyclotomicClosure) ^ Nat.card (A ⧸ N) : ℂ) ∈ K)

include hθ hcyclo

theorem exists_returns_odd_or_I
    (h : BrauerRealisationInput A)
    (hinv : ∀ a : A, ∀ x : N, θ (conjugationAction N a x) = θ x)
    (S : Finset (HeightOneSpectrum (𝓞 (IntermediateField.restrict hKE))))
    (models : ∀ v : HeightOneSpectrum (𝓞 (IntermediateField.restrict hKE)),
      CyclotomicLocalKummer.LocalModel (IntermediateField.restrict hKE) E v)
    (hlocal : ∀ v ∉ S, (models v).LocalReturns
      (fun X : CharacterExtensions N θ => value E X.val (hvalues X.val))
      (unit E t htE : E) (CyclicKummerCharacterEquations.exponent N g hg))
    (hcase : Odd (Nat.card (A ⧸ N)) ∨ Complex.I ∈ K) :
    ∃ X : CharacterExtensions N θ,
      ∀ σ : (IntermediateField.restrict (hKE.trans hE)).fixingSubgroup,
        Irr.galoisConjugate h σ.val X.val = X.val.twist
          ((CyclotomicKummerCocycle.line hg K (hKE.trans hE) t ht σ).comp
            (QuotientGroup.mk' N)) := by
  letI : IsGalois ℚ E := IsCyclotomicExtension.isGalois {n} ℚ E
  apply LocalGlobalCharacterReturns.exists_of_pointwise_odd_or_I
    N θ K (hKE.trans hE) hθ g hg t ht h hinv ?_ hcase
  apply LocalGlobalFiniteCharacterReturns.pointwise_returns
    N θ K E hKE hE hvalues g hg t htE ht h
  exact CyclotomicLocalKummer.pointwise_returns n E
    (IntermediateField.restrict hKE) S models
    (fun X : CharacterExtensions N θ => value E X.val (hvalues X.val))
    (unit E t htE : E) (CyclicKummerCharacterEquations.exponent N g hg) hlocal

end Feit.LocalGlobalFromCompletions
