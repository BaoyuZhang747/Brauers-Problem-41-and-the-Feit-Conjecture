import Feit.LocalGlobalFiniteCharacterReturns
import Feit.CyclotomicClosureInertia

/-! One local character solution gives one simultaneous return on the full
preimage of its actual decomposition group in the cyclotomic closure. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.LocalGlobalDecompositionReturns

open LocalGlobalFiniteCharacterReturns

variable {A : Type*} [Group A] [Finite A]
  (N : Subgroup A) [N.Normal] (θ : Irr N)
  (K E : IntermediateField ℚ ℂ) [Normal ℚ E]
  (hKE : K ≤ E) (hE : E ≤ cyclotomicClosure)
  (hvalues : ∀ X : Irr A, X.field ≤ E)
  (g : A ⧸ N) (hg : ∀ x : A ⧸ N, x ∈ Subgroup.zpowers g)
  (t : cyclotomicClosureˣ) (htE : (t : cyclotomicClosure).val ∈ E)
  (ht : ((t : cyclotomicClosure) ^ Nat.card (A ⧸ N) : ℂ) ∈ K)

theorem subgroup_returns (h : BrauerRealisationInput A)
    (D : Subgroup Gal(E/IntermediateField.restrict hKE))
    (hfinite : ∃ X : CharacterExtensions N θ, ∀ τ : D, ∀ a : A,
      τ.val (value E X.val (hvalues X.val) a) = value E X.val (hvalues X.val) a *
        (τ.val (unit E t htE : E) / unit E t htE) ^
          CyclicKummerCharacterEquations.exponent N g hg a) :
    ∃ X : CharacterExtensions N θ,
      ∀ σ : CyclotomicClosureInertia.preimage K E hKE hE D,
        Irr.galoisConjugate h σ.val.val X.val = X.val.twist
          ((CyclotomicKummerCocycle.line hg K (hKE.trans hE) t ht σ.val).comp
            (QuotientGroup.mk' N)) := by
  obtain ⟨X, hX⟩ := hfinite
  refine ⟨X, fun σ => (CyclicKummerCharacterEquations.return_iff
    N g hg K (hKE.trans hE) t ht h X.val σ.val).mpr ?_⟩
  intro a
  let τ : D := ⟨CyclotomicClosureInertia.relativeRestriction K E hKE hE σ.val,
    σ.property⟩
  have heq := congrArg (IntermediateField.inclusion hE) (hX τ a)
  change IntermediateField.inclusion hE
      ((CyclicNormGaloisRestriction.restriction K E hKE hE σ.val).val
        (value E X.val (hvalues X.val) a)) =
    IntermediateField.inclusion hE
      (value E X.val (hvalues X.val) a *
        ((CyclicNormGaloisRestriction.restriction K E hKE hE σ.val).val
          (unit E t htE : E) / unit E t htE) ^
            CyclicKummerCharacterEquations.exponent N g hg a) at heq
  simpa only [map_mul, map_zpow₀, map_div₀,
    CyclicNormGaloisRestriction.restriction_commutes,
    value_inclusion, unit_inclusion] using heq

end Feit.LocalGlobalDecompositionReturns
