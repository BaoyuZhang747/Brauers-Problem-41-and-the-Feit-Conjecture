import Feit.CyclicKummerCharacterEquations
import Feit.CyclicNormGaloisRestriction

/-! Transfer literal finite-field return equations to actual character
extensions over the cyclotomic closure. The finite pointwise hypothesis is
an intermediate arithmetic obligation, not a published input. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.LocalGlobalFiniteCharacterReturns

variable {A : Type*} [Group A] [Finite A]

def value (E : IntermediateField ℚ ℂ) (X : Irr A) (hX : X.field ≤ E)
    (a : A) : E := ⟨X a, hX (mem_characterField X a)⟩

@[simp] theorem value_inclusion (E : IntermediateField ℚ ℂ)
    (hE : E ≤ cyclotomicClosure) (X : Irr A) (hX : X.field ≤ E) (a : A) :
    IntermediateField.inclusion hE (value E X hX a) = X.closureValue a := by
  apply Subtype.ext
  exact (Irr.closureValue_coe X a).symm

def unit (E : IntermediateField ℚ ℂ) (t : cyclotomicClosureˣ)
    (htE : (t : cyclotomicClosure).val ∈ E) : Eˣ :=
  Units.mk0 ⟨t, htE⟩ (by
    intro hz
    apply t.ne_zero
    apply Subtype.ext
    exact congrArg (fun x : E => (x : ℂ)) hz)

@[simp] theorem unit_inclusion (E : IntermediateField ℚ ℂ)
    (hE : E ≤ cyclotomicClosure) (t : cyclotomicClosureˣ)
    (htE : (t : cyclotomicClosure).val ∈ E) :
    IntermediateField.inclusion hE (unit E t htE : E) = (t : cyclotomicClosure) := rfl

variable (N : Subgroup A) [N.Normal] (θ : Irr N)
  (K E : IntermediateField ℚ ℂ) [Normal ℚ E]
  (hKE : K ≤ E) (hE : E ≤ cyclotomicClosure)
  (hvalues : ∀ X : Irr A, X.field ≤ E)
  (g : A ⧸ N) (hg : ∀ x : A ⧸ N, x ∈ Subgroup.zpowers g)
  (t : cyclotomicClosureˣ) (htE : (t : cyclotomicClosure).val ∈ E)
  (ht : ((t : cyclotomicClosure) ^ Nat.card (A ⧸ N) : ℂ) ∈ K)

theorem pointwise_returns (h : BrauerRealisationInput A)
    (hfinite : ∀ τ : (IntermediateField.restrict hKE).fixingSubgroup,
      ∃ X : CharacterExtensions N θ, ∀ a : A,
        τ.val (value E X.val (hvalues X.val) a) =
          value E X.val (hvalues X.val) a *
            (τ.val (unit E t htE : E) / unit E t htE) ^
              CyclicKummerCharacterEquations.exponent N g hg a) :
    ∀ σ : (IntermediateField.restrict (hKE.trans hE)).fixingSubgroup,
      ∃ X : CharacterExtensions N θ,
        Irr.galoisConjugate h σ.val X.val = X.val.twist
          ((CyclotomicKummerCocycle.line hg K (hKE.trans hE) t ht σ).comp
            (QuotientGroup.mk' N)) := by
  intro σ
  obtain ⟨X, hX⟩ := hfinite (CyclicNormGaloisRestriction.restriction K E hKE hE σ)
  refine ⟨X, (CyclicKummerCharacterEquations.return_iff
    N g hg K (hKE.trans hE) t ht h X.val σ).mpr ?_⟩
  intro a
  have heq := congrArg (IntermediateField.inclusion hE) (hX a)
  simpa only [map_mul, map_zpow₀, map_div₀,
    CyclicNormGaloisRestriction.restriction_commutes,
    value_inclusion, unit_inclusion] using heq

end Feit.LocalGlobalFiniteCharacterReturns
