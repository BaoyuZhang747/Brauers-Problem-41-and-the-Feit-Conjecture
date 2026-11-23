import Feit.TensorCharacterNormalization
import Feit.LinearCharacters
import Mathlib.GroupTheory.Subgroup.Simple

/-! A nontrivial actual irreducible character of a finite simple group
has faithful retained representation. No faithfulness input is imposed. -/

noncomputable section
namespace Feit.ConductorWidth

variable {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]

theorem simple_irreducible_faithful_of_nontrivial
    (χ : OrdinaryIrreducibleCharacter G)
    (hχ : χ.character ≠ fun _ => 1) : Function.Injective χ.representation := by
  apply χ.representation.ker_eq_bot_iff.mp
  rcases (inferInstance : χ.representation.ker.Normal).eq_bot_or_eq_top with hb | ht
  · exact hb
  · exfalso
    apply hχ
    have hrep (g : G) : χ.representation g = 1 :=
      MonoidHom.mem_ker.mp (by rw [ht]; exact Subgroup.mem_top g)
    let ψ : OrdinaryIrreducibleCharacter G := .ofLinearCharacter (1 : G →* ℂˣ)
    have hψ (g : G) : ψ.character g = 1 := by
      simp [ψ, OrdinaryIrreducibleCharacter.ofLinearCharacter_character]
    have he : χ.character = ψ.character :=
      χ.character_eq_of_nonzero_scalar_mul_eq ψ 1 (χ.degree : ℂ) one_ne_zero (by
        intro g
        rw [one_mul, hψ, mul_one]
        change LinearMap.trace ℂ (Fin χ.dimension → ℂ) (χ.representation g) = _
        rw [hrep g]
        simpa using χ.character_one)
    exact he.trans (funext hψ)

end Feit.ConductorWidth
