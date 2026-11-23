import Feit.InvariantLowerCoefficientReturnR13
import Feit.CyclotomicMatchedPairs

/-! The original lower character-field condition supplies coefficient trace
fixedness for the SAME model, hence its single common operator return. -/
noncomputable section
namespace Feit.InvariantLowerCharacterFieldReturnR13
open InvariantLowerFiniteCoverR13 InvariantLowerCyclotomicModelR13
  InvariantLowerCoefficientOperatorsR13 InvariantLowerCoefficientReturnR13

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {H V : Type} [Group H] [Finite H]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
  (L : Subgroup H) [L.Normal]
  (τ : Representation ℂ L V) [Representation.IsIrreducible τ]
  (hinv : ∀ h : H, ∀ l : L,
    τ.character (Feit.conjugationAction L h l) = τ.character l)
  (hB : BrauerRealisationInput (Cover L τ hinv))
  (F : IntermediateField ℚ ℂ) (hτ : characterField τ.character ≤ F)
  (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
  (hσ : FixesFieldInCyclotomicClosure F σ)

local notation "K" => cyclotomicClosure
local notation "W" => Fin (Module.finrank ℂ V) → K

include hτ hσ

theorem normal_character_fixed (l : L) :
    σ ((normal L τ hinv hB).character l) = (normal L τ hinv hB).character l := by
  apply hσ
  rw [normal_character]
  exact hτ (mem_characterField τ.character l)

theorem exists_operator_return_of_characterField_le :
    ∃ v : H ⧸ L → Kˣ, ∃ T : W ≃ₛₗ[RingHomClass.toRingHom σ.toRingEquiv] W,
      v 1 = 1 ∧ (∀ l x, T (normal L τ hinv hB l x) =
        normal L τ hinv hB l (T x)) ∧
      ∀ h x, T ((operator L τ hinv hB h : Module.End K W) x) =
        (v (QuotientGroup.mk' L h) : K) •
          (operator L τ hinv hB h : Module.End K W) (T x) :=
  exists_operator_return L τ hinv hB σ.toRingEquiv
    (normal_character_fixed L τ hinv hB F hτ σ hσ)

end Feit.InvariantLowerCharacterFieldReturnR13
