import Feit.ComponentStabilizerImage
import Feit.ComponentCharacterStabilizer

/-! The derived nilpotent outer subgroup and its exact character-stabilizing preimage. -/
noncomputable section
namespace Feit.ComponentWreathEmbedding
open Feit.PermutationWreathProduct Feit.UniversalProductCoordinates

universe u
variable {S T I N : Type u} [Group S] [Finite S] [IsSimpleGroup S] [Group T] [Finite T] [Group N]
  [Fintype I] [DecidableEq I]
  (C : UniversalPerfectCentralCover T S) (hna : ∃ x y : S, x*y ≠ y*x)
  (F : (I → T) →* N) (hF : Function.Surjective F)
  (φ : N →* (I → S)) (hc : φ.ker ≤ Subgroup.center N)
  (hcompat : φ.comp F = productProjection C)
  (A : Subgroup (MulAut N)) (hA : ∀ n : N, MulAut.conj n ∈ A)
  (θ : OrdinaryIrreducibleCharacter N)
  (hθ : ∀ a : A, ∀ n, θ.character ((a : MulAut N) n) = θ.character n)
  (χ : I → OrdinaryIrreducibleCharacter T)
  (hχ : ∀ x, θ.character (F x) = tensorProductCharacter χ x) (i₀ : I)

local notation "w" => restrictedWreath C hna F φ hc hcompat A
local notation "B" => outerImage C hna F φ hc hcompat A i₀

include hF hθ hχ in
/-- The actual outer image lies in the outer image of the character stabilizer. -/
theorem outerImage_le_character_image :
    B ≤ (χ i₀).automorphismStabilizer.map (outerAutomorphismMap T) := by
  change (quotientCoordinateImage w i₀ (outerAutomorphismMap T)) ≤ _
  rw [quotientCoordinateImage_eq_map]
  exact Subgroup.map_mono (ComponentTensorNormalization.coordinateImage_le_character_stabilizer
    C hna F hF φ hc hcompat A.subtype θ hθ χ hχ i₀)

include hF hA hθ hχ in
/-- The full preimage, not merely its selected lifts, fixes the actual base character. -/
theorem outerImage_preimage_le_character_stabilizer :
    (B).comap (outerAutomorphismMap T) ≤ (χ i₀).automorphismStabilizer := by
  rw [outerImage_preimage C hna F φ hc hcompat A hA i₀]
  exact ComponentTensorNormalization.coordinateImage_le_character_stabilizer
    C hna F hF φ hc hcompat A.subtype θ hθ χ hχ i₀

include hF hA hθ hχ in
/-- These are derived source-condition group inputs, with B and its preimage actual subgroups. -/
theorem sourceImage_properties [Group.IsNilpotent (A ⧸ innerSubgroup A)] :
    Group.IsNilpotent B ∧
    (B).comap (outerAutomorphismMap T) = coordinateImage w i₀ ∧
    B ≤ (χ i₀).automorphismStabilizer.map (outerAutomorphismMap T) ∧
    (B).comap (outerAutomorphismMap T) ≤ (χ i₀).automorphismStabilizer :=
  ⟨outerImage_nilpotent C hna F hF φ hc hcompat A i₀,
    outerImage_preimage C hna F φ hc hcompat A hA i₀,
    outerImage_le_character_image C hna F hF φ hc hcompat A θ hθ χ hχ i₀,
    outerImage_preimage_le_character_stabilizer C hna F hF φ hc hcompat A hA θ hθ χ hχ i₀⟩

end Feit.ComponentWreathEmbedding
