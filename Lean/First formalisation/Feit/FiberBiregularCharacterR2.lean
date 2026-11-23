import Feit.FiberBiregularActionR2
import Feit.FinitePermutationCharacterR2
import Feit.BiregularPairingSumR2
import Feit.OddDualityVirtualSourceR2
import Feit.RestrictionSelectedRationalR2

/-! The actual rational permutation character required in the final paragraph
of fin:twice-odd. It has genuine supportwise diagonal kernel and its literal
N times M multiplicity is the original restriction multiplicity. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Classical BigOperators
namespace Feit.FiberBiregularCharacterR2
open OddDualityFiberGeometryR2

variable {A : Type} [Group A] [Finite A] (N H : Subgroup A) [N.Normal]
local instance : Fintype N := Fintype.ofFinite N
local instance : Fintype (N ⊓ H : Subgroup A) := Fintype.ofFinite _

abbrev representation := FinitePermutationCharacterR2.representation (FiberBiregularActionR2.action N H)
abbrev virtualCharacter := FinitePermutationCharacterR2.virtualCharacter (FiberBiregularActionR2.action N H)

theorem rational_values (g : Ambient N H) :
    ∃ q : ℚ, VirtualCharacter.character (virtualCharacter N H) g = q :=
  FinitePermutationCharacterR2.rational_values _ g

theorem diagonal_kernel (hC : Subgroup.centralizer (N : Set A) ≤ H) :
    OddDualityVirtualSourceR2.DiagonalActsTrivially N H hC (virtualCharacter N H) := by
  intro η hη c
  apply FinitePermutationCharacterR2.supported_kernel _ η hη
  exact FiberBiregularActionR2.action_diagonal N H hC c

theorem normal_values (x : N × (N ⊓ H : Subgroup A)) :
    VirtualCharacter.character (virtualCharacter N H) (normalInclusion N H x) =
      BiregularPairingSumR2.fixedPointTrace (Subgroup.inclusion inf_le_left) x := by
  rw [FinitePermutationCharacterR2.virtualCharacter_values, FinitePermutationCharacterR2.character_sum]
  unfold BiregularPairingSumR2.fixedPointTrace
  apply Finset.sum_congr rfl
  intro t _
  rw [FiberBiregularActionR2.action_normal_fixed]
  rfl

theorem pairing (χ : Irr N) (β : Irr (N ⊓ H : Subgroup A)) :
    characterInnerProduct
      (fun x : N × (N ⊓ H : Subgroup A) =>
        VirtualCharacter.character (virtualCharacter N H) (normalInclusion N H x))
      (fun x => χ x.1 * star (β x.2)) =
      (RestrictionSelectedRationalR2.multiplicity N H χ β : ℂ) := by
  simp only [normal_values]
  rw [characterInnerProduct_comm, BiregularPairingSumR2.pairing, characterInnerProduct_comm]
  exact RestrictionSelectedRationalR2.multiplicity_pairing N H χ β

end Feit.FiberBiregularCharacterR2
