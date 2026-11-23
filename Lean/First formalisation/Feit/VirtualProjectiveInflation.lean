import Feit.CentralCocycleFiberMap
import Feit.VirtualCentralizerTheorem

/-!
# The given virtual character on the actual common central cover

Inflation is along the proved surjective map of the literal diagonal
quotients. Both its field of values and its restriction to the normal
product are transported by actual group maps.
-/

noncomputable section
namespace Feit.VirtualProjective
open CentralCocycleExtension

variable {A Z : Type*} [Group A] [CommGroup Z]
  (N : Subgroup A) [N.Normal]
  (α : NormalizedCentralCocycle (A ⧸ N) Z) (H : Subgroup A)
  (hC : Subgroup.centralizer (N : Set A) ≤ H)

def inflatedBeta (β : VirtualCharacter (VirtualDiagonalCentralizer.Quotient N H hC)) :
    VirtualCharacter (VirtualDiagonalCentralizer.Quotient (normal N α) (lower N α H)
      (centralizer_normal_le_lower N α H hC)) :=
  VirtualCharacter.inflate (diagonalQuotientMap N α H hC)
    (diagonalQuotientMap_surjective N α H hC) β

theorem inflatedBeta_character
    (β : VirtualCharacter (VirtualDiagonalCentralizer.Quotient N H hC))
    (q : VirtualDiagonalCentralizer.Quotient (normal N α) (lower N α H)
      (centralizer_normal_le_lower N α H hC)) :
    VirtualCharacter.character (inflatedBeta N α H hC β) q =
      VirtualCharacter.character β (diagonalQuotientMap N α H hC q) :=
  VirtualCharacter.character_inflate _ _ _ _

theorem inflatedBeta_values
    (β : VirtualCharacter (VirtualDiagonalCentralizer.Quotient N H hC))
    (K : IntermediateField ℚ ℂ) (hβ : ∀ q, VirtualCharacter.character β q ∈ K) :
    ∀ q, VirtualCharacter.character (inflatedBeta N α H hC β) q ∈ K := by
  intro q
  rw [inflatedBeta_character]
  exact hβ _

/-- The two genuine inflations commute with projection of the fibre product. -/
theorem inflatedBeta_on_fiber
    (β : VirtualCharacter (VirtualDiagonalCentralizer.Quotient N H hC))
    (d : Fiber N α H) :
    VirtualCharacter.character
      (VirtualCharacter.inflate
        (VirtualDiagonalCentralizer.quotientMap (normal N α) (lower N α H)
          (centralizer_normal_le_lower N α H hC))
        (VirtualDiagonalCentralizer.quotientMap_surjective (normal N α) (lower N α H)
          (centralizer_normal_le_lower N α H hC))
        (inflatedBeta N α H hC β)) d =
    VirtualCharacter.character
      (VirtualCharacter.inflate (VirtualDiagonalCentralizer.quotientMap N H hC)
        (VirtualDiagonalCentralizer.quotientMap_surjective N H hC) β)
      (fiberMap N α H d) := by
  rw [VirtualCharacter.character_inflate, inflatedBeta_character,
    diagonalQuotientMap_mk, VirtualCharacter.character_inflate]

end Feit.VirtualProjective
