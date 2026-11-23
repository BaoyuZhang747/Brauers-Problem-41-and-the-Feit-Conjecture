import Feit.LinearCharacterGalois
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! Squaring on the actual quotient line characters of an odd finite abelian group. -/

noncomputable section
namespace Feit

theorem linearCharacters_square_bijective {E : Type*} [CommGroup E] [Finite E]
    (hodd : Odd (Nat.card E)) : Function.Bijective (fun ℓ : E →* ℂˣ => ℓ ^ 2) := by
  letI : HasEnoughRootsOfUnity ℂ (Monoid.exponent E) :=
    HasEnoughRootsOfUnity.of_card_le (by rw [Complex.card_rootsOfUnity])
  let e : (E →* ℂˣ) ≃* E :=
    (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity E ℂ).some
  letI : Finite (E →* ℂˣ) := Finite.of_injective e e.injective
  have hl : Odd (Nat.card (E →* ℂˣ)) := by
    rw [CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity E ℂ]
    exact hodd
  exact hl.coprime_two_right.pow_left_bijective

theorem cyclicLinearCharacters_square_bijective {E : Type*} [Group E] [Finite E]
    [IsCyclic E] (hodd : Odd (Nat.card E)) :
    Function.Bijective (fun ℓ : E →* ℂˣ => ℓ ^ 2) := by
  letI : CommGroup E := IsCyclic.commGroup
  exact linearCharacters_square_bijective hodd

end Feit
