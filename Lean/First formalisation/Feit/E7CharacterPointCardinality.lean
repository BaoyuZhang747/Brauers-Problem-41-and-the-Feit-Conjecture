import Feit.E7CharacterTorusFrobenius

/-! Finite cardinalities of the actual character-lattice point groups.
The basis-coordinate equivalence used here is only a counting device,
distinct from the index-two cocharacter inclusion. Both point groups have
cardinality |A|^7 for every finite abelian target A. -/

noncomputable section
namespace Feit.E7CoordinateLattice
open scoped BigOperators

variable {A : Type*} [AddCommGroup A]

def aPointCoordinates : (ACharacter →+ A) →+ (Fin 7 → A) where
  toFun t i := t (coordinateCharacter i.castSucc)
  map_zero' := rfl
  map_add' _ _ := rfl

def aPointOfCoordinates (v : Fin 7 → A) : ACharacter →+ A where
  toFun f := ∑ i : Fin 7, f (coordinateDifference i) • v i
  map_zero' := by simp
  map_add' f g := by simp [add_zsmul, Finset.sum_add_distrib]

theorem aPointCoordinates_injective : Function.Injective (aPointCoordinates (A := A)) := by
  intro s t h
  exact characterPoint_ext (congrFun h)

theorem aPointCoordinates_surjective : Function.Surjective (aPointCoordinates (A := A)) := by
  intro v
  refine ⟨aPointOfCoordinates v, ?_⟩
  funext i
  simp [aPointCoordinates, aPointOfCoordinates, coordinateCharacter_difference]

def aPointCoordinateEquiv : (ACharacter →+ A) ≃+ (Fin 7 → A) :=
  AddEquiv.ofBijective aPointCoordinates
    ⟨aPointCoordinates_injective, aPointCoordinates_surjective⟩

/-- A basis-coordinate isomorphism used solely for cardinal comparison.
It is not the cocharacter inclusion and is not an isogeny input. -/
def countingCocharacterEquiv : a7 ≃ₗ[ℤ] e7 :=
  aCoordinateEquiv.symm.trans coordinateEquiv

def countingCharacterEquiv : ECharacter ≃+ ACharacter where
  toFun f := f.comp countingCocharacterEquiv.toLinearMap
  invFun f := f.comp countingCocharacterEquiv.symm.toLinearMap
  left_inv f := by
    ext v
    change f (countingCocharacterEquiv (countingCocharacterEquiv.symm v)) = f v
    rw [LinearEquiv.apply_symm_apply]
  right_inv f := by
    ext v
    change f (countingCocharacterEquiv.symm (countingCocharacterEquiv v)) = f v
    rw [LinearEquiv.symm_apply_apply]
  map_add' _ _ := rfl

def countingPointEquiv : (ACharacter →+ A) ≃+ (ECharacter →+ A) where
  toFun t := t.comp countingCharacterEquiv.toAddMonoidHom
  invFun t := t.comp countingCharacterEquiv.symm.toAddMonoidHom
  left_inv t := by
    apply AddMonoidHom.ext
    intro f
    change t (countingCharacterEquiv (countingCharacterEquiv.symm f)) = t f
    rw [AddEquiv.apply_symm_apply]
  right_inv t := by
    apply AddMonoidHom.ext
    intro f
    change t (countingCharacterEquiv.symm (countingCharacterEquiv f)) = t f
    rw [AddEquiv.symm_apply_apply]
  map_add' _ _ := rfl

instance finite_aCharacterPoints [Finite A] : Finite (ACharacter →+ A) :=
  Finite.of_injective aPointCoordinates aPointCoordinates_injective

instance finite_eCharacterPoints [Finite A] : Finite (ECharacter →+ A) :=
  Finite.of_injective countingPointEquiv.symm countingPointEquiv.symm.injective

theorem aCharacterPoints_card : Nat.card (ACharacter →+ A) = Nat.card A ^ 7 := by
  rw [Nat.card_congr (aPointCoordinateEquiv (A := A)).toEquiv, Nat.card_fun]
  simp

theorem eCharacterPoints_card : Nat.card (ECharacter →+ A) = Nat.card A ^ 7 := by
  rw [← Nat.card_congr (countingPointEquiv (A := A)).toEquiv, aCharacterPoints_card]

theorem characterPoint_card_eq : Nat.card (ACharacter →+ A) = Nat.card (ECharacter →+ A) :=
  Nat.card_congr countingPointEquiv.toEquiv

end Feit.E7CoordinateLattice
