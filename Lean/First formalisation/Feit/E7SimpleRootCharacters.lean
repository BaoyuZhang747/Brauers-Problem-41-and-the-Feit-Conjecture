import Feit.E7CharacterDiagonalTorus
import Feit.A7E7CartanCoordinates

/-! Actual integer-dual simple-root characters for the checked E7 lattice.
Their restrictions to A7 are explicit coordinate differences and the
four-coordinate half-root character. Their evaluations on the proved E7
simple basis are exactly the standard Cartan matrix. -/

noncomputable section
namespace Feit.E7CoordinateLattice

def restrictedSimpleCharacter : Fin 7 → ACharacter :=
  ![coordinateCharacter 5 - coordinateCharacter 6,
    -(coordinateCharacter 0 + coordinateCharacter 1 +
      coordinateCharacter 2 + coordinateCharacter 3),
    coordinateCharacter 4 - coordinateCharacter 5,
    coordinateCharacter 3 - coordinateCharacter 4,
    coordinateCharacter 2 - coordinateCharacter 3,
    coordinateCharacter 1 - coordinateCharacter 2,
    coordinateCharacter 0 - coordinateCharacter 1]

theorem restrictedSimpleCharacter_parity (i : Fin 7) :
    characterParity (restrictedSimpleCharacter i) = 0 := by
  fin_cases i <;>
    simp [restrictedSimpleCharacter, map_sub, map_add, map_neg, characterParity_coordinate]
  decide

def simpleECharacter (i : Fin 7) : ECharacter :=
  extendCharacter (restrictedSimpleCharacter i) (restrictedSimpleCharacter_parity i)

@[simp] theorem simpleECharacter_restrict (i : Fin 7) :
    characterRestriction (simpleECharacter i) = restrictedSimpleCharacter i :=
  restrict_extendCharacter _ _

theorem simpleECharacter_pairing (i j : Fin 7) :
    simpleECharacter i (simpleRoot j) = coordinateCartan i j := by
  change restrictedSimpleCharacter i (underlyingA7 (simpleRoot j)) / 2 = _
  fin_cases i <;> fin_cases j <;> decide

theorem simpleECharacter_basis_pairing (i j : Fin 7) :
    simpleECharacter i (simpleBasis j) = CartanMatrix.E₇ i j := by
  rw [simpleBasis_apply]
  exact simpleECharacter_pairing i j

end Feit.E7CoordinateLattice
