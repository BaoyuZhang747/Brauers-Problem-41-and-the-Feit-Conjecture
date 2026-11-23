import Feit.A7CharacterCoordinates

/-! Actual equivalence between units-valued points of the A7 character
lattice and eight units with product one. This is the coordinate bridge
to diagonal determinant-one matrices. -/

noncomputable section
namespace Feit.E7CoordinateLattice
open scoped BigOperators

variable (K : Type*) [CommRing K]

def unitProduct : (Fin 8 → Kˣ) →* Kˣ where
  toFun u := ∏ i, u i
  map_one' := by simp
  map_mul' u v := Finset.prod_mul_distrib

def determinantOneUnits : Subgroup (Fin 8 → Kˣ) := (unitProduct K).ker

theorem point_coordinate_product (t : ACharacterTorus K) :
    (∏ i : Fin 8, (t (coordinateCharacter i)).toMul) = 1 := by
  have h := congrArg t sum_coordinateCharacters
  simp only [map_sum, map_zero] at h
  simpa only [toMul_sum, toMul_zero] using congrArg Additive.toMul h

def pointUnits : Multiplicative (ACharacterTorus K) →* determinantOneUnits K where
  toFun t := ⟨fun i => (t.toAdd (coordinateCharacter i)).toMul,
    point_coordinate_product K t.toAdd⟩
  map_one' := rfl
  map_mul' _ _ := rfl

def unitsCharacterPoint (u : determinantOneUnits K) : ACharacterTorus K where
  toFun f := ∑ i : Fin 7, f (coordinateDifference i) • Additive.ofMul (u.1 i.castSucc)
  map_zero' := by simp
  map_add' f g := by simp [add_zsmul, Finset.sum_add_distrib]

@[simp] theorem unitsCharacterPoint_coordinate_castSucc
    (u : determinantOneUnits K) (i : Fin 7) :
    unitsCharacterPoint K u (coordinateCharacter i.castSucc) =
      Additive.ofMul (u.1 i.castSucc) := by
  simp [unitsCharacterPoint, coordinateCharacter_difference]

theorem units_coordinate_sum (u : determinantOneUnits K) :
    (∑ i : Fin 8, Additive.ofMul (u.1 i)) = 0 := by
  apply Additive.toMul.injective
  have h : (∏ i : Fin 8, u.1 i) = 1 := u.2
  simpa only [toMul_sum, toMul_ofMul, toMul_zero] using h

@[simp] theorem unitsCharacterPoint_coordinate_last (u : determinantOneUnits K) :
    unitsCharacterPoint K u (coordinateCharacter 7) = Additive.ofMul (u.1 7) := by
  have h := units_coordinate_sum K u
  rw [Fin.sum_univ_castSucc] at h
  rw [last_coordinateCharacter, map_neg, map_sum]
  simp only [unitsCharacterPoint_coordinate_castSucc]
  exact (eq_neg_of_add_eq_zero_right h).symm

@[simp] theorem unitsCharacterPoint_coordinate (u : determinantOneUnits K) (i : Fin 8) :
    unitsCharacterPoint K u (coordinateCharacter i) = Additive.ofMul (u.1 i) := by
  rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
  · exact unitsCharacterPoint_coordinate_castSucc K u j
  · exact unitsCharacterPoint_coordinate_last K u

theorem pointUnits_injective : Function.Injective (pointUnits K) := by
  intro s t h
  apply Multiplicative.toAdd.injective
  apply characterPoint_ext
  intro i
  apply Additive.toMul.injective
  exact congrArg (fun u : determinantOneUnits K => u.1 i.castSucc) h

theorem pointUnits_surjective : Function.Surjective (pointUnits K) := by
  intro u
  refine ⟨Multiplicative.ofAdd (unitsCharacterPoint K u), ?_⟩
  apply Subtype.ext
  funext i
  change (unitsCharacterPoint K u (coordinateCharacter i)).toMul = u.1 i
  rw [unitsCharacterPoint_coordinate, toMul_ofMul]

def characterUnitsEquiv : Multiplicative (ACharacterTorus K) ≃* determinantOneUnits K :=
  MulEquiv.ofBijective (pointUnits K) ⟨pointUnits_injective K, pointUnits_surjective K⟩

@[simp] theorem characterUnitsEquiv_apply
    (t : Multiplicative (ACharacterTorus K)) (i : Fin 8) :
    (characterUnitsEquiv K t).1 i = (t.toAdd (coordinateCharacter i)).toMul := rfl

theorem signCharacterPoint_coordinate (i : Fin 8) :
    signCharacterPoint K (coordinateCharacter i) = Additive.ofMul (-1 : Kˣ) := by
  rw [point_kernel_coordinate_constant (signCharacterPoint K)
    (signCharacterPoint_in_kernel K) i]
  exact halfEvaluationPoint_coordinate_zero _

end Feit.E7CoordinateLattice
