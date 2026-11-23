import Feit.E7CharacterTorusKernel

/-! Coordinate presentation of the actual integer dual of the sum-zero
lattice. The eight coordinate characters generate, with their sum zero;
the first seven form a basis in the explicit sense used below. -/

noncomputable section
namespace Feit.E7CoordinateLattice
open scoped BigOperators

def coordinateDifferenceVector (i : Fin 7) : Vector :=
  Pi.single i.castSucc 1 - Pi.single (7 : Fin 8) 1

theorem coordinateDifference_mem (i : Fin 7) : coordinateDifferenceVector i ∈ a7 := by
  change ∑ j, coordinateDifferenceVector i j = 0
  simp [coordinateDifferenceVector, Finset.sum_sub_distrib, Pi.single_apply]

def coordinateDifference (i : Fin 7) : a7 :=
  ⟨coordinateDifferenceVector i, coordinateDifference_mem i⟩

theorem coordinateDifference_reconstruction (v : a7) :
    v = ∑ i : Fin 7, v.1 i.castSucc • coordinateDifference i := by
  have hs := v.2
  change ∑ i, v.1 i = 0 at hs
  apply Subtype.ext
  funext j
  fin_cases j <;>
    norm_num [coordinateDifference, coordinateDifferenceVector, Pi.single_apply,
      Fin.sum_univ_succ, Fin.succ, Fin.castSucc, Fin.castAdd,
      Fin.ofNat, Fin.instOfNat, OfNat.ofNat, Fin.ext_iff] at * <;> linarith

theorem character_coordinate_expansion (f : ACharacter) :
    f = ∑ i : Fin 7, f (coordinateDifference i) • coordinateCharacter i.castSucc := by
  ext v
  change f v = ∑ i : Fin 7, f (coordinateDifference i) * v.1 i.castSucc
  calc
    f v = f (∑ i : Fin 7, v.1 i.castSucc • coordinateDifference i) :=
      congrArg f (coordinateDifference_reconstruction v)
    _ = _ := by simp only [map_sum, map_smul, smul_eq_mul]; simp_rw [mul_comm]

theorem sum_coordinateCharacters : (∑ i : Fin 8, coordinateCharacter i) = 0 := by
  ext v
  change (∑ i : Fin 8, v.1 i) = 0
  exact v.2

theorem last_coordinateCharacter :
    coordinateCharacter 7 = -∑ i : Fin 7, coordinateCharacter i.castSucc := by
  have h := sum_coordinateCharacters
  rw [Fin.sum_univ_castSucc] at h
  exact eq_neg_of_add_eq_zero_right h

theorem characterPoint_ext {A : Type*} [AddCommGroup A]
    {s t : ACharacter →+ A}
    (h : ∀ i : Fin 7, s (coordinateCharacter i.castSucc) =
      t (coordinateCharacter i.castSucc)) : s = t := by
  apply AddMonoidHom.ext
  intro f
  rw [character_coordinate_expansion f]
  simp only [map_sum, map_zsmul, h]

@[simp] theorem coordinateCharacter_difference (i j : Fin 7) :
    coordinateCharacter i.castSucc (coordinateDifference j) =
      if i = j then 1 else 0 := by
  change coordinateDifferenceVector j i.castSucc = _
  have hi : i.castSucc ≠ (7 : Fin 8) := Fin.castSucc_ne_last i
  simp [coordinateDifferenceVector, Pi.single_apply, hi,
    Fin.castSucc_inj, eq_comm]

end Feit.E7CoordinateLattice
