import Feit.E7CharacterPointCardinality
import Mathlib.Algebra.GroupWithZero.Units.Fintype

/-! The actual finite-field torus map is not surjective in odd
characteristic: both character-point groups have (q-1)^7 elements, the
kernel has two elements, and the image has index two. This concerns the
constructed split lattice tori and literal diagonal SL8 domain only. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7CoordinateLattice

variable (K : Type*) [Field K]

theorem characterPointMap_kernel_card (h2 : (2 : K) ≠ 0) :
    Nat.card (characterPointMap (A := Additive Kˣ)).ker = 2 := by
  let z : (characterPointMap (A := Additive Kˣ)).ker := ⟨0, map_zero _⟩
  let s : (characterPointMap (A := Additive Kˣ)).ker :=
    ⟨signCharacterPoint K, signCharacterPoint_in_kernel K⟩
  apply Nat.card_eq_two_iff.mpr
  refine ⟨z, s, ?_, ?_⟩
  · intro h
    exact signCharacterPoint_ne_zero h2 (congrArg Subtype.val h).symm
  · ext t
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    rcases (field_point_kernel_iff t.1).mp t.2 with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)

theorem aCharacterTorus_card : Nat.card (ACharacterTorus K) = (Nat.card K - 1) ^ 7 := by
  rw [aCharacterPoints_card]
  rw [Nat.card_congr (Additive.toMul : Additive Kˣ ≃ Kˣ), Nat.card_units]

theorem eCharacterTorus_card : Nat.card (ECharacterTorus K) = (Nat.card K - 1) ^ 7 := by
  rw [eCharacterPoints_card]
  rw [Nat.card_congr (Additive.toMul : Additive Kˣ ≃ Kˣ), Nat.card_units]

variable [Finite K]

theorem finite_characterPointMap_index (h2 : (2 : K) ≠ 0) :
    (characterPointMap (A := Additive Kˣ)).range.index = 2 := by
  have hdom := (characterPointMap (A := Additive Kˣ)).ker.card_mul_index
  rw [AddSubgroup.index_ker, characterPointMap_kernel_card K h2] at hdom
  have hcod := (characterPointMap (A := Additive Kˣ)).range.index_mul_card
  have hc := characterPoint_card_eq (A := Additive Kˣ)
  exact mul_right_cancel₀ Nat.card_pos.ne' (hcod.trans (hc.symm.trans hdom.symm))

theorem finite_characterPointMap_not_surjective (h2 : (2 : K) ≠ 0) :
    ¬Function.Surjective (characterPointMap (A := Additive Kˣ)) := by
  intro h
  have hi := finite_characterPointMap_index K h2
  rw [AddMonoidHom.range_eq_top.mpr h] at hi
  simp at hi

omit [Finite K] in
theorem diagonalCharacterMap_range :
    (diagonalCharacterMap K).range =
      (characterPointMap (A := Additive Kˣ)).toMultiplicative.range := by
  ext t
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨(characterDiagonalEquiv K).symm g, rfl⟩
  · rintro ⟨t, rfl⟩
    refine ⟨characterDiagonalEquiv K t, ?_⟩
    change Multiplicative.ofAdd (characterPointMap
      ((characterDiagonalEquiv K).symm (characterDiagonalEquiv K t)).toAdd) = _
    rw [MulEquiv.symm_apply_apply]
    rfl

def diagonalCharacterImage : Subgroup (Multiplicative (ECharacterTorus K)) :=
  (diagonalCharacterMap K).range

theorem finite_diagonalCharacterMap_index (h2 : (2 : K) ≠ 0) :
    (diagonalCharacterImage K).index = 2 := by
  rw [diagonalCharacterImage, diagonalCharacterMap_range, MonoidHom.coe_toMultiplicative_range,
    AddSubgroup.index_toSubgroup]
  exact finite_characterPointMap_index K h2

theorem finite_diagonalCharacterMap_not_surjective (h2 : (2 : K) ≠ 0) :
    ¬Function.Surjective (diagonalCharacterMap K) := by
  intro h
  have hi := finite_diagonalCharacterMap_index K h2
  have hr : diagonalCharacterImage K = ⊤ := MonoidHom.range_eq_top.mpr h
  rw [hr] at hi
  simp at hi

end Feit.E7CoordinateLattice
