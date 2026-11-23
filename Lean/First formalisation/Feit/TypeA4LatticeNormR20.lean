import Feit.TypeA4LatticeRationalFormR20

/-! Positive definiteness and normalized integer representatives on the actual
A4 weight quotient. These supply the coordinate domain for root enumeration;
no Euclidean lattice identification is assumed. -/
noncomputable section
open scoped BigOperators
namespace Feit.TypeA4LatticeNormR20
open TypeADiagonalLatticesR8 TypeA4LatticeDiscriminantR20
open TypeA4LatticeRationalFormR20

theorem form_eq_zero_iff (x : Character (Fin 5)) :
    form x x = 0 ↔ x = 0 := by
  constructor
  · intro hx
    rw [form_eq_dot] at hx
    have hz := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i (_ : i ∈ Finset.univ) => mul_self_nonneg (center x i))).mp hx
    apply center_injective
    rw [map_zero]
    funext i
    exact mul_self_eq_zero.mp (hz i (Finset.mem_univ i))
  · rintro rfl
    simp [form_eq_dot]

theorem form_positive (x : Character (Fin 5)) (hx : x ≠ 0) :
    0 < form x x := by
  exact lt_of_le_of_ne (form_nonneg x)
    (fun h => hx ((form_eq_zero_iff x).mp h.symm))

/-- Subtracting one constant vector gives a representative whose integer sum
is the canonical residue in the interval from zero to four. -/
theorem normalized_representative (x : Character (Fin 5)) :
    ∃ a : Fin 5 → ℤ, classOf (Fin 5) a = x ∧
      0 ≤ ∑ i, a i ∧ (∑ i, a i) < 5 := by
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk'_surjective (constant (Fin 5)).range x
  let c : ℤ := (∑ i, b i) / 5
  let a : Fin 5 → ℤ := b - constant (Fin 5) c
  have hs : (∑ i, a i) = (∑ i, b i) % 5 := by
    dsimp only [a, constant]
    simp only [Pi.sub_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hm := Int.emod_add_mul_ediv (∑ i, b i) 5
    dsimp only [c]
    omega
  refine ⟨a, ?_, ?_, ?_⟩
  · change classOf (Fin 5) (b - constant (Fin 5) c) = classOf (Fin 5) b
    rw [map_sub, classOf_constant, sub_zero]
  · rw [hs]
    exact Int.emod_nonneg _ (by decide)
  · rw [hs]
    exact Int.emod_lt_of_pos _ (by decide)

end Feit.TypeA4LatticeNormR20
