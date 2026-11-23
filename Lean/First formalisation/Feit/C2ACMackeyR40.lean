import Feit.MultiplicityOneMackeyR6

/-! The single-product Mackey formula for the actual, possibly reducible,
fixed-vector representations used in the four Alvis--Curtis terms. -/
noncomputable section
namespace Feit.C2ACMackeyR40
open scoped BigOperators Classical

variable {A V : Type} [Group A] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] (H N : Subgroup A) (R : Representation ℂ H V)

private theorem summand_mul_right (g x : A) (h : H) :
    inductionSummandOver H R.character g (x * (h : A)) =
      inductionSummandOver H R.character g x := by
  have he : (x * (h : A))⁻¹ * g * (x * (h : A)) =
      (h : A)⁻¹ * (x⁻¹ * g * x) * (h : A) := by group
  have hm : (x * (h : A))⁻¹ * g * (x * (h : A)) ∈ H ↔ x⁻¹ * g * x ∈ H := by
    rw [he]
    constructor
    · intro hx
      have hy := H.mul_mem (H.mul_mem h.property hx) (H.inv_mem h.property)
      simpa [mul_assoc] using hy
    · intro hx
      exact H.mul_mem (H.mul_mem (H.inv_mem h.property) hx) h.property
  unfold inductionSummandOver
  by_cases hx : x⁻¹ * g * x ∈ H
  · rw [dif_pos hx, dif_pos (hm.mpr hx)]
    let t : H := ⟨x⁻¹ * g * x, hx⟩
    have hc : (⟨(x * (h : A))⁻¹ * g * (x * (h : A)), hm.mpr hx⟩ : H) =
        h⁻¹ * t * h := Subtype.ext he
    rw [hc]
    simpa only [inv_inv] using R.char_conj t h⁻¹
  · rw [dif_neg hx, dif_neg (fun hy => hx (hm.mp hy))]

private theorem summand_subgroup (n x : N) :
    inductionSummandOver H R.character (n : A) (x : A) =
      inductionSummandOver (H.subgroupOf N)
        (fun c => R.character ⟨((c : N) : A), c.property⟩) n x := by
  unfold inductionSummandOver
  by_cases hx : (x : A)⁻¹ * (n : A) * (x : A) ∈ H
  · simp only [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv, dif_pos hx]
  · simp only [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv, dif_neg hx]

/-- No irreducibility is required of the actual inducing representation. -/
theorem restrict_induced_representation [Finite A]
    (cover : ∀ a : A, ∃ n : N, ∃ h : H, a = (n : A) * (h : A)) (n : N) :
    inducedCharacterFunction H R.character (n : A) =
      inducedCharacterFunction (H.subgroupOf N)
        (fun c => R.character ⟨((c : N) : A), c.property⟩) n := by
  let : Fintype A := Fintype.ofFinite A
  have he := MackeyRestriction.sum_product_factorizations H N cover
    (fun x => inductionSummandOver H R.character (n : A) x)
  simp only [summand_mul_right, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Nat.card_eq_fintype_card, ← Finset.mul_sum] at he
  have hc : (Nat.card (H.subgroupOf N) : ℂ) ≠ 0 := induction_denominator_ne_zero _
  have hh : (Nat.card H : ℂ) ≠ 0 := induction_denominator_ne_zero _
  change inducedCharacterFunctionOver H R.character (n : A) =
    inducedCharacterFunctionOver (H.subgroupOf N)
      (fun c => R.character ⟨((c : N) : A), c.property⟩) n
  unfold inducedCharacterFunctionOver
  simp_rw [← summand_subgroup H N R]
  field_simp
  have he' := he.symm
  simp only [mul_comm] at he' ⊢
  convert he' using 2
  apply Finset.sum_congr
  · ext x; simp
  · intro x _; rfl

end Feit.C2ACMackeyR40
