import Feit.MackeyRestriction
import Feit.InducedRepresentation

/-!
# The product Mackey formula needed by manuscript Lemma 4.14

For the literal product `A = N H`, induction from `H` restricts to induction
from `H ∩ N`. Unlike the older normal-inducing-subgroup lemma, this result
does not require `H` to be normal. It proves the finite-sum formula directly.
The extension and coefficient-twist conclusions of `hc:multiplicity-one`
remain separate obligations.
-/

noncomputable section
namespace Feit.MultiplicityOneMackeyR6
open scoped BigOperators Classical

variable {A : Type*} [Group A] (H N : Subgroup A)

theorem summand_mul_right (χ : OrdinaryIrreducibleCharacter H) (g x : A) (h : H) :
    inductionSummandOver H χ.character g (x * (h : A)) =
      inductionSummandOver H χ.character g x := by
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
    simpa only [inv_inv] using χ.character_conj t h⁻¹
  · rw [dif_neg hx, dif_neg (fun hy => hx (hm.mp hy))]

theorem summand_subgroup (χ : OrdinaryIrreducibleCharacter H) (n x : N) :
    inductionSummandOver H χ.character (n : A) (x : A) =
      inductionSummandOver (H.subgroupOf N)
        (fun c => χ.character ⟨((c : N) : A), c.property⟩) n x := by
  unfold inductionSummandOver
  by_cases hx : (x : A)⁻¹ * (n : A) * (x : A) ∈ H
  · simp only [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv,
      dif_pos hx]
  · simp only [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv,
      dif_neg hx]

/-- The required Mackey restriction, with the actual subgroup intersection. -/
theorem restrict_induced [Finite A]
    (cover : ∀ a : A, ∃ n : N, ∃ h : H, a = (n : A) * (h : A))
    (χ : OrdinaryIrreducibleCharacter H) (n : N) :
    inducedCharacterFunction H χ.character (n : A) =
      inducedCharacterFunction (H.subgroupOf N)
        (fun c => χ.character ⟨((c : N) : A), c.property⟩) n := by
  let : Fintype A := Fintype.ofFinite A
  have he := MackeyRestriction.sum_product_factorizations H N cover
    (fun x => inductionSummandOver H χ.character (n : A) x)
  simp only [summand_mul_right, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Nat.card_eq_fintype_card, ← Finset.mul_sum] at he
  have hc : (Nat.card (H.subgroupOf N) : ℂ) ≠ 0 := induction_denominator_ne_zero _
  have hh : (Nat.card H : ℂ) ≠ 0 := induction_denominator_ne_zero _
  change inducedCharacterFunctionOver H χ.character (n : A) =
    inducedCharacterFunctionOver (H.subgroupOf N)
      (fun c => χ.character ⟨((c : N) : A), c.property⟩) n
  unfold inducedCharacterFunctionOver
  simp_rw [← summand_subgroup H N χ]
  field_simp
  have he' := he.symm
  simp only [mul_comm] at he' ⊢
  convert he' using 2
  apply Finset.sum_congr
  · ext x; simp
  · intro x _; rfl

end Feit.MultiplicityOneMackeyR6
