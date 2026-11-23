import Feit.CentralInertiaInduction

/-! Induction is injective on the actual irreducibles above one central inertia constituent. -/

noncomputable section
namespace Feit.CentralInertiaUniqueness

open Feit.NormalInductionCriterion

variable {G : Type*} [Group G] [Fintype G]
  (H C : Subgroup G) [H.Normal] [C.Normal] (hCH : C ≤ H)
  (hcentral : ∀ c : C, Subgroup.inclusion hCH c ∈ Subgroup.center H)
  (ν : OrdinaryIrreducibleCharacter C)
  (hinertia : ∀ x : G,
    (∀ c : C, ν.character (normalConjugation C x c) = ν.character c) → x ∈ H)

include hcentral hinertia

/-- Equality of induced traces forces equality of the inducing traces.
The scalar constituent separates every conjugator outside its actual inertia
subgroup, so this is proved from normal induction, not added as an input. -/
theorem character_eq_of_induced_eq
    (χ ψ : OrdinaryIrreducibleCharacter H)
    (hχ : ∃ f : Representation.IntertwiningMap ν.representation
      (χ.representation.comp (Subgroup.inclusion hCH)), f ≠ 0)
    (hψ : ∃ f : Representation.IntertwiningMap ν.representation
      (ψ.representation.comp (Subgroup.inclusion hCH)), f ≠ 0)
    (hind : inducedCharacterFunction H χ.character =
      inducedCharacterFunction H ψ.character) : χ.character = ψ.character := by
  obtain ⟨x, hx⟩ := (induced_eq_iff_conjugate H χ ψ).mp hind
  have hd : χ.degree = ψ.degree :=
    OrdinaryIrreducibleCharacter.degree_eq_of_character_eq
      (χ := conjugate H χ x) (ψ := ψ) hx
  have hxH : x ∈ H := by
    apply hinertia x
    intro c
    have ht := congrFun hx (Subgroup.inclusion hCH c)
    change χ.character (Subgroup.inclusion hCH (normalConjugation C x c)) =
      ψ.character (Subgroup.inclusion hCH c) at ht
    rw [character_restriction_eq_degree_mul_of_central_above H C hCH hcentral χ ν hχ,
      character_restriction_eq_degree_mul_of_central_above H C hCH hcentral ψ ν hψ,
      ← hd] at ht
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr χ.degree_pos.ne') ht
  have hinner : (conjugate H χ x).character = χ.character := by
    simpa using conjugate_character_mul_right H χ 1 ⟨x, hxH⟩
  exact hinner.symm.trans hx

end Feit.CentralInertiaUniqueness
