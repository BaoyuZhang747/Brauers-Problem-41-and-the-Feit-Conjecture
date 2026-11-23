import Feit.FiniteTensorDecomposition

/-! Exact factor recovery from an external product character identity.
The possibly reducible function in the first factor need not be assumed
irreducible: orthogonality on the other factor determines both factors. -/

noncomputable section
namespace Feit.ConductorWidth
open scoped BigOperators Classical

theorem inner_ordinary_eq_ite {H : Type*} [Group H] [Finite H]
    (χ ψ : OrdinaryIrreducibleCharacter H) :
    characterInnerProduct ψ.character χ.character =
      if χ.character = ψ.character then (1 : ℂ) else 0 := by
  classical
  letI := Fintype.ofFinite H
  letI : Invertible (Nat.card H : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  letI := χ.irreducible
  letI := ψ.irreducible
  have hi := Representation.char_orthonormal χ.representation ψ.representation
  change characterInnerProduct ψ.character χ.character = _ at hi
  rw [← Feit.character_eq_iff_nonempty_representationEquiv ψ.representation χ.representation] at hi
  by_cases heq : χ.character = ψ.character
  · rw [if_pos heq]
    have hr : ψ.representation.character = χ.representation.character := heq.symm
    rw [if_pos hr] at hi
    exact hi
  · rw [if_neg heq]
    have hr : ψ.representation.character ≠ χ.representation.character := fun h => heq h.symm
    rw [if_neg hr] at hi
    exact hi

theorem inner_scale_right {H : Type*} [Group H] [Finite H]
    (f g : H → ℂ) (c : ℂ) :
    characterInnerProduct f (fun x => c * g x) = c * characterInnerProduct f g := by
  classical
  unfold characterInnerProduct
  simp only [mul_assoc]
  rw [← Finset.mul_sum]
  ring

theorem left_factor_eq_of_product_eq
    {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]
    (χ : OrdinaryIrreducibleCharacter G) (ψ γ : OrdinaryIrreducibleCharacter H)
    (f : G → ℂ)
    (h : ∀ g h, χ.character g * ψ.character h = f g * γ.character h) :
    χ.character = f ∧ ψ.character = γ.character := by
  classical
  have hinner (g : G) : χ.character g =
      f g * characterInnerProduct ψ.character γ.character := by
    have hh := congrArg (characterInnerProduct ψ.character) (funext (h g))
    rw [inner_scale_right, inner_scale_right, inner_ordinary_eq_ite ψ ψ, if_pos rfl, mul_one] at hh
    exact hh
  have heq : γ.character = ψ.character := by
    by_contra hn
    have hh := hinner 1
    rw [inner_ordinary_eq_ite γ ψ, if_neg hn, mul_zero, χ.character_one] at hh
    exact (Nat.cast_ne_zero.mpr χ.degree_pos.ne' : (χ.degree : ℂ) ≠ 0) hh
  refine ⟨funext (fun g => ?_), heq.symm⟩
  have hh := hinner g
  rw [inner_ordinary_eq_ite γ ψ, if_pos heq, mul_one] at hh
  exact hh

end Feit.ConductorWidth
