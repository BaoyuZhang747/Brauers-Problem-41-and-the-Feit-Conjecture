import Mathlib.Logic.Nonempty

/-! Extract one dependent pair without unfolding any application-specific data. -/
namespace Feit.RetainedDependentWitnessR23

theorem exists_of_nonempty {A : Type*} {B : A → Type*} {P : ∀ a, B a → Prop}
    (h : Nonempty (Σ a, {b : B a // P a b})) : ∃ a b, P a b := by
  obtain ⟨⟨a, ⟨b, hP⟩⟩⟩ := h
  exact ⟨a, b, hP⟩

end Feit.RetainedDependentWitnessR23
