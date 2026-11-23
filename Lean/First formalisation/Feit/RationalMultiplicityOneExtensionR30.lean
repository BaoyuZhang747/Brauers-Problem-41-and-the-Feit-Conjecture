import Feit.MultiplicityOneSelectionR6

/-! Rational values of the SAME literal multiplicity-one isotypic character.
This is the central-idempotent step in the order-two isolated G2 argument.
It reuses the constructed isotypic representation, restriction and simplicity.
It asserts rational character values, not a new rational form of the module. -/
noncomputable section
namespace Feit.RationalMultiplicityOneExtensionR30
open scoped Classical BigOperators
open MultiplicityOneSelectionR6

variable {A V : Type} [Group A] [Finite A]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (N : Subgroup A) [N.Normal] (chi : Irr N)
  (hinv : ∀ a : A, ∀ n : N, chi (conjugationAction N a n) = chi n)
  (rho : Representation ℂ A V)
  (hmult : characterInnerProduct (chi : N → ℂ) (rho.character ∘ N.subtype) = 1)

theorem selected_rational
    (hchi : ∀ n : N, ∃ c : ℚ, chi n = (c : ℂ))
    (hrho : ∀ a : A, ∃ c : ℚ, rho.character a = (c : ℂ))
    (a : A) :
    ∃ c : ℚ, (selected N chi hinv rho hmult).character a = (c : ℂ) := by
  let K : IntermediateField ℚ ℂ := ⊥
  have hchiK (n : N) : chi n ∈ K := by
    obtain ⟨c, hc⟩ := hchi n
    rw [hc]
    exact K.algebraMap_mem c
  have hrhoK (x : A) : rho.character x ∈ K := by
    obtain ⟨c, hc⟩ := hrho x
    rw [hc]
    exact K.algebraMap_mem c
  have hv : (selected N chi hinv rho hmult).character a ∈ K := by
    rw [selected_formula]
    apply K.mul_mem
    · exact K.div_mem (hchiK 1) (K.natCast_mem _)
    · apply K.sum_mem
      intro n _
      exact K.mul_mem (hchiK n⁻¹) (hrhoK (a * n))
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hv
  exact ⟨c, by simpa using hc.symm⟩

end Feit.RationalMultiplicityOneExtensionR30
