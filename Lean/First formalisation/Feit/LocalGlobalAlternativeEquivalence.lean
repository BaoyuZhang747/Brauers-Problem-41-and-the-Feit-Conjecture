import Feit.LocalGlobalSourceAmbient

/-! The split field/local interface has exactly the source's three-way
alternative. L denotes the literal extra local return at a dyadic place. -/

namespace Feit.LocalGlobalSourceAmbient

theorem field_and_local_cases_iff (m : ℕ) (K : IntermediateField ℚ ℂ) (L : Prop) :
    FieldCase m K ∧ (Regular m K ∨ L) ↔
      Odd m ∨ Complex.I ∈ K ∨
        ((∃ r : ℕ, 0 < r ∧ K = cyclotomicField r) ∧ L) := by
  unfold FieldCase Regular
  tauto

end Feit.LocalGlobalSourceAmbient
