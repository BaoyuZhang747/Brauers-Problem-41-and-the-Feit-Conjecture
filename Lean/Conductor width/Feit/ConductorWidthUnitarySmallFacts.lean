import Feit.ConductorWidthUnitarySmallOccurrence
import Feit.ConductorWidthUnitaryRestrictRational
import Feit.ConductorWidthUnitarySimple
import Feit.ConductorWidthUnitaryPrimitive
import Feit.ConductorWidthSimpleFaithful

/-! The constructed small SU3 character is rational-valued, faithful and
primitive, unconditionally for the manuscript primes. The actual character
is the selected central component of the genuine finite-coordinate Weil
representation, restricted along the literal SU3 inclusion. -/

noncomputable section
namespace Feit.ConductorWidthUnitary

variable (q : ℕ) [Fact q.Prime] (hq : Admissible q)

theorem smallSU_rational :
    ∀ s, ∃ r : ℚ, (smallSUCharacter q hq).character s = (r : ℂ) :=
  (small_weil_constituent_rational q hq (smallSUCharacter q hq)
    (smallSUCharacter_degree q hq) (smallSU_occurs q hq) (smallSU_unique_degree q hq)).1

theorem smallSU_field : (smallSUCharacter q hq).field = ⊥ :=
  (small_weil_constituent_rational q hq (smallSUCharacter q hq)
    (smallSUCharacter_degree q hq) (smallSU_occurs q hq) (smallSU_unique_degree q hq)).2

theorem smallSU_nontrivial : (smallSUCharacter q hq).character ≠ fun _ => 1 := by
  intro he
  have h := congrFun he 1
  rw [OrdinaryIrreducibleCharacter.character_one, smallSUCharacter_degree] at h
  have hn : q * (q - 1) = 1 := by exact_mod_cast h
  have hq3 := admissible_ge_three hq
  have heq := Nat.sub_add_cancel (show 1 ≤ q by omega)
  nlinarith

theorem smallSU_faithful : Function.Injective (smallSUCharacter q hq).representation := by
  letI := specialUnitary_simple q hq
  exact ConductorWidth.simple_irreducible_faithful_of_nontrivial _ (smallSU_nontrivial q hq)

theorem smallSU_primitive : (smallSUCharacter q hq).IsPrimitive := by
  letI := specialUnitary_simple q hq
  exact primitive_of_simple q hq _ (smallSUCharacter_degree q hq)

theorem smallSU_character_properties :
    (smallSUCharacter q hq).degree = q * (q - 1) ∧
    (∀ s, ∃ r : ℚ, (smallSUCharacter q hq).character s = (r : ℂ)) ∧
    (smallSUCharacter q hq).field = ⊥ ∧
    Function.Injective (smallSUCharacter q hq).representation ∧
    (smallSUCharacter q hq).IsPrimitive :=
  ⟨smallSUCharacter_degree q hq, smallSU_rational q hq, smallSU_field q hq,
    smallSU_faithful q hq, smallSU_primitive q hq⟩

end Feit.ConductorWidthUnitary
