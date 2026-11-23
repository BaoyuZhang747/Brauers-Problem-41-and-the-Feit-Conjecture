import Feit.ConductorWidthUnitaryNormalGeneration
import Feit.ConductorWidthUnitaryPrimitive
import Mathlib.GroupTheory.IsPerfect

/-! Actual SU3 perfectness and the required degree-q(q-1) primitivity
follow from the proved normal generation, without simplicity as an input. -/

noncomputable section
open scoped Classical commutatorElement
namespace Feit.ConductorWidthUnitary
open ConductorWidthUnitaryHeisenberg
variable (q : ℕ) [Fact q.Prime]

theorem specialUnitary_perfect (hq : Admissible q) : Group.IsPerfect (SU3 q) := by
  have he : ⁅(⟨1, 0, 0⟩ : H q), (⟨0, 1, 0⟩ : H q)⁆ =
      (centralGenerator q).val := by
    rw [commutator_formula]
    simp [centralGenerator]
  have hc : inclusion q hq (centralGenerator q).val ∈ commutator (SU3 q) := by
    rw [← he, map_commutatorElement, commutator_eq_closure]
    exact Subgroup.subset_closure (commutator_mem_commutatorSet _ _)
  have hle : Subgroup.normalClosure
      ({inclusion q hq (centralGenerator q).val} : Set (SU3 q)) ≤ commutator (SU3 q) :=
    Subgroup.normalClosure_le_normal (by simpa using hc)
  rw [central_generator_normalClosure q hq] at hle
  exact ⟨top_unique hle⟩

theorem reversing_perfect (hq : Admissible q) : Group.IsPerfect (reversingSU3 q) := by
  letI := specialUnitary_perfect q hq
  exact Group.IsPerfect.ofSurjective (f := (reversingEquiv q).symm.toMonoidHom)
    (reversingEquiv q).symm.surjective

theorem primitive_of_degree (hq : Admissible q)
    (χ : OrdinaryIrreducibleCharacter (SU3 q))
    (hdegree : χ.degree = q * (q - 1)) : χ.IsPrimitive :=
  primitive_of_central_root_normal_generation q hq
    (central_generator_normalClosure q hq) χ hdegree

end Feit.ConductorWidthUnitary
