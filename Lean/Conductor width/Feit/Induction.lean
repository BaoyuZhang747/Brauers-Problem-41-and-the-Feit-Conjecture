import Feit.Ordinary
import Mathlib.Algebra.BigOperators.Group.Finset.Defs

/-!
# Ordinary character induction and primitive characters

The literal ordinary induced-character formula used in round08
`parts/elementary.tex`, `elem:descent`. The field-containment statement is proved
from finite sums and closure of an intermediate field under rational scalars.
-/

noncomputable section

namespace Feit

universe u

open scoped BigOperators

/-- A summand in the ordinary induction formula, with zero off the subgroup. -/
def inductionSummand {G : Type u} [Group G] (H : Subgroup G)
    (ψ : H → ℂ) (g x : G) : ℂ := by
  classical
  exact if hx : x⁻¹ * g * x ∈ H then ψ ⟨x⁻¹ * g * x, hx⟩ else 0

/-- The ordinary class-function induction formula `|H|⁻¹ ∑ x, ψ(x⁻¹gx)`,
where summands with `x⁻¹gx ∉ H` are zero. -/
def inducedCharacterFunction {G : Type u} [Group G] [Finite G]
    (H : Subgroup G) (ψ : H → ℂ) : G → ℂ := by
  classical
  letI : Fintype G := Fintype.ofFinite G
  exact fun g => (Nat.card H : ℂ)⁻¹ * ∑ x : G, inductionSummand H ψ g x

theorem induction_denominator_ne_zero {G : Type u} [Group G] [Finite G]
    (H : Subgroup G) : (Nat.card H : ℂ) ≠ 0 := by
  exact Nat.cast_ne_zero.mpr (Nat.card_pos : 0 < Nat.card H).ne'

theorem inductionSummand_mem_characterField {G : Type u} [Group G]
    (H : Subgroup G) (ψ : H → ℂ) (g x : G) :
    inductionSummand H ψ g x ∈ characterField ψ := by
  classical
  unfold inductionSummand
  split_ifs with hx
  · exact mem_characterField ψ ⟨x⁻¹ * g * x, hx⟩
  · exact (characterField ψ).zero_mem

/-- Each induced value lies in the inducing value field. -/
theorem inducedCharacterFunction_mem_characterField
    {G : Type u} [Group G] [Finite G]
    (H : Subgroup G) (ψ : H → ℂ) (g : G) :
    inducedCharacterFunction H ψ g ∈ characterField ψ := by
  classical
  letI : Fintype G := Fintype.ofFinite G
  unfold inducedCharacterFunction
  apply (characterField ψ).mul_mem
  · exact (characterField ψ).inv_mem ((characterField ψ).natCast_mem (Nat.card H))
  · exact (characterField ψ).sum_mem fun x _ =>
      inductionSummand_mem_characterField H ψ g x

/-- Ordinary induction cannot enlarge the field of character values. -/
theorem characterField_induced_le {G : Type u} [Group G] [Finite G]
    (H : Subgroup G) (ψ : H → ℂ) :
    characterField (inducedCharacterFunction H ψ) ≤ characterField ψ :=
  characterField_le_iff.mpr (inducedCharacterFunction_mem_characterField H ψ)

namespace OrdinaryIrreducibleCharacter

variable {G : Type u} [Group G] [Finite G]

/-- An ordinary irreducible character is primitive when it is not the ordinary
induction of an irreducible character of any proper subgroup. Equality is
literal equality of the trace character with the ordinary induction formula. -/
def IsPrimitive (χ : OrdinaryIrreducibleCharacter G) : Prop :=
  ¬ ∃ H : Subgroup G, H ≠ ⊤ ∧
    ∃ ψ : OrdinaryIrreducibleCharacter H,
      χ.character = inducedCharacterFunction H ψ.character

theorem not_isPrimitive_iff (χ : OrdinaryIrreducibleCharacter G) :
    ¬ χ.IsPrimitive ↔
      ∃ H : Subgroup G, H ≠ ⊤ ∧
        ∃ ψ : OrdinaryIrreducibleCharacter H,
          χ.character = inducedCharacterFunction H ψ.character := by
  classical
  simp only [IsPrimitive, not_not]

theorem field_le_of_induced (χ : OrdinaryIrreducibleCharacter G)
    (H : Subgroup G) (ψ : OrdinaryIrreducibleCharacter H)
    (h : χ.character = inducedCharacterFunction H ψ.character) :
    χ.field ≤ ψ.field := by
  change characterField χ.character ≤ characterField ψ.character
  rw [h]
  exact characterField_induced_le H ψ.character

end OrdinaryIrreducibleCharacter

end Feit
