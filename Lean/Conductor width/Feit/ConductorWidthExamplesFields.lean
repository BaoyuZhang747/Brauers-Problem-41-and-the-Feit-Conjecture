import Feit.ConductorWidthExamplesMain
import Feit.ConductorWidthExamplesQuadratic

/-! The actual character value fields in ex:1407, with the literal
positive square-root field spellings and no table inputs. -/

noncomputable section
open scoped Classical BigOperators
namespace Feit.ConductorWidth.Examples
open ConductorWidthUnitary CodeProduct Monomial

local instance examplesFieldsPrimes (i : Fin 3) : Fact (primes3 i).Prime := ⟨primes3_prime i⟩
theorem three_values_rational_multiple (g : ThreeGroup) :
    ∃ r : ℚ, threeCharacter.character g =
      (r : ℂ) * binaryProduct threeRoots
        (label (fun i => Outer (primes3 i)) (fun i => parity (primes3 i)) threeCode g).toAdd.val := by
  unfold threeCharacter primitiveCodeCharacter
  rw [codeOrdinary_character]
  exact values_rational_multiple (fun i => Outer (primes3 i)) (fun i => parity (primes3 i))
    threeCode (fun i => eta (primes3 i) (primes3_admissible i)) threeRoots
    (fun i => eta_value_parity (primes3 i) (primes3_admissible i)) g

theorem three_each_word_field (b : threeCode) :
    ∃ g : ThreeGroup, valueField threeCharacter.character g =
      IntermediateField.adjoin ℚ {binaryProduct threeRoots b.val} := by
  obtain ⟨g, _, hg⟩ := each_label_valueField (fun i => Outer (primes3 i))
    (fun i => parity (primes3 i)) threeCode
    (fun i => eta (primes3 i) (primes3_admissible i)) threeRoots
    (fun i => eta_value_parity (primes3 i) (primes3_admissible i))
    (fun i => eta_nonzero_odd (primes3 i) (primes3_admissible i)) b
  refine ⟨g, ?_⟩
  unfold threeCharacter primitiveCodeCharacter
  rw [codeOrdinary_character]
  exact hg

theorem three_character_value_fields :
    Set.range (fun g : ThreeGroup => valueField threeCharacter.character g) =
      {⊥, quadraticValueField 21, quadraticValueField 201, quadraticValueField 469} := by
  rw [← three_word_fields]
  apply Set.Subset.antisymm
  · rintro L ⟨g, rfl⟩
    obtain ⟨r, hr⟩ := three_values_rational_multiple g
    by_cases hz : r = 0
    · refine ⟨0, ?_⟩
      change IntermediateField.adjoin ℚ {binaryProduct threeRoots (0 : threeCode).val} =
        IntermediateField.adjoin ℚ {threeCharacter.character g}
      rw [hr, hz, Rat.cast_zero, zero_mul, IntermediateField.adjoin_zero]
      simp [binaryProduct]
    · refine ⟨(label (fun i => Outer (primes3 i)) (fun i => parity (primes3 i)) threeCode g).toAdd, ?_⟩
      change IntermediateField.adjoin ℚ {_} = IntermediateField.adjoin ℚ {threeCharacter.character g}
      rw [hr, adjoin_rational_mul r hz]
  · rintro L ⟨b, rfl⟩
    exact three_each_word_field b

end Feit.ConductorWidth.Examples

