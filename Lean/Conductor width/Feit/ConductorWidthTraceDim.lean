import Feit.ConductorWidthMonomialDegree
import Feit.ConductorWidthMonomialCharacterField
import Feit.ConductorWidthBasic

/-! # A tuple of n actual values generates a field of degree at most 2^n

Use each value's proved rational-times-Gauss-product expression. Its labels
span a binary subcode of dimension at most n, and the tuple field lies in
that subcode's actual Gauss-product field. The latter has the proved exact
degree, so this argument requires no assumed multiquadratic model.
-/

noncomputable section
namespace Feit.ConductorWidth.Monomial

open scoped BigOperators Function

variable {I : Type*} [Fintype I] [DecidableEq I] (p : I → ℕ)
  [∀ i, Fact (p i).Prime] [NeZero (∏ i, p i)]
  (hcop : Pairwise (Nat.Coprime on p)) (B : Submodule Code.F₂ (I → Code.F₂))

include hcop

theorem primeCode_tuple_degree_le (hodd : ∀ i, p i ≠ 2) {n : ℕ}
    (g : Fin n → primeCodeGroup p B) :
    Module.finrank ℚ (tupleField (primeCodeCharacter p B) g) ≤ 2 ^ n := by
  classical
  choose s r hr using fun j => every_character_value p hcop B hodd (g j)
  let v : Fin n → I → ZMod 2 := fun j => (s j).toAdd
  let D := Submodule.span (ZMod 2) (Set.range v)
  let F : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ
    (Set.range fun b : D => binaryProduct (gaussFactor p hcop) (b : I → ZMod 2))
  have hdeg : Module.finrank ℚ F = 2 ^ Module.finrank (ZMod 2) D :=
    degree_gaussProductField p hcop D hodd
  letI : FiniteDimensional ℚ F := Module.finite_of_finrank_pos (by
    rw [hdeg]
    exact pow_pos (by decide : 0 < (2 : ℕ)) _)
  have hle : tupleField (primeCodeCharacter p B) g ≤ F := by
    apply characterField_le_iff.mpr
    intro j
    change primeCodeCharacter p B (g j) ∈ F
    rw [hr j]
    apply F.mul_mem (F.algebraMap_mem (r j))
    exact IntermediateField.subset_adjoin ℚ _
      ⟨⟨v j, Submodule.subset_span ⟨j, rfl⟩⟩, rfl⟩
  have hdim : Module.finrank (ZMod 2) D ≤ n := by
    simpa only [D, Set.finrank, Fintype.card_fin] using
      (finrank_range_le_card (R := ZMod 2) v)
  calc
    Module.finrank ℚ (tupleField (primeCodeCharacter p B) g) ≤ Module.finrank ℚ F :=
      IntermediateField.finrank_le_of_le_right hle
    _ = 2 ^ Module.finrank (ZMod 2) D := hdeg
    _ ≤ 2 ^ n := (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mpr hdim

theorem primeCode_characterField_degree (hodd : ∀ i, p i ≠ 2) :
    Module.finrank ℚ (characterField (primeCodeCharacter p B)) =
      2 ^ Module.finrank (ZMod 2) B := by
  rw [primeCode_characterField_eq_gaussProductField p hcop B hodd]
  exact degree_gaussProductField p hcop B hodd

theorem finrank_le_primeCode_fieldWidth (hodd : ∀ i, p i ≠ 2) :
    Module.finrank (ZMod 2) B ≤ fieldWidth (primeCodeCharacter p B) := by
  obtain ⟨g, hg⟩ := fieldWidth_attained (primeCodeCharacter p B)
  have h := primeCode_tuple_degree_le p hcop B hodd g
  rw [hg, primeCode_characterField_degree p hcop B hodd] at h
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp h

end Feit.ConductorWidth.Monomial
