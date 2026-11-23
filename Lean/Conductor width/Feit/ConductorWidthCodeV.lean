import Feit.ConductorWidthCodeGalois

/-! # Exact field width of the actual parity-code character

Each tuple of k values lies in the product field of its k actual labels,
so its degree is at most 2^k. The full field's proved degree supplies the
lower bound. The proved universal Galois-rank bound supplies the upper.
-/

noncomputable section
namespace Feit.ConductorWidth.CodeProduct
open Monomial

universe u
variable {n : ℕ} (A : Fin n → Type u) [∀ i, Group (A i)] [∀ i, Finite (A i)]
  (π : ∀ i, A i →* Multiplicative (ZMod 2))
  (B : Submodule (ZMod 2) (Fin n → ZMod 2))
  (η : ∀ i, OrdinaryIrreducibleCharacter (A i)) (z : Fin n → ℂ)
  (hη : ∀ i, Representation.IsIrreducible ((η i).representation.comp (π i).ker.subtype))
  (hv : ∀ i a, ∃ r : ℚ, (η i).character a = (r : ℂ) * z i ^ ((π i a).toAdd).val)
  (hsq : ∀ i, z i ^ 2 ∈ (⊥ : IntermediateField ℚ ℂ))
  (p : Fin n → ℕ) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
  (hmem : ∀ i, z i ∈ cyclotomicField (p i))
  (hirr : ∀ i, z i ∉ (⊥ : IntermediateField ℚ ℂ))

include hv hsq hp hinj hmem hirr

theorem code_tuple_degree_le {k : ℕ} (g : Fin k → codeSubgroup A π B) :
    Module.finrank ℚ (tupleField (codeOrdinary A π B η hη).character g) ≤ 2 ^ k := by
  classical
  rw [codeOrdinary_character]
  choose r hr using fun j => values_rational_multiple A π B η z hv (g j)
  let v : Fin k → Fin n → ZMod 2 := fun j => (label A π B (g j)).toAdd.val
  let D := Submodule.span (ZMod 2) (Set.range v)
  let F : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ
    (Set.range fun b : D => binaryProduct z b.val)
  have hdeg : Module.finrank ℚ F = 2 ^ Module.finrank (ZMod 2) D :=
    degree_productField z p hp hinj hmem hirr D hsq
  letI : FiniteDimensional ℚ F := Module.finite_of_finrank_pos (by
    rw [hdeg]
    exact pow_pos (by decide : 0 < (2 : ℕ)) _)
  have hle : tupleField (codeRepresentation A π B η).character g ≤ F := by
    apply characterField_le_iff.mpr
    intro j
    change (codeRepresentation A π B η).character (g j) ∈ F
    rw [hr j]
    apply F.mul_mem (F.algebraMap_mem (r j))
    exact IntermediateField.subset_adjoin ℚ _
      ⟨⟨v j, Submodule.subset_span ⟨j, rfl⟩⟩, rfl⟩
  have hdim : Module.finrank (ZMod 2) D ≤ k := by
    simpa only [D, Set.finrank, Fintype.card_fin] using
      (finrank_range_le_card (R := ZMod 2) v)
  calc
    Module.finrank ℚ (tupleField (codeRepresentation A π B η).character g) ≤
        Module.finrank ℚ F := IntermediateField.finrank_le_of_le_right hle
    _ = 2 ^ Module.finrank (ZMod 2) D := hdeg
    _ ≤ 2 ^ k := (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mpr hdim

theorem code_fieldWidth
    (ho : ∀ i, ∃ a : A i, π i a = Multiplicative.ofAdd (1 : ZMod 2) ∧
      (η i).character a ≠ 0) :
    fieldWidth (codeOrdinary A π B η hη).character = Module.finrank (ZMod 2) B := by
  apply le_antisymm
  · exact (Feit.ConductorWidthTrace.fieldWidth_le_galoisGeneratorNumber
      (codeOrdinary A π B η hη)).trans_eq
      (code_galois_rank A π B η z hη hv ho hsq p hp hinj hmem hirr)
  · obtain ⟨g, hg⟩ := fieldWidth_attained (codeOrdinary A π B η hη).character
    have h := code_tuple_degree_le A π B η z hη hv hsq p hp hinj hmem hirr g
    rw [hg] at h
    have hd := code_field_degree A π B η z hη hv ho hsq p hp hinj hmem hirr
    change Module.finrank ℚ (characterField (codeOrdinary A π B η hη).character) = _ at hd
    rw [hd] at h
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp h

end Feit.ConductorWidth.CodeProduct
