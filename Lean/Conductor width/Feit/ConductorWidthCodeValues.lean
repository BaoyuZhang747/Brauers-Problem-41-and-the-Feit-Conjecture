import Feit.ConductorWidthCodeTensor
import Feit.ConductorWidthMonomialConductor

/-! # Actual values and cyclic values of the parity-code restriction

Coordinate coset-value facts are explicit intermediate inputs for the
unitary lane. All product, occurrence, and power conclusions are proved.
This module alone is not an unconditional unitary input certificate.
-/

noncomputable section
namespace Feit.ConductorWidth.CodeProduct
open scoped BigOperators
open Monomial

universe u
variable {n : ℕ} (A : Fin n → Type u) [∀ i, Group (A i)] [∀ i, Finite (A i)]
  (π : ∀ i, A i →* Multiplicative (ZMod 2))
  (B : Submodule (ZMod 2) (Fin n → ZMod 2))
  (η : ∀ i, OrdinaryIrreducibleCharacter (A i)) (z : Fin n → ℂ)
  (hv : ∀ i a, ∃ r : ℚ, (η i).character a =
    (r : ℂ) * z i ^ ((π i a).toAdd).val)

include hv

theorem values_rational_multiple (g : codeSubgroup A π B) :
    ∃ r : ℚ, (codeRepresentation A π B η).character g =
      (r : ℂ) * binaryProduct z (label A π B g).toAdd.val := by
  choose r hr using fun i => hv i (g.val i)
  refine ⟨∏ i, r i, ?_⟩
  rw [codeRepresentation_character]
  simp_rw [hr]
  rw [Finset.prod_mul_distrib]
  simp only [Rat.cast_prod, binaryProduct, label_apply]

theorem each_label_nonzero
    (ho : ∀ i, ∃ a : A i, π i a = Multiplicative.ofAdd (1 : ZMod 2) ∧
      (η i).character a ≠ 0) (b : B) :
    ∃ g : codeSubgroup A π B, label A π B g = Multiplicative.ofAdd b ∧
      ∃ r : ℚ, r ≠ 0 ∧ (codeRepresentation A π B η).character g =
        (r : ℂ) * binaryProduct z b.val := by
  have hc : ∀ i, ∃ a : A i, π i a = Multiplicative.ofAdd (b.val i) ∧
      (η i).character a ≠ 0 := by
    intro i
    rcases bit_zero_or_one (b.val i) with hi | hi
    · refine ⟨1, ?_, ?_⟩
      · simp [hi]
      · rw [OrdinaryIrreducibleCharacter.character_one]
        exact Nat.cast_ne_zero.mpr (η i).degree_pos.ne'
    · simpa only [hi] using ho i
  choose a ha hna using hc
  have haB : a ∈ codeSubgroup A π B := by
    change (fun i => (π i (a i)).toAdd) ∈ B
    simp only [ha]
    exact b.property
  let g : codeSubgroup A π B := ⟨a, haB⟩
  have hg : label A π B g = Multiplicative.ofAdd b := by
    apply congrArg Multiplicative.ofAdd
    apply Subtype.ext
    funext i
    exact congrArg Multiplicative.toAdd (ha i)
  obtain ⟨r, hr⟩ := values_rational_multiple A π B η z hv g
  have hgn : (codeRepresentation A π B η).character g ≠ 0 := by
    rw [codeRepresentation_character]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => hna i)
  refine ⟨g, hg, r, ?_, ?_⟩
  · intro hz
    apply hgn
    simp only [hz, Rat.cast_zero, zero_mul] at hr
    exact hr
  · rw [hg] at hr
    exact hr

theorem cyclic_values_field (g : codeSubgroup A π B) :
    cyclicValueField (codeRepresentation A π B η).character g ≤
      IntermediateField.adjoin ℚ {binaryProduct z (label A π B g).toAdd.val} := by
  apply characterField_le_iff.mpr
  intro j
  obtain ⟨r, hr⟩ := values_rational_multiple A π B η z hv (g ^ j)
  change (codeRepresentation A π B η).character (g ^ j) ∈ _
  rw [hr]
  rcases label_zpow_cases A π B g j with hj | hj
  · rw [hj]
    simpa [binaryProduct] using
      (IntermediateField.adjoin ℚ {binaryProduct z (label A π B g).toAdd.val}).algebraMap_mem r
  · rw [hj]
    exact mul_mem
      ((IntermediateField.adjoin ℚ {binaryProduct z (label A π B g).toAdd.val}).algebraMap_mem r)
      (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _))

theorem each_label_valueField
    (ho : ∀ i, ∃ a : A i, π i a = Multiplicative.ofAdd (1 : ZMod 2) ∧
      (η i).character a ≠ 0) (b : B) :
    ∃ g : codeSubgroup A π B, label A π B g = Multiplicative.ofAdd b ∧
      valueField (codeRepresentation A π B η).character g =
        IntermediateField.adjoin ℚ {binaryProduct z b.val} := by
  obtain ⟨g, hg, r, hr, hvv⟩ := each_label_nonzero A π B η z hv ho b
  refine ⟨g, hg, ?_⟩
  change IntermediateField.adjoin ℚ {(codeRepresentation A π B η).character g} = _
  rw [hvv]
  exact adjoin_rational_mul r hr _

end Feit.ConductorWidth.CodeProduct
