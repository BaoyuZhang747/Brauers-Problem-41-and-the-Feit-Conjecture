import Feit.ConductorWidthCodeValues
import Feit.ConductorWidthTraceCode

/-! # Exact conductor widths of the actual parity-code character

Every hypothesis is a coordinate group, character, or cyclotomic fact.
The actual product character and its widths are conclusions, not inputs.
Unitary-family proofs must still discharge the coordinate hypotheses.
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
  (p : Fin n → ℕ)

theorem binaryProduct_field_le (hmem : ∀ i, z i ∈ cyclotomicField (p i))
    (b : Fin n → ZMod 2) :
    IntermediateField.adjoin ℚ {binaryProduct z b} ≤
      cyclotomicField (Code.supportProduct p b) := by
  apply IntermediateField.adjoin_le_iff.mpr
  intro x hx
  rcases Set.mem_singleton_iff.mp hx with rfl
  rw [binaryProduct_eq_support]
  apply (cyclotomicField (Code.supportProduct p b)).prod_mem
  intro i hi
  exact cyclotomicField_le_of_dvd (Finset.dvd_prod_of_mem p hi) (hmem i)

theorem binaryProduct_conductor
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hmem : ∀ i, z i ∈ cyclotomicField (p i))
    (hirr : ∀ i, z i ∉ (⊥ : IntermediateField ℚ ℂ)) (b : Fin n → ZMod 2) :
    conductor (IntermediateField.adjoin ℚ {binaryProduct z b}) = Code.supportProduct p b := by
  rw [binaryProduct_eq_support]
  exact ConductorWidthProductConductor.conductor_adjoin_product (binarySupport b) p z
    (fun i _ => hp i) (fun _ _ _ _ he => hinj he) (fun i _ => hmem i) (fun i _ => hirr i)

theorem code_widths
    (hη : ∀ i, Representation.IsIrreducible ((η i).representation.comp (π i).ker.subtype))
    (hv : ∀ i a, ∃ r : ℚ, (η i).character a = (r : ℂ) * z i ^ ((π i a).toAdd).val)
    (ho : ∀ i, ∃ a : A i, π i a = Multiplicative.ofAdd (1 : ZMod 2) ∧
      (η i).character a ≠ 0)
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hmem : ∀ i, z i ∈ cyclotomicField (p i))
    (hirr : ∀ i, z i ∉ (⊥ : IntermediateField ℚ ℂ)) (hB : Code.FullSupport B) :
    characterConductor (codeOrdinary A π B η hη).character = ∏ i, p i ∧
    width (codeOrdinary A π B η hη).character = Code.coveringDimension B ∧
    cyclicWidth (codeOrdinary A π B η hη).character = Code.coveringDimension B := by
  apply Feit.ConductorWidthTraceCode.widths_eq_coveringDimension
    (codeOrdinary A π B η hη) B p hp hinj hB
  · intro g
    refine ⟨(label A π B g).toAdd, ?_⟩
    rw [codeOrdinary_character]
    exact (cyclic_values_field A π B η z hv g).trans (binaryProduct_field_le z p hmem _)
  · intro b
    obtain ⟨g, _, hg⟩ := each_label_valueField A π B η z hv ho b
    refine ⟨g, ?_⟩
    rw [codeOrdinary_character, hg]
    exact binaryProduct_conductor z p hp hinj hmem hirr b.val

end Feit.ConductorWidth.CodeProduct
