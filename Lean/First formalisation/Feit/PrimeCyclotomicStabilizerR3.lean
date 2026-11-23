import Feit.FiniteAdditiveCharacterFieldR2

/-! Exact coefficient stabilizers in the fixed complex field. These lemmas use
the actual primitive exponential root and generated intermediate fields. The
generic value-field hypothesis is auxiliary; source character fields are
constructed separately. No extension of an automorphism is assumed or chosen. -/

noncomputable section
namespace Feit.PrimeCyclotomicStabilizerR3
open FiniteAdditiveCharacterFieldR2

variable (p : ℕ) [Fact p.Prime]

/-- A rational coefficient automorphism fixes the prime cyclotomic field
pointwise exactly when it fixes the actual chosen primitive root. -/
theorem fixes_field_iff_root (σ : ℂ ≃ₐ[ℚ] ℂ) :
    (∀ z ∈ cyclotomicField p, σ z = z) ↔ σ (root p) = root p := by
  rw [cyclotomicField_eq_adjoin_primitiveRoot
    (Fact.out : p.Prime).pos (root_primitive p)]
  simpa only [AlgEquiv.smul_def, Set.mem_singleton_iff, forall_eq] using
    (IntermediateField.forall_mem_adjoin_smul_eq_self_iff
      (F := ℚ) (E := ℂ) (S := {root p}) (M := ℂ ≃ₐ[ℚ] ℂ) σ)

/-- Equality of literal value fields identifies the full coefficient stabilizer. -/
theorem fixes_values_iff_root {G : Type*} (f : G → ℂ)
    (hf : characterField f = cyclotomicField p) (σ : ℂ ≃ₐ[ℚ] ℂ) :
    (∀ g, σ (f g) = f g) ↔ σ (root p) = root p := by
  rw [← fixes_characterField_iff f σ, hf]
  exact fixes_field_iff_root p σ

/-- In particular this computes the stabilizer of the genuine finite-field
trace character, without a nontriviality or value-field premise. -/
theorem traceCharacter_stabilizer (F : Type*) [Field F] [Finite F]
    [Algebra (ZMod p) F] (σ : ℂ ≃ₐ[ℚ] ℂ) :
    (∀ x : F, σ (traceCharacter p F x) = traceCharacter p F x) ↔
      σ (root p) = root p :=
  fixes_values_iff_root p (traceCharacter p F) (traceCharacter_field p F) σ

end Feit.PrimeCyclotomicStabilizerR3
