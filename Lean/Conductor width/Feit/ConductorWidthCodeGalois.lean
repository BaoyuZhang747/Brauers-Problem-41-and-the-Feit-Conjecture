import Feit.ConductorWidthCodeDegree
import Feit.ConductorWidthCodeField
import Feit.ConductorWidthBinaryRank
import Feit.ConductorWidthTraceUniversal

/-! # Actual character-field degree and Galois rank of the code construction -/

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
  (ho : ∀ i, ∃ a : A i, π i a = Multiplicative.ofAdd (1 : ZMod 2) ∧ (η i).character a ≠ 0)
  (hsq : ∀ i, z i ^ 2 ∈ (⊥ : IntermediateField ℚ ℂ))

include hv ho hsq

theorem code_galois_sq
    (σ : (codeOrdinary A π B η hη).field ≃ₐ[ℚ] (codeOrdinary A π B η hη).field) :
    σ ^ 2 = 1 := by
  have hF := codeOrdinary_characterField A π B η z hη hv ho
  apply AlgEquiv.coe_toAlgHom_injective
  apply IntermediateField.algHom_ext_of_eq_adjoin ℚ hF
  rintro x ⟨b, rfl⟩
  let F := (codeOrdinary A π B η hη).field
  let a : F := ⟨binaryProduct z b.val,
    hF.ge (IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self b))⟩
  have ha2 : a ^ 2 ∈ (⊥ : IntermediateField ℚ F) := by
    have h := Feit.ConductorWidthBinaryField.product_sq_mem_bot z hsq b.val
    obtain ⟨r, hr⟩ := IntermediateField.mem_bot.mp h
    exact IntermediateField.mem_bot.mpr ⟨r, Subtype.ext hr⟩
  change σ (σ a) = a
  rcases Feit.ConductorWidthSquareSigns.apply_eq_or_eq_neg ha2 σ with h | h
  · rw [h, h]
  · rw [h, map_neg, h, neg_neg]

variable (p : Fin n → ℕ) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
  (hmem : ∀ i, z i ∈ cyclotomicField (p i))
  (hirr : ∀ i, z i ∉ (⊥ : IntermediateField ℚ ℂ))

include hp hinj hmem hirr

theorem code_field_degree :
    Module.finrank ℚ (codeOrdinary A π B η hη).field = 2 ^ Module.finrank (ZMod 2) B := by
  change Module.finrank ℚ (characterField (codeOrdinary A π B η hη).character) = _
  rw [codeOrdinary_characterField A π B η z hη hv ho]
  exact degree_productField z p hp hinj hmem hirr B hsq

open scoped IsMulCommutative in
theorem code_galois_rank :
    Feit.ConductorWidthTrace.galoisGeneratorNumber (codeOrdinary A π B η hη) =
      Module.finrank (ZMod 2) B := by
  let χ := codeOrdinary A π B η hη
  letI := field_finiteDimensional χ.hasCyclotomicConductor
  letI := field_isAbelianGalois χ.hasCyclotomicConductor
  change Group.rank (χ.field ≃ₐ[ℚ] χ.field) = _
  apply Code.elementary_rank_of_card _ (code_galois_sq A π B η z hη hv ho hsq)
  rw [IsGalois.card_aut_eq_finrank]
  exact code_field_degree A π B η z hη hv ho hsq p hp hinj hmem hirr

end Feit.ConductorWidth.CodeProduct
