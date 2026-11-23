import Feit.BrauerRealisation

/-! The SAME nonlinear D4-type source is the literal square-one twist of
an inflated rational coordinate model. Rationality is derived from that
trace formula; no source-field or restriction-field conclusion is an input.
The actual cited D4 model, quotient and trace identification remain explicit. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7A1D6NonlinearSourceFieldR55
open Representation

variable {L H : Type*} [Group L] [Group H] {d : ℕ}
  (psiQ : Representation ℚ H (Fin d → ℚ)) (pi : L →* H)
  (kappa : L →* ℂˣ) (hkappa : ∀ l, kappa l ^ 2 = 1)
  (rho : Representation ℂ L (Fin d → ℂ))
  (htrace : ∀ l, rho.character l = (kappa l : ℂ) *
    (coordinateScalarExtension (algebraMap ℚ ℂ) psiQ).character (pi l))

include hkappa htrace in
/- This is the actual nonlinear source, not a replacement linear character. -/
theorem original_source_field : characterField rho.character = ⊥ := by
  apply le_antisymm _ bot_le
  apply characterField_le_iff.mpr
  intro l
  have hsq : (kappa l : ℂ) ^ 2 = 1 := by
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using
      congrArg (fun z : ℂˣ => (z : ℂ)) (hkappa l)
  have hk : (kappa l : ℂ) ∈ (⊥ : IntermediateField ℚ ℂ) := by
    rcases sq_eq_one_iff.mp hsq with h | h
    · rw [h]
      exact IntermediateField.one_mem _
    · rw [h]
      exact IntermediateField.neg_mem _ (IntermediateField.one_mem _)
  rw [htrace, coordinateScalarExtension_character]
  exact IntermediateField.mul_mem _ hk
    (IntermediateField.mem_bot.mpr ⟨psiQ.character (pi l), rfl⟩)

include hkappa htrace in
/- Restrict the SAME rho to any actual subgroup; irreducibility is a
separate applicability law retained by the nonlinear matched constructor. -/
theorem original_restricted_source_field {M : Type*} [Group M] (i : M →* L) :
    characterField (Representation.character (rho.comp i)) = ⊥ := by
  apply le_antisymm _ bot_le
  exact (characterField_comp_le rho.character i).trans
    (le_of_eq (original_source_field psiQ pi kappa hkappa rho htrace))

end Feit.E7A1D6NonlinearSourceFieldR55
