import Feit.InnerCorrectionPowerR12

/-! Lang surjectivity survives an inner twist of a plain group endomorphism.
Applied to the actual return f^[m] = Int(y) composed with F, this derives
the correction from Lang surjectivity for F, without a model for the twist. -/
noncomputable section
namespace Feit.EndomorphismLangInnerTwistR12
open LangNormCarrier InnerCorrectionPowerR12

variable {X : Type*} [Group X]

theorem inner_lang_surjective (F : X →* X) (p : X)
    (hLang : Function.Surjective (fun x : X => x⁻¹ * F x)) :
    Function.Surjective (fun x : X => x⁻¹ * corrected F p x) := by
  intro a
  obtain ⟨h, hh⟩ := hLang p
  change h⁻¹ * F h = p at hh
  have hf : F h = h * p := by
    calc
      F h = h * (h⁻¹ * F h) := by group
      _ = h * p := by rw [hh]
  obtain ⟨z, hz⟩ := hLang (h * a * h⁻¹)
  change z⁻¹ * F z = h * a * h⁻¹ at hz
  refine ⟨h⁻¹ * z * h, ?_⟩
  change (h⁻¹ * z * h)⁻¹ * (p * F (h⁻¹ * z * h) * p⁻¹) = a
  calc
    (h⁻¹ * z * h)⁻¹ * (p * F (h⁻¹ * z * h) * p⁻¹) =
        h⁻¹ * (z⁻¹ * F z) * h := by
      rw [map_mul, map_mul, map_inv, hf]
      group
    _ = a := by rw [hz]; group

theorem iterate_lang_surjective (f F : X →* X) (y : X) (m : ℕ)
    (hreturn : ∀ x, f^[m] x = y * F x * y⁻¹)
    (hLang : Function.Surjective (fun x : X => x⁻¹ * F x)) :
    Function.Surjective (fun x : X => x⁻¹ * f^[m] x) := by
  intro a
  obtain ⟨x, hx⟩ := inner_lang_surjective F y hLang a
  refine ⟨x, ?_⟩
  change x⁻¹ * f^[m] x = a
  rw [hreturn]
  exact hx

theorem exists_correction_of_lang (f F : X →* X) (y : X) (m : ℕ)
    (hreturn : ∀ x, f^[m] x = y * F x * y⁻¹)
    (hLang : Function.Surjective (fun x : X => x⁻¹ * F x)) :
    ∃ b : X, twistedProduct f b m = y⁻¹ ∧
      (∀ x, (corrected f b)^[m] x = F x) ∧
      Function.Commute (corrected f b) F := by
  exact exists_correction f F y m hreturn
    (iterate_lang_surjective f F y m hreturn hLang)

end Feit.EndomorphismLangInnerTwistR12
