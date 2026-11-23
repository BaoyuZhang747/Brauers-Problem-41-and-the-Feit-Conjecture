import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois

/-! A number subfield of an unramified Galois number field is unramified.
This is proved from the actual tower formula for ramification indices. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.NumberFieldUnramifiedSubfield
open NumberField Ideal

variable (F E : Type*) [Field F] [Field E] [NumberField F] [NumberField E]
  [Algebra F E] [IsScalarTower ℚ F E] [IsGalois ℚ F] [IsGalois ℚ E]

theorem ramificationIdxIn_eq_one_of_tower
    (p : Ideal ℤ) [p.IsMaximal] (he : p.ramificationIdxIn (𝓞 E) = 1) :
    p.ramificationIdxIn (𝓞 F) = 1 := by
  let : IsGalois F E := IsGalois.tower_top_of_isGalois ℚ F E
  obtain ⟨P, hP, hPp⟩ := exists_maximal_ideal_liesOver_of_isIntegral p (S := 𝓞 F)
  have hm := ramificationIdxIn_mul_ramificationIdxIn (p := p) P Gal(F/ℚ)
    (𝓞 E) Gal(E/ℚ) Gal(E/F)
  exact Nat.eq_one_of_mul_eq_one_right (hm.trans he)

/-- The same implication for literal complex intermediate fields; the
required finite-dimensional and Galois structures are inherited. -/
theorem ramificationIdxIn_eq_one_of_le
    (C K : IntermediateField ℚ ℂ) [NumberField K] [IsAbelianGalois ℚ K]
    (hCK : C ≤ K) (p : Ideal ℤ) [p.IsMaximal]
    (he : p.ramificationIdxIn (𝓞 K) = 1) :
    p.ramificationIdxIn (𝓞 C) = 1 := by
  let : Algebra C K := (IntermediateField.inclusion hCK).toRingHom.toAlgebra
  let : IsScalarTower ℚ C K := IsScalarTower.of_algHom (IntermediateField.inclusion hCK)
  let : NumberField C := NumberField.of_tower ℚ K C
  let : IsAbelianGalois ℚ C := IsAbelianGalois.tower_bot ℚ C K
  exact ramificationIdxIn_eq_one_of_tower C K p he

end Feit.NumberFieldUnramifiedSubfield
