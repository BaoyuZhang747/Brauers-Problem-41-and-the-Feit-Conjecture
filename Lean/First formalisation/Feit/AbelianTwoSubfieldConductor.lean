import Feit.AbelianTwoConductorBound
import Feit.NumberFieldUnramifiedSubfield

/-! The same-field arithmetic used for the involution assertion in
`exc:abelian-two-detector`: a quadratic subfield of the prescribed X's
field lies in Q(zeta_(8*r)). Actual unramifiedness is inherited through
the given field inclusion; a different extension character is not chosen. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.AbelianTwoSubfieldConductor
open NumberField

theorem subfield_bound (C F : IntermediateField ℚ ℂ)
    (hF : HasCyclotomicConductor F) (hCF : C ≤ F)
    {a r : ℕ} (hr : 0 < r) (hdegree : Module.finrank ℚ C ∣ 2 ^ a)
    (he : ∀ p : ℕ, p.Prime → p ≠ 2 → ¬ p ∣ r →
      (Ideal.span {(p : ℤ)}).ramificationIdxIn (𝓞 F) = 1) :
    C ≤ cyclotomicField (4 * 2 ^ a * r) := by
  have hC := HasCyclotomicConductor.of_le hCF hF
  obtain ⟨n, hn, hFn⟩ := hF
  letI : NeZero n := ⟨hn.ne'⟩
  letI : FiniteDimensional ℚ F := RelativePrimarySeparation.finite_of_le hFn
  letI : NumberField F := ⟨⟩
  letI : IsAbelianGalois ℚ F := AbelianFieldModularity.subfield_isAbelianGalois hn F hFn
  apply AbelianTwoConductorBound.field_le C hC hr hdegree
  intro p hp hp2 hpr
  letI : Fact p.Prime := ⟨hp⟩
  letI : (Ideal.span {(p : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime p
  exact NumberFieldUnramifiedSubfield.ramificationIdxIn_eq_one_of_le
    C F hCF (Ideal.span {(p : ℤ)}) (he p hp hp2 hpr)

theorem quadratic_subfield (C F : IntermediateField ℚ ℂ)
    (hF : HasCyclotomicConductor F) (hCF : C ≤ F)
    {r : ℕ} (hr : 0 < r) (hdegree : Module.finrank ℚ C ≤ 2)
    (he : ∀ p : ℕ, p.Prime → p ≠ 2 → ¬ p ∣ r →
      (Ideal.span {(p : ℤ)}).ramificationIdxIn (𝓞 F) = 1) :
    C ≤ cyclotomicField (8 * r) := by
  have hC := HasCyclotomicConductor.of_le hCF hF
  obtain ⟨n, hn, hCn⟩ := hC
  letI : NeZero n := ⟨hn.ne'⟩
  letI : FiniteDimensional ℚ C := RelativePrimarySeparation.finite_of_le hCn
  have hpos : 0 < Module.finrank ℚ C := Module.finrank_pos
  have hd : Module.finrank ℚ C ∣ 2 ^ 1 := by
    have hh : Module.finrank ℚ C = 1 ∨ Module.finrank ℚ C = 2 := by omega
    rcases hh with hh | hh <;> simp [hh]
  simpa using subfield_bound C F hF hCF hr hd he

end Feit.AbelianTwoSubfieldConductor
