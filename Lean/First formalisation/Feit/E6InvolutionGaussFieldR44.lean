import Feit.E8PhaseFieldAttachmentR37
import Feit.E6InvolutionCoefficientChoiceR44

/-! The split E6 lower field in `e6_involution.tex`, lines 230--238.
The precise standard-exponential Gauss evaluation is the established input;
the same positive square root, prime-power field and selected Hecke field
are connected natively. This does not construct the lower subgroup/line. -/
noncomputable section
namespace Feit.E6InvolutionGaussFieldR44

def lowerPeriod (p : ℕ) : ℕ := if p = 3 then 12 else 12 * p

abbrev lowerField (p : ℕ) := cyclotomicField (lowerPeriod p)

theorem four_prime_dvd (p : ℕ) : 4 * p ∣ lowerPeriod p := by
  unfold lowerPeriod
  split_ifs with hp
  · subst p; decide
  · exact ⟨3, by omega⟩

theorem four_dvd (p : ℕ) : 4 ∣ lowerPeriod p := by
  unfold lowerPeriod
  split_ifs
  · decide
  · exact dvd_mul_of_dvd_left (by decide : 4 ∣ 12) p

theorem quadratic_le_lower (p f : ℕ) [NeZero p]
    (heval : let b : ℂ := (2 : ℂ)⁻¹ * ((Finset.Icc 1 (p - 1)).sum
        (fun j => ((CanonicalCyclicExtension.primitiveRoot p : cyclotomicClosure) : ℂ) ^ (j ^ 2)))
      2 * b + 1 = (Real.sqrt p : ℂ) ∨ 2 * b + 1 = Complex.I * (Real.sqrt p : ℂ)) :
    E6FullTwistNormalizationR43.quadraticField (p ^ f) ≤ lowerField p := by
  have hsqrt : (Real.sqrt p : ℂ) ∈ lowerField p :=
    cyclotomicField_le_of_dvd (four_prime_dvd p)
      (E8PhaseFieldAttachmentR37.positive_sqrt_mem_of_standard_evaluation p heval)
  have hi : Complex.I ∈ lowerField p :=
    cyclotomicField_le_of_dvd (four_dvd p)
      (mem_cyclotomicField_of_pow_eq_one Complex.isPrimitiveRoot_I.pow_eq_one)
  have h := (E8PhaseFieldAttachmentR37.quadratic_subfields p f (lowerField p) hsqrt hi).1
  simpa only [E6FullTwistNormalizationR43.quadraticField,
    HeckePrescribedSplittingInputR28.quadraticField, Nat.cast_pow] using h

theorem selected_field_le_lower (p f : ℕ) [NeZero p]
    (mu : PartitionJordanStringsR3.PartitionOf 6)
    (heval : let b : ℂ := (2 : ℂ)⁻¹ * ((Finset.Icc 1 (p - 1)).sum
        (fun j => ((CanonicalCyclicExtension.primitiveRoot p : cyclotomicClosure) : ℂ) ^ (j ^ 2)))
      2 * b + 1 = (Real.sqrt p : ℂ) ∨ 2 * b + 1 = Complex.I * (Real.sqrt p : ℂ)) :
    E6InvolutionCoefficientChoiceR44.coefficientField (p ^ f) mu ≤ lowerField p := by
  unfold E6InvolutionCoefficientChoiceR44.coefficientField
  split_ifs
  · exact quadratic_le_lower p f heval
  · exact bot_le

end Feit.E6InvolutionGaussFieldR44
