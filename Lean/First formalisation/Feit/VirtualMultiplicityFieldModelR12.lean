import Feit.CharacterFieldDivisibilityR12
import Feit.CharacterFieldAbsoluteModelR12

/-! Actual prescribed-field realization from a signed multiplicity-one
identity. Negative coefficients are retained. No Schur-index, realization,
or injective-map descent conclusion is supplied as an input. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.VirtualMultiplicityFieldModelR12
open Representation CharacterFieldMultiplicityR12 CharacterFieldDivisibilityR12

variable {G J : Type} [Group G] [Fintype G] [Fintype J]
  (k : IntermediateField ℚ ℂ) (χ : Irr G) (hχ : χ.field ≤ k)

include hχ in
theorem exists_model (d : J → ℕ)
    (V : ∀ j, Representation k G (Fin (d j) → k)) (a : J → ℤ)
    (hvirtual : ∑ j, (a j : ℂ) * characterInnerProduct (χ : G → ℂ)
      (coordinateScalarExtension k.subtype (V j)).character = 1) :
    ∃ (n : ℕ) (R : Representation k G (Fin n → k)),
      IsIrreducible R ∧ IsIrreducible (coordinateScalarExtension k.subtype R) ∧
      (coordinateScalarExtension k.subtype R).character = (χ : G → ℂ) := by
  have hv : ∑ j, a j * (multiplicity k χ (V j) : ℤ) = 1 := by
    simp_rw [pairing_eq_multiplicity] at hvirtual
    exact_mod_cast hvirtual
  have hex : ∃ j, multiplicity k χ (V j) ≠ 0 := by
    by_contra hn
    push_neg at hn
    simp only [hn, Int.natCast_zero, mul_zero, Finset.sum_const_zero] at hv
    omega
  obtain ⟨j, hj⟩ := hex
  obtain ⟨n, R, hR, hm⟩ := exists_simple_support k χ (V j) hj
  letI : IsIrreducible R := hR
  have hd : (multiplicity k χ R : ℤ) ∣ 1 := by
    rw [← hv]
    apply Finset.dvd_sum
    intro i _
    have hi : multiplicity k χ R ∣ multiplicity k χ (V i) :=
      simple_multiplicity_dvd k χ hχ R hm (V i)
    have hiz : (multiplicity k χ R : ℤ) ∣ (multiplicity k χ (V i) : ℤ) := by
      exact_mod_cast hi
    exact dvd_mul_of_dvd_right hiz (a i)
  have hdn : multiplicity k χ R ∣ 1 := by exact_mod_cast hd
  have hone : multiplicity k χ R = 1 := Nat.dvd_one.mp hdn
  obtain ⟨habs, hc⟩ := absolutely_irreducible_of_multiplicity_one k χ hχ R hone
  exact ⟨n, R, hR, habs, hc⟩

end Feit.VirtualMultiplicityFieldModelR12
