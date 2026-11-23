import Feit.CyclotomicInertiaPrimeRemoval
import Feit.NumberFieldUnramifiedSubfield

/-! Actual cyclotomic inertia fixedness implies unramifiedness of the fixed
complex subfield. The prime-power part of the ambient index is removed by
the proved inertia fixed-field calculation, and the actual ramification
index descends through the resulting prime-to-p cyclotomic tower. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.CyclotomicInertia
open NumberField IsCyclotomicExtension Ideal

theorem ramificationIdxIn_eq_one_of_le_prime_to_cyclotomic
    (m : ℕ) [NeZero m] (p : ℕ) [Fact p.Prime] (hm : ¬ p ∣ m)
    (C : IntermediateField ℚ ℂ) (hC : C ≤ cyclotomicField m) :
    (Ideal.span {(p : ℤ)}).ramificationIdxIn (𝓞 C) = 1 := by
  let : NumberField (cyclotomicField m) := ⟨⟩
  let : IsAbelianGalois ℚ (cyclotomicField m) :=
    IsCyclotomicExtension.isAbelianGalois {m} ℚ (cyclotomicField m)
  let : (Ideal.span {(p : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime p
  exact NumberFieldUnramifiedSubfield.ramificationIdxIn_eq_one_of_le C
    (cyclotomicField m) hC (Ideal.span {(p : ℤ)})
    (IsCyclotomicExtension.Rat.ramificationIdxIn_eq_of_not_dvd p (cyclotomicField m) hm)

theorem ramificationIdxIn_eq_one_of_inertia_fixes
    (n : ℕ) [NeZero n] (E : IntermediateField ℚ ℂ) [NumberField E]
    [IsCyclotomicExtension {n} ℚ E]
    (p : ℕ) [Fact p.Prime] (P : Ideal (𝓞 E)) [P.IsMaximal]
    [P.LiesOver (Ideal.span {(p : ℤ)})]
    (C : IntermediateField ℚ ℂ) (hCE : C ≤ E)
    (hfix : P.inertia Gal(E/ℚ) ≤ (IntermediateField.restrict hCE).fixingSubgroup) :
    (Ideal.span {(p : ℤ)}).ramificationIdxIn (𝓞 C) = 1 := by
  let : IsAbelianGalois ℚ E := IsCyclotomicExtension.isAbelianGalois {n} ℚ E
  let : (Ideal.span {(p : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime p
  by_cases hpn : p ∣ n
  · obtain ⟨k, m, hm, hn⟩ := Nat.exists_eq_pow_mul_and_not_dvd
      (NeZero.ne n) p (Fact.out : p.Prime).ne_one
    cases k with
    | zero =>
        simp only [pow_zero, one_mul] at hn
        exact False.elim (hm (hn ▸ hpn))
    | succ k =>
        let : NeZero m := ⟨fun hz => hm (hz ▸ dvd_zero p)⟩
        exact ramificationIdxIn_eq_one_of_le_prime_to_cyclotomic m p hm C
          (le_cyclotomicField_of_inertia_fixes n E p P hn hm C hCE hfix)
  · exact NumberFieldUnramifiedSubfield.ramificationIdxIn_eq_one_of_le C E hCE
      (Ideal.span {(p : ℤ)})
      (IsCyclotomicExtension.Rat.ramificationIdxIn_eq_of_not_dvd p E hpn)

end Feit.CyclotomicInertia
