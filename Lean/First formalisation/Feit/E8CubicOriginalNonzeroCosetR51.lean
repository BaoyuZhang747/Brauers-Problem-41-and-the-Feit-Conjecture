import Feit.E8CubicOriginalFiniteLocalConsequencesR51

/-! The exceptional-seven argument needs a nonzero-value class, not an
arbitrary coset centralizer. Replace the irrelevant zero-value denominators
by one, then reuse the retained denominator-clearing theorem. The finite
root-fixing hypothesis matches the actual finite CRT lift exactly. -/
noncomputable section
open scoped BigOperators Classical
set_option Elab.async false
namespace Feit.E8CubicOriginalNonzeroCosetR51
open CyclotomicCharacterResidueR12 CosetConjugacyAverageR12

variable {A : Type*} [Group A] [Finite A]

theorem original_nonzero_centralizer_of_residue
    (N : Subgroup A) [N.Normal] (X : Irr A)
    (hX : ∃ theta : Irr N, ∀ n : N, X n.val = theta n) (g : A)
    (p : ℕ) (hp : p.Prime) {k : Type*} [Field k] [CharP k p]
    (f : Integers →+* k)
    (hzero : ∀ h : Coset N g, f (value X.realization h.val) = 0) :
    ∃ h : A, h * g⁻¹ ∈ N ∧ X h ≠ 0 ∧ p ∣ Nat.card (centralizer N h) := by
  letI : Fintype (MulAction.orbitRel.Quotient N (Coset N g)) := Fintype.ofFinite _
  let Q := MulAction.orbitRel.Quotient N (Coset N g)
  let d (q : Q) := if X q.out.val = 0 then 1 else Nat.card (centralizer N q.out.val)
  have hd (q : Q) : 0 < d q := by
    dsimp only [d]
    split_ifs
    · exact Nat.zero_lt_one
    · exact centralizer_card_pos N q.out.val
  have hinv (h : A) : X h⁻¹ = star (X h) := by
    have hi := ComplexCharacterConjugation.character_inv X.realization.representation h
    change X.realization.character h⁻¹ = star (X.realization.character h) at hi
    simpa only [Irr.realization_character] using hi
  have hnorm : ∑ q : Q,
      complexMap (value X.realization q.out.val) *
      complexMap (value X.realization q.out.val⁻¹) / (d q : ℂ) = 1 := by
    calc
      _ = ∑ q : Q, X q.out.val * star (X q.out.val) /
          (Nat.card (centralizer N q.out.val) : ℂ) := by
        apply Finset.sum_congr rfl
        intro q _
        by_cases hz : X q.out.val = 0
        · simp only [value_complex, Irr.realization_character, hz, zero_mul, zero_div]
        · simp only [d, if_neg hz, value_complex, Irr.realization_character, hinv]
      _ = 1 := CubicCosetNormR12.sum_on_classes N X hX g
  obtain ⟨q, hq⟩ := ResidueNormDenominatorsR12.exists_denominator_dvd
    complexMap (by intro a b h; apply Subtype.ext; apply Subtype.ext; exact h) f p
    (fun q : Q => value X.realization q.out.val)
    (fun q : Q => value X.realization q.out.val⁻¹) d hd hnorm
    (fun q => hzero q.out)
  have hne : X q.out.val ≠ 0 := by
    intro hz
    have hbad : p ∣ 1 := by simpa only [d, if_pos hz] using hq
    exact hp.not_dvd_one hbad
  exact ⟨q.out.val, q.out.property, hne, by simpa only [d, if_neg hne] using hq⟩

/-- A nontrivial cubic twist from the SAME finite local lift forces a
nonzero class with a p-divisible original normal centralizer. -/
theorem original_nonzero_centralizer_finite_cubic
    (N : Subgroup A) [N.Normal] (X : Irr A)
    (hX : ∃ theta : Irr N, ∀ n : N, X n.val = theta n) (g : A)
    (p : ℕ) (hp : p.Prime) (hpthree : p ≠ 3)
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hfix : ∀ z : cyclotomicClosure,
      z ^ ordCompl[p] (Monoid.exponent A) = 1 → sigma z = z)
    (omega : cyclotomicClosure) (hcube : omega ^ 3 = 1) (hne : omega ≠ 1)
    (htwist : ∀ h : Coset N g,
      sigma (characterInField X.realization.character
        (field_le_closure X.realization) h.val) =
      omega * characterInField X.realization.character
        (field_le_closure X.realization) h.val) :
    ∃ h : A, h * g⁻¹ ∈ N ∧ X h ≠ 0 ∧ p ∣ Nat.card (centralizer N h) := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨P, hP, hPo, hchar⟩ := CyclotomicIntegralResidueR12.exists_prime_residue p hp
  letI : P.IsMaximal := hP
  letI : Field (Integers ⧸ P) := Ideal.Quotient.field P
  letI : CharP (Integers ⧸ P) p := hchar
  let f : Integers →+* Integers ⧸ P := Ideal.Quotient.mk P
  have hnot : ¬ p ∣ 3 := by
    intro hd
    rcases (Nat.dvd_prime Nat.prime_three).mp hd with h | h
    · exact hp.ne_one h
    · exact hpthree h
  have hregular : omega ^ (p ^ (3 : ℕ).factorization p) ≠ 1 := by
    simpa only [Nat.factorization_eq_zero_of_not_dvd hnot, pow_zero, pow_one] using hne
  apply original_nonzero_centralizer_of_residue N X hX g p hp f
  intro h
  exact E8CubicOriginalFiniteResidueR51.original_value_residue_zero p f sigma hfix
    X.realization h.val (by decide) omega hcube hregular (htwist h)

end Feit.E8CubicOriginalNonzeroCosetR51
