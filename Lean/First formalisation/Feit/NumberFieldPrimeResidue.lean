import Feit.NumberFieldModularGalois
import Mathlib.NumberTheory.NumberField.Ideal.Basic

/-!
The prime-local coefficient system with the usual arithmetic hypotheses:
the prime of the number field lies over the rational prime `(ell)`. Its
residue field is genuinely finite, and has characteristic `ell`.
-/

noncomputable section
namespace Feit.NumberFieldModularSystem

open NumberField

variable (F : Type*) [Field F] [NumberField F]
  (P : Ideal (𝓞 F)) [P.IsPrime]

theorem residue_finite (hP : P ≠ ⊥) : Finite (residueField F P) := by
  let : P.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hP
  exact Finite.of_equiv (𝓞 F ⧸ P)
    (IsLocalization.AtPrime.equivQuotMaximalIdeal P (localRing F P)).toEquiv

variable {ℓ : ℕ} [P.LiesOver (Ideal.span {(ℓ : ℤ)})]

omit [NumberField F] [P.IsPrime] in
theorem rational_prime_mem : (ℓ : 𝓞 F) ∈ P := by
  have h := (Ideal.mem_of_liesOver P (Ideal.span {(ℓ : ℤ)}) (ℓ : ℤ)).1
    (Ideal.subset_span (Set.mem_singleton (ℓ : ℤ)))
  simpa only [map_natCast] using h

omit [P.IsPrime] in
theorem prime_ne_bot (hℓ : ℓ.Prime) : P ≠ ⊥ := by
  intro hP
  have h := rational_prime_mem F P (ℓ := ℓ)
  rw [hP, Ideal.mem_bot] at h
  exact hℓ.ne_zero (Nat.cast_eq_zero.mp h)

omit [NumberField F] in
theorem characteristic_of_liesOver (hℓ : ℓ.Prime) : CharP (residueField F P) ℓ :=
  residue_characteristic F P hℓ (rational_prime_mem F P)

theorem systemOfLiesOver (hℓ : ℓ.Prime) :
    DVRModularSystem (localRing F P) F (residueField F P) :=
  system F P (prime_ne_bot F P hℓ) hℓ (rational_prime_mem F P)

theorem finite_of_liesOver (hℓ : ℓ.Prime) : Finite (residueField F P) :=
  residue_finite F P (prime_ne_bot F P hℓ)

end Feit.NumberFieldModularSystem
