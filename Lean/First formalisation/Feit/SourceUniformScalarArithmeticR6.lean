import Feit.SourceUniformScalarValueR6

/-! Actual finite-field parameters for the normalized source scalar value.
The positive moduli q-1 and q+1, their signs and prime-to-p property, and
the half-term parity condition are derived. Characteristic two is handled
by p-coprime k being odd. No beta value or normalization is supplied. -/

noncomputable section
namespace Feit.SourceUniformScalarArithmeticR6

variable (F : Type*) [Field F] [Finite F]

theorem linear_modulus_pos : 0 < Nat.card F - 1 :=
  Nat.sub_pos_of_lt Finite.one_lt_card

omit [Field F] [Finite F] in
theorem unitary_modulus_pos : 0 < Nat.card F + 1 := Nat.succ_pos _

theorem linear_signed_modulus :
    (Nat.card F : ℤ) - 1 = (1 : ℤ) * ((Nat.card F - 1 : ℕ) : ℤ) := by
  rw [Nat.cast_sub (Nat.le_of_lt (Finite.one_lt_card : 1 < Nat.card F))]
  simp

omit [Field F] [Finite F] in
theorem unitary_signed_modulus :
    -(Nat.card F : ℤ) - 1 = (-1 : ℤ) * ((Nat.card F + 1 : ℕ) : ℤ) := by
  simp only [Nat.cast_add, Nat.cast_one]
  ring

variable (L : Type*) [Field L] [Algebra F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]

include L in
theorem linear_modulus_coprime : (Nat.card F - 1).Coprime p := by
  apply Nat.Coprime.symm
  apply (Fact.out : p.Prime).coprime_iff_not_dvd.mpr
  intro hd
  have hc : ((Nat.card F - 1 : ℕ) : L) = 0 := (CharP.cast_eq_zero_iff L p _).mpr hd
  rw [Nat.cast_sub (Nat.le_of_lt (Finite.one_lt_card : 1 < Nat.card F)),
    Nat.cast_one, ScalarTorusCardinalityR3.card_cast_zero L F, zero_sub] at hc
  exact neg_ne_zero.mpr one_ne_zero hc

include L in
theorem unitary_modulus_coprime : (Nat.card F + 1).Coprime p := by
  apply Nat.Coprime.symm
  apply (Fact.out : p.Prime).coprime_iff_not_dvd.mpr
  intro hd
  have hc : ((Nat.card F + 1 : ℕ) : L) = 0 := (CharP.cast_eq_zero_iff L p _).mpr hd
  rw [Nat.cast_add, Nat.cast_one, ScalarTorusCardinalityR3.card_cast_zero L F, zero_add] at hc
  exact one_ne_zero hc

include L in
theorem modulus_parities (k : ℕ) (hkp : k.Coprime p) :
    (Even (Nat.card F - 1) ∨ Odd k) ∧ (Even (Nat.card F + 1) ∨ Odd k) := by
  by_cases hp : p = 2
  · subst p
    exact ⟨Or.inr hkp.odd_of_right, Or.inr hkp.odd_of_right⟩
  · let : Fintype F := Fintype.ofFinite F
    have hc : ringChar F ≠ 2 := by
      rw [Algebra.ringChar_eq F L, ringChar.eq L p]
      exact hp
    have ho : Nat.card F % 2 = 1 := by
      simpa only [Fintype.card_eq_nat_card] using FiniteField.odd_card_of_char_ne_two hc
    have hq : 1 < Nat.card F := Finite.one_lt_card
    exact ⟨Or.inl (Nat.even_iff.mpr (by omega)), Or.inl (Nat.even_iff.mpr (by omega))⟩

end Feit.SourceUniformScalarArithmeticR6
