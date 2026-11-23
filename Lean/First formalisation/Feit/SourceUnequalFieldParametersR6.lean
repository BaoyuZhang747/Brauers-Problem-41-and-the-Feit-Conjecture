import Feit.SourceUniformScalarArithmeticR6

/-! The original unequal source assumptions q odd and p-coprime k give
the actual two-colour label's 2k-coprimality and exclude q=2. These are
proved from the genuine finite base-field cardinality in its characteristic,
not introduced as additional source hypotheses. -/

noncomputable section
namespace Feit.SourceUnequalFieldParametersR6

variable (F : Type*) [Field F] [Finite F] (hq : Odd (Nat.card F))

include hq in
theorem card_gt_two : 2<Nat.card F := by
  have hcard : 1<Nat.card F := Finite.one_lt_card
  have ho := Nat.odd_iff.mp hq
  omega

variable (L : Type*) [Field L] [Algebra F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]

include hq L in
theorem characteristic_ne_two : p≠2 := by
  intro hp
  have hd : p∣Nat.card F := (CharP.cast_eq_zero_iff L p (Nat.card F)).mp
    (ScalarTorusCardinalityR3.card_cast_zero L F)
  rw [hp] at hd
  have ho := Nat.odd_iff.mp hq
  have he := Nat.mod_eq_zero_of_dvd hd
  omega

include hq L in
theorem two_mul_coprime (k : ℕ) (hkp : k.Coprime p) : (2*k).Coprime p := by
  have hp : Odd p := (Fact.out : p.Prime).odd_of_ne_two
    (characteristic_ne_two F hq L p)
  exact hp.coprime_two_left.mul_left hkp

end Feit.SourceUnequalFieldParametersR6
