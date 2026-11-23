import Feit.G2IsolatedJordanAdapterR30

/-! The displayed unitary type-A factor degrees for original isolated F4.
The ordered PAIR distinguishes product labels. Their product need not do so.
These arithmetic proofs supply the internal injectivity gate of the Jordan
adapter; they are not assumed as published character conclusions. -/
set_option Elab.async false
namespace Feit.F4IsolatedFactorDegreesR34

def unitaryA2Degree (q : ℕ) (i : Fin 3) : ℕ :=
  G2IsolatedJordanAdapterR30.unitaryDegree q i

theorem unitaryA2Degree_injective (q : ℕ) (hq : 2 ≤ q) :
    Function.Injective (unitaryA2Degree q) := by
  have hmid : 1 < q * (q - 1) := by
    have hsub : 1 ≤ q - 1 := by omega
    have hm := Nat.mul_le_mul hq hsub
    omega
  have hmidtop : q * (q - 1) < q * q :=
    Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  have hcube : q * q ≤ q ^ 3 := by
    have hm := Nat.mul_le_mul_left (q * q) (show 1 ≤ q by omega)
    simpa only [mul_one, pow_succ, pow_two, pow_zero, one_mul] using hm
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    norm_num [unitaryA2Degree, G2IsolatedJordanAdapterR30.unitaryDegree] at hij ⊢ <;> omega

def unitaryA3Degree (q : ℕ) (i : Fin 5) : ℕ :=
  if i = 0 then 1 else if i = 1 then q * (q ^ 2 - q + 1)
  else if i = 2 then q ^ 2 * (q ^ 2 + 1)
  else if i = 3 then q ^ 3 * (q ^ 2 - q + 1) else q ^ 6

/-- All five unitary A3 degrees are strictly ordered, including q=2. -/
theorem unitaryA3Degree_injective (q : ℕ) (hq : 2 ≤ q) :
    Function.Injective (unitaryA3Degree q) := by
  let a := q ^ 2 - q + 1
  have hqq : q ≤ q ^ 2 := by
    simpa only [mul_one, pow_two] using Nat.mul_le_mul_left q (show 1 ≤ q by omega)
  have ha : a + q = q ^ 2 + 1 := by dsimp [a]; omega
  have hapos : 1 ≤ a := by dsimp [a]; omega
  have hale : a ≤ q ^ 2 := by omega
  have h01 : 1 < q * a := by
    have hm := Nat.mul_le_mul hq hapos
    omega
  have hq2 : q < q ^ 2 := by
    simpa only [mul_one, pow_two] using
      Nat.mul_lt_mul_of_pos_left (show 1 < q by omega) (show 0 < q by omega)
  have h12 : q * a < q ^ 2 * (q ^ 2 + 1) := by
    exact lt_of_le_of_lt (Nat.mul_le_mul_left q (show a ≤ q ^ 2 + 1 by omega))
      (Nat.mul_lt_mul_of_pos_right hq2 (by omega))
  have hq3 : q ^ 2 < q ^ 3 := by
    have hm := Nat.mul_lt_mul_of_pos_left (show 1 < q by omega)
      (show 0 < q ^ 2 by positivity)
    simpa only [mul_one, pow_succ] using hm
  have hqa : q ^ 2 + 1 < q * a := by
    have hm := Nat.mul_le_mul_left (q ^ 2) hq
    have hqa := congrArg (fun z : ℕ => q * z) ha
    nlinarith [hqa]
  have h23 : q ^ 2 * (q ^ 2 + 1) < q ^ 3 * a := by
    have hm := Nat.mul_lt_mul_of_pos_left hqa (show 0 < q ^ 2 by positivity)
    simpa only [pow_succ, mul_assoc] using hm
  have h34 : q ^ 3 * a < q ^ 6 := by
    calc
      q ^ 3 * a ≤ q ^ 3 * q ^ 2 := Nat.mul_le_mul_left _ hale
      _ < q ^ 3 * q ^ 3 := Nat.mul_lt_mul_of_pos_left hq3 (by positivity)
      _ = q ^ 6 := by ring
  dsimp [a] at h01 h12 h23 h34
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    norm_num [unitaryA3Degree, Fin.ext_iff] at hij ⊢ <;> omega

def a1Degree (q : ℕ) (i : Fin 2) : ℕ := if i = 0 then 1 else q

theorem a1Degree_injective (q : ℕ) (hq : 2 ≤ q) :
    Function.Injective (a1Degree q) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> norm_num [a1Degree] at hij ⊢ <;> omega

def orderThreeDegrees (q : ℕ) (i : Fin 3 × Fin 3) : ℕ × ℕ :=
  (unitaryA2Degree q i.1, unitaryA2Degree q i.2)

theorem orderThreeDegrees_injective (q : ℕ) (hq : 2 ≤ q) :
    Function.Injective (orderThreeDegrees q) := by
  intro i j h
  apply Prod.ext
  · exact unitaryA2Degree_injective q hq (congrArg Prod.fst h)
  · exact unitaryA2Degree_injective q hq (congrArg Prod.snd h)

def orderFourDegrees (q : ℕ) (i : Fin 5 × Fin 2) : ℕ × ℕ :=
  (unitaryA3Degree q i.1, a1Degree q i.2)

theorem orderFourDegrees_injective (q : ℕ) (hq : 2 ≤ q) :
    Function.Injective (orderFourDegrees q) := by
  intro i j h
  apply Prod.ext
  · exact unitaryA3Degree_injective q hq (congrArg Prod.fst h)
  · exact a1Degree_injective q hq (congrArg Prod.snd h)

end Feit.F4IsolatedFactorDegreesR34
