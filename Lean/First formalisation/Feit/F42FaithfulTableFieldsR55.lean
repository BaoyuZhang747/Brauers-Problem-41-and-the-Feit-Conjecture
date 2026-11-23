import Feit.DoubleCoverQuadraticPeriodR37
import Feit.DoubleCoverPositiveFieldJoinsR37
import Feit.DoubleCoverSmallQuadraticFieldsR36

/-! Exact field-side application for the retained faithful ATLAS rows 96..170
of 2.F4(2). These definitions do not assert that a character has a table row.
That literal character indexing, outer action and extension field dictionary
are separate precise published inputs. The two period equations below are the
already selected 13/17 equations, not field-containment or matching inputs. -/
noncomputable section
set_option Elab.async false
open scoped BigOperators
namespace Feit.F42FaithfulTableFieldsR55

inductive Kind where
  | movedRational | movedSeventeen | fixedRational | fixedNegativeTwo
  | fixedPositiveTwo | fixedRealSixteen | fixedThirteen | outerSix | outerTen
  deriving DecidableEq

/-- The index is the literal ATLAS row number minus 96, not its degree. -/
def rowKind (i : Fin 75) : Kind :=
  match i.val + 96 with
  | 134 | 135 => .movedSeventeen
  | 96 | 101 | 102 | 103 | 115 => .fixedNegativeTwo
  | 118 | 129 | 169 => .fixedRational
  | 154 => .fixedPositiveTwo
  | 167 | 168 => .fixedRealSixteen
  | 170 => .fixedThirteen
  | 158 => .outerSix
  | 110 | 157 => .outerTen
  | _ => .movedRational

def Kind.moved : Kind → Bool
  | .movedRational | .movedSeventeen => true
  | _ => false

def Kind.outer : Kind → Bool
  | .outerSix | .outerTen => true
  | _ => false

def Kind.fixedCarrier : Kind → Bool
  | .fixedRational | .fixedNegativeTwo | .fixedPositiveTwo
  | .fixedRealSixteen | .fixedThirteen => true
  | _ => false

def Kind.order : Kind → ℕ
  | .movedRational | .fixedRational => 1
  | .movedSeventeen => 17
  | .fixedNegativeTwo | .fixedPositiveTwo => 8
  | .fixedRealSixteen => 16
  | .fixedThirteen => 13
  | .outerSix => 12
  | .outerTen => 20

def zeta (n : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)

def originalField : Kind → IntermediateField ℚ ℂ
  | .movedSeventeen => IntermediateField.adjoin ℚ {(Real.sqrt 17 : ℂ)}
  | .fixedRealSixteen => IntermediateField.adjoin ℚ {(Real.sqrt 2 : ℂ)}
  | _ => ⊥

def extensionField : Kind → IntermediateField ℚ ℂ
  | .fixedNegativeTwo => IntermediateField.adjoin ℚ {Complex.I * (Real.sqrt 2 : ℂ)}
  | .fixedPositiveTwo => IntermediateField.adjoin ℚ {(Real.sqrt 2 : ℂ)}
  | .fixedRealSixteen => IntermediateField.adjoin ℚ {zeta 16 + (zeta 16)⁻¹}
  | .fixedThirteen => IntermediateField.adjoin ℚ {(Real.sqrt 13 : ℂ)}
  | .outerSix => IntermediateField.adjoin ℚ {(Real.sqrt 6 : ℂ)}
  | .outerTen => IntermediateField.adjoin ℚ {(Real.sqrt 10 : ℂ)}
  | _ => ⊥

/-- The two exact finite period identities retained in the source allocation. -/
structure PeriodInputs : Prop where
  thirteen : (2 * (∑ k ∈ ({1, 3, 4, 9, 10, 12} : Finset ℕ), zeta 13 ^ k) + 1) ^ 2 = 13
  seventeen : (2 * (∑ k ∈ ({1, 2, 4, 8, 9, 13, 15, 16} : Finset ℕ), zeta 17 ^ k) + 1) ^ 2 = 17

private theorem sqrt_square (n : ℕ) : (Real.sqrt n : ℂ) ^ 2 = n := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  simp only [Complex.ofReal_natCast]

private theorem zeta_power (n : ℕ) (hn : 0 < n) : zeta n ^ n = 1 :=
  (Complex.isPrimitiveRoot_exp n hn.ne').pow_eq_one

theorem order_pos (k : Kind) : 0 < k.order := by cases k <;> decide

theorem moved_odd (k : Kind) (h : k.moved = true) : Odd k.order := by
  cases k <;> simp_all [Kind.moved, Kind.order] <;> decide

/-- Derive the moved-row field bound from its literal field, including 134/135. -/
theorem moved_field_le (P : PeriodInputs) (k : Kind) (h : k.moved = true) :
    originalField k ≤ cyclotomicField k.order := by
  cases k <;> simp only [Kind.moved, Bool.false_eq_true] at h
  · exact bot_le
  · exact DoubleCoverQuadraticPeriodR37.adjoin_le_of_period_square
      17 (zeta 17) (zeta_power 17 (by decide))
      {1, 2, 4, 8, 9, 13, 15, 16} (Real.sqrt 17) (sqrt_square 17) P.seventeen
  all_goals contradiction

/-- Derive the fixed-row extension bound; no rationality of rows 167/168 is used. -/
theorem fixed_field_le (P : PeriodInputs) (k : Kind) (h : k.fixedCarrier = true) :
    extensionField k ≤ cyclotomicField k.order := by
  cases k <;> simp only [Kind.fixedCarrier, Bool.false_eq_true] at h
  · exact bot_le
  · apply DoubleCoverSmallQuadraticFieldsR36.adjoin_sq_neg_two_le_eight
    have hs : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
      simpa only [Nat.cast_ofNat] using sqrt_square 2
    rw [mul_pow, Complex.I_sq, hs]
    norm_num
  · exact DoubleCoverSmallQuadraticFieldsR36.adjoin_sq_two_le_eight _ (sqrt_square 2)
  · exact DoubleCoverPositiveFieldJoinsR37.real_sixteenth_adjoin_le
      (zeta 16) (zeta_power 16 (by decide))
  · exact DoubleCoverQuadraticPeriodR37.adjoin_le_of_period_square
      13 (zeta 13) (zeta_power 13 (by decide))
      {1, 3, 4, 9, 10, 12} (Real.sqrt 13) (sqrt_square 13) P.thirteen
  all_goals contradiction

/-- The outer 24/40 composita are arithmetic consequences of the exact fields. -/
theorem outer_field_join (k : Kind) (h : k.outer = true) :
    cyclotomicField k.order ⊔ extensionField k = cyclotomicField (2 * k.order) := by
  cases k <;> simp only [Kind.outer, Bool.false_eq_true] at h
  · change cyclotomicField 12 ⊔ IntermediateField.adjoin ℚ {(Real.sqrt 6 : ℂ)} =
      cyclotomicField 24
    exact DoubleCoverPositiveFieldJoinsR37.twelve_sup_adjoin_of_sq_six
      (Real.sqrt 6) (by simpa only [Nat.cast_ofNat] using sqrt_square 6)
  · change cyclotomicField 20 ⊔ IntermediateField.adjoin ℚ {(Real.sqrt 10 : ℂ)} =
      cyclotomicField 40
    exact DoubleCoverPositiveFieldJoinsR37.twenty_sup_adjoin_of_sq_ten
      (Real.sqrt 10) (by simpa only [Nat.cast_ofNat] using sqrt_square 10)

end Feit.F42FaithfulTableFieldsR55
