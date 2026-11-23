import Feit.NilpotentGeometricInverseR2
import Mathlib.Tactic.Abel

/-! The mutually inverse algebraic Cayley transforms in
`uniform_staircases.tex65–75`. The coefficients are central scalars whose
sum is one, and nilpotence constructs every required denominator inverse.
No restriction on characteristic or dimension is imposed. -/

noncomputable section
namespace Feit.AllCharacteristicCayleyR2

variable {K A : Type*} [CommRing K] [Ring A] [Algebra K A]

/-- A commuting element also commutes with the genuine inverse of a unit. -/
theorem commute_inverse {x y : A} (h : Commute x y) (hy : IsUnit y) :
    Commute x (Ring.inverse y) := by
  obtain ⟨v, rfl⟩ := hy
  rw [Ring.inverse_unit]
  exact h.units_inv_right

/-- The nilpotent fractional transform underlying both source formulas. -/
def fraction (δ : K) (x : A) : A := x * Ring.inverse (1 + δ • x)

theorem fraction_mul_denominator (δ : K) (x : A) (hx : IsNilpotent x) :
    fraction δ x * (1 + δ • x) = x :=
  Ring.inverse_mul_cancel_right _ _ (hx.smul δ).isUnit_one_add

theorem fraction_nilpotent (δ : K) (x : A) (hx : IsNilpotent x) :
    IsNilpotent (fraction δ x) := by
  have hc : Commute x (1 + δ • x) := by
    apply (Commute.one_right x).add_right
    show x * (δ • x) = (δ • x) * x
    rw [mul_smul_comm, smul_mul_assoc]
  exact (commute_inverse hc (hx.smul δ).isUnit_one_add).isNilpotent_mul_right hx

/-- The opposite-parameter denominator is itself the first denominator's inverse. -/
theorem fraction_opposite_denominator (δ : K) (x : A) (hx : IsNilpotent x) :
    1 - δ • fraction δ x = Ring.inverse (1 + δ • x) := by
  have hd := (hx.smul δ).isUnit_one_add
  have heq : (1 - δ • fraction δ x) * (1 + δ • x) = 1 := by
    rw [sub_mul, one_mul, smul_mul_assoc, fraction_mul_denominator δ x hx]
    exact add_sub_cancel_right 1 (δ • x)
  simpa only [one_mul] using
    (Ring.eq_mul_inverse_iff_mul_eq (1 - δ • fraction δ x) 1 (1 + δ • x) hd).mpr heq

/-- Reversing the scalar parameter reverses the transform on actual nilpotents. -/
theorem fraction_neg_fraction (δ : K) (x : A) (hx : IsNilpotent x) :
    fraction (-δ) (fraction δ x) = x := by
  unfold fraction at ⊢
  change fraction δ x * Ring.inverse (1 + (-δ) • fraction δ x) = x
  rw [neg_smul, ← sub_eq_add_neg, fraction_opposite_denominator δ x hx,
    Ring.inverse_inverse (hx.smul δ).isUnit_one_add]
  exact fraction_mul_denominator δ x hx

/-- The literal forward formula, with ε specialized to δ^q in the manuscript. -/
def cayley (δ ε : K) (u : A) : A :=
  (u - 1) * Ring.inverse (δ • u + ε • (1 : A))

/-- The literal inverse formula. -/
def uncayley (δ ε : K) (x : A) : A :=
  (1 + ε • x) * Ring.inverse (1 - δ • x)

theorem cayley_denominator (δ ε : K) (hsum : δ + ε = 1) (u : A) :
    δ • u + ε • (1 : A) = 1 + δ • (u - 1) := by
  have hs : δ • (1 : A) + ε • (1 : A) = 1 := by
    rw [← add_smul, hsum, one_smul]
  calc
    _ = (δ • (1 : A) + ε • (1 : A)) + (δ • u - δ • (1 : A)) := by abel
    _ = _ := by rw [hs, smul_sub]

theorem cayley_eq_fraction (δ ε : K) (hsum : δ + ε = 1) (u : A) :
    cayley δ ε u = fraction δ (u - 1) := by
  rw [cayley, cayley_denominator δ ε hsum]
  rfl

theorem cayley_denominator_isUnit (δ ε : K) (hsum : δ + ε = 1) (u : A)
    (hu : IsNilpotent (u - 1)) : IsUnit (δ • u + ε • (1 : A)) := by
  rw [cayley_denominator δ ε hsum]
  exact (hu.smul δ).isUnit_one_add

theorem uncayley_denominator_isUnit (δ : K) (x : A) (hx : IsNilpotent x) :
    IsUnit (1 - δ • x) := (hx.smul δ).isUnit_one_sub

theorem uncayley_eq_one_add_fraction (δ ε : K) (hsum : δ + ε = 1)
    (x : A) (hx : IsNilpotent x) : uncayley δ ε x = 1 + fraction (-δ) x := by
  have hs : δ • x + ε • x = x := by rw [← add_smul, hsum, one_smul]
  have hnum : 1 + ε • x = (1 - δ • x) + x := by
    calc
      _ = (1 - δ • x) + (δ • x + ε • x) := by abel
      _ = _ := by rw [hs]
  rw [uncayley, hnum, add_mul, Ring.mul_inverse_cancel _ (hx.smul δ).isUnit_one_sub]
  simp only [fraction, neg_smul, sub_eq_add_neg]

theorem cayley_nilpotent (δ ε : K) (hsum : δ + ε = 1) (u : A)
    (hu : IsNilpotent (u - 1)) : IsNilpotent (cayley δ ε u) := by
  rw [cayley_eq_fraction δ ε hsum]
  exact fraction_nilpotent δ (u - 1) hu

theorem uncayley_unipotent (δ ε : K) (hsum : δ + ε = 1) (x : A)
    (hx : IsNilpotent x) : IsNilpotent (uncayley δ ε x - 1) := by
  rw [uncayley_eq_one_add_fraction δ ε hsum x hx, add_sub_cancel_left]
  exact fraction_nilpotent (-δ) x hx

theorem cayley_uncayley (δ ε : K) (hsum : δ + ε = 1) (x : A)
    (hx : IsNilpotent x) : cayley δ ε (uncayley δ ε x) = x := by
  rw [cayley_eq_fraction δ ε hsum, uncayley_eq_one_add_fraction δ ε hsum x hx,
    add_sub_cancel_left]
  simpa only [neg_neg] using fraction_neg_fraction (-δ) x hx

theorem uncayley_cayley (δ ε : K) (hsum : δ + ε = 1) (u : A)
    (hu : IsNilpotent (u - 1)) : uncayley δ ε (cayley δ ε u) = u := by
  rw [uncayley_eq_one_add_fraction δ ε hsum _ (cayley_nilpotent δ ε hsum u hu),
    cayley_eq_fraction δ ε hsum, fraction_neg_fraction δ (u - 1) hu]
  abel

/-- The source formulas form an actual equivalence between the nilpotent
elements and the unipotent elements of the same algebra. -/
def nilpotentEquivUnipotent (δ ε : K) (hsum : δ + ε = 1) :
    {x : A // IsNilpotent x} ≃ {u : A // IsNilpotent (u - 1)} where
  toFun x := ⟨uncayley δ ε x.val, uncayley_unipotent δ ε hsum x.val x.property⟩
  invFun u := ⟨cayley δ ε u.val, cayley_nilpotent δ ε hsum u.val u.property⟩
  left_inv x := Subtype.ext (cayley_uncayley δ ε hsum x.val x.property)
  right_inv u := Subtype.ext (uncayley_cayley δ ε hsum u.val u.property)

end Feit.AllCharacteristicCayleyR2
