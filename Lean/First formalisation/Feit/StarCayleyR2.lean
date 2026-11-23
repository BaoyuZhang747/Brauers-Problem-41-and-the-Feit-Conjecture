import Feit.CayleyPolynomialDenominatorsR2
import Mathlib.Algebra.Star.Unitary
import Mathlib.Algebra.Star.Module

/-! The all-characteristic Cayley transforms preserve the actual unitary
and skew-adjoint conditions. Coefficients are central through the algebra
structure and conjugate through the genuine star-module law. Nilpotence
supplies all denominator units via the checked polynomial constructions. -/

noncomputable section
namespace Feit.StarCayleyR2
open AllCharacteristicCayleyR2

variable {K A : Type*} [CommRing K] [StarRing K] [Ring A] [StarRing A]
    [Algebra K A] [StarModule K A]

theorem star_uncayley_denominator (δ : K) (x : A) (hskew : star x = -x) :
    star (1 - δ • x) = 1 + star δ • x := by
  simp only [star_sub, star_one, star_smul, hskew, smul_neg, sub_neg_eq_add]

theorem star_uncayley_numerator (δ : K) (x : A) (hskew : star x = -x) :
    star (1 + star δ • x) = 1 - δ • x := by
  simp only [star_add, star_one, star_smul, star_star, hskew, smul_neg,
    sub_eq_add_neg]

omit [StarRing A] [StarModule K A] in
theorem uncayley_denominator_commutes (δ : K) (x : A) :
    Commute (1 - δ • x) (1 + star δ • x) := by
  apply (Commute.one_left _).sub_left
  apply (Commute.one_right _).add_right
  show (δ • x) * (star δ • x) = (star δ • x) * (δ • x)
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [mul_comm δ (star δ)]

/-- The star of the literal inverse Cayley formula, with its genuine ring inverse. -/
theorem star_uncayley (δ : K) (x : A) (hskew : star x = -x) :
    star (uncayley δ (star δ) x) =
      Ring.inverse (1 + star δ • x) * (1 - δ • x) := by
  rw [uncayley, star_mul, ← Ring.inverse_star,
    star_uncayley_denominator δ x hskew, star_uncayley_numerator δ x hskew]

/-- A nilpotent skew-adjoint element maps to an actual unitary element.
The trace-one normalization is unnecessary for this direction alone. -/
theorem uncayley_mem_unitary (δ : K) (x : A) (hx : IsNilpotent x)
    (hskew : star x = -x) : uncayley δ (star δ) x ∈ unitary A := by
  apply (uncayley_isUnit δ (star δ) x hx).mem_unitary_of_star_mul_self
  rw [star_uncayley δ x hskew, uncayley]
  calc
    _ = Ring.inverse (1 + star δ • x) *
        ((1 - δ • x) * (1 + star δ • x)) * Ring.inverse (1 - δ • x) := by
      simp only [mul_assoc]
    _ = Ring.inverse (1 + star δ • x) *
        ((1 + star δ • x) * (1 - δ • x)) * Ring.inverse (1 - δ • x) := by
      rw [(uncayley_denominator_commutes δ x).eq]
    _ = (Ring.inverse (1 + star δ • x) * (1 + star δ • x)) *
        ((1 - δ • x) * Ring.inverse (1 - δ • x)) := by simp only [mul_assoc]
    _ = 1 := by
      rw [Ring.inverse_mul_cancel _ (hx.smul (star δ)).isUnit_one_add,
        Ring.mul_inverse_cancel _ (uncayley_denominator_isUnit δ x hx), one_mul]

omit [StarRing K] [StarRing A] [StarModule K A] in
theorem cayley_denominator_commutes (δ ε : K) (u : A) :
    Commute (u - 1) (δ • u + ε • (1 : A)) := by
  apply Commute.sub_left _ (Commute.one_left _)
  apply Commute.add_right
  · show u * (δ • u) = (δ • u) * u
    rw [mul_smul_comm, smul_mul_assoc]
  · show u * (ε • (1 : A)) = (ε • (1 : A)) * u
    simp only [mul_smul_comm, smul_mul_assoc, mul_one, one_mul]

omit [StarRing K] [StarRing A] [StarModule K A] in
theorem denominator_mul_cayley (δ ε : K) (hsum : δ + ε = 1)
    (u : A) (hu : IsNilpotent (u - 1)) :
    (δ • u + ε • (1 : A)) * cayley δ ε u = u - 1 := by
  rw [cayley, ← mul_assoc, (cayley_denominator_commutes δ ε u).symm.eq,
    Ring.mul_inverse_cancel_right _ _ (cayley_denominator_isUnit δ ε hsum u hu)]

/-- Taking star and multiplying by the actual unitary element returns the
same forward denominator, with the conjugate scalar coefficients reversed. -/
theorem unitary_mul_star_denominator (δ : K) (u : A) (hunitary : u ∈ unitary A) :
    u * star (δ • u + star δ • (1 : A)) = δ • u + star δ • (1 : A) := by
  simp only [star_add, star_smul, star_star, star_one, mul_add, mul_smul_comm,
    Unitary.mul_star_self_of_mem hunitary, mul_one]
  rw [add_comm]

/-- A genuinely unitary unipotent element maps to a skew-adjoint nilpotent.
Only the skew-adjoint clause is asserted here; nilpotence is already proved
for the same literal Cayley map in the imported all-characteristic component. -/
theorem cayley_skew (δ : K) (hsum : δ + star δ = 1)
    (u : A) (hu : IsNilpotent (u - 1)) (hunitary : u ∈ unitary A) :
    star (cayley δ (star δ) u) = -cayley δ (star δ) u := by
  have hd := cayley_denominator_isUnit δ (star δ) hsum u hu
  have hright : cayley δ (star δ) u * (δ • u + star δ • (1 : A)) = u - 1 := by
    exact Ring.inverse_mul_cancel_right _ _ hd
  have hstar := congrArg star hright
  simp only [star_mul, star_sub, star_one] at hstar
  have he : (δ • u + star δ • (1 : A)) * star (cayley δ (star δ) u) = -(u - 1) := by
    calc
      _ = u * (star (δ • u + star δ • (1 : A)) * star (cayley δ (star δ) u)) := by
        rw [← mul_assoc, unitary_mul_star_denominator δ u hunitary]
      _ = u * (star u - 1) := by rw [hstar]
      _ = -(u - 1) := by
        rw [mul_sub, Unitary.mul_star_self_of_mem hunitary, mul_one]
        abel
  apply hd.mul_left_cancel
  rw [he, mul_neg, denominator_mul_cayley δ (star δ) hsum u hu]

/-- The actual unitary/skew-adjoint correspondence in every characteristic. -/
def skewNilpotentEquivUnitaryUnipotent (δ : K) (hsum : δ + star δ = 1) :
    {x : A // IsNilpotent x ∧ star x = -x} ≃
      {u : A // IsNilpotent (u - 1) ∧ u ∈ unitary A} where
  toFun x := ⟨uncayley δ (star δ) x.val,
    uncayley_unipotent δ (star δ) hsum x.val x.property.1,
    uncayley_mem_unitary δ x.val x.property.1 x.property.2⟩
  invFun u := ⟨cayley δ (star δ) u.val,
    cayley_nilpotent δ (star δ) hsum u.val u.property.1,
    cayley_skew δ hsum u.val u.property.1 u.property.2⟩
  left_inv x := Subtype.ext (cayley_uncayley δ (star δ) hsum x.val x.property.1)
  right_inv u := Subtype.ext (uncayley_cayley δ (star δ) hsum u.val u.property.1)

end Feit.StarCayleyR2
