import Feit.AllCharacteristicCayleyR2

/-! Finite polynomial expressions for the literal Cayley denominators,
and the actual unit-valued inverse map. -/

noncomputable section
namespace Feit.AllCharacteristicCayleyR2

variable {K A : Type*} [CommRing K] [Ring A] [Algebra K A]

/-- The literal forward denominator has a finite-polynomial inverse. -/
theorem cayley_denominator_inverse_eq_sum (δ ε : K) (hsum : δ + ε = 1)
    (u : A) (n : ℕ) (hu : (u - 1) ^ n = 0) :
    Ring.inverse (δ • u + ε • (1 : A)) =
      ∑ i ∈ Finset.range n, ((-δ) • (u - 1)) ^ i := by
  rw [cayley_denominator δ ε hsum]
  simpa only [neg_smul, sub_neg_eq_add] using
    NilpotentGeometricInverseR2.inverse_one_sub_smul_eq_sum (-δ) (u - 1) n hu

/-- The literal reverse denominator uses the same nilpotence exponent. -/
theorem uncayley_denominator_inverse_eq_sum (δ : K) (x : A) (n : ℕ)
    (hx : x ^ n = 0) :
    Ring.inverse (1 - δ • x) = ∑ i ∈ Finset.range n, (δ • x) ^ i :=
  NilpotentGeometricInverseR2.inverse_one_sub_smul_eq_sum δ x n hx

theorem cayley_eq_polynomial (δ ε : K) (hsum : δ + ε = 1)
    (u : A) (n : ℕ) (hu : (u - 1) ^ n = 0) :
    cayley δ ε u = (u - 1) * ∑ i ∈ Finset.range n, ((-δ) • (u - 1)) ^ i := by
  rw [cayley, cayley_denominator_inverse_eq_sum δ ε hsum u n hu]

theorem uncayley_eq_polynomial (δ ε : K) (x : A) (n : ℕ) (hx : x ^ n = 0) :
    uncayley δ ε x = (1 + ε • x) * ∑ i ∈ Finset.range n, (δ • x) ^ i := by
  rw [uncayley, uncayley_denominator_inverse_eq_sum δ x n hx]

/-- Unipotence itself supplies invertibility in the ambient ring. -/
theorem unipotent_isUnit (u : A) (hu : IsNilpotent (u - 1)) : IsUnit u := by
  have heq : 1 + (u - 1) = u := by abel
  exact heq ▸ hu.isUnit_one_add

theorem uncayley_isUnit (δ ε : K) (x : A) (hx : IsNilpotent x) :
    IsUnit (uncayley δ ε x) :=
  (hx.smul ε).isUnit_one_add.mul (hx.smul δ).isUnit_one_sub.ringInverse

/-- The actual invertible matrix or endomorphism given by the inverse formula. -/
def uncayleyUnit (δ ε : K) (x : A) (hx : IsNilpotent x) : Aˣ :=
  (uncayley_isUnit δ ε x hx).unit

@[simp] theorem uncayleyUnit_val (δ ε : K) (x : A) (hx : IsNilpotent x) :
    (uncayleyUnit δ ε x hx : A) = uncayley δ ε x := IsUnit.unit_spec _

/-- The same source transforms give an equivalence with actual unipotent units. -/
def nilpotentEquivUnipotentUnits (δ ε : K) (hsum : δ + ε = 1) :
    {x : A // IsNilpotent x} ≃ {u : Aˣ // IsNilpotent ((u : A) - 1)} where
  toFun x := ⟨uncayleyUnit δ ε x.val x.property, by
    rw [uncayleyUnit_val]
    exact uncayley_unipotent δ ε hsum x.val x.property⟩
  invFun u := ⟨cayley δ ε (u.val : A), cayley_nilpotent δ ε hsum _ u.property⟩
  left_inv x := by
    apply Subtype.ext
    change cayley δ ε (uncayleyUnit δ ε x.val x.property : A) = x.val
    rw [uncayleyUnit_val, cayley_uncayley δ ε hsum x.val x.property]
  right_inv u := by
    apply Subtype.ext
    apply Units.ext
    change (uncayleyUnit δ ε (cayley δ ε (u.val : A))
      (cayley_nilpotent δ ε hsum (u.val : A) u.property) : A) = (u.val : A)
    rw [uncayleyUnit_val, uncayley_cayley δ ε hsum _ u.property]

end Feit.AllCharacteristicCayleyR2
