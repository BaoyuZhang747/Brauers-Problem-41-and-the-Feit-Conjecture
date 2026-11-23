import Feit.TwistedGroupAlgebra

/-!
# Actual units for the twisted group basis

The inverse is constructed from the inverse group element and the nonzero
cocycle scalar. These units support later module and averaging arguments;
no irreducibility or semisimplicity hypothesis is introduced.
-/

noncomputable section
namespace Feit.TwistedGroupAlgebra

open ProjectiveCochains

variable {P K : Type*} [Group P] [Fintype P] [DecidableEq P] [Field K]

omit [Fintype P] [DecidableEq P] in
theorem cocycle_inverse_pair (f : P → P → Kˣ) (hf : IsTwoCocycle f)
    (hn : IsNormalized f) (x : P) : f x x⁻¹ = f x⁻¹ x := by
  have h := hf x x⁻¹ x
  simpa only [mul_inv_cancel, inv_mul_cancel, hn.1, hn.2, mul_one] using h

@[simp] theorem basisElement_one (f : P → P → Kˣ) (hf : IsTwoCocycle f)
    (hn : IsNormalized f) : basisElement f hf hn 1 = 1 :=
  Subtype.ext (regular_one f hn)

/-- Each actual twisted basis element is an invertible algebra element. -/
def basisUnit (f : P → P → Kˣ) (hf : IsTwoCocycle f) (hn : IsNormalized f)
    (x : P) : (algebra f hf hn)ˣ where
  val := basisElement f hf hn x
  inv := (↑(f x x⁻¹)⁻¹ : K) • basisElement f hf hn x⁻¹
  val_inv := by
    rw [Algebra.mul_smul_comm, basisElement_mul, smul_smul]
    simp
  inv_val := by
    rw [Algebra.smul_mul_assoc, basisElement_mul, smul_smul,
      ← cocycle_inverse_pair f hf hn x]
    simp

@[simp] theorem basisUnit_val (f : P → P → Kˣ) (hf : IsTwoCocycle f)
    (hn : IsNormalized f) (x : P) :
    (basisUnit f hf hn x : algebra f hf hn) = basisElement f hf hn x := rfl

theorem basisElement_isUnit (f : P → P → Kˣ) (hf : IsTwoCocycle f)
    (hn : IsNormalized f) (x : P) : IsUnit (basisElement f hf hn x) :=
  (basisUnit f hf hn x).isUnit

end Feit.TwistedGroupAlgebra
