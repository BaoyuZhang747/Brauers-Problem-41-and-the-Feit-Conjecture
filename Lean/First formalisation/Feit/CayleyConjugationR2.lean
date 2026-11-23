import Feit.AllCharacteristicCayleyR2
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Algebra.Ring.Action.ConjAct

/-! Naturality and literal conjugation equivariance of the actual Cayley
transforms from `uniform_staircases.tex`. -/

noncomputable section
namespace Feit.AllCharacteristicCayleyR2

variable {K A B : Type*} [CommRing K] [Ring A] [Ring B]
  [Algebra K A] [Algebra K B]

theorem map_inverse_of_isUnit (f : A →ₐ[K] B) (y : A) (hy : IsUnit y) :
    f (Ring.inverse y) = Ring.inverse (f y) := by
  have heq : f (Ring.inverse y) * f y = 1 := by
    rw [← map_mul, Ring.inverse_mul_cancel y hy, map_one]
  simpa only [one_mul] using
    (Ring.eq_mul_inverse_iff_mul_eq _ 1 (f y) (hy.map f.toMonoidHom)).mpr heq

/-- Every algebra homomorphism respects the forward map on actual unipotents. -/
theorem map_cayley (f : A →ₐ[K] B) (δ ε : K) (hsum : δ + ε = 1)
    (u : A) (hu : IsNilpotent (u - 1)) : f (cayley δ ε u) = cayley δ ε (f u) := by
  rw [cayley, map_mul, map_inverse_of_isUnit f _
    (cayley_denominator_isUnit δ ε hsum u hu)]
  simp only [cayley, map_sub, map_one, map_add, map_smul]

/-- Every algebra homomorphism respects the inverse map on actual nilpotents. -/
theorem map_uncayley (f : A →ₐ[K] B) (δ ε : K)
    (x : A) (hx : IsNilpotent x) : f (uncayley δ ε x) = uncayley δ ε (f x) := by
  rw [uncayley, map_mul, map_inverse_of_isUnit f _
    (uncayley_denominator_isUnit δ x hx)]
  simp only [uncayley, map_sub, map_one, map_add, map_smul]

/-- Literal conjugation equivariance by an actual invertible matrix or operator. -/
theorem cayley_conjugate (g : Aˣ) (δ ε : K) (hsum : δ + ε = 1)
    (u : A) (hu : IsNilpotent (u - 1)) :
    cayley δ ε ((g : A) * u * ↑g⁻¹) = (g : A) * cayley δ ε u * ↑g⁻¹ := by
  exact (map_cayley
    (MulSemiringAction.toAlgEquiv K A (ConjAct.toConjAct g)).toAlgHom δ ε hsum u hu).symm

theorem uncayley_conjugate (g : Aˣ) (δ ε : K) (x : A) (hx : IsNilpotent x) :
    uncayley δ ε ((g : A) * x * ↑g⁻¹) = (g : A) * uncayley δ ε x * ↑g⁻¹ := by
  exact (map_uncayley
    (MulSemiringAction.toAlgEquiv K A (ConjAct.toConjAct g)).toAlgHom δ ε x hx).symm

end Feit.AllCharacteristicCayleyR2
