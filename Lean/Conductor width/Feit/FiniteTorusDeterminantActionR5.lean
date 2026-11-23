import Feit.FiniteTorusDivisorOrbitsR3
import Feit.ScalarTorusNormDivisorTowerR3
import Mathlib.Algebra.Group.Hom.Instances

/-! The actual degree-one character action on genuine finite-torus duals.
The multiplier is pulled back along the constructed norm to the degree-one
torus. Frobenius commutation, the group action laws and compatibility with
norm inflation are proved. No matrix-character covariance, scalar/dual
identification or selftwist conclusion is assumed.

Background convention: Schaeffer Fry--Vinroot (2019), Section 2C and
Lemma 2.3, printed pp.477--478/PDF pp.7--8. This is a proved dependency;
the paper's character-parameter comparison is not an input here. -/

noncomputable section
namespace Feit.FiniteTorusDeterminantActionR5
open Function FiniteTorusCharacterFourierR3 FiniteTorusDualOrbitsR3
open ScalarTorusNormDivisorsR3 ScalarTorusNormDivisorTowerR3
open FiniteTorusDivisorOrbitsR3

variable {T : Type*} [CommGroup T] (φ : MulAut T) (d : ℕ)
  (R : Type*) [CommRing R]

/-- Multiplication by the genuine degree-one character pulled back by norm. -/
def twist (ell : Characters φ 1 R) (ξ : Characters φ d R) : Characters φ d R :=
  inflateTo φ d 1 (one_dvd d) ell * ξ

@[simp] theorem twist_apply (ell : Characters φ 1 R) (ξ : Characters φ d R)
    (x : fixedTorus φ d) :
    twist φ d R ell ξ x = ell (normTo φ d 1 (one_dvd d) x) * ξ x := rfl

@[simp] theorem twist_one (ξ : Characters φ d R) : twist φ d R 1 ξ = ξ := by
  ext x
  simp only [twist_apply, MonoidHom.one_apply, one_mul]

theorem twist_mul (ell k : Characters φ 1 R) (ξ : Characters φ d R) :
    twist φ d R (ell * k) ξ = twist φ d R ell (twist φ d R k ξ) := by
  ext x
  simp only [twist_apply, MonoidHom.mul_apply, mul_assoc]

@[simp] theorem twist_inverse (ell : Characters φ 1 R) (ξ : Characters φ d R) :
    twist φ d R ell⁻¹ (twist φ d R ell ξ) = ξ := by
  ext x
  simp only [twist_apply, MonoidHom.inv_apply, inv_mul_cancel_left]

@[simp] theorem twist_right_inverse (ell : Characters φ 1 R) (ξ : Characters φ d R) :
    twist φ d R ell (twist φ d R ell⁻¹ ξ) = ξ := by
  ext x
  simp only [twist_apply, MonoidHom.inv_apply, mul_inv_cancel_left]

/-- The true character action, with the unit and product laws proved above. -/
@[instance_reducible] def characterAction : MulAction (Characters φ 1 R) (Characters φ d R) where
  smul := twist φ d R
  one_smul := twist_one φ d R
  mul_smul := twist_mul φ d R

def characterEquiv (ell : Characters φ 1 R) : Equiv.Perm (Characters φ d R) where
  toFun := twist φ d R ell
  invFun := twist φ d R ell⁻¹
  left_inv := twist_inverse φ d R ell
  right_inv := twist_right_inverse φ d R ell

@[simp] theorem characterEquiv_apply (ell : Characters φ 1 R) (ξ : Characters φ d R) :
    characterEquiv φ d R ell ξ = twist φ d R ell ξ := rfl

@[simp] theorem characterEquiv_symm_apply (ell : Characters φ 1 R)
    (ξ : Characters φ d R) :
    (characterEquiv φ d R ell).symm ξ = twist φ d R ell⁻¹ ξ := rfl

/-- An actual homomorphism to the permutation group of genuine characters. -/
def characterActionHom : Characters φ 1 R →* Equiv.Perm (Characters φ d R) where
  toFun := characterEquiv φ d R
  map_one' := by apply Equiv.ext; intro ξ; exact twist_one φ d R ξ
  map_mul' ell k := by apply Equiv.ext; intro ξ; exact twist_mul φ d R ell k ξ

theorem degreeOne_frobenius (ell : Characters φ 1 R) :
    characterFrobenius φ 1 R ell = ell := by
  simpa only [IsPeriodicPt, IsFixedPt, Function.iterate_one] using
    characterFrobenius_periodic φ 1 R ell

theorem inflated_degreeOne_frobenius (ell : Characters φ 1 R) :
    characterFrobenius φ d R (inflateTo φ d 1 (one_dvd d) ell) =
      inflateTo φ d 1 (one_dvd d) ell := by
  rw [← inflateTo_characterFrobenius, degreeOne_frobenius]

theorem twist_frobenius (ell : Characters φ 1 R) (ξ : Characters φ d R) :
    twist φ d R ell (characterFrobenius φ d R ξ) =
      characterFrobenius φ d R (twist φ d R ell ξ) := by
  unfold twist
  rw [map_mul, inflated_degreeOne_frobenius]

theorem twist_iterate (ell : Characters φ 1 R) (k : ℕ) (ξ : Characters φ d R) :
    twist φ d R ell ((characterFrobenius φ d R)^[k] ξ) =
      (characterFrobenius φ d R)^[k] (twist φ d R ell ξ) :=
  (show Semiconj (twist φ d R ell) (characterFrobenius φ d R)
    (characterFrobenius φ d R) from twist_frobenius φ d R ell).iterate_right k ξ

theorem twist_inflateTo (m : ℕ) (hd : 0 < d) (hdiv : d ∣ m)
    (ell : Characters φ 1 R) (ξ : Characters φ d R) :
    inflateTo φ m d hdiv (twist φ d R ell ξ) =
      twist φ m R ell (inflateTo φ m d hdiv ξ) := by
  unfold twist
  change inflateTo φ m d hdiv (inflateTo φ d 1 (one_dvd d) ell) *
      inflateTo φ m d hdiv ξ = _
  rw [inflateTo_tower φ m d 1 Nat.one_pos hd]

end Feit.FiniteTorusDeterminantActionR5
