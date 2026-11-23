import Feit.ScalarOrbitDeterminantNormR5

/-! Actual determinant twisting of the finite Fourier expression is a
diagonal change of its scalar-orbit alphabet. Each variable belonging to a
scalar orbit is multiplied by the degree-one character of that orbit's
minimal-period norm. The exponent in a power sum produces precisely the
required full-level norm character. This proves polynomial covariance;
no matrix-character covariance or parameter injectivity is assumed. -/

noncomputable section
open scoped BigOperators
namespace Feit.FiniteTorusDeterminantFourierR5
open BoundedPermutationOrbitsR3 FiniteTorusCharacterFourierR3 FiniteTorusDualOrbitsR3
open ScalarTorusNormDivisorsR3 ScalarOrbitDeterminantNormR5 FiniteTorusDeterminantActionR5

variable {T : Type*} [CommGroup T] (φ : MulAut T) (n : ℕ)
  (R : Type*) [CommRing R]

/-- The derived determinant weight on every actual scalar-orbit variable. -/
def scalarMap (ell : Characters φ 1 R) :
    MvPolynomial (BoundedOrbits φ.toEquiv n × Fin n) R →ₐ[R]
      MvPolynomial (BoundedOrbits φ.toEquiv n × Fin n) R :=
  MvPolynomial.aeval fun v => (ell (boundedNorm φ v.1) : R) • MvPolynomial.X v

@[simp] theorem scalarMap_X (ell : Characters φ 1 R)
    (v : BoundedOrbits φ.toEquiv n × Fin n) :
    scalarMap φ n R ell (MvPolynomial.X v) =
      (ell (boundedNorm φ v.1) : R) • MvPolynomial.X v := by
  exact MvPolynomial.aeval_X _ _

theorem scalarMap_orbitPower (ell : Characters φ 1 R)
    (o : BoundedOrbits φ.toEquiv n) (k : ℕ) :
    scalarMap φ n R ell (orbitPower φ n o k) =
      (ell (boundedNorm φ o) : R) ^ k • orbitPower φ n o k := by
  unfold orbitPower
  rw [map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [map_pow, scalarMap_X, MvPolynomial.smul_eq_C_mul, mul_pow, map_pow]

theorem scalarMap_fourierPower (r : ℕ) (hr : 0 < r) (hrn : r ≤ n)
    [Fintype (fixedTorus φ r)] (ell : Characters φ 1 R) (ξ : Characters φ r R) :
    scalarMap φ n R ell (fourierPower φ n r hr hrn ξ) =
      fourierPower φ n r hr hrn (twist φ r R ell ξ) := by
  unfold fourierPower
  rw [map_smul, map_sum]
  apply congrArg (fun P => (-1 : R) ^ (r-1) • P)
  apply Finset.sum_congr rfl
  intro x _
  rw [map_smul, scalarMap_orbitPower, ← mul_smul]
  have hw : (ell (boundedNorm φ (scalarOrbit φ n r hr hrn x)) : R) ^
      (r / degree φ.toEquiv (scalarOrbit φ n r hr hrn x)) =
      (ell (normTo φ r 1 (one_dvd r) x) : R) := by
    rw [normTo_one_eq_boundedNorm_pow φ n r hr hrn x, map_pow,
      Units.val_pow_eq_pow_val]
  rw [hw, twist_apply, Units.val_mul, mul_comm (ξ x : R)]

end Feit.FiniteTorusDeterminantFourierR5
