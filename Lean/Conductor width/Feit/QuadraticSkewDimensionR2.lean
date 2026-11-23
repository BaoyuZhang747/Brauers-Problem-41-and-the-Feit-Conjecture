import Feit.CenteredUnitaryTraceFormR2
import Feit.CenteredDegreeRecoveryR2
import Mathlib.LinearAlgebra.PerfectPairing.Restrict

/-! Exact rational dimension of the genuine quadratic Frobenius skew form.
The existing constructive spanning theorem and the actual descended perfect
pairing give a common basis over the two fields. Thus rational dimension is
proved equal to geometric dimension, without assuming a descent isomorphism.
The centered source specialization supplies every pairing hypothesis and
therefore gives even dimension in characteristic two as well. -/

noncomputable section
namespace Feit.QuadraticSkewDimensionR2
open QuadraticFiniteFieldTraceOneR2 QuadraticFrobeniusDescentR2
open MatrixWeightTracePairingR2 CenteredStringHermitianR2 CenteredUnitaryTraceFormR2

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2)

section Pairing
variable {V W : Type*} [AddCommGroup V] [AddCommGroup W]
  [Module K V] [Module K W] [Module F V] [Module F W]
  [IsScalarTower F K V] [IsScalarTower F K W]

/-- A compatible genuine perfect pairing supplies the dimension comparison;
the skew spaces themselves and their spanning are the constructed ones. -/
theorem finrank_skew_of_pairing
    (J : V →ₗ[F] V) (I : W →ₗ[F] W) (B : V →ₗ[K] W →ₗ[K] K) [B.IsPerfPair]
    (hJ : Function.Involutive J) (hI : Function.Involutive I)
    (hJsemi : ∀ a : K, ∀ x, J (a • x) = sigma F K hquad a • J x)
    (hIsemi : ∀ a : K, ∀ y, I (a • y) = sigma F K hquad a • I y)
    (hB : ∀ x y, B (J x) (I y) = sigma F K hquad (B x y)) :
    Module.finrank F (skewSpace F J) = Module.finrank K V := by
  apply LinearMap.finrank_eq_of_isPerfPair B (skewSpace F J) (skewSpace F I)
    (span_skewSpace F K hquad J hJ hJsemi)
    (span_skewSpace F K hquad I hI hIsemi)
  intro x hx y hy
  exact fixed_mem_range F K hquad _
    (QuadraticSkewPairingDescentR2.skew_value_fixed F K hquad J I B hB ⟨x, hx⟩ ⟨y, hy⟩)

end Pairing

section Centered
variable {S : Type*} [Fintype S] [DecidableEq S] (lengths : S → ℕ)

/-- The actual centered unitary rational grade has the geometric dimension.
The opposite-grade trace pairing and its Frobenius compatibility are proved
properties of the concrete matrices, not extra assumptions. -/
theorem centered_unitary_finrank (d : ℤ) :
    Module.finrank F (rationalGrade F K hquad lengths d) =
      Module.finrank K (grade K (CenteredJordanSumR2.weights lengths) d) := by
  let B := oppositePairing K (CenteredJordanSumR2.weights lengths) d
  let : B.IsPerfPair := LinearMap.IsPerfPair.of_bijective B
    (oppositePairing_bijective K (CenteredJordanSumR2.weights lengths) d)
  exact finrank_skew_of_pairing F K hquad
    (sourceGradeAdjoint F K hquad lengths d)
    (sourceGradeAdjoint F K hquad lengths (-d)) B
    (sourceGradeAdjoint_involutive F K hquad lengths d)
    (sourceGradeAdjoint_involutive F K hquad lengths (-d))
    (sourceGradeAdjoint_semilinear F K hquad lengths d)
    (sourceGradeAdjoint_semilinear F K hquad lengths (-d))
    (fun x y => (source_trace_covariance F K hquad lengths d x y).symm)

/-- Actual rational unitary grade-one parity, including characteristic two. -/
theorem centered_unitary_even :
    Even (Module.finrank F (rationalGrade F K hquad lengths 1)) := by
  rw [centered_unitary_finrank]
  exact CenteredGradeDimensionR2.centered_even_finrank K lengths

/-- Recover the exact exponent from the actual rational-grade square formula.
Geometric and rational dimensions are identified by the preceding proof. -/
theorem unitary_degree_of_square (d : ℕ)
    (h : d ^ 2 = Nat.card F ^ Module.finrank F (rationalGrade F K hquad lengths 1)) :
    d = Nat.card F ^ (Module.finrank K (grade K (CenteredJordanSumR2.weights lengths) 1) / 2) := by
  rw [centered_unitary_finrank] at h
  exact CenteredDegreeRecoveryR2.eq_pow_half_of_square d (Nat.card F) _
    (CenteredGradeDimensionR2.centered_even_finrank K lengths) h

end Centered
end Feit.QuadraticSkewDimensionR2
