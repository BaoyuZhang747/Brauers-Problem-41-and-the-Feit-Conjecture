import Feit.GeometricSourceScalarFactorsR7
import Feit.GeometricSourceProfileCycleCoordinatesR7

/-! The genuine source-profile scalar factors have a common root bound
at the original common level. The inverse-cycle tuple is constructed from
the SAME psi factors, including its full pointwise coordinate identity. -/

noncomputable section
open scoped Classical
namespace Feit.GeometricSourceProfileRootCoordinatesR8
open FiniteTorusCharacterFourierR3 FiniteTorusDualLabelsR3
open GeometricSourceTorusTermsR6 GeometricSourceScalarFactorsR7
open GeometricSourceProfileCycleCoordinatesR7

theorem inverse_iterate_value {T : Type*} [CommGroup T] (φ : MulAut T)
    (m j : ℕ) (x : fixedTorus φ m) :
    ((torusAutomorphism φ m).symm^[j] x).val = φ.symm^[j] x.val := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    change φ.symm (((torusAutomorphism φ m).symm^[j] x).val) =
      φ.symm (φ.symm^[j] x.val)
    rw [ih]

variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (φ : MulAut Lˣ) (Q : ℤ) (hφ : ∀ x, φ x = x ^ Q) (hQ : (Q : L) = 0)
  (hpower : ∀ r : ℕ, 0 < r → Q ^ r ≠ 1 ∧ Q ^ r ≠ -1)
  (m : ℕ) (hm : 0 < m) (n : ℕ) [Finite (fixedTorus φ m)]
  (mu : Labels φ m ℂ n)

def commonTuple (i : Fin n) : fixedTorus φ m :=
  let z := (GeometricSourceCycleMatrixR6.indexEquiv φ m n mu).symm i
  (torusAutomorphism φ m).symm^[z.2.val]
    (commonScalar F L p ψ φ Q hφ hQ hpower m hm n z.1.1)

theorem commonTuple_value (i : Fin n) :
    (commonTuple F L p ψ φ Q hφ hQ hpower m hm n mu i).val =
      dualTuple φ m n mu (factorScalar F L p ψ φ Q hφ hQ hpower m hm n mu) i := by
  unfold commonTuple dualTuple
  rw [inverse_iterate_value]
  rfl

def rootsTuple (i : Fin n) : rootsOfUnity (Q ^ m - 1).natAbs L :=
  ScalarTorusCardinalityR3.rootsEquiv L φ Q hφ m
    (commonTuple F L p ψ φ Q hφ hQ hpower m hm n mu i)

theorem rootsTuple_value (i : Fin n) :
    (rootsTuple F L p ψ φ Q hφ hQ hpower m hm n mu i).val =
      dualTuple φ m n mu (factorScalar F L p ψ φ Q hφ hQ hpower m hm n mu) i :=
  commonTuple_value F L p ψ φ Q hφ hQ hpower m hm n mu i

theorem rootsTuple_fixed (i : Fin n) :
    (rootsTuple F L p ψ φ Q hφ hQ hpower m hm n mu
      (permutation φ m n mu i)).val ^ Q =
        (rootsTuple F L p ψ φ Q hφ hQ hpower m hm n mu i).val := by
  rw [rootsTuple_value, rootsTuple_value, ← hφ]
  exact dualTuple_fixed φ m n mu _ i

end Feit.GeometricSourceProfileRootCoordinatesR8
