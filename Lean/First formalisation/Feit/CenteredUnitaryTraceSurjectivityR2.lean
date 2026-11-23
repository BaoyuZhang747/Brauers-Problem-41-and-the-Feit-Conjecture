import Feit.CenteredUnitaryTraceFormR2
import Feit.CenteredShiftNonzeroR2

/-! The actual source degree-two rational unitary trace functional is onto
under the nontrivial string-length condition. The lowering matrix has a
literal nonzero entry; perfect opposite-grade duality then gives the result.
The descending uniform-staircase length enumeration is instantiated below. -/

noncomputable section
namespace Feit.CenteredUnitaryTraceSurjectivityR2
open CenteredUnitaryTraceFormR2 CenteredStringHermitianR2 MatrixWeightTracePairingR2

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K = 2)
    {S : Type*} [Fintype S] [DecidableEq S] (lengths : S → ℕ)
    (hsupport : ∃ s, 2 ≤ lengths s)

include hsupport in
theorem rationalShift_ne_zero : rationalShift F K hquad lengths ≠ 0 := by
  intro hz
  apply CenteredJordanSumR2.shiftOperator_ne_zero K lengths hsupport
  exact congrArg (fun X : rationalGrade F K hquad lengths (-2) => X.val.val) hz

include hsupport in
theorem traceAgainstShift_ne_zero : traceAgainstShift F K hquad lengths ≠ 0 := by
  intro hz
  apply rationalShift_ne_zero F K hquad lengths hsupport
  apply (traceDualEquiv F K hquad lengths (-2)).injective
  change traceAgainstShift F K hquad lengths = traceDualEquiv F K hquad lengths (-2) 0
  rw [map_zero]
  exact hz

include hsupport in
/-- Every base-field scalar occurs as the unchanged trace tr(DX) of an
actual homogeneous rational skew-Hermitian X of degree two. -/
theorem traceAgainstShift_surjective :
    Function.Surjective (traceAgainstShift F K hquad lengths) := by
  obtain ⟨X, hX⟩ := DFunLike.ne_iff.mp (traceAgainstShift_ne_zero F K hquad lengths hsupport)
  change traceAgainstShift F K hquad lengths X ≠ 0 at hX
  intro a
  refine ⟨(a / traceAgainstShift F K hquad lengths X) • X, ?_⟩
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ a hX]

include hsupport in
theorem exists_homogeneous_skew_trace (a : F) :
    ∃ X : Matrix (CenteredJordanSumR2.Index lengths) (CenteredJordanSumR2.Index lengths) K,
      X ∈ grade K (CenteredJordanSumR2.weights lengths) 2 ∧
      sourceAdjoint F K hquad lengths X = -X ∧
      Matrix.trace (CenteredJordanSumR2.shiftOperator lengths K * X) = algebraMap F K a := by
  obtain ⟨X, hX⟩ := traceAgainstShift_surjective F K hquad lengths hsupport a
  refine ⟨X.val.val, X.val.property, ?_, ?_⟩
  · exact congrArg Subtype.val X.property
  · rw [← algebraMap_traceAgainstShift, hX]

end Feit.CenteredUnitaryTraceSurjectivityR2

namespace Feit.UniformStaircaseLengthsR2

/-- The literal ordered source lengths ka,k(a-1),...,k. -/
def lengths (k a : ℕ) (i : Fin a) : ℕ := k * (a - i.val)

theorem contains_nontrivial_string (k a : ℕ) (hk : 2 ≤ k) (ha : 1 ≤ a) :
    ∃ i, 2 ≤ lengths k a i := by
  refine ⟨⟨0, ha⟩, ?_⟩
  have hka : k ≤ k * a := by simpa only [mul_one] using Nat.mul_le_mul_left k ha
  simpa only [lengths, Nat.sub_zero] using le_trans hk hka

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K = 2)

/-- The source assumptions k>=2 and a>=1 imply actual rational trace
surjectivity, without a separate nonzero-covector premise. -/
theorem traceAgainstShift_surjective (k a : ℕ) (hk : 2 ≤ k) (ha : 1 ≤ a) :
    Function.Surjective (CenteredUnitaryTraceFormR2.traceAgainstShift F K hquad (lengths k a)) :=
  CenteredUnitaryTraceSurjectivityR2.traceAgainstShift_surjective F K hquad (lengths k a)
    (contains_nontrivial_string k a hk ha)

end Feit.UniformStaircaseLengthsR2
