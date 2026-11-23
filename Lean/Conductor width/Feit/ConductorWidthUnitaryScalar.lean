import Feit.ConductorWidthUnitaryTrace

/-! Scalar invariance of the actual rank-three candidate. It follows by
permuting its norm-one eigenvalue parameter, independently of any claim
that the candidate is a character. -/

noncomputable section
open scoped Classical BigOperators
namespace Feit.ConductorWidthUnitary

variable (q : ℕ) [Fact q.Prime]

def scalarHom : normOne q →* GU3 q where
  toFun := scalar q
  map_one' := by
    apply Subtype.ext
    exact (Matrix.GeneralLinearGroup.scalar (Fin 3)).map_one
  map_mul' z w := by
    apply Subtype.ext
    exact (Matrix.GeneralLinearGroup.scalar (Fin 3)).map_mul z.val w.val

theorem operator_scalar (z : normOne q) (x : NaturalSpace q) :
    operator q (scalar q z) x = (z.val : QuadraticField q) • x := by
  change Matrix.mulVec (Matrix.scalar (Fin 3) (z.val : QuadraticField q)) x = _
  funext i
  simp [Matrix.scalar, Matrix.mulVec, dotProduct, Matrix.diagonal_apply]

theorem eigenspace_scalar_mul (z w : normOne q) (g : GU3 q) :
    Module.End.eigenspace (operator q (scalar q z * g)) ((z * w).val : QuadraticField q) =
      Module.End.eigenspace (operator q g) (w.val : QuadraticField q) := by
  ext x
  rw [Module.End.mem_eigenspace_iff, Module.End.mem_eigenspace_iff, map_mul]
  change operator q (scalar q z) (operator q g x) =
    ((z.val : QuadraticField q) * (w.val : QuadraticField q)) • x ↔ _
  rw [operator_scalar, ← smul_smul]
  exact smul_right_injective _ (Units.ne_zero z.val) |>.eq_iff

theorem eigenDimension_scalar_mul (z w : normOne q) (g : GU3 q) :
    eigenDimension q (scalar q z * g) (z * w) = eigenDimension q g w := by
  unfold eigenDimension
  rw [eigenspace_scalar_mul]

local instance : Fintype (normOne q) := Fintype.ofFinite _

theorem traceCandidate_scalar_mul (z : normOne q) (g : GU3 q) :
    traceCandidate q (scalar q z * g) = traceCandidate q g := by
  unfold traceCandidate
  congr 1
  calc
    _ = ∑ w : normOne q, (-(q : ℚ)) ^ eigenDimension q (scalar q z * g) (z * w) :=
      (Equiv.sum_comp (Equiv.mulLeft z) _).symm
    _ = _ := by simp only [eigenDimension_scalar_mul]

theorem complexTraceCandidate_scalar_mul (z : normOne q) (g : GU3 q) :
    complexTraceCandidate q (scalar q z * g) = complexTraceCandidate q g := by
  unfold complexTraceCandidate
  rw [traceCandidate_scalar_mul]

end Feit.ConductorWidthUnitary
