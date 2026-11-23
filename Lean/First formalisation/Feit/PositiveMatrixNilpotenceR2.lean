import Mathlib.Analysis.RCLike.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Algebra.Star.Subalgebra
import Mathlib.RingTheory.TwoSidedIdeal.Operations
import Mathlib.RingTheory.Ideal.Operations

/-! The matrix-positivity step in the semisimplicity paragraph of
`red:positive-hecke`. Nilpotence of the actual matrix X-adjoint times X forces
its trace to vanish; the trace identity then forces every entry of X to vanish.

Consequently a genuine two-sided nil ideal in an actual adjoint-stable matrix
subalgebra is zero. In particular this holds when a power of its underlying
ideal is zero. Neither semisimplicity nor a radical theorem is an assumption.
No Coxeter basis, Hecke algebra, radical nilpotence or splitting theorem is
constructed here, so this is only the stated source proof component.
-/

noncomputable section
open scoped ComplexOrder
namespace Feit.PositiveMatrixNilpotenceR2

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

theorem eq_zero_of_conjTranspose_mul_self_isNilpotent (X : Matrix m n 𝕜)
    (h : IsNilpotent (X.conjTranspose * X)) : X = 0 :=
  Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
    (Matrix.isNilpotent_trace_of_isNilpotent h).eq_zero

theorem real_eq_zero_of_transpose_mul_self_isNilpotent (X : Matrix m n ℝ)
    (h : IsNilpotent (X.transpose * X)) : X = 0 := by
  apply eq_zero_of_conjTranspose_mul_self_isNilpotent X
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using h

omit [Fintype m] in
/-- A left absorption argument suffices: the ideal itself need not be
adjoint-stable, since the ambient algebra already contains the adjoint. -/
theorem twoSidedIdeal_eq_bot_of_nil
    (A : StarSubalgebra 𝕜 (Matrix n n 𝕜)) (I : TwoSidedIdeal A)
    (hnil : ∀ x : A, x ∈ I → IsNilpotent x) : I = ⊥ := by
  apply le_antisymm ?_ bot_le
  intro x hx
  change x = 0
  apply Subtype.ext
  have h := (hnil (star x * x) (I.mul_mem_left (star x) x hx)).map A.subtype
  change IsNilpotent ((x : Matrix n n 𝕜).conjTranspose * (x : Matrix n n 𝕜)) at h
  exact eq_zero_of_conjTranspose_mul_self_isNilpotent (x : Matrix n n 𝕜) h

omit [Fintype m] in
/-- Nilpotence is the literal vanishing of an actual ideal power. Each
member's corresponding power vanishes by membership in that ideal power. -/
theorem twoSidedIdeal_eq_bot_of_nilpotent
    (A : StarSubalgebra 𝕜 (Matrix n n 𝕜)) (I : TwoSidedIdeal A)
    (hI : IsNilpotent I.asIdeal) : I = ⊥ := by
  apply twoSidedIdeal_eq_bot_of_nil A I
  intro x hx
  obtain ⟨k, hk⟩ := hI
  refine ⟨k, ?_⟩
  have hxk := Ideal.pow_mem_pow (show x ∈ I.asIdeal from hx) k
  rw [hk] at hxk
  exact hxk

end Feit.PositiveMatrixNilpotenceR2
