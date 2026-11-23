import Feit.CenteredSkewGradeProjectionR3
import Feit.CenteredUnitaryFilteredCayleyR2

/-! The literal leading coordinate of an actual signed unitary filtered
matrix is rational skew. This follows from the proved Cayley equivalence
and its higher-filtration error, not an assumed preservation property. -/

noncomputable section
namespace Feit.CenteredUnitaryLeadingProjectionR3
open CenteredUnitaryCayleyR2 CenteredUnitaryFiltrationR2 CenteredUnitaryTraceFormR2
open CenteredStringHermitianR2 CenteredSkewGradeProjectionR3 WeightedMatrixFiltrationR2

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K = 2)
    {S : Type*} [Fintype S] [DecidableEq S] (lengths : S → ℕ)

/-- Cayley has exactly the same degree-a component as u-1, on the actual U_a. -/
theorem component_sourceCayley (a : ℤ) (ha : 0 < a)
    (u : unitaryFiltration F K hquad lengths a ha) :
    component K (CenteredJordanSumR2.weights lengths) a
        (sourceCayley F K hquad lengths u.val.val) =
      component K (CenteredJordanSumR2.weights lengths) a (u.val.val - 1) := by
  have hzero := component_zero_of_mem_next K (CenteredJordanSumR2.weights lengths) a _
    (filtration_antitone _ (by omega : a + 1 ≤ 2 * a)
      (sourceCayley_error_mem_filtration F K hquad lengths a ha u))
  rw [map_sub] at hzero
  exact sub_eq_zero.mp hzero

/-- The genuine leading coordinate lies in the exact rational grade used
by the trace and commutator forms. The quadratic Cayley parameter disappears. -/
theorem component_sub_one_mem_rationalGrade (a : ℤ) (ha : 0 < a)
    (u : unitaryFiltration F K hquad lengths a ha) :
    component K (CenteredJordanSumR2.weights lengths) a (u.val.val - 1) ∈
      rationalGrade F K hquad lengths a := by
  rw [← component_sourceCayley F K hquad lengths a ha u]
  exact component_mem_rationalGrade F K hquad lengths a _
    (sourceCayley_skew F K hquad lengths u.val.val
      (unitaryFiltration_unipotent F K hquad lengths a ha u)
      ((mem_unitaryFiltration F K hquad lengths a ha u.val).mp u.property).1)

theorem component_sub_one_adjoint (a : ℤ) (ha : 0 < a)
    (u : unitaryFiltration F K hquad lengths a ha) :
    sourceGradeAdjoint F K hquad lengths a
        (component K (CenteredJordanSumR2.weights lengths) a (u.val.val - 1)) =
      -component K (CenteredJordanSumR2.weights lengths) a (u.val.val - 1) :=
  component_sub_one_mem_rationalGrade F K hquad lengths a ha u

/-- Cayley of the same genuine unitary matrix, in the actual F-submodule. -/
def cayleyInRationalFiltration (a : ℤ) (ha : 0 < a)
    (u : unitaryFiltration F K hquad lengths a ha) : rationalFiltration F K hquad lengths a :=
  ⟨sourceCayley F K hquad lengths u.val.val,
    (cayleyInSkewFiltration F K hquad lengths a ha u).property⟩

/-- The linear skew projection recovers the literal group leading coordinate. -/
theorem leadingProjection_cayley (a : ℤ) (ha : 0 < a)
    (u : unitaryFiltration F K hquad lengths a ha) :
    (leadingProjection F K hquad lengths a
      (cayleyInRationalFiltration F K hquad lengths a ha u)).val =
        component K (CenteredJordanSumR2.weights lengths) a (u.val.val - 1) :=
  component_sourceCayley F K hquad lengths a ha u

end Feit.CenteredUnitaryLeadingProjectionR3
