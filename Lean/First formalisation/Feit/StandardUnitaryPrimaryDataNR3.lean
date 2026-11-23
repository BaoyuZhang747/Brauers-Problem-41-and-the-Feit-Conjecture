import Feit.StandardUnitaryPrimaryDataR3

/-! Canonical primary data on the common standard GU(n), with no string
family parameter. The internal one-string form is constructed for every n,
including zero. The value theorem retains the literal standard matrix. -/

noncomputable section
universe u w t
namespace Feit.StandardUnitaryPrimaryDataNR3
open StandardUnitaryPrimaryDataR3 CenteredStandardUnitaryGroupR3
open FiniteScalarFrobeniusOrbitsR3 MatrixPrimaryPartitionR3 NilpotentJordanBasisInputR3
open scoped BigOperators

variable (F : Type w) [Field F] [Finite F] (K : Type t) [Field K] [Algebra F K]
  (L : Type u) [Field L] [Algebra F L] [Algebra.IsAlgebraic F L]
  (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
  (hJordan : NilpotentJordanBasisInput.{u, u}) (n : ℕ)

def standardDataN : standardGU F K hquad n → UnitaryOrbits F L n → YoungDiagram := by
  exact
    (standardData F K L hquad e hJordan (fun _ : PUnit => n))

theorem standardDataN_value : ∀ (g : standardGU F K hquad n)
    (q : UnitaryOrbits F L n) (a : Lˣ), Quotient.mk _ a = q.val →
    standardDataN F K L hquad e hJordan n g q =
      primaryPartition hJordan (g.val.val.map e) (a : L) := by
  exact
    (standardData_value F K L hquad e hJordan (fun _ : PUnit => n))

theorem standardDataN_total_degree [IsAlgClosed L] : ∀ g : standardGU F K hquad n,
    (∑ q : UnitaryOrbits F L n, unitaryDegree F L q *
      (standardDataN F K L hquad e hJordan n g q).card) = n := by
  exact
    (standardData_total_degree F K L hquad e hJordan (fun _ : PUnit => n))

theorem standardDataN_conjugate : ∀ c g : standardGU F K hquad n,
    standardDataN F K L hquad e hJordan n (c * g * c⁻¹) =
      standardDataN F K L hquad e hJordan n g := by
  exact
    (standardData_conjugate F K L hquad e hJordan (fun _ : PUnit => n))

end Feit.StandardUnitaryPrimaryDataNR3

