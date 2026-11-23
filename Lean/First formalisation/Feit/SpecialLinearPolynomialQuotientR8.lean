import Feit.SpecialLinearStrictQuotientR8
import Feit.SpecialLinearStrictPolynomialSchemeR8
import Feit.HomogeneousQuotientDescentR8
import Feit.SpecialLinearCentralizerIntegralR6

/-! Actual polynomial Frobenius/graph/permutation descent between the
specified strict-subgroup quotients of the original split SL scheme.
The registered quotient input is the only external hypothesis. The target
strict subgroup is explicit; equality with a schematic image is separate.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.SpecialLinearPolynomialQuotientR8
open SpecialLinearStrictAlgebraicR8 SpecialLinearStrictQuotientR8
open SpecialLinearStrictPolynomialR8 AlgebraicHomogeneousQuotientStatementR8
open HomogeneousQuotientDescentR8
universe u
variable (K I : Type u) [Field K] [Fintype I] [DecidableEq I]
variable (p : ℕ) [Fact p.Prime] [CharP K p]
variable (w : I → ℤ) (r : ℕ) (b : Bool) (e : Equiv.Perm I)
variable (hQuotient : Statement K)

def induced : quotient K I w hQuotient ⟶ quotient K I (targetWeight I w b e) hQuotient :=
  inducedMap K (quotientData K I w hQuotient)
    (quotientData K I (targetWeight I w b e) hQuotient)
    (SpecialLinearPolynomialSchemeR8.word K I p r b e)
    (SpecialLinearStrictPolynomialSchemeR8.word K I p w r b e)
    (SpecialLinearStrictPolynomialSchemeR8.inclusion_square K I p w r b e)

/-- Positive-rank SL is reduced because its actual coordinate ring is an
integral domain. This is the precise ambient hypothesis for the old orbit
theorem, without a new smoothness or reducedness premise. -/
theorem ambient_reduced (i₀ : I) : IsReduced (ambientGroup K I).X.left := by
  letI := SpecialLinearCentralizerIntegralR6.special_isIntegral K I (fun _ => 0) i₀
  infer_instance

end Feit.SpecialLinearPolynomialQuotientR8
