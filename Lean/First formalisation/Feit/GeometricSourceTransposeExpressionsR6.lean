import Feit.SourceScalarTransposeDualityR6

/-! Exact general convention conversion of the constructed Weyl and direct
Schur expressions. The same-psi scalar label is transposed explicitly.
Both directions are proved and the full GU sign is retained. These are
finite algebraic identities only, not a geometric-rho association. -/

noncomputable section
open scoped BigOperators
namespace Feit.GeometricSourceTransposeExpressionsR6
open ActualSourceScalarLabelsR5 FiniteTorusDualLabelsR3
open FiniteDualSchurPolynomialsR3 FiniteTorusCharacterFourierR3
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelTransposeR6 SourceScalarTransposeDualityR6

variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p) (n : ℕ)

theorem linear_expression (lam : LinearScalarLabels F L n) :
    linearExpression F L n (linearLabelsEquiv F L p psi n lam)=
      linearSchurProduct F L n (linearLabelsEquiv F L p psi n
        (transpose L (scalarFrobenius F L) (commonLevel n) n lam)) := by
  rw [linear_dual_transpose,linearExpression_eq_direct]

theorem unitary_expression (lam : UnitaryScalarLabels F L n) :
    unitaryExpression F L n (unitaryLabelsEquiv F L p psi n lam)=
      directUnitaryExpression F L n (unitaryLabelsEquiv F L p psi n
        (transpose L (inverseFrobenius F L) (commonLevel n) n lam)) := by
  rw [unitary_dual_transpose,unitaryExpression_eq_direct]

theorem linear_expression_transpose (lam : LinearScalarLabels F L n) :
    linearExpression F L n (linearLabelsEquiv F L p psi n
      (transpose L (scalarFrobenius F L) (commonLevel n) n lam))=
        linearSchurProduct F L n (linearLabelsEquiv F L p psi n lam) := by
  rw [linear_expression,transpose_transpose]

theorem unitary_expression_transpose (lam : UnitaryScalarLabels F L n) :
    unitaryExpression F L n (unitaryLabelsEquiv F L p psi n
      (transpose L (inverseFrobenius F L) (commonLevel n) n lam))=
        directUnitaryExpression F L n (unitaryLabelsEquiv F L p psi n lam) := by
  rw [unitary_expression,transpose_transpose]

local instance unitaryScalarFinite : Finite (UnitaryScalarOrbits F L n) :=
  Finite.of_injective Subtype.val Subtype.val_injective
local instance unitaryScalarFintype : Fintype (UnitaryScalarOrbits F L n) := Fintype.ofFinite _

theorem unitary_transpose_signExponent (lam : UnitaryScalarLabels F L n) :
    unitarySignExponent F L n (unitaryLabelsEquiv F L p psi n
      (transpose L (inverseFrobenius F L) (commonLevel n) n lam))=
      n/2 + ∑o : UnitaryScalarOrbits F L n,
        BoundedPermutationOrbitsR3.degree
          (torusAutomorphism (inverseFrobenius F L) (commonLevel n)).toEquiv o *
            FiniteGreenAlphabetR3.partitionStatistic (lam.val o) := by
  rw [GeometricSourceLabelConventionsR6.unitary_signExponent_source]
  simp only [transpose_apply,YoungDiagram.transpose_transpose]

end Feit.GeometricSourceTransposeExpressionsR6
