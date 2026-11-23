import Feit.SourceScalarTransposeDualityR6

/-! The exact direct-source to public-Weyl index equivalence on the actual
finite n!-torus, with the original psi unchanged. Its inverse is the actual
same-psi inverse label map applied to the transposed target. No character
classification or source interpretation is used. -/

noncomputable section
namespace Feit.SourceScalarDirectIndexEquivR6
open ActualSourceScalarLabelsR5 FiniteTorusDualLabelsR3
open FiniteDualSchurPolynomialsR3 FiniteMatrixPrimaryOrbitsR3

variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p) (n : ℕ)

def linearEquiv : LinearScalarLabels F L n ≃ LinearLabels F L n :=
  (ScalarLabelTransposeR6.transposeEquiv L (scalarFrobenius F L) (commonLevel n) n).trans
    (linearLabelsEquiv F L p psi n)

theorem linearEquiv_apply (alpha : LinearScalarLabels F L n) :
    linearEquiv F L p psi n alpha =
      transposeLinearLabel F L n (linearLabelsEquiv F L p psi n alpha) :=
  SourceScalarTransposeDualityR6.linear_dual_transpose F L p psi n alpha

theorem transposeLinearLabel_twice (mu : LinearLabels F L n) :
    transposeLinearLabel F L n (transposeLinearLabel F L n mu)=mu := by
  apply Subtype.ext
  funext o
  exact YoungDiagram.transpose_transpose _

theorem linearEquiv_symm (mu : LinearLabels F L n) :
    (linearEquiv F L p psi n).symm mu=
      (linearLabelsEquiv F L p psi n).symm (transposeLinearLabel F L n mu) := by
  apply (linearEquiv F L p psi n).injective
  rw [Equiv.apply_symm_apply,linearEquiv_apply,Equiv.apply_symm_apply,
    transposeLinearLabel_twice]

theorem exact_preimage (mu : LinearLabels F L n) :
    transposeLinearLabel F L n
      (linearLabelsEquiv F L p psi n
        ((linearLabelsEquiv F L p psi n).symm (transposeLinearLabel F L n mu)))=mu := by
  rw [Equiv.apply_symm_apply,transposeLinearLabel_twice]

end Feit.SourceScalarDirectIndexEquivR6
