import Feit.ScalarLabelTransposeR6
import Feit.GeometricSourceLabelConventionsR6

/-! Transpose commutes with the original same-psi scalar/dual label
equivalences and actual scalar actions. Hence the scalar fixedness of the
partition-valued labels is unchanged, without replacing the pairing or
assuming self-transpose diagrams. No geometric character identification. -/

noncomputable section
namespace Feit.SourceScalarTransposeDualityR6
open ActualSourceScalarLabelsR5 FiniteTorusDualLabelsR3
open FiniteDualSchurPolynomialsR3 FiniteTorusCharacterFourierR3
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelTransposeR6

variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p) (n : ℕ)

theorem linear_dual_transpose (lam : LinearScalarLabels F L n) :
    linearLabelsEquiv F L p psi n
      (transpose L (scalarFrobenius F L) (commonLevel n) n lam)=
      transposeLinearLabel F L n (linearLabelsEquiv F L p psi n lam) := by
  apply Subtype.ext
  funext o
  obtain ⟨s,rfl⟩ := (linearOrbitEquiv F L p psi n).surjective o
  simp only [linearLabelsEquiv_apply,transpose_apply,transposeLinearLabel]

theorem unitary_dual_transpose (lam : UnitaryScalarLabels F L n) :
    unitaryLabelsEquiv F L p psi n
      (transpose L (inverseFrobenius F L) (commonLevel n) n lam)=
      transposeUnitaryLabel F L n (unitaryLabelsEquiv F L p psi n lam) := by
  apply Subtype.ext
  funext o
  obtain ⟨s,rfl⟩ := (unitaryOrbitEquiv F L p psi n).surjective o
  simp only [unitaryLabelsEquiv_apply,transpose_apply,transposeUnitaryLabel]

theorem linear_scalar_transpose (c : fixedTorus (scalarFrobenius F L) 1)
    (lam : LinearScalarLabels F L n) :
    linearScalarAction F L p psi n c
      (transpose L (scalarFrobenius F L) (commonLevel n) n lam)=
      transpose L (scalarFrobenius F L) (commonLevel n) n
        (linearScalarAction F L p psi n c lam) := by
  apply Subtype.ext
  funext o
  rfl

theorem unitary_scalar_transpose (c : fixedTorus (inverseFrobenius F L) 1)
    (lam : UnitaryScalarLabels F L n) :
    unitaryScalarAction F L p psi n c
      (transpose L (inverseFrobenius F L) (commonLevel n) n lam)=
      transpose L (inverseFrobenius F L) (commonLevel n) n
        (unitaryScalarAction F L p psi n c lam) := by
  apply Subtype.ext
  funext o
  rfl

theorem linear_scalar_fixed_iff (c : fixedTorus (scalarFrobenius F L) 1)
    (lam : LinearScalarLabels F L n) :
    linearScalarAction F L p psi n c
      (transpose L (scalarFrobenius F L) (commonLevel n) n lam)=
        transpose L (scalarFrobenius F L) (commonLevel n) n lam ↔
      linearScalarAction F L p psi n c lam=lam := by
  rw [linear_scalar_transpose]
  exact (transposeEquiv L (scalarFrobenius F L) (commonLevel n) n).injective.eq_iff

theorem unitary_scalar_fixed_iff (c : fixedTorus (inverseFrobenius F L) 1)
    (lam : UnitaryScalarLabels F L n) :
    unitaryScalarAction F L p psi n c
      (transpose L (inverseFrobenius F L) (commonLevel n) n lam)=
        transpose L (inverseFrobenius F L) (commonLevel n) n lam ↔
      unitaryScalarAction F L p psi n c lam=lam := by
  rw [unitary_scalar_transpose]
  exact (transposeEquiv L (inverseFrobenius F L) (commonLevel n) n).injective.eq_iff

end Feit.SourceScalarTransposeDualityR6
