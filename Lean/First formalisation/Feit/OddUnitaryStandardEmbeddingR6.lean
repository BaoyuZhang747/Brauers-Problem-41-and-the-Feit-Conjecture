import Feit.OddUnitaryTraceGramR6
import Feit.OddUnitaryDeterminantNormR6
import Feit.FiniteHermitianIsometryStatementR6
import Feit.StandardUnitaryDeterminantQuotientR3

/-! Actual odd-degree source torus embedding into the identity-Gram finite
unitary group. The Gram matrix, its nondegeneracy and the multiplication
action are proved from the same-L trace carrier. The sole standardization
input is the separately registered universal finite Hermitian isometry
theorem; the source torus determinant is derived and unchanged. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.OddUnitaryStandardEmbeddingR6
open OddUnitaryTraceGramR6 QuadraticFiniteFieldTraceOneR2
open FiniteTorusCharacterFourierR3 FiniteUnitaryEigenKernelProfilesR3
open CenteredStandardUnitaryGroupR3 HermitianIsometryGroupEquivR3
open QuadraticOutsidePairingR6 ScalarTorusNormDivisorsR3

variable (F K L : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K=2) (e : K →ₐ[F] L) (r : ℕ)
  (hr : 0<r) (ho : Odd r)
  (hGrove : FiniteHermitianIsometryStatementR6.Statement F K hquad)

/-- The actual change of basis supplied by the universal classification,
applied to the already constructed trace Gram matrix. -/
def isometry : (Matrix (Fin r) (Fin r) K)ˣ :=
  (hGrove r (gram F K L hquad e r hr ho) (gram_hermitian F K L hquad e r hr ho)).choose

theorem isometry_gram :
    ((isometry F K L hquad e r hr ho hGrove).val.map (sigma F K hquad)).transpose *
      (gram F K L hquad e r hr ho).val * (isometry F K L hquad e r hr ho hGrove).val=1 :=
  (hGrove r (gram F K L hquad e r hr ho) (gram_hermitian F K L hquad e r hr ho)).choose_spec

def embedding : fixedTorus (inverseFrobenius F L) r →* standardGU F K hquad r :=
  (groupEquiv (sigma F K hquad).toRingEquiv (gram F K L hquad e r hr ho) 1
    (isometry F K L hquad e r hr ho hGrove) (isometry_gram F K L hquad e r hr ho hGrove)).symm.toMonoidHom.comp
      (representation F K L hquad e r hr ho)

theorem embedding_val (x : fixedTorus (inverseFrobenius F L) r) :
    (embedding F K L hquad e r hr ho hGrove x).val=
      (isometry F K L hquad e r hr ho hGrove)⁻¹ *
        OddUnitaryTorusActionR6.regular F K L hquad e r hr x *
          isometry F K L hquad e r hr ho hGrove := rfl

theorem embedding_injective : Function.Injective (embedding F K L hquad e r hr ho hGrove) :=
  (groupEquiv (sigma F K hquad).toRingEquiv (gram F K L hquad e r hr ho) 1
    (isometry F K L hquad e r hr ho hGrove) (isometry_gram F K L hquad e r hr ho hGrove)).symm.injective.comp
      (representation_injective F K L hquad e r hr ho)

theorem embedding_det (x : fixedTorus (inverseFrobenius F L) r) :
    Matrix.GeneralLinearGroup.det (embedding F K L hquad e r hr ho hGrove x).val=
      Matrix.GeneralLinearGroup.det (OddUnitaryTorusActionR6.regular F K L hquad e r hr x) := by
  rw [embedding_val,map_mul,map_mul,map_inv]
  rw [mul_right_comm,inv_mul_cancel,one_mul]

theorem determinant_torusNorm (x : fixedTorus (inverseFrobenius F L) r) :
    embeddedUnit F K L e
      (StandardUnitaryDeterminantQuotientR3.determinantHom F K hquad r
        (embedding F K L hquad e r hr ho hGrove x)).val=
      (normTo (inverseFrobenius F L) r 1 (one_dvd r) x).val := by
  change embeddedUnit F K L e (Matrix.GeneralLinearGroup.det
    (embedding F K L hquad e r hr ho hGrove x).val)=_
  rw [embedding_det]
  exact OddUnitaryDeterminantNormR6.determinant_original_norm F K L hquad e r hr ho x

end Feit.OddUnitaryStandardEmbeddingR6
