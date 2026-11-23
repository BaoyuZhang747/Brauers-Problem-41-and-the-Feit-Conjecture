import Feit.UnitaryCommonCharacterCoordinatesR6
import Feit.SignedCharacterCoordinateTransferR6

/-! Change the actual torus period and finite alphabet while retaining the
same own-rank canonical GU labels. The map is the genuine Schur-basis
transfer. Actual signed character coordinates and evaluation commute with
it by proof, without a new isometry or common-level comparison premise. -/

noncomputable section
open scoped Classical
namespace Feit.UnitaryCommonCoordinateTransferR6
open UnitaryCommonSchurLabelsR6 UnitaryCommonCharacterCoordinatesR6
open CenteredStandardUnitaryGroupR3

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (M N n : ℕ) (hm : n≤M) (hn : n≤N)

def indexEquiv : Index F L M n ≃ Index F L N n :=
  (labelEquiv F L p psi M n hm).trans (labelEquiv F L p psi N n hn).symm

theorem label_index (i : Index F L M n) :
    labelEquiv F L p psi N n hn (indexEquiv F L p psi M N n hm hn i) =
      labelEquiv F L p psi M n hm i :=
  Equiv.apply_symm_apply _ _

theorem sign_index (i : Index F L M n) :
    sign F L p psi N n hn (indexEquiv F L p psi M N n hm hn i) =
      sign F L p psi M n hm i := by
  unfold sign
  rw [label_index]

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (ht : HallLittlewoodSchurTriangularityR3.SchurTriangularityInput h)

def transfer : Space F L M n →ₗ[ℂ] Space F L N n :=
  SignedCharacterCoordinateTransferR6.transfer (basis F L h hb ht M n)
    (basis F L h hb ht N n) (indexEquiv F L p psi M N n hm hn)

theorem transfer_basis (i : Index F L M n) :
    transfer F L p psi M N n hm hn h hb ht (basis F L h hb ht M n i) =
      basis F L h hb ht N n (indexEquiv F L p psi M N n hm hn i) :=
  SignedCharacterCoordinateTransferR6.transfer_basis _ _ _ i

variable (K : Type) [Field K] [Algebra F K]
  (hquad : Module.finrank F K=2) (e : K →ₐ[F] L)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGU : FullGreenCharacterFormulaInputR4.UnitaryCharacterFormulaInput h hb hJordan)

local instance finiteAmbient : Finite (standardGU F K hquad n) := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

theorem character_index (i : Index F L M n) :
    character F K L hquad e p psi h hb hJordan hGU N n hn
      (indexEquiv F L p psi M N n hm hn i) =
      character F K L hquad e p psi h hb hJordan hGU M n hm i := by
  unfold character
  rw [label_index]

theorem evaluation_transfer (P : Space F L M n) :
    evaluation F K L hquad e p psi h hb ht hJordan hGU N n hn
      (transfer F L p psi M N n hm hn h hb ht P) =
      evaluation F K L hquad e p psi h hb ht hJordan hGU M n hm P :=
  SignedCharacterCoordinateTransferR6.evaluation_transfer _ _ _ _ _ _ _
    (character_index F L p psi M N n hm hn h hb K hquad e hJordan hGU)
    (sign_index F L p psi M N n hm hn) P

theorem transfer_coordinates (f : standardGU F K hquad n → ℂ) :
    transfer F L p psi M N n hm hn h hb ht
      (coordinates F K L hquad e p psi h hb ht hJordan hGU M n hm f) =
      coordinates F K L hquad e p psi h hb ht hJordan hGU N n hn f :=
  SignedCharacterCoordinateTransferR6.transfer_coordinates _ _ _ _ _ _ _
    (character_index F L p psi M N n hm hn h hb K hquad e hJordan hGU)
    (sign_index F L p psi M N n hm hn) f

end Feit.UnitaryCommonCoordinateTransferR6
