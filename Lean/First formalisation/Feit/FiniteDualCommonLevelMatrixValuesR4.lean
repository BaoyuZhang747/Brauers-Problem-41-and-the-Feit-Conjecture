import Feit.FiniteDualCommonLevelCoordinatesR4
import Feit.FiniteDualGreenMatrixValuesR4

/-! Actual GL/GU formula values computed at any positive multiple of n!
using its genuine dual labels. Evaluation is at the same canonical actual
matrix primary index. Norm transport preserves these values, with no new
irreducible-character comparison or class-label map as an input. -/

noncomputable section
universe u v w t
namespace Feit.FiniteDualCommonLevelMatrixValuesR4
open FiniteTorusDualLabelsR3 FiniteTorusCommonLevelLabelsR3
open FiniteDualCommonLevelCoordinatesR4 FiniteDualGreenCoordinatesR3
open FiniteDualGreenMatrixValuesR4 FiniteGreenMatrixValuesR3
open FinitePrimaryBasisIndicesR3 NilpotentJordanBasisInputR3
open CenteredStandardUnitaryGroupR3

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)

section Linear
variable (F : Type w) [Field F] [Finite F] (L : Type u) [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hJordan : NilpotentJordanBasisInput.{u, max u v})
  {I : Type v} [Fintype I] [DecidableEq I]
  (M : ℕ) (hM : 0 < M) (hdiv : commonLevel (Fintype.card I) ∣ M)

def linearValueAt (lam : LinearLabelsAt F L (Fintype.card I) M hM)
    (g : (Matrix I I F)ˣ) : ℂ :=
  linearCoordinateAt F L (Fintype.card I) M hM hdiv h hb lam (linearIndex F L hJordan g)

theorem linearValueAt_labelsEquiv (lam : LinearLabels F L (Fintype.card I))
    (g : (Matrix I I F)ˣ) :
    linearValueAt h hb F L hJordan M hM hdiv
      (linearLabelsEquiv F L (Fintype.card I) M hM hdiv lam) g =
      linearValue h hb F L hJordan lam g :=
  linearCoordinateAt_labelsEquiv F L (Fintype.card I) M hM hdiv h hb lam _

theorem linearValueAt_conjugate (lam : LinearLabelsAt F L (Fintype.card I) M hM)
    (c g : (Matrix I I F)ˣ) :
    linearValueAt h hb F L hJordan M hM hdiv lam (c*g*c⁻¹) =
      linearValueAt h hb F L hJordan M hM hdiv lam g := by
  unfold linearValueAt
  rw [linearIndex_conjugate]

theorem linearValueAt_eq_backward (lam : LinearLabelsAt F L (Fintype.card I) M hM)
    (g : (Matrix I I F)ˣ) :
    linearValueAt h hb F L hJordan M hM hdiv lam g =
      linearValue h hb F L hJordan
        ((linearLabelsEquiv F L (Fintype.card I) M hM hdiv).symm lam) g := by
  simpa only [Equiv.apply_symm_apply] using
    linearValueAt_labelsEquiv h hb F L hJordan M hM hdiv
      ((linearLabelsEquiv F L (Fintype.card I) M hM hdiv).symm lam) g

end Linear

section Unitary
variable (F : Type w) [Field F] [Finite F] (K : Type t) [Field K] [Algebra F K]
  (L : Type u) [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
  (hJordan : NilpotentJordanBasisInput.{u,u}) (n M : ℕ) (hM : 0 < M)
  (hdiv : commonLevel n ∣ M)

def unitaryValueAt (lam : UnitaryLabelsAt F L n M hM)
    (g : standardGU F K hquad n) : ℂ :=
  unitaryCoordinateAt F L n M hM hdiv h hb lam (standardIndex F K L hquad e hJordan n g)

theorem unitaryValueAt_labelsEquiv (lam : UnitaryLabels F L n)
    (g : standardGU F K hquad n) :
    unitaryValueAt h hb F K L hquad e hJordan n M hM hdiv
      (unitaryLabelsEquiv F L n M hM hdiv lam) g =
      unitaryValue h hb F K L hquad e hJordan n lam g :=
  unitaryCoordinateAt_labelsEquiv F L n M hM hdiv h hb lam _

theorem unitaryValueAt_conjugate (lam : UnitaryLabelsAt F L n M hM)
    (c g : standardGU F K hquad n) :
    unitaryValueAt h hb F K L hquad e hJordan n M hM hdiv lam (c*g*c⁻¹) =
      unitaryValueAt h hb F K L hquad e hJordan n M hM hdiv lam g := by
  unfold unitaryValueAt
  rw [standardIndex_conjugate]

theorem unitaryValueAt_eq_backward (lam : UnitaryLabelsAt F L n M hM)
    (g : standardGU F K hquad n) :
    unitaryValueAt h hb F K L hquad e hJordan n M hM hdiv lam g =
      unitaryValue h hb F K L hquad e hJordan n
        ((unitaryLabelsEquiv F L n M hM hdiv).symm lam) g := by
  simpa only [Equiv.apply_symm_apply] using
    unitaryValueAt_labelsEquiv h hb F K L hquad e hJordan n M hM hdiv
      ((unitaryLabelsEquiv F L n M hM hdiv).symm lam) g

end Unitary
end Feit.FiniteDualCommonLevelMatrixValuesR4
