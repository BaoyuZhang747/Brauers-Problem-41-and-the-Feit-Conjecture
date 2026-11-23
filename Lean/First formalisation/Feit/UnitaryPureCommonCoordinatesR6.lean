import Feit.UnitaryCommonCoordinateTransferR6
import Feit.UnitaryPureHCExpansionR6

/-! The registered pure HC identity in the actual signed coordinates at any
larger common period and finite alphabet. Only the pure input is used. The
transfer is the proved basis transfer through original own-rank labels;
identifying it with a literal larger-torus folded polynomial is separate. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.UnitaryPureCommonCoordinatesR6
open UnitaryCommonSchurLabelsR6 UnitaryCommonCharacterCoordinatesR6
open UnitaryCommonCoordinateTransferR6 UnitaryPureHCStatementR6
open CenteredStandardUnitaryGroupR3 MarkedUnitaryParabolicSupplementR6

variable (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K=2) (e : K →ₐ[F] L)
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (ht : HallLittlewoodSchurTriangularityR3.SchurTriangularityInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGL : FullGreenCharacterFormulaInputR4.LinearCharacterFormulaInput h hb hJordan)
  (hGU : FullGreenCharacterFormulaInputR4.UnitaryCharacterFormulaInput h hb hJordan)
  (hsep : FullGreenFormulaClassificationInputR5.UnitaryFormulaInjectivityInput h hb hJordan)
  (hHC : PureInductionStatement F K L hquad e p psi h hb ht hJordan hGL hGU)
  (l : ℕ)

local instance finiteAmbient (n : ℕ) : Finite (standardGU F K hquad n) := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

theorem own_label (i : Index F L (2*l) (2*l)) :
    labelEquiv F L p psi (2*l) (2*l) le_rfl i =
      UnitaryPureHCLabelsR6.upperLabel F L p psi l i := rfl

include hHC hsep in
theorem own_coordinates (hl : 0<l) (alpha : UnitaryPureHCLabelsR6.LowerLabel F K L hquad e l) :
    coordinates F K L hquad e p psi h hb ht hJordan hGU (2*l) (2*l) le_rfl
      (inducedCharacterFunction (standardParabolic F K hquad l 0)
        (inflated F K L hquad e h hb hJordan hGL l alpha)) =
      (-1:ℂ)^l • UnitaryPureHCLabelsR6.foldVector F K L hquad e p psi l alpha := by
  apply (basis F L h hb ht (2*l) (2*l)).repr.injective
  ext i
  rw [map_smul]
  change (basis F L h hb ht (2*l) (2*l)).repr
      (SignedCharacterCoordinatesR6.coordinates _ _ _ _) i = _
  rw [SignedCharacterCoordinatesR6.coordinates_repr]
  change canonicalSign F L p psi l i *
    characterInnerProduct (upperCharacter F K L hquad e p psi h hb hJordan hGU l i)
      (inducedCharacterFunction (standardParabolic F K hquad l 0)
        (inflated F K L hquad e h hb hJordan hGL l alpha)) =
      (-1:ℂ)^l * coefficient F K L hquad e p psi h hb ht l alpha i
  rw [UnitaryPureHCExpansionR6.pairing_index F K L hquad e p psi h hb ht
    hJordan hGL hGU hsep hHC l hl alpha i]
  have hs : canonicalSign F L p psi l i * canonicalSign F L p psi l i = 1 :=
    sign_square F L p psi (2*l) (2*l) le_rfl i
  calc
    _ = (-1:ℂ)^l * (canonicalSign F L p psi l i * canonicalSign F L p psi l i) *
        coefficient F K L hquad e p psi h hb ht l alpha i := by ring
    _ = _ := by rw [hs, mul_one]

include hHC hsep in
theorem common_coordinates (hl : 0<l) (N : ℕ) (hn : 2*l≤N)
    (alpha : UnitaryPureHCLabelsR6.LowerLabel F K L hquad e l) :
    coordinates F K L hquad e p psi h hb ht hJordan hGU N (2*l) hn
      (inducedCharacterFunction (standardParabolic F K hquad l 0)
        (inflated F K L hquad e h hb hJordan hGL l alpha)) =
      (-1:ℂ)^l • transfer F L p psi (2*l) N (2*l) le_rfl hn h hb ht
        (UnitaryPureHCLabelsR6.foldVector F K L hquad e p psi l alpha) := by
  rw [← transfer_coordinates F L p psi (2*l) N (2*l) le_rfl hn h hb ht
    K hquad e hJordan hGU]
  rw [own_coordinates F K L hquad e p psi h hb ht hJordan hGL hGU hsep hHC l hl alpha]
  exact map_smul _ _ _

end Feit.UnitaryPureCommonCoordinatesR6
