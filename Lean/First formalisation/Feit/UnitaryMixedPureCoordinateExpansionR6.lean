import Feit.UnitaryMixedHCOperatorStatementR6
import Feit.UnitaryPureCommonCoordinatesR6

/-! Normalize the actual mixed operator vector using the registered pure
HC statement and genuine middle-character coordinates. The outside vector
is the proved transfer of the original fold through its own-rank labels.
Literal larger-torus folded-polynomial identification remains separate.
No mixed pairing, marked coefficient, or value identity is a premise. -/

noncomputable section
open scoped Classical
namespace Feit.UnitaryMixedPureCoordinateExpansionR6
open UnitaryCommonSchurLabelsR6 UnitaryCommonCharacterCoordinatesR6
open UnitaryCommonCoordinateTransferR6 UnitaryMixedHCOperatorStatementR6
open UnitaryPureHCLabelsR6 FiniteTorusDualLabelsR3 BoundedPermutationOrbitsR3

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
  (hHC : UnitaryPureHCStatementR6.PureInductionStatement F K L hquad e p psi h hb ht hJordan hGL hGU)
  (l v : ℕ)

def middleIndex (beta : UnitaryLabels F L v) : UnitaryCommonSchurLabelsR6.Index F L (2*l+v) v :=
  (labelEquiv F L p psi (2*l+v) v (Nat.le_add_left _ _)).symm beta

def commonFold (alpha : LowerLabel F K L hquad e l) : Space F L (2*l+v) (2*l) :=
  transfer F L p psi (2*l) (2*l+v) (2*l) le_rfl (Nat.le_add_right _ _) h hb ht
    (foldVector F K L hquad e p psi l alpha)

theorem middle_sign (beta : UnitaryLabels F L v) :
    sign F L p psi (2*l+v) v (Nat.le_add_left _ _) (middleIndex F L p psi l v beta) =
      (-1:ℂ)^FiniteDualSchurPolynomialsR3.unitarySignExponent F L v beta := by
  unfold sign middleIndex
  rw [Equiv.apply_symm_apply]

include hsep in
theorem middle_coordinates (beta : UnitaryLabels F L v) :
    coordinates F K L hquad e p psi h hb ht hJordan hGU (2*l+v) v (Nat.le_add_left _ _)
      (middleCharacter F K L hquad e h hb hJordan hGU v beta) =
      (-1:ℂ)^FiniteDualSchurPolynomialsR3.unitarySignExponent F L v beta •
        basis F L h hb ht (2*l+v) v (middleIndex F L p psi l v beta) := by
  have hc := coordinates_character F K L hquad e p psi h hb ht hJordan hGU
    (2*l+v) v (Nat.le_add_left _ _) hsep (middleIndex F L p psi l v beta)
  have he : character F K L hquad e p psi h hb hJordan hGU (2*l+v) v (Nat.le_add_left _ _)
      (middleIndex F L p psi l v beta)=middleCharacter F K L hquad e h hb hJordan hGU v beta := by
    unfold character middleIndex middleCharacter
    rw [Equiv.apply_symm_apply]
  rw [he,middle_sign] at hc
  exact hc

include hHC hsep in
theorem mixedVector_eq (hl : 0<l) (alpha : LowerLabel F K L hquad e l)
    (beta : UnitaryLabels F L v) :
    mixedVector F K L hquad e p psi h hb ht hJordan hGL hGU l v alpha beta =
      ((-1:ℂ)^l * (-1:ℂ)^FiniteDualSchurPolynomialsR3.unitarySignExponent F L v beta) •
        MultialphabetSymmetricMultiplicationR6.mul ℂ
          (orbitDegree (UnitaryCommonSchurLabelsR6.permutation F L (2*l+v))) (2*l+v)
          (commonFold F K L hquad e p psi h hb ht l v alpha)
          (basis F L h hb ht (2*l+v) v (middleIndex F L p psi l v beta)) := by
  unfold mixedVector pureInduced
  rw [UnitaryPureCommonCoordinatesR6.common_coordinates F K L hquad e p psi h hb ht
    hJordan hGL hGU hsep hHC l hl (2*l+v) (Nat.le_add_right _ _) alpha]
  rw [middle_coordinates F K L hquad e p psi h hb ht hJordan hGU hsep l v beta]
  exact MultialphabetSymmetricMultiplicationR6.mul_smul ℂ _ _ _ _ _ _

end Feit.UnitaryMixedPureCoordinateExpansionR6
