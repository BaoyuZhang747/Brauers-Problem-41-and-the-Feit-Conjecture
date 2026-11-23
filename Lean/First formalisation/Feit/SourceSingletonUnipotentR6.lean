import Feit.SourceSingletonIdentityLabelR6
import Feit.TrivialDualGreenCharactersR6
import Feit.FullGreenCharacterDeterminantR5

/-! The canonical k=1 uniform source character is a determinant twist of
the existing unipotent staircase character. The actual determinant-one
restrictions agree. Source: typea_assembly.tex33--37. This proves the literal
formula/character join and does not add a geometric-rho identification. -/

noncomputable section
namespace Feit.SourceSingletonUnipotentR6
open SourceSingletonScalarTwistR6 SourceSingletonIdentityLabelR6
open OrdinaryUniformActualLabelsR6 OrdinaryUniformTorusLabelR6
open OrdinaryUniformRootCosetR6 ActualSourceScalarLabelsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open FullGreenFormulaCharactersR4 FullGreenCharacterDeterminantR5
open DeterminantTorusCharactersR5 NilpotentJordanBasisInputR3
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInput.{0,0})

section Linear
variable (hGL : FullGreenCharacterFormulaInputR4.LinearCharacterFormulaInput h hb hJordan)
  (hUnip : GreenCharacterFormulaInputR3.LinearCharacterFormulaInput h hb hJordan)
  (F L : Type) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (lam : Lˣ) (a : ℕ) (ha : 0<a)
  (hstable : Stable (scalarFrobenius F L) 1 lam)

theorem linear_twist_unipotent :
    (linearCharacter h hb hJordan hGL F L (rank 1 a) (rank_pos ha)
      (linearDualLabel F L p ψ 1 (by simp) lam a ha hstable)).twist
      (linearLine F L (Fin (rank 1 a)) (linearPairing F L p ψ 1 Nat.one_pos
        (scalar (scalarFrobenius F L) lam hstable)⁻¹)) =
    GreenFormulaCharactersR3.linearCharacter h hb hJordan hUnip F L
      (rank 1 a) (rank_pos ha) (staircasePartition a) := by
  rw [← linearCharacter_twist]
  change linearCharacter h hb hJordan hGL F L (rank 1 a) (rank_pos ha)
    (FiniteTorusDeterminantLabelsR5.linearLabels F L (rank 1 a) _
      (linearLabelsEquiv F L p ψ (rank 1 a)
        (linearScalarLabel F L p ψ 1 (by simp) lam a ha hstable))) = _
  rw [← linearLabelsEquiv_scalar]
  have hs := labels_remove_scalar (scalarFrobenius F L) lam F p ψ
    (Nat.card F) (linear_power F L) (linear_cast_zero F L) hstable a ha
  change linearScalarAction F L p ψ (rank 1 a)
    (scalar (scalarFrobenius F L) lam hstable)⁻¹
    (linearScalarLabel F L p ψ 1 (by simp) lam a ha hstable) =
    linearScalarLabel F L p ψ 1 (by simp) 1 a ha
      (identity_stable (scalarFrobenius F L)) at hs
  rw [hs]
  change linearCharacter h hb hJordan hGL F L (rank 1 a) (rank_pos ha)
    (linearDualLabel F L p ψ 1 (by simp) 1 a ha _) = _
  rw [linear_identity_label]
  exact TrivialDualGreenCharactersR6.linear_character h hb hJordan F L hGL hUnip
    (rank 1 a) (rank_pos ha) (staircasePartition a)

theorem linear_restriction (g : Matrix.SpecialLinearGroup (Fin (rank 1 a)) F) :
    linearCharacter h hb hJordan hGL F L (rank 1 a) (rank_pos ha)
      (linearDualLabel F L p ψ 1 (by simp) lam a ha hstable)
      (Matrix.SpecialLinearGroup.toGL g) =
    GreenFormulaCharactersR3.linearCharacter h hb hJordan hUnip F L
      (rank 1 a) (rank_pos ha) (staircasePartition a)
      (Matrix.SpecialLinearGroup.toGL g) := by
  letI : NeZero (rank 1 a) := ⟨(rank_pos ha).ne'⟩
  have hv := congrArg (fun χ : Irr ((Matrix (Fin (rank 1 a)) (Fin (rank 1 a)) F)ˣ) =>
    χ (Matrix.SpecialLinearGroup.toGL g))
      (linear_twist_unipotent h hb hJordan hGL hUnip F L p ψ lam a ha hstable)
  simpa only [Irr.twist_apply, linearLine_apply, GeneralLinearDeterminantQuotientR3.determinant_toGL,
    map_one, Units.val_one, one_mul] using hv

end Linear

section Unitary
variable (hGU : FullGreenCharacterFormulaInputR4.UnitaryCharacterFormulaInput h hb hJordan)
  (hUnip : GreenCharacterFormulaInputR3.UnitaryCharacterFormulaInput h hb hJordan)
  (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [IsAlgClosed L] [Algebra F L] [Algebra.IsAlgebraic F L]
  (hquad : Module.finrank F K=2) (e : K →ₐ[F] L)
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (lam : Lˣ) (a : ℕ) (ha : 0<a)
  (hstable : Stable (inverseFrobenius F L) 1 lam)

theorem unitary_twist_unipotent :
    (unitaryCharacter h hb hJordan hGU F K L hquad e (rank 1 a) (rank_pos ha)
      (unitaryDualLabel F L p ψ 1 (by simp) lam a ha hstable)).twist
      (unitaryLine F K L hquad e (rank 1 a) (unitaryPairing F L p ψ 1 Nat.one_pos
        (scalar (inverseFrobenius F L) lam hstable)⁻¹)) =
    GreenFormulaCharactersR3.unitaryCharacter h hb hJordan hUnip F K L hquad e
      (rank 1 a) (rank_pos ha) (staircasePartition a) := by
  rw [← unitaryCharacter_twist]
  change unitaryCharacter h hb hJordan hGU F K L hquad e (rank 1 a) (rank_pos ha)
    (FiniteTorusDeterminantLabelsR5.unitaryLabels F L (rank 1 a) _
      (unitaryLabelsEquiv F L p ψ (rank 1 a)
        (unitaryScalarLabel F L p ψ 1 (by simp) lam a ha hstable))) = _
  rw [← unitaryLabelsEquiv_scalar]
  have hs := labels_remove_scalar (inverseFrobenius F L) lam F p ψ
    (-(Nat.card F : ℤ)) (unitary_power F L) (unitary_cast_zero F L) hstable a ha
  change unitaryScalarAction F L p ψ (rank 1 a)
    (scalar (inverseFrobenius F L) lam hstable)⁻¹
    (unitaryScalarLabel F L p ψ 1 (by simp) lam a ha hstable) =
    unitaryScalarLabel F L p ψ 1 (by simp) 1 a ha
      (identity_stable (inverseFrobenius F L)) at hs
  rw [hs]
  change unitaryCharacter h hb hJordan hGU F K L hquad e (rank 1 a) (rank_pos ha)
    (unitaryDualLabel F L p ψ 1 (by simp) 1 a ha _) = _
  rw [unitary_identity_label]
  exact TrivialDualGreenCharactersR6.unitary_character h hb hJordan F L K hquad e hGU hUnip
    (rank 1 a) (rank_pos ha) (staircasePartition a)

theorem unitary_restriction (g : standardSU F K hquad (rank 1 a)) :
    unitaryCharacter h hb hJordan hGU F K L hquad e (rank 1 a) (rank_pos ha)
      (unitaryDualLabel F L p ψ 1 (by simp) lam a ha hstable)
      (toGU F K hquad (rank 1 a) g) =
    GreenFormulaCharactersR3.unitaryCharacter h hb hJordan hUnip F K L hquad e
      (rank 1 a) (rank_pos ha) (staircasePartition a)
      (toGU F K hquad (rank 1 a) g) := by
  have hv := congrArg (fun χ : Irr (standardGU F K hquad (rank 1 a)) =>
    χ (toGU F K hquad (rank 1 a) g))
      (unitary_twist_unipotent h hb hJordan hGU hUnip F K L hquad e p ψ lam a ha hstable)
  simpa only [Irr.twist_apply, unitaryLine_apply,
    StandardUnitaryDeterminantQuotientR3.determinantHom_toGU,
    map_one, Units.val_one, one_mul] using hv

end Unitary
end Feit.SourceSingletonUnipotentR6
