import Feit.NormalizedLinearSourceCharacterInterfaceR6
import Feit.SourceScalarTransposeDualityR6
import Feit.GreenAllRankCharactersR6
import Feit.SourcePacketCriterionR6

/-! Original published GL characters and their actual SL constituents.
This consumer uses the exact U/E2 pre-use acceptance and root
registration. The original rho association is explicit; the canonical
comparison is proved from the universal published value input. -/

noncomputable section
namespace Feit.SourceLinearCharacterIdentificationR6
open NormalizedLinearSourceCharacterInterfaceR6 ActualSourceScalarLabelsR5
open FiniteTorusDualLabelsR3 FiniteMatrixPrimaryOrbitsR3
open GreenAllRankCharactersR6

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGL : FullGreenCharacterFormulaInputR4.LinearCharacterFormulaInput h hb hJordan)
  (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (U : LinearSourceMap F L p psi (actualLinearTorusCoordinates F L))
  (hE2 : LinearPublishedEvaluation F L p psi h hb hJordan
    (actualLinearTorusCoordinates F L) U)
  (n : ℕ) (hn : 0<n) (alpha : LinearScalarLabels F L n)

local notation "alphaW" => ScalarLabelTransposeR6.transpose
  L (scalarFrobenius F L) (commonLevel n) n alpha

include hE2 in
theorem published_eq_canonical :
    U.character n hn alpha =
      linearFull h hb hJordan hGL F L n (linearLabelsEquiv F L p psi n alphaW) := by
  rw [SourceScalarTransposeDualityR6.linear_dual_transpose,
    linearFull_pos h hb hJordan hGL F L n hn]
  exact character_eq_canonical F L p psi h hb hJordan hGL
    (actualLinearTorusCoordinates F L) U hE2 n hn alpha

include hE2 in
theorem original_eq_canonical (rho : Irr ((Matrix (Fin n) (Fin n) F)ˣ))
    (hrho : rho=U.character n hn alpha) :
    rho=linearFull h hb hJordan hGL F L n (linearLabelsEquiv F L p psi n alphaW) :=
  hrho.trans (published_eq_canonical h hb hJordan hGL F L p psi U hE2 n hn alpha)

include hE2 in
theorem original_constituent_iff (rho : Irr ((Matrix (Fin n) (Fin n) F)ˣ))
    (hrho : rho=U.character n hn alpha)
    (chi : Irr (Matrix.SpecialLinearGroup (Fin n) F)) :
    Irr.LiesAbove Matrix.SpecialLinearGroup.toGL chi rho ↔
      Irr.LiesAbove Matrix.SpecialLinearGroup.toGL chi
        (linearFull h hb hJordan hGL F L n (linearLabelsEquiv F L p psi n alphaW)) := by
  rw [original_eq_canonical h hb hJordan hGL F L p psi U hE2 n hn alpha rho hrho]

theorem staircase_transpose
    (hstairs : ∀o,∃a,alpha.val o=StaircaseYoungDiagramsR2.staircase a) :
    alphaW=alpha := by
  apply Subtype.ext
  funext o
  obtain ⟨a,ha⟩ := hstairs o
  change (alpha.val o).transpose=alpha.val o
  rw [ha,StaircaseYoungDiagramsR2.staircase_transpose]

include hE2 in
theorem original_staircase_eq (rho : Irr ((Matrix (Fin n) (Fin n) F)ˣ))
    (hrho : rho=U.character n hn alpha)
    (hstairs : ∀o,∃a,alpha.val o=StaircaseYoungDiagramsR2.staircase a) :
    rho=SourcePacketCriterionR6.linearRho h hb hJordan hGL F L n hn p psi alpha := by
  have he := original_eq_canonical h hb hJordan hGL F L p psi U hE2 n hn alpha rho hrho
  rw [staircase_transpose F L n alpha hstairs,
    linearFull_pos h hb hJordan hGL F L n hn] at he
  exact he

include hE2 in
theorem original_staircase_constituent_iff
    (rho : Irr ((Matrix (Fin n) (Fin n) F)ˣ)) (hrho : rho=U.character n hn alpha)
    (hstairs : ∀o,∃a,alpha.val o=StaircaseYoungDiagramsR2.staircase a)
    (chi : Irr (Matrix.SpecialLinearGroup (Fin n) F)) :
    Irr.LiesAbove Matrix.SpecialLinearGroup.toGL chi rho ↔
      Irr.LiesAbove Matrix.SpecialLinearGroup.toGL chi
        (SourcePacketCriterionR6.linearRho h hb hJordan hGL F L n hn p psi alpha) := by
  rw [original_staircase_eq h hb hJordan hGL F L p psi U hE2 n hn alpha rho hrho hstairs]

end Feit.SourceLinearCharacterIdentificationR6
