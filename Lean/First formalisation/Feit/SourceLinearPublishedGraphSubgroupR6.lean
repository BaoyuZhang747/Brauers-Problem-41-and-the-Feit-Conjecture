import Feit.SourceLinearRationalGraphSubgroupR6
import Feit.SourceLinearGraphDatumR6

/-! An actual corrected graph fixing the original SL constituent supplies
the graph scalar and point-weight invariance. The SAME all-pair weights
therefore give actual rational GL/SL subgroups in the original rank, using
the SAME chosen Lang coordinates. A moved supported orbit proves properness.
No scalar-invariance, Frobenius-stability, commutant or subgroup-comparison
premise is supplied; the moved-orbit branch and old inputs remain visible.
This does not identify these finite subgroups as rational points of a Levi. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceLinearPublishedGraphSubgroupR6
open Matrix ActualSourceScalarLabelsR5 FiniteTorusDualLabelsR3 FiniteMatrixPrimaryOrbitsR3
open NormalizedLinearSourceCharacterInterfaceR6 SourcePacketCriterionR6
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGL : FullGreenCharacterFormulaInputR4.LinearCharacterFormulaInput h hb hJordan)
  (hsep : FullGreenFormulaClassificationInputR5.LinearFormulaInjectivityInput h hb hJordan)
  (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (U : LinearSourceMap F L p psi (actualLinearTorusCoordinates F L))
  (hE2 : LinearPublishedEvaluation F L p psi h hb hJordan (actualLinearTorusCoordinates F L) U)
  (n : ℕ) (hn : 0<n) (alpha : LinearScalarLabels F L n)
  (rho : Irr (Matrix (Fin n) (Fin n) F)ˣ) (hrho : rho=U.character n hn alpha)
  (chi : Irr (SpecialLinearGroup (Fin n) F))
  (hchi : Irr.LiesAbove SpecialLinearGroup.toGL chi rho)
  (gGamma : (Matrix (Fin n) (Fin n) F)ˣ)
  (hfixGamma : Irr.automorphism
    (LinearMatrixConjugationR3.specialLinear gGamma*StandardLinearAutomorphismsR3.graph F (Fin n)) chi=chi)

local instance torusFintype : Fintype (FiniteTorusCharacterFourierR3.fixedTorus
    (scalarFrobenius F L) (commonLevel n)) := Fintype.ofFinite _

variable (hLang : FiniteClassicalLangStatementR6.LinearStatement F L)

def subgroupL : Subgroup (GeneralLinearGroup (Fin n) F) :=
  SourceLinearRationalGraphSubgroupR6.subgroupL F L (commonLevel n) n alpha hn hLang
    (SourceLinearGraphDatumR6.graphScalar h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma)
    (SourceLinearGraphDatumR6.graphInvariant h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma)

def subgroupM : Subgroup (SpecialLinearGroup (Fin n) F) :=
  SourceLinearRationalGraphSubgroupR6.subgroupM F L (commonLevel n) n alpha hn hLang
    (SourceLinearGraphDatumR6.graphScalar h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma)
    (SourceLinearGraphDatumR6.graphInvariant h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma)

theorem subgroupM_eq_comap :
    subgroupM h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma hLang =
      (subgroupL h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma hLang).comap SpecialLinearGroup.toGL :=
  SourceLinearRationalGraphSubgroupR6.subgroupM_eq_comap F L (commonLevel n) n alpha hn hLang _ _

theorem source_frobenius_stable
    (g : GeneralLinearGroup (Index L (scalarFrobenius F L) (commonLevel n) n alpha) L) :
    SourceLinearFrobeniusCentralizerR6.corrected F L (commonLevel n) n alpha g∈
      GeneralLinearWeightCentralizerR6.centralizer _
        (SourceLinearGraphDatumR6.weights h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) L ↔
    g∈GeneralLinearWeightCentralizerR6.centralizer _
      (SourceLinearGraphDatumR6.weights h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) L :=
  SourceLinearRationalGraphSubgroupR6.source_frobenius_stable
    F L (commonLevel n) n alpha _ _ g

theorem fullProjective_le :
    FullProjectiveCentralizerR6.fullCentralizer F (Fin n)
      (SourceLinearLangChoiceR6.sourcePoint F L (commonLevel n) n alpha hn hLang) ≤
        subgroupL h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma hLang :=
  SourceLinearRationalGraphSubgroupR6.fullProjective_le F L (commonLevel n) n alpha hn hLang _ _

theorem special_fullProjective_le :
    (FullProjectiveCentralizerR6.fullCentralizer F (Fin n)
      (SourceLinearLangChoiceR6.sourcePoint F L (commonLevel n) n alpha hn hLang)).comap
        SpecialLinearGroup.toGL ≤ subgroupM h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma hLang :=
  SourceLinearRationalGraphSubgroupR6.special_fullProjective_le F L (commonLevel n) n alpha hn hLang _ _

theorem sourcePoint_mem : SourceLinearLangChoiceR6.sourcePoint F L (commonLevel n) n alpha hn hLang∈
    subgroupL h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma hLang :=
  SourceLinearRationalGraphSubgroupR6.sourcePoint_mem F L (commonLevel n) n alpha hn hLang _ _

theorem proper_of_moved_orbit (a : Lˣ) (ha : weight L (scalarFrobenius F L) (commonLevel n) n alpha a≠0)
    (hne : a⁻¹*((SourceLinearGraphDatumR6.graphScalar h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma)*a⁻¹)∉
      WeightedScalarStabilizerR6.stabilizer (weight L (scalarFrobenius F L) (commonLevel n) n alpha)) :
    subgroupL h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma hLang < ⊤ ∧
      subgroupM h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma hLang < ⊤ :=
  ⟨SourceLinearRationalGraphSubgroupR6.subgroupL_proper F L (commonLevel n) n alpha hn hLang _ _ a ha hne,
    SourceLinearRationalGraphSubgroupR6.subgroupM_proper F L (commonLevel n) n alpha hn hLang _ _ a ha hne⟩

end Feit.SourceLinearPublishedGraphSubgroupR6
