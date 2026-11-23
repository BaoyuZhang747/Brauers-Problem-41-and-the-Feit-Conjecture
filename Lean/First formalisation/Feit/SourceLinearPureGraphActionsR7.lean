import Feit.SourceLinearPureGraphDefectsR7
import Feit.SourceAllPairPreferredActionsR7

/-! Original pure-graph constituent data constructs both actual corrected
subgroup automorphisms of the SAME all-pair special-centralizer image, together
with every literal square, commutator and power defect. Corrections remain
algebraic; rationality and series-preserving finite representatives are separate. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option quotPrecheck false
namespace Feit.SourceLinearPureGraphActionsR7
open Matrix ActualSourceScalarLabelsR5 FiniteTorusDualLabelsR3 FiniteMatrixPrimaryOrbitsR3
open NormalizedLinearSourceCharacterInterfaceR6 SourcePacketCriterionR6
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open SourceLinearGraphDatumR6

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

variable [Algebra (ZMod p) F]
  (hKL : StandardLinearQuotientGenerationInputR3.QuotientGenerationInput)
  [hPerfect : Group.IsPerfect (SpecialLinearGroup (Fin n) F)]
  [hSimple : IsSimpleGroup (StandardLinearQuotientGenerationInputR3.centralQuotient F (Fin n))]
  (h3 : 3≤n) (f : ℕ) (hq : Nat.card F=p^f)
  (hgraph : StandardLinearStabilizerImageR7.projection F (Fin n) (StandardLinearAutomorphismsR3.graph F (Fin n))∈
    StandardLinearStabilizerImageR7.image F (Fin n) chi)
local notation "r0" => Nat.card (StandardLinearGraphPresentArithmeticR7.fieldImage F (Fin n) p hKL (by simpa using h3) chi)
local notation "k0" => f/r0
local notation "TAU" => ((FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) F)^k0).toRingEquiv

local instance torusFintype : Fintype (FiniteTorusCharacterFourierR3.fixedTorus
    (scalarFrobenius F L) (commonLevel n)) := Fintype.ofFinite _


open MatrixGraphFrobeniusR3 MatrixPrimeFrobeniusR6 MatrixGraphFrobeniusRootsR6
open FiniteTorusCharacterFourierR3 CorrectedAutomorphismNormR6
open SourceConjugateCentralizerLangR7.Linear
variable (hLang : FiniteClassicalLangStatementR6.LinearStatement F L)
local notation "H" => SourceLinearLangChoiceR6.conjugator F L (commonLevel n) n alpha hn hLang
local notation "S" => coordinate F L (commonLevel n) n alpha H (ScalarLabelProjectiveCentralizerR6.matrix L (scalarFrobenius F L) (commonLevel n) n alpha)
local notation "GAMMA" => (inverseTranspose (I:=Fin n) (K:=L))

include hE2 hrho hchi hsep hGL hKL hPerfect hSimple hgraph hq h3 in
theorem original_actions : 0<k0 ∧ k0*r0=f ∧
    ∃ (gGamma : GeneralLinearGroup (Fin n) F),
    ∃ (hfixGamma : Irr.automorphism (LinearMatrixConjugationR3.specialLinear gGamma*
      StandardLinearAutomorphismsR3.graph F (Fin n)) chi=chi),
    ∃ (b c : fixedTorus (scalarFrobenius F L) 1), ∃ (y z : SpecialLinearGroup (Fin n) L),
    (MulAut.conj (SpecialLinearGroup.toGL y)*coefficientFrobenius (Fin n) L p k0) S=
      GeneralLinearGroup.scalar _ b.val⁻¹*S ∧
    (MulAut.conj (SpecialLinearGroup.toGL z)*GAMMA) S=GeneralLinearGroup.scalar _ c.val⁻¹*S ∧
    SpecialLinearGroup.toGL z*GAMMA (SpecialLinearGroup.toGL z)∈image F L (commonLevel n) n alpha (SourceLinearGraphDatumR6.weights h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) H ∧
    SpecialLinearGroup.toGL y*coefficientFrobenius (Fin n) L p k0 (SpecialLinearGroup.toGL z)*
      (SpecialLinearGroup.toGL z*GAMMA (SpecialLinearGroup.toGL y))⁻¹∈image F L (commonLevel n) n alpha (SourceLinearGraphDatumR6.weights h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) H ∧
    orderedNorm (coefficientFrobenius (Fin n) L p k0) (SpecialLinearGroup.toGL y) r0∈image F L (commonLevel n) n alpha (SourceLinearGraphDatumR6.weights h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) H ∧
    ∃ A T : MulAut (image F L (commonLevel n) n alpha (SourceLinearGraphDatumR6.weights h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) H),
      (∀x : image F L (commonLevel n) n alpha (SourceLinearGraphDatumR6.weights h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) H, (A x).val=(MulAut.conj (SpecialLinearGroup.toGL y)*coefficientFrobenius (Fin n) L p k0) x.val) ∧
      (∀x : image F L (commonLevel n) n alpha (SourceLinearGraphDatumR6.weights h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) H, (T x).val=(MulAut.conj (SpecialLinearGroup.toGL z)*GAMMA) x.val) := by
  obtain ⟨hk,hkr,gGamma,hfixGamma,b,c,y,z,hy,hz,hsq,hcomm,hpow⟩ :=
    SourceLinearPureGraphDefectsR7.original_defects h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi hKL h3 f hq hgraph hLang
  obtain ⟨A,T,hA,hT⟩ := SourceAllPairPreferredActionsR7.Linear.exists_actions F L (commonLevel n) n alpha
    (SourceLinearGraphDatumR6.graphScalar h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma)
    (SourceLinearGraphDatumR6.graphInvariant h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) H p k0 y z b.val⁻¹ c.val⁻¹ hy hz
  exact ⟨hk,hkr,gGamma,hfixGamma,b,c,y,z,hy,hz,hsq,hcomm,hpow,A,T,hA,hT⟩
end Feit.SourceLinearPureGraphActionsR7
