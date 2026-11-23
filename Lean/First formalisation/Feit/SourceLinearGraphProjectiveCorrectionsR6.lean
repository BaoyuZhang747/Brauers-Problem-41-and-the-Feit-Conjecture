import Feit.SourceLinearGraphGeometryR6
import Feit.ScalarLabelProjectiveGraphFactorR6

/-! Arbitrary actual dual graph corrections of the ORIGINAL source matrix.
Literal projective source fixedness derives the full-centralizer factor, so
every such correction fixes the SAME character-chosen cocharacter points and
preserves its positive weighted subgroup. No factorization, covariance, Levi,
radical or rational-descent conclusion is supplied as an assumption. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Feit.SourceLinearGraphProjectiveCorrectionsR6
open Matrix ActualSourceScalarLabelsR5 FiniteTorusDualLabelsR3 FiniteMatrixPrimaryOrbitsR3
open NormalizedLinearSourceCharacterInterfaceR6 SourcePacketCriterionR6
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open SourceLinearGraphDatumR6 SourceLinearGraphGeometryR6 FullProjectiveCentralizerR6
open GeneralLinearCorrectedGraphR6 MatrixPermutationConjugationR3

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

variable (g : GeneralLinearGroup (Index L (scalarFrobenius F L) (commonLevel n) n alpha) L)
  (hsource : ProjGenLinGroup.mk (g*inverseTranspose (Index L (scalarFrobenius F L) (commonLevel n) n alpha) L (matrix L (scalarFrobenius F L) (commonLevel n) n alpha)*g⁻¹)=
    ProjGenLinGroup.mk (matrix L (scalarFrobenius F L) (commonLevel n) n alpha))

include hsource

theorem actual_factor :
    g*(permutationUnit L (graphPermutation h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma))⁻¹∈fullCentralizer L (Index L (scalarFrobenius F L) (commonLevel n) n alpha) (matrix L (scalarFrobenius F L) (commonLevel n) n alpha) ∧
    ∀x:GeneralLinearGroup (Index L (scalarFrobenius F L) (commonLevel n) n alpha) L,
      g*inverseTranspose (Index L (scalarFrobenius F L) (commonLevel n) n alpha) L x*g⁻¹=
        (g*(permutationUnit L (graphPermutation h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma))⁻¹)*corrected (Index L (scalarFrobenius F L) (commonLevel n) n alpha) L (graphPermutation h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) x*(g*(permutationUnit L (graphPermutation h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma))⁻¹)⁻¹ :=
  ⟨ScalarLabelProjectiveGraphFactorR6.factor_mem L (scalarFrobenius F L) (commonLevel n) n alpha (graphScalar h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) (graphInvariant h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) g hsource,
   ScalarLabelProjectiveGraphFactorR6.factor_action L (scalarFrobenius F L) (commonLevel n) n alpha (graphScalar h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) (graphInvariant h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) g⟩

theorem fixes_all_points (A : Type) [CommRing A] (f : L →+* A) (t : Aˣ) :
    GeneralLinearGroup.map f g*inverseTranspose (Index L (scalarFrobenius F L) (commonLevel n) n alpha) A
      (GeneralLinearCocharacterPointsR6.pointCocharacter (Index L (scalarFrobenius F L) (commonLevel n) n alpha) (weights h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) A t)*(GeneralLinearGroup.map f g)⁻¹=
        GeneralLinearCocharacterPointsR6.pointCocharacter (Index L (scalarFrobenius F L) (commonLevel n) n alpha) (weights h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) A t :=
  ScalarLabelProjectiveGraphFactorR6.fixes_point L (scalarFrobenius F L) (commonLevel n) n alpha (graphScalar h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) (graphInvariant h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) g hsource A f t

theorem preserves_positive (r : ℤ) (hr : 0<r) (x : GeneralLinearGroup (Index L (scalarFrobenius F L) (commonLevel n) n alpha) L)
    (hx : x∈WeightedUnipotentSubgroupsR2.unitSubgroup L (weights h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) r hr) :
    g*inverseTranspose (Index L (scalarFrobenius F L) (commonLevel n) n alpha) L x*g⁻¹∈WeightedUnipotentSubgroupsR2.unitSubgroup L (weights h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) r hr :=
  ScalarLabelProjectiveGraphFactorR6.preserves_positive L (scalarFrobenius F L) (commonLevel n) n alpha (graphScalar h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) (graphInvariant h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) g hsource r hr x hx

end Feit.SourceLinearGraphProjectiveCorrectionsR6
