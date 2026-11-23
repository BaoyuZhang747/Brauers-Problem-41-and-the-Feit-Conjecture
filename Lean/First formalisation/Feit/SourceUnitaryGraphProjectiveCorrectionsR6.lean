import Feit.SourceUnitaryGraphGeometryR6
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
namespace Feit.SourceUnitaryGraphProjectiveCorrectionsR6
open Matrix ActualSourceScalarLabelsR5 FiniteTorusDualLabelsR3 FiniteMatrixPrimaryOrbitsR3
open NormalizedUnitarySourceCharacterInterfaceR6 SourcePacketCriterionR6
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open SourceUnitaryGraphDatumR6 SourceUnitaryGraphGeometryR6 FullProjectiveCentralizerR6
open GeneralLinearCorrectedGraphR6 MatrixPermutationConjugationR3

open FiniteUnitaryEigenKernelProfilesR3 CenteredStandardUnitaryGroupR3
open CenteredStandardSpecialUnitaryR3

local instance specialFinite (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K=2) (n : ℕ) : Finite (standardSU F K hquad n) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGU : FullGreenCharacterFormulaInputR4.UnitaryCharacterFormulaInput h hb hJordan)
  (hsep : FullGreenFormulaClassificationInputR5.UnitaryFormulaInjectivityInput h hb hJordan)
  (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K=2) (e : K →ₐ[F] L)
  (hGrove : FiniteHermitianIsometryStatementR6.Statement F K hquad)
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (U : UnitarySourceMap F K L hquad e p psi (actualUnitaryTorusCoordinates F K L hquad e hGrove))
  (hE2 : UnitaryPublishedEvaluation F K L hquad e p psi h hb hJordan (actualUnitaryTorusCoordinates F K L hquad e hGrove) U)
  (n : ℕ) (hn : 0<n) (alpha : UnitaryScalarLabels F L n)
  (rho : Irr (standardGU F K hquad n)) (hrho : rho=U.character n hn alpha)
  (chi : Irr (standardSU F K hquad n))
  (hchi : Irr.LiesAbove (toGU F K hquad n) chi rho)
  (gGamma : standardGU F K hquad n)
  (hfixGamma : Irr.automorphism
    (StandardSpecialUnitaryAutomorphismsR3.conjugation F K hquad n gGamma*
      StandardSpecialUnitaryAutomorphismsR3.graph F K hquad n) chi=chi)


local instance torusFintype : Fintype (FiniteTorusCharacterFourierR3.fixedTorus
    (inverseFrobenius F L) (commonLevel n)) := Fintype.ofFinite _

variable (g : GeneralLinearGroup (Index L (inverseFrobenius F L) (commonLevel n) n alpha) L)
  (hsource : ProjGenLinGroup.mk (g*inverseTranspose (Index L (inverseFrobenius F L) (commonLevel n) n alpha) L (matrix L (inverseFrobenius F L) (commonLevel n) n alpha)*g⁻¹)=
    ProjGenLinGroup.mk (matrix L (inverseFrobenius F L) (commonLevel n) n alpha))

include hsource

theorem actual_factor :
    g*(permutationUnit L (graphPermutation h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma))⁻¹∈fullCentralizer L (Index L (inverseFrobenius F L) (commonLevel n) n alpha) (matrix L (inverseFrobenius F L) (commonLevel n) n alpha) ∧
    ∀x:GeneralLinearGroup (Index L (inverseFrobenius F L) (commonLevel n) n alpha) L,
      g*inverseTranspose (Index L (inverseFrobenius F L) (commonLevel n) n alpha) L x*g⁻¹=
        (g*(permutationUnit L (graphPermutation h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma))⁻¹)*corrected (Index L (inverseFrobenius F L) (commonLevel n) n alpha) L (graphPermutation h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) x*(g*(permutationUnit L (graphPermutation h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma))⁻¹)⁻¹ :=
  ⟨ScalarLabelProjectiveGraphFactorR6.factor_mem L (inverseFrobenius F L) (commonLevel n) n alpha (graphScalar h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) (graphInvariant h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) g hsource,
   ScalarLabelProjectiveGraphFactorR6.factor_action L (inverseFrobenius F L) (commonLevel n) n alpha (graphScalar h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) (graphInvariant h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) g⟩

theorem fixes_all_points (A : Type) [CommRing A] (f : L →+* A) (t : Aˣ) :
    GeneralLinearGroup.map f g*inverseTranspose (Index L (inverseFrobenius F L) (commonLevel n) n alpha) A
      (GeneralLinearCocharacterPointsR6.pointCocharacter (Index L (inverseFrobenius F L) (commonLevel n) n alpha) (weights h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) A t)*(GeneralLinearGroup.map f g)⁻¹=
        GeneralLinearCocharacterPointsR6.pointCocharacter (Index L (inverseFrobenius F L) (commonLevel n) n alpha) (weights h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) A t :=
  ScalarLabelProjectiveGraphFactorR6.fixes_point L (inverseFrobenius F L) (commonLevel n) n alpha (graphScalar h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) (graphInvariant h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) g hsource A f t

theorem preserves_positive (r : ℤ) (hr : 0<r) (x : GeneralLinearGroup (Index L (inverseFrobenius F L) (commonLevel n) n alpha) L)
    (hx : x∈WeightedUnipotentSubgroupsR2.unitSubgroup L (weights h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) r hr) :
    g*inverseTranspose (Index L (inverseFrobenius F L) (commonLevel n) n alpha) L x*g⁻¹∈WeightedUnipotentSubgroupsR2.unitSubgroup L (weights h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) r hr :=
  ScalarLabelProjectiveGraphFactorR6.preserves_positive L (inverseFrobenius F L) (commonLevel n) n alpha (graphScalar h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) (graphInvariant h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) g hsource r hr x hx

end Feit.SourceUnitaryGraphProjectiveCorrectionsR6
