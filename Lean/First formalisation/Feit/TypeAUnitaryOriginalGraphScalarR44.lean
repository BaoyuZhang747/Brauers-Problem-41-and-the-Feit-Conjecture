import Feit.SourceUnitaryGraphDatumR6
import Feit.StandardUnitaryGraphPresentArithmeticR7

/-! The original graph-present unitary constituent supplies one fixed-torus
scalar through the retained determinant-twist/source identification. No new
background is rebuilt and no identity with another chosen scalar is claimed. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeAUnitaryOriginalGraphScalarR44
open Matrix ActualSourceScalarLabelsR5 FiniteTorusDualLabelsR3 FiniteMatrixPrimaryOrbitsR3
open NormalizedUnitarySourceCharacterInterfaceR6 SourcePacketCriterionR6
open ScalarLabelWeightedSupportR6 FiniteTorusCharacterFourierR3
open FiniteUnitaryEigenKernelProfilesR3
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3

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
local instance finiteSU : Finite (standardSU F K hquad n) := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance
variable (hchi : Irr.LiesAbove (toGU F K hquad n) chi rho)

include hE2 hrho hchi hsep hGU in
/-- Only the actual graph-present outer-stabilizer case is assumed; the
correcting matrix and fixed-torus graph scalar are derived for the SAME chi. -/
theorem exists_from_original_outer
    [Algebra (ZMod p) K]
    (hKL : StandardUnitaryQuotientGenerationInputR3.QuotientGenerationInput)
    [Group.IsPerfect (standardSU F K hquad n)]
    [IsSimpleGroup (StandardUnitaryQuotientGenerationInputR3.centralQuotient F K hquad n)]
    (hn3 : 3 ≤ n) (f : ℕ) (hq : Nat.card F = p ^ f)
    (hgraphE : SourceUnitaryActionOuterR7.projection F K hquad n
      (StandardSpecialUnitaryAutomorphismsR3.graph F K hquad n) ∈
        StandardUnitaryStabilizerImageR7.image F K hquad n chi) :
    ∃ z : fixedTorus (inverseFrobenius F L) 1,
      ∀ x, weight L (inverseFrobenius F L) (commonLevel n) n alpha (z.val * x⁻¹) =
        weight L (inverseFrobenius F L) (commonLevel n) n alpha x := by
  obtain ⟨_, _, _, _, _, _, _, g, hg⟩ :=
    StandardUnitaryGraphPresentArithmeticR7.pureGraph_arithmetic
      F K hquad n p hKL hn3 f hq chi hgraphE
  exact SourceUnitaryConstituentWeightsR6.graph_weight h hb hJordan hGU hsep
    F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi g hg

end Feit.TypeAUnitaryOriginalGraphScalarR44
