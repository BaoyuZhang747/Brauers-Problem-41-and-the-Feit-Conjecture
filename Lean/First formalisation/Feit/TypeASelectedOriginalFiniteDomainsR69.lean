import Feit.TypeASelectedAmbientFiniteModelPowerR69
import Feit.TypeAOriginalLowerFiniteModelPowerR69
import Feit.SpecialLinearWeightedFiniteGeometryR69
import Feit.SpecialLinearCentralizerIntegralR6
import Feit.FiniteModelSteinbergR11

/-! The two literal finite-model Domains for the SAME selected original linear
no-graph geometry. All geometric/model clauses are constructed by accepted
native results over the original F. The private conjunction constructor is
applied only to the exact original lower and selected ambient power proofs.
No Domain, finite model or power certificate is a public premise. The SAME
chosenFiber and its precise reference applications remain separate. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeASelectedOriginalFiniteDomainsR69
open SpecialLinearCentralizerSchemeR6
attribute [local instance]
  SpecialLinearWeightedGroupBaseChangeR69.sourceCommRing
  SpecialLinearWeightedGroupBaseChangeR69.sourceHopf
  SpecialLinearWeightedGroupBaseChangeR69.targetCommRing
  SpecialLinearWeightedGroupBaseChangeR69.targetHopf
  SpecialLinearWeightedGroupBaseChangeR69.tensorHopf
  SpecialLinearWeightedGroupBaseChangeR69.targetTower
  SpecialLinearWeightedBaseChangeR69.baseCommRing

private theorem weighted_domain_of_power (F L I : Type)
    [Field F] [Fintype F] [Field L] [Algebra F L] [Fintype I] [DecidableEq I]
    (w : I → ℤ) (i₀ : I) (sigma : End (specialGroup L I w))
    (m d : ℕ) (hm : 0 < m) (hd : 0 < d)
    (hpower : sigma ^ m =
      (SpecialLinearWeightedGroupBaseChangeR69.groupIso I F L w).inv ≫
        ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap F L)))).mapGrp).map
          ((SpecialLinearWeightedFrobeniusR69.frobenius F I w) ^ d) ≫
        (SpecialLinearWeightedGroupBaseChangeR69.groupIso I F L w).hom) :
    FiniteModelSteinbergR11.Domain F L (specialGroup L I w) sigma := by
  letI : IsIntegral (specialGroup L I w).X.left :=
    SpecialLinearCentralizerIntegralR6.special_isIntegral L I w i₀
  refine ⟨SpecialLinearWeightedFiniteGeometryR69.locallyOfFiniteType L I w,
    SpecialLinearWeightedFiniteGeometryR69.quasiCompact L I w,
    SpecialLinearWeightedFiniteGeometryR69.closedDiagonal L I w,
    inferInstance, SpecialLinearCentralizerIntegralR6.special_connected L I w i₀,
    specialGroup F I w, SpecialLinearWeightedFrobeniusR69.frobenius F I w,
    SpecialLinearWeightedGroupBaseChangeR69.groupIso I F L w,
    SpecialLinearWeightedFiniteGeometryR69.locallyOfFiniteType F I w,
    SpecialLinearWeightedFiniteGeometryR69.quasiCompact F I w,
    SpecialLinearWeightedFiniteGeometryR69.closedDiagonal F I w, ?_,
    m, d, hm, hd, hpower⟩
  exact SpecialLinearWeightedFrobeniusR69.frobenius_all_test F I w

section Original
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open SourceLinearConcretePrimalR7 SourceLinearRationalSpecialActionsR6
open SourceLinearRationalWeightSubgroupR6
open ClassicalBlockRationalDLInterfaceR7 ClassicalBlockDLEquivarianceInterfaceR7
open ClassicalRationalSeriesConjugacyInterfaceR7 ClassicalBlockDLCovarianceInterfaceR7
open VirtualFiberProduct

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [hclosed : IsAlgClosed L]
  (p : ℕ) [hp : Fact p.Prime] [hchar : CharP L p]
  (n : ℕ)
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n)) := Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.LinearStatement F L)
  (hCycles : ∀r:ℕ,∀hr:0<r,
    letI : Finite (FiniteFrobeniusFixedFieldR6.field F L r) := FiniteFrobeniusFixedFieldR6.finite F L r hr
    letI : Algebra.IsAlgebraic (FiniteFrobeniusFixedFieldR6.field F L r) L :=
      Algebra.IsAlgebraic.tower_top («K» :=F) (FiniteFrobeniusFixedFieldR6.field F L r)
    FiniteClassicalLangStatementR6.LinearStatement (FiniteFrobeniusFixedFieldR6.field F L r) L)

  (psi : SourceFiniteFieldConventionR5.Convention L p) (V : PublishedSource F L p psi)
  (U : NormalizedLinearSourceCharacterInterfaceR6.LinearSourceMap F L p psi
    (NormalizedLinearSourceCharacterInterfaceR6.actualLinearTorusCoordinates F L))
  (hE2 : NormalizedLinearSourceCharacterInterfaceR6.LinearPublishedEvaluation F L p psi h hb hJordan
    (NormalizedLinearSourceCharacterInterfaceR6.actualLinearTorusCoordinates F L) U)
  (rho : Irr (GeneralLinearGroup (Fin n) F)) (hrho : rho=U.character n hn lam)
  (hEval : ClassicalToralDualityEvaluationInterfaceR7.ToralDualityEvaluationInput F L p psi V)
  (hColumn : ActualProfileToralColumnInterfaceR8.LinearColumnInput F L p psi V h hb hJordan)
  (hNat : ClassicalConcreteToralNaturalityR8.ToralColumnNaturalityInput F L p psi V)
  (hSigned : SignedSeriesBijectionInput p psi V)
  (hGalois : DLGaloisCommutationInput p psi V)
  (hCovariance : DLAutomorphismCommutationInput F L p psi V)
  (hPartition : RationalSeriesPartitionInput p psi V)
  (hConjugacy : RationalSeriesConjugacyInput F L p psi V)
  (hEquivariance : SeriesEquivarianceInput p psi V)
  (hNormalizer : OrdinarySeriesNormalizerInput p psi V)
  (hLift : PrimalRelativeNormalizerLiftInput («F» :=F) («L» :=L))
  (hAmbient : ClassicalAmbientDLEquivarianceInterfaceR8.AmbientSeriesEquivarianceInput p psi V)
local notation "W" => ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam
local notation "hW" => SourceLinearCentralizerLangR7.orbit_fibers F L (FiniteTorusDualLabelsR3.commonLevel n) n lam
local notation "D" => SourceLinearConcreteDualR7.datum F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn W hW
local notation "s" => SourceLinearOrbitSimultaneousDualR7.lowerParameter F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn
local notation "eN" => standardEquiv F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn W hW hLang 
local notation "eM" => lowerStandardEquiv F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn W hW hLang 
local notation "M" => rationalM F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang  W
local notation "incl" => lower_inclusion F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn W hW hLang 


variable [Algebra (ZMod p) F]
  (hKL : StandardLinearQuotientGenerationInputR3.QuotientGenerationInput)
  [hPerfect : Group.IsPerfect (SpecialLinearGroup (Fin n) F)]
  [hSimple : IsSimpleGroup (StandardLinearQuotientGenerationInputR3.centralQuotient F (Fin n))]
  (hn3 : 3≤n) (f : ℕ) (hq : Nat.card F=p^f)
  (chi : Irr (SpecialLinearGroup (Fin n) F))
  (hno : StandardLinearStabilizerImageR7.projection F (Fin n) (StandardLinearAutomorphismsR3.graph F (Fin n)) ∉StandardLinearStabilizerImageR7.image F (Fin n) chi)
local notation "k0" => f/Nat.card (StandardLinearStabilizerImageR7.image F (Fin n) chi)

local notation "Ext" => StandardLinearRegularExtensionR8.Extension F n p
local notation "act" => StandardLinearRegularExtensionR8.action F n p


local notation "r0" => Nat.card (StandardLinearStabilizerImageR7.image F (Fin n) chi)


variable (hchi : Irr.LiesAbove SpecialLinearGroup.toGL chi rho)
local notation "sel" => TypeALinearNoGraphSelectedGeometryR44.chosenData
  («h» := h) («hb» := hb) («hJordan» := hJordan) («F» := F) («L» := L) («p» := p)
  («n» := n) («lam» := lam) («hn» := hn) («hLang» := hLang) («psi» := psi) («V» := V)
  («U» := U) («rho» := rho) («f» := f) («chi» := chi)
  («hE2» := hE2) («hrho» := hrho) («hEval» := hEval) («hColumn» := hColumn) («hNat» := hNat)
  («hCycles» := hCycles) («hSigned» := hSigned) («hGalois» := hGalois)
  («hCovariance» := hCovariance) («hPartition» := hPartition) («hConjugacy» := hConjugacy)
  («hEquivariance» := hEquivariance) («hNormalizer» := hNormalizer) («hLift» := hLift)
  («hAmbient» := hAmbient) («hKL» := hKL) («hn3» := hn3) («hq» := hq) («hno» := hno) («hchi» := hchi)

local notation "d" => FiniteTorusDualLabelsR3.commonLevel n
local notation "WF" => W ∘ Equiv.symm (SourceLinearFixedReindexR6.indexEquiv F L d n lam)
local notation "FH" => SourceLeviFrobeniusSchemeR8.Linear.lowerF F L d n lam hn hLang p f hq W hW
local notation "v" => SourceStandardFrobeniusIndexR7.Linear.standardIndex F L d n lam

/-- Both required Domains use one literal original finite field F and the
native orbit weights. In particular hw and both power certificates are proved,
not supplied as new model/reference outcomes. -/
theorem selected_original_finite_domains :
    letI : Fintype F := Fintype.ofFinite F
    let chosen := sel
    FiniteModelSteinbergR11.Domain F L (specialGroup L (Fin n) WF) FH ∧
      FiniteModelSteinbergR11.Domain F L (specialGroup L (Fin n) (fun _ => 0))
        (End.of (SpecialLinearPolynomialSchemeR8.word L (Fin n) p k0 chosen.b 1)) := by
  letI : Fintype F := Fintype.ofFinite F
  let chosen := sel
  have hLower := TypeAOriginalLowerFiniteModelPowerR69.original_lower_finite_model_power
    F L d n lam hn hLang p f hq W hW
  have hAmbient := TypeASelectedAmbientFiniteModelPowerR69.selected_original_ambient_finite_model_power
    («h» := h) («hb» := hb) («hJordan» := hJordan) («F» := F) («L» := L) («p» := p)
    («n» := n) («lam» := lam) («hn» := hn) («hLang» := hLang) («psi» := psi) («V» := V)
    («U» := U) («rho» := rho) («f» := f) («chi» := chi)
    («hE2» := hE2) («hrho» := hrho) («hEval» := hEval) («hColumn» := hColumn) («hNat» := hNat)
    («hCycles» := hCycles) («hSigned» := hSigned) («hGalois» := hGalois)
    («hCovariance» := hCovariance) («hPartition» := hPartition) («hConjugacy» := hConjugacy)
    («hEquivariance» := hEquivariance) («hNormalizer» := hNormalizer) («hLift» := hLift)
    («hAmbient» := hAmbient) («hKL» := hKL) («hn3» := hn3) («hq» := hq) («hno» := hno) («hchi» := hchi)
  exact ⟨weighted_domain_of_power F L (Fin n) WF ⟨0, hn⟩ FH
      (2 * orderOf v) (2 * orderOf v) hLower.1 hLower.1 hLower.2,
    weighted_domain_of_power F L (Fin n) (fun _ => 0) ⟨0, hn⟩
      (End.of (SpecialLinearPolynomialSchemeR8.word L (Fin n) p k0 chosen.b 1))
      r0 1 hAmbient.1 (by decide) hAmbient.2⟩

end Original
end Feit.TypeASelectedOriginalFiniteDomainsR69
