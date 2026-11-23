import Feit.TypeALinearNoGraphSelectedGeometryR44
import Feit.SpecialLinearPrimeWordRelationsR8
import Feit.SpecialLinearWeightedFrobeniusTransportR69

/-! The literal ambient finite model for the SAME selected original linear
no-graph word. The coefficient-power identity is proved on every L-test algebra;
the selected period and parity come from the existing chosenData. No Domain,
model, period or final matched-character outcome is an input. The two Domains
and their SAME chosenFiber/reference application remain separate. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeASelectedAmbientFiniteModelPowerR69
open SpecialLinearCentralizerSchemeR6 SpecialLinearAmbientSchemeR6
open SpecialLinearWeightBlocksR6
attribute [local instance]
  SpecialLinearWeightedGroupBaseChangeR69.sourceCommRing
  SpecialLinearWeightedGroupBaseChangeR69.sourceHopf
  SpecialLinearWeightedGroupBaseChangeR69.targetCommRing
  SpecialLinearWeightedGroupBaseChangeR69.targetHopf
  SpecialLinearWeightedGroupBaseChangeR69.tensorHopf
  SpecialLinearWeightedGroupBaseChangeR69.targetTower
  SpecialLinearWeightedBaseChangeR69.baseCommRing

/-- The zero-weight coefficient power is the actual transport of finite-F
Frobenius. Equality is tested on all L-algebras, not merely rational points. -/
theorem ambient_power_eq_transported (F L I : Type) [Field F] [Fintype F]
    [Field L] [Algebra F L] [Fintype I] [DecidableEq I]
    (p : ℕ) [Fact p.Prime] [CharP L p] (f : ℕ) (hq : Nat.card F = p ^ f) :
    End.of (SpecialLinearPolynomialSchemeR8.power L I p f) =
      SpecialLinearWeightedFrobeniusTransportR69.transportedFrobenius F L I (fun _ => 0) := by
  apply SpecialLinearNaturalSchemeMapR8.scheme_hom_ext L I
  intro A x
  letI : Algebra F A := ((algebraMap L A).comp (algebraMap F L)).toAlgebra
  letI : IsScalarTower F L A := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have ht : pointEquiv L I (fun _ => 0) A
      (x ≫ (SpecialLinearWeightedFrobeniusTransportR69.transportedFrobenius
        F L I (fun _ => 0)).hom.hom) =
      specialMap I (fun _ => 0) (FiniteField.frobeniusAlgHom F A).toRingHom
        (pointEquiv L I (fun _ => 0) A x) :=
    SpecialLinearWeightedFrobeniusTransportR69.transported_point F L I (fun _ => 0) A x
  change _ = (pointEquiv L I (fun _ => 0) A
    (x ≫ (SpecialLinearWeightedFrobeniusTransportR69.transportedFrobenius
      F L I (fun _ => 0)).hom.hom)).val
  rw [ht]
  have hcard : Fintype.card F = p ^ f := by
    simpa only [Nat.card_eq_fintype_card] using hq
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  change (ambientPointEquiv L I A
      (x ≫ (SpecialLinearPolynomialSchemeR8.power L I p f).hom.hom)).val i j =
    (ambientPointEquiv L I A x).val i j ^ Fintype.card F
  rw [SpecialLinearPolynomialSchemeR8.power_entry, hcard]

private theorem optional_graph_even (L I : Type) [Field L]
    [Fintype I] [DecidableEq I] (b : Bool) (m : ℕ)
    (hparity : Even ((if b then 1 else 0 : ℕ) * m)) :
    (if b then End.of (SpecialLinearPolynomialSchemeR8.graph L I)
      else (1 : End (specialGroup L I (fun _ => 0)))) ^ m = 1 := by
  cases b with
  | false => exact one_pow m
  | true =>
    have hm : Even m := by simpa using hparity
    rcases hm with ⟨t, ht⟩
    rw [if_pos rfl]
    rw [ht, ← two_mul, pow_mul, SpecialLinearPolynomialPeriodR8.graph_square, one_pow]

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

/-- The existing SAME chosenData supplies the original no-graph ambient period.
The finite model is literally specialGroup F (Fin n) zero, with model exponent 1.
No selected data record or power/Domain conclusion is supplied by the caller. -/
theorem selected_original_ambient_finite_model_power :
    letI : Fintype F := Fintype.ofFinite F
    let chosen := sel
    let m := r0
    let e := SpecialLinearWeightedGroupBaseChangeR69.groupIso (Fin n) F L (fun _ => 0)
    let BC := (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap F L)))).mapGrp
    let f0 := SpecialLinearWeightedFrobeniusR69.frobenius F (Fin n) (fun _ => 0)
    0 < m ∧
      (End.of (SpecialLinearPolynomialSchemeR8.word L (Fin n) p k0 chosen.b 1)) ^ m =
        e.inv ≫ BC.map (f0 ^ 1) ≫ e.hom := by
  letI : Fintype F := Fintype.ofFinite F
  let chosen := sel
  have hgraph :
      (if chosen.b then End.of (SpecialLinearPolynomialSchemeR8.graph L (Fin n))
        else (1 : End (specialGroup L (Fin n) (fun _ => 0)))) ^ r0 = 1 :=
    optional_graph_even L (Fin n) chosen.b r0 chosen.parity
  have hword :
      (End.of (SpecialLinearPolynomialSchemeR8.word L (Fin n) p k0 chosen.b 1)) ^ r0 =
        End.of (SpecialLinearPolynomialSchemeR8.power L (Fin n) p f) := by
    rw [SpecialLinearPrimeWordRelationsR8.word_power, hgraph, one_mul, chosen.field_period]
  refine ⟨Nat.card_pos, ?_⟩
  calc
    (End.of (SpecialLinearPolynomialSchemeR8.word L (Fin n) p k0 chosen.b 1)) ^ r0 =
        End.of (SpecialLinearPolynomialSchemeR8.power L (Fin n) p f) := hword
    _ = SpecialLinearWeightedFrobeniusTransportR69.transportedFrobenius
        F L (Fin n) (fun _ => 0) := ambient_power_eq_transported F L (Fin n) p f hq
    _ = _ := by rw [pow_one]; rfl

end Original
end Feit.TypeASelectedAmbientFiniteModelPowerR69
