/- Conditional use of the exact toral-column naturality registered at
outputs/formalisation/resume8-concrete-toral-naturality-input-registration.json,
SHA256 5b9a7b3e4943a4b0edb668cda0e7c5f7dde54b11f01ab7d0922e060c5b7ed3c4.
The fixed genuinely published V, SAME psi and literal original Lang intertwiner
are retained. No input inhabitant, comparison or series premise is constructed. -/
import Feit.SourceOriginalBlockSeriesR8
import Feit.SourceLinearOrbitSimultaneousDualR7
import Feit.SourceLinearSimultaneousDualR7
import Feit.SourceUnitaryOrbitSimultaneousDualR7
import Feit.SourceUnitarySimultaneousDualR7

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
open scoped BigOperators Classical
namespace Feit.SourceOriginalProperLeviSeriesR8
open GeometricSourceTorusTermsR6 ActualSourceScalarLabelsR5
open FiniteTorusDualLabelsR3
open SourceScalarDualOrbitsR5 ScalarLabelProjectiveCentralizerR6
open FiniteScalarFrobeniusOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open FiniteMatrixPrimaryOrbitsR3 CenteredStandardUnitaryGroupR3
open CenteredStandardSpecialUnitaryR3
open ClassicalBlockRationalDLInterfaceR7 ClassicalToralDualityEvaluationInterfaceR7
open ClassicalRationalSeriesConjugacyInterfaceR7 FiniteClassicalLangStatementR6
open FiniteFrobeniusFixedFieldR6 VirtualFiberProduct

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (F L : Type) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L]

section Linear
open NormalizedLinearSourceCharacterInterfaceR6
variable (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (U : LinearSourceMap F L p psi (actualLinearTorusCoordinates F L))
  (hE2 : LinearPublishedEvaluation F L p psi h hb hJordan
    (actualLinearTorusCoordinates F L) U)
  (n : ℕ) (hn : 0 < n) (alpha : LinearScalarLabels F L n)
  (rho : Irr ((Matrix (Fin n) (Fin n) F)ˣ)) (hrho : rho = U.character n hn alpha)

variable (V : PublishedSource F L p psi)
  (hEval : ToralDualityEvaluationInput F L p psi V)
  (hColumn : ActualProfileToralColumnInterfaceR8.LinearColumnInput F L p psi V h hb hJordan)
  (hNat : ClassicalConcreteToralNaturalityR8.ToralColumnNaturalityInput F L p psi V)

include hE2 hrho hEval hColumn hNat in
theorem linear_orbit
    (hConjugacy : RationalSeriesConjugacyInput F L p psi V)
    (hLang : LinearStatement F L)
    (hCycles : ∀r:ℕ,∀hr:0<r,
      letI : Finite (field F L r) := finite F L r hr
      letI : Algebra.IsAlgebraic (field F L r) L :=
        Algebra.IsAlgebraic.tower_top (K:=F) (field F L r)
      LinearStatement (field F L r) L)
    (chi : Irr (Matrix.SpecialLinearGroup (Fin n) F)) (hchi : Irr.LiesAbove (Matrix.SpecialLinearGroup.toGL) chi rho)
    : pullbackIrr (SourceLinearConcretePrimalR7.standardEquiv F L (commonLevel n) n alpha hn
        (ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) (commonLevel n) n alpha) (SourceLinearCentralizerLangR7.orbit_fibers F L (commonLevel n) n alpha) hLang) chi ∈
      series p psi V (SourceLinearConcreteDualR7.datum F L (commonLevel n) n alpha hn
        (ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) (commonLevel n) n alpha) (SourceLinearCentralizerLangR7.orbit_fibers F L (commonLevel n) n alpha)) false
        (lowerToUpperDual (F:=F) (L:=L) _
          (SourceLinearOrbitSimultaneousDualR7.lowerParameter F L p (commonLevel n) n alpha hn)) := by
  exact SourceOriginalBlockSeriesR8.linear_constituent
    h hb hJordan F L p psi U hE2 n hn alpha rho hrho V hEval hColumn hNat
    hConjugacy hLang hCycles chi hchi
    (ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) (commonLevel n) n alpha) (SourceLinearCentralizerLangR7.orbit_fibers F L (commonLevel n) n alpha)
    (SourceLinearOrbitSimultaneousDualR7.reversal F L p (commonLevel n) n alpha)
    (SourceLinearOrbitSimultaneousDualR7.reversal_conjugates F L p (commonLevel n) n alpha)

include hE2 hrho hEval hColumn hNat in
theorem linear_mixed
    (hConjugacy : RationalSeriesConjugacyInput F L p psi V)
    (hLang : LinearStatement F L)
    (hCycles : ∀r:ℕ,∀hr:0<r,
      letI : Finite (field F L r) := finite F L r hr
      letI : Algebra.IsAlgebraic (field F L r) L :=
        Algebra.IsAlgebraic.tower_top (K:=F) (field F L r)
      LinearStatement (field F L r) L)
    (chi : Irr (Matrix.SpecialLinearGroup (Fin n) F)) (hchi : Irr.LiesAbove (Matrix.SpecialLinearGroup.toGL) chi rho)
    (z : FiniteTorusCharacterFourierR3.fixedTorus (scalarFrobenius F L) 1)
    (hgraph : ∀x,ScalarLabelWeightedSupportR6.weight L (scalarFrobenius F L) (commonLevel n) n alpha (z.val*x⁻¹)=
      ScalarLabelWeightedSupportR6.weight L (scalarFrobenius F L) (commonLevel n) n alpha x)
    : pullbackIrr (SourceLinearConcretePrimalR7.standardEquiv F L (commonLevel n) n alpha hn
        (ScalarLabelAllGraphWeightsR6.sourceWeights L (scalarFrobenius F L) (commonLevel n) n alpha z.val hgraph) (SourceLinearCentralizerLangR7.graph_fibers F L (commonLevel n) n alpha z.val hgraph) hLang) chi ∈
      series p psi V (SourceLinearConcreteDualR7.datum F L (commonLevel n) n alpha hn
        (ScalarLabelAllGraphWeightsR6.sourceWeights L (scalarFrobenius F L) (commonLevel n) n alpha z.val hgraph) (SourceLinearCentralizerLangR7.graph_fibers F L (commonLevel n) n alpha z.val hgraph)) false
        (lowerToUpperDual (F:=F) (L:=L) _
          (SourceLinearSimultaneousDualR7.lowerParameter F L p (commonLevel n) n alpha z hgraph hn)) := by
  exact SourceOriginalBlockSeriesR8.linear_constituent
    h hb hJordan F L p psi U hE2 n hn alpha rho hrho V hEval hColumn hNat
    hConjugacy hLang hCycles chi hchi
    (ScalarLabelAllGraphWeightsR6.sourceWeights L (scalarFrobenius F L) (commonLevel n) n alpha z.val hgraph) (SourceLinearCentralizerLangR7.graph_fibers F L (commonLevel n) n alpha z.val hgraph)
    (SourceLinearSimultaneousDualR7.reversal F L p (commonLevel n) n alpha z hgraph)
    (SourceLinearSimultaneousDualR7.reversal_conjugates F L p (commonLevel n) n alpha z hgraph)

end Linear

section Unitary
open NormalizedUnitarySourceCharacterInterfaceR6
variable (K : Type) [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
  (hGrove : FiniteHermitianIsometryStatementR6.Statement F K hquad)
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (U : UnitarySourceMap F K L hquad e p psi
    (actualUnitaryTorusCoordinates F K L hquad e hGrove))
  (hE2 : UnitaryPublishedEvaluation F K L hquad e p psi h hb hJordan
    (actualUnitaryTorusCoordinates F K L hquad e hGrove) U)
  (n : ℕ) (hn : 0 < n) (alpha : UnitaryScalarLabels F L n)
  (rho : Irr (standardGU F K hquad n)) (hrho : rho = U.character n hn alpha)

local instance finiteSU : Finite (standardSU F K hquad n) := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

variable (V : PublishedSource F L p psi)
  (hEval : ToralDualityEvaluationInput F L p psi V)
  (hColumn : ActualProfileToralColumnInterfaceR8.UnitaryColumnInput F L p psi V h hb hJordan K hquad e hGrove)
  (hNat : ClassicalConcreteToralNaturalityR8.ToralColumnNaturalityInput F L p psi V)

include hE2 hrho hEval hColumn hNat in
theorem unitary_orbit
    (hConjugacy : RationalSeriesConjugacyInput F L p psi V)
    (hLang : UnitaryStatement F L)
    (hCycles : ∀r:ℕ,∀hr:0<r,
      letI : Finite (field F L r) := finite F L r hr
      letI : Algebra.IsAlgebraic (field F L r) L :=
        Algebra.IsAlgebraic.tower_top (K:=F) (field F L r)
      LinearStatement (field F L r) L)
    (hOddCycles : ∀r:ℕ,∀hr:0<r,
      letI : Finite (field F L r) := finite F L r hr
      letI : Algebra.IsAlgebraic (field F L r) L :=
        Algebra.IsAlgebraic.tower_top (K:=F) (field F L r)
      UnitaryStatement (field F L r) L)
    (chi : Irr (standardSU F K hquad n)) (hchi : Irr.LiesAbove (toGU F K hquad n) chi rho)
    : pullbackIrr (SourceUnitaryConcretePrimalR7.standardEquiv F L (commonLevel n) n alpha hn
        (ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) (commonLevel n) n alpha) (SourceUnitaryCentralizerLangR7.orbit_fibers F L (commonLevel n) n alpha) hLang K hquad e) chi ∈
      series p psi V (SourceUnitaryConcreteDualR7.datum F L (commonLevel n) n alpha hn
        (ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) (commonLevel n) n alpha) (SourceUnitaryCentralizerLangR7.orbit_fibers F L (commonLevel n) n alpha)) false
        (lowerToUpperDual (F:=F) (L:=L) _
          (SourceUnitaryOrbitSimultaneousDualR7.lowerParameter F L p (commonLevel n) n alpha hn)) := by
  exact SourceOriginalBlockSeriesR8.unitary_constituent
    h hb hJordan F L K hquad e hGrove p psi U hE2 n hn alpha rho hrho V hEval hColumn hNat
    hConjugacy hLang hCycles hOddCycles chi hchi
    (ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) (commonLevel n) n alpha) (SourceUnitaryCentralizerLangR7.orbit_fibers F L (commonLevel n) n alpha)
    (SourceUnitaryOrbitSimultaneousDualR7.reversal F L p (commonLevel n) n alpha)
    (SourceUnitaryOrbitSimultaneousDualR7.reversal_conjugates F L p (commonLevel n) n alpha)

include hE2 hrho hEval hColumn hNat in
theorem unitary_mixed
    (hConjugacy : RationalSeriesConjugacyInput F L p psi V)
    (hLang : UnitaryStatement F L)
    (hCycles : ∀r:ℕ,∀hr:0<r,
      letI : Finite (field F L r) := finite F L r hr
      letI : Algebra.IsAlgebraic (field F L r) L :=
        Algebra.IsAlgebraic.tower_top (K:=F) (field F L r)
      LinearStatement (field F L r) L)
    (hOddCycles : ∀r:ℕ,∀hr:0<r,
      letI : Finite (field F L r) := finite F L r hr
      letI : Algebra.IsAlgebraic (field F L r) L :=
        Algebra.IsAlgebraic.tower_top (K:=F) (field F L r)
      UnitaryStatement (field F L r) L)
    (chi : Irr (standardSU F K hquad n)) (hchi : Irr.LiesAbove (toGU F K hquad n) chi rho)
    (z : FiniteTorusCharacterFourierR3.fixedTorus (inverseFrobenius F L) 1)
    (hgraph : ∀x,ScalarLabelWeightedSupportR6.weight L (inverseFrobenius F L) (commonLevel n) n alpha (z.val*x⁻¹)=
      ScalarLabelWeightedSupportR6.weight L (inverseFrobenius F L) (commonLevel n) n alpha x)
    : pullbackIrr (SourceUnitaryConcretePrimalR7.standardEquiv F L (commonLevel n) n alpha hn
        (ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) (commonLevel n) n alpha z.val hgraph) (SourceUnitaryCentralizerLangR7.graph_fibers F L (commonLevel n) n alpha z.val hgraph) hLang K hquad e) chi ∈
      series p psi V (SourceUnitaryConcreteDualR7.datum F L (commonLevel n) n alpha hn
        (ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) (commonLevel n) n alpha z.val hgraph) (SourceUnitaryCentralizerLangR7.graph_fibers F L (commonLevel n) n alpha z.val hgraph)) false
        (lowerToUpperDual (F:=F) (L:=L) _
          (SourceUnitarySimultaneousDualR7.lowerParameter F L p (commonLevel n) n alpha z hgraph hn)) := by
  exact SourceOriginalBlockSeriesR8.unitary_constituent
    h hb hJordan F L K hquad e hGrove p psi U hE2 n hn alpha rho hrho V hEval hColumn hNat
    hConjugacy hLang hCycles hOddCycles chi hchi
    (ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) (commonLevel n) n alpha z.val hgraph) (SourceUnitaryCentralizerLangR7.graph_fibers F L (commonLevel n) n alpha z.val hgraph)
    (SourceUnitarySimultaneousDualR7.reversal F L p (commonLevel n) n alpha z hgraph)
    (SourceUnitarySimultaneousDualR7.reversal_conjugates F L p (commonLevel n) n alpha z hgraph)

end Unitary
end Feit.SourceOriginalProperLeviSeriesR8
