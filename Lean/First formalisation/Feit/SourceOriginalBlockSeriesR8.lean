/- Conditional use of the exact toral-column naturality registered at
outputs/formalisation/resume8-concrete-toral-naturality-input-registration.json,
SHA256 5b9a7b3e4943a4b0edb668cda0e7c5f7dde54b11f01ab7d0922e060c5b7ed3c4.
The fixed genuinely published V, SAME psi and literal original Lang intertwiner
are retained. No input inhabitant, comparison or series premise is constructed. -/
import Feit.SourceOriginalStandardSeriesR8
import Feit.SourceLinearStandardBlockCoordinatesR8
import Feit.SourceUnitaryStandardBlockCoordinatesR8
import Feit.ClassicalConcreteSeriesTransportR8

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
open scoped BigOperators Classical
namespace Feit.SourceOriginalBlockSeriesR8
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
theorem linear_constituent
    (hConjugacy : RationalSeriesConjugacyInput F L p psi V)
    (hLang : LinearStatement F L)
    (hCycles : ∀r:ℕ,∀hr:0<r,
      letI : Finite (field F L r) := finite F L r hr
      letI : Algebra.IsAlgebraic (field F L r) L :=
        Algebra.IsAlgebraic.tower_top (K:=F) (field F L r)
      LinearStatement (field F L r) L)
    (chi : Irr (Matrix.SpecialLinearGroup (Fin n) F)) (hchi : Irr.LiesAbove (Matrix.SpecialLinearGroup.toGL) chi rho)
    (w : Index L (scalarFrobenius F L) (commonLevel n) n alpha → ℤ)
    (hw : ∀i j,w (SourceLinearFrobeniusCentralizerR6.frobeniusIndex F L (commonLevel n) n alpha i)=
      w (SourceLinearFrobeniusCentralizerR6.frobeniusIndex F L (commonLevel n) n alpha j) ↔ w i=w j)
    (r : Equiv.Perm (Fin n))
    (hr : r*SourceStandardFrobeniusIndexR7.Linear.standardIndex F L (commonLevel n) n alpha*r⁻¹=
      (SourceStandardFrobeniusIndexR7.Linear.standardIndex F L (commonLevel n) n alpha)⁻¹) :
    pullbackIrr (SourceLinearConcretePrimalR7.standardEquiv F L (commonLevel n) n alpha hn w hw hLang) chi ∈
      series p psi V (SourceLinearConcreteDualR7.datum F L (commonLevel n) n alpha hn w hw) false
        (SourceLinearStandardBlockCoordinatesR8.upperParameter F L (commonLevel n) n alpha hn w hw r hr) := by
  have hstd := SourceOriginalStandardSeriesR8.linear_constituent
    h hb hJordan F L p psi U hE2 n hn alpha rho hrho V hEval hColumn
    hConjugacy hLang hCycles chi hchi
  let v := SourceStandardFrobeniusIndexR7.Linear.standardIndex F L (commonLevel n) n alpha
  let W := SourceLinearInverseDualParameterR7.weights F L (commonLevel n) n alpha w
  have hW := SourceStandardFrobeniusIndexR7.transfer_fibers
    (SourceLinearFixedReindexR6.indexEquiv F L (commonLevel n) n alpha)
    (SourceLinearFrobeniusCentralizerR6.frobeniusIndex F L (commonLevel n) n alpha) w hw
  have heq := ClassicalConcreteSeriesTransportR8.series_iff F L p psi V hEval hNat
    (GeometricSourceLinearTorusPairR7.datum F L n hn) v W hW 1 r (by change (1 : Equiv.Perm (Fin n))*1*1⁻¹=1⁻¹; simp) hr
    (SourceLinearLangChoiceR6.conjugator F L (commonLevel n) n alpha hn hLang)
    (SourceLinearStandardBlockCoordinatesR8.primal_equation F L (commonLevel n) n alpha hn hLang)
    (SourceLinearStandardBlockCoordinatesR8.upperParameter F L (commonLevel n) n alpha hn w hw r hr)
    (pullbackIrr (GeometricSourceStandardRationalR8.linearEquiv F L n hn).symm chi)
  rw [SourceLinearStandardBlockCoordinatesR8.character_pullback,
    SourceLinearStandardBlockCoordinatesR8.dual_parameter] at heq
  exact heq.mpr hstd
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
theorem unitary_constituent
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
    (w : Index L (inverseFrobenius F L) (commonLevel n) n alpha → ℤ)
    (hw : ∀i j,w (SourceUnitaryFrobeniusCentralizerR6.frobeniusIndex F L (commonLevel n) n alpha i)=
      w (SourceUnitaryFrobeniusCentralizerR6.frobeniusIndex F L (commonLevel n) n alpha j) ↔ w i=w j)
    (r : Equiv.Perm (Fin n))
    (hr : r*SourceStandardFrobeniusIndexR7.Unitary.standardIndex F L (commonLevel n) n alpha*r⁻¹=
      (SourceStandardFrobeniusIndexR7.Unitary.standardIndex F L (commonLevel n) n alpha)⁻¹) :
    pullbackIrr (SourceUnitaryConcretePrimalR7.standardEquiv F L (commonLevel n) n alpha hn w hw hLang K hquad e) chi ∈
      series p psi V (SourceUnitaryConcreteDualR7.datum F L (commonLevel n) n alpha hn w hw) false
        (SourceUnitaryStandardBlockCoordinatesR8.upperParameter F L (commonLevel n) n alpha hn w hw r hr) := by
  have hstd := SourceOriginalStandardSeriesR8.unitary_constituent
    h hb hJordan F L K hquad e hGrove p psi U hE2 n hn alpha rho hrho V hEval hColumn
    hConjugacy hLang hCycles hOddCycles chi hchi
  let v := SourceStandardFrobeniusIndexR7.Unitary.standardIndex F L (commonLevel n) n alpha
  let W := SourceUnitaryInverseDualParameterR7.weights F L (commonLevel n) n alpha w
  have hW := SourceStandardFrobeniusIndexR7.transfer_fibers
    (SourceUnitaryFixedReindexR6.indexEquiv F L (commonLevel n) n alpha)
    (SourceUnitaryFrobeniusCentralizerR6.frobeniusIndex F L (commonLevel n) n alpha) w hw
  have heq := ClassicalConcreteSeriesTransportR8.series_iff F L p psi V hEval hNat
    (GeometricSourceUnitaryTorusPairR8.datum F L n hn) v W hW 1 r (by change (1 : Equiv.Perm (Fin n))*1*1⁻¹=1⁻¹; simp) hr
    (SourceUnitaryLangDescentR6.solution F L (commonLevel n) n alpha hn hLang)
    (SourceUnitaryStandardBlockCoordinatesR8.primal_equation F L (commonLevel n) n alpha hn hLang)
    (SourceUnitaryStandardBlockCoordinatesR8.upperParameter F L (commonLevel n) n alpha hn w hw r hr)
    (pullbackIrr (GeometricSourceStandardRationalR8.unitaryEquiv F L n hn K hquad e).symm chi)
  rw [SourceUnitaryStandardBlockCoordinatesR8.character_pullback,
    SourceUnitaryStandardBlockCoordinatesR8.dual_parameter F L (commonLevel n) n alpha hn w hw hLang K hquad e r hr] at heq
  exact heq.mpr hstd
end Unitary
end Feit.SourceOriginalBlockSeriesR8
