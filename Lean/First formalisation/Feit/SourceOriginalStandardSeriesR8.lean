/- Conditional use of the exact old column formulas registered in
outputs/formalisation/resume8-profile-toral-column-input-registration.json
(SHA256 bda23fb02aab5fb3a8a0aba0df635a11d5ce6927bee39a436f9cba4e949363a6).
Only the fixed genuinely published source, SAME psi and registered normalization
are interpreted; no input inhabitant or arbitrary column model is constructed. -/

import Feit.SourceOriginalProfileToralExpansionR8
import Feit.GeometricSourceProfileRationalConjugacyR8
import Feit.ClassicalToralColumnSpanR8
import Feit.VirtualFiberProductTransport
import Feit.InductionConstituents
import Feit.ActualProfileToralColumnInterfaceR8
import Feit.NormalizedLinearSourceCharacterInterfaceR6
import Feit.NormalizedUnitarySourceCharacterInterfaceR6
import Feit.CenteredStandardSpecialUnitaryR3

/-! Actual registered-column consumer.
Every original constituent lies in the series of the SAME source Lang point
in the actual standard datum, by the derived original toral expansion. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.SourceOriginalStandardSeriesR8
open GeometricSourceTorusTermsR6 ActualSourceScalarLabelsR5
open FiniteTorusDualLabelsR3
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

include hE2 hrho hEval hColumn in
theorem linear_constituent
    (hConjugacy : RationalSeriesConjugacyInput F L p psi V)
    (hLang : LinearStatement F L)
    (hCycles : ∀r:ℕ,∀hr:0<r,
      letI : Finite (field F L r) := finite F L r hr
      letI : Algebra.IsAlgebraic (field F L r) L :=
        Algebra.IsAlgebraic.tower_top (K:=F) (field F L r)
      LinearStatement (field F L r) L)
    (chi : Irr (Matrix.SpecialLinearGroup (Fin n) F)) (hchi : Irr.LiesAbove (Matrix.SpecialLinearGroup.toGL) chi rho) :
    pullbackIrr (GeometricSourceStandardRationalR8.linearEquiv F L n hn).symm chi ∈
      series p psi V (GeometricSourceLinearTorusPairR7.datum F L n hn) false (GeometricSourceStandardDualR8.linearParameter F L n hn alpha hLang) := by
  let E := GeometricSourceStandardRationalR8.linearEquiv F L n hn
  letI : Fintype (Matrix.SpecialLinearGroup (Fin n) F) := Fintype.ofFinite _
  obtain ⟨c,hc⟩ := SourceOriginalProfileToralExpansionR8.linear_datum
    h hb hJordan F L p psi U hE2 n hn alpha rho hrho V hEval hColumn
  apply ClassicalToralColumnSpanR8.series_of_toral_expansion F L p psi V
    (GeometricSourceLinearTorusPairR7.datum F L n hn) false hConjugacy (GeometricSourceStandardDualR8.linearParameter F L n hn alpha hLang) (GeometricSourceStandardDualR8.linearParameter_semisimple F L n hn alpha hLang)
    (fun gamma => (GeometricSourceLinearTorusPointsR8.dualPoint F L p psi n hn (profileLabel _ _ _ (linearLabelsEquiv F L p psi n alpha) gamma)).val)
    (fun gamma => GeometricSourceProfileRationalConjugacyR8.linear_profile_semisimple F L p psi n hn (profileLabel _ _ _ (linearLabelsEquiv F L p psi n alpha) gamma))
    (fun gamma => GeometricSourceProfileRationalConjugacyR8.linear_profile_conjugacy F L p psi n hn alpha gamma hLang hCycles)
    (fun gamma => GeometricSourceLinearTorusPairR7.torusPair F L n hn (profileLabel _ _ _ (linearLabelsEquiv F L p psi n alpha) gamma))
    (fun gamma => (GeometricSourceLinearTorusPointsR8.dualPoint F L p psi n hn (profileLabel _ _ _ (linearLabelsEquiv F L p psi n alpha) gamma)).property)
    c _ hc (pullbackIrr E.symm chi)
  have he := pairing_comp_equiv E.symm (fun g => rho (Matrix.SpecialLinearGroup.toGL g)) (fun g => chi g)
  have hp : characterInnerProduct
      (fun g => rho (Matrix.SpecialLinearGroup.toGL (E.symm g)))
      (fun g => pullbackIrr E.symm chi g) =
        characterInnerProduct (fun g => rho (Matrix.SpecialLinearGroup.toGL g)) (fun g => chi g) := by
    simpa only [pullbackIrr_apply] using he
  rw [hp,characterInnerProduct_comm]
  exact hchi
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

include hE2 hrho hEval hColumn in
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
    (chi : Irr (standardSU F K hquad n)) (hchi : Irr.LiesAbove (toGU F K hquad n) chi rho) :
    pullbackIrr (GeometricSourceStandardRationalR8.unitaryEquiv F L n hn K hquad e).symm chi ∈
      series p psi V (GeometricSourceUnitaryTorusPairR8.datum F L n hn) false (GeometricSourceStandardDualR8.unitaryParameter F L n hn K hquad e alpha hLang) := by
  let E := GeometricSourceStandardRationalR8.unitaryEquiv F L n hn K hquad e
  letI : Fintype (standardSU F K hquad n) := Fintype.ofFinite _
  obtain ⟨c,hc⟩ := SourceOriginalProfileToralExpansionR8.unitary_datum
    h hb hJordan F L K hquad e hGrove p psi U hE2 n hn alpha rho hrho V hEval hColumn
  apply ClassicalToralColumnSpanR8.series_of_toral_expansion F L p psi V
    (GeometricSourceUnitaryTorusPairR8.datum F L n hn) false hConjugacy (GeometricSourceStandardDualR8.unitaryParameter F L n hn K hquad e alpha hLang) (GeometricSourceStandardDualR8.unitaryParameter_semisimple F L n hn K hquad e alpha hLang)
    (fun gamma => (GeometricSourceUnitaryTorusPointsR8.dualPoint F K L hquad e hGrove p psi n hn (profileLabel _ _ _ (unitaryLabelsEquiv F L p psi n alpha) gamma)).val)
    (fun gamma => GeometricSourceProfileRationalConjugacyR8.unitary_profile_semisimple F L p psi n hn K hquad e hGrove (profileLabel _ _ _ (unitaryLabelsEquiv F L p psi n alpha) gamma))
    (fun gamma => GeometricSourceProfileRationalConjugacyR8.unitary_profile_conjugacy F L p psi n hn K hquad e hGrove alpha gamma hLang hCycles hOddCycles)
    (fun gamma => GeometricSourceUnitaryTorusPairR8.torusPair F L K hquad e hGrove n hn (profileLabel _ _ _ (unitaryLabelsEquiv F L p psi n alpha) gamma))
    (fun gamma => (GeometricSourceUnitaryTorusPointsR8.dualPoint F K L hquad e hGrove p psi n hn (profileLabel _ _ _ (unitaryLabelsEquiv F L p psi n alpha) gamma)).property)
    c _ hc (pullbackIrr E.symm chi)
  have he := pairing_comp_equiv E.symm (fun g => rho (toGU F K hquad n g)) (fun g => chi g)
  have hp : characterInnerProduct
      (fun g => rho (toGU F K hquad n (E.symm g)))
      (fun g => pullbackIrr E.symm chi g) =
        characterInnerProduct (fun g => rho (toGU F K hquad n g)) (fun g => chi g) := by
    simpa only [pullbackIrr_apply] using he
  rw [hp,characterInnerProduct_comm]
  exact hchi
end Unitary
end Feit.SourceOriginalStandardSeriesR8
