import Feit.GeometricSourceStandardDualR8
import Feit.GeometricSourceLinearParameterConjugacyR8
import Feit.GeometricSourceUnitaryParameterConjugacyR8

/-! Every actual original profile parameter is conjugate in the SAME
standard rational dual group to the SAME original source Lang point.
The actual finite matrix conjugators supply the projective witnesses. -/
noncomputable section
open scoped Classical
namespace Feit.GeometricSourceProfileRationalConjugacyR8
open Matrix ClassicalBlockRationalDLInterfaceR7 FiniteTorusDualLabelsR3
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open GeometricSourceTorusTermsR6 ActualSourceScalarLabelsR5
open FiniteClassicalLangStatementR6 FiniteFrobeniusFixedFieldR6
open GeometricSourceStandardDualR8 FiniteFieldFixedMatricesR3

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (n : ℕ) (hn : 0<n)

theorem linear_profile_semisimple (mu : LinearLabels F L n) :
    semisimple F L (GeometricSourceLinearTorusPairR7.datum F L n hn)
      (GeometricSourceLinearTorusPointsR8.dualPoint F L p psi n hn mu).val.val :=
  ⟨GeometricSourceLinearTorusPairR7.dualConjugator F L n mu,
    GeometricSourceLinearTorusPointsR8.dualTuple F L p psi n mu, rfl⟩

theorem linear_profile_conjugacy (alpha : LinearScalarLabels F L n)
    (gamma : Profile (scalarFrobenius F L) (commonLevel n) n
      (linearLabelsEquiv F L p psi n alpha))
    (hLang : LinearStatement F L)
    (hCycles : ∀r:ℕ,∀hr:0<r,
      letI : Finite (field F L r) := finite F L r hr
      letI : Algebra.IsAlgebraic (field F L r) L :=
        Algebra.IsAlgebraic.tower_top (K:=F) (field F L r)
      LinearStatement (field F L r) L) :
    ∃x : rationalDual F L (GeometricSourceLinearTorusPairR7.datum F L n hn) false,
      x*(GeometricSourceLinearTorusPointsR8.dualPoint F L p psi n hn
        (profileLabel _ _ _ (linearLabelsEquiv F L p psi n alpha) gamma)).val*x⁻¹=
          linearParameter F L n hn alpha hLang := by
  obtain ⟨u,hu⟩ := GeometricSourceLinearParameterConjugacyR8.original_profile_conjugacy
    F L p psi n hn alpha gamma hLang hCycles
  have he : linearMap F L n hn u * linearParameter F L n hn alpha hLang *
      (linearMap F L n hn u)⁻¹=
        (GeometricSourceLinearTorusPointsR8.dualPoint F L p psi n hn
          (profileLabel _ _ _ (linearLabelsEquiv F L p psi n alpha) gamma)).val := by
    apply Subtype.ext
    change ProjGenLinGroup.mk (unitEmbedding (algebraMap F L) u) *
      ProjGenLinGroup.mk (unitEmbedding (algebraMap F L)
        (SourceLinearLangChoiceR6.sourcePoint F L (commonLevel n) n alpha hn hLang)) *
      (ProjGenLinGroup.mk (unitEmbedding (algebraMap F L) u))⁻¹=
        ProjGenLinGroup.mk (GeometricSourceLinearTorusPointsR8.dualMatrix F L p psi n
          (profileLabel _ _ _ (linearLabelsEquiv F L p psi n alpha) gamma))
    simpa only [map_mul,map_inv,linearLabelsEquiv] using congrArg ProjGenLinGroup.mk hu
  refine ⟨(linearMap F L n hn u)⁻¹,?_⟩
  rw [←he]
  group

variable (K : Type) [Field K] [Algebra F K]
  (hquad : Module.finrank F K=2) (e : K →ₐ[F] L)
  (hGrove : FiniteHermitianIsometryStatementR6.Statement F K hquad)

theorem unitary_profile_semisimple (mu : UnitaryLabels F L n) :
    semisimple F L (GeometricSourceUnitaryTorusPairR8.datum F L n hn)
      (GeometricSourceUnitaryTorusPointsR8.dualPoint F K L hquad e hGrove p psi n hn mu).val.val :=
  ⟨GeometricSourceUnitaryTorusPairR8.dualConjugator F L K hquad e hGrove n mu,
    GeometricSourceUnitaryTorusPointsR8.dualTuple F L p psi n mu, rfl⟩

theorem unitary_profile_conjugacy (alpha : UnitaryScalarLabels F L n)
    (gamma : Profile (inverseFrobenius F L) (commonLevel n) n
      (unitaryLabelsEquiv F L p psi n alpha))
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
      UnitaryStatement (field F L r) L) :
    ∃x : rationalDual F L (GeometricSourceUnitaryTorusPairR8.datum F L n hn) false,
      x*(GeometricSourceUnitaryTorusPointsR8.dualPoint F K L hquad e hGrove p psi n hn
        (profileLabel _ _ _ (unitaryLabelsEquiv F L p psi n alpha) gamma)).val*x⁻¹=
          unitaryParameter F L n hn K hquad e alpha hLang := by
  obtain ⟨u,hu⟩ := GeometricSourceUnitaryParameterConjugacyR8.original_profile_conjugacy
    F K L hquad e hGrove p psi n hn alpha gamma hLang hCycles hOddCycles
  have he : unitaryMap F L n hn K hquad e u * unitaryParameter F L n hn K hquad e alpha hLang *
      (unitaryMap F L n hn K hquad e u)⁻¹=
        (GeometricSourceUnitaryTorusPointsR8.dualPoint F K L hquad e hGrove p psi n hn
          (profileLabel _ _ _ (unitaryLabelsEquiv F L p psi n alpha) gamma)).val := by
    apply Subtype.ext
    change ProjGenLinGroup.mk (unitEmbedding e.toRingHom u.val) *
      ProjGenLinGroup.mk (unitEmbedding e.toRingHom
        (SourceUnitaryLangDescentR6.sourcePoint F L (commonLevel n) n alpha hn hLang K hquad e).val) *
      (ProjGenLinGroup.mk (unitEmbedding e.toRingHom u.val))⁻¹=
        ProjGenLinGroup.mk (GeometricSourceUnitaryTorusPointsR8.dualMatrix F K L hquad e hGrove p psi n
          (profileLabel _ _ _ (unitaryLabelsEquiv F L p psi n alpha) gamma))
    simpa only [Subgroup.coe_mul,Subgroup.coe_inv,map_mul,map_inv,unitaryLabelsEquiv] using congrArg ProjGenLinGroup.mk hu
  refine ⟨(unitaryMap F L n hn K hquad e u)⁻¹,?_⟩
  rw [←he]
  group

end Feit.GeometricSourceProfileRationalConjugacyR8
