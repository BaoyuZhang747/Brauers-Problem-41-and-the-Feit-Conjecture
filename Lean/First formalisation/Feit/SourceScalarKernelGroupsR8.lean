import Feit.SourceLinearScalarQuotientR8
import Feit.SourceUnitaryScalarQuotientR8
import Feit.RegularCenterKernelEquivalenceR8

/-! The SAME original scalar map has the whole SL/SU center as a group
kernel, and its image is normal in L/M, so the counted cokernel is an actual
group quotient. Both are transported through the literal inclusion square. -/
noncomputable section
open scoped Classical
namespace Feit.SourceScalarKernelGroupsR8
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3 ScalarLabelProjectiveCentralizerR6
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
namespace Linear
open SourceLinearRegularQuotientR7 SourceLinearScalarQuotientR8
open SourceLinearRationalWeightSubgroupR6
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.LinearStatement F L)
  (w : Index L (scalarFrobenius F L) d n lam → ℤ)
  (hw : ∀i j,w (SourceLinearFrobeniusCentralizerR6.frobeniusIndex F L d n lam i)=
    w (SourceLinearFrobeniusCentralizerR6.frobeniusIndex F L d n lam j) ↔w i=w j)

def centerEquivKernel : Subgroup.center (SpecialLinearGroup (Fin n) F) ≃*
    (scalarProjection F L d n lam hn hLang w).ker :=
  (RegularCenterKernelEquivalenceR8.Linear.centerEquivKernel F n hn).trans
    (MulEquiv.subgroupCongr (projection_kernel F L d n lam hn hLang w hw).symm)

include hw in
theorem projection_range_normal : (scalarProjection F L d n lam hn hLang w).range.Normal := by
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  letI : IsCyclic (GeneralLinearGroup (Fin n) F ⧸ GeneralLinearDeterminantQuotientR3.specialImage F (Fin n)) :=
    GeneralLinearDeterminantQuotientR3.quotient_isCyclic F (Fin n)
  letI : IsCyclic ((rationalL F L d n lam hn hLang w) ⧸ (lowerInclusion F L d n lam hn hLang w).range) :=
    isCyclic_of_injective (quotientEquiv F L d n lam hn hLang w hw).toMonoidHom
      (quotientEquiv F L d n lam hn hLang w hw).injective
  infer_instance
end Linear
namespace Unitary
open SourceUnitaryRegularQuotientR7 SourceUnitaryScalarQuotientR8
open SourceUnitaryRationalSubgroupR6
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L)
  (K : Type) [Field K] [Algebra F K] (hquad : Module.finrank F K=2) (iK : K →ₐ[F] L)
  (w : Index L (inverseFrobenius F L) d n lam → ℤ)
  (hw : ∀i j,w (SourceUnitaryFrobeniusCentralizerR6.frobeniusIndex F L d n lam i)=
    w (SourceUnitaryFrobeniusCentralizerR6.frobeniusIndex F L d n lam j) ↔w i=w j)

def centerEquivKernel (hn3 : 3≤n) : Subgroup.center (standardSU F K hquad n) ≃*
    (scalarProjection F L d n lam hn hLang K hquad iK w).ker :=
  (RegularCenterKernelEquivalenceR8.Unitary.centerEquivKernel F K hquad n hn3).trans
    (MulEquiv.subgroupCongr (projection_kernel F L d n lam hn hLang K hquad iK w hw).symm)

include hw in
theorem projection_range_normal : (scalarProjection F L d n lam hn hLang K hquad iK w).range.Normal := by
  letI : IsCyclic (standardGU F K hquad n ⧸ StandardUnitaryDeterminantQuotientR3.specialImage F K hquad n) :=
    StandardUnitaryDeterminantQuotientR3.quotient_isCyclic F K hquad n hn
  letI : IsCyclic ((rationalL F L d n lam hn hLang K hquad iK w) ⧸ (lowerInclusion F L d n lam hn hLang K hquad iK w).range) :=
    isCyclic_of_injective (quotientEquiv F L d n lam hn hLang K hquad iK w hw).toMonoidHom
      (quotientEquiv F L d n lam hn hLang K hquad iK w hw).injective
  infer_instance
end Unitary
end Feit.SourceScalarKernelGroupsR8
