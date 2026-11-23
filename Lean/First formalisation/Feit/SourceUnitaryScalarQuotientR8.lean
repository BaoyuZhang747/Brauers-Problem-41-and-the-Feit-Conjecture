import Feit.SourceUnitaryRegularQuotientR7
import Feit.RegularScalarQuotientR8
import Feit.RegularCenterIntersectionR8

/-! The original regular subgroup's full scalar kernel and literal scalar
map into L/M. The SAME source coordinates give inclusion-induced L/M≃G/N,
so the scalar kernel and cokernel gcd are consequences, not new premises. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUnitaryScalarQuotientR8
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3 ScalarLabelProjectiveCentralizerR6
open SourceUnitaryRationalSubgroupR6 SourceUnitaryRationalSupplementR7 SourceUnitaryRegularQuotientR7
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L)
  (K : Type) [Field K] [Algebra F K] (hquad : Module.finrank F K=2) (iK : K →ₐ[F] L)
  (w : Index L (inverseFrobenius F L) d n lam → ℤ)
local notation "C" => MonoidHom.range (RegularScalarKernelR8.Unitary.scalar F K hquad n)
local notation "H" => rationalL F L d n lam hn hLang K hquad iK w
local notation "J" => MonoidHom.range (lowerInclusion F L d n lam hn hLang K hquad iK w)

theorem scalars_le : C≤H := by
  rw [RegularScalarKernelR8.Unitary.scalar_range F K hquad n hn]
  exact SourceUnitaryRationalSupplementR7.scalars_le F L d n lam hn hLang K hquad iK w

theorem action_ker (hn3 : 3≤n) :
    ((RegularGroupConjugationR7.Unitary.action F K hquad n).comp (H).subtype).ker= (C).subgroupOf H := by
  ext g
  change g.val∈(RegularGroupConjugationR7.Unitary.action F K hquad n).ker ↔g.val∈C
  rw [RegularScalarKernelR8.Unitary.kernel_eq F K hquad n hn3]

def scalarInclusion : C→*H := Subgroup.inclusion (scalars_le F L d n lam hn hLang K hquad iK w)

def scalarProjection : C→*H ⧸ J := (QuotientGroup.mk' J).comp (scalarInclusion F L d n lam hn hLang K hquad iK w)

variable (hw : ∀i j,w (SourceUnitaryFrobeniusCentralizerR6.frobeniusIndex F L d n lam i)=
    w (SourceUnitaryFrobeniusCentralizerR6.frobeniusIndex F L d n lam j) ↔w i=w j)

theorem projection_square (c : C) :
    quotientEquiv F L d n lam hn hLang K hquad iK w hw (scalarProjection F L d n lam hn hLang K hquad iK w c)=
      RegularScalarQuotientR8.Unitary.projection F K hquad n c := rfl

theorem projection_kernel (hw : ∀i j,w (SourceUnitaryFrobeniusCentralizerR6.frobeniusIndex F L d n lam i)=
    w (SourceUnitaryFrobeniusCentralizerR6.frobeniusIndex F L d n lam j) ↔w i=w j) :
    (scalarProjection F L d n lam hn hLang K hquad iK w).ker=(RegularScalarQuotientR8.Unitary.projection F K hquad n).ker := by
  ext c
  change scalarProjection F L d n lam hn hLang K hquad iK w c=1 ↔RegularScalarQuotientR8.Unitary.projection F K hquad n c=1
  rw [←projection_square F L d n lam hn hLang K hquad iK w hw c,←map_one (quotientEquiv F L d n lam hn hLang K hquad iK w hw),
    (quotientEquiv F L d n lam hn hLang K hquad iK w hw).injective.eq_iff]

theorem scalar_kernel_card (hw : ∀i j,w (SourceUnitaryFrobeniusCentralizerR6.frobeniusIndex F L d n lam i)=
    w (SourceUnitaryFrobeniusCentralizerR6.frobeniusIndex F L d n lam j) ↔w i=w j) :
    Nat.card (scalarProjection F L d n lam hn hLang K hquad iK w).ker=Nat.gcd n (Nat.card F+1) := by
  rw [projection_kernel F L d n lam hn hLang K hquad iK w hw]
  exact RegularScalarQuotientR8.Unitary.kernel_card F K hquad n hn

theorem scalar_cokernel_card (hw : ∀i j,w (SourceUnitaryFrobeniusCentralizerR6.frobeniusIndex F L d n lam i)=
    w (SourceUnitaryFrobeniusCentralizerR6.frobeniusIndex F L d n lam j) ↔w i=w j) :
    Nat.card ((H ⧸ J) ⧸ (scalarProjection F L d n lam hn hLang K hquad iK w).range)=Nat.gcd n (Nat.card F+1) := by
  change (scalarProjection F L d n lam hn hLang K hquad iK w).range.index=_
  rw [RegularScalarQuotientR8.range_index (MulEquiv.refl C)
    (quotientEquiv F L d n lam hn hLang K hquad iK w hw) (scalarProjection F L d n lam hn hLang K hquad iK w)
    (RegularScalarQuotientR8.Unitary.projection F K hquad n) (projection_square F L d n lam hn hLang K hquad iK w hw)]
  exact RegularScalarQuotientR8.Unitary.cokernel_card F K hquad n hn
end Feit.SourceUnitaryScalarQuotientR8
