import Feit.SourceLinearRegularQuotientR7
import Feit.RegularScalarQuotientR8
import Feit.RegularCenterIntersectionR8

/-! The original regular subgroup's full scalar kernel and literal scalar
map into L/M. The SAME source coordinates give inclusion-induced L/M≃G/N,
so the scalar kernel and cokernel gcd are consequences, not new premises. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceLinearScalarQuotientR8
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3 ScalarLabelProjectiveCentralizerR6
open SourceLinearRationalWeightSubgroupR6 SourceLinearRationalSupplementR7 SourceLinearRegularQuotientR7
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.LinearStatement F L)
  (w : Index L (scalarFrobenius F L) d n lam → ℤ)
local notation "C" => MonoidHom.range (GeneralLinearGroup.scalar (Fin n) : Fˣ→*GeneralLinearGroup (Fin n) F)
local notation "H" => rationalL F L d n lam hn hLang w
local notation "J" => MonoidHom.range (lowerInclusion F L d n lam hn hLang w)

theorem scalars_le : C≤H := by
  exact SourceLinearRationalSupplementR7.scalars_le F L d n lam hn hLang w

theorem action_ker :
    ((RegularGroupConjugationR7.Linear.action F n).comp (H).subtype).ker= (C).subgroupOf H := by
  ext g
  change g.val∈(RegularGroupConjugationR7.Linear.action F n).ker ↔g.val∈C
  rw [RegularScalarKernelR8.Linear.kernel_eq F n hn]

def scalarInclusion : C→*H := Subgroup.inclusion (scalars_le F L d n lam hn hLang w)

def scalarProjection : C→*H ⧸ J := (QuotientGroup.mk' J).comp (scalarInclusion F L d n lam hn hLang w)

variable (hw : ∀i j,w (SourceLinearFrobeniusCentralizerR6.frobeniusIndex F L d n lam i)=
    w (SourceLinearFrobeniusCentralizerR6.frobeniusIndex F L d n lam j) ↔w i=w j)

theorem projection_square (c : C) :
    quotientEquiv F L d n lam hn hLang w hw (scalarProjection F L d n lam hn hLang w c)=
      RegularScalarQuotientR8.Linear.projection F n c := rfl

theorem projection_kernel (hw : ∀i j,w (SourceLinearFrobeniusCentralizerR6.frobeniusIndex F L d n lam i)=
    w (SourceLinearFrobeniusCentralizerR6.frobeniusIndex F L d n lam j) ↔w i=w j) :
    (scalarProjection F L d n lam hn hLang w).ker=(RegularScalarQuotientR8.Linear.projection F n).ker := by
  ext c
  change scalarProjection F L d n lam hn hLang w c=1 ↔RegularScalarQuotientR8.Linear.projection F n c=1
  rw [←projection_square F L d n lam hn hLang w hw c,←map_one (quotientEquiv F L d n lam hn hLang w hw),
    (quotientEquiv F L d n lam hn hLang w hw).injective.eq_iff]

theorem scalar_kernel_card (hw : ∀i j,w (SourceLinearFrobeniusCentralizerR6.frobeniusIndex F L d n lam i)=
    w (SourceLinearFrobeniusCentralizerR6.frobeniusIndex F L d n lam j) ↔w i=w j) :
    Nat.card (scalarProjection F L d n lam hn hLang w).ker=Nat.gcd n (Nat.card F-1) := by
  rw [projection_kernel F L d n lam hn hLang w hw]
  exact RegularScalarQuotientR8.Linear.kernel_card F n hn

theorem scalar_cokernel_card (hw : ∀i j,w (SourceLinearFrobeniusCentralizerR6.frobeniusIndex F L d n lam i)=
    w (SourceLinearFrobeniusCentralizerR6.frobeniusIndex F L d n lam j) ↔w i=w j) :
    Nat.card ((H ⧸ J) ⧸ (scalarProjection F L d n lam hn hLang w).range)=Nat.gcd n (Nat.card F-1) := by
  change (scalarProjection F L d n lam hn hLang w).range.index=_
  rw [RegularScalarQuotientR8.range_index (MulEquiv.refl C)
    (quotientEquiv F L d n lam hn hLang w hw) (scalarProjection F L d n lam hn hLang w)
    (RegularScalarQuotientR8.Linear.projection F n) (projection_square F L d n lam hn hLang w hw)]
  exact RegularScalarQuotientR8.Linear.cokernel_card F n hn
end Feit.SourceLinearScalarQuotientR8
