import Feit.SourceLinearFixedDiagonalAdjustmentR8
import Feit.SourceUnitaryFixedDiagonalAdjustmentR8

/-! The actual finite determinant adjustments preserve every original
weight subgroup after every coefficient-ring map. All source pullbacks are
through the SAME chosen Lang solution and original quadratic embedding. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceFixedDiagonalBaseChangeR8
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelProjectiveCentralizerR6 CenteredStandardUnitaryGroupR3
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]

section Linear
variable (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance linearTorusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.LinearStatement F L)
local notation "S" => Index L (scalarFrobenius F L) d n lam

theorem linear_conjugate_mem_iff (g : GeneralLinearGroup (Fin n) F)
    (A : Type) [CommRing A] (j : L→+*A) (w : S→ℤ) (x : GeneralLinearGroup S A) :
    GeneralLinearGroup.map j (((SourceLinearLangChoiceR6.fixedToStandard F L d n lam hn hLang).symm
      (SourceLinearFixedDiagonalAdjustmentR8.adjustment F L d n lam hn hLang g)).val)*x*
      (GeneralLinearGroup.map j (((SourceLinearLangChoiceR6.fixedToStandard F L d n lam hn hLang).symm
        (SourceLinearFixedDiagonalAdjustmentR8.adjustment F L d n lam hn hLang g)).val))⁻¹∈
          GeneralLinearWeightCentralizerR6.centralizer S w A ↔
      x∈GeneralLinearWeightCentralizerR6.centralizer S w A := by
  obtain ⟨a,ha⟩ := SourceLinearFixedDiagonalAdjustmentR8.adjustment_diagonal F L d n lam hn hLang g
  rw [ha]
  exact FixedDiagonalDeterminantLiftR8.map_conjugate_mem_iff S L a A j w x

end Linear

section Unitary
variable (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance unitaryTorusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L)
variable (K : Type) [Field K] [Algebra F K] (hquad : Module.finrank F K=2) (e : K →ₐ[F] L)
local notation "S" => Index L (inverseFrobenius F L) d n lam

theorem unitary_conjugate_mem_iff (g : standardGU F K hquad n)
    (A : Type) [CommRing A] (j : L→+*A) (w : S→ℤ) (x : GeneralLinearGroup S A) :
    GeneralLinearGroup.map j (((SourceUnitaryLangDescentR6.equiv F L d n lam hn hLang K hquad e).symm
      (SourceUnitaryFixedDiagonalAdjustmentR8.adjustment F L d n lam hn hLang K hquad e g)).val)*x*
      (GeneralLinearGroup.map j (((SourceUnitaryLangDescentR6.equiv F L d n lam hn hLang K hquad e).symm
        (SourceUnitaryFixedDiagonalAdjustmentR8.adjustment F L d n lam hn hLang K hquad e g)).val))⁻¹∈
          GeneralLinearWeightCentralizerR6.centralizer S w A ↔
      x∈GeneralLinearWeightCentralizerR6.centralizer S w A := by
  obtain ⟨a,ha⟩ := SourceUnitaryFixedDiagonalAdjustmentR8.adjustment_diagonal F L d n lam hn hLang K hquad e g
  rw [ha]
  exact FixedDiagonalDeterminantLiftR8.map_conjugate_mem_iff S L a A j w x

end Unitary

end Feit.SourceFixedDiagonalBaseChangeR8
