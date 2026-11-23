import Feit.SourceSpecialWordMatrixR8
import Feit.CorrectedGraphUnipotentR6

/-! The retained source adjustment is diagonal even after the actual rank
reindexing. It belongs to every equality-weight centralizer over every
coefficient ring and therefore preserves every positive weight subgroup.
No graph-reversal or original-character fixedness is assumed here. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceSpecialWordDiagonalR8
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open GeneralLinearWeightCentralizerR6 WeightedUnipotentSubgroupsR2
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]

namespace Linear
variable (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.LinearStatement F L)
variable (b : Bool) (k : ℕ) (c : fixedTorus (scalarFrobenius F L) 1)
  (hc : ∀x,weight L (scalarFrobenius F L) d n lam
    (c.val*ScalarLabelOptionalFieldR7.unitAction L b (iterateFrobeniusEquiv L p k) x)=weight L (scalarFrobenius F L) d n lam x)

theorem map_diagonalMatrix_mem (A : Type) [CommRing A] (j : L→+*A) (w : Fin n→ℤ) :
    GeneralLinearGroup.map j (SourceSpecialWordMatrixR8.Linear.diagonalMatrix F L p d n lam hn hLang b k c hc)∈centralizer (Fin n) w A := by
  obtain ⟨a,ha⟩ := SourceLinearFixedDiagonalAdjustmentR8.adjustment_diagonal F L d n lam hn hLang
    (SourceLinearWholeWordRecognitionR8.inner F L p d n lam hn b k c hc hLang)⁻¹
  apply (mem_centralizer (Fin n) w A _).mpr
  intro u v huv
  have hne : u≠v := fun h=>huv (congrArg w h)
  unfold SourceSpecialWordMatrixR8.Linear.diagonalMatrix
  rw [ha]
  change j (Matrix.diagonal (fun i=>(a i:L))
    ((SourceLinearFixedReindexR6.indexEquiv F L d n lam).symm u)
    ((SourceLinearFixedReindexR6.indexEquiv F L d n lam).symm v))=0
  rw [Matrix.diagonal_apply_ne _ (fun h=>hne ((SourceLinearFixedReindexR6.indexEquiv F L d n lam).symm.injective h)),map_zero]

theorem diagonalMatrix_mem (w : Fin n→ℤ) :
    SourceSpecialWordMatrixR8.Linear.diagonalMatrix F L p d n lam hn hLang b k c hc∈centralizer (Fin n) w L := by
  exact map_diagonalMatrix_mem F L p d n lam hn hLang b k c hc L (RingHom.id L) w

theorem conjugates_unipotent (w : Fin n→ℤ) (a : ℤ) (ha : 0<a)
    (u : GeneralLinearGroup (Fin n) L) (hu : u∈unitSubgroup L w a ha) :
    (SourceSpecialWordMatrixR8.Linear.diagonalMatrix F L p d n lam hn hLang b k c hc)*u*(SourceSpecialWordMatrixR8.Linear.diagonalMatrix F L p d n lam hn hLang b k c hc)⁻¹∈unitSubgroup L w a ha :=
  CorrectedGraphUnipotentR6.centralizer_conjugates_unipotent (Fin n) L w a ha
    ⟨SourceSpecialWordMatrixR8.Linear.diagonalMatrix F L p d n lam hn hLang b k c hc,diagonalMatrix_mem F L p d n lam hn hLang b k c hc w⟩ u hu

end Linear

namespace Unitary
variable (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L)
variable (K : Type) [Field K] [Algebra F K] (hquad : Module.finrank F K=2) (e : K →ₐ[F] L)
variable (b : Bool) (k : ℕ) (c : fixedTorus (inverseFrobenius F L) 1)
  (hc : ∀x,weight L (inverseFrobenius F L) d n lam
    (c.val*ScalarLabelOptionalFieldR7.unitAction L b (iterateFrobeniusEquiv L p k) x)=weight L (inverseFrobenius F L) d n lam x)

theorem map_diagonalMatrix_mem (A : Type) [CommRing A] (j : L→+*A) (w : Fin n→ℤ) :
    GeneralLinearGroup.map j (SourceSpecialWordMatrixR8.Unitary.diagonalMatrix F L p d n lam hn hLang K hquad e b k c hc)∈centralizer (Fin n) w A := by
  obtain ⟨a,ha⟩ := SourceUnitaryFixedDiagonalAdjustmentR8.adjustment_diagonal F L d n lam hn hLang K hquad e
    (SourceUnitaryWholeWordRecognitionR8.inner F L p d n lam hn b k c hc hLang K hquad e)⁻¹
  apply (mem_centralizer (Fin n) w A _).mpr
  intro u v huv
  have hne : u≠v := fun h=>huv (congrArg w h)
  unfold SourceSpecialWordMatrixR8.Unitary.diagonalMatrix
  rw [ha]
  change j (Matrix.diagonal (fun i=>(a i:L))
    ((SourceUnitaryFixedReindexR6.indexEquiv F L d n lam).symm u)
    ((SourceUnitaryFixedReindexR6.indexEquiv F L d n lam).symm v))=0
  rw [Matrix.diagonal_apply_ne _ (fun h=>hne ((SourceUnitaryFixedReindexR6.indexEquiv F L d n lam).symm.injective h)),map_zero]

theorem diagonalMatrix_mem (w : Fin n→ℤ) :
    SourceSpecialWordMatrixR8.Unitary.diagonalMatrix F L p d n lam hn hLang K hquad e b k c hc∈centralizer (Fin n) w L := by
  exact map_diagonalMatrix_mem F L p d n lam hn hLang K hquad e b k c hc L (RingHom.id L) w

theorem conjugates_unipotent (w : Fin n→ℤ) (a : ℤ) (ha : 0<a)
    (u : GeneralLinearGroup (Fin n) L) (hu : u∈unitSubgroup L w a ha) :
    (SourceSpecialWordMatrixR8.Unitary.diagonalMatrix F L p d n lam hn hLang K hquad e b k c hc)*u*(SourceSpecialWordMatrixR8.Unitary.diagonalMatrix F L p d n lam hn hLang K hquad e b k c hc)⁻¹∈unitSubgroup L w a ha :=
  CorrectedGraphUnipotentR6.centralizer_conjugates_unipotent (Fin n) L w a ha
    ⟨SourceSpecialWordMatrixR8.Unitary.diagonalMatrix F L p d n lam hn hLang K hquad e b k c hc,diagonalMatrix_mem F L p d n lam hn hLang K hquad e b k c hc w⟩ u hu

end Unitary

end Feit.SourceSpecialWordDiagonalR8
