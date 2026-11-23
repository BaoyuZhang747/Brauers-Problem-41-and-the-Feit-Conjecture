import Feit.TypeANormalizedPairedWordR10
import Feit.TypeANormalizedPairedReferenceR10
import Feit.TypeAOrderedFrameReturnR10
import Feit.WeightFiberCycleR6

/-! WORK ONLY, pending native868 own gates and all exact parent passes.
The internal and wrap arrows are the literal ordered arrays, with closing
permutation E * (v^r)^-1. The SAME lower-Levi condition is derived for every
arrow; no commutation of E and v is assumed. All raw word guards and the
paired reference are constructed by the previously reviewed concrete maps.
Original selected-source applicability and return identification are separate. -/
noncomputable section
open scoped Classical
namespace Feit.TypeAOrderedPairedConstructorR10
open Matrix PairedCyclicProductToralDomainR9 TypeAOrderedFrameReturnR10

variable (r n : ℕ) (w : Fin n → ℤ) (v E : Equiv.Perm (Fin n))
  (hv : ∀i j, w (v i)=w (v j) ↔ w i=w j)
  (hE : ∀i j, w (E i)=w (E j) ↔ w i=w j)

include hv hE in
theorem arrow_fibres (j : Index r) (i h : Fin n) :
    w (arrowPermutation r v E j i)=w (arrowPermutation r v E j h) ↔ w i=w h := by
  cases j using Fin.lastCases
  · simp only [arrowPermutation, Fin.lastCases_last]
    have hp := WeightFiberCycleR6.power_preserves (Fin n) w v hv r
      ((v^r)⁻¹ i) ((v^r)⁻¹ h)
    have hi : w ((v^r)⁻¹ i)=w ((v^r)⁻¹ h) ↔ w i=w h := by
      simpa only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] using hp.symm
    exact (hE ((v^r)⁻¹ i) ((v^r)⁻¹ h)).trans hi
  · simpa only [arrowPermutation, Fin.lastCases_castSucc] using hv i h

variable (F L : Type) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (hn : 0<n) (k : ℕ) (hk : 0<k) (b epsilon : Bool)
  (H : Index r → GeneralLinearGroup (Fin n) L)
  (hH : ∀j, H j ∈ GeneralLinearWeightCentralizerR6.centralizer (Fin n) w L)

/-- Actual ordered word and paired reference in the SAME standard Levi. -/
def datum : PairedWordDatum L p r n :=
  TypeANormalizedPairedReferenceR10.paired L p r n hn k hk
    (arrowGraph r b epsilon) (arrowPermutation r v E) H w
    (TypeANormalizedPairedWordR10.wordDatum F L p r n hn k hk
      (arrowGraph r b epsilon) (arrowPermutation r v E) H w
      (arrow_fibres r n w v E hv hE) hH)
    rfl hH (arrow_fibres r n w v E hv hE)

end Feit.TypeAOrderedPairedConstructorR10
