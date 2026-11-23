import Feit.SourceConjugateNormDefectR7
import Feit.ScalarLabelAllGraphWeightsR6
import Feit.ProjectiveCorrectedWordSpecialR7

/-! The original all-pair special-centralizer image contains every determinant-one
projective source stabilizer in the SAME Lang coordinate. This does not assert
that any algebraic correction is a rational point. -/
noncomputable section
open scoped Classical
namespace Feit.SourceConjugateAllPairImageR7
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelProjectiveCentralizerR6 ScalarLabelWeightedSupportR6

namespace Linear
open SourceConjugateCentralizerLangR7.Linear
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n) (h : GeneralLinearGroup (Fin n) L)
  (a : Lˣ) (hgraph : ∀x,weight L (scalarFrobenius F L) d n lam (a*x⁻¹)=weight L (scalarFrobenius F L) d n lam x)

theorem mem_of_scalar (g : GeneralLinearGroup (Fin n) L) (c : Lˣ)
    (hg : g*coordinate F L d n lam h (matrix L (scalarFrobenius F L) d n lam)*g⁻¹=
      GeneralLinearGroup.scalar _ c*coordinate F L d n lam h (matrix L (scalarFrobenius F L) d n lam))
    (hd : GeneralLinearGroup.det g=1) :
    g∈image F L d n lam (ScalarLabelAllGraphWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam a hgraph) h := by
  apply ProjectiveSpecialImageR7.full_special_map _ (Fin n) L
    (ScalarLabelAllGraphWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam a hgraph)
    (matrix L (scalarFrobenius F L) d n lam) (coordinate F L d n lam h)
    (SourceConjugateNormDefectR7.Linear.coordinate_scalar F L d n lam h)
    (SourceConjugateNormDefectR7.Linear.coordinate_det F L d n lam h)
    (ScalarLabelAllGraphWeightsR6.fullCentralizer_le L (scalarFrobenius F L) d n lam a hgraph)
  · exact ProjectiveCorrectedWordSpecialR7.mem_of_scalar (Fin n) L _ g c hg
  · exact hd
end Linear

namespace Unitary
open SourceConjugateCentralizerLangR7.Unitary
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n) (h : GeneralLinearGroup (Fin n) L)
  (a : Lˣ) (hgraph : ∀x,weight L (inverseFrobenius F L) d n lam (a*x⁻¹)=weight L (inverseFrobenius F L) d n lam x)

theorem mem_of_scalar (g : GeneralLinearGroup (Fin n) L) (c : Lˣ)
    (hg : g*coordinate F L d n lam h (matrix L (inverseFrobenius F L) d n lam)*g⁻¹=
      GeneralLinearGroup.scalar _ c*coordinate F L d n lam h (matrix L (inverseFrobenius F L) d n lam))
    (hd : GeneralLinearGroup.det g=1) :
    g∈image F L d n lam (ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam a hgraph) h := by
  apply ProjectiveSpecialImageR7.full_special_map _ (Fin n) L
    (ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam a hgraph)
    (matrix L (inverseFrobenius F L) d n lam) (coordinate F L d n lam h)
    (SourceConjugateNormDefectR7.Unitary.coordinate_scalar F L d n lam h)
    (SourceConjugateNormDefectR7.Unitary.coordinate_det F L d n lam h)
    (ScalarLabelAllGraphWeightsR6.fullCentralizer_le L (inverseFrobenius F L) d n lam a hgraph)
  · exact ProjectiveCorrectedWordSpecialR7.mem_of_scalar (Fin n) L _ g c hg
  · exact hd
end Unitary
end Feit.SourceConjugateAllPairImageR7
