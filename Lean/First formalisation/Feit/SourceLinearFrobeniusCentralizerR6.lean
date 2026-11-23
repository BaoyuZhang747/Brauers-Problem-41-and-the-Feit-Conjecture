import Feit.ScalarLabelFieldAllAlgebrasR6
import Feit.FiniteMatrixPrimaryOrbitsR3

/-! The original linear scalar-label Frobenius, corrected by its literal
multiplicity-index permutation, fixes the SAME source matrix. The existing
all-algebra centralizer preservation is specialized without any Lang or
rational-descent premise. The correction is actual permutation conjugation. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceLinearFrobeniusCentralizerR6
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteFieldFixedMatricesR3 FiniteMatrixPrimaryOrbitsR3
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open ScalarLabelAllGraphWeightsR6

variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) :=
  Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n)

theorem frobenius_weight (x : Lˣ) :
    weight L (scalarFrobenius F L) d n lam
      (1 * ScalarLabelFieldCentralizerR6.unitAction L (qFrobeniusEquiv F L) x) =
      weight L (scalarFrobenius F L) d n lam x := by
  simpa only [one_mul, scalarFrobenius, ScalarLabelFieldCentralizerR6.unitAction] using
    weight_frobenius L (scalarFrobenius F L) d n lam x

def frobeniusIndex : Equiv.Perm (Index L (scalarFrobenius F L) d n lam) :=
  ScalarLabelFieldCentralizerR6.fieldIndex L (scalarFrobenius F L) d n lam
    (qFrobeniusEquiv F L) 1 (frobenius_weight F L d n lam)

def corrected : MulAut (GeneralLinearGroup (Index L (scalarFrobenius F L) d n lam) L) :=
  ScalarLabelFieldCentralizerR6.corrected L (scalarFrobenius F L) d n lam
    (qFrobeniusEquiv F L) 1 (frobenius_weight F L d n lam)

theorem corrected_source_matrix :
    corrected F L d n lam (ScalarLabelProjectiveCentralizerR6.matrix L (scalarFrobenius F L) d n lam) =
      ScalarLabelProjectiveCentralizerR6.matrix L (scalarFrobenius F L) d n lam := by
  simpa only [corrected, inv_one, map_one, one_mul] using
    ScalarLabelFieldCentralizerR6.corrected_source_matrix L (scalarFrobenius F L) d n lam
      (qFrobeniusEquiv F L) 1 (frobenius_weight F L d n lam)

theorem corrected_conjugation
    (g : GeneralLinearGroup (Index L (scalarFrobenius F L) d n lam) L) :
    corrected F L d n lam g =
      MatrixPermutationConjugationR3.permutationUnit L (frobeniusIndex F L d n lam) *
        MatrixGraphFrobeniusR3.coefficients (qFrobeniusEquiv F L) g *
        (MatrixPermutationConjugationR3.permutationUnit L (frobeniusIndex F L d n lam))⁻¹ :=
  MatrixPermutationConjugationR3.reindex_units_eq_conjugation L
    (frobeniusIndex F L d n lam) _

def correctedSL : MulAut (SpecialLinearGroup (Index L (scalarFrobenius F L) d n lam) L) :=
  ScalarLabelFieldCentralizerR6.correctedSL L (scalarFrobenius F L) d n lam
    (qFrobeniusEquiv F L) 1 (frobenius_weight F L d n lam)

theorem correctedSL_toGL
    (g : SpecialLinearGroup (Index L (scalarFrobenius F L) d n lam) L) :
    SpecialLinearGroup.toGL (correctedSL F L d n lam g) =
      corrected F L d n lam (SpecialLinearGroup.toGL g) :=
  ScalarLabelFieldCentralizerR6.correctedSL_toGL L (scalarFrobenius F L) d n lam
    (qFrobeniusEquiv F L) 1 (frobenius_weight F L d n lam) g

variable (z : Lˣ)
  (hgraph : ∀ x, weight L (scalarFrobenius F L) d n lam (z*x⁻¹) =
    weight L (scalarFrobenius F L) d n lam x)

theorem preserves_centralizer
    (g : GeneralLinearGroup (Index L (scalarFrobenius F L) d n lam) L) :
    corrected F L d n lam g ∈ GeneralLinearWeightCentralizerR6.centralizer _
      (sourceWeights L (scalarFrobenius F L) d n lam z hgraph) L ↔
    g ∈ GeneralLinearWeightCentralizerR6.centralizer _
      (sourceWeights L (scalarFrobenius F L) d n lam z hgraph) L :=
  ScalarLabelFieldCentralizerR6.preserves_centralizer L (scalarFrobenius F L) d n lam
    (qFrobeniusEquiv F L) 1 (frobenius_weight F L d n lam) z hgraph g

theorem preserves_specialCentralizer
    (g : SpecialLinearGroup (Index L (scalarFrobenius F L) d n lam) L) :
    correctedSL F L d n lam g ∈ SpecialLinearWeightBlocksR6.specialCentralizer _
      (sourceWeights L (scalarFrobenius F L) d n lam z hgraph) L ↔
    g ∈ SpecialLinearWeightBlocksR6.specialCentralizer _
      (sourceWeights L (scalarFrobenius F L) d n lam z hgraph) L :=
  ScalarLabelFieldCentralizerR6.preserves_SLcentralizer L (scalarFrobenius F L) d n lam
    (qFrobeniusEquiv F L) 1 (frobenius_weight F L d n lam) z hgraph g

end Feit.SourceLinearFrobeniusCentralizerR6
