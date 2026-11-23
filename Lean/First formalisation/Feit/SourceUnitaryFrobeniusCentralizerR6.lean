import Feit.ScalarLabelAffineOrbitActionR6
import Feit.FiniteUnitaryEigenKernelProfilesR3
import Feit.WeightCentralizerGraphSemilinearR6
import Feit.LinearCoefficientAutomorphismsR3

/-! Actual inverse-q Frobenius on the SAME original scalar-label matrix.
The original Frobenius orbit permutation of multiplicity indices is
constructed from label invariance. Its literal coefficient/graph/reindex
action fixes the matrix and preserves the actual all-pair GL and SL
Laurent centralizers. An exact permutation-form equation is derived.

The permutation form is not asserted to be Hermitian over the quadratic
finite field. Identifying this fixed group with standard GU, or descending
the selected algebraic Levi, requires further actual coordinates. No Lang,
rational-descent, character-covariance or geometric identification input
is assumed in this module. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUnitaryFrobeniusCentralizerR6
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteFieldFixedMatricesR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open ScalarLabelAffineOrbitActionR6 ScalarLabelAllGraphWeightsR6
open MatrixPermutationConjugationR3

variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) :=
  Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n)

theorem frobenius_weight (x : Lˣ) :
    weight L (inverseFrobenius F L) d n lam (1 * inverseFrobenius F L x) =
      weight L (inverseFrobenius F L) d n lam x := by
  simpa only [one_mul] using weight_frobenius L (inverseFrobenius F L) d n lam x

def frobeniusIndex : Equiv.Perm (Index L (inverseFrobenius F L) d n lam) :=
  indexAction L (inverseFrobenius F L) d n lam (inverseFrobenius F L) 1
    (frobenius_weight F L d n lam)

theorem frobeniusIndex_eigenvalue (i : Index L (inverseFrobenius F L) d n lam) :
    eigenvalue L (inverseFrobenius F L) d n lam (frobeniusIndex F L d n lam i) =
      inverseFrobenius F L (eigenvalue L (inverseFrobenius F L) d n lam i) := by
  simpa only [frobeniusIndex, WeightedAffineGraphActionsR6.affine_apply, one_mul] using
    indexAction_eigenvalue L (inverseFrobenius F L) d n lam (inverseFrobenius F L) 1
      (frobenius_weight F L d n lam) i

theorem frobeniusIndex_symm_scalar (i : Index L (inverseFrobenius F L) d n lam) :
    qFrobeniusEquiv F L
      ((eigenvalue L (inverseFrobenius F L) d n lam
        ((frobeniusIndex F L d n lam).symm i) : L)⁻¹) =
      (eigenvalue L (inverseFrobenius F L) d n lam i : L) := by
  have he := frobeniusIndex_eigenvalue F L d n lam ((frobeniusIndex F L d n lam).symm i)
  rw [Equiv.apply_symm_apply] at he
  have hv := congrArg Units.val he.symm
  simpa only [inverseFrobenius, MatrixUnitaryEigenKernelFrobeniusR3.scalarTwist_val,
    map_inv₀] using hv

def corrected : MulAut (GeneralLinearGroup (Index L (inverseFrobenius F L) d n lam) L) :=
  (MatrixGraphFrobeniusR3.coefficients (qFrobeniusEquiv F L)).trans
    (GeneralLinearCorrectedGraphR6.corrected _ L (frobeniusIndex F L d n lam))

theorem corrected_entry
    (g : GeneralLinearGroup (Index L (inverseFrobenius F L) d n lam) L)
    (i j : Index L (inverseFrobenius F L) d n lam) :
    (corrected F L d n lam g).val i j = qFrobeniusEquiv F L
      (g.inv ((frobeniusIndex F L d n lam).symm j) ((frobeniusIndex F L d n lam).symm i)) := rfl

theorem corrected_source_matrix :
    corrected F L d n lam (ScalarLabelProjectiveCentralizerR6.matrix L (inverseFrobenius F L) d n lam) =
      ScalarLabelProjectiveCentralizerR6.matrix L (inverseFrobenius F L) d n lam := by
  apply Units.ext
  ext i j
  rw [corrected_entry]
  change qFrobeniusEquiv F L
    ((Matrix.diagonal (fun k => (((eigenvalue L (inverseFrobenius F L) d n lam k)⁻¹ : Lˣ) : L)))
      ((frobeniusIndex F L d n lam).symm j) ((frobeniusIndex F L d n lam).symm i)) =
    (Matrix.diagonal (fun k => (eigenvalue L (inverseFrobenius F L) d n lam k : L))) i j
  by_cases hij : i = j
  · subst j
    simp only [Matrix.diagonal_apply_eq, Units.val_inv_eq_inv_val]
    exact frobeniusIndex_symm_scalar F L d n lam i
  · have hpre : (frobeniusIndex F L d n lam).symm j ≠
        (frobeniusIndex F L d n lam).symm i :=
      fun h => hij ((frobeniusIndex F L d n lam).symm.injective h).symm
    simp only [Matrix.diagonal_apply_ne _ hpre, Matrix.diagonal_apply_ne _ hij, map_zero]

def permutationForm : GeneralLinearGroup (Index L (inverseFrobenius F L) d n lam) L :=
  (permutationUnit L (frobeniusIndex F L d n lam))⁻¹

theorem corrected_eq_twisted
    (g : GeneralLinearGroup (Index L (inverseFrobenius F L) d n lam) L) :
    corrected F L d n lam g =
      MatrixGraphFrobeniusR3.twisted (qFrobeniusEquiv F L) (permutationForm F L d n lam) g := by
  change GeneralLinearCorrectedGraphR6.corrected _ L (frobeniusIndex F L d n lam)
    (MatrixGraphFrobeniusR3.coefficients (qFrobeniusEquiv F L) g) = _
  rw [GeneralLinearCorrectedGraphR6.corrected_conjugation, MatrixGraphFrobeniusR3.twisted_apply]
  simp only [permutationForm, inv_inv, GeneralLinearCorrectedGraphR6.inverseTranspose_field]

theorem corrected_fixed_iff_gram
    (g : GeneralLinearGroup (Index L (inverseFrobenius F L) d n lam) L) :
    corrected F L d n lam g = g ↔
      (g.val.map (qFrobeniusEquiv F L)).transpose * (permutationForm F L d n lam).val *
        g.val = (permutationForm F L d n lam).val := by
  rw [corrected_eq_twisted]
  exact MatrixGraphFrobeniusR3.twisted_fixed_iff_gram _ _ g

def correctedSL : MulAut (SpecialLinearGroup (Index L (inverseFrobenius F L) d n lam) L) :=
  (LinearCoefficientAutomorphismsR3.specialLinear (qFrobeniusEquiv F L)).trans
    (SpecialLinearCorrectedGraphR6.corrected _ L (frobeniusIndex F L d n lam))

theorem correctedSL_toGL
    (g : SpecialLinearGroup (Index L (inverseFrobenius F L) d n lam) L) :
    SpecialLinearGroup.toGL (correctedSL F L d n lam g) =
      corrected F L d n lam (SpecialLinearGroup.toGL g) := by
  change SpecialLinearGroup.toGL (SpecialLinearCorrectedGraphR6.corrected _ L
    (frobeniusIndex F L d n lam) (LinearCoefficientAutomorphismsR3.specialLinear
      (qFrobeniusEquiv F L) g)) = _
  rw [SpecialLinearCorrectedGraphR6.corrected_toGL]
  change GeneralLinearCorrectedGraphR6.corrected _ L (frobeniusIndex F L d n lam)
    (SpecialLinearGroup.toGL (LinearCoefficientAutomorphismsR3.specialLinear
      (qFrobeniusEquiv F L) g)) =
    GeneralLinearCorrectedGraphR6.corrected _ L (frobeniusIndex F L d n lam)
      (MatrixGraphFrobeniusR3.coefficients (qFrobeniusEquiv F L) (SpecialLinearGroup.toGL g))
  apply congrArg (GeneralLinearCorrectedGraphR6.corrected _ L (frobeniusIndex F L d n lam))
  apply Units.ext
  rfl

variable (z : Lˣ)
  (hgraph : ∀ x, weight L (inverseFrobenius F L) d n lam (z * x⁻¹) =
    weight L (inverseFrobenius F L) d n lam x)

theorem weight_fibers (i j : Index L (inverseFrobenius F L) d n lam) :
    sourceWeights L (inverseFrobenius F L) d n lam z hgraph (frobeniusIndex F L d n lam i) =
      sourceWeights L (inverseFrobenius F L) d n lam z hgraph (frobeniusIndex F L d n lam j) ↔
    sourceWeights L (inverseFrobenius F L) d n lam z hgraph i =
      sourceWeights L (inverseFrobenius F L) d n lam z hgraph j :=
  ScalarLabelAffineOrbitActionR6.weight_fibers L (inverseFrobenius F L) d n lam
    (inverseFrobenius F L) 1 (frobenius_weight F L d n lam) z hgraph i j

theorem preserves_centralizer
    (g : GeneralLinearGroup (Index L (inverseFrobenius F L) d n lam) L) :
    corrected F L d n lam g ∈ GeneralLinearWeightCentralizerR6.centralizer _
      (sourceWeights L (inverseFrobenius F L) d n lam z hgraph) L ↔
    g ∈ GeneralLinearWeightCentralizerR6.centralizer _
      (sourceWeights L (inverseFrobenius F L) d n lam z hgraph) L :=
  WeightCentralizerGraphSemilinearR6.graph_semilinear_mem _ _ L
    (frobeniusIndex F L d n lam) (weight_fibers F L d n lam z hgraph)
    (qFrobeniusEquiv F L) g

theorem preserves_specialCentralizer
    (g : SpecialLinearGroup (Index L (inverseFrobenius F L) d n lam) L) :
    correctedSL F L d n lam g ∈ SpecialLinearWeightBlocksR6.specialCentralizer _
      (sourceWeights L (inverseFrobenius F L) d n lam z hgraph) L ↔
    g ∈ SpecialLinearWeightBlocksR6.specialCentralizer _
      (sourceWeights L (inverseFrobenius F L) d n lam z hgraph) L :=
  WeightCentralizerGraphSemilinearR6.special_graph_semilinear_mem _ _ L
    (frobeniusIndex F L d n lam) (weight_fibers F L d n lam z hgraph)
    (qFrobeniusEquiv F L) g

end Feit.SourceUnitaryFrobeniusCentralizerR6
