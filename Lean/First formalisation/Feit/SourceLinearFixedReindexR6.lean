import Feit.SourceLinearFrobeniusCentralizerR6
import Feit.InnerTwistFixedCoordinatesR6
import Feit.StandardLinearFixedPointsR6

/-! The SAME original multiplicity-index matrices are reindexed into their
proved rank. The corrected q-Frobenius action becomes the literal inner twist
of the standard q-Frobenius action by the reindexed original permutation.
Fixed groups and determinants are transported exactly. No Lang solution or
surjectivity input is used, and no source matrix is replaced. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceLinearFixedReindexR6
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3
open FiniteClassicalLangStatementR6 ScalarLabelProjectiveCentralizerR6
open SourceLinearFrobeniusCentralizerR6 LangFixedTransporterR3
open InnerTwistFixedCoordinatesR6 StandardLinearFixedPointsR6

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) :=
  Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n)

def indexEquiv : Index L (scalarFrobenius F L) d n lam ≃ Fin n :=
  Fintype.equivFinOfCardEq (index_card L (scalarFrobenius F L) d n lam)

def reindexGL : GeneralLinearGroup (Index L (scalarFrobenius F L) d n lam) L ≃*
    GeneralLinearGroup (Fin n) L :=
  Units.mapEquiv (Matrix.reindexRingEquiv L (indexEquiv F L d n lam)).toMulEquiv

theorem reindexGL_entry
    (g : GeneralLinearGroup (Index L (scalarFrobenius F L) d n lam) L)
    (i j : Index L (scalarFrobenius F L) d n lam) :
    (reindexGL F L d n lam g).val (indexEquiv F L d n lam i)
      (indexEquiv F L d n lam j) = g.val i j := by
  change g.val ((indexEquiv F L d n lam).symm (indexEquiv F L d n lam i))
    ((indexEquiv F L d n lam).symm (indexEquiv F L d n lam j)) = g.val i j
  simp only [Equiv.symm_apply_apply]

theorem reindexGL_det
    (g : GeneralLinearGroup (Index L (scalarFrobenius F L) d n lam) L) :
    GeneralLinearGroup.det (reindexGL F L d n lam g) = GeneralLinearGroup.det g := by
  apply Units.ext
  exact Matrix.det_reindex_self (indexEquiv F L d n lam) g.val

theorem reindexGL_coefficients (sigma : L ≃+* L)
    (g : GeneralLinearGroup (Index L (scalarFrobenius F L) d n lam) L) :
    reindexGL F L d n lam (MatrixGraphFrobeniusR3.coefficients sigma g) =
      MatrixGraphFrobeniusR3.coefficients sigma (reindexGL F L d n lam g) := by
  apply Units.ext
  rfl

theorem reindexGL_inverseTranspose
    (g : GeneralLinearGroup (Index L (scalarFrobenius F L) d n lam) L) :
    reindexGL F L d n lam (MatrixGraphFrobeniusR3.inverseTranspose g) =
      MatrixGraphFrobeniusR3.inverseTranspose (reindexGL F L d n lam g) := by
  apply Units.ext
  rfl

def permutation : GeneralLinearGroup (Fin n) L :=
  reindexGL F L d n lam
    (MatrixPermutationConjugationR3.permutationUnit L (frobeniusIndex F L d n lam))

theorem reindexGL_corrected
    (g : GeneralLinearGroup (Index L (scalarFrobenius F L) d n lam) L) :
    reindexGL F L d n lam (corrected F L d n lam g) =
      innerTwist (linearFrobenius F L n) (permutation F L d n lam)
        (reindexGL F L d n lam g) := by
  rw [corrected_conjugation]
  simp only [map_mul, map_inv]
  rw [reindexGL_coefficients, innerTwist_apply]
  rfl

theorem reindexGL_mem_fixed_iff
    (g : GeneralLinearGroup (Index L (scalarFrobenius F L) d n lam) L) :
    reindexGL F L d n lam g ∈ fixedSubgroup
      (innerTwist (linearFrobenius F L n) (permutation F L d n lam)) ↔
        g ∈ fixedSubgroup (corrected F L d n lam) := by
  change innerTwist (linearFrobenius F L n) (permutation F L d n lam)
    (reindexGL F L d n lam g)=reindexGL F L d n lam g ↔ corrected F L d n lam g=g
  rw [← reindexGL_corrected]
  exact (reindexGL F L d n lam).injective.eq_iff

def fixedReindex : fixedSubgroup (corrected F L d n lam) ≃*
    fixedSubgroup (innerTwist (linearFrobenius F L n) (permutation F L d n lam)) where
  toFun g := ⟨reindexGL F L d n lam g.val,
    (reindexGL_mem_fixed_iff F L d n lam g.val).mpr g.property⟩
  invFun g := ⟨(reindexGL F L d n lam).symm g.val, by
    apply (reindexGL_mem_fixed_iff F L d n lam _).mp
    simpa only [MulEquiv.apply_symm_apply] using g.property⟩
  left_inv g := Subtype.ext ((reindexGL F L d n lam).symm_apply_apply g.val)
  right_inv g := Subtype.ext ((reindexGL F L d n lam).apply_symm_apply g.val)
  map_mul' g k := Subtype.ext ((reindexGL F L d n lam).map_mul g.val k.val)

theorem fixedReindex_val (g : fixedSubgroup (corrected F L d n lam)) :
    (fixedReindex F L d n lam g).val = reindexGL F L d n lam g.val := rfl

theorem fixedReindex_det (g : fixedSubgroup (corrected F L d n lam)) :
    GeneralLinearGroup.det (fixedReindex F L d n lam g).val =
      GeneralLinearGroup.det g.val := reindexGL_det F L d n lam g.val

def fixedSourcePoint : fixedSubgroup (corrected F L d n lam) :=
  ⟨matrix L (scalarFrobenius F L) d n lam, corrected_source_matrix F L d n lam⟩

theorem fixedSourcePoint_val : (fixedSourcePoint F L d n lam).val =
    matrix L (scalarFrobenius F L) d n lam := rfl

theorem reindexed_source_fixed :
    innerTwist (linearFrobenius F L n) (permutation F L d n lam)
      (reindexGL F L d n lam (matrix L (scalarFrobenius F L) d n lam)) =
        reindexGL F L d n lam (matrix L (scalarFrobenius F L) d n lam) :=
  (fixedReindex F L d n lam (fixedSourcePoint F L d n lam)).property

end Feit.SourceLinearFixedReindexR6
