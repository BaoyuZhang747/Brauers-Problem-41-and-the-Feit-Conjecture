import Feit.ScalarLabelAffineOrbitActionR6
import Feit.WeightCentralizerSemilinearR6
import Feit.ScalarLabelAllGraphCocharacterR6
import Feit.LinearCoefficientAutomorphismsR3

/-! Genuine coefficient-field automorphisms with the actual scalar correction
and original multiplicity-index permutation. They fix the source matrix
projectively and preserve the all-pair GL and SL cocharacter centralizers.
Orbit commutation and block preservation are derived, not premises. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.ScalarLabelFieldCentralizerR6
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open ScalarLabelAllGraphWeightsR6 ScalarLabelAffineOrbitActionR6
open ProjectiveDiagonalCentralizerR6

variable (L : Type*) [Field L] (phi : MulAut Lˣ) (d n : ℕ)
  [Finite (fixedTorus phi d)]
local instance torusFintype : Fintype (fixedTorus phi d) := Fintype.ofFinite _
variable (lam : ScalarLabels L phi d n) (tau : L ≃+* L) (c : Lˣ)

abbrev unitAction : MulAut Lˣ := Units.mapEquiv tau.toMulEquiv

variable (hfield : ∀x,weight L phi d n lam (c*unitAction L tau x)=weight L phi d n lam x)
include hfield

def fieldIndex : Equiv.Perm (Index L phi d n lam) :=
  indexAction L phi d n lam (unitAction L tau) c hfield

def corrected : MulAut (GeneralLinearGroup (Index L phi d n lam) L) :=
  (MatrixGraphFrobeniusR3.coefficients tau).trans
    (WeightCentralizerSemilinearR6.reindex _ L (fieldIndex L phi d n lam tau c hfield))

theorem corrected_entry (g : GeneralLinearGroup (Index L phi d n lam) L)
    (i j : Index L phi d n lam) :
    (corrected L phi d n lam tau c hfield g).val i j=
      tau (g.val ((fieldIndex L phi d n lam tau c hfield).symm i)
        ((fieldIndex L phi d n lam tau c hfield).symm j)) := rfl

theorem fieldIndex_symm_eigenvalue (i : Index L phi d n lam) :
    unitAction L tau (eigenvalue L phi d n lam ((fieldIndex L phi d n lam tau c hfield).symm i))=
      c⁻¹*eigenvalue L phi d n lam i := by
  have he := indexAction_eigenvalue L phi d n lam (unitAction L tau) c hfield
    ((fieldIndex L phi d n lam tau c hfield).symm i)
  change eigenvalue L phi d n lam (fieldIndex L phi d n lam tau c hfield
      ((fieldIndex L phi d n lam tau c hfield).symm i))=
    c*unitAction L tau (eigenvalue L phi d n lam ((fieldIndex L phi d n lam tau c hfield).symm i)) at he
  rw [Equiv.apply_symm_apply] at he
  have h := congrArg (fun x : Lˣ => c⁻¹*x) he
  simpa only [inv_mul_cancel_left] using h.symm

theorem corrected_source_matrix :
    corrected L phi d n lam tau c hfield (ScalarLabelProjectiveCentralizerR6.matrix L phi d n lam)=
      GeneralLinearGroup.scalar (Index L phi d n lam) c⁻¹*
        ScalarLabelProjectiveCentralizerR6.matrix L phi d n lam := by
  apply Units.ext
  ext i j
  rw [corrected_entry]
  change tau ((Matrix.diagonal (fun k => ((eigenvalue L phi d n lam k:Lˣ):L)))
    ((fieldIndex L phi d n lam tau c hfield).symm i)
    ((fieldIndex L phi d n lam tau c hfield).symm j))=_
  simp only [Units.val_mul,GeneralLinearGroup.coe_scalar,Matrix.scalar_apply,
    ScalarLabelProjectiveCentralizerR6.matrix,diagonalUnit,Matrix.diagonal_mul_diagonal]
  by_cases hij:i=j
  · subst j
    simp only [Matrix.diagonal_apply_eq]
    exact congrArg Units.val (fieldIndex_symm_eigenvalue L phi d n lam tau c hfield i)
  · have hpre : (fieldIndex L phi d n lam tau c hfield).symm i≠
        (fieldIndex L phi d n lam tau c hfield).symm j :=
      fun h => hij ((fieldIndex L phi d n lam tau c hfield).symm.injective h)
    simp only [Matrix.diagonal_apply_ne _ hpre,Matrix.diagonal_apply_ne _ hij,map_zero]

def correctedSL : MulAut (SpecialLinearGroup (Index L phi d n lam) L) :=
  (LinearCoefficientAutomorphismsR3.specialLinear tau).trans
    (SpecialLinearCorrectedGraphR6.reindex _ L (fieldIndex L phi d n lam tau c hfield))

theorem correctedSL_toGL (g : SpecialLinearGroup (Index L phi d n lam) L) :
    SpecialLinearGroup.toGL (correctedSL L phi d n lam tau c hfield g)=
      corrected L phi d n lam tau c hfield (SpecialLinearGroup.toGL g) := Units.ext rfl

variable (z : Lˣ)
  (hgraph : ∀x,weight L phi d n lam (z*x⁻¹)=weight L phi d n lam x)
include hgraph

theorem preserves_centralizer (g : GeneralLinearGroup (Index L phi d n lam) L) :
    corrected L phi d n lam tau c hfield g∈
      GeneralLinearWeightCentralizerR6.centralizer _ (sourceWeights L phi d n lam z hgraph) L ↔
        g∈GeneralLinearWeightCentralizerR6.centralizer _ (sourceWeights L phi d n lam z hgraph) L :=
  WeightCentralizerSemilinearR6.semilinear_mem _ _ L
    (fieldIndex L phi d n lam tau c hfield)
    (weight_fibers L phi d n lam (unitAction L tau) c hfield z hgraph) tau g

theorem preserves_SLcentralizer (g : SpecialLinearGroup (Index L phi d n lam) L) :
    correctedSL L phi d n lam tau c hfield g∈
      SpecialLinearWeightBlocksR6.specialCentralizer _ (sourceWeights L phi d n lam z hgraph) L ↔
        g∈SpecialLinearWeightBlocksR6.specialCentralizer _ (sourceWeights L phi d n lam z hgraph) L := by
  change SpecialLinearGroup.toGL (correctedSL L phi d n lam tau c hfield g)∈
      GeneralLinearWeightCentralizerR6.centralizer _ (sourceWeights L phi d n lam z hgraph) L ↔
        SpecialLinearGroup.toGL g∈GeneralLinearWeightCentralizerR6.centralizer _ (sourceWeights L phi d n lam z hgraph) L
  rw [correctedSL_toGL]
  exact preserves_centralizer L phi d n lam tau c hfield z hgraph _

end Feit.ScalarLabelFieldCentralizerR6
