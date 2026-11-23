import Feit.ScalarLabelOrbitSemilinearR6
import Feit.LinearCoefficientAutomorphismsR3

/-! Literal inverse-field action on the original scalar labels. Actual
multiplicity invariance constructs the corrected index permutation. The
resulting inverse-transpose coefficient action takes the original source
matrix to z^-1 times itself and preserves its full-orbit GL/SL centralizers
over every commutative coefficient ring. No separate graph fixedness or
source-matrix comparison is assumed. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.ScalarLabelInverseFieldR6
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open ProjectiveDiagonalCentralizerR6 ScalarLabelOrbitWeightsR6
open ScalarLabelAffineOrbitActionR6

variable (L : Type*) [Field L]

def inverseUnitAction (tau : L ≃+* L) : MulAut Lˣ where
  toFun x := (Units.mapEquiv tau.toMulEquiv x)⁻¹
  invFun x := (Units.mapEquiv tau.toMulEquiv).symm (x⁻¹)
  left_inv x := by
    change (Units.mapEquiv tau.toMulEquiv).symm
      (((Units.mapEquiv tau.toMulEquiv) x)⁻¹)⁻¹=x
    rw [inv_inv]
    exact (Units.mapEquiv tau.toMulEquiv).symm_apply_apply x
  right_inv x := by
    change ((Units.mapEquiv tau.toMulEquiv)
      ((Units.mapEquiv tau.toMulEquiv).symm (x⁻¹)))⁻¹=x
    rw [MulEquiv.apply_symm_apply,inv_inv]
  map_mul' x y := by simp only [map_mul,_root_.mul_inv_rev]; exact mul_comm _ _

@[simp] theorem inverseUnitAction_apply (tau : L ≃+* L) (x : Lˣ) :
    inverseUnitAction L tau x=(Units.mapEquiv tau.toMulEquiv x)⁻¹ := rfl

variable (phi : MulAut Lˣ) (d n : ℕ) [Finite (fixedTorus phi d)]
local instance torusFintype : Fintype (fixedTorus phi d) := Fintype.ofFinite _
variable (lam : ScalarLabels L phi d n) (tau : L ≃+* L) (z : Lˣ)
  (hinv : ∀x,weight L phi d n lam (z*inverseUnitAction L tau x)=weight L phi d n lam x)
include hinv

def inverseIndex : Equiv.Perm (Index L phi d n lam) :=
  indexAction L phi d n lam (inverseUnitAction L tau) z hinv

theorem inverseIndex_eigenvalue (i : Index L phi d n lam) :
    eigenvalue L phi d n lam (inverseIndex L phi d n lam tau z hinv i)=
      z*inverseUnitAction L tau (eigenvalue L phi d n lam i) := rfl

theorem inverseIndex_symm_eigenvalue (i : Index L phi d n lam) :
    inverseUnitAction L tau
      (eigenvalue L phi d n lam ((inverseIndex L phi d n lam tau z hinv).symm i))=
        z⁻¹*eigenvalue L phi d n lam i := by
  have he := inverseIndex_eigenvalue L phi d n lam tau z hinv
    ((inverseIndex L phi d n lam tau z hinv).symm i)
  rw [Equiv.apply_symm_apply] at he
  have hh := congrArg (fun x : Lˣ => z⁻¹*x) he
  simpa only [inv_mul_cancel_left] using hh.symm

def corrected : MulAut (GeneralLinearGroup (Index L phi d n lam) L) :=
  (MatrixGraphFrobeniusR3.coefficients tau).trans
    (GeneralLinearCorrectedGraphR6.corrected _ L (inverseIndex L phi d n lam tau z hinv))

theorem corrected_entry (g : GeneralLinearGroup (Index L phi d n lam) L)
    (i j : Index L phi d n lam) :
    (corrected L phi d n lam tau z hinv g).val i j=
      tau (g.inv ((inverseIndex L phi d n lam tau z hinv).symm j)
        ((inverseIndex L phi d n lam tau z hinv).symm i)) := rfl

theorem corrected_source_matrix :
    corrected L phi d n lam tau z hinv (ScalarLabelProjectiveCentralizerR6.matrix L phi d n lam)=
      GeneralLinearGroup.scalar (Index L phi d n lam) z⁻¹*
        ScalarLabelProjectiveCentralizerR6.matrix L phi d n lam := by
  apply Units.ext
  ext i j
  rw [corrected_entry]
  change tau ((Matrix.diagonal (fun k => (((eigenvalue L phi d n lam k)⁻¹:Lˣ):L)))
    ((inverseIndex L phi d n lam tau z hinv).symm j)
    ((inverseIndex L phi d n lam tau z hinv).symm i))=_
  simp only [Units.val_mul,GeneralLinearGroup.coe_scalar,Matrix.scalar_apply,
    ScalarLabelProjectiveCentralizerR6.matrix,diagonalUnit,Matrix.diagonal_mul_diagonal]
  by_cases hij:i=j
  · subst j
    simp only [Matrix.diagonal_apply_eq]
    exact congrArg Units.val (inverseIndex_symm_eigenvalue L phi d n lam tau z hinv i)
  · have hpre : (inverseIndex L phi d n lam tau z hinv).symm j≠
        (inverseIndex L phi d n lam tau z hinv).symm i :=
      fun h => hij ((inverseIndex L phi d n lam tau z hinv).symm.injective h).symm
    simp only [Matrix.diagonal_apply_ne _ hpre,Matrix.diagonal_apply_ne _ hij,map_zero]

theorem corrected_projective_source :
    ProjGenLinGroup.mk (corrected L phi d n lam tau z hinv
      (ScalarLabelProjectiveCentralizerR6.matrix L phi d n lam))=
        ProjGenLinGroup.mk (ScalarLabelProjectiveCentralizerR6.matrix L phi d n lam) := by
  rw [corrected_source_matrix,map_mul,ProjGenLinGroup.mk_scalar,one_mul]

def correctedSL : MulAut (SpecialLinearGroup (Index L phi d n lam) L) :=
  (LinearCoefficientAutomorphismsR3.specialLinear tau).trans
    (SpecialLinearCorrectedGraphR6.corrected _ L (inverseIndex L phi d n lam tau z hinv))

theorem correctedSL_toGL (g : SpecialLinearGroup (Index L phi d n lam) L) :
    SpecialLinearGroup.toGL (correctedSL L phi d n lam tau z hinv g)=
      corrected L phi d n lam tau z hinv (SpecialLinearGroup.toGL g) := by
  change SpecialLinearGroup.toGL (SpecialLinearCorrectedGraphR6.corrected _ L
    (inverseIndex L phi d n lam tau z hinv)
    (LinearCoefficientAutomorphismsR3.specialLinear tau g))=_
  rw [SpecialLinearCorrectedGraphR6.corrected_toGL]
  have hs : SpecialLinearGroup.toGL (LinearCoefficientAutomorphismsR3.specialLinear tau g)=
      MatrixGraphFrobeniusR3.coefficients tau (SpecialLinearGroup.toGL g) := Units.ext rfl
  exact congrArg (GeneralLinearCorrectedGraphR6.corrected _ L
    (inverseIndex L phi d n lam tau z hinv)) hs

variable (A : Type*) [CommRing A] (f : A ≃+* A)

theorem preserves_centralizer (g : GeneralLinearGroup (Index L phi d n lam) A) :
    GeneralLinearCorrectedGraphR6.corrected (Index L phi d n lam) A
      (inverseIndex L phi d n lam tau z hinv) (GeneralLinearGroup.map f.toRingHom g) ∈
        GeneralLinearWeightCentralizerR6.centralizer (Index L phi d n lam)
          (sourceWeights L phi d n lam) A ↔
      g∈GeneralLinearWeightCentralizerR6.centralizer (Index L phi d n lam)
        (sourceWeights L phi d n lam) A :=
  ScalarLabelOrbitSemilinearR6.graph_coefficients_GL L phi d n lam
    (inverseUnitAction L tau) z hinv A f g

theorem preserves_SLcentralizer (g : SpecialLinearGroup (Index L phi d n lam) A) :
    SpecialLinearCorrectedGraphR6.corrected (Index L phi d n lam) A
      (inverseIndex L phi d n lam tau z hinv) (SpecialLinearGroup.map f.toRingHom g) ∈
        SpecialLinearWeightBlocksR6.specialCentralizer (Index L phi d n lam)
          (sourceWeights L phi d n lam) A ↔
      g∈SpecialLinearWeightBlocksR6.specialCentralizer (Index L phi d n lam)
        (sourceWeights L phi d n lam) A :=
  ScalarLabelOrbitSemilinearR6.graph_coefficients_SL L phi d n lam
    (inverseUnitAction L tau) z hinv A f g

end Feit.ScalarLabelInverseFieldR6
