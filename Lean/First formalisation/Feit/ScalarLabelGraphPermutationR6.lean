import Feit.ScalarLabelProjectiveCentralizerR6
import Feit.GeneralLinearCorrectedGraphR6

/-! The graph correction on the original scalar-label matrix index. Equal
actual point multiplicities construct the same-coordinate involution, rather
than assuming a permutation or a matrix covariance conclusion. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.ScalarLabelGraphPermutationR6
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open ScalarLabelPointExtensionR6 ScalarLabelWeightedSupportR6
open ScalarLabelProjectiveCentralizerR6 ProjectiveDiagonalCentralizerR6

variable (L : Type*) [Field L] (phi : MulAut Lˣ) (d n : ℕ)
  [Finite (fixedTorus phi d)]
local instance torusFintype : Fintype (fixedTorus phi d) := Fintype.ofFinite _
variable (lam : ScalarLabels L phi d n) (z : Lˣ)
  (hgraph : ∀x : Lˣ,weight L phi d n lam (z*x⁻¹)=weight L phi d n lam x)
include hgraph

theorem graph_point_mem (i : Index L phi d n lam) :
    z*i.1.val⁻¹∈fixedTorus phi d := by
  by_contra hn
  have hz : weight L phi d n lam (z*i.1.val⁻¹)=0 := by
    unfold weight
    rw [pointLabel_outside L phi d n lam _ hn]
    rfl
  rw [hgraph] at hz
  have hi := i.2.isLt
  omega

def indexMap (i : Index L phi d n lam) : Index L phi d n lam :=
  ⟨⟨z*i.1.val⁻¹,graph_point_mem L phi d n lam z hgraph i⟩,
    ⟨i.2.val,by rw [hgraph]; exact i.2.isLt⟩⟩

theorem indexMap_eigenvalue (i : Index L phi d n lam) :
    eigenvalue L phi d n lam (indexMap L phi d n lam z hgraph i)=
      z*(eigenvalue L phi d n lam i)⁻¹ := rfl

theorem indexMap_coordinate (i : Index L phi d n lam) :
    (indexMap L phi d n lam z hgraph i).2.val=i.2.val := rfl

theorem indexMap_involutive : Function.Involutive (indexMap L phi d n lam z hgraph) := by
  intro i
  have he : (indexMap L phi d n lam z hgraph
      (indexMap L phi d n lam z hgraph i)).1=i.1 := by
    apply Subtype.ext
    change z*(z*i.1.val⁻¹)⁻¹=i.1.val
    simp [mul_comm,mul_left_comm,mul_assoc]
  apply Sigma.ext he
  exact (Fin.heq_ext_iff (congrArg (fun x : fixedTorus phi d =>
    weight L phi d n lam x.val) he)).mpr rfl

def permutation : Equiv.Perm (Index L phi d n lam) where
  toFun := indexMap L phi d n lam z hgraph
  invFun := indexMap L phi d n lam z hgraph
  left_inv := indexMap_involutive L phi d n lam z hgraph
  right_inv := indexMap_involutive L phi d n lam z hgraph

theorem permutation_eigenvalue (i : Index L phi d n lam) :
    eigenvalue L phi d n lam (permutation L phi d n lam z hgraph i)=
      z*(eigenvalue L phi d n lam i)⁻¹ := rfl

theorem permutation_symm_eigenvalue (i : Index L phi d n lam) :
    eigenvalue L phi d n lam ((permutation L phi d n lam z hgraph).symm i)=
      z*(eigenvalue L phi d n lam i)⁻¹ := rfl

theorem corrected_source_matrix :
    GeneralLinearCorrectedGraphR6.corrected (Index L phi d n lam) L
      (permutation L phi d n lam z hgraph) (ScalarLabelProjectiveCentralizerR6.matrix L phi d n lam)=
        GeneralLinearGroup.scalar (Index L phi d n lam) z⁻¹ *
          ScalarLabelProjectiveCentralizerR6.matrix L phi d n lam := by
  apply Units.ext
  ext i j
  rw [GeneralLinearCorrectedGraphR6.corrected_entry]
  change (Matrix.diagonal (fun k => (((eigenvalue L phi d n lam k)⁻¹ : Lˣ):L)))
      ((permutation L phi d n lam z hgraph).symm j)
      ((permutation L phi d n lam z hgraph).symm i)=_
  simp only [Units.val_mul,GeneralLinearGroup.coe_scalar,Matrix.scalar_apply,
    ScalarLabelProjectiveCentralizerR6.matrix,diagonalUnit,Matrix.diagonal_mul_diagonal]
  by_cases hij:i=j
  · subst j
    simp only [Matrix.diagonal_apply_eq,permutation_symm_eigenvalue,_root_.mul_inv_rev,
      inv_inv,Units.val_mul,mul_comm]
  · have hji : (permutation L phi d n lam z hgraph).symm j≠
        (permutation L phi d n lam z hgraph).symm i :=
      fun h => hij ((permutation L phi d n lam z hgraph).symm.injective h).symm
    simp only [Matrix.diagonal_apply_ne _ hji,Matrix.diagonal_apply_ne _ hij]

end Feit.ScalarLabelGraphPermutationR6
