import Feit.QuadraticUnitarySubalgebraSpecialR7

/-! For the full matrix algebra, the lower conditions impose no restriction.
This identifies the actual ambient tensor GU and SU point groups on every
commutative F-algebra, without a density argument. -/
noncomputable section
open scoped TensorProduct
namespace Feit.QuadraticUnitarySubalgebraTopR7

variable (I F K : Type*) [Fintype I] [DecidableEq I]
  [Field F] [Finite F] [Field K] [Algebra F K]
  (B : Type*) [CommRing B] [Algebra K B]

theorem projection_top (M : Matrix I I B) :
    MatrixSubalgebraProjectionR7.projection K I ⊤ B M=M := by
  obtain ⟨x,rfl⟩ := (MatrixSubalgebraBaseChangeR7.matrixEquiv K B I).surjective M
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero,MatrixSubalgebraProjectionR7.projection_zero]
  | tmul b N =>
    rw [MatrixSubalgebraBaseChangeR7.matrixEquiv_tmul,
      MatrixSubalgebraProjectionR7.projection_tmul]
    have hN : (MatrixSubalgebraProjectionR7.retraction K I ⊤ N).val=N :=
      congrArg Subtype.val (MatrixSubalgebraProjectionR7.retraction_subtype K I ⊤ ⟨N,trivial⟩)
    rw [hN]
  | add x y hx hy =>
    simp only [map_add,MatrixSubalgebraProjectionR7.projection_add,hx,hy]

variable (hquad : Module.finrank F K=2) (A : Type*) [CommRing A] [Algebra F A]

theorem points_top : QuadraticUnitarySubalgebraPointsR7.points I F K hquad ⊤ A=⊤ := by
  apply top_unique
  intro g _
  apply (QuadraticUnitarySubalgebraPointsR7.mem_points_iff_projection I F K hquad ⊤ A g).mpr
  exact ⟨projection_top I K _ _,projection_top I K _ _⟩

theorem special_points_top : QuadraticUnitarySubalgebraSpecialR7.points I F K hquad ⊤ A=⊤ := by
  unfold QuadraticUnitarySubalgebraSpecialR7.points
  rw [points_top,Subgroup.comap_top]

def pointEquiv : QuadraticUnitarySubalgebraPointsR7.points I F K hquad ⊤ A ≃*
    QuadraticSplitUnitaryCoordinatesR7.unitary I F K hquad A :=
  (MulEquiv.subgroupCongr (points_top I F K hquad A)).trans Subgroup.topEquiv

theorem pointEquiv_apply (g : QuadraticUnitarySubalgebraPointsR7.points I F K hquad ⊤ A) :
    pointEquiv I F K hquad A g=g.val := rfl

def specialPointEquiv : QuadraticUnitarySubalgebraSpecialR7.points I F K hquad ⊤ A ≃*
    QuadraticSplitUnitaryCoordinatesR7.special I F K hquad A :=
  (MulEquiv.subgroupCongr (special_points_top I F K hquad A)).trans Subgroup.topEquiv

theorem specialPointEquiv_apply (g : QuadraticUnitarySubalgebraSpecialR7.points I F K hquad ⊤ A) :
    specialPointEquiv I F K hquad A g=g.val := rfl

end Feit.QuadraticUnitarySubalgebraTopR7
