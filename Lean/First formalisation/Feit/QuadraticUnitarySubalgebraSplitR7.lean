import Feit.MatrixAdjointSpanR7
import Feit.QuadraticUnitarySubalgebraPointsR7

/-! For an actual sigma-transpose-stable K-matrix algebra, the SAME-e
quadratic splitting identifies its unitary tensor points with its ordinary
matrix unit points over every commutative L-algebra. Both range conditions
are derived from literal scalar spans and the two coordinate idempotents.
No flatness, reducedness or point-comparison hypothesis is used. -/

noncomputable section
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
namespace Feit.QuadraticUnitarySubalgebraSplitR7
open Matrix QuadraticFiniteFieldTraceOneR2
open QuadraticSplitUnitaryCoordinatesR7 MatrixSpanProductSplitR7

variable (I F K : Type*) [Fintype I] [DecidableEq I]
  [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K=2)
  (L : Type*) [Field L] [Algebra F L] (e : K→ₐ[F]L)
  (A : Type*) [CommRing A] [Algebra L A] [Algebra F A] [IsScalarTower F L A]

attribute [local instance] Algebra.TensorProduct.rightAlgebra

def scalarMap : K→+*A := (algebraMap L A).comp e.toRingHom

theorem first_generator (X : Matrix I I K) :
    (X.map (algebraMap K (K⊗[F]A))).map
      (component (K⊗[F]A) A (QuadraticFiniteFieldTensorBaseChangeR7.equiv F K hquad L e A).toRingEquiv false)=
        X.map (scalarMap F K L e A) := by
  ext i j
  change (QuadraticFiniteFieldTensorBaseChangeR7.equiv F K hquad L e A (X i j ⊗ₜ[F] (1:A))).1=_
  simp [scalarMap]

theorem second_generator (X : Matrix I I K) :
    (X.map (algebraMap K (K⊗[F]A))).map
      (component (K⊗[F]A) A (QuadraticFiniteFieldTensorBaseChangeR7.equiv F K hquad L e A).toRingEquiv true)=
        X.map ((scalarMap F K L e A).comp (sigma F K hquad).toRingHom) := by
  ext i j
  change (QuadraticFiniteFieldTensorBaseChangeR7.equiv F K hquad L e A (X i j ⊗ₜ[F] (1:A))).2=_
  simp [scalarMap]

theorem first_matrix (g : unitary I F K hquad A) :
    g.val.val.map
      (component (K⊗[F]A) A (QuadraticFiniteFieldTensorBaseChangeR7.equiv F K hquad L e A).toRingEquiv false)=
        (equiv I F K hquad L e A g).val := by
  ext i j
  have hh := congrArg Prod.fst (equiv_entry I F K hquad L e A g i j)
  exact hh

theorem second_matrix (g : unitary I F K hquad A) :
    g.val.val.map
      (component (K⊗[F]A) A (QuadraticFiniteFieldTensorBaseChangeR7.equiv F K hquad L e A).toRingEquiv true)=
        (equiv I F K hquad L e A g).inv.transpose := by
  ext i j
  exact congrArg Prod.snd (equiv_entry I F K hquad L e A g i j)

variable (E : Subalgebra K (Matrix I I K))
  (hE : ∀X∈E,(X.map (sigma F K hquad)).transpose∈E)

include hE in
theorem matrix_range_iff (g : unitary I F K hquad A) :
    letI : Algebra K A := Algebra.compHom A e.toRingHom
    g.val.val∈LinearMap.range (MatrixSubalgebraBaseChangeR7.baseChange K (K⊗[F]A) I E).toLinearMap ↔
      equiv I F K hquad L e A g∈MatrixSubalgebraUnitFunctorR7.points K A I E := by
  letI : Algebra K A := Algebra.compHom A e.toRingHom
  rw [MatrixSubalgebraBaseChangeR7.range_eq_span,MatrixSubalgebraUnitFunctorR7.mem_points_iff_span]
  have hh := MatrixSpanProductSplitR7.mem_span_iff I E (K⊗[F]A) A
    (QuadraticFiniteFieldTensorBaseChangeR7.equiv F K hquad L e A).toRingEquiv
    (fun b:E=>b.val.map (algebraMap K (K⊗[F]A))) g.val.val
  simp only [first_generator,second_generator,first_matrix,second_matrix] at hh
  exact hh.trans (and_congr_right (fun _ =>
    MatrixAdjointSpanR7.adjoint_mem_span_iff I A K (sigma F K hquad).toRingEquiv
      (sigma_involutive F K hquad) E hE (scalarMap F K L e A) _))

include hE in
theorem mem_points_iff (g : unitary I F K hquad A) :
    letI : Algebra K A := Algebra.compHom A e.toRingHom
    g∈QuadraticUnitarySubalgebraPointsR7.points I F K hquad E A ↔
      equiv I F K hquad L e A g∈MatrixSubalgebraUnitFunctorR7.points K A I E := by
  letI : Algebra K A := Algebra.compHom A e.toRingHom
  rw [QuadraticUnitarySubalgebraPointsR7.mem_points_iff,
    MatrixSubalgebraUnitFunctorR7.mem_points_iff_range]
  have h0 := matrix_range_iff I F K hquad L e A E hE g
  have h1 := matrix_range_iff I F K hquad L e A E hE g⁻¹
  constructor
  · intro hg
    exact h0.mp hg.1
  · intro hg
    refine ⟨h0.mpr hg,h1.mpr ?_⟩
    rw [map_inv]
    exact (MatrixSubalgebraUnitFunctorR7.points K A I E).inv_mem hg

end Feit.QuadraticUnitarySubalgebraSplitR7
