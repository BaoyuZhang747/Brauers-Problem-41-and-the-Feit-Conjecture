import Feit.MatrixReturns
import Mathlib.Algebra.Group.Conj
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-! The literal connected B3 dual involution has +1 multiplicity two and
-1 multiplicity four. Its trace separates it from its central negative
translate in odd characteristic. This supplies the actual conjugacy-class
separation used by the original Jordan restriction consumer. The standard
symplectic embedding and the dual-series convention remain cited data. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3ConnectedOriginalGeometryR50

variable {K H : Type*} [Field K] [Group H]

def parameterMatrix : Matrix (Fin 6) (Fin 6) K :=
  Matrix.diagonal (fun i => if i.val<2 then 1 else -1)

theorem parameter_trace : Matrix.trace (parameterMatrix : Matrix (Fin 6) (Fin 6) K)=-2 := by
  norm_num [parameterMatrix,Matrix.trace,Fin.sum_univ_succ]

theorem parameter_field_fixed (sigma : K →+* K) :
    (parameterMatrix : Matrix (Fin 6) (Fin 6) K).map sigma=parameterMatrix := by
  ext i j
  simp only [parameterMatrix,Matrix.map_apply,Matrix.diagonal_apply]
  split_ifs <;> simp

theorem original_not_conjugate (rho : H →* (Matrix (Fin 6) (Fin 6) K)ˣ)
    (y z : H) (hy : (rho y : Matrix (Fin 6) (Fin 6) K)=parameterMatrix)
    (hz : (rho z : Matrix (Fin 6) (Fin 6) K)= -1) (h2 : (2 : K)≠0) :
    ¬IsConj y (z*y) := by
  intro h
  obtain ⟨g,hg⟩ := isConj_iff.mp h
  have hm := congrArg (fun x : H => (rho x : Matrix (Fin 6) (Fin 6) K)) hg
  simp only [map_mul,map_inv,Units.val_mul] at hm
  have ht := congrArg Matrix.trace hm
  rw [Matrix.trace_units_conj,hy,hz,neg_one_mul,Matrix.trace_neg,parameter_trace] at ht
  have hfour : (2 : K)*(2 : K)=0 := by
    simpa only [two_mul,neg_neg,add_neg_cancel] using
      (congrArg (fun x : K => (2 : K)+x) ht).symm
  exact (mul_ne_zero h2 h2) hfour

theorem original_classes_distinct (rho : H →* (Matrix (Fin 6) (Fin 6) K)ˣ)
    (y z : H) (hy : (rho y : Matrix (Fin 6) (Fin 6) K)=parameterMatrix)
    (hz : (rho z : Matrix (Fin 6) (Fin 6) K)= -1) (h2 : (2 : K)≠0) :
    ConjClasses.mk y≠ConjClasses.mk (z*y) := by
  intro h
  exact original_not_conjugate rho y z hy hz h2
    (ConjClasses.mk_eq_mk_iff_isConj.mp h)

set_option pp.maxSteps 20000 in
#check parameter_trace
set_option pp.maxSteps 20000 in
#check original_classes_distinct
end Feit.B3ConnectedOriginalGeometryR50
