import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.BigOperators.Ring.List

/-! An ordered annihilating product forces an actual scalar matrix image
to equal one of its listed roots. Zero-product cancellation is used only
in the coefficient field, after injectivity of the nonempty scalar matrix map. -/
noncomputable section
namespace Feit.ScalarMatrixOrderedRootsR14

theorem mem_roots_of_ordered_product_eq_zero
    {K A I : Type*} [Field K] [Ring A] [Algebra K A]
    [Fintype I] [DecidableEq I] [Nonempty I]
    (rho : A →ₐ[K] Matrix I I K) (x : A) (c : K)
    (hx : rho x = Matrix.scalar I c) (roots : List K)
    (hzero : (roots.map (fun a => x - algebraMap K A a)).prod = 0) :
    c ∈ roots := by
  have hfactor (a : K) :
      rho (x - algebraMap K A a) = Matrix.scalar I (c - a) := by
    rw [map_sub, hx, AlgHom.commutes]
    exact (map_sub (Matrix.scalar I) c a).symm
  have hm := congrArg rho hzero
  rw [map_list_prod, map_zero] at hm
  have heq : (roots.map (fun a => x - algebraMap K A a)).map rho =
      (roots.map (fun a => c - a)).map (Matrix.scalar I) := by
    simp only [List.map_map, Function.comp_def, hfactor]
  have hs : Matrix.scalar I (roots.map (fun a => c - a)).prod =
      Matrix.scalar I 0 := by
    rw [map_list_prod, map_zero]
    exact (congrArg List.prod heq).symm.trans hm
  have hz : (roots.map (fun a => c - a)).prod = 0 := Matrix.scalar_inj.mp hs
  obtain ⟨a, ha, hca⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp hz)
  rw [sub_eq_zero.mp hca]
  exact ha

end Feit.ScalarMatrixOrderedRootsR14
