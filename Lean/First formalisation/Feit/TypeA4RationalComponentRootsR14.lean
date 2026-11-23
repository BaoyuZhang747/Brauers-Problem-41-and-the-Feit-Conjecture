import Feit.TypeA4ComponentSquareR13
import Feit.TypeA4UniversalAnnihilatorR14
import Feit.ScalarMatrixOrderedRootsR14

/-! The actual universal annihilator restricts each rational full-matrix
component of the type-A4 longest-word square to the same finite power list.
At a nonzero square parameter this gives a nonzero rational square scalar,
with no supplied root-existence or component annihilator premise. -/
noncomputable section
namespace Feit.TypeA4RationalComponentRootsR14
open CoxeterHeckePresentationR2 HeckeCoxeterBasisInputR2 HeckeAbsoluteSimpleInputR2
open TypeA4LongestWordR13

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

theorem exists_power_scalar (hBasis : TypeABasisInput.{0})
    (hAbsolute : TypeAAbsoluteSimpleInput.{0,0}) (q : ℚ) (hq : q ≠ 0)
    (rho : TypeA ℚ 5 q →ₐ[ℚ] Matrix I I ℚ) (hrho : Function.Surjective rho) :
    ∃ m ≤ 20, rho (delta q) ^ 2 = q ^ m • (1 : Matrix I I ℚ) := by
  obtain ⟨c, hc⟩ := TypeA4ComponentSquareR13.exists_square_scalar q rho hrho
  have hx : rho (delta q ^ 2) = Matrix.scalar I c :=
    (map_pow rho (delta q) 2).trans hc.symm
  have hz : (((List.range 21).map (fun m => q ^ m)).map
      (fun a => delta q ^ 2 - algebraMap ℚ (TypeA ℚ 5 q) a)).prod = 0 := by
    simpa only [List.map_map, Function.comp_def, TypeA4AnnihilatorR13.annihilator]
      using TypeA4UniversalAnnihilatorR14.rational_eq_zero hBasis hAbsolute q hq
  have hmem := ScalarMatrixOrderedRootsR14.mem_roots_of_ordered_product_eq_zero
    rho (delta q ^ 2) c hx ((List.range 21).map (fun m => q ^ m)) hz
  obtain ⟨m, hm, hmc⟩ := List.mem_map.mp hmem
  refine ⟨m, Nat.le_of_lt_succ (List.mem_range.mp hm), ?_⟩
  calc
    rho (delta q) ^ 2 = Matrix.scalar I c := hc.symm
    _ = Matrix.scalar I (q ^ m) := congrArg (Matrix.scalar I) hmc.symm
    _ = q ^ m • (1 : Matrix I I ℚ) :=
      _root_.Algebra.algebraMap_eq_smul_one (q ^ m)

theorem exists_nonzero_square_scalar (hBasis : TypeABasisInput.{0})
    (hAbsolute : TypeAAbsoluteSimpleInput.{0,0}) (r : ℚ) (hr : r ≠ 0)
    (rho : TypeA ℚ 5 (r ^ 2) →ₐ[ℚ] Matrix I I ℚ)
    (hrho : Function.Surjective rho) :
    ∃ s : ℚ, s ≠ 0 ∧ rho (delta (r ^ 2)) ^ 2 = s ^ 2 • (1 : Matrix I I ℚ) := by
  obtain ⟨m, _, hc⟩ := exists_power_scalar hBasis hAbsolute (r ^ 2)
    (pow_ne_zero 2 hr) rho hrho
  have hp : (r ^ 2) ^ m = (r ^ m) ^ 2 := by
    rw [← pow_mul, Nat.mul_comm 2 m, pow_mul]
  refine ⟨r ^ m, pow_ne_zero m hr, ?_⟩
  exact hc.trans (congrArg (fun a : ℚ => a • (1 : Matrix I I ℚ)) hp)

end Feit.TypeA4RationalComponentRootsR14
