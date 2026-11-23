import Feit.E8CubicOriginalLatticeObstructionR51
import Mathlib.LinearAlgebra.Projection

/-! The same integral polynomial projection gives a literal complementary
pair of kernels. Positivity is retained in the determinant contradiction:
even unimodular indefinite lattices of rank two do exist. -/
noncomputable section
set_option Elab.async false
namespace Feit.E8CubicOriginalLatticeSplitR51
open Polynomial E8CubicOriginalLatticeObstructionR51

theorem original_integral_kernel_complement
    {V : Type*} [AddCommGroup V] [Module ℤ V] (w : Module.End ℤ V)
    (hzero : aeval w (cyclotomic 14 ℤ * cyclotomic 6 ℤ) = 0) :
    IsCompl (LinearMap.ker (aeval w (cyclotomic 6 ℤ)))
      (LinearMap.ker (aeval w (cyclotomic 14 ℤ))) := by
  constructor
  · apply Submodule.disjoint_def.mpr
    intro v hv6 hv14
    have he := original_projection_on_kernel w v (LinearMap.mem_ker.mp hv6)
    exact he.symm.trans (LinearMap.mem_ker.mp hv14)
  · rw [codisjoint_iff, eq_top_iff]
    intro v _
    obtain ⟨hv6, hv14, he⟩ := original_integral_decomposition w hzero v
    exact Submodule.mem_sup.mpr
      ⟨aeval w (cyclotomic 14 ℤ) v, hv6,
        v - aeval w (cyclotomic 14 ℤ) v, hv14, he.symm⟩

theorem original_positive_even_unimodular_block_impossible
    (a b c : ℤ) (D : Matrix (Fin 6) (Fin 6) ℤ)
    (hpositive : 0 < Matrix.det (!![2 * a, b; b, 2 * c] : Matrix (Fin 2) (Fin 2) ℤ))
    (hunimodular : Matrix.det
      (Matrix.fromBlocks (!![2 * a, b; b, 2 * c] : Matrix (Fin 2) (Fin 2) ℤ)
        (0 : Matrix (Fin 2) (Fin 6) ℤ) (0 : Matrix (Fin 6) (Fin 2) ℤ) D) = 1) :
    False := by
  rw [Matrix.det_fromBlocks_zero₂₁, Int.mul_eq_one_iff_eq_one_or_neg_one] at hunimodular
  rcases hunimodular with h | h
  · exact original_even_gram_det_ne_one a b c h.1
  · omega

end Feit.E8CubicOriginalLatticeSplitR51
