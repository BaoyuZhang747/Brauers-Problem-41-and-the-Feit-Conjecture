import Feit.E8CubicOriginalLatticeSplitR51
import Mathlib.LinearAlgebra.BilinearForm.Basic

/-! Orthogonality of the two literal integral kernels in the manuscript.
The invariant integral pairing and the exact Phi6/Phi14 relations suffice;
no diagonalization, selected eigenvectors or desired orthogonal split is
an input. Ranks and positive unimodularity remain separate applications. -/
noncomputable section
set_option Elab.async false
namespace Feit.E8CubicOriginalLatticeOrthogonalityR51
open Polynomial E8CubicOriginalLatticeObstructionR51

theorem original_kernel_orthogonality
    {V : Type*} [AddCommGroup V] [Module ℤ V]
    (w : Module.End ℤ V) (B : LinearMap.BilinForm ℤ V)
    (hB : ∀ x y, B (w x) (w y) = B x y)
    (x y : V) (hx : aeval w (cyclotomic 6 ℤ) x = 0)
    (hy : aeval w (cyclotomic 14 ℤ) y = 0) : B x y = 0 := by
  have hx' : w (w x) - w x + x = 0 := by
    simpa only [cyclotomic_six, map_add, map_sub, map_mul, map_pow, aeval_X, map_one,
      LinearMap.add_apply, LinearMap.sub_apply, Module.End.one_apply,
      pow_two, Module.End.mul_apply] using hx
  have hy' : (w ^ 6) y - (w ^ 5) y + (w ^ 4) y - (w ^ 3) y +
      (w ^ 2) y - w y + y = 0 := by
    simpa only [original_cyclotomic_fourteen, map_add, map_sub, map_pow,
      aeval_X, map_one, LinearMap.add_apply, LinearMap.sub_apply,
      Module.End.one_apply] using hy
  have hrec (n : ℕ) :
      B x ((w ^ n) y) - B x ((w ^ (n + 1)) y) + B x ((w ^ (n + 2)) y) = 0 := by
    have he := congrArg (fun v => B v (w (w ((w ^ n) y)))) hx'
    simp only [LinearMap.BilinForm.add_left, LinearMap.BilinForm.sub_left,
      LinearMap.BilinForm.zero_left, hB] at he
    simpa only [pow_succ', Module.End.mul_apply] using he
  have h0 := hrec 0
  have h1 := hrec 1
  have h2 := hrec 2
  have h3 := hrec 3
  have h4 := hrec 4
  have hp := congrArg (B x) hy'
  simp only [map_add, map_sub, map_zero] at hp
  norm_num only [pow_zero, pow_one, Module.End.one_apply] at h0 h1 h2 h3 h4
  omega

end Feit.E8CubicOriginalLatticeOrthogonalityR51
