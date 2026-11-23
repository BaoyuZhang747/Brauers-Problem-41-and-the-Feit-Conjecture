import Feit.RationalConstituentGeneratorPowerR23

/-! The literal nested-composition inner-action certificate has the same
power consequence. Convert association on the abstract native carrier before
calling the already-proved rational-range power theorem. No choices change. -/
noncomputable section
open scoped TensorProduct
namespace Feit.RationalConstituentGeneratorPowerCompR23
open StandardMatrixProductCornerR2 RationalMatrixBaseChangeR2
open RationalHeckeCornerR2 MatrixComponentRangeR14

variable {K A G V W ι : Type*} [Field K] [CharZero K]
  [Ring A] [Algebra ℚ A] [Group G]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [Fintype ι] [DecidableEq ι]
  (n : ι → Type*) [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  (eA : A ≃ₐ[ℚ] MatrixProduct (K := ℚ) n)
  (rho : Representation K G V)
  (alpha : K ⊗[ℚ] A ≃ₐ[K] Representation.IntertwiningMap rho rho)
  (i : ι) (j : n i)

variable (D : (Module.End K V)ˣ) (B : (Matrix (n i) (n i) K)ˣ)
  (hinner : ∀ N : Matrix (n i) (n i) K,
    D.val.comp ((component n rho (matrixDecomposition n eA rho alpha) i N).toLinearMap.comp D.inv) =
      (component n rho (matrixDecomposition n eA rho alpha) i (B.val * N * B.inv)).toLinearMap)
  (tau : Representation K G W)
  (t : Representation.Equiv tau (rationalImage n eA rho alpha i j).range.toRepresentation)
  {H : Type*} [Group H] (R : Representation K H W) (g : H)
  (hgen : ∀ x, (t (R g x) : V) =
    D.val (component n rho (matrixDecomposition n eA rho alpha) i B.inv (t x : V)))

include hinner hgen in
theorem generator_pow_apply_of_four_dvd (hBfour : B ^ 4 = 1)
    (m : ℕ) (hm : 4 ∣ m) (x : W) :
    (t (R (g ^ m) x) : V) = (D.val ^ m) (t x : V) := by
  have hi : ∀ N : Matrix (n i) (n i) K,
      D.val * (component n rho (matrixDecomposition n eA rho alpha) i N).toLinearMap * D.inv =
        (component n rho (matrixDecomposition n eA rho alpha) i (B.val * N * B.inv)).toLinearMap := by
    intro N
    simpa only [Module.End.mul_eq_comp, LinearMap.comp_assoc] using hinner N
  exact RationalConstituentGeneratorPowerR23.generator_pow_apply_of_four_dvd
    n eA rho alpha i j D B hi tau t R g hgen hBfour m hm x

end Feit.RationalConstituentGeneratorPowerCompR23
