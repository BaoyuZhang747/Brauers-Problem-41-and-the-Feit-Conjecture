import Feit.MatrixComponentGeneratorPowerR23

/-! Apply the whole-block power calculation to the literal rational primitive
range, deriving its support. The chosen index, coordinate, B, R and t are fixed
throughout. No existential selection or original period is introduced. -/
noncomputable section
open scoped TensorProduct
namespace Feit.RationalConstituentGeneratorPowerR23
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

theorem rationalImage_supported :
    component n rho (matrixDecomposition n eA rho alpha) i 1 *
      rationalImage n eA rho alpha i j = rationalImage n eA rho alpha i j := by
  exact (SourceHeckeNestedRangeR15.image_support n eA rho alpha
    (rationalIdempotent n eA i j)
    (RationalStandardPrimitiveR18.rational_primitive n eA i j) i
    (RationalStandardPrimitiveR18.rational_factor_ne_zero n eA i j)).1

variable (D : (Module.End K V)ˣ) (B : (Matrix (n i) (n i) K)ˣ)
  (hinner : ∀ N : Matrix (n i) (n i) K,
    D.val * (component n rho (matrixDecomposition n eA rho alpha) i N).toLinearMap * D.inv =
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
  exact MatrixComponentGeneratorPowerR23.generator_pow_apply_of_four_dvd
    n rho (matrixDecomposition n eA rho alpha) i D B hinner
    (rationalImage n eA rho alpha i j) (rationalImage_supported n eA rho alpha i j)
    tau t R g hgen hBfour m hm x

end Feit.RationalConstituentGeneratorPowerR23
