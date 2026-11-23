import Feit.SourceHeckeSelectedCopiesR15

/-! Specialize the existing selected-component constructor to a tensor of
abstract rational algebras. This checks the native tensor semiring and its
ring projection before any concrete quotient factors are substituted. -/

noncomputable section
open scoped TensorProduct
namespace Feit.TensorSelectedCopiesConstructorR20

open StandardMatrixProductCornerR2 PrimitiveIdempotentR2
open SourceHeckeCornerR2 RationalHeckeCornerR2 MatrixComponentRangeR14
open CyclicAutomorphismAmbient

variable {K A₁ A₂ G V ι : Type*} [Field K] [CharZero K]
  [Ring A₁] [Algebra ℚ A₁] [Ring A₂] [Algebra ℚ A₂]
  [Group G] [Finite G] [AddCommGroup V] [Module K V]
  [Fintype ι] [DecidableEq ι] (n : ι → Type*)
  [∀ j, Fintype (n j)] [∀ j, DecidableEq (n j)]
  (eA : A₁ ⊗[ℚ] A₂ ≃ₐ[ℚ] MatrixProduct (K := ℚ) n)
  (ρ : Representation K G V)
  (α : K ⊗[ℚ] (A₁ ⊗[ℚ] A₂) ≃ₐ[K] Representation.IntertwiningMap ρ ρ)
  (i : ι) (D : (Module.End K V)ˣ) (B : (Matrix (n i) (n i) K)ˣ)
  (hinner : ∀ M : Matrix (n i) (n i) K,
    (D : Module.End K V) *
      (component n ρ (matrixDecomposition n eA ρ α) i M).toLinearMap * ↑D⁻¹ =
      (component n ρ (matrixDecomposition n eA ρ α) i
        ((B : Matrix (n i) (n i) K) * M * (↑B⁻¹ : Matrix (n i) (n i) K))).toLinearMap)
  (ψ : MulAut G)
  (hD : ∀ g, (D : Module.End K V) * ρ g * ↑D⁻¹ = ρ (ψ g))
  (hDp : D ^ orderOf ψ = 1) (hBp : B ^ orderOf ψ = 1)
  (e : A₁ ⊗[ℚ] A₂) (he : IsPrimitive e) (hi : eA e i ≠ 0)

/-- The same extension, with its tensor-factor conversion checked generically. -/
def extension : Representation K (Ambient ψ)
    (LinearMap.range (Representation.IntertwiningMap.toLinearMap (image ρ α e))) :=
  SourceHeckeSelectedCopiesR15.extension n eA ρ α i D B hinner ψ hD hDp hBp e he hi

end Feit.TensorSelectedCopiesConstructorR20
