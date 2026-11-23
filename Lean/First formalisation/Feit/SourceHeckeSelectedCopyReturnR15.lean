import Feit.SourceHeckeSelectedCopiesR15
import Feit.MatrixComponentSemilinearCorrectionR15

/-! The named actual all-copies constructor retains the SAME original scalar
return. The quotient character is supplied by the original eta dictionary;
neither another extension nor another return scalar is chosen here. -/

noncomputable section
namespace Feit.SourceHeckeSelectedCopyReturnR15

open TensorProduct StandardMatrixProductCornerR2 PrimitiveIdempotentR2
open SourceHeckeCornerR2 RationalHeckeCornerR2 MatrixComponentRangeR14
open MatrixComponentPrimitiveCorrectionR15 MatrixComponentSemilinearCorrectionR15
open HeckeBlockRangeCorrectionR14 CyclicAutomorphismAmbient

variable {K A G V ι : Type*} [Field K] [CharZero K]
  [Ring A] [Algebra ℚ A] [Group G] [Finite G] [AddCommGroup V] [Module K V]
  [Fintype ι] [DecidableEq ι] (n : ι → Type*)
  [∀ j, Fintype (n j)] [∀ j, DecidableEq (n j)]
  (eA : A ≃ₐ[ℚ] MatrixProduct (K := ℚ) n)
  (ρ : Representation K G V)
  (α : K ⊗[ℚ] A ≃ₐ[K] Representation.IntertwiningMap ρ ρ) (i : ι)
  (D : (Module.End K V)ˣ) (B : (Matrix (n i) (n i) K)ˣ)
  (hinner : ∀ M : Matrix (n i) (n i) K,
    (D : Module.End K V) *
      (component n ρ (matrixDecomposition n eA ρ α) i M).toLinearMap * ↑D⁻¹ =
      (component n ρ (matrixDecomposition n eA ρ α) i
        ((B : Matrix (n i) (n i) K) * M * (↑B⁻¹ : Matrix (n i) (n i) K))).toLinearMap)
  (ψ : MulAut G)
  (hD : ∀ g, (D : Module.End K V) * ρ g * ↑D⁻¹ = ρ (ψ g))
  (hDp : D ^ orderOf ψ = 1) (hBp : B ^ orderOf ψ = 1)
  (e : A) (he : IsPrimitive e) (hi : eA e i ≠ 0)
  (σ : K ≃+* K)

local instance : RingHomInvPair σ.toRingHom σ.symm.toRingHom :=
  RingHomInvPair.of_ringEquiv σ
local instance : RingHomInvPair σ.symm.toRingHom σ.toRingHom :=
  RingHomInvPair.of_ringEquiv_symm σ

variable (S : V ≃ₛₗ[σ.toRingHom] V) (ν : Ambient ψ ⧸ normal ψ →* Kˣ)
  (hSρ : ∀ g x, S (ρ g x) = ρ g (S x))
  (hSF : ∀ x, S ((image ρ α e).toLinearMap x) = (image ρ α e).toLinearMap (S x))
  (hSE : ∀ x, S (component n ρ (matrixDecomposition n eA ρ α) i 1 x) =
    component n ρ (matrixDecomposition n eA ρ α) i 1 (S x))
  (hSB : ∀ x, S (component n ρ (matrixDecomposition n eA ρ α) i
      (B : Matrix (n i) (n i) K) x) =
    component n ρ (matrixDecomposition n eA ρ α) i (B : Matrix (n i) (n i) K) (S x))
  (hSD : ∀ x, S ((D : Module.End K V) x) =
    (ν (generator ψ) : K) • (D : Module.End K V) (S x))

include hSρ hSE hSB hSD in
/-- The original quotient line is unchanged on the whole named extension. -/
theorem extension_semilinear_return (a : Ambient ψ)
    (x : LinearMap.range (image ρ α e).toLinearMap) :
    let R := SourceHeckeSelectedCopiesR15.extension n eA ρ α i D B hinner ψ hD hDp hBp e he hi
    let T := semilinearRange ρ α.toAlgHom (1 ⊗ₜ[ℚ] e) σ S hSF
    T (R a x) = (ν (QuotientGroup.mk' (normal ψ) a) : K) • R a (T x) := by
  dsimp only
  let Φ := matrixDecomposition n eA ρ α
  have hs := SourceHeckeNestedRangeR15.image_support n eA ρ α e he i hi
  let C := originalCorrection n ρ Φ i D B hinner (image ρ α e) hs.1 hs.2
  let T := semilinearRange ρ α.toAlgHom (1 ⊗ₜ[ℚ] e) σ S hSF
  have hTρ : ∀ g y, T ((image ρ α e).range.toRepresentation g y) =
      (image ρ α e).range.toRepresentation g (T y) :=
    semilinearRange_group_return ρ α.toAlgHom (1 ⊗ₜ[ℚ] e) σ S hSF hSρ
  have hTC : ∀ y, T (C.val y) = (ν (generator ψ) : K) • C.val (T y) :=
    originalCorrection_return n ρ Φ i B σ.toRingHom S.toLinearMap hSE hSB
      D hinner (image ρ α e) hs.1 hs.2 hSF _ hSD
  exact CyclicAutomorphismRepresentationR14.representation_semilinear_return ψ
    (image ρ α e).range.toRepresentation C
    (SourceHeckeSelectedCopiesR15.correction_covariance n eA ρ α i D B hinner ψ hD e he hi)
    (originalCorrection_pow n ρ Φ i D B hinner (image ρ α e) hs.1 hs.2
      (orderOf ψ) hDp hBp) σ T ν hTρ hTC a x

end Feit.SourceHeckeSelectedCopyReturnR15
