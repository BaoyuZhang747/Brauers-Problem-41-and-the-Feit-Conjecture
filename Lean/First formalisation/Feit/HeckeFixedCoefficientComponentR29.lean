import Feit.HeckeRationalComponentSemilinearR16
import Mathlib.Data.Matrix.Basis

/-! Entrywise coefficient fixedness suffices for the same selected matrix
component to commute with a coefficient-semilinear map. The original rational
splitting, representation, and literal component operator are unchanged.
This applies to a Hecke involution defined over a fixed coefficient subfield;
no existence or normalization of that involution is assumed here. -/

noncomputable section
open scoped TensorProduct
namespace Feit.HeckeFixedCoefficientComponentR29

open StandardMatrixProductCornerR2 RationalHeckeCornerR2 SourceHeckeCornerR2 MatrixComponentRangeR14
open RationalHeckeSemilinearR2 HeckeRationalComponentSemilinearR16

variable {K A G V ι : Type*} [Field K] [CharZero K]
  [Ring A] [Algebra ℚ A] [Group G] [AddCommGroup V] [Module K V]
  [Fintype ι] [DecidableEq ι] (n : ι → Type*)
  [∀ j, Fintype (n j)] [∀ j, DecidableEq (n j)]
  (eA : A ≃ₐ[ℚ] MatrixProduct (K := ℚ) n)
  (ρ : Representation K G V)
  (α : K ⊗[ℚ] A ≃ₐ[K] Representation.IntertwiningMap ρ ρ)
  (σ : K ≃+* K)

local instance : RingHomInvPair σ.toRingHom σ.symm.toRingHom :=
  RingHomInvPair.of_ringEquiv σ
local instance : RingHomInvPair σ.symm.toRingHom σ.toRingHom :=
  RingHomInvPair.of_ringEquiv_symm σ

variable (S : V ≃ₛₗ[σ.toRingHom] V) (hS : FixesRationalAction ρ α σ S)

include hS in
/- Coefficient conjugation of the actual component is entrywise conjugation
of its matrix in the same rational splitting. -/
theorem component_semilinear (i : ι) (B : Matrix (n i) (n i) K) (x : V) :
    S (component n ρ (matrixDecomposition n eA ρ α) i B x) =
      component n ρ (matrixDecomposition n eA ρ α) i (B.map σ) (S x) := by
  induction B using Matrix.induction_on' with
  | h_zero =>
      simp [component]
      exact S.map_zero
  | h_add M N hM hN =>
      have hadd : (M + N).map σ = M.map σ + N.map σ := by
        ext r c
        exact σ.map_add (M r c) (N r c)
      rw [hadd, component_add, component_add]
      change S (component n ρ (matrixDecomposition n eA ρ α) i M x +
        component n ρ (matrixDecomposition n eA ρ α) i N x) = _
      rw [map_add, hM, hN]
      rfl
  | h_std_basis r c a =>
      have hu : (Matrix.single r c (1 : ℚ)).map (algebraMap ℚ K) =
          Matrix.single r c (1 : K) := by
        rw [Matrix.map_single, map_one]
      have hcomm := component_rational_commutes n eA ρ α σ S hS i
        (Matrix.single r c (1 : ℚ)) x
      rw [hu] at hcomm
      have hs (b : K) : Matrix.single r c b = b • Matrix.single r c (1 : K) := by
        rw [Matrix.smul_single, smul_eq_mul, mul_one]
      calc
        S (component n ρ (matrixDecomposition n eA ρ α) i (Matrix.single r c a) x) =
            S (a • component n ρ (matrixDecomposition n eA ρ α) i
              (Matrix.single r c (1 : K)) x) := by
          rw [hs a, component_smul]
          rfl
        _ = σ a • component n ρ (matrixDecomposition n eA ρ α) i
              (Matrix.single r c (1 : K)) (S x) := by
          rw [map_smulₛₗ, hcomm]
          rfl
        _ = component n ρ (matrixDecomposition n eA ρ α) i
              (Matrix.single r c (σ a)) (S x) := by
          rw [hs (σ a), component_smul]
          rfl
        _ = component n ρ (matrixDecomposition n eA ρ α) i
              ((Matrix.single r c a).map σ) (S x) := by
          rw [Matrix.map_single]

include hS in
/- A matrix over any pointwise fixed coefficient subfield gives the exact
commutation equation required by the existing constituent-return theorem. -/
theorem component_fixed_commutes (i : ι) (B : Matrix (n i) (n i) K)
    (hB : ∀ r c, σ (B r c) = B r c) (x : V) :
    S (component n ρ (matrixDecomposition n eA ρ α) i B x) =
      component n ρ (matrixDecomposition n eA ρ α) i B (S x) := by
  have heq : B.map σ = B := by
    ext r c
    exact hB r c
  rw [component_semilinear n eA ρ α σ S hS i B x, heq]

end Feit.HeckeFixedCoefficientComponentR29
