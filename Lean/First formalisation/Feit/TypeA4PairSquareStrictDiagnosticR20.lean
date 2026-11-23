import Feit.TensorSelectedCopiesConstructorR20
import Feit.TypeA4PairSquareCorrectionR19
import Feit.CyclicSquareAmbientR19
import Feit.SourceHeckeSelectedCopyReturnR15
import Feit.HeckeRationalComponentSemilinearR16

/-! The arbitrary-pair square correction gives an extension on the literal
square subgroup of the original cyclic ambient group. The original rational
action fixes its correction and primitive range, so the same semilinear map
returns with the restriction of the original quotient character. No equality
of factors, full-generator stability, or inertia identification is assumed. -/

noncomputable section
open scoped TensorProduct
namespace Feit.TypeA4PairSquareExtensionR19

open TensorProduct CoxeterHeckePresentationR2 HeckeCoxeterBasisInputR2
open HeckeAbsoluteSimpleInputR2 TypeA4LongestWordUnitR13
open SourceHeckeCornerR2 RationalHeckeCornerR2 MatrixComponentRangeR14
open PrimitiveIdempotentR2 CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14
open HeckeBlockRangeCorrectionR14 RationalHeckeSemilinearR2

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  (n : ι → Type) [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  (r : ℚ) (eA : TypeA ℚ 5 (r ^ 2) ≃ₐ[ℚ] ∀ i, Matrix (n i) (n i) ℚ)
  (hBasis : TypeABasisInput.{0}) (hAbsolute : TypeAAbsoluteSimpleInput.{0,0})
  (hr : r ≠ 0) (i j : ι) [Nonempty (n i)] [Nonempty (n j)]
  {K G V : Type*} [Field K] [CharZero K] [Group G] [Finite G]
  [AddCommGroup V] [Module K V]
  (ρ : Representation K G V)
  (α : K ⊗[ℚ] (TypeA ℚ 5 (r ^ 2) ⊗[ℚ] TypeA ℚ 5 (r ^ 2)) ≃ₐ[K]
    Representation.IntertwiningMap ρ ρ)
  (D : (Module.End K V)ˣ) (φ : MulAut G)
  (hD : ∀ g, D.val * ρ g * D.inv = ρ (φ g))
  (hDp : D ^ orderOf φ = 1)
  (hEven : 2 ∣ orderOf (φ ^ 2))

local notation "pn" => (fun p : ι × ι => n (Prod.fst p) × n (Prod.snd p))
local notation "ET" => SplitMatrixTensorR2.tensorOfDecompositions ℚ n n eA eA
local notation "Φ" => matrixDecomposition pn (ET) ρ α
local notation "B" => TypeA4PairSquareCorrectionR19.matrixUnit n r eA hBasis hAbsolute hr i j (K := K)

variable
  (hact : ∀ a b : TypeA ℚ 5 (r ^ 2),
    D.val * (image ρ α (a ⊗ₜ[ℚ] b)).toLinearMap * D.inv =
      (image ρ α (b ⊗ₜ[ℚ]
        ((deltaUnit (r ^ 2) (pow_ne_zero 2 hr)).val * a *
          (deltaUnit (r ^ 2) (pow_ne_zero 2 hr)).inv))).toLinearMap)
  (e : TypeA ℚ 5 (r ^ 2) ⊗[ℚ] TypeA ℚ 5 (r ^ 2))
  (he : IsPrimitive e) (hei : (ET) e (i, j) ≠ 0)

local notation "W" => LinearMap.range (Representation.IntertwiningMap.toLinearMap (image ρ α e))

include hact in
private theorem constructor_innerness (M : Matrix (pn (i, j)) (pn (i, j)) K) :
    ((D ^ 2 : (Module.End K V)ˣ) : Module.End K V) *
      (component pn ρ (Φ) (i, j) M).toLinearMap * ↑((D ^ 2)⁻¹) =
    (component pn ρ (Φ) (i, j)
      (((B) : Matrix (pn (i, j)) (pn (i, j)) K) * M *
        (↑((B)⁻¹) : Matrix (pn (i, j)) (pn (i, j)) K))).toLinearMap := by
  change (D ^ 2).val * (component pn ρ (Φ) (i, j) M).toLinearMap * (D ^ 2).inv =
    (component pn ρ (Φ) (i, j) ((B).val * M * (B).inv)).toLinearMap
  exact TypeA4PairSquareCorrectionR19.square_component_innerness
    n r eA hBasis hAbsolute hr i j ρ α D hact M

-- Diagnostic provenance only: axioms of the exact retained private theorem.
#print axioms constructor_innerness

-- Strict definition elaboration with an inferred result type.
def diagnosticInferred :=
  TensorSelectedCopiesConstructorR20.extension
    (K := K) (A₁ := TypeA ℚ 5 (r ^ 2)) (A₂ := TypeA ℚ 5 (r ^ 2))
    (G := G) (V := V) (ι := ι × ι) pn (ET) ρ α (i, j) (D ^ 2) (B)
    (constructor_innerness n r eA hBasis hAbsolute hr i j ρ α D hact)
    (φ ^ 2) (CyclicSquareAmbientR19.square_covariance φ ρ D hD)
    (CyclicSquareAmbientR19.square_period φ D hDp)
    (TypeA4PairSquareCorrectionR19.matrixUnit_period
      n r eA hBasis hAbsolute hr i j (K := K) (orderOf (φ ^ 2)) hEven)
    e he hei

-- Strict definition elaboration with the exact production carrier.
def diagnosticAscribed : Representation K (Ambient (φ ^ 2)) W :=
  TensorSelectedCopiesConstructorR20.extension
    (K := K) (A₁ := TypeA ℚ 5 (r ^ 2)) (A₂ := TypeA ℚ 5 (r ^ 2))
    (G := G) (V := V) (ι := ι × ι) pn (ET) ρ α (i, j) (D ^ 2) (B)
    (constructor_innerness n r eA hBasis hAbsolute hr i j ρ α D hact)
    (φ ^ 2) (CyclicSquareAmbientR19.square_covariance φ ρ D hD)
    (CyclicSquareAmbientR19.square_period φ D hDp)
    (TypeA4PairSquareCorrectionR19.matrixUnit_period
      n r eA hBasis hAbsolute hr i j (K := K) (orderOf (φ ^ 2)) hEven)
    e he hei

end Feit.TypeA4PairSquareExtensionR19
