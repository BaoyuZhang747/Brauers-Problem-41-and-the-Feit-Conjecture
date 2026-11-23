import Feit.SourceHeckeRangeCarrierR14
import Mathlib.Data.Matrix.Basis

/-! Actual primitive ranges in the same rational matrix component are
equivalent through an original rational cross-corner. The equivalence is
constructed from a nonzero matrix entry, not supplied as an assumption.
Its literal value retains compatibility with operators fixing that action. -/

noncomputable section
namespace Feit.RationalPrimitiveRangeEquivalenceR14

open TensorProduct StandardMatrixProductCornerR2 PrimitiveIdempotentR2
open MatrixProductConstituentRangesR2 SourceHeckeCornerR2

section RangeMap
variable {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
  (ρ : Representation K G V) (E F U : Representation.IntertwiningMap ρ ρ)

/-- Compress the original intertwiner into the two literal ranges. -/
def rangeMap : Representation.IntertwiningMap E.range.toRepresentation
    F.range.toRepresentation where
  toLinearMap := F.toLinearMap.rangeRestrict.comp
    (U.toLinearMap.comp (LinearMap.range E.toLinearMap).subtype)
  isIntertwining' g := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change F (U (ρ g (x : V))) = ρ g (F (U (x : V)))
    rw [U.isIntertwining, F.isIntertwining]

theorem rangeMap_apply (x : LinearMap.range E.toLinearMap) :
    (rangeMap ρ E F U x : V) = F (U (x : V)) := rfl

theorem rangeMap_ne_zero (h : F * U * E ≠ 0) : rangeMap ρ E F U ≠ 0 := by
  intro hz
  apply h
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro x
  have hx := congrArg
    (fun t : Representation.IntertwiningMap E.range.toRepresentation
      F.range.toRepresentation => (t (E.toLinearMap.rangeRestrict x) : V)) hz
  change F (U (E x)) = 0 at hx ⊢
  exact hx

/-- This applies to both linear and semilinear original operators, with no
claim that an arbitrary coefficient operator fixes the rational action. -/
theorem rangeMap_compatible (S : V → V)
    (hF : ∀ x, S (F x) = F (S x)) (hU : ∀ x, S (U x) = U (S x))
    (x y : LinearMap.range E.toLinearMap) (hy : (y : V) = S (x : V)) :
    (rangeMap ρ E F U y : V) = S (rangeMap ρ E F U x : V) := by
  change F (U (y : V)) = S (F (U (x : V)))
  rw [hy, hF, hU]

end RangeMap

section RationalAction
variable {K A G V ι : Type*} [Field K] [CharZero K]
  [Ring A] [Algebra ℚ A] [Group G] [Finite G] [AddCommGroup V] [Module K V]
  [Fintype ι] [DecidableEq ι] (n : ι → Type*)
  [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  (eA : A ≃ₐ[ℚ] MatrixProduct (K := ℚ) n)
  (ρ : Representation K G V)
  (α : K ⊗[ℚ] A ≃ₐ[K] Representation.IntertwiningMap ρ ρ)

theorem image_mul (a b : A) : image ρ α (a * b) = image ρ α a * image ρ α b := by
  change α (1 ⊗ₜ[ℚ] (a * b)) = α (1 ⊗ₜ[ℚ] a) * α (1 ⊗ₜ[ℚ] b)
  rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]

theorem image_zero : image ρ α (0 : A) = 0 := by
  simp only [image, TensorProduct.tmul_zero, map_zero]

include n eA in
theorem image_injective : Function.Injective (image ρ α) := by
  intro a b h
  apply eA.injective
  apply PrimitiveMatrixScalarExtensionR2.coefficientMap_injective n (algebraMap ℚ K)
  apply (RationalHeckeCornerR2.matrixDecomposition n eA ρ α).injective
  change PrimitiveMatrixRangeR2.imageIdempotent n (algebraMap ℚ K) ρ
      (RationalHeckeCornerR2.matrixDecomposition n eA ρ α) (eA a) =
    PrimitiveMatrixRangeR2.imageIdempotent n (algebraMap ℚ K) ρ
      (RationalHeckeCornerR2.matrixDecomposition n eA ρ α) (eA b)
  exact (primitive_matrix_image_eq n eA ρ α a).trans
    (h.trans (primitive_matrix_image_eq n eA ρ α b).symm)

/-- A matrix unit between two nonzero entries gives an actual nonzero
rational cross-corner in their common original factor. -/
theorem exists_cross_corner (e f : A) (i : ι)
    (he : eA e i ≠ 0) (hf : eA f i ≠ 0) : ∃ u : A, f * u * e ≠ 0 := by
  classical
  have he' : ∃ a b, eA e i a b ≠ 0 := by
    by_contra h
    push Not at h
    apply he
    funext a b
    exact h a b
  have hf' : ∃ c d, eA f i c d ≠ 0 := by
    by_contra h
    push Not at h
    apply hf
    funext c d
    exact h c d
  obtain ⟨a, b, hab⟩ := he'
  obtain ⟨c, d, hcd⟩ := hf'
  refine ⟨eA.symm (matrixUnit n i d a), ?_⟩
  intro hz
  have hentry := congrArg (fun z : A => eA z i c b) hz
  have hvalue :
      (eA (f * eA.symm (matrixUnit n i d a) * e)) i c b =
        eA f i c d * eA e i a b := by
    simp only [map_mul, eA.apply_symm_apply, Pi.mul_apply,
      matrixUnit, Pi.single_eq_same]
    rw [Matrix.mul_apply, Finset.sum_eq_single a]
    · rw [Matrix.mul_single_apply_same, mul_one]
    · intro j _ hja
      rw [Matrix.mul_single_apply_of_ne (1 : ℚ) d a c j hja, zero_mul]
    · simp
  rw [hvalue] at hentry
  exact (mul_ne_zero hcd hab) (by simpa only [map_zero, Pi.zero_apply, Matrix.zero_apply] using hentry)

/-- All actual primitive ranges in a single original simple component are
equivalent by an original rational operator, with its value retained. -/
theorem exists_range_equiv (e f : A) (he : IsPrimitive e) (hf : IsPrimitive f)
    (i : ι) (hei : eA e i ≠ 0) (hfi : eA f i ≠ 0) :
    ∃ u : A, f * u * e ≠ 0 ∧
      ∃ t : Representation.Equiv (image ρ α e).range.toRepresentation
        (image ρ α f).range.toRepresentation,
        ∀ x, (t x : V) = image ρ α f (image ρ α u (x : V)) := by
  obtain ⟨u, hu⟩ := exists_cross_corner n eA e f i hei hfi
  letI := SourceHeckeRangeCarrierR14.primitive_range_irreducible n eA ρ α e he
  letI := SourceHeckeRangeCarrierR14.primitive_range_irreducible n eA ρ α f hf
  have hprod : image ρ α f * image ρ α u * image ρ α e ≠ 0 := by
    intro hz
    apply hu
    apply image_injective n eA ρ α
    rw [image_mul, image_mul, image_zero]
    exact hz
  let t := rangeMap ρ (image ρ α e) (image ρ α f) (image ρ α u)
  have ht : t ≠ 0 := rangeMap_ne_zero ρ _ _ _ hprod
  have hb := (Representation.IsIrreducible.bijective_or_eq_zero t).resolve_right ht
  exact ⟨u, hu, t.ofBijective hb, fun _ => rfl⟩

end RationalAction
end Feit.RationalPrimitiveRangeEquivalenceR14
