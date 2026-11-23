import Feit.RepresentationNestedRangeR15
import Feit.SourceHeckeComponentRangeR14

/-! An original primitive rational idempotent in the selected factor has the
same range whether viewed inside that whole block or in the original carrier.
Support is derived from its genuine primitivity. The range equivalence is
constructed from the original alpha/eA; no constituent equivalence is input. -/

noncomputable section
namespace Feit.SourceHeckeNestedRangeR15

open TensorProduct StandardMatrixProductCornerR2 PrimitiveIdempotentR2
open SourceHeckeCornerR2 SourceHeckeComponentRangeR14 MatrixComponentRangeR14
open RationalHeckeCornerR2 RepresentationNestedRangeR15

variable {K A G V ι : Type*} [Field K] [CharZero K]
  [Ring A] [Algebra ℚ A] [Group G] [AddCommGroup V] [Module K V]
  [Fintype ι] [DecidableEq ι] (n : ι → Type*)
  [∀ j, Fintype (n j)] [∀ j, DecidableEq (n j)]
  (eA : A ≃ₐ[ℚ] MatrixProduct (K := ℚ) n)
  (ρ : Representation K G V)
  (α : K ⊗[ℚ] A ≃ₐ[K] Representation.IntertwiningMap ρ ρ)

/-- The actual primitive element is supported on its nonzero original factor. -/
theorem primitive_matrix_supported (e : A) (he : IsPrimitive e)
    (i : ι) (hi : eA e i ≠ 0) :
    eA e = (Pi.single i (eA e i) : MatrixProduct (K := ℚ) n) := by
  have hn : ∃ a b : n i, eA e i a b ≠ 0 := by
    by_contra h
    push Not at h
    apply hi
    funext a b
    exact h a b
  obtain ⟨a, b, hab⟩ := hn
  have hr := PrimitiveMatrixRankOneR2.primitive_rank_one n (eA e)
    (he.mapRingEquiv eA.toRingEquiv) i a b hab
  funext j
  by_cases hj : j = i
  · subst j
    simp
  · have hz : eA e j = 0 := by
      rw [hr]
      simp [MatrixProductConstituentRangesR2.matrixUnit, hj, Ne.symm hj]
    simp [hj, Ne.symm hj, hz]

theorem primitive_eq_rationalComponent (e : A) (he : IsPrimitive e)
    (i : ι) (hi : eA e i ≠ 0) :
    e = rationalComponent n eA i (eA e i) := by
  apply eA.injective
  change eA e = eA (eA.symm (Pi.single i (eA e i)))
  rw [eA.apply_symm_apply]
  exact primitive_matrix_supported n eA e he i hi

/-- The original primitive action is exactly the selected component operator. -/
theorem image_eq_component (e : A) (he : IsPrimitive e)
    (i : ι) (hi : eA e i ≠ 0) :
    image ρ α e = component n ρ (matrixDecomposition n eA ρ α) i
      ((eA e i).map (algebraMap ℚ K)) := by
  exact (congrArg (image ρ α) (primitive_eq_rationalComponent n eA e he i hi)).trans
    (component_eq_image n eA ρ α i (eA e i)).symm

/-- Both original support equations are proved, not supplied. -/
theorem image_support (e : A) (he : IsPrimitive e) (i : ι) (hi : eA e i ≠ 0) :
    component n ρ (matrixDecomposition n eA ρ α) i 1 * image ρ α e = image ρ α e ∧
      image ρ α e * component n ρ (matrixDecomposition n eA ρ α) i 1 = image ρ α e := by
  rw [image_eq_component n eA ρ α e he i hi]
  constructor
  · rw [← component_mul, one_mul]
  · rw [← component_mul, mul_one]

/-- The selected local primitive range and the original range are related by
literal double inclusion, retaining every original vector. -/
theorem exists_range_equiv (e : A) (he : IsPrimitive e) (i : ι) (hi : eA e i ≠ 0) :
    ∃ q : Representation.Equiv
      (componentAction n eA ρ α i (1 ⊗ₜ[ℚ] (eA e i))).range.toRepresentation
      (image ρ α e).range.toRepresentation,
      ∀ x, (q x : V) =
        ((x.val : LinearMap.range
          (component n ρ (matrixDecomposition n eA ρ α) i 1).toLinearMap) : V) := by
  let E := component n ρ (matrixDecomposition n eA ρ α) i 1
  let F := image ρ α e
  have hE : IsIdempotentElem E := component_one_idempotent n ρ
    (matrixDecomposition n eA ρ α) i
  have hs : E * F = F ∧ F * E = F := image_support n eA ρ α e he i hi
  have ht : localOperator ρ E F hE hs.1 hs.2 =
      componentAction n eA ρ α i (1 ⊗ₜ[ℚ] (eA e i)) := by
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    have hlocal := localOperator_apply ρ E F hE hs.1 hs.2 x
    have hcomponent := componentAction_apply n eA ρ α i (eA e i)
      (show LinearMap.range E.toLinearMap from x)
    rw [← primitive_eq_rationalComponent n eA e he i hi] at hcomponent
    exact hlocal.trans hcomponent.symm
  rw [← ht]
  exact ⟨rangeEquiv ρ E F hE hs.1 hs.2,
    fun x => rangeEquiv_apply ρ E F hE hs.1 hs.2 x⟩

end Feit.SourceHeckeNestedRangeR15
