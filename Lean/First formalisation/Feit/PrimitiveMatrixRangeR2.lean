import Feit.PrimitiveMatrixScalarExtensionR2
import Feit.MatrixProductConstituentEnumerationR2

/-! An arbitrary genuine primitive idempotent over the smaller coefficient
field has an absolutely irreducible actual range after coefficient extension
and a unique standard matrix-factor constituent. Scalar corners after
extension are derived from the checked matrix-entry calculation.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.PrimitiveMatrixRangeR2
open Representation StandardMatrixProductCornerR2 PrimitiveIdempotentR2
open PrimitiveMatrixScalarExtensionR2 RepresentationIdempotentCornerR2

variable {K L G V ι : Type*} [Field K] [Field L] [Group G]
  [AddCommGroup V] [Module L V] [DecidableEq ι]
  (n : ι → Type*) [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  (f : K →+* L) (ρ : Representation L G V)
  (φ : MatrixProduct (K := L) n ≃ₐ[L] IntertwiningMap ρ ρ)
  (e : MatrixProduct (K := K) n) (he : IsPrimitive e)

/-- The actual primitive idempotent after coefficient extension and action. -/
def imageIdempotent : IntertwiningMap ρ ρ := φ (coefficientMap n f e)

include he

omit [DecidableEq ι] in
theorem image_idempotent : IsIdempotentElem (imageIdempotent n f ρ φ e) :=
  (he.idempotent.map (coefficientMap n f)).map φ

omit [DecidableEq ι] in
theorem image_ne_zero : imageIdempotent n f ρ φ e ≠ 0 := by
  intro h
  apply he.ne_zero
  apply coefficientMap_injective n f
  apply φ.injective
  simpa only [map_zero, imageIdempotent] using h

/-- The actual corner in the self-intertwiner algebra is proved scalar. -/
theorem image_corner_scalar
    (c : (image_idempotent n f ρ φ e he).Corner) :
    ∃ a : L, c.val = a • imageIdempotent n f ρ φ e := by
  obtain ⟨x, hx⟩ := c.property
  obtain ⟨a, ha⟩ := image_compress_scalar n f e he (φ.symm x)
  refine ⟨a, hx.symm.trans ?_⟩
  have h := congrArg φ ha
  simpa only [map_mul, φ.apply_symm_apply, imageIdempotent, map_smul] using h

theorem range_scalar_endomorphisms :
    ∀ g : IntertwiningMap (rangeRepresentation ρ (imageIdempotent n f ρ φ e))
      (rangeRepresentation ρ (imageIdempotent n f ρ φ e)), ∃ a : L, g = a • 1 :=
  rangeIntertwiner_scalar_of_corner_scalar ρ (imageIdempotent n f ρ φ e)
    (image_idempotent n f ρ φ e he) (image_corner_scalar n f ρ φ e he)

variable [CharZero L] [Finite G]

/-- Every extension of the acting coefficient field leaves the actual
arbitrary primitive-idempotent range irreducible. -/
theorem range_absolutely_irreducible (F : Type*) [Field F] [Algebra L F] :
    Representation.IsIrreducible (IntegralReduction.baseChange (k := F)
      (rangeRepresentation ρ (imageIdempotent n f ρ φ e))) := by
  let : Nontrivial (Range ρ (imageIdempotent n f ρ φ e)) :=
    range_nontrivial ρ _ (image_ne_zero n f ρ φ e he)
  exact ScalarEndomorphismAbsoluteIrreducibilityR2.absolutely_irreducible_of_scalar_endomorphisms
    F _ (range_scalar_endomorphisms n f ρ φ e he)

theorem range_irreducible :
    Representation.IsIrreducible (rangeRepresentation ρ (imageIdempotent n f ρ φ e)) := by
  let : NeZero (Nat.card G : L) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  let : Nontrivial (Range ρ (imageIdempotent n f ρ φ e)) :=
    range_nontrivial ρ _ (image_ne_zero n f ρ φ e he)
  exact ScalarEndomorphismAbsoluteIrreducibilityR2.irreducible_of_scalar_endomorphisms
    _ (range_scalar_endomorphisms n f ρ φ e he)

variable [Fintype ι]

/-- An arbitrary primitive-idempotent range is equivalent to the chosen
standard range in exactly one factor. Enumeration is reused, not assumed. -/
theorem existsUnique_standard_range (j₀ : ∀ i, n i) :
    ∃! i, Nonempty (Representation.Equiv
      (rangeRepresentation ρ (imageIdempotent n f ρ φ e))
      (rangeRepresentation ρ (MatrixProductRangeIrreducibilityR2.imageIdempotent n ρ φ i (j₀ i)))) := by
  let := range_irreducible n f ρ φ e he
  let : Nontrivial (Range ρ (imageIdempotent n f ρ φ e)) :=
    range_nontrivial ρ _ (image_ne_zero n f ρ φ e he)
  let t : IntertwiningMap (rangeRepresentation ρ (imageIdempotent n f ρ φ e)) ρ :=
    { toLinearMap := rangeEmbedding ρ (imageIdempotent n f ρ φ e)
      isIntertwining' g := by
        ext x
        exact rangeEmbedding_action ρ (imageIdempotent n f ρ φ e) g x }
  have ht : t ≠ 0 := by
    obtain ⟨x, hx⟩ := exists_ne (0 : Range ρ (imageIdempotent n f ρ φ e))
    intro hz
    apply hx
    apply rangeEmbedding_injective ρ (imageIdempotent n f ρ φ e)
    have h := congrArg (fun g : IntertwiningMap _ _ => g x) hz
    simpa only [t, IntertwiningMap.coe_mk, IntertwiningMap.coe_zero, Pi.zero_apply,
      map_zero] using h
  exact MatrixProductConstituentEnumerationR2.existsUnique_equivalent_range n ρ φ j₀ _ t ht

end Feit.PrimitiveMatrixRangeR2
