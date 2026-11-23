import Feit.StandardMatrixProductCornerR2
import Feit.RepresentationCornerScalarsR2
import Feit.ScalarEndomorphismAbsoluteIrreducibilityR2

/-! A literal standard matrix idempotent in a genuine matrix-product
decomposition of the actual self-intertwiner algebra has an absolutely
irreducible actual range. The scalar corner is calculated, then transported
through the supplied algebra equivalence. No scalar corner or irreducibility
conclusion is an input, and no finite-dimensionality of V is assumed.

This is the standard-coordinate case. Arbitrary primitive-idempotent
conjugacy, rational descent of chosen coordinates and constituent enumeration
remain separate from this theorem.
-/

noncomputable section
namespace Feit.MatrixProductRangeIrreducibilityR2
open StandardMatrixProductCornerR2 RepresentationIdempotentCornerR2

variable {K G V ι : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
  [Fintype ι] [DecidableEq ι] (n : ι → Type*)
  [∀ a, Fintype (n a)] [∀ a, DecidableEq (n a)]
  (ρ : Representation K G V)
  (φ : MatrixProduct (K := K) n ≃ₐ[K] Representation.IntertwiningMap ρ ρ)
  (i : ι) (j : n i)

/-- The actual image of one standard matrix idempotent. -/
def imageIdempotent : Representation.IntertwiningMap ρ ρ :=
  φ (standardIdempotent n i j)

theorem imageIdempotent_idempotent : IsIdempotentElem (imageIdempotent n ρ φ i j) :=
  mapped_idempotent φ.toRingEquiv (standardIdempotent n i j)
    (standardIdempotent_idempotent n i j)

theorem imageIdempotent_ne_zero : imageIdempotent n ρ φ i j ≠ 0 := by
  intro h
  exact standardIdempotent_ne_zero n i j (φ.injective (h.trans φ.map_zero.symm))

/-- The transported compression still has its explicitly calculated scalar. -/
theorem imageIdempotent_compress (f : Representation.IntertwiningMap ρ ρ) :
    imageIdempotent n ρ φ i j * f * imageIdempotent n ρ φ i j =
      (φ.symm f i j j) • imageIdempotent n ρ φ i j := by
  calc
    _ = φ (standardIdempotent n i j * φ.symm f * standardIdempotent n i j) := by
      simp only [map_mul, φ.apply_symm_apply, imageIdempotent]
    _ = φ ((φ.symm f i j j) • standardIdempotent n i j) :=
      congrArg φ (standardIdempotent_compress n i j (φ.symm f))
    _ = _ := φ.toLinearEquiv.map_smul _ _

/-- Every actual corner element is scalar, as a consequence of the matrix
entry calculation and the genuine algebra equivalence. -/
theorem image_corner_scalar
    (c : (imageIdempotent_idempotent n ρ φ i j).Corner) :
    ∃ a : K, c.val = a • imageIdempotent n ρ φ i j := by
  obtain ⟨f, hf⟩ := c.property
  exact ⟨φ.symm f i j j, hf.symm.trans (imageIdempotent_compress n ρ φ i j f)⟩

/-- The actual range representation has only scalar self-intertwiners. -/
theorem range_scalar_endomorphisms :
    ∀ f : Representation.IntertwiningMap
      (rangeRepresentation ρ (imageIdempotent n ρ φ i j))
      (rangeRepresentation ρ (imageIdempotent n ρ φ i j)), ∃ a : K, f = a • 1 :=
  rangeIntertwiner_scalar_of_corner_scalar ρ (imageIdempotent n ρ φ i j)
    (imageIdempotent_idempotent n ρ φ i j) (image_corner_scalar n ρ φ i j)

variable [CharZero K] [Finite G]

/-- Every field extension leaves this literal standard-idempotent range
irreducible. The independent Maschke/base-change proof derives its finite
dimension internally, so no finite-dimensional V premise is added. -/
theorem range_absolutely_irreducible (L : Type*) [Field L] [Algebra K L] :
    Representation.IsIrreducible (IntegralReduction.baseChange (k := L)
      (rangeRepresentation ρ (imageIdempotent n ρ φ i j))) := by
  let : Nontrivial (Range ρ (imageIdempotent n ρ φ i j)) :=
    range_nontrivial ρ (imageIdempotent n ρ φ i j) (imageIdempotent_ne_zero n ρ φ i j)
  exact ScalarEndomorphismAbsoluteIrreducibilityR2.absolutely_irreducible_of_scalar_endomorphisms
    L (rangeRepresentation ρ (imageIdempotent n ρ φ i j))
    (range_scalar_endomorphisms n ρ φ i j)

end Feit.MatrixProductRangeIrreducibilityR2
