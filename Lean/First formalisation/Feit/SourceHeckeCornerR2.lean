import Feit.PrimitiveMatrixRangeR2
import Feit.RationalHeckeSemilinearR2

/-! Source-facing assembly for positive_hecke.tex, red:hecke-corner,
statement lines 60--71 and proof lines 73--89.

The inputs are the actual rational split-algebra presentation and the actual
action equivalence onto the full self-intertwiner algebra. For every genuine
primitive rational idempotent (defined by absence of an orthogonal splitting),
the image is literally alpha(1 tensor e); its scalar corner and absolute
irreducibility follow from the proved rank-one matrix calculation. No
primitive-after-extension or scalar-corner premise is added. Enumeration and
operator restriction retain these same actual ranges and rational actions.
-/

noncomputable section
namespace Feit.SourceHeckeCornerR2
open TensorProduct StandardMatrixProductCornerR2 RepresentationIdempotentCornerR2
open PrimitiveIdempotentR2 RationalHeckeCornerR2

variable {K A G V ι : Type*} [Field K] [CharZero K]
  [Ring A] [Algebra ℚ A] [Group G] [AddCommGroup V] [Module K V]
  [Fintype ι] [DecidableEq ι] (n : ι → Type*)
  [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  (eA : A ≃ₐ[ℚ] MatrixProduct (K := ℚ) n)
  (ρ : Representation K G V)
  (α : K ⊗[ℚ] A ≃ₐ[K] Representation.IntertwiningMap ρ ρ)

/-- The original rational element acting on the original representation. -/
def image (e : A) : Representation.IntertwiningMap ρ ρ := α (1 ⊗ₜ[ℚ] e)

/-- The independently constructed primitive-image operator is exactly the
original rational action, not merely an isomorphic substitute. -/
theorem primitive_matrix_image_eq (e : A) :
    PrimitiveMatrixRangeR2.imageIdempotent n (algebraMap ℚ K) ρ
      (matrixDecomposition n eA ρ α) (eA e) = image ρ α e := by
  change α ((RationalMatrixBaseChangeR2.splitBaseChange K n eA).symm
    (PrimitiveMatrixScalarExtensionR2.coefficientMap n (algebraMap ℚ K) (eA e))) = _
  apply congrArg α
  apply (RationalMatrixBaseChangeR2.splitBaseChange K n eA).injective
  rw [AlgEquiv.apply_symm_apply]
  funext i
  rw [RationalMatrixBaseChangeR2.splitBaseChange_tmul, one_smul]
  rfl

include n eA

theorem image_idempotent (e : A) (he : IsPrimitive e) :
    IsIdempotentElem (image ρ α e) := by
  rw [← primitive_matrix_image_eq n eA ρ α e]
  exact PrimitiveMatrixRangeR2.image_idempotent n (algebraMap ℚ K) ρ
    (matrixDecomposition n eA ρ α) (eA e) (he.mapRingEquiv eA.toRingEquiv)

theorem image_ne_zero (e : A) (he : IsPrimitive e) : image ρ α e ≠ 0 := by
  rw [← primitive_matrix_image_eq n eA ρ α e]
  exact PrimitiveMatrixRangeR2.image_ne_zero n (algebraMap ℚ K) ρ
    (matrixDecomposition n eA ρ α) (eA e) (he.mapRingEquiv eA.toRingEquiv)

theorem primitive_range_scalar (e : A) (he : IsPrimitive e) :
    ∀ f : Representation.IntertwiningMap (rangeRepresentation ρ (image ρ α e))
      (rangeRepresentation ρ (image ρ α e)), ∃ a : K, f = a • 1 := by
  rw [← primitive_matrix_image_eq n eA ρ α e]
  exact PrimitiveMatrixRangeR2.range_scalar_endomorphisms n (algebraMap ℚ K) ρ
    (matrixDecomposition n eA ρ α) (eA e) (he.mapRingEquiv eA.toRingEquiv)

variable [Finite G]

/-- Every genuine primitive rational idempotent has an absolutely irreducible
literal range. No finite-dimensionality of the ambient representation is an input. -/
theorem primitive_range_absolutely_irreducible (e : A) (he : IsPrimitive e)
    (L : Type*) [Field L] [Algebra K L] :
    Representation.IsIrreducible (IntegralReduction.baseChange (k := L)
      (rangeRepresentation ρ (image ρ α e))) := by
  rw [← primitive_matrix_image_eq n eA ρ α e]
  exact PrimitiveMatrixRangeR2.range_absolutely_irreducible n (algebraMap ℚ K) ρ
    (matrixDecomposition n eA ρ α) (eA e) (he.mapRingEquiv eA.toRingEquiv) L

theorem primitive_range_irreducible (e : A) (he : IsPrimitive e) :
    Representation.IsIrreducible (rangeRepresentation ρ (image ρ α e)) := by
  rw [← primitive_matrix_image_eq n eA ρ α e]
  exact PrimitiveMatrixRangeR2.range_irreducible n (algebraMap ℚ K) ρ
    (matrixDecomposition n eA ρ α) (eA e) (he.mapRingEquiv eA.toRingEquiv)

/-- The arbitrary primitive range belongs to exactly one of the rational
standard matrix factors in the same original action. -/
theorem primitive_range_unique_factor (e : A) (he : IsPrimitive e) (j₀ : ∀ i, n i) :
    ∃! i, Nonempty (Representation.Equiv (rangeRepresentation ρ (image ρ α e))
      (rationalRangeRepresentation n eA ρ α i (j₀ i))) := by
  let := primitive_range_irreducible n eA ρ α e he
  let : Nontrivial (Range ρ (image ρ α e)) :=
    range_nontrivial ρ _ (image_ne_zero n eA ρ α e he)
  let f : Representation.IntertwiningMap (rangeRepresentation ρ (image ρ α e)) ρ :=
    { toLinearMap := rangeEmbedding ρ (image ρ α e)
      isIntertwining' g := by
        ext x
        exact rangeEmbedding_action ρ (image ρ α e) g x }
  have hf : f ≠ 0 := by
    obtain ⟨x, hx⟩ := exists_ne (0 : Range ρ (image ρ α e))
    intro hz
    apply hx
    apply rangeEmbedding_injective ρ (image ρ α e)
    have h := congrArg (fun g : Representation.IntertwiningMap _ _ => g x) hz
    simpa only [f, Representation.IntertwiningMap.coe_mk,
      Representation.IntertwiningMap.coe_zero, Pi.zero_apply, map_zero] using h
  exact existsUnique_rational_range n eA ρ α j₀ _ f hf

/-- One actual rational matrix coordinate per factor exhausts the genuine
irreducible constituents of the original representation, without repetitions. -/
theorem all_constituents (j₀ : ∀ i, n i)
    {W : Type*} [AddCommGroup W] [Module K W]
    (τ : Representation K G W) [Representation.IsIrreducible τ]
    (f : Representation.IntertwiningMap τ ρ) (hf : f ≠ 0) :
    ∃! i, Nonempty (Representation.Equiv τ
      (rationalRangeRepresentation n eA ρ α i (j₀ i))) :=
  existsUnique_rational_range n eA ρ α j₀ τ f hf

section Operators
variable (σ : K ≃+* K)
local instance : RingHomInvPair σ.toRingHom σ.symm.toRingHom := RingHomInvPair.of_ringEquiv σ
local instance : RingHomInvPair σ.symm.toRingHom σ.toRingHom := RingHomInvPair.of_ringEquiv_symm σ

/-- Any semilinear operator whose conjugation fixes the rational action
restricts to the literal eV. This applies to every primitive e above, and
requires no separate invariant-range premise. -/
def semilinearRestriction (e : A) (u : V ≃ₛₗ[σ.toRingHom] V)
    (hu : RationalHeckeSemilinearR2.FixesRationalAction ρ α σ u) :
    LinearMap.range (image ρ α e).toLinearMap ≃ₛₗ[σ.toRingHom]
      LinearMap.range (image ρ α e).toLinearMap :=
  RationalHeckeSemilinearR2.restrictRationalRange ρ α σ u hu e

end Operators
end Feit.SourceHeckeCornerR2
