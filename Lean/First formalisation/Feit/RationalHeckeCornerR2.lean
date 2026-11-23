import Feit.RationalMatrixBaseChangeR2
import Feit.MatrixProductConstituentEnumerationR2
import Feit.IdempotentRangeRestrictionR2

/-! The rational-idempotent form of the actual Hecke corner construction.
An actual rational matrix-product splitting and an actual action equivalence
K tensor A = End_G(V) are the source algebra hypotheses. The selected operator
is literally the action of 1 tensor the original rational matrix idempotent.
Its absolute irreducibility and constituent enumeration are derived.

This module treats standard matrix idempotents for the supplied splitting.
It does not assert classification of arbitrary primitive idempotents.
-/

noncomputable section
namespace Feit.RationalHeckeCornerR2
open TensorProduct StandardMatrixProductCornerR2 RationalMatrixBaseChangeR2
open RepresentationIdempotentCornerR2

variable {K A G V ι : Type*} [Field K] [CharZero K]
  [Semiring A] [Algebra ℚ A] [Group G] [AddCommGroup V] [Module K V]
  [Fintype ι] [DecidableEq ι] (n : ι → Type*)
  [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  (eA : A ≃ₐ[ℚ] MatrixProduct (K := ℚ) n)
  (ρ : Representation K G V)
  (α : K ⊗[ℚ] A ≃ₐ[K] Representation.IntertwiningMap ρ ρ)

/-- The matrix decomposition over K is derived from the rational splitting. -/
def matrixDecomposition : MatrixProduct (K := K) n ≃ₐ[K]
    Representation.IntertwiningMap ρ ρ :=
  (splitBaseChange K n eA).symm.trans α

/-- The operator is the action of the original rational element. -/
def rationalImage (i : ι) (j : n i) : Representation.IntertwiningMap ρ ρ :=
  α (1 ⊗ₜ[ℚ] rationalIdempotent n eA i j)

theorem matrixIdempotent_eq_rationalImage (i : ι) (j : n i) :
    MatrixProductRangeIrreducibilityR2.imageIdempotent n ρ
      (matrixDecomposition n eA ρ α) i j = rationalImage n eA ρ α i j := by
  change α ((splitBaseChange K n eA).symm (standardIdempotent n i j)) = _
  rw [splitBaseChange_symm_standard]
  rfl

theorem rationalIdempotent_idempotent (i : ι) (j : n i) :
    IsIdempotentElem (rationalIdempotent n eA i j) :=
  mapped_idempotent eA.symm.toRingEquiv (standardIdempotent n i j)
    (standardIdempotent_idempotent n i j)

theorem rationalImage_idempotent (i : ι) (j : n i) :
    IsIdempotentElem (rationalImage n eA ρ α i j) := by
  rw [← matrixIdempotent_eq_rationalImage]
  exact MatrixProductRangeIrreducibilityR2.imageIdempotent_idempotent _ _ _ _ _

theorem rationalImage_ne_zero (i : ι) (j : n i) : rationalImage n eA ρ α i j ≠ 0 := by
  rw [← matrixIdempotent_eq_rationalImage]
  exact MatrixProductRangeIrreducibilityR2.imageIdempotent_ne_zero _ _ _ _ _

/-- The actual range attached to the original rational idempotent. -/
abbrev rationalRangeRepresentation (i : ι) (j : n i) :=
  rangeRepresentation ρ (rationalImage n eA ρ α i j)

omit [Fintype ι] in
theorem rational_range_image (i : ι) (j : n i) :
    LinearMap.range (rangeEmbedding ρ (rationalImage n eA ρ α i j)) =
      LinearMap.range (α (1 ⊗ₜ[ℚ] rationalIdempotent n eA i j)).toLinearMap :=
  rangeEmbedding_range ρ _

theorem rational_range_scalar (i : ι) (j : n i) :
    ∀ f : Representation.IntertwiningMap
      (rationalRangeRepresentation n eA ρ α i j)
      (rationalRangeRepresentation n eA ρ α i j), ∃ a : K, f = a • 1 := by
  unfold rationalRangeRepresentation
  rw [← matrixIdempotent_eq_rationalImage]
  exact MatrixProductRangeIrreducibilityR2.range_scalar_endomorphisms _ _ _ _ _

section Constituents
variable [Finite G]

/-- Absolute irreducibility of the literal original rational-idempotent range.
The ambient representation need not be supplied as finite dimensional. -/
theorem rational_range_absolutely_irreducible (i : ι) (j : n i)
    (L : Type*) [Field L] [Algebra K L] :
    Representation.IsIrreducible (IntegralReduction.baseChange (k := L)
      (rationalRangeRepresentation n eA ρ α i j)) := by
  unfold rationalRangeRepresentation
  rw [← matrixIdempotent_eq_rationalImage]
  exact MatrixProductRangeIrreducibilityR2.range_absolutely_irreducible _ _ _ _ _ L

theorem rational_range_irreducible (i : ι) (j : n i) :
    Representation.IsIrreducible (rationalRangeRepresentation n eA ρ α i j) := by
  unfold rationalRangeRepresentation
  rw [← matrixIdempotent_eq_rationalImage]
  exact MatrixProductConstituentEnumerationR2.range_irreducible _ _ _ _ _

omit [Finite G] in
/-- Each selected rational range really occurs in the original representation. -/
theorem rational_range_occurs (i : ι) (j : n i) :
    ∃ f : Representation.IntertwiningMap (rationalRangeRepresentation n eA ρ α i j) ρ,
      f ≠ 0 := by
  unfold rationalRangeRepresentation
  rw [← matrixIdempotent_eq_rationalImage]
  exact ⟨MatrixProductConstituentEnumerationR2.rangeInclusion _ _ _ _ _,
    MatrixProductConstituentEnumerationR2.rangeInclusion_ne_zero _ _ _ _ _⟩

variable (j₀ : ∀ i, n i)

omit [Finite G] in
theorem distinct_rational_ranges_not_equivalent (i i' : ι) (h : i ≠ i') :
    ¬ Nonempty (Representation.Equiv
      (rationalRangeRepresentation n eA ρ α i (j₀ i))
      (rationalRangeRepresentation n eA ρ α i' (j₀ i'))) := by
  unfold rationalRangeRepresentation
  rw [← matrixIdempotent_eq_rationalImage n eA ρ α i (j₀ i),
    ← matrixIdempotent_eq_rationalImage n eA ρ α i' (j₀ i')]
  exact MatrixProductConstituentEnumerationR2.distinct_ranges_not_equivalent
    n ρ (matrixDecomposition n eA ρ α) j₀ i i' h

/-- Every actual irreducible constituent occurs in exactly one of the chosen
rational matrix factors. The constituent is an actual nonzero intertwiner. -/
theorem existsUnique_rational_range {W : Type*} [AddCommGroup W] [Module K W]
    (τ : Representation K G W) [Representation.IsIrreducible τ]
    (f : Representation.IntertwiningMap τ ρ) (hf : f ≠ 0) :
    ∃! i, Nonempty (Representation.Equiv τ
      (rationalRangeRepresentation n eA ρ α i (j₀ i))) := by
  obtain ⟨i, hi, huniq⟩ :=
    MatrixProductConstituentEnumerationR2.existsUnique_equivalent_range
      n ρ (matrixDecomposition n eA ρ α) j₀ τ f hf
  refine ⟨i, ?_, ?_⟩
  · change Nonempty (Representation.Equiv τ
      (rangeRepresentation ρ (rationalImage n eA ρ α i (j₀ i))))
    rw [← matrixIdempotent_eq_rationalImage n eA ρ α i (j₀ i)]
    exact hi
  · intro i' hi'
    apply huniq i'
    change Nonempty (Representation.Equiv τ (rangeRepresentation ρ
      (MatrixProductRangeIrreducibilityR2.imageIdempotent n ρ
        (matrixDecomposition n eA ρ α) i' (j₀ i'))))
    rw [matrixIdempotent_eq_rationalImage n eA ρ α i' (j₀ i')]
    exact hi'
end Constituents

section Operators
variable (i : ι) (j : n i)

/-- An actual operator commuting with the full commuting algebra belongs to
the actual centralizer of the selected rational image. -/
def commutingOperator (T : Module.End K V)
    (hT : ∀ f : Representation.IntertwiningMap ρ ρ,
      f.toLinearMap * T = T * f.toLinearMap) :
    IdempotentRangeRestrictionR2.commutingOperators
      (rationalImage n eA ρ α i j).toLinearMap :=
  ⟨T, by
    intro f hf
    obtain rfl := Set.mem_singleton_iff.mp hf
    exact hT _⟩

omit [CharZero K] in
/-- Conjugation fixing the commuting algebra pointwise gives the required
literal commutation equation for an invertible linear operator. -/
theorem commutes_of_conjugation_fixed (u : V ≃ₗ[K] V)
    (hu : ∀ f : Representation.IntertwiningMap ρ ρ, ∀ x,
      u (f (u.symm x)) = f x) :
    ∀ f : Representation.IntertwiningMap ρ ρ,
      f.toLinearMap * u.toLinearMap = u.toLinearMap * f.toLinearMap := by
  intro f
  ext x
  change f (u x) = u (f x)
  simpa only [LinearEquiv.symm_apply_apply] using (hu f (u x)).symm

/-- Restriction of every commuting operator is literal on vectors; its products
and powers are preserved by the already constructed unital restriction hom. -/
def restrictionHom :
    IdempotentRangeRestrictionR2.commutingOperators
      (rationalImage n eA ρ α i j).toLinearMap →+*
      Module.End K (LinearMap.range (rationalImage n eA ρ α i j).toLinearMap) :=
  IdempotentRangeRestrictionR2.restrictionHom _

omit [Fintype ι] in
@[simp] theorem restrictionHom_apply
    (T : IdempotentRangeRestrictionR2.commutingOperators
      (rationalImage n eA ρ α i j).toLinearMap)
    (x : LinearMap.range (rationalImage n eA ρ α i j).toLinearMap) :
    (restrictionHom n eA ρ α i j T x).val = T.val x.val := rfl

end Operators
end Feit.RationalHeckeCornerR2
