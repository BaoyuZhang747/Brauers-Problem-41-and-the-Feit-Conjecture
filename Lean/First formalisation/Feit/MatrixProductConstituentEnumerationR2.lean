import Feit.MatrixProductConstituentRangesR2
import Feit.MatrixProductRangeIrreducibilityR2

/-!
# One actual irreducible constituent per matrix factor

For a genuine matrix-product decomposition of the self-intertwiner algebra,
one standard diagonal idempotent per factor gives all actual constituents,
without repetitions. Simplicity of the ranges is derived from the calculated
scalar corners; coverage follows from the literal matrix-unit identity.
Neither enumeration nor finite-dimensionality of the original space is an input.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Representation

namespace Feit.MatrixProductConstituentEnumerationR2
open StandardMatrixProductCornerR2 MatrixProductRangeIrreducibilityR2
open RepresentationIdempotentCornerR2

variable {K G V ι : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
  [Fintype ι] [DecidableEq ι] (n : ι → Type*)
  [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  (ρ : Representation K G V)
  (φ : MatrixProduct (K := K) n ≃ₐ[K] IntertwiningMap ρ ρ)

/-- The same actual decomposition, in group-algebra module coordinates. -/
def moduleDecomposition : MatrixProduct (K := K) n ≃+*
    Module.End (MonoidAlgebra K G) ρ.asModule :=
  φ.toRingEquiv.trans (IntertwiningMap.equivAlgEnd ρ).toRingEquiv

/-- Actual inclusion of the selected range into the original representation. -/
def rangeInclusion (i : ι) (j : n i) :
    IntertwiningMap (rangeRepresentation ρ (imageIdempotent n ρ φ i j)) ρ where
  toLinearMap := rangeEmbedding ρ (imageIdempotent n ρ φ i j)
  isIntertwining' g := by
    ext x
    exact rangeEmbedding_action ρ (imageIdempotent n ρ φ i j) g x

theorem rangeInclusion_ne_zero (i : ι) (j : n i) : rangeInclusion n ρ φ i j ≠ 0 := by
  let : Nontrivial (Range ρ (imageIdempotent n ρ φ i j)) :=
    range_nontrivial ρ _ (imageIdempotent_ne_zero n ρ φ i j)
  obtain ⟨x, hx⟩ := exists_ne (0 : Range ρ (imageIdempotent n ρ φ i j))
  intro hz
  apply hx
  apply rangeEmbedding_injective ρ (imageIdempotent n ρ φ i j)
  have h := congrArg (fun f => f x) hz
  simpa only [rangeInclusion, IntertwiningMap.coe_mk, IntertwiningMap.coe_zero,
    Pi.zero_apply, map_zero] using h

variable (j₀ : ∀ i, n i)

/-- All genuine intertwiners between chosen ranges in distinct factors vanish. -/
theorem distinct_range_intertwiner_eq_zero (i i' : ι) (h : i ≠ i')
    (f : IntertwiningMap (rangeRepresentation ρ (imageIdempotent n ρ φ i (j₀ i)))
      (rangeRepresentation ρ (imageIdempotent n ρ φ i' (j₀ i')))) : f = 0 := by
  let E := GroupAlgebraRepresentation.moduleEquiv (K := K) (G := G)
    (M := Range ρ (imageIdempotent n ρ φ i (j₀ i)))
  let F := GroupAlgebraRepresentation.moduleEquiv (K := K) (G := G)
    (M := Range ρ (imageIdempotent n ρ φ i' (j₀ i')))
  let g := F.toLinearMap.comp
    ((IntertwiningMap.equivLinearMapAsModule _ _ f).comp E.symm.toLinearMap)
  have hg := MatrixProductConstituentRangesR2.chosen_rangeHom_eq_zero
    n (moduleDecomposition n ρ φ) j₀ i i' h g
  ext x
  exact congrArg Subtype.val (LinearMap.congr_fun hg x)

/-- Distinct factors give nonisomorphic actual range representations. -/
theorem distinct_ranges_not_equivalent (i i' : ι) (h : i ≠ i') :
    ¬ Nonempty (Representation.Equiv
      (rangeRepresentation ρ (imageIdempotent n ρ φ i (j₀ i)))
      (rangeRepresentation ρ (imageIdempotent n ρ φ i' (j₀ i')))) := by
  rintro ⟨e⟩
  let : Nontrivial (Range ρ (imageIdempotent n ρ φ i (j₀ i))) :=
    range_nontrivial ρ _ (imageIdempotent_ne_zero n ρ φ i (j₀ i))
  obtain ⟨x, hx⟩ := exists_ne (0 : Range ρ (imageIdempotent n ρ φ i (j₀ i)))
  have hz := distinct_range_intertwiner_eq_zero n ρ φ j₀ i i' h e.toIntertwiningMap
  apply hx
  apply e.injective
  simpa only [Representation.Equiv.toLinearEquiv_apply,
    Representation.Equiv.coe_toIntertwiningMap, map_zero,
    IntertwiningMap.coe_zero, Pi.zero_apply] using
    congrArg (fun f : IntertwiningMap _ _ => f x) hz

variable [CharZero K] [Finite G]

/-- Original-field simplicity is derived from the same calculated scalar
corner used in the absolute-irreducibility theorem. -/
theorem range_irreducible (i : ι) (j : n i) :
    Representation.IsIrreducible (rangeRepresentation ρ (imageIdempotent n ρ φ i j)) := by
  let : NeZero (Nat.card G : K) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  let : Nontrivial (Range ρ (imageIdempotent n ρ φ i j)) :=
    range_nontrivial ρ _ (imageIdempotent_ne_zero n ρ φ i j)
  exact ScalarEndomorphismAbsoluteIrreducibilityR2.irreducible_of_scalar_endomorphisms
    _ (range_scalar_endomorphisms n ρ φ i j)

/-- Every actual irreducible constituent of the original representation is
one of the chosen ranges. The nonzero intertwiner is the literal meaning of
being a constituent; no prior decomposition is supplied. -/
theorem exists_equivalent_range {W : Type*} [AddCommGroup W] [Module K W]
    (τ : Representation K G W) [Representation.IsIrreducible τ]
    (f : IntertwiningMap τ ρ) (hf : f ≠ 0) :
    ∃ i, Nonempty (Representation.Equiv τ
      (rangeRepresentation ρ (imageIdempotent n ρ φ i (j₀ i)))) := by
  have hs (i : ι) : IsSimpleModule (MonoidAlgebra K G)
      (LinearMap.range (moduleDecomposition n ρ φ (standardIdempotent n i (j₀ i)))) := by
    let := range_irreducible n ρ φ i (j₀ i)
    exact IsSimpleModule.congr (GroupAlgebraRepresentation.moduleEquiv (K := K) (G := G)
      (M := Range ρ (imageIdempotent n ρ φ i (j₀ i)))).symm
  have hf' : IntertwiningMap.equivLinearMapAsModule τ ρ f ≠ 0 := by
    intro hz
    apply hf
    exact (IntertwiningMap.equivLinearMapAsModule τ ρ).injective
      (hz.trans (map_zero _).symm)
  obtain ⟨i, ⟨e⟩⟩ := MatrixProductConstituentRangesR2.exists_range_equiv
    n (moduleDecomposition n ρ φ) j₀ hs (IntertwiningMap.equivLinearMapAsModule τ ρ f) hf'
  let E := e.trans (GroupAlgebraRepresentation.moduleEquiv (K := K) (G := G)
    (M := Range ρ (imageIdempotent n ρ φ i (j₀ i)))).symm
  let t := (IntertwiningMap.equivLinearMapAsModule τ
    (rangeRepresentation ρ (imageIdempotent n ρ φ i (j₀ i)))).symm E.toLinearMap
  exact ⟨i, ⟨t.ofBijective E.bijective⟩⟩

/-- The chosen factor is unique because cross-factor Hom vanishes. -/
theorem existsUnique_equivalent_range {W : Type*} [AddCommGroup W] [Module K W]
    (τ : Representation K G W) [Representation.IsIrreducible τ]
    (f : IntertwiningMap τ ρ) (hf : f ≠ 0) :
    ∃! i, Nonempty (Representation.Equiv τ
      (rangeRepresentation ρ (imageIdempotent n ρ φ i (j₀ i)))) := by
  obtain ⟨i, hi⟩ := exists_equivalent_range n ρ φ j₀ τ f hf
  refine ⟨i, hi, ?_⟩
  intro i' hi'
  by_contra h
  exact distinct_ranges_not_equivalent n ρ φ j₀ i' i h
    ⟨hi'.some.symm.trans hi.some⟩

end Feit.MatrixProductConstituentEnumerationR2
