import Feit.CliffordInertiaCorrespondence

/-!
# Concrete subgroup adapters for inertia correspondents

The published correspondence is applied to the literal inertia subgroup and
transported to a subgroup proved equal to it. Scalar actions and constituents
are actual representation statements. No Mackey or homogeneous-restriction
conclusion is included as a premise of these adapters.
-/

noncomputable section
namespace Feit.CliffordSubgroupCorrespondence

open Feit.PrimitiveHomogeneous Feit.NormalInductionCriterion Feit.CliffordInertia

section Correspondent

variable {G : Type*} [Group G] [Finite G]
  (C H : Subgroup G) [C.Normal] (hCH : C ≤ H)
  (ν : OrdinaryIrreducibleCharacter C)

/-- Apply the source-shaped correspondence to an actual subgroup identified
pointwise with the trace-inertia subgroup. -/
theorem exists_correspondent
    (hClifford : CliffordInertiaCorrespondenceInput (G := G))
    (hH : ∀ g : G, g ∈ H ↔
      ∀ c : C, ν.character (normalConjugation C g c) = ν.character c)
    (χ : OrdinaryIrreducibleCharacter G)
    (hχ : ∃ f : Representation.IntertwiningMap ν.representation
      (χ.representation.comp C.subtype), f ≠ 0) :
    ∃ ψ : OrdinaryIrreducibleCharacter H,
      (∃ f : Representation.IntertwiningMap ν.representation
        (ψ.representation.comp (Subgroup.inclusion hCH)), f ≠ 0) ∧
      χ.character = inducedCharacterFunction H ψ.character ∧
      (∀ φ : OrdinaryIrreducibleCharacter H,
        (∃ f : Representation.IntertwiningMap ν.representation
          (φ.representation.comp (Subgroup.inclusion hCH)), f ≠ 0) →
        χ.character = inducedCharacterFunction H φ.character → φ.character = ψ.character) := by
  have he : H = inertia C ν := Subgroup.ext hH
  subst H
  obtain ⟨D⟩ := hClifford C ν
  obtain ⟨ψ, hψ, hind, hunique, _⟩ := D.exists_unique_correspondent C ν χ hχ
  exact ⟨ψ, hψ, hind, hunique⟩

end Correspondent

section Scalars

variable {G C : Type*} [Group G] [Group C]

/-- A nonzero map from the prescribed linear constituent determines the
actual upper scalar operator along any central homomorphism. -/
theorem scalar_of_central_above
    (j : C →* G) (hj : ∀ c, j c ∈ Subgroup.center G)
    (χ : OrdinaryIrreducibleCharacter G) (ν : OrdinaryIrreducibleCharacter C)
    (hν : ν.degree = 1)
    (hAbove : ∃ f : Representation.IntertwiningMap ν.representation
      (χ.representation.comp j), f ≠ 0) (c : C) :
    χ.representation (j c) = ν.character c • (1 : Module.End ℂ (Fin χ.dimension → ℂ)) := by
  let : Representation.IsIrreducible ν.representation := ν.irreducible
  let : Representation.IsIrreducible χ.representation := χ.irreducible
  obtain ⟨f, hf⟩ := hAbove
  have hinj := (Representation.IsIrreducible.injective_or_eq_zero f).resolve_right hf
  obtain ⟨a, ha⟩ := scalar_linearMap_of_commutes χ.representation
    (χ.representation (j c)) (fun g => by
      change χ.representation (j c) * χ.representation g =
        χ.representation g * χ.representation (j c)
      rw [← map_mul, ← map_mul]
      exact congrArg χ.representation ((Subgroup.mem_center_iff.mp (hj c) g).symm))
  have hs : ν.representation c = a • (1 : Module.End ℂ (Fin ν.dimension → ℂ)) := by
    apply LinearMap.ext
    intro v
    apply hinj
    rw [f.isIntertwining]
    change χ.representation (j c) (f v) = f (a • v)
    rw [ha]
    simp
  have ht := congrArg (LinearMap.trace ℂ (Fin ν.dimension → ℂ)) hs
  change ν.character c = _ at ht
  have hd : ν.dimension = 1 := hν
  have he : ν.character c = a := by
    simpa [hd] using ht
  rw [he]
  exact ha

/-- Scalar action descends through an actual injective constituent map. -/
theorem scalar_on_constituent
    {K : Type*} [Group K] (j : K →* G) (i : C →* K)
    (χ : OrdinaryIrreducibleCharacter G) (β : OrdinaryIrreducibleCharacter K)
    (s : C → ℂ)
    (hs : ∀ c, χ.representation (j (i c)) =
      s c • (1 : Module.End ℂ (Fin χ.dimension → ℂ)))
    (f : Representation.IntertwiningMap β.representation (χ.representation.comp j))
    (hf : f ≠ 0) (c : C) :
    β.representation (i c) = s c • (1 : Module.End ℂ (Fin β.dimension → ℂ)) := by
  let : Representation.IsIrreducible β.representation := β.irreducible
  have hinj := (Representation.IsIrreducible.injective_or_eq_zero f).resolve_right hf
  apply LinearMap.ext
  intro v
  apply hinj
  rw [f.isIntertwining]
  change χ.representation (j (i c)) (f v) = f (s c • v)
  rw [hs]
  simp

/-- A scalar trace restriction is above the actual irreducible scalar
constituent; this proves the required nonzero Hom, rather than assuming it. -/
theorem above_of_scalar [Finite C]
    (j : C →* G) (χ : OrdinaryIrreducibleCharacter G)
    (ν : OrdinaryIrreducibleCharacter C)
    (hs : ∀ c, χ.representation (j c) =
      ν.character c • (1 : Module.End ℂ (Fin χ.dimension → ℂ))) :
    ∃ f : Representation.IntertwiningMap ν.representation (χ.representation.comp j), f ≠ 0 := by
  classical
  let : Fintype C := Fintype.ofFinite C
  have hchar : Representation.character (χ.representation.comp j) =
      fun c => (χ.degree : ℂ) * ν.character c := by
    funext c
    change LinearMap.trace ℂ _ (χ.representation (j c)) = _
    rw [hs]
    simp [mul_comm, OrdinaryIrreducibleCharacter.degree]
  apply (characterInnerProduct_ne_zero_iff_nonzero_intertwiner ν.representation
    (χ.representation.comp j)).mp
  rw [hchar]
  have hscale : characterInnerProduct ν.character
      (fun c => (χ.degree : ℂ) * ν.character c) =
      (χ.degree : ℂ) * characterInnerProduct ν.character ν.character := by
    unfold characterInnerProduct
    simp_rw [mul_assoc, ← Finset.mul_sum]
    ring
  change characterInnerProduct ν.character (fun c => (χ.degree : ℂ) * ν.character c) ≠ 0
  rw [hscale]
  have hself : characterInnerProduct ν.character ν.character = 1 := by
    let : Representation.IsIrreducible ν.representation := ν.irreducible
    change characterInnerProduct ν.representation.character ν.representation.character = 1
    rw [characterInnerProduct_eq_finrank]
    simp only [Representation.IsIrreducible.finrank_intertwiningMap_self, Nat.cast_one]
  rw [hself, mul_one]
  exact Nat.cast_ne_zero.mpr χ.degree_pos.ne'

end Scalars
end Feit.CliffordSubgroupCorrespondence
