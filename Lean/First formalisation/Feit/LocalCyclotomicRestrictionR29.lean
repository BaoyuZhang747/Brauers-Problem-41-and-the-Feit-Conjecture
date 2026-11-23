import Feit.CyclotomicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Compatible local restriction of cyclotomic automorphisms

The coefficient field `K` is an arbitrary intermediate field of `ℂ / ℚ`.
The cyclotomic embedding is extended over its actual intersection with `K`.
Restriction then uses the normality of the cyclotomic closure. No identification
of an algebraic closure of a completion with `ℂ` is required.
-/

noncomputable section

namespace Feit.LocalCyclotomicRestrictionR29

universe u v w

variable {Ω : Type u} [Field Ω] [Algebra ℚ Ω]

/-- Extend the prescribed coefficient embedding over the literal intersection. -/
theorem exists_compatible_embedding [IsAlgClosed Ω]
    (K : IntermediateField ℚ ℂ) (iK : K →ₐ[ℚ] Ω) :
    ∃ j : cyclotomicClosure →ₐ[ℚ] Ω,
      ∀ (z : cyclotomicClosure) (hz : (z : ℂ) ∈ K),
        j z = iK ⟨z, hz⟩ := by
  let I : IntermediateField ℚ ℂ := K ⊓ cyclotomicClosure
  let iC : I →ₐ[ℚ] cyclotomicClosure := IntermediateField.inclusion inf_le_right
  let iI : I →ₐ[ℚ] Ω := iK.comp (IntermediateField.inclusion inf_le_left)
  letI : Algebra I cyclotomicClosure := iC.toAlgebra
  letI : IsScalarTower ℚ I cyclotomicClosure := IsScalarTower.of_algHom iC
  letI : Algebra I Ω := iI.toAlgebra
  letI : IsScalarTower ℚ I Ω := IsScalarTower.of_algHom iI
  letI : Algebra.IsAlgebraic I cyclotomicClosure :=
    Algebra.IsAlgebraic.tower_top (K := ℚ) (L := I)
  let jI : cyclotomicClosure →ₐ[I] Ω := IsAlgClosed.lift
  refine ⟨jI.restrictScalars ℚ, ?_⟩
  intro z hz
  let x : I := ⟨z, hz, z.property⟩
  change jI (algebraMap I cyclotomicClosure x) = algebraMap I Ω x
  exact jI.commutes x

/-- Restriction along the chosen embedding, as an actual group homomorphism. -/
def restriction (j : cyclotomicClosure →ₐ[ℚ] Ω) :
    (Ω ≃ₐ[ℚ] Ω) →* (cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) := by
  letI : Algebra cyclotomicClosure Ω := j.toAlgebra
  letI : IsScalarTower ℚ cyclotomicClosure Ω := IsScalarTower.of_algHom j
  exact AlgEquiv.restrictNormalHom cyclotomicClosure

theorem restriction_commutes (j : cyclotomicClosure →ₐ[ℚ] Ω)
    (σ : Ω ≃ₐ[ℚ] Ω) (z : cyclotomicClosure) :
    j (restriction j σ z) = σ (j z) := by
  letI : Algebra cyclotomicClosure Ω := j.toAlgebra
  letI : IsScalarTower ℚ cyclotomicClosure Ω := IsScalarTower.of_algHom j
  exact AlgEquiv.restrictNormal_commutes σ cyclotomicClosure z

variable {Kv : Type v} [Field Kv] [Algebra ℚ Kv] [Algebra Kv Ω]
  [IsScalarTower ℚ Kv Ω]

/-- The local coefficient group maps to its genuine cyclotomic restriction. -/
def localRestriction (j : cyclotomicClosure →ₐ[ℚ] Ω) :
    (Ω ≃ₐ[Kv] Ω) →* (cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) :=
  (restriction j).comp (AlgEquiv.restrictScalarsHom ℚ)

theorem localRestriction_commutes (j : cyclotomicClosure →ₐ[ℚ] Ω)
    (σ : Ω ≃ₐ[Kv] Ω) (z : cyclotomicClosure) :
    j (localRestriction (Kv := Kv) j σ z) = σ (j z) :=
  restriction_commutes j (σ.restrictScalars ℚ) z

/-- Compatibility with the actual completion embedding can always be chosen. -/
theorem exists_local_compatible_embedding [IsAlgClosed Ω]
    (K : IntermediateField ℚ ℂ) (iK : K →ₐ[ℚ] Kv) :
    ∃ j : cyclotomicClosure →ₐ[ℚ] Ω,
      ∀ (z : cyclotomicClosure) (hz : (z : ℂ) ∈ K),
        j z = algebraMap Kv Ω (iK ⟨z, hz⟩) :=
  exists_compatible_embedding K ((IsScalarTower.toAlgHom ℚ Kv Ω).comp iK)

theorem localRestriction_fixes (K : IntermediateField ℚ ℂ)
    (iK : K →ₐ[ℚ] Kv) (j : cyclotomicClosure →ₐ[ℚ] Ω)
    (hcompat : ∀ (z : cyclotomicClosure) (hz : (z : ℂ) ∈ K),
      j z = algebraMap Kv Ω (iK ⟨z, hz⟩))
    (σ : Ω ≃ₐ[Kv] Ω) (z : cyclotomicClosure) (hz : (z : ℂ) ∈ K) :
    localRestriction (Kv := Kv) j σ z = z := by
  apply j.injective
  calc
    j (localRestriction (Kv := Kv) j σ z) = σ (j z) :=
      localRestriction_commutes j σ z
    _ = σ (algebraMap Kv Ω (iK ⟨z, hz⟩)) := congrArg σ (hcompat z hz)
    _ = algebraMap Kv Ω (iK ⟨z, hz⟩) := σ.commutes _
    _ = j z := (hcompat z hz).symm

/-- Character fixedness follows from the original value-field inclusion in `K`. -/
theorem localRestriction_fixes_character {G : Type w} (χ : G → ℂ)
    (K : IntermediateField ℚ ℂ) (hχK : characterField χ ≤ K)
    (hχC : characterField χ ≤ cyclotomicClosure)
    (iK : K →ₐ[ℚ] Kv) (j : cyclotomicClosure →ₐ[ℚ] Ω)
    (hcompat : ∀ (z : cyclotomicClosure) (hz : (z : ℂ) ∈ K),
      j z = algebraMap Kv Ω (iK ⟨z, hz⟩))
    (σ : Ω ≃ₐ[Kv] Ω) (g : G) :
    localRestriction (Kv := Kv) j σ (characterInField χ hχC g) =
      characterInField χ hχC g :=
  localRestriction_fixes K iK j hcompat σ _ (hχK (mem_characterField χ g))

/-- The local and cyclotomic coefficient ratios are the same through `j`. -/
theorem localRestriction_ratio (j : cyclotomicClosure →ₐ[ℚ] Ω)
    (σ : Ω ≃ₐ[Kv] Ω) (α : cyclotomicClosure) :
    j (localRestriction (Kv := Kv) j σ α / α) = σ (j α) / j α := by
  rw [map_div₀, localRestriction_commutes]

end Feit.LocalCyclotomicRestrictionR29
