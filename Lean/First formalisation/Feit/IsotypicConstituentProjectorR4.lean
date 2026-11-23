import Feit.SourceSelectorSubspaceR2

/-!
# Actual constituent maps identify multiplicity-one projector ranges

An injective representation intertwiner restricts to the literal eta-projector
ranges. Actual multiplicity one makes this map an equivalence, and consequently
identifies the two constructed lower characters. For an irreducible source,
injectivity follows from a nonzero constituent map. This justifies replacing
the selected constituent by the ambient restricted representation in its
projector formula; no equality of desired character values is assumed.
-/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false

namespace Feit.IsotypicConstituentProjectorR4
open Representation IsotypicStabilizerTraceR2 SourceSelectorCoverR2

variable {A V W : Type} [Group A] [Finite A]
    [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ A V) (τ : Representation ℂ A W)
    (U : Subgroup A) (η : Irr U) (f : IntertwiningMap ρ τ)

local instance : Fintype U := Fintype.ofFinite U

theorem projector_natural :
    (projector τ U η).comp f.toLinearMap = f.toLinearMap.comp (projector ρ U η) := by
  let fU : IntertwiningMap (ρ.comp U.subtype) (τ.comp U.subtype) :=
    { toLinearMap := f.toLinearMap
      isIntertwining' u := f.isIntertwining' u.val }
  exact IsotypicCharacterProjectorR2.operator_natural η.realization.representation
    (ρ.comp U.subtype) (τ.comp U.subtype) fU

theorem map_mem_space {v : V} (hv : v ∈ space ρ U η) : f v ∈ space τ U η := by
  obtain ⟨w, rfl⟩ := hv
  exact ⟨f w, LinearMap.congr_fun (projector_natural ρ τ U η f) w⟩

/-- The map is the restriction of the original constituent intertwiner. -/
def rangeMap : IntertwiningMap (representation ρ U η) (representation τ U η) where
  toLinearMap := (f.toLinearMap.comp (space ρ U η).subtype).codRestrict
    (space τ U η) (fun v => map_mem_space ρ τ U η f v.property)
  isIntertwining' y := by
    ext v
    exact IntertwiningMap.isIntertwining ρ τ f (inclusion U η y) v.val

@[simp] theorem rangeMap_apply_val (v : space ρ U η) :
    (rangeMap ρ τ U η f v).val = f v.val := rfl

theorem rangeMap_injective (hf : Function.Injective f) :
    Function.Injective (rangeMap ρ τ U η f) := by
  intro v w h
  apply Subtype.ext
  exact hf (congrArg Subtype.val h)

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

def rangeEquiv (hf : Function.Injective f)
    (hρ : characterInnerProduct (η : U → ℂ) (ρ.character ∘ U.subtype) = 1)
    (hτ : characterInnerProduct (η : U → ℂ) (τ.character ∘ U.subtype) = 1) :
    Representation.Equiv (representation ρ U η) (representation τ U η) := by
  have hd : Module.finrank ℂ (space ρ U η) = Module.finrank ℂ (space τ U η) := by
    rw [finrank_space ρ U η hρ, finrank_space τ U η hτ]
  exact (rangeMap ρ τ U η f).ofBijective
    ⟨rangeMap_injective ρ τ U η f hf,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp
        (rangeMap_injective ρ τ U η f hf)⟩

theorem beta_eq (hf : Function.Injective f)
    (hρ : characterInnerProduct (η : U → ℂ) (ρ.character ∘ U.subtype) = 1)
    (hτ : characterInnerProduct (η : U → ℂ) (τ.character ∘ U.subtype) = 1) :
    beta ρ U η hρ = beta τ U η hτ := by
  apply Irr.ext
  intro m
  rw [beta_apply, beta_apply]
  exact congrFun (Representation.char_iso (rangeEquiv ρ τ U η f hf hρ hτ))
    ((stabilizerEquivOriginal U η).symm m)

/-- Injectivity is derived for a genuine nonzero constituent map. -/
theorem beta_eq_of_nonzero [IsIrreducible ρ] (hf : f ≠ 0)
    (hρ : characterInnerProduct (η : U → ℂ) (ρ.character ∘ U.subtype) = 1)
    (hτ : characterInnerProduct (η : U → ℂ) (τ.character ∘ U.subtype) = 1) :
    beta ρ U η hρ = beta τ U η hτ :=
  beta_eq ρ τ U η f ((IsIrreducible.injective_or_eq_zero f).resolve_right hf) hρ hτ

end Feit.IsotypicConstituentProjectorR4
