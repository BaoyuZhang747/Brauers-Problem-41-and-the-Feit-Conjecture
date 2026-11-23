import Feit.ModularInertiaOrbit

/-!
# Simplicity of the genuine inertia representation

An inertia subrepresentation is embedded back into the original module.
The normal-submodule simplicity criterion then forces it to fill the chosen
isotypic component. This constructs the simple inertia correspondent.
-/

noncomputable section
namespace Feit.ModularInertiaSimplicity

open Feit.NormalSubmoduleConjugation Feit.ModularInertiaComponent

variable {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
  (N : Subgroup G) [N.Normal] (σ : Representation K G V)
  (S : Submodule (MonoidAlgebra K N) (NormalModule N σ))

set_option backward.isDefEq.respectTransparency false in
/-- The literal image in the original normal restriction. -/
def ambientSubmodule (A : Subrepresentation (representation N σ S)) :
    Submodule (MonoidAlgebra K N) (NormalModule N σ) :=
  (show Subrepresentation (σ.comp N.subtype) from
    { toSubmodule := A.toSubmodule.map (componentSubrepresentation N σ S).toSubmodule.subtype
      apply_mem_toSubmodule n := by
        rintro v ⟨x, hx, rfl⟩
        let h : inertia N σ S := ⟨n, normal_le_inertia N σ S n.property⟩
        exact ⟨representation N σ S h x, A.apply_mem_toSubmodule h hx, rfl⟩ }).asSubmodule

theorem ambientSubmodule_le (A : Subrepresentation (representation N σ S)) :
    ambientSubmodule N σ S A ≤ component N σ S := by
  rintro v ⟨x, _, rfl⟩
  exact x.property

theorem ambientSubmodule_stable (A : Subrepresentation (representation N σ S))
    (g : G) (hg : g ∈ inertia N σ S) :
    conjugate N σ g (ambientSubmodule N σ S A) = ambientSubmodule N σ S A := by
  let h : inertia N σ S := ⟨g, hg⟩
  ext v
  constructor
  · rintro ⟨w, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨representation N σ S h x, A.apply_mem_toSubmodule h hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨σ g⁻¹ x.val,
      ⟨representation N σ S h⁻¹ x, A.apply_mem_toSubmodule h⁻¹ hx, rfl⟩, ?_⟩
    exact congrArg (fun B : Module.End K V => B x.val)
      (show σ g * σ g⁻¹ = 1 by rw [← map_mul, mul_inv_cancel, map_one])

theorem ambientSubmodule_ne_bot (A : Subrepresentation (representation N σ S)) (hA : A ≠ ⊥) :
    ambientSubmodule N σ S A ≠ ⊥ := by
  intro h
  apply hA
  apply bot_unique
  intro x hx
  have hm : x.val ∈ ambientSubmodule N σ S A := ⟨x, hx, rfl⟩
  rw [h] at hm
  exact Subtype.ext hm

theorem eq_top_of_ambientSubmodule_eq (A : Subrepresentation (representation N σ S))
    (h : ambientSubmodule N σ S A = component N σ S) : A = ⊤ := by
  apply top_unique
  intro x _
  have hm : x.val ∈ ambientSubmodule N σ S A := h ▸ x.property
  obtain ⟨y, hy, he⟩ := hm
  have hxy : y = x := Subtype.ext he
  exact hxy ▸ hy

/-- The actual inertia representation is simple, over every field. -/
theorem representation_irreducible [Representation.IsIrreducible σ]
    [IsSimpleModule (MonoidAlgebra K N) S] :
    Representation.IsIrreducible (representation N σ S) := by
  have hC : component N σ S ≠ ⊥ := (bot_lt_isotypicComponent S).ne'
  let : Nontrivial (Subrepresentation (representation N σ S)) := by
    refine ⟨⟨⊥, ⊤, ?_⟩⟩
    intro he
    apply hC
    apply bot_unique
    intro v hv
    have hm : (⟨v, hv⟩ : (componentSubrepresentation N σ S).toSubmodule) ∈
        (⊥ : Subrepresentation (representation N σ S)) := by rw [he]; trivial
    exact congrArg Subtype.val hm
  refine ⟨fun A => ?_⟩
  by_cases hA : A = ⊥
  · exact Or.inl hA
  · right
    apply eq_top_of_ambientSubmodule_eq N σ S A
    exact Feit.ModularInertiaOrbit.eq_component_of_inertia_stable N σ S
      (ambientSubmodule N σ S A) (ambientSubmodule_le N σ S A)
      (ambientSubmodule_ne_bot N σ S A hA) (ambientSubmodule_stable N σ S A)

end Feit.ModularInertiaSimplicity
