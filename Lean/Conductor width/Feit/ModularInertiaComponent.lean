import Feit.NormalConstituentTransport

/-!
# The actual modular inertia subgroup and its component

The stabilizer is defined by equality of literal isotypic submodules. For a
simple constituent this is exactly stabilizing its normal-module isomorphism
class. Its action on the component is the restriction of the given ambient
representation. No Clifford correspondence is an input.
-/

noncomputable section
namespace Feit.ModularInertiaComponent

open Feit.NormalSubmoduleConjugation Feit.NormalConstituentTransport

variable {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
  (N : Subgroup G) [N.Normal] (σ : Representation K G V)

abbrev component (S : Submodule (MonoidAlgebra K N) (NormalModule N σ)) :=
  isotypicComponent (MonoidAlgebra K N) (NormalModule N σ) S

theorem conjugate_component_le (g : G)
    (S : Submodule (MonoidAlgebra K N) (NormalModule N σ)) :
    conjugate N σ g (component N σ S) ≤ component N σ (conjugate N σ g S) := by
  change (conjugateOrderIso N σ g) (sSup {T | Nonempty (T ≃ₗ[MonoidAlgebra K N] S)}) ≤ _
  rw [map_sSup]
  apply sSup_le
  rintro _ ⟨T, ⟨e⟩, rfl⟩
  exact le_sSup ⟨conjugateEquiv N σ g e⟩

theorem conjugate_component (g : G)
    (S : Submodule (MonoidAlgebra K N) (NormalModule N σ)) :
    conjugate N σ g (component N σ S) = component N σ (conjugate N σ g S) := by
  apply le_antisymm (conjugate_component_le N σ g S)
  have h := conjugate_mono N σ g
    (conjugate_component_le N σ g⁻¹ (conjugate N σ g S))
  simpa only [← conjugate_mul, mul_inv_cancel, inv_mul_cancel, conjugate_one] using h

/-- The actual stabilizer of the prescribed normal constituent's isotypic component. -/
def inertia (S : Submodule (MonoidAlgebra K N) (NormalModule N σ)) : Subgroup G where
  carrier := {g | conjugate N σ g (component N σ S) = component N σ S}
  one_mem' := conjugate_one N σ _
  mul_mem' := by
    intro g h hg hh
    change conjugate N σ (g * h) (component N σ S) = component N σ S
    rw [conjugate_mul, hh, hg]
  inv_mem' := by
    intro g hg
    change conjugate N σ g⁻¹ (component N σ S) = component N σ S
    have h := congrArg (conjugate N σ g⁻¹) hg
    simpa only [← conjugate_mul, inv_mul_cancel, conjugate_one] using h.symm

theorem mem_inertia_iff (S : Submodule (MonoidAlgebra K N) (NormalModule N σ))
    [IsSimpleModule (MonoidAlgebra K N) S] (g : G) :
    g ∈ inertia N σ S ↔ Nonempty (conjugate N σ g S ≃ₗ[MonoidAlgebra K N] S) := by
  change conjugate N σ g (component N σ S) = component N σ S ↔ _
  rw [conjugate_component]
  constructor
  · intro h
    let : IsSimpleModule (MonoidAlgebra K N) (conjugate N σ g S) :=
      conjugate_simple N σ g S
    apply isIsotypicOfType_submodule_iff.mp
      (IsIsotypicOfType.isotypicComponent (MonoidAlgebra K N) (NormalModule N σ) S)
    exact (conjugate N σ g S).le_isotypicComponent.trans_eq h
  · rintro ⟨e⟩
    exact e.isotypicComponent_eq

theorem conjugate_normal (n : N)
    (S : Submodule (MonoidAlgebra K N) (NormalModule N σ)) :
    conjugate N σ n S = S := by
  ext v
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact (Subrepresentation.ofSubmodule' S).apply_mem_toSubmodule n hw
  · intro hv
    refine ⟨σ (n⁻¹ : N) v,
      (Subrepresentation.ofSubmodule' S).apply_mem_toSubmodule n⁻¹ hv, ?_⟩
    exact congrArg (fun A : Module.End K V => A v)
      (show σ (n : G) * σ (n : G)⁻¹ = 1 by rw [← map_mul, mul_inv_cancel, map_one])

theorem normal_le_inertia (S : Submodule (MonoidAlgebra K N) (NormalModule N σ)) :
    N ≤ inertia N σ S := by
  intro n hn
  exact conjugate_normal N σ ⟨n, hn⟩ _

set_option backward.isDefEq.respectTransparency false in
/-- The component is literally stable under its inertia subgroup. -/
def componentSubrepresentation
    (S : Submodule (MonoidAlgebra K N) (NormalModule N σ)) :
    Subrepresentation (σ.comp (inertia N σ S).subtype) where
  toSubmodule := (Subrepresentation.ofSubmodule' (component N σ S)).toSubmodule
  apply_mem_toSubmodule g v hv := by
    have hm : σ (g : G) v ∈ conjugate N σ g (component N σ S) := ⟨v, hv, rfl⟩
    rw [g.property] at hm
    exact hm

/-- The actual inertia action on the isotypic component. -/
abbrev representation (S : Submodule (MonoidAlgebra K N) (NormalModule N σ)) :=
  (componentSubrepresentation N σ S).toRepresentation

end Feit.ModularInertiaComponent
