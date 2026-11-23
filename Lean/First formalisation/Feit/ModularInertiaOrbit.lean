import Feit.ModularInertiaComponent

/-!
# Actual isotypic orbit decomposition and the inertia simplicity criterion

All normal isotypic components are literal ambient translates of the chosen
component. Their sum is direct. A nonzero normal submodule of one component
which is stable under inertia must already equal that component.
-/

noncomputable section
namespace Feit.ModularInertiaOrbit

open Feit.NormalSubmoduleConjugation Feit.ModularInertiaComponent

variable {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
  (N : Subgroup G) [N.Normal] (σ : Representation K G V)
  [Representation.IsIrreducible σ]
  (S : Submodule (MonoidAlgebra K N) (NormalModule N σ))
  [IsSimpleModule (MonoidAlgebra K N) S]

omit [Representation.IsIrreducible σ] in
theorem conjugate_component_mem (g : G) :
    conjugate N σ g (component N σ S) ∈
      isotypicComponents (MonoidAlgebra K N) (NormalModule N σ) := by
  rw [conjugate_component]
  exact ⟨conjugate N σ g S, conjugate_simple N σ g S, rfl⟩

/-- There are no other normal isotypic components beyond the actual translates. -/
theorem component_orbit_range :
    Set.range (fun g : G => conjugate N σ g (component N σ S)) =
      isotypicComponents (MonoidAlgebra K N) (NormalModule N σ) := by
  ext C
  constructor
  · rintro ⟨g, rfl⟩
    exact conjugate_component_mem N σ S g
  · rintro ⟨T, hT, rfl⟩
    let : IsSimpleModule (MonoidAlgebra K N) T := hT
    obtain ⟨g, ⟨e⟩⟩ :=
      Feit.ModularCliffordRestriction.simple_constituents_conjugate N σ S T
    refine ⟨g, ?_⟩
    change conjugate N σ g (component N σ S) = component N σ T
    rw [conjugate_component]
    exact e.symm.isotypicComponent_eq

/-- The genuine direct sum of the normal isotypic components is the whole module. -/
def isotypicDirectSumEquiv [FiniteDimensional K V] :
    (Π₀ C : isotypicComponents (MonoidAlgebra K N) (NormalModule N σ), C) ≃ₗ[MonoidAlgebra K N]
      NormalModule N σ := by
  classical
  let : IsSemisimpleModule (MonoidAlgebra K N) (NormalModule N σ) :=
    Feit.ModularCliffordRestriction.restriction_semisimple N σ
  exact ((sSupIndep_iff _).mp (sSupIndep_isotypicComponents _ _)).linearEquiv
    ((sSup_eq_iSup' _).symm.trans (sSup_isotypicComponents _ _))

/-- Simplicity criterion for the actual inertia action on one component. -/
theorem eq_component_of_inertia_stable
    (T : Submodule (MonoidAlgebra K N) (NormalModule N σ))
    (hle : T ≤ component N σ S) (hne : T ≠ ⊥)
    (hstable : ∀ g ∈ inertia N σ S, conjugate N σ g T = T) :
    T = component N σ S := by
  let C := component N σ S
  let D := sSup (isotypicComponents (MonoidAlgebra K N) (NormalModule N σ) \ {C})
  have hC : C ∈ isotypicComponents (MonoidAlgebra K N) (NormalModule N σ) :=
    ⟨S, inferInstance, rfl⟩
  have hdis : Disjoint C D := sSupIndep_isotypicComponents _ _ hC
  have hsum : orbitSum N σ T ≤ T ⊔ D := by
    apply iSup_le
    intro g
    by_cases hg : g ∈ inertia N σ S
    · rw [hstable g hg]
      exact le_sup_left
    · apply le_trans (conjugate_mono N σ g hle)
      apply le_trans _ le_sup_right
      exact le_sSup ⟨conjugate_component_mem N σ S g, hg⟩
  rw [orbitSum_eq_top N σ T hne] at hsum
  have htop : T ⊔ D = ⊤ := top_le_iff.mp hsum
  symm
  calc
    C = (T ⊔ D) ⊓ C := by rw [htop]; simp
    _ = T ⊔ (D ⊓ C) := sup_inf_assoc_of_le D hle
    _ = T := by rw [hdis.symm.eq_bot]; simp

end Feit.ModularInertiaOrbit
