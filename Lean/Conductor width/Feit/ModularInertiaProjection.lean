import Feit.ModularInertiaOrbit

/-!
# The canonical projection onto one inertia component

The complementary sum consists of all other actual normal isotypic components.
It is stable under inertia, so projection onto the chosen component intertwines
the actual inertia action. No averaging or division by group order is used.
-/

noncomputable section
namespace Feit.ModularInertiaProjection

open Feit.NormalSubmoduleConjugation Feit.ModularInertiaComponent

variable {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
  (N : Subgroup G) [N.Normal] (σ : Representation K G V)
  [Representation.IsIrreducible σ]
  (S : Submodule (MonoidAlgebra K N) (NormalModule N σ))
  [IsSimpleModule (MonoidAlgebra K N) S]

def otherComponents : Submodule (MonoidAlgebra K N) (NormalModule N σ) :=
  sSup (isotypicComponents (MonoidAlgebra K N) (NormalModule N σ) \ {component N σ S})

theorem component_isCompl : IsCompl (component N σ S) (otherComponents N σ S) := by
  have hdis : Disjoint (component N σ S) (otherComponents N σ S) :=
    sSupIndep_isotypicComponents _ _ ⟨S, inferInstance, rfl⟩
  refine ⟨hdis, codisjoint_iff.mpr ?_⟩
  apply top_unique
  rw [← orbitSum_eq_top N σ (component N σ S) (bot_lt_isotypicComponent S).ne']
  apply iSup_le
  intro g
  by_cases hg : g ∈ inertia N σ S
  · change conjugate N σ g (component N σ S) = component N σ S at hg
    rw [hg]
    exact le_sup_left
  · apply le_trans (show conjugate N σ g (component N σ S) ≤ otherComponents N σ S from
      le_sSup ⟨Feit.ModularInertiaOrbit.conjugate_component_mem N σ S g, hg⟩)
    exact le_sup_right

omit [Representation.IsIrreducible σ] in
theorem conjugate_mem_components (g : G)
    {C : Submodule (MonoidAlgebra K N) (NormalModule N σ)}
    (hC : C ∈ isotypicComponents (MonoidAlgebra K N) (NormalModule N σ)) :
    conjugate N σ g C ∈ isotypicComponents (MonoidAlgebra K N) (NormalModule N σ) := by
  obtain ⟨T, hT, rfl⟩ := hC
  let : IsSimpleModule (MonoidAlgebra K N) T := hT
  exact Feit.ModularInertiaOrbit.conjugate_component_mem N σ T g

omit [Representation.IsIrreducible σ] [IsSimpleModule (MonoidAlgebra K N) S] in
theorem otherComponents_stable (g : G) (hg : g ∈ inertia N σ S) :
    conjugate N σ g (otherComponents N σ S) ≤ otherComponents N σ S := by
  change (conjugateOrderIso N σ g) (sSup _) ≤ _
  rw [map_sSup]
  apply sSup_le
  rintro _ ⟨C, ⟨hC, hne⟩, rfl⟩
  apply le_sSup
  refine ⟨conjugate_mem_components N σ g hC, ?_⟩
  intro he
  apply hne
  apply (conjugateOrderIso N σ g).injective
  exact he.trans hg.symm

/-- Projection is defined by the actual direct decomposition. -/
def projection : NormalModule N σ →ₗ[MonoidAlgebra K N] component N σ S :=
  (component N σ S).projectionOnto (otherComponents N σ S) (component_isCompl N σ S)

theorem projection_left (v : NormalModule N σ) (hv : v ∈ component N σ S) :
    projection N σ S v = ⟨v, hv⟩ :=
  Submodule.projectionOnto_apply_of_mem_left (component_isCompl N σ S) hv

theorem projection_right (v : NormalModule N σ) (hv : v ∈ otherComponents N σ S) :
    projection N σ S v = 0 :=
  (Submodule.projectionOnto_apply_eq_zero_iff (component_isCompl N σ S)).mpr hv

end Feit.ModularInertiaProjection
