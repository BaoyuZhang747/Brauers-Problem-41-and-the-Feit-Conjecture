import Feit.NormalSubmoduleConjugation
import Mathlib.RingTheory.Artinian.Module

/-!
# The normal-restriction part of modular Clifford theory

For a finite-dimensional simple ambient representation, finite-dimensional
Artinianity supplies a simple normal-subgroup submodule. Its actual conjugates
remain simple and span the whole representation. Consequently the restriction
is semisimple, and all its simple constituent module classes are conjugate.
The proof works over every field and uses no Maschke hypothesis.

This is the normal-constituent stage behind `parts/two_prime_extensions.tex`,
lines 60--67. Construction of the inertia-group correspondent and its actual
induction to the ambient group remains separate.
-/

noncomputable section
namespace Feit.ModularCliffordRestriction

open Feit.NormalSubmoduleConjugation

variable {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
  (N : Subgroup G) [N.Normal] (σ : Representation K G V)
  [Representation.IsIrreducible σ]

omit [N.Normal] in
/-- Artinianity of the actual normal restriction supplies a simple submodule. -/
theorem exists_simple_normal_submodule [FiniteDimensional K V] :
    ∃ S : Submodule (MonoidAlgebra K N) (NormalModule N σ),
      IsSimpleModule (MonoidAlgebra K N) S := by
  let : Nontrivial σ.asModule := IsSimpleModule.nontrivial (MonoidAlgebra K G) σ.asModule
  let : Nontrivial V := σ.asModuleEquiv.symm.toEquiv.nontrivial
  let : Nontrivial (NormalModule N σ) :=
    (Representation.asModuleEquiv (σ.comp N.subtype)).toEquiv.nontrivial
  let : IsArtinian (MonoidAlgebra K N) (NormalModule N σ) :=
    isArtinian_of_tower K inferInstance
  obtain ⟨S, hS⟩ := IsAtomic.exists_atom
    (Submodule (MonoidAlgebra K N) (NormalModule N σ))
  exact ⟨S, isSimpleModule_iff_isAtom.mpr hS⟩

/-- A simple ambient representation restricts semisimply to a normal subgroup,
without any restriction on the characteristic or group order. -/
theorem restriction_semisimple [FiniteDimensional K V] :
    IsSemisimpleModule (MonoidAlgebra K N) (NormalModule N σ) := by
  obtain ⟨S, hS⟩ := exists_simple_normal_submodule N σ
  let : IsSimpleModule (MonoidAlgebra K N) S := hS
  apply isSemisimpleModule_of_isSemisimpleModule_submodule'
    (p := fun g : G => conjugate N σ g S)
  · intro g
    let : IsSimpleModule (MonoidAlgebra K N) (conjugate N σ g S) :=
      conjugate_simple N σ g S
    infer_instance
  · exact orbitSum_eq_top N σ S (isSimpleModule_iff_isAtom.mp hS).ne_bot

/-- Every simple constituent is genuinely isomorphic to an ambient conjugate
of any chosen simple normal-subgroup constituent. -/
theorem simple_constituents_conjugate
    (S T : Submodule (MonoidAlgebra K N) (NormalModule N σ))
    [IsSimpleModule (MonoidAlgebra K N) S] [IsSimpleModule (MonoidAlgebra K N) T] :
    ∃ g : G, Nonempty (T ≃ₗ[MonoidAlgebra K N] conjugate N σ g S) := by
  let s := Set.range (fun g : G => conjugate N σ g S)
  let : ∀ U : s, IsSimpleModule (MonoidAlgebra K N) U := by
    intro U
    obtain ⟨g, hg⟩ := U.property
    rw [← hg]
    exact conjugate_simple N σ g S
  have hs : sSup s = ⊤ := by
    rw [sSup_range]
    exact orbitSum_eq_top N σ S (isSimpleModule_iff_isAtom.mp inferInstance).ne_bot
  obtain ⟨U, ⟨g, rfl⟩, he⟩ := T.linearEquiv_of_sSup_eq_top s hs
  exact ⟨g, he⟩

end Feit.ModularCliffordRestriction
