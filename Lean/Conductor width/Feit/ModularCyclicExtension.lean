import Feit.ModularCyclicExtensionScalar
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

/-!
# Invariant simple modules extend over a finite cyclic quotient

The coefficient field is arbitrary algebraically closed, including when its
characteristic divides the quotient order. Invariance means an actual linear
representation equivalence with every conjugate. An intertwiner for a quotient
generator is corrected by Schur's lemma and a scalar root to satisfy its actual
power in the normal subgroup. The nonsplit cyclic quotient construction then
extends the representation on the same vector space. No modular trace criterion
or semisimplicity of the group algebra is used.

This adapts the checked complex construction in CyclicIrreducibleExtension,
replacing its characteristic-zero character test by actual isomorphisms.
-/

noncomputable section
namespace Feit.ModularCyclicExtension

variable {K A V : Type*} [Field K] [IsAlgClosed K] [Group A] [Finite A]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  (N : Subgroup A) [N.Normal]

omit [IsAlgClosed K] [Finite A] [FiniteDimensional K V] [N.Normal] in
/-- An irreducible restriction forces the whole representation irreducible. -/
theorem irreducible_of_restriction (R : Representation K A V)
    [Representation.IsIrreducible (R.comp N.subtype)] : Representation.IsIrreducible R := by
  let T : Representation K N V := R.comp N.subtype
  let : Nontrivial T.asModule := IsSimpleModule.nontrivial (MonoidAlgebra K N) T.asModule
  let : Nontrivial V := T.asModuleEquiv.symm.toEquiv.nontrivial
  refine { exists_pair_ne := ?_, eq_bot_or_eq_top := ?_ }
  · refine ⟨⊥, ⊤, ?_⟩
    intro h
    exact bot_ne_top (congrArg Subrepresentation.toSubmodule h)
  · intro S
    let SN : Subrepresentation (R.comp N.subtype) :=
      ⟨S.toSubmodule, fun n => S.apply_mem_toSubmodule (n : A)⟩
    rcases eq_bot_or_eq_top SN with hb | ht
    · left
      apply Subrepresentation.toSubmodule_injective
      exact congrArg (fun U : Subrepresentation (R.comp N.subtype) => U.toSubmodule) hb
    · right
      apply Subrepresentation.toSubmodule_injective
      exact congrArg (fun U : Subrepresentation (R.comp N.subtype) => U.toSubmodule) ht

omit [IsAlgClosed K] [Finite A] [FiniteDimensional K V] in
/-- A genuine isomorphism with a conjugate supplies the generator intertwiner. -/
theorem exists_generator_intertwiner (ρ : Representation K N V) (a : A)
    (hinv : Nonempty (Representation.Equiv ρ
      (ρ.comp (conjugationAction N a).toMonoidHom))) :
    ∃ t : (Module.End K V)ˣ,
      ρ.asGroupHom.comp (conjugationAction N a).toMonoidHom =
        (MulAut.conj t).toMonoidHom.comp ρ.asGroupHom := by
  obtain ⟨e⟩ := hinv
  let t := LinearMap.GeneralLinearGroup.ofLinearEquiv e.toLinearEquiv
  refine ⟨t, ?_⟩
  apply MonoidHom.ext
  intro n
  apply Units.ext
  apply LinearMap.ext
  intro v
  change ρ (conjugationAction N a n) v =
    e.toLinearEquiv (ρ n (e.toLinearEquiv.symm v))
  have he := LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' n)
    (e.toLinearEquiv.symm v)
  change e.toLinearEquiv (ρ n (e.toLinearEquiv.symm v)) =
    ρ (conjugationAction N a n) (e.toLinearEquiv (e.toLinearEquiv.symm v)) at he
  rw [e.toLinearEquiv.apply_symm_apply] at he
  exact he.symm

/-- An invariant irreducible representation extends exactly on its original
vector space across a finite cyclic quotient, in every characteristic. -/
theorem exists_representation [IsCyclic (A ⧸ N)]
    (ρ : Representation K N V) [Representation.IsIrreducible ρ]
    (hinv : ∀ a : A, Nonempty (Representation.Equiv ρ
      (ρ.comp (conjugationAction N a).toMonoidHom))) :
    ∃ R : Representation K A V,
      R.comp N.subtype = ρ ∧ Representation.IsIrreducible R := by
  let : Nontrivial ρ.asModule := IsSimpleModule.nontrivial (MonoidAlgebra K N) ρ.asModule
  let : Nontrivial V := ρ.asModuleEquiv.symm.toEquiv.nontrivial
  obtain ⟨q, hq⟩ := (isCyclic_iff_exists_zpowers_eq_top (α := A ⧸ N)).mp inferInstance
  obtain ⟨a, ha⟩ := QuotientGroup.mk'_surjective N q
  have hgen : Subgroup.zpowers (QuotientGroup.mk' N a) = ⊤ := ha ▸ hq
  obtain ⟨t, ht⟩ := exists_generator_intertwiner N ρ a (hinv a)
  obtain ⟨s, hs, hpow⟩ := exists_corrected_generator N ρ a t ht
    (orderOf_pos (QuotientGroup.mk' N a))
  let F := CyclicQuotientActionExtension.extend N a ρ.asGroupHom s hs hgen hpow
  let R : Representation K A V := (Units.coeHom (Module.End K V)).comp F
  have hR : R.comp N.subtype = ρ := by
    apply MonoidHom.ext
    intro n
    change (F (n : A) : Module.End K V) = ρ n
    rw [show F (n : A) = ρ.asGroupHom n from
      CyclicQuotientActionExtension.extend_subgroup N a ρ.asGroupHom s hs hgen hpow n]
    rfl
  refine ⟨R, hR, ?_⟩
  let : Representation.IsIrreducible (R.comp N.subtype) := hR ▸ inferInstance
  exact irreducible_of_restriction N R

end Feit.ModularCyclicExtension
