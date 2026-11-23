import Feit.VirtualMultiplicity
import Feit.ModularCyclicExtension
import Feit.ModularCyclicCharacters
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Actual multiplicity one at cyclic inertia, in arbitrary characteristic

For an actual extension R of a simple normal-group module, the quotient acts
on Hom_N(R,S). A nonzero cyclic representation over an algebraically closed
field has a common eigenvector. Its underlying normal intertwiner has image
stable under the ambient group. If S is simple, this image is the whole space;
normal simplicity makes the map injective. Thus the normal restriction is
actually equivalent to R|N, and its Hom multiplicity is one.

This proves the inertia-group step of `parts/two_prime_extensions.tex`, lines
61--67. The chosen normal constituent is witnessed by an actual nonzero Hom.
The separate passage from arbitrary normal composition factors to this inertia
situation is not asserted here. No modular trace criterion, restriction
semisimplicity, or prime-to-characteristic quotient hypothesis is used.
-/

noncomputable section
namespace Feit.ModularCyclicMultiplicity

variable {K : Type*} [Field K] [IsAlgClosed K]

/-- A nonzero finite-dimensional cyclic representation has a common eigenvector,
even in modular characteristic. -/
theorem exists_common_eigenvector {Q M : Type*} [Group Q] [Finite Q] [IsCyclic Q]
    [AddCommGroup M] [Module K M] [FiniteDimensional K M] [Nontrivial M]
    (T : Representation K Q M) :
    ∃ f : M, f ≠ 0 ∧ ∀ q : Q, ∃ c : K, T q f = c • f := by
  obtain ⟨q, hq⟩ := IsCyclic.exists_monoid_generator (α := Q)
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (T q)
  obtain ⟨f, hf⟩ := hc.exists_hasEigenvector
  refine ⟨f, hf.2, ?_⟩
  intro r
  obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff r q).mp (hq r)
  exact ⟨c ^ n, by simpa only [map_pow] using hf.pow_apply n⟩

variable {G V W : Type*} [Group G] [Finite G]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]
  (N : Subgroup G) [N.Normal] [IsCyclic (G ⧸ N)]
  (R : Representation K G V) (S : Representation K G W)

/-- A common eigenvector in the actual quotient Hom space has ambient-stable image. -/
def eigenvectorImage (f : VirtualMultiplicity.Space N R S)
    (hf : ∀ q : G ⧸ N, ∃ c : K, VirtualMultiplicity.representation N R S q f = c • f) :
    Subrepresentation S where
  toSubmodule := LinearMap.range f.toLinearMap
  apply_mem_toSubmodule g := by
    rintro w ⟨v, rfl⟩
    obtain ⟨c, hc⟩ := hf (QuotientGroup.mk' N g)
    refine ⟨c • R g v, ?_⟩
    have he := congrArg (fun h : VirtualMultiplicity.Space N R S => h (R g v)) hc
    rw [VirtualMultiplicity.representation_mk] at he
    simp only [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one,
      Module.End.one_apply] at he
    change S g (f v) = c • f (R g v) at he
    change f (c • R g v) = S g (f v)
    rw [map_smul]
    exact he.symm

/-- The normal restriction of a simple ambient module above an extendible simple
normal module is actually isomorphic to that normal module. -/
theorem nonempty_restrictionEquiv
    [Representation.IsIrreducible (R.comp N.subtype)] [Representation.IsIrreducible S]
    (hAbove : ∃ f : VirtualMultiplicity.Space N R S, f ≠ 0) :
    Nonempty (Representation.Equiv (R.comp N.subtype) (S.comp N.subtype)) := by
  obtain ⟨f₀, hf₀⟩ := hAbove
  let : Nontrivial (VirtualMultiplicity.Space N R S) := ⟨⟨f₀, 0, hf₀⟩⟩
  obtain ⟨f, hf0, hf⟩ := exists_common_eigenvector (VirtualMultiplicity.representation N R S)
  have hne : eigenvectorImage N R S f hf ≠ ⊥ := by
    intro heq
    apply hf0
    ext v
    have hm : f v ∈ eigenvectorImage N R S f hf := ⟨v, rfl⟩
    rw [heq] at hm
    exact hm
  have htop : eigenvectorImage N R S f hf = ⊤ :=
    (eq_bot_or_eq_top _).resolve_left hne
  have hsurj : Function.Surjective f := by
    intro w
    have hw : w ∈ eigenvectorImage N R S f hf := by rw [htop]; trivial
    exact hw
  have hinj : Function.Injective f :=
    (Representation.IsIrreducible.injective_or_eq_zero f).resolve_right hf0
  exact ⟨f.ofBijective ⟨hinj, hsurj⟩⟩

section HomEquivalence

variable {H E F : Type*} [Group H]
  [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F]
  {ρ : Representation K H E} {σ : Representation K H F}

/-- Postcomposition by a genuine representation equivalence identifies the
literal Hom space with the simple module's endomorphism space. -/
def postcomposeEquiv (e : Representation.Equiv ρ σ) :
    Representation.IntertwiningMap ρ ρ ≃ₗ[K] Representation.IntertwiningMap ρ σ where
  toFun f := e.toIntertwiningMap.comp f
  invFun f := e.symm.toIntertwiningMap.comp f
  left_inv f := by ext v; exact e.symm_apply_apply (f v)
  right_inv f := by ext v; exact e.apply_symm_apply (f v)
  map_add' f h := by ext v; exact map_add e (f v) (h v)
  map_smul' c f := by ext v; exact map_smul e c (f v)

end HomEquivalence

/-- The multiplicity is the actual Hom-space dimension and equals one. -/
theorem finrank_multiplicity_eq_one
    [Representation.IsIrreducible (R.comp N.subtype)] [Representation.IsIrreducible S]
    (hAbove : ∃ f : VirtualMultiplicity.Space N R S, f ≠ 0) :
    Module.finrank K (VirtualMultiplicity.Space N R S) = 1 := by
  obtain ⟨e⟩ := nonempty_restrictionEquiv N R S hAbove
  rw [← (postcomposeEquiv e).finrank_eq]
  exact Representation.IsIrreducible.finrank_intertwiningMap_self _

/-- In particular the genuine cyclic quotient Hom representation is simple. -/
theorem quotientMultiplicity_irreducible
    [Representation.IsIrreducible (R.comp N.subtype)] [Representation.IsIrreducible S]
    (hAbove : ∃ f : VirtualMultiplicity.Space N R S, f ≠ 0) :
    Representation.IsIrreducible (VirtualMultiplicity.representation N R S) := by
  apply (Representation.irreducible_iff_isSimpleModule_asModule _).mpr
  apply (isSimpleModule_iff _ _).mpr
  apply is_simple_module_of_finrank_eq_one (K := K)
  rw [(VirtualMultiplicity.representation N R S).asModuleEquiv.finrank_eq]
  exact finrank_multiplicity_eq_one N R S hAbove

/-- The characteristic-primary part of the cyclic quotient acts trivially on
the actual multiplicity line. -/
theorem primary_subgroup_le_quotientMultiplicity_ker
    [Representation.IsIrreducible (R.comp N.subtype)] [Representation.IsIrreducible S]
    (hAbove : ∃ f : VirtualMultiplicity.Space N R S, f ≠ 0)
    (p : ℕ) [Fact p.Prime] [CharP K p] (H : Subgroup (G ⧸ N)) (hH : IsPGroup p H) :
    H ≤ (VirtualMultiplicity.representation N R S).ker := by
  let : Representation.IsIrreducible (VirtualMultiplicity.representation N R S) :=
    quotientMultiplicity_irreducible N R S hAbove
  exact ModularCyclicCharacters.cyclic_char_primary_subgroup_le_ker
    (VirtualMultiplicity.representation N R S) p H hH

variable {R}

/-- Invariance as actual conjugate-module equivalence supplies the extension
internally, and the simple inertia module restricts with literal multiplicity one. -/
theorem invariant_normal_multiplicity_one
    (ρ : Representation K N V) [Representation.IsIrreducible ρ]
    [Representation.IsIrreducible S]
    (hinv : ∀ g : G, Nonempty (Representation.Equiv ρ
      (ρ.comp (conjugationAction N g).toMonoidHom)))
    (hAbove : ∃ f : Representation.IntertwiningMap ρ (S.comp N.subtype), f ≠ 0) :
    Nonempty (Representation.Equiv ρ (S.comp N.subtype)) ∧
      Module.finrank K (Representation.IntertwiningMap ρ (S.comp N.subtype)) = 1 := by
  obtain ⟨R, hR, _⟩ := ModularCyclicExtension.exists_representation N ρ hinv
  let : Representation.IsIrreducible (R.comp N.subtype) := hR ▸ inferInstance
  have hAboveR : ∃ f : VirtualMultiplicity.Space N R S, f ≠ 0 := by
    change ∃ f : Representation.IntertwiningMap (R.comp N.subtype) (S.comp N.subtype), f ≠ 0
    rw [hR]
    exact hAbove
  have he := nonempty_restrictionEquiv N R S hAboveR
  have hm := finrank_multiplicity_eq_one N R S hAboveR
  change Module.finrank K
    (Representation.IntertwiningMap (R.comp N.subtype) (S.comp N.subtype)) = 1 at hm
  rw [hR] at he hm
  exact ⟨he, hm⟩

end Feit.ModularCyclicMultiplicity
