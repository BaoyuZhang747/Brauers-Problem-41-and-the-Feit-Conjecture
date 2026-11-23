import Feit.ModularCyclicMultiplicity
import Feit.ModularCoefficientHom
import Feit.SimpleRepresentationClasses

/-! Gallagher multiplicity one for an actual extendible simple normal module
and an abelian quotient, in arbitrary characteristic. A simple submodule of
the genuine quotient Hom representation is one-dimensional. Its nonzero
vector has ambient-stable image, which is all of the simple ambient module.
No cyclicity, Maschke hypothesis or restriction coefficient is assumed. -/

noncomputable section
namespace Feit.ModularAbelianExtensionCoefficient

open Representation

universe u
variable {K : Type u} [Field K] [IsAlgClosed K]

set_option backward.isDefEq.respectTransparency false in
theorem exists_common_eigenvector {Q M : Type u} [Group Q] [IsMulCommutative Q]
    [AddCommGroup M] [Module K M] [FiniteDimensional K M] [Nontrivial M]
    (T : Representation K Q M) :
    ∃ f : M, f ≠ 0 ∧ ∀ q : Q, ∃ c : K, T q f = c • f := by
  let : Nontrivial T.asModule := T.asModuleEquiv.toEquiv.nontrivial
  let : IsArtinian (MonoidAlgebra K Q) T.asModule := isArtinian_of_tower K inferInstance
  obtain ⟨S, hS⟩ := IsAtomic.exists_atom (Submodule (MonoidAlgebra K Q) T.asModule)
  let : IsSimpleModule (MonoidAlgebra K Q) S := isSimpleModule_iff_isAtom.mpr hS
  let : FiniteDimensional K S := FiniteDimensional.of_injective
    (S.subtype.restrictScalars K) S.subtype_injective
  let R := GroupAlgebraRepresentation.representation (K := K) (G := Q) (M := S)
  have hd : Module.finrank K S = 1 :=
    ModularCyclicCharacters.finrank_eq_one_of_commutative R
  let : Nontrivial S := IsSimpleModule.nontrivial (MonoidAlgebra K Q) S
  obtain ⟨s, hs⟩ := exists_ne (0 : S)
  refine ⟨T.asModuleEquiv s.val, ?_, ?_⟩
  · intro h
    apply hs
    apply Subtype.ext
    exact T.asModuleEquiv.injective (by simpa using h)
  · intro q
    obtain ⟨c, hc, _⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one hd (R q)
    refine ⟨c, ?_⟩
    have he := congrArg (fun f : Module.End K S => (f s).val) hc
    have he' : MonoidAlgebra.single q (1 : K) • s.val = c • s.val := by
      simpa [R, GroupAlgebraRepresentation.representation, Representation.ofModule'] using he
    have he'' := congrArg T.asModuleEquiv he'
    simpa only [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single,
      one_smul, map_smul] using he''

variable {G V W : Type u} [Group G]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (N : Subgroup G) [N.Normal] [IsMulCommutative (G ⧸ N)]
    (ρ : Representation K N V) [IsIrreducible ρ]
    (π : Representation K G V) (hπ : π.comp N.subtype = ρ)
    (σ : Representation K G W) [IsIrreducible σ]
    (hAbove : ∃ f : IntertwiningMap ρ (σ.comp N.subtype), f ≠ 0)

include hπ hAbove

theorem nonempty_restrictionEquiv :
    Nonempty (Representation.Equiv ρ (σ.comp N.subtype)) := by
  subst ρ
  obtain ⟨f₀, hf₀⟩ := hAbove
  let : Nontrivial (VirtualMultiplicity.Space N π σ) := ⟨⟨f₀, 0, hf₀⟩⟩
  obtain ⟨f, hf0, hf⟩ := exists_common_eigenvector (VirtualMultiplicity.representation N π σ)
  have hne : ModularCyclicMultiplicity.eigenvectorImage N π σ f hf ≠ ⊥ := by
    intro heq
    apply hf0
    ext v
    have hm : f v ∈ ModularCyclicMultiplicity.eigenvectorImage N π σ f hf := ⟨v, rfl⟩
    rw [heq] at hm
    exact hm
  have htop : ModularCyclicMultiplicity.eigenvectorImage N π σ f hf = ⊤ :=
    (eq_bot_or_eq_top _).resolve_left hne
  have hsurj : Function.Surjective f := by
    intro w
    have hw : w ∈ ModularCyclicMultiplicity.eigenvectorImage N π σ f hf := by
      rw [htop]
      trivial
    exact hw
  have hinj : Function.Injective f :=
    (Representation.IsIrreducible.injective_or_eq_zero f).resolve_right hf0
  exact ⟨f.ofBijective ⟨hinj, hsurj⟩⟩

theorem restriction_irreducible : IsIrreducible (σ.comp N.subtype) := by
  obtain ⟨e⟩ := nonempty_restrictionEquiv N ρ π hπ σ hAbove
  apply (Representation.irreducible_iff_isSimpleModule_asModule _).mpr
  exact (SimpleRepresentationClasses.moduleEquivOfEquiv e).isSimpleModule_iff.mp inferInstance

theorem coefficient_eq_one : ModularCoefficientHom.coefficient N ρ σ = 1 := by
  obtain ⟨e⟩ := nonempty_restrictionEquiv N ρ π hπ σ hAbove
  exact (CompositionMultiplicity.multiplicity_equiv ρ.asModule
    (SimpleRepresentationClasses.moduleEquivOfEquiv e)).symm.trans
      (CompositionMultiplicity.multiplicity_self ρ.asModule)

end Feit.ModularAbelianExtensionCoefficient
