import Feit.ModularBlockGroupCoordinatesR2
import Feit.SplittingLatticeAutomorphism

/-! Literal block support of all Jordan--Hoelder constituents of an actual
stable-lattice reduction. This is a transparent support predicate, not a
block-partition theorem or an identification with ordinary block membership.
Representation equivalences and group isomorphisms transport its actual
composition factors. Comparing independent lattices uses exactly the existing
published Serre lattice-independence input. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Feit.SimpleRepresentationClasses
open Representation CompositionMultiplicity
attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm
universe u
variable {K G H V : Type u} [Field K] [Group G] [Group H]
  [AddCommGroup V] [Module K V]

/-- The actual group-algebra semilinear equivalence for a group isomorphism. -/
def pullGroupModuleEquiv (e : G ≃* H) (ρ : Representation K G V) :
    ρ.asModule ≃ₛₗ[RingHomClass.toRingHom (MonoidAlgebra.mapDomainRingEquiv K e)]
      (pullGroup e ρ).asModule where
  toAddEquiv := ρ.asModuleEquiv.toAddEquiv.trans (pullGroup e ρ).asModuleEquiv.symm.toAddEquiv
  map_smul' a x := by
    apply (pullGroup e ρ).asModuleEquiv.injective
    change ρ.asModuleEquiv (a • x) =
      (pullGroup e ρ).asModuleEquiv (MonoidAlgebra.mapDomainRingEquiv K e a •
        (pullGroup e ρ).asModuleEquiv.symm (ρ.asModuleEquiv x))
    rw [Representation.asModuleEquiv_map_smul, Representation.asModuleEquiv_map_smul,
      LinearEquiv.apply_symm_apply, ModularBlocks.pullGroup_asAlgebraHom_map]

variable [Finite G] [Finite H] [FiniteDimensional K V]

/-- Actual JH counts transport through the actual group-algebra isomorphism. -/
theorem compositionWeight_pullGroup (e : G ≃* H) (ρ : Representation K G V) (c : Class K G) :
    compositionWeight (pullGroup e ρ) (groupClass e c) = compositionWeight ρ c := by
  let : IsNoetherian (MonoidAlgebra K G) ρ.asModule := isNoetherian_of_tower K inferInstance
  let : IsArtinian (MonoidAlgebra K G) ρ.asModule := isArtinian_of_tower K inferInstance
  let : IsNoetherian (MonoidAlgebra K H) (pullGroup e ρ).asModule :=
    isNoetherian_of_tower K inferInstance
  let : IsArtinian (MonoidAlgebra K H) (pullGroup e ρ).asModule :=
    isArtinian_of_tower K inferInstance
  rw [compositionWeight_eq_repMultiplicity, compositionWeight_eq_repMultiplicity]
  rw [multiplicity_target_equiv (moduleEquivOfEquiv (groupClassRepresentationEquiv e c))]
  exact (multiplicity_semilinear (MonoidAlgebra.mapDomainRingEquiv K e)
    (pullGroupModuleEquiv e (representation K G c)) (pullGroupModuleEquiv e ρ)).symm

end Feit.SimpleRepresentationClasses

namespace Feit.ModularBlocks
open SimpleRepresentationClasses
universe u
variable {K G H V W : Type u} [Field K] [Group G] [Group H] [Finite G] [Finite H]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]

/-- Every actual nonzero composition coefficient is in the literal block.
This predicate makes no assertion that an arbitrary module has one block. -/
def JHSupported (b : Block K G) (ρ : Representation K G V) : Prop :=
  ∀ c : Class K G, compositionWeight ρ c ≠ 0 → Supports b (representation K G c)

theorem jhSupported_equiv_iff (b : Block K G)
    {ρ : Representation K G V} {τ : Representation K G W} (e : Representation.Equiv ρ τ) :
    JHSupported b ρ ↔ JHSupported b τ := by
  unfold JHSupported
  simp only [compositionWeight_equiv e]

theorem jhSupported_pullGroup_iff (e : G ≃* H) (b : Block K G) (ρ : Representation K G V) :
    JHSupported (blockGroupEquiv e b) (pullGroup e ρ) ↔ JHSupported b ρ := by
  constructor
  · intro h c hc
    exact (supports_groupClass_iff e b c).mp
      (h (groupClass e c) (by simpa only [compositionWeight_pullGroup] using hc))
  · intro h c hc
    obtain ⟨d, rfl⟩ := (groupClassEquiv (K := K) e).surjective c
    change compositionWeight (pullGroup e ρ) (groupClass e d) ≠ 0 at hc
    exact (supports_groupClass_iff e b d).mpr
      (h d (by simpa only [compositionWeight_pullGroup] using hc))

end Feit.ModularBlocks

namespace Feit.ModularBlocks
open SimpleRepresentationClasses
universe u
variable {O F k E G H V W : Type u} [CommRing O] [Field F] [Field k] [Field E]
  [Algebra O F] [Algebra O k] [Algebra k E]
  [Group G] [Group H] [Finite G] [Finite H]
  [AddCommGroup V] [Module O V] [Module F V] [IsScalarTower O F V]
  [AddCommGroup W] [Module O W] [Module F W] [IsScalarTower O F W]
  {ρ : Representation F G V} {τ : Representation F G W}

/-- Block support of the actual reduction and actual residue scalar extension. -/
def ReductionSupported (k E : Type u) [Field k] [Field E] [Algebra O k] [Algebra k E]
    (b : Block E G) (L : StableIntegralLattice O ρ) : Prop :=
  JHSupported b (L.splittingReduction k E)

/-- Changing group coordinates transports the same lattice and same residue
representation, without any lattice-independence input. -/
theorem reductionSupported_pullGroup_iff (e : G ≃* H) (b : Block E G)
    (L : StableIntegralLattice O ρ) :
    ReductionSupported k E (blockGroupEquiv e b) (L.comp e.symm.toMonoidHom) ↔
      ReductionSupported k E b L :=
  jhSupported_pullGroup_iff e b (L.splittingReduction k E)

variable [IsDomain O] [FiniteDimensional F V] [FiniteDimensional F W]
  (system : DVRModularSystem O F k) (hLI : LatticeIndependenceInput system)

include hLI

/-- Independently chosen lattices in equivalent coefficient representations
have the same support, by equality of their actual JH counts. -/
theorem reductionSupported_equiv_iff (b : Block E G)
    (L : StableIntegralLattice O ρ) (M : StableIntegralLattice O τ)
    (e : Representation.Equiv ρ τ) :
    ReductionSupported k E b L ↔ ReductionSupported k E b M := by
  have hw (c : Class E G) : compositionWeight (L.splittingReduction k E) c =
      compositionWeight (M.splittingReduction k E) c :=
    StableIntegralLattice.splittingReductionMultiplicity_eq_of_equiv system hLI L M e (Carrier E G c)
  unfold ReductionSupported JHSupported
  simp only [hw]

end Feit.ModularBlocks

namespace Feit.ModularBlocks
open SimpleRepresentationClasses
universe u
variable {O F k E G H V W : Type u} [CommRing O] [Field F] [Field k] [Field E]
  [Algebra O F] [Algebra O k] [Algebra k E]
  [Group G] [Group H] [Finite G] [Finite H]
  [AddCommGroup V] [Module O V] [Module F V] [IsScalarTower O F V] [FiniteDimensional F V]
  [AddCommGroup W] [Module O W] [Module F W] [IsScalarTower O F W] [FiniteDimensional F W]

/-- Same-coefficient ordinary support, using the constructed basis-orbit
lattice. No uniqueness of a block is asserted. -/
def CoefficientSupported (O k E : Type u) [CommRing O] [Field k] [Field E]
    [Algebra O F] [Algebra O k] [Algebra k E] [Module O V] [IsScalarTower O F V]
    (b : Block E G) (ρ : Representation F G V) : Prop :=
  ReductionSupported k E b (stableIntegralLattice O ρ)

variable [IsDomain O] (system : DVRModularSystem O F k) (hLI : LatticeIndependenceInput system)

include hLI

theorem coefficientSupported_iff_lattice (b : Block E G) (ρ : Representation F G V)
    (L : StableIntegralLattice O ρ) :
    CoefficientSupported O k E b ρ ↔ ReductionSupported k E b L :=
  reductionSupported_equiv_iff system hLI b (stableIntegralLattice O ρ) L
    (Representation.Equiv.refl ρ)

theorem coefficientSupported_equiv_iff (b : Block E G)
    {ρ : Representation F G V} {τ : Representation F G W} (e : Representation.Equiv ρ τ) :
    CoefficientSupported O k E b ρ ↔ CoefficientSupported O k E b τ :=
  reductionSupported_equiv_iff system hLI b (stableIntegralLattice O ρ) (stableIntegralLattice O τ) e

theorem coefficientSupported_pullGroup_iff (e : G ≃* H) (b : Block E G) (ρ : Representation F G V) :
    CoefficientSupported O k E (blockGroupEquiv e b) (pullGroup e ρ) ↔
      CoefficientSupported O k E b ρ := by
  exact (coefficientSupported_iff_lattice system hLI (blockGroupEquiv e b) (pullGroup e ρ)
    ((stableIntegralLattice O ρ).comp e.symm.toMonoidHom)).trans
      (reductionSupported_pullGroup_iff e b (stableIntegralLattice O ρ))

end Feit.ModularBlocks
