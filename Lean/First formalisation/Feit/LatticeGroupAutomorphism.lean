import Feit.LatticeReductionTransport
import Feit.SimpleClassAutomorphismWeights

/-!
# Group-automorphism covariance of genuine lattice reductions

The pullback lattice is the same actual integral submodule, with inverse
pullback group operators. Reduction commutes literally with this pullback.
An actual fraction-field equivalence then compares its image with an arbitrary
chosen target lattice using only the explicit Serre 32 lattice-independence
input. Thus covariance of the actual decomposition coefficients is proved,
not supplied as an equivariance hypothesis.
-/

noncomputable section
namespace Feit.StableIntegralLattice

open SimpleRepresentationClasses

universe u
variable {O F k G V W : Type u} [CommRing O] [Field F] [Field k]
  [Algebra O F] [Algebra O k] [Group G] [Finite G]
  [AddCommGroup V] [Module O V] [Module F V] [IsScalarTower O F V]
  [AddCommGroup W] [Module O W] [Module F W] [IsScalarTower O F W]
  {ρ : Representation F G V} {τ : Representation F G W}

/-- The same genuine lattice with inverse-pullback group action. -/
def pull (L : StableIntegralLattice O ρ) (φ : MulAut G) :
    StableIntegralLattice O (SimpleRepresentationClasses.pull φ ρ) :=
  L.comp φ.symm.toMonoidHom

omit [Finite G] in
@[simp] theorem integralRepresentation_pull (L : StableIntegralLattice O ρ) (φ : MulAut G) :
    (L.pull φ).integralRepresentation = L.integralRepresentation.comp φ.symm.toMonoidHom := rfl

omit [Finite G] in
@[simp] theorem reduction_pull (L : StableIntegralLattice O ρ) (φ : MulAut G) :
    (L.pull φ).reduction k = SimpleRepresentationClasses.pull φ (L.reduction k) := rfl

/-- Covariance for the literal pulled lattice needs no independence theorem. -/
theorem compositionWeight_pull (L : StableIntegralLattice O ρ) (φ : MulAut G)
    (c : Class k G) :
    compositionWeight ((L.pull φ).reduction k) (automorphism φ c) =
      compositionWeight (L.reduction k) c :=
  SimpleRepresentationClasses.compositionWeight_pull φ (L.reduction k) c

/-- Independently chosen lattice reductions are covariant under an actual
fraction-field intertwining equivalence, using only Serre 32. -/
theorem compositionWeight_pull_equiv [IsDomain O]
    [FiniteDimensional F V] [FiniteDimensional F W]
    (system : DVRModularSystem O F k) (h : LatticeIndependenceInput system)
    (L : StableIntegralLattice O ρ) (M : StableIntegralLattice O τ)
    (φ : MulAut G) (e : Representation.Equiv (SimpleRepresentationClasses.pull φ ρ) τ)
    (c : Class k G) :
    compositionWeight (M.reduction k) (automorphism φ c) =
      compositionWeight (L.reduction k) c := by
  have he := reductionMultiplicity_eq_of_equiv system h (L.pull φ) M e
    (Carrier k G (automorphism φ c))
  exact he.symm.trans (L.compositionWeight_pull φ c)

end Feit.StableIntegralLattice

namespace Feit

open SimpleRepresentationClasses

universe u
variable {O F k G V W : Type u} [CommRing O] [Field F] [Field k]
  [Algebra O F] [Algebra O k] [Group G] [Finite G]
  [AddCommGroup V] [Module O V] [Module F V] [IsScalarTower O F V]
  [AddCommGroup W] [Module O W] [Module F W] [IsScalarTower O F W]
  [FiniteDimensional F V] [FiniteDimensional F W]

/-- A literal decomposition coefficient indexed by the actual finite simple classes. -/
def decompositionWeight (O k : Type u) [CommRing O] [Field k]
    [Algebra O F] [Algebra O k] [Module O V] [IsScalarTower O F V]
    (ρ : Representation F G V) (c : Class k G) : ℕ :=
  decompositionMultiplicity O k ρ (Carrier k G c)

theorem decompositionWeight_eq [IsDomain O]
    (system : DVRModularSystem O F k) (h : LatticeIndependenceInput system)
    (ρ : Representation F G V) (L : StableIntegralLattice O ρ) (c : Class k G) :
    decompositionWeight O k ρ c = compositionWeight (L.reduction k) c :=
  decompositionMultiplicity_eq system h ρ L (Carrier k G c)

/-- Actual decomposition coefficients are covariant for the proved class action. -/
theorem decompositionWeight_pull_equiv [IsDomain O]
    (system : DVRModularSystem O F k) (h : LatticeIndependenceInput system)
    {ρ : Representation F G V} {τ : Representation F G W}
    (φ : MulAut G) (e : Representation.Equiv (pull φ ρ) τ) (c : Class k G) :
    decompositionWeight O k τ (automorphism φ c) = decompositionWeight O k ρ c :=
  StableIntegralLattice.compositionWeight_pull_equiv system h
    (stableIntegralLattice O ρ) (stableIntegralLattice O τ) φ e c

theorem decompositionWeight_pull [IsDomain O]
    (system : DVRModularSystem O F k) (h : LatticeIndependenceInput system)
    (φ : MulAut G) (ρ : Representation F G V) (c : Class k G) :
    decompositionWeight O k (pull φ ρ) (automorphism φ c) = decompositionWeight O k ρ c :=
  decompositionWeight_pull_equiv system h φ (Representation.Equiv.refl _) c

theorem decompositionWeight_invariant [IsDomain O]
    (system : DVRModularSystem O F k) (h : LatticeIndependenceInput system)
    (φ : MulAut G) (ρ : Representation F G V) (e : Representation.Equiv (pull φ ρ) ρ)
    (c : Class k G) :
    decompositionWeight O k ρ (φ • c) = decompositionWeight O k ρ c :=
  decompositionWeight_pull_equiv system h φ e c

end Feit
