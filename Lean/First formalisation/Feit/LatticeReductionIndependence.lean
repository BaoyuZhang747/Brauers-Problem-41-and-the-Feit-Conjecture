import Feit.StableIntegralLattice
import Feit.CompositionMultiplicityExact
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Localization.FractionRing

/-!
# The precise published lattice-independence boundary

`DVRModularSystem` identifies the fraction and residue fields of an actual DVR.
`LatticeIndependenceInput` states only Serre, Linear Representations of Finite
Groups (1977), section 15.2 Theorem 32, printed page 125. The setup is on
printed page 115; Remark (1), page 126 removes completeness. See the verified
edition, PDF hash, rendered-page locators and scope in
outputs/formalisation/lattice-independence-source-review.json.

The input is equality of actual Jordan-Hoelder multiplicities for two genuine
stable lattices in the same representation. It is an explicit proposition,
with no axiom or asserted inhabitant. In particular it asserts no equality
of reduced representations, no Clifford/Hom formula and no detector result.
-/

noncomputable section
namespace Feit

universe u

/-- Actual coefficient data for the precise lattice-independence theorem.
Completeness and splitting assumptions are not required by that theorem. -/
structure DVRModularSystem (O F k : Type u) [CommRing O] [IsDomain O]
    [Field F] [Field k] [Algebra O F] [Algebra O k] : Prop where
  [dvr : IsDiscreteValuationRing O]
  [fractionField : IsFractionRing O F]
  [characteristicZero : CharZero F]
  residue_surjective : Function.Surjective (algebraMap O k)
  residue_kernel : RingHom.ker (algebraMap O k) = IsLocalRing.maximalIdeal O
  residue_prime_characteristic : ∃ p : ℕ, p.Prime ∧ Nonempty (CharP k p)

namespace StableIntegralLattice

variable {O F k G V : Type u} [CommRing O] [Field F] [Field k]
  [Algebra O F] [Algebra O k] [Group G]
  [AddCommGroup V] [Module O V] [Module F V] [IsScalarTower O F V]
  {ρ : Representation F G V}

instance reduction_noetherian (L : StableIntegralLattice O ρ) :
    IsNoetherian (MonoidAlgebra k G) (L.reduction k).asModule := by
  exact isNoetherian_of_tower k ((L.reduction k).asModuleEquiv.isNoetherian_iff.mpr
    (inferInstanceAs (IsNoetherian k (TensorProduct O k L.toSubrepresentation.toSubmodule))))

instance reduction_artinian (L : StableIntegralLattice O ρ) :
    IsArtinian (MonoidAlgebra k G) (L.reduction k).asModule := by
  exact isArtinian_of_tower k ((L.reduction k).asModuleEquiv.isArtinian_iff.mpr
    (inferInstanceAs (IsArtinian k (TensorProduct O k L.toSubrepresentation.toSubmodule))))

/-- Literal Jordan-Hoelder multiplicity in the actual tensor reduction. -/
def reductionMultiplicity (L : StableIntegralLattice O ρ)
    (T : Type u) [AddCommGroup T] [Module (MonoidAlgebra k G) T] : ℕ :=
  CompositionMultiplicity.multiplicity (R := MonoidAlgebra k G) T (L.reduction k).asModule

end StableIntegralLattice

/-- Serre section 15.2 Theorem 32, expressed only in actual lattice reductions
and actual simple-module composition multiplicities. No inhabitant is asserted. -/
def LatticeIndependenceInput {O F k : Type u} [CommRing O] [IsDomain O]
    [Field F] [Field k] [Algebra O F] [Algebra O k]
    (_system : DVRModularSystem O F k) : Prop :=
  ∀ (G V : Type u) [Group G] [Finite G] [AddCommGroup V]
    [Module O V] [Module F V] [IsScalarTower O F V] [FiniteDimensional F V]
    (ρ : Representation F G V) (L₁ L₂ : StableIntegralLattice O ρ)
    (T : Type u) [AddCommGroup T] [Module (MonoidAlgebra k G) T]
    [IsSimpleModule (MonoidAlgebra k G) T],
    L₁.reductionMultiplicity (k := k) T = L₂.reductionMultiplicity (k := k) T

end Feit
