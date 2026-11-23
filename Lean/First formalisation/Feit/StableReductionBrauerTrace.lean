import Feit.ResidueBrauerComposition
import Feit.SplittingLatticeReduction

/-!
The precise published stable-reduction trace boundary.

Navarro (1998), Characters and Blocks of Finite Groups, Corollary 2.9,
printed page 23, proves compatibility of ordinary restriction and actual
residue reduction, using the inverse of the same residue map on prime-to-p
roots (setup and Lemma 2.1, printed pages 16–17). Exact edition/PDF hash,
rendered pages and independent review are recorded in
outputs/formalisation/brauer-stable-reduction-reference-review.json.

The general DVR formulation below is the same characteristic-polynomial
argument transported to the explicit coefficient diagram; it is not claimed
to be Navarro's verbatim all-algebraic-integers setup. The only input is the
trace identity for an actual stable lattice. There is no asserted inhabitant,
no axiom, no independence input, and no basic-set or detector conclusion.
-/

noncomputable section
namespace Feit

universe u

/-- Navarro Corollary 2.9 in the explicit fraction/residue/splitting-field
diagram. The root lift is the inverse of actual O-to-E reduction on the
specified roots. In particular, O-to-E surjectivity is not required. -/
def StableReductionBrauerTraceInput
    {p : ℕ} {O F k E G : Type u}
    [CommRing O] [IsDomain O] [Field F] [CharZero F] [Field k] [Field E]
    [Algebra O F] [Algebra O k] [Algebra k E] [Algebra O E] [IsScalarTower O k E]
    [CharP k p] [CharP E p] [IsAlgClosed E] [Group G] [Finite G]
    (_hp : p.Prime) (_system : DVRModularSystem O F k)
    (r : CompatibleResidueRootLift O E (primeRegularExponent p G)) : Prop :=
  ∀ (V : Type u) [AddCommGroup V] [Module O V] [Module F V]
    [IsScalarTower O F V] [FiniteDimensional F V]
    (ρ : Representation F G V) (L : StableIntegralLattice O ρ),
    ResidueBrauerCharacter.character (K := F) r (L.splittingReduction k E) =
      fun g : PrimeRegularElement (G := G) p => ρ.character g.val

namespace StableIntegralLattice

open SimpleRepresentationClasses CompositionMultiplicity

variable {p : ℕ} {O F k E G V : Type u}
  [CommRing O] [IsDomain O] [Field F] [CharZero F] [Field k] [Field E]
  [Algebra O F] [Algebra O k] [Algebra k E] [Algebra O E] [IsScalarTower O k E]
  [CharP k p] [CharP E p] [IsAlgClosed E] [Group G] [Finite G]
  [AddCommGroup V] [Module O V] [Module F V] [IsScalarTower O F V]
  [FiniteDimensional F V] {ρ : Representation F G V}

/-- The ordinary restriction is expanded with the literal JH coefficients
of the actual splitting-field lattice reduction. The expansion itself is
proved, rather than included in the published input. -/
theorem ordinaryRestriction_eq_sum_reductionCoefficients
    (hp : p.Prime) (system : DVRModularSystem O F k)
    (r : CompatibleResidueRootLift O E (primeRegularExponent p G))
    (h : StableReductionBrauerTraceInput hp system r)
    (L : StableIntegralLattice O ρ) :
    (fun g : PrimeRegularElement (G := G) p => ρ.character g.val) =
      ∑ c : Class E G,
        multiplicity (R := MonoidAlgebra E G) (Carrier E G c)
          (L.splittingReduction k E).asModule •
        ResidueBrauerCharacter.character (K := F) r (representation E G c) := by
  rw [← h V ρ L]
  exact ResidueBrauerCharacter.character_eq_sum_classes r (L.splittingReduction k E)

end StableIntegralLattice
end Feit
