import Feit.ModularBlockFullSupportR2
import Feit.ModularBlockQuotientInflationR2
import Feit.ResidueBrauerIndependence
import Feit.StableReductionBrauerTrace
import Feit.OrdinaryRestrictionDecomposition

/-! Actual block support transport through Brauer-character equality and
inflation. All multiplicities are the genuine composition multiplicities.
No ordinary block partition or new published input is assumed here. -/

noncomputable section
namespace Feit.ModularBlocks
open SimpleRepresentationClasses

universe u
section Brauer
variable {p : ℕ} {O K E G V W : Type u}
  [CommRing O] [Field K] [CharZero K] [Algebra O K]
  [Field E] [Algebra O E] [CharP E p] [IsAlgClosed E]
  [Group G] [Finite G]
  [AddCommGroup V] [Module E V] [FiniteDimensional E V]
  [AddCommGroup W] [Module E W] [FiniteDimensional E W]

/-- The actual Brauer function determines every actual JH multiplicity. -/
theorem compositionWeight_eq_of_brauer_character_eq (hp : p.Prime)
    (r : CompatibleResidueRootLift O E (primeRegularExponent p G))
    (hinj : Function.Injective (algebraMap O K))
    (ρ : Representation E G V) (τ : Representation E G W)
    (h : ResidueBrauerCharacter.character (K := K) r ρ =
      ResidueBrauerCharacter.character (K := K) r τ) (c : Class E G) :
    compositionWeight ρ c = compositionWeight τ c := by
  classical
  have hlin := ResidueBrauerCharacter.simpleCharacters_linearIndependent hp r hinj
  have hs : ∑ d : Class E G, ((compositionWeight ρ d : K) -
      (compositionWeight τ d : K)) •
      ResidueBrauerCharacter.character (K := K) r (representation E G d) = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, Nat.cast_smul_eq_nsmul,
      compositionWeight, ← ResidueBrauerCharacter.character_eq_sum_classes]
    exact sub_eq_zero.mpr h
  have hc := (Fintype.linearIndependent_iff.mp hlin) _ hs c
  exact_mod_cast (sub_eq_zero.mp hc)

theorem jhSupported_iff_of_brauer_character_eq (hp : p.Prime)
    (r : CompatibleResidueRootLift O E (primeRegularExponent p G))
    (hinj : Function.Injective (algebraMap O K)) (b : Block E G)
    (ρ : Representation E G V) (τ : Representation E G W)
    (h : ResidueBrauerCharacter.character (K := K) r ρ =
      ResidueBrauerCharacter.character (K := K) r τ) :
    JHSupported b ρ ↔ JHSupported b τ := by
  unfold JHSupported
  simp only [compositionWeight_eq_of_brauer_character_eq hp r hinj ρ τ h]

end Brauer

section Inflation
variable {O F k E G H V : Type u} [CommRing O] [Field F] [Field k] [Field E]
  [Algebra O F] [Algebra O k] [Algebra k E]
  [Group G] [Finite G] [Group H] [Finite H]
  [AddCommGroup V] [Module O V] [Module F V] [IsScalarTower O F V]
  [FiniteDimensional F V]

omit [FiniteDimensional F V] in
/-- Inflation carries the very same lattice and reduction. Corresponding
genuine idempotents therefore give exactly the same reduction support. -/
theorem reductionSupported_comp_iff (f : G →* H) (b : Block E G) (B : Block E H)
    (hmap : QuotientInflationR2.groupAlgebraMap f b.val = B.val)
    {ρ : Representation F H V} (L : StableIntegralLattice O ρ) :
    ReductionSupported k E b (L.comp f) ↔ ReductionSupported k E B L := by
  unfold ReductionSupported
  rw [← supports_iff_jhSupported, ← supports_iff_jhSupported]
  exact QuotientInflationR2.supports_inflation_iff f b B hmap (L.splittingReduction k E)

variable [IsDomain O] (system : DVRModularSystem O F k)
  (hLI : LatticeIndependenceInput system)

include hLI

/-- Canonical model support follows from the actual transported lattice;
the only choice-independence used is the existing Serre input. -/
theorem coefficientSupported_comp_iff (f : G →* H) (b : Block E G) (B : Block E H)
    (hmap : QuotientInflationR2.groupAlgebraMap f b.val = B.val)
    (ρ : Representation F H V) :
    CoefficientSupported O k E b (ρ.comp f) ↔ CoefficientSupported O k E B ρ := by
  exact (coefficientSupported_iff_lattice system hLI b (ρ.comp f)
    ((stableIntegralLattice O ρ).comp f)).trans
      (reductionSupported_comp_iff f b B hmap (stableIntegralLattice O ρ))

end Inflation
end Feit.ModularBlocks
