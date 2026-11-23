import Feit.TitsOriginalAllRowsR44
import Feit.IrrSourceConditionAssemblyR54
import Feit.TypeAPrescribedSourceEquivR43

/-!
# The Tits source condition from the actual twenty-two-row construction

The input records precisely the retained table, element-order, local subgroup,
Gaussian-period and Brauer clauses. It contains no matched-pair or family-source
conclusion. The old all-row theorem constructs the pair on the same group and
trace character; the accepted Irr adapter retains the prescribed ordinary
realization. The cover theorem uses an explicit equivalence of the actual cover.
-/
noncomputable section
set_option Elab.async false
namespace Feit.TitsOriginalSourceConditionR54
open TitsOriginalAllRowsR44 TitsOriginalFixedSourceR44
open scoped BigOperators

/-- Exact published inputs of the retained Tits construction. -/
structure PublishedData (G : Type) [Group G] where
  nonabelian : ¬ IsMulCommutative G
  card : Nat.card G = 17971200
  inner_index : (innerAutomorphisms G).index = 2
  table : TableSource G
  element8 : ∃ x : G, orderOf x = 8
  element12 : ∃ x : G, orderOf x = 12
  element13 : ∃ x : G, orderOf x = 13
  outside4 : ∃ h : MulAut G, h ∉ innerAutomorphisms G ∧ orderOf h = 4
  outside12 : ∃ h : MulAut G, h ∉ innerAutomorphisms G ∧ orderOf h = 12
  no_outside_involution : ∀ g : MulAut G, g ∉ innerAutomorphisms G → orderOf g ≠ 2
  involution_centralizers : ∀ u : innerAutomorphisms G, orderOf u = 2 →
    Nat.card (Subgroup.centralizer ({u} : Set (innerAutomorphisms G))) = 10240 ∨
    Nat.card (Subgroup.centralizer ({u} : Set (innerAutomorphisms G))) = 1536
  gaussian_local : GaussianLocalSource G
  z : ℂ
  z_power : z ^ 13 = 1
  period : (2 * (∑ j ∈ ({1, 3, 4, 9, 10, 12} : Finset ℕ), z ^ j) + 1) ^ 2 = 13
  brauer_group : BrauerRealisationInput G
  brauer_automorphisms : BrauerRealisationInput (MulAut G)

/-- Construct the full-stabilizer pair for the same actual irreducible trace. -/
theorem full_stabilizer {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (D : PublishedData G) (chi : Irr G) :
    Nonempty (CyclotomicMatchedPairRealization G chi.realization
      chi.realization.automorphismStabilizer) := by
  obtain ⟨P, _⟩ := TitsOriginalAllRowsR44.original_all_twenty_two
    D.nonabelian D.card D.inner_index D.table D.element8 D.element12 D.element13
    D.outside4 D.outside12 D.no_outside_involution D.involution_centralizers
    D.gaussian_local D.z D.z_power D.period D.brauer_group D.brauer_automorphisms chi
  exact ⟨P⟩

/-- Every prescribed ordinary character and nilpotent outer subgroup use the
same all-row construction followed by the actual full-preimage restriction. -/
theorem source_condition {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (D : PublishedData G) : CyclotomicSourceCondition G :=
  IrrSourceConditionAssemblyR54.sourceCondition_of_irr_fullStabilizer
    (full_stabilizer D)

/-- Attach the constructed source condition to this exact finite universal
cover through its given group equivalence, retaining prescribed traces/actions. -/
theorem has_source_of_cover_equiv {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (D : PublishedData G) (S : NonabelianFiniteSimpleGroup.{0})
    (C : FiniteUniversalCover S) (e : G ≃* C.Carrier) : HasCyclotomicSource S :=
  ⟨C, TypeAPrescribedSourceEquivR43.sourceCondition_of_equiv e (source_condition D)⟩

end Feit.TitsOriginalSourceConditionR54
