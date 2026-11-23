import Mathlib.GroupTheory.IsPerfect
import Mathlib.Order.Preorder.Finite

/-!
# The actual solvable residual of a finite group

A finite derived series stabilizes. Its stable term is characteristic and
perfect, its quotient is solvable, and it lies in every normal subgroup with
solvable quotient. A maximal ambient-normal proper subgroup below a nontrivial
residual is then obtained from the actual finite subgroup lattice.
-/

noncomputable section
namespace Feit

variable (G : Type*) [Group G] [Finite G]

theorem exists_derivedSeries_stable :
    ∃ n : ℕ, derivedSeries G (n + 1) = derivedSeries G n := by
  obtain ⟨L, hL, hmin⟩ := (Set.range (derivedSeries G)).toFinite.exists_minimal
    (Set.range_nonempty (derivedSeries G))
  obtain ⟨n, rfl⟩ := hL
  have hle : derivedSeries G (n + 1) ≤ derivedSeries G n :=
    derivedSeries_antitone G (Nat.le_succ n)
  exact ⟨n, le_antisymm hle (hmin ⟨n + 1, rfl⟩ hle)⟩

def solvableResidualIndex : ℕ := (exists_derivedSeries_stable G).choose

/-- The actual residual subgroup, chosen as a stabilized derived term. -/
def solvableResidual : Subgroup G := derivedSeries G (solvableResidualIndex G)

instance solvableResidual_characteristic : (solvableResidual G).Characteristic := by
  unfold solvableResidual
  infer_instance

instance solvableResidual_normal : (solvableResidual G).Normal := inferInstance

theorem solvableResidual_commutator : ⁅solvableResidual G, solvableResidual G⁆ = solvableResidual G :=
  (exists_derivedSeries_stable G).choose_spec

instance solvableResidual_perfect : Group.IsPerfect (solvableResidual G) :=
  Subgroup.isPerfect_iff.mpr (solvableResidual_commutator G)

/-- The stable term lies in every term of the original derived series. -/
theorem solvableResidual_le_derivedSeries (n : ℕ) : solvableResidual G ≤ derivedSeries G n := by
  induction n with
  | zero => exact le_top
  | succ n ih =>
    rw [derivedSeries_succ, ← solvableResidual_commutator G]
    exact Subgroup.commutator_mono ih ih

instance solvableResidual_quotient_solvable : Group.IsSolvable (G ⧸ solvableResidual G) := by
  refine ⟨⟨solvableResidualIndex G, ?_⟩⟩
  rw [← map_derivedSeries_eq (QuotientGroup.mk'_surjective (solvableResidual G))]
  change (solvableResidual G).map (QuotientGroup.mk' (solvableResidual G)) = ⊥
  exact ((solvableResidual G).map_eq_bot_iff).mpr (by rw [QuotientGroup.ker_mk'])

/-- Minimality among actual normal subgroups with solvable quotient. -/
theorem solvableResidual_le_of_solvable_quotient (K : Subgroup G) [K.Normal]
    [Group.IsSolvable (G ⧸ K)] : solvableResidual G ≤ K := by
  obtain ⟨n, hn⟩ := Group.IsSolvable.solvable (G := G ⧸ K)
  have hmap : (derivedSeries G n).map (QuotientGroup.mk' K) = ⊥ :=
    (map_derivedSeries_eq (QuotientGroup.mk'_surjective K) n).trans hn
  have hle := ((derivedSeries G n).map_eq_bot_iff).mp hmap
  rw [QuotientGroup.ker_mk'] at hle
  exact (solvableResidual_le_derivedSeries G n).trans hle

theorem solvableResidual_eq_bot_iff : solvableResidual G = ⊥ ↔ Group.IsSolvable G := by
  constructor
  · intro h
    exact ⟨⟨solvableResidualIndex G, h⟩⟩
  · intro h
    obtain ⟨n, hn⟩ := h.solvable
    exact le_bot_iff.mp (hn ▸ solvableResidual_le_derivedSeries G n)

/-- The chief-section starting point uses maximality among subgroups normal
in the original group, not merely normal subgroups of the residual. -/
theorem exists_maximal_normal_below_solvableResidual (h : solvableResidual G ≠ ⊥) :
    ∃ Z : Subgroup G, Z.Normal ∧ Z < solvableResidual G ∧
      ∀ K : Subgroup G, K.Normal → Z ≤ K → K < solvableResidual G → K = Z := by
  let s : Set (Subgroup G) := {Z | Z.Normal ∧ Z < solvableResidual G}
  have hs : s.Nonempty := ⟨⊥, inferInstance, bot_lt_iff_ne_bot.mpr h⟩
  obtain ⟨Z, hZ, hmax⟩ := s.toFinite.exists_maximal hs
  refine ⟨Z, hZ.1, hZ.2, ?_⟩
  intro K hK hZK hKL
  exact le_antisymm (hmax ⟨hK, hKL⟩ hZK) hZK

end Feit
