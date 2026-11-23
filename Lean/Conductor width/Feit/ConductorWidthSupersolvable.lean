import Feit.ConductorWidthSeries

/-! A finite group with a normal cyclic subgroup containing its commutator
has an explicit normal series with cyclic factors. -/

noncomputable section
namespace Feit.ConductorWidth

variable {G : Type*} [Group G]

theorem series_from_generators (K : Subgroup G) (hK : commutator G ≤ K)
    (s : Finset G) :
    ∃ r : RelSeries {(H, L) : Subgroup G × Subgroup G | NormalCyclicStep H L},
      r.head = K ∧ r.last = K ⊔ Subgroup.closure (s : Set G) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      refine ⟨RelSeries.singleton _ K, ?_, ?_⟩ <;> simp
  | @insert g s hg ih =>
      obtain ⟨r, hr, hlast⟩ := ih
      let L := K ⊔ Subgroup.closure (s : Set G)
      have hstep : NormalCyclicStep r.last (L ⊔ Subgroup.zpowers g) := by
        rw [hlast]
        exact normalCyclicStep_adjoin L (hK.trans le_sup_left) g
      let r' := r.append (RelSeries.singleton _ (L ⊔ Subgroup.zpowers g)) hstep
      refine ⟨r', (RelSeries.head_append r
        (RelSeries.singleton _ (L ⊔ Subgroup.zpowers g)) hstep).trans hr, ?_⟩
      have he : r'.last = L ⊔ Subgroup.zpowers g := RelSeries.last_append r
        (RelSeries.singleton _ (L ⊔ Subgroup.zpowers g)) hstep
      rw [he]
      rw [Finset.coe_insert, ← Set.singleton_union, Subgroup.closure_union,
        ← Subgroup.zpowers_eq_closure]
      dsimp only [L]
      ac_rfl

/-- This is a supersolvability certificate in the standard normal-series
definition: all terms are normal in G and every adjacent quotient is cyclic. -/
theorem hasCyclicNormalSeries_of_cyclicByAbelian [Finite G]
    (K : Subgroup G) [K.Normal] [IsCyclic K] (hK : commutator G ≤ K) :
    HasCyclicNormalSeries G := by
  classical
  letI := Fintype.ofFinite G
  obtain ⟨r, hr, hlast⟩ := series_from_generators K hK (Finset.univ : Finset G)
  have ht : r.last = ⊤ := by simpa using hlast
  have hstep : NormalCyclicStep (⊥ : Subgroup G) r.head := by
    rw [hr]
    exact normalCyclicStep_bot K
  let r' := (RelSeries.singleton _ (⊥ : Subgroup G)).append r hstep
  exact ⟨r', RelSeries.head_append (RelSeries.singleton _ (⊥ : Subgroup G)) r hstep,
    (RelSeries.last_append (RelSeries.singleton _ (⊥ : Subgroup G)) r hstep).trans ht⟩

end Feit.ConductorWidth
