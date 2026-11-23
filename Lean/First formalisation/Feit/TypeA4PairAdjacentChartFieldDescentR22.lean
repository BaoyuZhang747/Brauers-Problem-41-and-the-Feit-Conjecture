import Feit.TypeA4PairWordRootFieldDescentR22
import Feit.TypeA4PairAdjacentChartR22

/-! Exact descent of the original adjacent A2 chart. Two original matrix
entries recover its middle and right coordinates; removing their actual
smaller-field factors reduces the left coordinate to simple-root descent. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairAdjacentChartFieldDescentR22
open TypeA4PairGlueReflectionR20 TypeA4PairRootDatumR21 TypeA4PairRootStringsR21
open TypeA4PairIntegralRootMatricesR21 TypeA4PairRootParametersR21
open TypeA4PairAdjacentRootUnitsR22 TypeA4PairAdjacentChartCoordinatesR22
open TypeA4PairAdjacentChartR22 TypeA4PairRootFieldEmbeddingR22
open TypeA4PairWordRootFieldDescentR22 FiniteFieldFixedMatricesR3

attribute [local instance] rootFintype

variable {E L : Type*} [Field E] [Field L] (e : E →+* L)

theorem unitEmbedding_adjacentRootHom (i j : Fin 8) (u : E) :
    unitEmbedding e (adjacentRootHom E i j (Multiplicative.ofAdd u)) =
      adjacentRootHom L i j (Multiplicative.ofAdd (e u)) := by
  simp only [adjacentRootHom_eq_conjugate, map_mul, map_inv,
    unitEmbedding_simpleUnit, unitEmbedding_rootHom]

theorem unitEmbedding_chart (i j : Fin 8) (s u t : E) :
    unitEmbedding e (chart E i j s u t) = chart L i j (e s) (e u) (e t) := by
  simp only [chart, map_mul, unitEmbedding_rootHom, unitEmbedding_adjacentRootHom]

theorem chart_mem_unitEmbedding_range_iff (i j : Fin 8) (hij : i ≠ j)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1) (s u t : L) :
    chart L i j s u t ∈ Set.range (unitEmbedding e) ↔
      s ∈ Set.range e ∧ u ∈ Set.range e ∧ t ∈ Set.range e := by
  constructor
  · rintro ⟨v, hv⟩
    have ht : t ∈ Set.range e := by
      refine ⟨v.val (.inl j) (.inr (negative (basisRoot j))), ?_⟩
      have h := congrArg (fun a : (Matrix Index Index L)ˣ =>
        a.val (.inl j) (.inr (negative (basisRoot j)))) hv
      change e (v.val (.inl j) (.inr (negative (basisRoot j)))) =
        (chart L i j s u t).val (.inl j) (.inr (negative (basisRoot j))) at h
      rw [chart_t_entry L i j hij hc] at h
      exact h
    have hu : u ∈ Set.range e := by
      refine ⟨v.val (.inr (basisRoot i)) (.inr (negative (basisRoot j))), ?_⟩
      have h := congrArg (fun a : (Matrix Index Index L)ˣ =>
        a.val (.inr (basisRoot i)) (.inr (negative (basisRoot j)))) hv
      change e (v.val (.inr (basisRoot i)) (.inr (negative (basisRoot j)))) =
        (chart L i j s u t).val (.inr (basisRoot i))
          (.inr (negative (basisRoot j))) at h
      rw [chart_u_entry L i j hij hc] at h
      exact h
    obtain ⟨uE, huE⟩ := hu
    obtain ⟨tE, htE⟩ := ht
    have hs : s ∈ Set.range e := by
      apply (rootHom_mem_unitEmbedding_range_iff e i s).mp
      refine ⟨(adjacentRootHom E i j (Multiplicative.ofAdd uE))⁻¹ *
        (rootHom E j (Multiplicative.ofAdd tE))⁻¹ * v, ?_⟩
      simp only [map_mul, map_inv, unitEmbedding_adjacentRootHom,
        unitEmbedding_rootHom, huE, htE, hv, chart, mul_assoc, inv_mul_cancel_left]
    exact ⟨hs, ⟨uE, huE⟩, ⟨tE, htE⟩⟩
  · rintro ⟨⟨sE, rfl⟩, ⟨uE, rfl⟩, ⟨tE, rfl⟩⟩
    exact ⟨chart E i j sE uE tE, unitEmbedding_chart e i j sE uE tE⟩

theorem chartSubgroup_comap (i j : Fin 8) (hij : i ≠ j)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1) :
    (chartSubgroup L i j hij hc).comap (unitEmbedding e) =
      chartSubgroup E i j hij hc := by
  ext v
  change (∃ s u t : L, chart L i j s u t = unitEmbedding e v) ↔
    ∃ s u t : E, chart E i j s u t = v
  constructor
  · rintro ⟨s, u, t, h⟩
    obtain ⟨⟨sE, hs⟩, ⟨uE, hu⟩, ⟨tE, ht⟩⟩ :=
      (chart_mem_unitEmbedding_range_iff e i j hij hc s u t).mp ⟨v, h.symm⟩
    refine ⟨sE, uE, tE, unitEmbedding_injective e ?_⟩
    rw [unitEmbedding_chart, hs, hu, ht]
    exact h
  · rintro ⟨s, u, t, rfl⟩
    exact ⟨e s, e u, e t, (unitEmbedding_chart e i j s u t).symm⟩

end Feit.TypeA4PairAdjacentChartFieldDescentR22
