import Feit.TypeA4PairRootFieldEmbeddingR22
import Feit.TypeA4PairWordRootCentralizerR22

/-! Exact field descent of each literal word-root subgroup. Conjugating by
the SAME field-defined word reduces parameter recovery to the original
exceptional matrix entry. No descent of arbitrary products is assumed. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairWordRootFieldDescentR22
open TypeA4PairRootDatumR21 TypeA4PairRootStringsR21
open TypeA4PairIntegralRootMatricesR21 TypeA4PairRootParametersR21
open TypeA4PairQuarterTurnUnitR21 TypeA4PairWordRootCentralizerR22
open TypeA4PairRootFieldEmbeddingR22 FiniteFieldFixedMatricesR3

attribute [local instance] rootFintype

variable {E L : Type*} [Field E] [Field L] (e : E →+* L)

theorem unitEmbedding_wordRootHom (w : List (Fin 8)) (i : Fin 8) (t : E) :
    unitEmbedding e (wordRootHom E w i (Multiplicative.ofAdd t)) =
      wordRootHom L w i (Multiplicative.ofAdd (e t)) := by
  simp only [wordRootHom_apply, map_mul, map_inv, unitEmbedding_wordUnit,
    unitEmbedding_rootHom]

theorem rootHom_mem_unitEmbedding_range_iff (i : Fin 8) (a : L) :
    rootHom L i (Multiplicative.ofAdd a) ∈ Set.range (unitEmbedding e) ↔
      a ∈ Set.range e := by
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨u.val (.inl i) (.inr (negative (basisRoot i))), ?_⟩
    have h := congrArg (fun v : (Matrix Index Index L)ˣ =>
      v.val (.inl i) (.inr (negative (basisRoot i)))) hu
    change e (u.val (.inl i) (.inr (negative (basisRoot i)))) =
      (rootHom L i (Multiplicative.ofAdd a)).val
        (.inl i) (.inr (negative (basisRoot i))) at h
    rw [rootHom_entry] at h
    exact h
  · rintro ⟨t, rfl⟩
    exact ⟨rootHom E i (Multiplicative.ofAdd t), unitEmbedding_rootHom e i t⟩

theorem wordRootHom_mem_unitEmbedding_range_iff (w : List (Fin 8))
    (i : Fin 8) (a : L) :
    wordRootHom L w i (Multiplicative.ofAdd a) ∈ Set.range (unitEmbedding e) ↔
      a ∈ Set.range e := by
  constructor
  · rintro ⟨u, hu⟩
    apply (rootHom_mem_unitEmbedding_range_iff e i a).mp
    refine ⟨(wordUnit E w)⁻¹ * u * wordUnit E w, ?_⟩
    simp only [map_mul, map_inv, unitEmbedding_wordUnit, hu, wordRootHom_apply,
      mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
  · rintro ⟨t, rfl⟩
    exact ⟨wordRootHom E w i (Multiplicative.ofAdd t),
      unitEmbedding_wordRootHom e w i t⟩

theorem wordRoot_range_comap (w : List (Fin 8)) (i : Fin 8) :
    (MonoidHom.range (G := Multiplicative L) (wordRootHom L w i)).comap (unitEmbedding e) =
      MonoidHom.range (G := Multiplicative E) (wordRootHom E w i) := by
  ext u
  change (∃ a : Multiplicative L, wordRootHom L w i a = unitEmbedding e u) ↔
    ∃ b : Multiplicative E, wordRootHom E w i b = u
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨b, hb⟩ := (wordRootHom_mem_unitEmbedding_range_iff e w i a.toAdd).mp
      ⟨u, ha.symm⟩
    refine ⟨Multiplicative.ofAdd b, unitEmbedding_injective e ?_⟩
    rw [unitEmbedding_wordRootHom, hb]
    exact ha
  · rintro ⟨b, rfl⟩
    exact ⟨Multiplicative.ofAdd (e b.toAdd),
      (unitEmbedding_wordRootHom e w i b.toAdd).symm⟩

end Feit.TypeA4PairWordRootFieldDescentR22
