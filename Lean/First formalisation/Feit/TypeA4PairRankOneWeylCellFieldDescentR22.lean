import Feit.TypeA4PairRankOneWeylCellCoordinatesR22
import Feit.TypeA4PairRankOneCellFieldDescentR22

/-! Exact field descent of the second literal rank-one cell N(a)X(s).
Its original ordinary-string entries recover the same unit parameter and
scalar parameter, with no group identification or normal-form premise. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairRankOneWeylCellFieldDescentR22
open TypeA4PairGlueReflectionR20 TypeA4PairRootDatumR21
open TypeA4PairIntegralRootMatricesR21 TypeA4PairRootParametersR21
open TypeA4PairRankOneFactorizationR21 TypeA4PairRootFieldEmbeddingR22
open TypeA4PairRankOneCellFieldDescentR22 TypeA4PairRankOneWeylCellCoordinatesR22
open FiniteFieldFixedMatricesR3

attribute [local instance] rootFintype

variable {E L : Type*} [Field E] [Field L] (e : E →+* L)

theorem unitEmbedding_rankOneUnit (i : Fin 8) (a : Eˣ) :
    unitEmbedding e (rankOneUnit E i a) =
      rankOneUnit L i (Units.map e.toMonoidHom a) := by
  rw [rankOneUnit_eq_coroot_mul_simple, map_mul, unitEmbedding_corootUnit,
    unitEmbedding_simpleUnit, ← rankOneUnit_eq_coroot_mul_simple]

theorem unitEmbedding_weylCell (i : Fin 8) (a : Eˣ) (s : E) :
    unitEmbedding e (weylCell E i a s) =
      weylCell L i (Units.map e.toMonoidHom a) (e s) := by
  simp only [weylCell, map_mul, unitEmbedding_rankOneUnit, unitEmbedding_rootHom]

theorem weylCell_mem_unitEmbedding_range_iff (i j : Fin 8)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1)
    (a : Lˣ) (s : L) :
    weylCell L i a s ∈ Set.range (unitEmbedding e) ↔
      a.val ∈ Set.range e ∧ s ∈ Set.range e := by
  constructor
  · rintro ⟨v, hv⟩
    have ha : e (v.val (.inr (reflectionPerm (basisRoot i) (basisRoot j)))
        (.inr (basisRoot j))) = a.val := by
      have h := congrArg (fun u : (Matrix Index Index L)ˣ =>
        u.val (.inr (reflectionPerm (basisRoot i) (basisRoot j))) (.inr (basisRoot j))) hv
      change e _ = (weylCell L i a s).val _ _ at h
      rw [weylCell_a_entry L i j hc] at h
      exact h
    have hs : e (v.val (.inr (basisRoot j)) (.inr (basisRoot j))) =
        -(s * (a⁻¹).val) := by
      have h := congrArg (fun u : (Matrix Index Index L)ˣ =>
        u.val (.inr (basisRoot j)) (.inr (basisRoot j))) hv
      change e _ = (weylCell L i a s).val _ _ at h
      rw [weylCell_neg_s_inv_entry L i j hc] at h
      exact h
    refine ⟨⟨_, ha⟩, ⟨-(v.val (.inr (basisRoot j)) (.inr (basisRoot j)) *
      v.val (.inr (reflectionPerm (basisRoot i) (basisRoot j))) (.inr (basisRoot j))), ?_⟩⟩
    rw [map_neg, map_mul, hs, ha]
    simp only [neg_mul, neg_neg, mul_assoc, Units.inv_mul, mul_one]
  · rintro ⟨⟨aE, ha⟩, ⟨sE, hs⟩⟩
    have hn : aE ≠ 0 := by
      intro hz
      apply a.ne_zero
      exact ha.symm.trans (by rw [hz, map_zero])
    have hau : Units.map e.toMonoidHom (Units.mk0 aE hn) = a := Units.ext ha
    refine ⟨weylCell E i (Units.mk0 aE hn) sE, ?_⟩
    rw [unitEmbedding_weylCell, hau, hs]

theorem weylCell_set_preimage (i j : Fin 8)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1) :
    unitEmbedding e ⁻¹' {v | ∃ (a : Lˣ) (s : L), weylCell L i a s = v} =
      {v | ∃ (a : Eˣ) (s : E), weylCell E i a s = v} := by
  ext v
  change (∃ (a : Lˣ) (s : L), weylCell L i a s = unitEmbedding e v) ↔ _
  constructor
  · rintro ⟨a, s, hv⟩
    obtain ⟨⟨aE, ha⟩, ⟨sE, hs⟩⟩ :=
      (weylCell_mem_unitEmbedding_range_iff e i j hc a s).mp ⟨v, hv.symm⟩
    have hn : aE ≠ 0 := by
      intro hz
      apply a.ne_zero
      exact ha.symm.trans (by rw [hz, map_zero])
    have hau : Units.map e.toMonoidHom (Units.mk0 aE hn) = a := Units.ext ha
    refine ⟨Units.mk0 aE hn, sE, unitEmbedding_injective e ?_⟩
    rw [unitEmbedding_weylCell, hau, hs]
    exact hv
  · rintro ⟨a, s, rfl⟩
    exact ⟨Units.map e.toMonoidHom a, e s, (unitEmbedding_weylCell e i a s).symm⟩

end Feit.TypeA4PairRankOneWeylCellFieldDescentR22
