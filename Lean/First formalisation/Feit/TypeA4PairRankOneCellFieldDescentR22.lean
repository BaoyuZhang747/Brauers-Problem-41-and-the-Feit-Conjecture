import Feit.TypeA4PairRankOneCellCoordinatesR22
import Feit.TypeA4PairTorusFieldDescentR22

/-! Exact field descent of the original rank-one Gauss cell. An actual
adjacent ordinary string recovers its unit and two scalar coordinates.
No global group decomposition or SL2 comparison is assumed. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairRankOneCellFieldDescentR22
open TypeA4PairGlueReflectionR20 TypeA4PairRootDatumR21
open TypeA4PairIntegralRootMatricesR21 TypeA4PairCorootTorusR21
open TypeA4PairRootFieldEmbeddingR22 TypeA4PairTorusFieldDescentR22
open TypeA4PairRankOneCellCoordinatesR22 FiniteFieldFixedMatricesR3

attribute [local instance] rootFintype

variable {E L : Type*} [Field E] [Field L] (e : E →+* L)

theorem unitEmbedding_corootUnit (r : Root) (a : Eˣ) :
    unitEmbedding e (corootUnit E r a) =
      corootUnit L r (Units.map e.toMonoidHom a) := by
  rw [corootUnit, unitEmbedding_torusUnit, corootUnit]
  congr 1
  apply AddMonoidHom.ext
  intro x
  apply Additive.toMul.injective
  change Units.map e.toMonoidHom (a ^ pairingHom r.val x) =
    (Units.map e.toMonoidHom a) ^ pairingHom r.val x
  exact map_zpow (Units.map e.toMonoidHom) a _

theorem unitEmbedding_cell (i : Fin 8) (s : E) (a : Eˣ) (t : E) :
    unitEmbedding e (cell E i s a t) =
      cell L i (e s) (Units.map e.toMonoidHom a) (e t) := by
  simp only [cell, map_mul, unitEmbedding_oppositeRootHom,
    unitEmbedding_corootUnit, unitEmbedding_rootHom]

theorem cell_mem_unitEmbedding_range_iff (i j : Fin 8)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1)
    (s : L) (a : Lˣ) (t : L) :
    cell L i s a t ∈ Set.range (unitEmbedding e) ↔
      s ∈ Set.range e ∧ a.val ∈ Set.range e ∧ t ∈ Set.range e := by
  constructor
  · rintro ⟨v, hv⟩
    have ha : e (v.val (.inr (reflectionPerm (basisRoot i) (basisRoot j)))
        (.inr (reflectionPerm (basisRoot i) (basisRoot j)))) = a.val := by
      have h := congrArg (fun u : (Matrix Index Index L)ˣ =>
        u.val (.inr (reflectionPerm (basisRoot i) (basisRoot j)))
          (.inr (reflectionPerm (basisRoot i) (basisRoot j)))) hv
      change e _ = (cell L i s a t).val _ _ at h
      rw [cell_a_entry L i j hc] at h
      exact h
    have hs : e (v.val (.inr (reflectionPerm (basisRoot i) (basisRoot j)))
        (.inr (basisRoot j))) = s * a.val := by
      have h := congrArg (fun u : (Matrix Index Index L)ˣ =>
        u.val (.inr (reflectionPerm (basisRoot i) (basisRoot j))) (.inr (basisRoot j))) hv
      change e _ = (cell L i s a t).val _ _ at h
      rw [cell_sa_entry L i j hc] at h
      exact h
    have ht : e (v.val (.inr (basisRoot j))
        (.inr (reflectionPerm (basisRoot i) (basisRoot j)))) = a.val * t := by
      have h := congrArg (fun u : (Matrix Index Index L)ˣ =>
        u.val (.inr (basisRoot j)) (.inr (reflectionPerm (basisRoot i) (basisRoot j)))) hv
      change e _ = (cell L i s a t).val _ _ at h
      rw [cell_at_entry L i j hc] at h
      exact h
    refine ⟨⟨v.val (.inr (reflectionPerm (basisRoot i) (basisRoot j))) (.inr (basisRoot j)) /
        v.val (.inr (reflectionPerm (basisRoot i) (basisRoot j)))
          (.inr (reflectionPerm (basisRoot i) (basisRoot j))), ?_⟩, ⟨_, ha⟩,
      ⟨v.val (.inr (basisRoot j)) (.inr (reflectionPerm (basisRoot i) (basisRoot j))) /
        v.val (.inr (reflectionPerm (basisRoot i) (basisRoot j)))
          (.inr (reflectionPerm (basisRoot i) (basisRoot j))), ?_⟩⟩
    · exact (map_div₀ e _ _).trans ((congrArg₂ (fun x y : L => x / y) hs ha).trans
        (mul_div_cancel_right₀ s a.ne_zero))
    · exact (map_div₀ e _ _).trans ((congrArg₂ (fun x y : L => x / y) ht ha).trans
        (mul_div_cancel_left₀ t a.ne_zero))
  · rintro ⟨⟨sE, hs⟩, ⟨aE, ha⟩, ⟨tE, ht⟩⟩
    have hn : aE ≠ 0 := by
      intro hz
      apply a.ne_zero
      exact ha.symm.trans (by rw [hz, map_zero])
    have hau : Units.map e.toMonoidHom (Units.mk0 aE hn) = a := Units.ext ha
    refine ⟨cell E i sE (Units.mk0 aE hn) tE, ?_⟩
    rw [unitEmbedding_cell, hs, hau, ht]

theorem cell_set_preimage (i j : Fin 8)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1) :
    unitEmbedding e ⁻¹' {v | ∃ (s : L) (a : Lˣ) (t : L), cell L i s a t = v} =
      {v | ∃ (s : E) (a : Eˣ) (t : E), cell E i s a t = v} := by
  ext v
  change (∃ (s : L) (a : Lˣ) (t : L), cell L i s a t = unitEmbedding e v) ↔ _
  constructor
  · rintro ⟨s, a, t, hv⟩
    obtain ⟨⟨sE, hs⟩, ⟨aE, ha⟩, ⟨tE, ht⟩⟩ :=
      (cell_mem_unitEmbedding_range_iff e i j hc s a t).mp ⟨v, hv.symm⟩
    have hn : aE ≠ 0 := by
      intro hz
      apply a.ne_zero
      exact ha.symm.trans (by rw [hz, map_zero])
    have hau : Units.map e.toMonoidHom (Units.mk0 aE hn) = a := Units.ext ha
    refine ⟨sE, Units.mk0 aE hn, tE, unitEmbedding_injective e ?_⟩
    rw [unitEmbedding_cell, hs, hau, ht]
    exact hv
  · rintro ⟨s, a, t, rfl⟩
    exact ⟨e s, Units.map e.toMonoidHom a, e t, (unitEmbedding_cell e i s a t).symm⟩

end Feit.TypeA4PairRankOneCellFieldDescentR22
