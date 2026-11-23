import Feit.TypeA4PairRankOneSL2EquivalenceR22

/-! The constructed SL2 map into the original matrix units, with literal
positive/opposite root values and exact fixed-i generated image.
This makes no comparison with an externally supplied Carter group. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairRankOneSL2MapR22
open TypeA4PairIntegralRootMatricesR21 TypeA4PairRootParametersR21
open TypeA4PairOppositeRootParametersR21 TypeA4PairRankOneGeneratedCellsR22
open TypeA4PairRankOneSL2RestrictionR22 TypeA4PairRankOneSL2EquivalenceR22
open SL2BruhatCoordinatesR19

attribute [local instance] rootFintype

variable (k : Type*) [Field k]

theorem rankOneEquiv_root (i : Fin 8) (s : k) :
    rankOneEquiv k i ⟨rootHom k i (Multiplicative.ofAdd s), root_mem k i s⟩ = upper s := by
  apply Subtype.ext
  exact (toSL2_root k i (neighbor i) (neighbor_pairing i) s).trans (upper_coe s).symm

theorem rankOneEquiv_opposite (i : Fin 8) (t : k) :
    rankOneEquiv k i ⟨oppositeRootHom k i (Multiplicative.ofAdd t), opposite_mem k i t⟩ =
      lower t := by
  apply Subtype.ext
  exact (toSL2_opposite k i (neighbor i) (neighbor_pairing i) t).trans (lower_coe t).symm

def sl2Hom (i : Fin 8) : Matrix.SpecialLinearGroup (Fin 2) k →* (Matrix Index Index k)ˣ :=
  (rankOneGenerated k i).subtype.comp (rankOneEquiv k i).symm.toMonoidHom

theorem sl2Hom_injective (i : Fin 8) : Function.Injective (sl2Hom k i) :=
  (rankOneGenerated k i).subtype_injective.comp (rankOneEquiv k i).symm.injective

theorem sl2Hom_upper (i : Fin 8) (s : k) :
    sl2Hom k i (upper s) = rootHom k i (Multiplicative.ofAdd s) := by
  rw [← rankOneEquiv_root k i s]
  change ((rankOneEquiv k i).symm
    (rankOneEquiv k i ⟨rootHom k i (Multiplicative.ofAdd s), root_mem k i s⟩)).val = _
  rw [MulEquiv.symm_apply_apply]

theorem sl2Hom_lower (i : Fin 8) (t : k) :
    sl2Hom k i (lower t) = oppositeRootHom k i (Multiplicative.ofAdd t) := by
  rw [← rankOneEquiv_opposite k i t]
  change ((rankOneEquiv k i).symm
    (rankOneEquiv k i ⟨oppositeRootHom k i (Multiplicative.ofAdd t), opposite_mem k i t⟩)).val = _
  rw [MulEquiv.symm_apply_apply]

theorem sl2Hom_range (i : Fin 8) : (sl2Hom k i).range = rankOneGenerated k i := by
  ext g
  constructor
  · rintro ⟨x, rfl⟩
    exact ((rankOneEquiv k i).symm x).property
  · intro hg
    refine ⟨rankOneEquiv k i ⟨g, hg⟩, ?_⟩
    change ((rankOneEquiv k i).symm (rankOneEquiv k i ⟨g, hg⟩)).val = g
    rw [MulEquiv.symm_apply_apply]

end Feit.TypeA4PairRankOneSL2MapR22
