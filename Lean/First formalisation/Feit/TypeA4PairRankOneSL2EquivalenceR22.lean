import Feit.TypeA4PairRankOneSL2RestrictionR22
import Feit.TypeA4PairRankOneWeylCellCoordinatesR22
import Feit.SL2BruhatCoordinatesR19

/-! Faithfulness and surjectivity of the actual two-string restriction.
The adjacent label is then constructed from the original E8 Cartan matrix.
This identifies only the fixed-i generated matrix subgroup. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairRankOneSL2EquivalenceR22
open TypeA4PairGlueReflectionR20 TypeA4PairRootDatumR21
open TypeA4PairE8BasisR20 TypeA4PairE8ReflectionsR20
open TypeA4PairIntegralRootMatricesR21 TypeA4PairRootParametersR21
open TypeA4PairOppositeRootParametersR21 TypeA4PairCorootTorusR21
open TypeA4PairTorusMatricesR21 TypeA4PairRankOneGeneratedCellsR22
open TypeA4PairRankOneStringBlockR22 TypeA4PairRankOneSL2RestrictionR22
open TypeA4PairRankOneCellCoordinatesR22 TypeA4PairRankOneWeylCellCoordinatesR22
open SL2BruhatCoordinatesR19

attribute [local instance] rootFintype

variable (k : Type*) [Field k]

theorem eq_one_of_block (i j : Fin 8)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1)
    (g : (Matrix Index Index k)ˣ) (hg : g ∈ rankOneGenerated k i)
    (h : block k i j g.val = 1) : g = 1 := by
  have h00 := congrArg (fun A : Matrix (Fin 2) (Fin 2) k => A 0 0) h
  change g.val (.inr (reflectionPerm (basisRoot i) (basisRoot j)))
    (.inr (reflectionPerm (basisRoot i) (basisRoot j))) = 1 at h00
  rcases hasCell_of_mem k i g hg with ⟨t, a, s, he⟩ | ⟨a, s, he⟩
  · rw [he] at h00
    change (cell k i s a t).val (.inr (reflectionPerm (basisRoot i) (basisRoot j)))
      (.inr (reflectionPerm (basisRoot i) (basisRoot j))) = 1 at h00
    rw [cell_a_entry k i j hc] at h00
    have ha : a = 1 := Units.ext h00
    have ht : t = 0 := by
      have h10 := congrArg (fun A : Matrix (Fin 2) (Fin 2) k => A 1 0) h
      change g.val (.inr (basisRoot j))
        (.inr (reflectionPerm (basisRoot i) (basisRoot j))) = 0 at h10
      rw [he] at h10
      change (cell k i s a t).val (.inr (basisRoot j))
        (.inr (reflectionPerm (basisRoot i) (basisRoot j))) = 0 at h10
      rw [cell_at_entry k i j hc, ha] at h10
      simpa using h10
    have hs : s = 0 := by
      have h01 := congrArg (fun A : Matrix (Fin 2) (Fin 2) k => A 0 1) h
      change g.val (.inr (reflectionPerm (basisRoot i) (basisRoot j)))
        (.inr (basisRoot j)) = 0 at h01
      rw [he] at h01
      change (cell k i s a t).val (.inr (reflectionPerm (basisRoot i) (basisRoot j)))
        (.inr (basisRoot j)) = 0 at h01
      rw [cell_sa_entry k i j hc, ha] at h01
      simpa using h01
    rw [he, ha, hs, ht]
    simp only [ofAdd_zero, map_one, corootUnit, corootPoint_one, torusUnit_zero, mul_one]
  · rw [he] at h00
    change (weylCell k i a s).val (.inr (reflectionPerm (basisRoot i) (basisRoot j)))
      (.inr (reflectionPerm (basisRoot i) (basisRoot j))) = 1 at h00
    rw [weylCell_zero_entry k i j hc] at h00
    exact (zero_ne_one h00).elim

theorem toSL2_injective (i j : Fin 8)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1) :
    Function.Injective (toSL2 k i j hc) := by
  apply (injective_iff_map_eq_one (toSL2 k i j hc)).mpr
  intro g h
  apply Subtype.ext
  apply eq_one_of_block k i j hc g.val g.property
  exact congrArg (fun A : Matrix.SpecialLinearGroup (Fin 2) k =>
    (A : Matrix (Fin 2) (Fin 2) k)) h

theorem toSL2_surjective (i j : Fin 8)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1) :
    Function.Surjective (toSL2 k i j hc) := by
  have hu (s : k) : upper s ∈ (toSL2 k i j hc).range := by
    refine ⟨⟨rootHom k i (Multiplicative.ofAdd s), root_mem k i s⟩, ?_⟩
    apply Subtype.ext
    exact (toSL2_root k i j hc s).trans (upper_coe s).symm
  have hl (t : k) : lower t ∈ (toSL2 k i j hc).range := by
    refine ⟨⟨oppositeRootHom k i (Multiplicative.ofAdd t), opposite_mem k i t⟩, ?_⟩
    apply Subtype.ext
    exact (toSL2_opposite k i j hc t).trans (lower_coe t).symm
  have hgen := image_le_of_upper_lower
    (MonoidHom.id (Matrix.SpecialLinearGroup (Fin 2) k)) (toSL2 k i j hc).range hu hl
  intro g
  exact hgen ⟨g, rfl⟩

def localEquiv (i j : Fin 8)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1) :
    rankOneGenerated k i ≃* Matrix.SpecialLinearGroup (Fin 2) k :=
  MulEquiv.ofBijective (toSL2 k i j hc)
    ⟨toSL2_injective k i j hc, toSL2_surjective k i j hc⟩

def neighbor : Fin 8 → Fin 8 := ![2, 3, 0, 1, 3, 4, 5, 6]

theorem neighbor_pairing (i : Fin 8) :
    pairingHom (basisRoot i).val (basisRoot (neighbor i)).val = -1 := by
  change pairingHom (rootBasis i) (rootBasis (neighbor i)) = -1
  rw [pairingHom_basis]
  fin_cases i <;> decide

def rankOneEquiv (i : Fin 8) :
    rankOneGenerated k i ≃* Matrix.SpecialLinearGroup (Fin 2) k :=
  localEquiv k i (neighbor i) (neighbor_pairing i)

end Feit.TypeA4PairRankOneSL2EquivalenceR22
