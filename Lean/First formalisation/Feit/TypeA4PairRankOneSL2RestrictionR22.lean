import Feit.TypeA4PairRankOneStringBlockR22
import Feit.TypeA4PairRankOneGeneratedCellsR22
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-! The actual determinant-one restriction of the fixed-i generated
subgroup to an adjacent ordinary two-string. Both invariance and the
determinant condition are derived from the original generators. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairRankOneSL2RestrictionR22
open TypeA4PairGlueReflectionR20 TypeA4PairRootDatumR21
open TypeA4PairIntegralRootMatricesR21 TypeA4PairRootParametersR21
open TypeA4PairOppositeRootParametersR21
open TypeA4PairRankOneStringBlockR22 TypeA4PairRankOneGeneratedCellsR22

attribute [local instance] rootFintype

variable (k : Type*) [Field k]

def Good (i j : Fin 8) (g : (Matrix Index Index k)ˣ) : Prop :=
  Acts k i j g.val (block k i j g.val) ∧ (block k i j g.val).det = 1

theorem good_one (i j : Fin 8)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1) : Good k i j 1 := by
  change Acts k i j 1 (block k i j 1) ∧ (block k i j 1).det = 1
  rw [block_one k i j hc]
  exact ⟨acts_one k i j, Matrix.det_one⟩

theorem good_root (i j : Fin 8)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1) (s : k) :
    Good k i j (rootHom k i (Multiplicative.ofAdd s)) := by
  constructor
  · rw [block_root k i j hc]
    exact root_acts k i j hc s
  · rw [block_root k i j hc]
    simp

theorem good_opposite (i j : Fin 8)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1) (t : k) :
    Good k i j (oppositeRootHom k i (Multiplicative.ofAdd t)) := by
  constructor
  · rw [block_opposite k i j hc]
    exact opposite_acts k i j hc t
  · rw [block_opposite k i j hc]
    simp

theorem good_mul (i j : Fin 8)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1)
    (g h : (Matrix Index Index k)ˣ) (hg : Good k i j g) (hh : Good k i j h) :
    Good k i j (g * h) := by
  have hb := block_mul k i j hc g.val h.val hg.1 hh.1
  constructor
  · rw [Units.val_mul, hb]
    exact acts_mul k i j g.val h.val _ _ hg.1 hh.1
  · rw [Units.val_mul, hb, Matrix.det_mul, hg.2, hh.2, one_mul]

theorem good_of_mem (i j : Fin 8)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1)
    (g : (Matrix Index Index k)ˣ) (hg : g ∈ rankOneGenerated k i) : Good k i j g := by
  refine Subgroup.closure_induction_right
    (p := fun g _ => Good k i j g) (good_one k i j hc) ?_ ?_ hg
  · intro x hx y hy hp
    rcases hy with ⟨s, rfl⟩ | ⟨t, rfl⟩
    · exact good_mul k i j hc x _ hp (good_root k i j hc s)
    · exact good_mul k i j hc x _ hp (good_opposite k i j hc t)
  · intro x hx y hy hp
    rcases hy with ⟨s, rfl⟩ | ⟨t, rfl⟩
    · simpa only [ofAdd_neg, MonoidHom.map_inv] using
        good_mul k i j hc x _ hp (good_root k i j hc (-s))
    · simpa only [ofAdd_neg, MonoidHom.map_inv] using
        good_mul k i j hc x _ hp (good_opposite k i j hc (-t))

def toSL2 (i j : Fin 8)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1) :
    rankOneGenerated k i →* Matrix.SpecialLinearGroup (Fin 2) k where
  toFun g := ⟨block k i j g.val.val, (good_of_mem k i j hc g.val g.property).2⟩
  map_one' := by
    apply Subtype.ext
    exact block_one k i j hc
  map_mul' g h := by
    apply Subtype.ext
    exact block_mul k i j hc g.val.val h.val.val
      (good_of_mem k i j hc g.val g.property).1
      (good_of_mem k i j hc h.val h.property).1

theorem toSL2_val (i j : Fin 8)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1) (g : rankOneGenerated k i) :
    (toSL2 k i j hc g : Matrix (Fin 2) (Fin 2) k) = block k i j g.val.val := rfl

theorem toSL2_root (i j : Fin 8)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1) (s : k) :
    (toSL2 k i j hc ⟨rootHom k i (Multiplicative.ofAdd s), root_mem k i s⟩ :
      Matrix (Fin 2) (Fin 2) k) = !![1, s; 0, 1] := block_root k i j hc s

theorem toSL2_opposite (i j : Fin 8)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1) (t : k) :
    (toSL2 k i j hc ⟨oppositeRootHom k i (Multiplicative.ofAdd t), opposite_mem k i t⟩ :
      Matrix (Fin 2) (Fin 2) k) = !![1, 0; t, 1] := block_opposite k i j hc t

end Feit.TypeA4PairRankOneSL2RestrictionR22
