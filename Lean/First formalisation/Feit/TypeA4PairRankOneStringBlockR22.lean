import Feit.TypeA4PairRankOneCellCoordinatesR22
import Mathlib.LinearAlgebra.Matrix.Notation

/-! The literal two-string block of the original root matrices. The ordered
labels are the reflected adjacent root followed by that adjacent root.
No invariant subspace or SL2 comparison is supplied. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairRankOneStringBlockR22
open TypeA4PairGlueReflectionR20 TypeA4PairRootDatumR21
open TypeA4PairIntegralRootMatricesR21 TypeA4PairRootParametersR21
open TypeA4PairRootColumnsR21 TypeA4PairOppositeRootParametersR21
open TypeA4PairRankOneCellCoordinatesR22

attribute [local instance] rootFintype

variable (k : Type*) [CommRing k]

def stringVector (i j : Fin 8) (v : Fin 2 → k) : Index → k :=
  v 0 • rootVector k (reflectionPerm (basisRoot i) (basisRoot j)) +
    v 1 • rootVector k (basisRoot j)

def coordinates (i j : Fin 8) (v : Index → k) : Fin 2 → k :=
  ![v (.inr (reflectionPerm (basisRoot i) (basisRoot j))), v (.inr (basisRoot j))]

def block (i j : Fin 8) (M : Matrix Index Index k) : Matrix (Fin 2) (Fin 2) k :=
  !![M (.inr (reflectionPerm (basisRoot i) (basisRoot j)))
        (.inr (reflectionPerm (basisRoot i) (basisRoot j))),
      M (.inr (reflectionPerm (basisRoot i) (basisRoot j))) (.inr (basisRoot j));
     M (.inr (basisRoot j)) (.inr (reflectionPerm (basisRoot i) (basisRoot j))),
      M (.inr (basisRoot j)) (.inr (basisRoot j))]

def Acts (i j : Fin 8) (M : Matrix Index Index k) (A : Matrix (Fin 2) (Fin 2) k) : Prop :=
  ∀ v, M.mulVecLin (stringVector k i j v) = stringVector k i j (A.mulVecLin v)

theorem coordinates_stringVector (i j : Fin 8)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1) (v : Fin 2 → k) :
    coordinates k i j (stringVector k i j v) = v := by
  have hn := reflected_ne i j hc
  ext a
  fin_cases a <;> simp [coordinates, stringVector, rootVector, Pi.single_apply, hn, hn.symm]

theorem stringVector_injective (i j : Fin 8)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1) :
    Function.Injective (stringVector k i j) := by
  intro v w h
  simpa only [coordinates_stringVector k i j hc] using congrArg (coordinates k i j) h

theorem coordinates_mulVec_stringVector (i j : Fin 8)
    (M : Matrix Index Index k) (v : Fin 2 → k) :
    coordinates k i j (M.mulVecLin (stringVector k i j v)) = (block k i j M).mulVecLin v := by
  have hM : M.mulVecLin (stringVector k i j v) =
      v 0 • M.col (.inr (reflectionPerm (basisRoot i) (basisRoot j))) +
        v 1 • M.col (.inr (basisRoot j)) := by
    simp only [stringVector, map_add, map_smul, Matrix.mulVecLin_apply,
      rootVector, Matrix.mulVec_single_one]
  rw [hM]
  ext a
  fin_cases a <;> simp [coordinates, block, Matrix.col_apply,
    Matrix.mulVecLin_apply, Matrix.mulVec, Matrix.vec2_dotProduct, Matrix.vecHead, Matrix.vecTail, mul_comm]

theorem block_eq_of_acts (i j : Fin 8)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1)
    (M : Matrix Index Index k) (A : Matrix (Fin 2) (Fin 2) k) (h : Acts k i j M A) :
    block k i j M = A := by
  apply Matrix.ext_of_mulVec_single
  intro a
  have he := congrArg (coordinates k i j) (h (Pi.single a 1))
  rw [coordinates_mulVec_stringVector, coordinates_stringVector k i j hc] at he
  exact he

theorem acts_one (i j : Fin 8) : Acts k i j 1 1 := by
  intro v
  simp only [Matrix.mulVecLin_one, LinearMap.id_apply]

theorem acts_mul (i j : Fin 8) (M N : Matrix Index Index k)
    (A B : Matrix (Fin 2) (Fin 2) k) (hM : Acts k i j M A) (hN : Acts k i j N B) :
    Acts k i j (M * N) (A * B) := by
  intro v
  simp only [Matrix.mulVecLin_mul, LinearMap.comp_apply]
  rw [hN, hM]

theorem block_one (i j : Fin 8)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1) : block k i j 1 = 1 :=
  block_eq_of_acts k i j hc 1 1 (acts_one k i j)

theorem block_mul (i j : Fin 8)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1)
    (M N : Matrix Index Index k)
    (hM : Acts k i j M (block k i j M)) (hN : Acts k i j N (block k i j N)) :
    block k i j (M * N) = block k i j M * block k i j N :=
  block_eq_of_acts k i j hc _ _ (acts_mul k i j M N _ _ hM hN)

theorem root_acts (i j : Fin 8)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1) (s : k) :
    Acts k i j (rootHom k i (Multiplicative.ofAdd s)).val !![1, s; 0, 1] := by
  have h := ordinary_actions k i j hc s 0
  intro v
  rw [stringVector, map_add, map_smul, map_smul, h.2.1, h.1]
  simp [stringVector, Matrix.mulVecLin_apply, Matrix.mulVec, Matrix.vec2_dotProduct, Matrix.vecHead, Matrix.vecTail] <;> module

theorem opposite_acts (i j : Fin 8)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1) (t : k) :
    Acts k i j (oppositeRootHom k i (Multiplicative.ofAdd t)).val !![1, 0; t, 1] := by
  have h := ordinary_actions k i j hc 0 t
  intro v
  rw [stringVector, map_add, map_smul, map_smul, h.2.2.2, h.2.2.1]
  simp [stringVector, Matrix.mulVecLin_apply, Matrix.mulVec, Matrix.vec2_dotProduct, Matrix.vecHead, Matrix.vecTail] <;> module

theorem block_root (i j : Fin 8)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1) (s : k) :
    block k i j (rootHom k i (Multiplicative.ofAdd s)).val = !![1, s; 0, 1] :=
  block_eq_of_acts k i j hc _ _ (root_acts k i j hc s)

theorem block_opposite (i j : Fin 8)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1) (t : k) :
    block k i j (oppositeRootHom k i (Multiplicative.ofAdd t)).val = !![1, 0; t, 1] :=
  block_eq_of_acts k i j hc _ _ (opposite_acts k i j hc t)

end Feit.TypeA4PairRankOneStringBlockR22
