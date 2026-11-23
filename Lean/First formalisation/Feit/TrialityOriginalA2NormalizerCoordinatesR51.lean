import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The original T4 normalizer calculation for the nonisolated triality
A2 central torus. Coordinates are the manuscript's e1,e2,e3,e4.
These literal reflection matrices and the two root equations are on the
rational cocharacter space; identifying them with the original root datum
is the precise standard root-reflection dictionary, not a new group model. -/
noncomputable section
set_option Elab.async false
namespace Feit.TrialityOriginalA2NormalizerCoordinatesR51
open scoped Matrix

def reflection13 : Matrix (Fin 4) (Fin 4) ℚ :=
  !![0,0,1,0; 0,1,0,0; 1,0,0,0; 0,0,0,1]
def reflection24plus : Matrix (Fin 4) (Fin 4) ℚ :=
  !![1,0,0,0; 0,0,0,-1; 0,0,1,0; 0,-1,0,0]
def reflection24minus : Matrix (Fin 4) (Fin 4) ℚ :=
  !![1,0,0,0; 0,0,0,1; 0,0,1,0; 0,1,0,0]
def normalizerWord : Matrix (Fin 4) (Fin 4) ℚ :=
  reflection13 * reflection24plus * reflection24minus

def centralPlane (a b : ℚ) : Fin 4 → ℚ := ![a,-a,-a,b]
def subsystemBase : Fin 2 → Fin 4 → ℚ :=
  ![![0,1,-1,0], ![-1,-1,0,0]]

theorem original_word_matrix :
    normalizerWord = !![0,0,1,0; 0,-1,0,0; 1,0,0,0; 0,0,0,-1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [normalizerWord, reflection13, reflection24plus, reflection24minus,
      Matrix.mul_apply, Fin.sum_univ_succ]

theorem original_central_plane (v : Fin 4 → ℚ)
    (hhighest : v 0 + v 1 = 0) (halpha2 : v 1 - v 2 = 0) :
    v = centralPlane (v 0) (v 3) := by
  have h1 : v 1 = -(v 0) := eq_neg_of_add_eq_zero_right hhighest
  have h2 : v 2 = v 1 := (sub_eq_zero.mp halpha2).symm
  ext i
  fin_cases i <;> simp [centralPlane, h1, h2]

theorem original_word_inverts_centre (a b : ℚ) :
    normalizerWord.mulVec (centralPlane a b) = -(centralPlane a b) := by
  rw [original_word_matrix]
  ext i
  fin_cases i <;> simp [centralPlane, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

theorem original_word_swaps_base :
    normalizerWord.mulVec (subsystemBase 0) = subsystemBase 1 ∧
    normalizerWord.mulVec (subsystemBase 1) = subsystemBase 0 := by
  rw [original_word_matrix]
  constructor <;> ext i <;> fin_cases i <;>
    norm_num [subsystemBase, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

end Feit.TrialityOriginalA2NormalizerCoordinatesR51
