import Feit.E6TwistedAntiOriginalCoordinatesR52

/-! Finite integer identities for the original E6 zero-parameter argument.
We reuse the Bourbaki simple-root basis and reflections already checked in R52.
The retained `word` applies its list from left to right, so each displayed
group product below is encoded by its reversed, zero-based list.
No algebraic-group representative, root subgroup, or character is constructed. -/
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

namespace Feit.E6ZeroOriginalWeylWordsR53

open E6TwistedAntiOriginalCoordinatesR52

/-- The action of c = s1 s4 s6 s2 s3 s5, with the rightmost factor first. -/
def c (v : Vec) : Vec := word [4,2,1,5,3,0] v

/-- The highest-root coordinate vector in this same simple-root basis. -/
def highestRoot : Vec := ![1,2,2,3,2,1]

/-- The action of w = s4 (s3 s5) (s1 s6) s4 (s3 s5) s4. -/
def inverter (v : Vec) : Vec := word [3,4,2,3,5,0,4,2,3] v

private theorem reflection_formula (i : Fin 6) (v : Vec) :
    reflection i v = (![
      ![-v 0+v 2,v 1,v 2,v 3,v 4,v 5],
      ![v 0,-v 1+v 3,v 2,v 3,v 4,v 5],
      ![v 0,v 1,v 0-v 2+v 3,v 3,v 4,v 5],
      ![v 0,v 1,v 2,v 1+v 2-v 3+v 4,v 4,v 5],
      ![v 0,v 1,v 2,v 3,v 3-v 4+v 5,v 5],
      ![v 0,v 1,v 2,v 3,v 4,v 4-v 5]] : Fin 6 → Vec) i := by
  funext j
  fin_cases i <;> fin_cases j <;>
    simp [reflection, cartan, simple, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ] <;> ring

/-- Explicit action obtained from the original reflection word, not assumed. -/
theorem original_c_formula (v : Vec) :
    c v = (![-v 2+v 3,-v 1+v 3,v 0-v 2+v 3,
      v 0-v 1-v 2+2*v 3-v 4+v 5,v 3-v 4+v 5,v 3-v 4] : Vec) := by
  funext i
  fin_cases i <;> simp [c, word, reflection_formula] <;> ring

/-- The original sixth power is minus the pinned diagram permutation. -/
theorem original_c_six (v : Vec) : (c^[6]) v = -gamma v := by
  change c (c (c (c (c (c v))))) = -gamma v
  funext i
  fin_cases i <;> simp [original_c_formula, gamma] <;> ring

/-- The original inverter sends alpha2 to theta-alpha2 in the same basis. -/
theorem original_inverter_alpha2 :
    inverter (simple 1) = highestRoot - simple 1 := by decide

end Feit.E6ZeroOriginalWeylWordsR53
