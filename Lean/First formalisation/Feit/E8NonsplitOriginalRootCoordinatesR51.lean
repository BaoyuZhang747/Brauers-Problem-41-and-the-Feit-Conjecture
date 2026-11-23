import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul

/-! The explicit Bourbaki coordinates used in e8_nonsplit.tex.
Twice the simple roots keeps every calculation over the integers. The
longest E7 action is minus one on nodes 1,...,7 and fixes the orthogonal
line e7+e8. Its actual order-three parameter action and exchange of the
A2 base are computed here. Primitivity uses the actual E8 root/coroot
e6+e7, not an ambient coordinate vector outside the E8 lattice. No algebraic-group representative or rational
Lang solution is assumed by these lattice statements. -/
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Feit.E8NonsplitOriginalRootCoordinatesR51

abbrev Vec := Fin 8 → ℤ
abbrev Mat := Matrix (Fin 8) (Fin 8) ℤ

def simpleTwice : Fin 8 → Vec := ![
  ![1,-1,-1,-1,-1,-1,-1,1],
  ![2,2,0,0,0,0,0,0],
  ![-2,2,0,0,0,0,0,0],
  ![0,-2,2,0,0,0,0,0],
  ![0,0,-2,2,0,0,0,0],
  ![0,0,0,-2,2,0,0,0],
  ![0,0,0,0,-2,2,0,0],
  ![0,0,0,0,0,-2,2,0]]

def omega7 : Vec := ![0,0,0,0,0,1,1,2]
def centreLine : Vec := ![0,0,0,0,0,0,1,1]
def b : Vec := ![0,0,0,0,0,-1,1,0]
def c : Vec := ![0,0,0,0,0,1,0,1]

def longest : Mat := !![
  -1,0,0,0,0,0,0,0;
  0,-1,0,0,0,0,0,0;
  0,0,-1,0,0,0,0,0;
  0,0,0,-1,0,0,0,0;
  0,0,0,0,-1,0,0,0;
  0,0,0,0,0,-1,0,0;
  0,0,0,0,0,0,0,1;
  0,0,0,0,0,0,1,0]

theorem original_node_seven_pairings :
    (∀ i : Fin 8, dotProduct (simpleTwice i) omega7 =
      if i = 6 then 2 else 0) ∧
    dotProduct centreLine omega7 = 3 ∧
    dotProduct centreLine (![0,0,0,0,0,1,1,0] : Vec) = 1 := by decide

theorem original_longest_on_E7 :
    (∀ i : Fin 7, longest.mulVec (simpleTwice i.castSucc) =
      -simpleTwice i.castSucc) ∧
    longest.mulVec centreLine = centreLine ∧
    longest * longest = 1 ∧ longest.transpose * longest = 1 := by decide

theorem original_parameter_and_A2_action :
    longest.mulVec omega7 + omega7 = (3 : ℤ) • centreLine ∧
    longest.mulVec b = c ∧ longest.mulVec c = b := by decide

end Feit.E8NonsplitOriginalRootCoordinatesR51
