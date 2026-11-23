import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul

/-! Exact original node-four lattice arithmetic, in the seven simple-root
coordinates. These are the retained u,v matrices, not an assumed factor
permutation. Identification with rational algebraic-group representatives
and ordinary versus shifted Deligne--Lusztig columns remains separate. -/
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Feit.E7OrderFourOriginalRootMatricesR50

abbrev Vec := Fin 7 → ℤ
abbrev Mat := Matrix (Fin 7) (Fin 7) ℤ

def cartan : Mat := !![
  2,0,-1,0,0,0,0;
  0,2,0,-1,0,0,0;
  -1,0,2,-1,0,0,0;
  0,-1,-1,2,-1,0,0;
  0,0,0,-1,2,-1,0;
  0,0,0,0,-1,2,-1;
  0,0,0,0,0,-1,2]

def u : Mat := !![
  1,0,-2,1,0,0,0;
  0,1,-2,1,0,0,0;
  0,0,-3,2,0,0,0;
  0,0,-4,3,0,0,0;
  0,0,-3,2,0,0,1;
  0,0,-2,1,0,1,0;
  0,0,-1,0,1,0,0]

def v : Mat := !![
  0,0,0,0,0,1,-2;
  0,1,0,0,0,0,-2;
  0,0,0,0,1,0,-3;
  0,0,0,1,0,0,-4;
  0,0,1,0,0,0,-3;
  1,0,0,0,0,0,-2;
  0,0,0,0,0,0,-1]

def root : Fin 8 → Vec := ![
  ![-2,-2,-3,-4,-3,-2,-1],
  ![1,0,0,0,0,0,0], ![0,1,0,0,0,0,0],
  ![0,0,1,0,0,0,0], ![0,0,0,1,0,0,0],
  ![0,0,0,0,1,0,0], ![0,0,0,0,0,1,0],
  ![0,0,0,0,0,0,1]]

def factorA : Fin 3 → Fin 8 := ![0,1,3]
def factorB : Fin 3 → Fin 8 := ![5,6,7]
def reverse : Fin 3 → Fin 3 := ![2,1,0]
def vPermutation : Fin 8 → Fin 8 := ![7,6,2,5,4,3,1,0]
def omega4 : Vec := ![4,6,8,12,9,6,3]
def twiceOmega7 : Vec := ![2,3,4,6,5,4,3]

theorem original_v_extended_roots :
    ∀ i : Fin 8, v.mulVec (root i) = root (vPermutation i) := by decide

theorem original_v_exchanges_factors :
    (∀ i : Fin 3, v.mulVec (root (factorA i)) = root (factorB (reverse i))) ∧
    (∀ i : Fin 3, v.mulVec (root (factorB i)) = root (factorA (reverse i))) ∧
    v.mulVec (root 2) = root 2 := by decide

theorem original_u_opposes_factors :
    (∀ i : Fin 3, u.mulVec (root (factorA i)) = root (factorA (reverse i))) ∧
    (∀ i : Fin 3, u.mulVec (root (factorB i)) = root (factorB (reverse i))) ∧
    u.mulVec (root 2) = root 2 := by decide

theorem original_u_involution : u * u = 1 := by decide
theorem original_v_involution : v * v = 1 := by decide
theorem original_commute : u * v = v * u := by decide
theorem original_u_isometry : u.transpose * cartan * u = cartan := by decide
theorem original_v_isometry : v.transpose * cartan * v = cartan := by decide

/-- The displayed difference belongs to 4Q, with its literal witness. -/
theorem original_u_parameter :
    u.mulVec omega4 + omega4 = (4 : ℤ) • (![1,2,2,4,3,2,1] : Vec) := by decide

/-- Here 2 * twiceOmega7 is 4 * omega7, avoiding rational coordinates. -/
theorem original_v_parameter :
    v.mulVec omega4 - omega4 - (2 : ℤ) • twiceOmega7 =
      (4 : ℤ) • (-twiceOmega7) := by decide

#check original_v_extended_roots
#check original_v_exchanges_factors
#check original_u_opposes_factors
#check original_u_involution
#check original_v_involution
#check original_commute
#check original_u_isometry
#check original_v_isometry
#check original_u_parameter
#check original_v_parameter
end Feit.E7OrderFourOriginalRootMatricesR50
