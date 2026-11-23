import Feit.E7OrderFourOriginalRootMatricesR50

/-! The node-one/six coordinates in the original D4 toral proof.
The Weyl matrix, its involution, isometry and extended-root action are
literally the already checked node-four v, so they are reused unchanged.
Only the new parameter and kernel-coordinate identities are checked here.
Root-system and algebraic-group identification remains a separate cited input. -/
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Feit.E7D4OriginalRootCoordinatesR51
open E7OrderFourOriginalRootMatricesR50

abbrev w : Mat := E7OrderFourOriginalRootMatricesR50.v
def omega1 : Vec := ![2,2,3,4,3,2,1]
def omega6 : Vec := ![2,3,4,6,5,4,2]
def parameter : Vec := omega1 + omega6
def toral : Vec := omega1 - omega6

theorem original_involution : w * w = 1 := original_v_involution
theorem original_isometry : w.transpose * cartan * w = cartan := original_v_isometry
theorem original_extended_roots :
    ∀ i : Fin 8, w.mulVec (root i) = root (vPermutation i) := original_v_extended_roots

theorem original_fundamental_pairings :
    cartan.mulVec omega1 = root 1 ∧ cartan.mulVec omega6 = root 6 ∧
    cartan.mulVec twiceOmega7 = (2 : ℤ) • root 7 := by decide

theorem original_toral_coordinates :
    toral = (![0,-1,-1,-2,-2,-2,-1] : Vec) := by decide

theorem original_parameter_pairings :
    cartan.mulVec parameter = (![1,0,0,0,0,1,0] : Vec) := by decide

theorem original_w_toral : w.mulVec toral = -toral := by decide

/-- The correction is exactly four omega7 in integral coordinates. -/
theorem original_w_parameter :
    w.mulVec parameter = parameter - (2 : ℤ) • twiceOmega7 := by decide

theorem original_kernel_coordinates :
    (2 : ℤ) • root 1 = -root 0 - root 2 - (2 : ℤ) • root 3 -
      (2 : ℤ) • root 4 - root 5 + toral ∧
    (2 : ℤ) • root 6 = -root 2 - root 3 - (2 : ℤ) • root 4 -
      (2 : ℤ) • root 5 - root 7 - toral ∧
    twiceOmega7 = -root 0 + root 7 - toral := by decide

#check original_involution
#check original_isometry
#check original_extended_roots
#check original_fundamental_pairings
#check original_toral_coordinates
#check original_parameter_pairings
#check original_w_toral
#check original_w_parameter
#check original_kernel_coordinates
end Feit.E7D4OriginalRootCoordinatesR51
