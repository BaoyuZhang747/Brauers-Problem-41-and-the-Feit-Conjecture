import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Literal six-coordinate arithmetic from the original twisted E6 anti-line
argument. Bourbaki nodes are 1,2,3,4,5,6; Fin indices are one less.
These certificates do not identify an algebraic centralizer or a character. -/
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

namespace Feit.E6TwistedAntiOriginalCoordinatesR52

abbrev Vec := Fin 6 → ℤ
abbrev Mat := Matrix (Fin 6) (Fin 6) ℤ

def cartan : Mat := !![
  2,0,-1,0,0,0;
  0,2,0,-1,0,0;
  -1,0,2,-1,0,0;
  0,-1,-1,2,-1,0;
  0,0,0,-1,2,-1;
  0,0,0,0,-1,2]

def simple : Fin 6 → Vec := ![
  ![1,0,0,0,0,0], ![0,1,0,0,0,0], ![0,0,1,0,0,0],
  ![0,0,0,1,0,0], ![0,0,0,0,1,0], ![0,0,0,0,0,1]]
def gamma (v : Vec) : Vec := ![v 5,v 1,v 4,v 3,v 2,v 0]
def reflection (i : Fin 6) (v : Vec) : Vec :=
  v - (cartan.mulVec v i) • simple i
def word (w : List (Fin 6)) (v : Vec) : Vec :=
  w.foldl (fun x i => reflection i x) v

def v2 : Vec := ![2,2,3,4,3,2]
def v4 : Vec := ![3,4,6,8,6,3]
def mu : Vec := ![1,2,0,0,0,-1]
def r : Vec := ![1,0,1,1,1,0]
def gammaR : Vec := ![0,0,1,1,1,1]
def b1 : Vec := ![0,1,1,2,1,0]
def b2 : Vec := ![1,1,1,2,1,1]
def y : Vec := ![1,0,2,0,-2,-1]
def roots : Fin 5 → Vec := ![r,simple 1,gammaR,b1,b2]
def pairing (u v : Vec) : ℤ := u ⬝ᵥ cartan.mulVec v

theorem original_parameter_pairings :
    cartan.mulVec v2 = (![1,0,0,0,0,1] : Vec) ∧
    cartan.mulVec v4 = (![0,0,1,0,1,0] : Vec) := by decide

theorem original_gamma_parameters : gamma v2 = v2 ∧ gamma v4 = v4 := by decide

def residue2 : Fin 6 → ZMod 2 := fun i => v2 i
def residue4 : Fin 6 → ZMod 4 := fun i => v4 i

theorem original_residue2_order : addOrderOf residue2 = 2 := by
  haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
  exact addOrderOf_eq_prime (by decide) (by decide)

theorem original_residue4_order : addOrderOf residue4 = 4 := by
  haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
  exact addOrderOf_eq_prime_pow (p := 2) (n := 1) (by decide) (by decide)

theorem original_mu_gamma : gamma mu = -mu + (4 : ℤ) • simple 1 := by decide

/-- The manuscript word is applied successively from left to right. -/
theorem original_fifteen_reflections :
    word [2,5,4,3,2,0,4,5,3,1,2,4,3,2,4] mu = v4 := by decide

/-- These explicit reflection words certify root membership without a norm test. -/
theorem original_root_words :
    word [3,2,0] (simple 4) = r ∧
    word [4,3,2] (simple 5) = gammaR ∧
    word [3,2,1,3] (simple 4) = b1 ∧
    word [4,3,2,1,3,0] (simple 5) = b2 := by decide

theorem original_five_root_gram :
    (fun i j : Fin 5 => pairing (roots i) (roots j)) =
      (!![2,-1,0,0,0; -1,2,-1,0,0; 0,-1,2,0,0;
        0,0,0,2,0; 0,0,0,0,2] : Matrix (Fin 5) (Fin 5) ℤ) := by
  funext i j
  fin_cases i <;> fin_cases j <;> decide

theorem original_gamma_roots :
    gamma r = gammaR ∧ gamma gammaR = r ∧
    gamma (simple 1) = simple 1 ∧ gamma b1 = b1 ∧ gamma b2 = b2 := by decide

theorem original_central_line :
    gamma y = -y ∧ ∀ i : Fin 5, pairing (roots i) y = 0 := by decide

def a (v : Vec) : Vec := reflection 0 (reflection 5 v)

theorem original_a_mu : a mu = -mu + (4 : ℤ) • simple 1 := by decide

theorem original_a_roots :
    a r = gammaR ∧ a gammaR = r ∧ a (simple 1) = simple 1 ∧
    a b1 = b2 ∧ a b2 = b1 := by decide

/-- q=4k+3; this integral vector is the actual (q gamma(mu)-mu)/4. -/
def parameterCharacter (k : ℤ) : Vec :=
  (-(k+1)) • mu + (4*k+3) • simple 1

theorem original_character_integrality (k : ℤ) :
    (4 : ℤ) • parameterCharacter k = (4*k+3) • gamma mu - mu := by
  funext i
  fin_cases i <;>
    simp [parameterCharacter, gamma, mu, simple] <;> ring

theorem original_character_pairings (k : ℤ) :
    cartan.mulVec (parameterCharacter k) =
      (![-2*k-2,4*k+2,k+1,-2*k-1,-k-1,2*k+2] : Vec) := by
  funext i
  fin_cases i <;>
    simp [parameterCharacter, mu, simple, cartan, Matrix.mulVec,
      dotProduct, Fin.sum_univ_succ] <;> ring

theorem original_square_pairing (k : ℤ) :
    cartan.mulVec (parameterCharacter k) 0 +
      cartan.mulVec (parameterCharacter k) 5 = 0 := by
  rw [original_character_pairings]
  change (-2*k-2)+(2*k+2)=0
  ring

theorem original_nontrivial_two_torsion_pairing (k : ℤ) :
    cartan.mulVec (parameterCharacter k) 3 = -2*k-1 ∧
      ∃ z : ℤ, cartan.mulVec (parameterCharacter k) 3 = 2*z+1 := by
  rw [original_character_pairings]
  refine ⟨rfl, -k-1, ?_⟩
  change -2*k-1 = 2*(-k-1)+1
  ring

end Feit.E6TwistedAntiOriginalCoordinatesR52
