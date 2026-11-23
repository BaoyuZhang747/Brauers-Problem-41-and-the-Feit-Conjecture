import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Concrete D4 cocharacters in the current A2 triality argument. These are
the exact four-coordinate roots in the ORIGINAL ADJOINT group (manuscript
lines 5--8), regular Borel cocharacter, and one-graph
parabolic cocharacter. The matrix is the retained corrected simple-root-cycle
matrix, not the rejected earlier transcription. No algebraic group or
cohomology conclusion is inferred merely from these finite root calculations.
The parabolic vector has odd coordinate sum and is not a literal Spin
cocharacter; on the simply connected dual its doubled ray must be used.
-/

namespace Feit.EvenDTrialityA2CocharactersR43
open scoped Matrix BigOperators

def regular : Fin 4 → ℤ := ![3, 2, 1, 0]
def parabolic : Fin 4 → ℤ := ![-1, 1, 1, 0]
def sign (s : Bool) : ℤ := if s then 1 else -1

/-- The standard root with ordered distinct support coordinates. -/
def root (i j : Fin 4) (s t : Bool) : Fin 4 → ℤ :=
  fun k => (if k = i then sign s else 0) + (if k = j then sign t else 0)

def pairing (x y : Fin 4 → ℤ) : ℤ := ∑ i, x i * y i

/-- The integral cocharacter (3,2,1,0) is regular for every D4 root. -/
theorem regular_root_pairing (i j : Fin 4) (hij : i < j) (s t : Bool) :
    pairing (root i j s t) regular ≠ 0 := by
  revert i j s t
  decide

/-- Exactly the six A2 roots vanish on (-1,1,1,0):
plus/minus(e1+e2), plus/minus(e1+e3), plus/minus(e2-e3). -/
theorem parabolic_zero_roots (i j : Fin 4) (hij : i < j) (s t : Bool) :
    pairing (root i j s t) parabolic = 0 ↔
      (i = 0 ∧ j = 1 ∧ s = t) ∨
      (i = 0 ∧ j = 2 ∧ s = t) ∨
      (i = 1 ∧ j = 2 ∧ s ≠ t) := by
  revert i j s t
  decide

def gamma : Matrix (Fin 4) (Fin 4) ℚ :=
  !![1/2, 1/2, 1/2, 1/2;
     1/2, 1/2, -1/2, -1/2;
     1/2, -1/2, 1/2, -1/2;
     -1/2, 1/2, 1/2, -1/2]

def graphInvolution : Matrix (Fin 4) (Fin 4) ℚ :=
  !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, -1]

def regularQ : Fin 4 → ℚ := ![3, 2, 1, 0]
def parabolicQ : Fin 4 → ℚ := ![-1, 1, 1, 0]

theorem gamma_regular : gamma.mulVec regularQ = regularQ := by
  ext i
  fin_cases i <;> norm_num [gamma, regularQ, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

theorem involution_regular : graphInvolution.mulVec regularQ = regularQ := by
  ext i
  fin_cases i <;> norm_num [graphInvolution, regularQ, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

theorem involution_parabolic : graphInvolution.mulVec parabolicQ = parabolicQ := by
  ext i
  fin_cases i <;> norm_num [graphInvolution, parabolicQ, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

/-- The A2 root plane is fixed pointwise by the explicit triality generator. -/
theorem gamma_A2_plane (a b : ℚ) :
    gamma.mulVec ![b, a, b-a, 0] = ![b, a, b-a, 0] := by
  ext i
  fin_cases i <;> simp [gamma, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

/-- The chosen standard simple roots, in the manuscript's numbering. -/
def simple : Fin 4 → Fin 4 → ℚ :=
  ![![1,-1,0,0], ![0,1,-1,0], ![0,0,1,-1], ![0,0,1,1]]

def trialityIndex : Fin 4 → Fin 4 := ![2,1,3,0]
def involutionIndex : Fin 4 → Fin 4 := ![0,1,3,2]

/-- Certify the corrected matrix against the actual outer-node cycle. -/
theorem gamma_simple (i : Fin 4) : gamma.mulVec (simple i) = simple (trialityIndex i) := by
  fin_cases i <;> ext j <;> fin_cases j <;>
    norm_num [gamma, simple, trialityIndex, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> decide

theorem involution_simple (i : Fin 4) :
    graphInvolution.mulVec (simple i) = simple (involutionIndex i) := by
  fin_cases i <;> ext j <;> fin_cases j <;>
    norm_num [graphInvolution, simple, involutionIndex, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> decide

end Feit.EvenDTrialityA2CocharactersR43





