import Feit.TypeA4PairCartanCertificateR20
import Mathlib.Algebra.BigOperators.Group.List.Defs

/-! An explicit integer reflection word for the A4-pair quarter-turn.
Matrices act on ROW vectors from the right. The word is chronological reflection
application order; a LinearEquiv List.prod consumer must reverse it.
Each three-letter block and each successive suffix has a separate small certificate.
The actual glue/basis/metric transport and root-pairing dictionary are separate gates. -/
namespace Feit.TypeA4QuarterTurnWordCertificateR20
open TypeA4PairCartanCertificateR20
open scoped BigOperators

/-- The reflection in simple-root coefficient i: a maps to a - (a*Cartan)_i e_i. -/
def reflectionMatrix (i : Fin 8) : Matrix (Fin 8) (Fin 8) ℤ :=
  fun j k =>
    (if j = k then 1 else 0) - (if k = i then CartanMatrix.E₈ j i else 0)

theorem reflectionMatrix_sq (i : Fin 8) :
    reflectionMatrix i * reflectionMatrix i = 1 := by
  fin_cases i <;> ext j k <;> fin_cases j <;> fin_cases k <;> decide

/-- Right multiplication sends (x0,...,x3,y0,...,y3) to (y0,...,y3,-x0,...,-x3). -/
def coordinateQuarterTurnMatrix : Matrix (Fin 8) (Fin 8) ℤ :=
  !![0, 0, 0, 0, -1, 0, 0, 0;
     0, 0, 0, 0, 0, -1, 0, 0;
     0, 0, 0, 0, 0, 0, -1, 0;
     0, 0, 0, 0, 0, 0, 0, -1;
     1, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0]

/-- The same operator in coefficients of the canonicalRows basis. -/
def quarterTurnCoefficients : Matrix (Fin 8) (Fin 8) ℤ :=
  !![-2, -3, -4, -6, -5, -3, -2, -1;
     0, 0, 0, 0, 0, 0, 0, -1;
     0, 0, 0, 0, 0, -1, 0, 0;
     0, 0, 0, 0, 0, 0, -1, 0;
     1, 1, 1, 2, 2, 2, 2, 1;
     0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0]

theorem quarterTurnCoefficients_sq :
    quarterTurnCoefficients * quarterTurnCoefficients = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

theorem quarterTurn_on_canonicalRows :
    quarterTurnCoefficients * canonicalRows =
      canonicalRows * coordinateQuarterTurnMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- The fifteen distinct three-reflection blocks appearing in the word. -/
def blocks : Fin 15 → Matrix (Fin 8) (Fin 8) ℤ :=
  ![!![-1, 0, -1, 0, 0, 0, 0, 0;
       0, -1, 0, 0, 0, 0, 0, 0;
       1, 0, 0, 0, 0, 0, 0, 0;
       0, 1, 1, 1, 0, 0, 0, 0;
       0, 0, 0, 0, 1, 0, 0, 0;
       0, 0, 0, 0, 0, 1, 0, 0;
       0, 0, 0, 0, 0, 0, 1, 0;
       0, 0, 0, 0, 0, 0, 0, 1],
    !![-1, 0, 0, 0, 0, 0, 0, 0;
       0, 0, 0, 1, 0, 0, 0, 0;
       1, 1, 1, 1, 0, 0, 0, 0;
       0, -1, 0, -1, 0, 0, 0, 0;
       0, 1, 0, 1, 1, 0, 0, 0;
       0, 0, 0, 0, 0, 1, 0, 0;
       0, 0, 0, 0, 0, 0, 1, 0;
       0, 0, 0, 0, 0, 0, 0, 1],
    !![0, 0, 1, 1, 0, 0, 0, 0;
       0, 1, 0, 1, 0, 0, 0, 0;
       -1, 0, -1, -1, 0, 0, 0, 0;
       1, 0, 1, 0, 0, 0, 0, 0;
       0, 0, 0, 1, 1, 0, 0, 0;
       0, 0, 0, 0, 0, 1, 0, 0;
       0, 0, 0, 0, 0, 0, 1, 0;
       0, 0, 0, 0, 0, 0, 0, 1],
    !![1, 0, 1, 1, 0, 0, 0, 0;
       0, 1, 0, 1, 0, 0, 0, 0;
       0, 0, -1, -1, 0, 0, 0, 0;
       0, 0, 1, 1, 1, 0, 0, 0;
       0, 0, 0, -1, -1, 0, 0, 0;
       0, 0, 0, 1, 1, 1, 0, 0;
       0, 0, 0, 0, 0, 0, 1, 0;
       0, 0, 0, 0, 0, 0, 0, 1],
    !![0, 0, 1, 0, 0, 0, 0, 0;
       0, 1, 0, 0, 0, 0, 0, 0;
       -1, 0, -1, 0, 0, 0, 0, 0;
       1, 0, 1, 1, 0, 0, 0, 0;
       0, 0, 0, 0, 1, 1, 0, 0;
       0, 0, 0, 0, 0, -1, 0, 0;
       0, 0, 0, 0, 0, 1, 1, 0;
       0, 0, 0, 0, 0, 0, 0, 1],
    !![1, 0, 0, 0, 0, 0, 0, 0;
       0, 0, 0, 1, 0, 0, 0, 0;
       0, 1, 1, 1, 0, 0, 0, 0;
       0, 0, 0, 0, 1, 0, 0, 0;
       0, -1, 0, -1, -1, 0, 0, 0;
       0, 1, 0, 1, 1, 1, 0, 0;
       0, 0, 0, 0, 0, 0, 1, 0;
       0, 0, 0, 0, 0, 0, 0, 1],
    !![1, 0, 1, 1, 1, 0, 0, 0;
       0, 1, 0, 1, 1, 0, 0, 0;
       0, 0, -1, -1, -1, 0, 0, 0;
       0, 0, 1, 0, 0, 0, 0, 0;
       0, 0, 0, 1, 0, 0, 0, 0;
       0, 0, 0, 0, 1, 1, 0, 0;
       0, 0, 0, 0, 0, 0, 1, 0;
       0, 0, 0, 0, 0, 0, 0, 1],
    !![1, 0, 0, 0, 0, 0, 0, 0;
       0, 1, 0, 0, 0, 0, 0, 0;
       0, 0, 1, 0, 0, 0, 0, 0;
       0, 0, 0, 1, 0, 0, 0, 0;
       0, 0, 0, 0, 1, 1, 1, 0;
       0, 0, 0, 0, 0, 0, -1, 0;
       0, 0, 0, 0, 0, -1, 0, 0;
       0, 0, 0, 0, 0, 1, 1, 1],
    !![1, 0, 0, 0, 0, 0, 0, 0;
       0, 1, 0, 0, 0, 0, 0, 0;
       0, 0, 1, 0, 0, 0, 0, 0;
       0, 0, 0, 1, 1, 0, 0, 0;
       0, 0, 0, 0, 0, 1, 0, 0;
       0, 0, 0, 0, -1, -1, 0, 0;
       0, 0, 0, 0, 1, 1, 1, 1;
       0, 0, 0, 0, 0, 0, 0, -1],
    !![1, 0, 0, 0, 0, 0, 0, 0;
       0, 1, 0, 0, 0, 0, 0, 0;
       0, 0, 1, 0, 0, 0, 0, 0;
       0, 0, 0, 1, 1, 0, 0, 0;
       0, 0, 0, 0, 0, 1, 0, 0;
       0, 0, 0, 0, 0, 0, 1, 0;
       0, 0, 0, 0, -1, -1, -1, 0;
       0, 0, 0, 0, 1, 1, 1, 1],
    !![1, 0, 1, 0, 0, 0, 0, 0;
       0, 0, 1, 1, 0, 0, 0, 0;
       0, 1, 0, 1, 0, 0, 0, 0;
       0, -1, -1, -1, 0, 0, 0, 0;
       0, 1, 1, 1, 1, 0, 0, 0;
       0, 0, 0, 0, 0, 1, 0, 0;
       0, 0, 0, 0, 0, 0, 1, 0;
       0, 0, 0, 0, 0, 0, 0, 1],
    !![-1, 0, -1, 0, 0, 0, 0, 0;
       0, 1, 1, 1, 0, 0, 0, 0;
       1, 0, 1, 1, 0, 0, 0, 0;
       0, 0, -1, -1, 0, 0, 0, 0;
       0, 0, 1, 1, 1, 0, 0, 0;
       0, 0, 0, 0, 0, 1, 0, 0;
       0, 0, 0, 0, 0, 0, 1, 0;
       0, 0, 0, 0, 0, 0, 0, 1],
    !![1, 0, 0, 0, 0, 0, 0, 0;
       0, 1, 0, 1, 0, 0, 0, 0;
       0, 0, 1, 1, 0, 0, 0, 0;
       0, 0, 0, 0, 1, 0, 0, 0;
       0, 0, 0, 0, 0, 1, 0, 0;
       0, 0, 0, -1, -1, -1, 0, 0;
       0, 0, 0, 1, 1, 1, 1, 0;
       0, 0, 0, 0, 0, 0, 0, 1],
    !![1, 0, 1, 0, 0, 0, 0, 0;
       0, 1, 0, 0, 0, 0, 0, 0;
       0, 0, -1, 0, 0, 0, 0, 0;
       0, 0, 1, 1, 0, 0, 0, 0;
       0, 0, 0, 0, 1, 1, 0, 0;
       0, 0, 0, 0, 0, 0, 1, 0;
       0, 0, 0, 0, 0, -1, -1, 0;
       0, 0, 0, 0, 0, 1, 1, 1],
    !![1, 0, 0, 0, 0, 0, 0, 0;
       0, 1, 0, 1, 0, 0, 0, 0;
       0, 0, 1, 1, 0, 0, 0, 0;
       0, 0, 0, 0, 1, 0, 0, 0;
       0, 0, 0, -1, -1, 0, 0, 0;
       0, 0, 0, 1, 1, 1, 0, 0;
       0, 0, 0, 0, 0, 0, 1, 1;
       0, 0, 0, 0, 0, 0, 0, -1]]

theorem block_00 :
    reflectionMatrix 0 * (reflectionMatrix 1 * reflectionMatrix 2) = blocks 0 := by
  ext j k
  fin_cases j <;> fin_cases k <;> decide

theorem block_01 :
    reflectionMatrix 0 * (reflectionMatrix 3 * reflectionMatrix 1) = blocks 1 := by
  ext j k
  fin_cases j <;> fin_cases k <;> decide

theorem block_02 :
    reflectionMatrix 2 * (reflectionMatrix 0 * reflectionMatrix 3) = blocks 2 := by
  ext j k
  fin_cases j <;> fin_cases k <;> decide

theorem block_03 :
    reflectionMatrix 2 * (reflectionMatrix 4 * reflectionMatrix 3) = blocks 3 := by
  ext j k
  fin_cases j <;> fin_cases k <;> decide

theorem block_04 :
    reflectionMatrix 2 * (reflectionMatrix 0 * reflectionMatrix 5) = blocks 4 := by
  ext j k
  fin_cases j <;> fin_cases k <;> decide

theorem block_05 :
    reflectionMatrix 4 * (reflectionMatrix 3 * reflectionMatrix 1) = blocks 5 := by
  ext j k
  fin_cases j <;> fin_cases k <;> decide

theorem block_06 :
    reflectionMatrix 2 * (reflectionMatrix 3 * reflectionMatrix 4) = blocks 6 := by
  ext j k
  fin_cases j <;> fin_cases k <;> decide

theorem block_07 :
    reflectionMatrix 5 * (reflectionMatrix 6 * reflectionMatrix 5) = blocks 7 := by
  ext j k
  fin_cases j <;> fin_cases k <;> decide

theorem block_08 :
    reflectionMatrix 5 * (reflectionMatrix 4 * reflectionMatrix 7) = blocks 8 := by
  ext j k
  fin_cases j <;> fin_cases k <;> decide

theorem block_09 :
    reflectionMatrix 6 * (reflectionMatrix 5 * reflectionMatrix 4) = blocks 9 := by
  ext j k
  fin_cases j <;> fin_cases k <;> decide

theorem block_10 :
    reflectionMatrix 3 * (reflectionMatrix 1 * reflectionMatrix 2) = blocks 10 := by
  ext j k
  fin_cases j <;> fin_cases k <;> decide

theorem block_11 :
    reflectionMatrix 0 * (reflectionMatrix 3 * reflectionMatrix 2) = blocks 11 := by
  ext j k
  fin_cases j <;> fin_cases k <;> decide

theorem block_12 :
    reflectionMatrix 5 * (reflectionMatrix 4 * reflectionMatrix 3) = blocks 12 := by
  ext j k
  fin_cases j <;> fin_cases k <;> decide

theorem block_13 :
    reflectionMatrix 2 * (reflectionMatrix 6 * reflectionMatrix 5) = blocks 13 := by
  ext j k
  fin_cases j <;> fin_cases k <;> decide

theorem block_14 :
    reflectionMatrix 4 * (reflectionMatrix 3 * reflectionMatrix 7) = blocks 14 := by
  ext j k
  fin_cases j <;> fin_cases k <;> decide

/-- Suffix products of the twenty blocks, explicitly tabulated to avoid a large unfolding. -/
def tails : Fin 20 → Matrix (Fin 8) (Fin 8) ℤ :=
  ![!![-2, -3, -4, -6, -5, -3, -2, -1;
       0, 0, 0, 0, 0, 0, 0, -1;
       0, 0, 0, 0, 0, -1, 0, 0;
       0, 0, 0, 0, 0, 0, -1, 0;
       1, 1, 1, 2, 2, 2, 2, 1;
       0, 0, 1, 0, 0, 0, 0, 0;
       0, 0, 0, 1, 0, 0, 0, 0;
       0, 1, 0, 0, 0, 0, 0, 0],
    !![0, 0, 0, 0, 0, -1, 0, 0;
       0, 0, 0, 0, 0, 0, 0, 1;
       2, 3, 4, 6, 5, 4, 2, 1;
       -2, -3, -4, -6, -5, -4, -3, -2;
       1, 1, 1, 2, 2, 2, 2, 1;
       0, 0, 1, 0, 0, 0, 0, 0;
       0, 0, 0, 1, 0, 0, 0, 0;
       0, 1, 0, 0, 0, 0, 0, 0],
    !![0, 0, 0, 0, 0, 1, 0, 0;
       2, 3, 4, 6, 5, 4, 3, 1;
       0, 0, 0, 0, 0, -1, -1, -1;
       0, 0, 0, 0, 0, 0, 0, 1;
       -1, -2, -3, -4, -3, -2, -1, -1;
       0, 0, 1, 0, 0, 0, 0, 0;
       0, 0, 0, 1, 0, 0, 0, 0;
       0, 1, 0, 0, 0, 0, 0, 0],
    !![0, 0, 0, 0, 0, 0, 1, 1;
       2, 3, 4, 6, 5, 3, 2, 1;
       0, 0, 0, 0, 0, 0, -1, 0;
       0, 0, 0, 0, 0, 1, 1, 0;
       -1, -2, -3, -4, -3, -3, -2, -1;
       0, 0, 1, 0, 0, 0, 0, 0;
       0, 0, 0, 1, 0, 0, 0, 0;
       0, 1, 0, 0, 0, 0, 0, 0],
    !![0, 0, 0, 0, 0, 0, 0, 1;
       1, 1, 1, 2, 2, 1, 0, 0;
       -1, -2, -3, -4, -3, -2, -1, -1;
       1, 2, 3, 4, 3, 2, 2, 1;
       0, 0, 0, 0, 0, 1, 0, 0;
       -1, -2, -2, -4, -3, -3, -2, -1;
       0, 0, 0, 1, 0, 0, 0, 0;
       0, 1, 0, 0, 0, 0, 0, 0],
    !![1, 2, 3, 4, 3, 2, 1, 0;
       1, 1, 1, 2, 2, 1, 0, 0;
       0, 0, 0, 0, 0, 0, 0, 1;
       0, 0, 0, 0, 0, 0, 1, 0;
       -1, -2, -2, -4, -3, -2, -2, -1;
       1, 2, 2, 4, 3, 3, 2, 1;
       -1, -2, -2, -3, -3, -3, -2, -1;
       0, 1, 0, 0, 0, 0, 0, 0],
    !![1, 2, 3, 4, 3, 2, 1, 0;
       0, 1, 1, 2, 1, 1, 1, 1;
       -1, -2, -2, -4, -3, -2, -1, 0;
       1, 1, 1, 2, 2, 1, 0, 0;
       0, 0, 0, 0, 0, 0, 1, 0;
       0, 0, 0, 0, 0, 1, 0, 0;
       -1, -2, -2, -3, -3, -3, -2, -1;
       0, 1, 0, 0, 0, 0, 0, 0],
    !![0, 0, 1, 0, 0, 0, 0, 0;
       0, 0, 0, 0, 0, 0, 0, 1;
       1, 1, 1, 2, 2, 1, 0, 0;
       0, 0, 0, 0, 0, 0, 1, 0;
       0, 1, 1, 2, 1, 1, 0, 0;
       0, -1, -1, -2, -1, 0, 0, 0;
       -1, -2, -2, -3, -3, -3, -2, -1;
       0, 1, 0, 0, 0, 0, 0, 0],
    !![0, 0, 1, 0, 0, 0, 0, 0;
       0, 0, 0, 0, 0, 0, 0, 1;
       1, 1, 1, 2, 2, 1, 0, 0;
       0, 0, 0, 0, 0, 0, 1, 0;
       -1, -2, -2, -3, -3, -2, -2, -1;
       1, 2, 2, 3, 3, 3, 2, 1;
       0, 1, 1, 2, 1, 0, 0, 0;
       -1, -2, -3, -5, -4, -3, -2, -1],
    !![0, 0, 1, 0, 0, 0, 0, 0;
       1, 2, 2, 3, 3, 2, 1, 0;
       0, -1, -1, -1, -1, -1, -1, -1;
       0, 0, 0, 0, 0, 0, 0, 1;
       0, 0, 0, 0, 0, 0, 1, 0;
       0, 0, 0, 0, 0, 1, 0, 0;
       0, 1, 1, 2, 1, 0, 0, 0;
       -1, -2, -3, -5, -4, -3, -2, -1],
    !![0, 1, 0, 1, 1, 1, 1, 1;
       1, 1, 1, 2, 2, 1, 0, 0;
       0, -1, 0, -1, -1, -1, -1, 0;
       0, 1, 1, 1, 1, 1, 1, 0;
       0, -1, -1, -1, -1, -1, 0, 0;
       0, 0, 0, 0, 0, 1, 0, 0;
       0, 1, 1, 2, 1, 0, 0, 0;
       -1, -2, -3, -5, -4, -3, -2, -1],
    !![0, 0, 0, 0, 0, 0, 0, 1;
       1, 0, 1, 1, 1, 0, 0, 0;
       0, 0, 0, 0, 0, 0, 1, 0;
       0, 1, 0, 1, 1, 1, 0, 0;
       0, 0, 1, 0, 0, 0, 0, 0;
       0, -1, -1, -1, -1, 0, 0, 0;
       0, 1, 1, 2, 1, 0, 0, 0;
       -1, -2, -3, -5, -4, -3, -2, -1],
    !![0, 0, 0, 0, 0, 0, 0, 1;
       1, 0, 1, 1, 1, 0, 0, 0;
       0, 0, 0, 0, 0, 0, 1, 0;
       0, 0, 0, 0, 0, 1, 0, 0;
       0, 1, 0, 1, 1, 0, 0, 0;
       0, 0, 1, 0, 0, 0, 0, 0;
       -1, -2, -3, -4, -4, -3, -2, -1;
       1, 2, 3, 5, 4, 3, 2, 1],
    !![0, 0, 0, 0, 0, 0, 0, 1;
       1, 0, 1, 1, 1, 0, 0, 0;
       0, 0, 0, 0, 0, 0, 1, 0;
       -1, -1, -2, -3, -3, -2, -2, -1;
       1, 1, 2, 3, 3, 3, 2, 1;
       0, 1, 0, 1, 1, 0, 0, 0;
       0, 0, 1, 0, 0, 0, 0, 0;
       0, 0, 0, 1, 0, 0, 0, 0],
    !![-1, -1, -2, -3, -3, -2, -1, 0;
       0, 1, 1, 2, 2, 2, 2, 1;
       1, 1, 2, 3, 3, 2, 1, 1;
       0, -1, -1, -2, -2, -2, -1, -1;
       0, 0, 0, 0, 0, 1, 0, 0;
       0, 1, 0, 1, 1, 0, 0, 0;
       0, 0, 1, 0, 0, 0, 0, 0;
       0, 0, 0, 1, 0, 0, 0, 0],
    !![1, 0, 1, 1, 1, 0, 0, 0;
       0, 0, 0, 0, 0, 0, 1, 0;
       0, 1, 1, 2, 2, 2, 1, 0;
       0, 0, 0, 0, 0, 0, 0, 1;
       0, -1, -1, -2, -2, -1, -1, -1;
       0, 1, 0, 1, 1, 0, 0, 0;
       0, 0, 1, 0, 0, 0, 0, 0;
       0, 0, 0, 1, 0, 0, 0, 0],
    !![1, 0, 1, 1, 1, 0, 0, 0;
       0, 1, 1, 2, 2, 1, 0, 0;
       0, 0, 0, 0, 0, 1, 0, 0;
       0, 0, 0, 0, 0, 0, 1, 0;
       0, 0, 0, 0, 0, 0, 0, 1;
       0, 0, -1, -1, -1, -1, -1, -1;
       0, 0, 1, 0, 0, 0, 0, 0;
       0, 0, 0, 1, 0, 0, 0, 0],
    !![1, 0, 1, 1, 1, 0, 0, 0;
       0, 1, 0, 1, 1, 0, 0, 0;
       0, 0, -1, -1, -1, 0, 0, 0;
       0, 0, 1, 1, 1, 1, 0, 0;
       0, 0, 0, 0, 0, 0, 1, 0;
       0, 0, 0, 0, 0, 0, 0, 1;
       0, 0, 0, -1, -1, -1, -1, -1;
       0, 0, 0, 1, 0, 0, 0, 0],
    !![1, 0, 0, 0, 0, 0, 0, 0;
       0, 1, 0, 1, 1, 0, 0, 0;
       0, 0, 1, 1, 1, 0, 0, 0;
       0, 0, 0, 0, 0, 1, 0, 0;
       0, 0, 0, -1, -1, -1, 0, 0;
       0, 0, 0, 1, 1, 1, 1, 0;
       0, 0, 0, 0, 0, 0, 0, 1;
       0, 0, 0, 0, -1, -1, -1, -1],
    !![1, 0, 0, 0, 0, 0, 0, 0;
       0, 1, 0, 0, 0, 0, 0, 0;
       0, 0, 1, 0, 0, 0, 0, 0;
       0, 0, 0, 1, 1, 0, 0, 0;
       0, 0, 0, 0, 0, 1, 0, 0;
       0, 0, 0, 0, 0, 0, 1, 0;
       0, 0, 0, 0, -1, -1, -1, 0;
       0, 0, 0, 0, 1, 1, 1, 1]]

theorem tail_18 : blocks 14 * tails 19 = tails 18 := by
  ext j k
  fin_cases j <;> fin_cases k <;> decide

theorem tail_17 : blocks 13 * tails 18 = tails 17 := by
  ext j k
  fin_cases j <;> fin_cases k <;> decide

theorem tail_16 : blocks 12 * tails 17 = tails 16 := by
  ext j k
  fin_cases j <;> fin_cases k <;> decide

theorem tail_15 : blocks 5 * tails 16 = tails 15 := by
  ext j k
  fin_cases j <;> fin_cases k <;> decide

theorem tail_14 : blocks 11 * tails 15 = tails 14 := by
  ext j k
  fin_cases j <;> fin_cases k <;> decide

theorem tail_13 : blocks 10 * tails 14 = tails 13 := by
  ext j k
  fin_cases j <;> fin_cases k <;> decide

theorem tail_12 : blocks 9 * tails 13 = tails 12 := by
  ext j k
  fin_cases j <;> fin_cases k <;> decide

theorem tail_11 : blocks 8 * tails 12 = tails 11 := by
  ext j k
  fin_cases j <;> fin_cases k <;> decide

theorem tail_10 : blocks 3 * tails 11 = tails 10 := by
  ext j k
  fin_cases j <;> fin_cases k <;> decide

theorem tail_09 : blocks 2 * tails 10 = tails 9 := by
  ext j k
  fin_cases j <;> fin_cases k <;> decide

theorem tail_08 : blocks 5 * tails 9 = tails 8 := by
  ext j k
  fin_cases j <;> fin_cases k <;> decide

theorem tail_07 : blocks 7 * tails 8 = tails 7 := by
  ext j k
  fin_cases j <;> fin_cases k <;> decide

theorem tail_06 : blocks 6 * tails 7 = tails 6 := by
  ext j k
  fin_cases j <;> fin_cases k <;> decide

theorem tail_05 : blocks 5 * tails 6 = tails 5 := by
  ext j k
  fin_cases j <;> fin_cases k <;> decide

theorem tail_04 : blocks 4 * tails 5 = tails 4 := by
  ext j k
  fin_cases j <;> fin_cases k <;> decide

theorem tail_03 : blocks 3 * tails 4 = tails 3 := by
  ext j k
  fin_cases j <;> fin_cases k <;> decide

theorem tail_02 : blocks 2 * tails 3 = tails 2 := by
  ext j k
  fin_cases j <;> fin_cases k <;> decide

theorem tail_01 : blocks 1 * tails 2 = tails 1 := by
  ext j k
  fin_cases j <;> fin_cases k <;> decide

theorem tail_00 : blocks 0 * tails 1 = tails 0 := by
  ext j k
  fin_cases j <;> fin_cases k <;> decide

/-- The explicit sixty-letter word, grouped into three-letter certificate blocks. -/
def reflectionWord : List (Fin 8) :=
  [0, 1, 2] ++
  [0, 3, 1] ++
  [2, 0, 3] ++
  [2, 4, 3] ++
  [2, 0, 5] ++
  [4, 3, 1] ++
  [2, 3, 4] ++
  [5, 6, 5] ++
  [4, 3, 1] ++
  [2, 0, 3] ++
  [2, 4, 3] ++
  [5, 4, 7] ++
  [6, 5, 4] ++
  [3, 1, 2] ++
  [0, 3, 2] ++
  [4, 3, 1] ++
  [5, 4, 3] ++
  [2, 6, 5] ++
  [4, 3, 7] ++
  [6, 5, 4]

theorem reflectionWord_length : reflectionWord.length = 60 := by decide

/-- The fifteen literal three-letter blocks used by the fixed word. -/
private def blockLetters (i : Fin 15) : List (Fin 8) :=
  match i.val with
  | 0 => [0, 1, 2]
  | 1 => [0, 3, 1]
  | 2 => [2, 0, 3]
  | 3 => [2, 4, 3]
  | 4 => [2, 0, 5]
  | 5 => [4, 3, 1]
  | 6 => [2, 3, 4]
  | 7 => [5, 6, 5]
  | 8 => [5, 4, 7]
  | 9 => [6, 5, 4]
  | 10 => [3, 1, 2]
  | 11 => [0, 3, 2]
  | 12 => [5, 4, 3]
  | 13 => [2, 6, 5]
  | _ => [4, 3, 7]

/-- Chronological order of the twenty short blocks. -/
private def blockOrder : List (Fin 15) :=
  [0, 1, 2, 3, 4, 5, 6, 7, 5, 2, 3, 8, 9, 10, 11, 5, 12, 13, 14, 9]

private theorem reflectionWord_eq_blocks :
    reflectionWord = (blockOrder.map blockLetters).flatten := by decide

/-- A compact list-product statement, with all fifteen short certificates supplied. -/
private theorem word_product_of_blocks {M : Type*} [Monoid M]
    (f : Fin 8 → M) (b : Fin 15 → M)
    (hb00 : f 0 * (f 1 * f 2) = b 0)
    (hb01 : f 0 * (f 3 * f 1) = b 1)
    (hb02 : f 2 * (f 0 * f 3) = b 2)
    (hb03 : f 2 * (f 4 * f 3) = b 3)
    (hb04 : f 2 * (f 0 * f 5) = b 4)
    (hb05 : f 4 * (f 3 * f 1) = b 5)
    (hb06 : f 2 * (f 3 * f 4) = b 6)
    (hb07 : f 5 * (f 6 * f 5) = b 7)
    (hb08 : f 5 * (f 4 * f 7) = b 8)
    (hb09 : f 6 * (f 5 * f 4) = b 9)
    (hb10 : f 3 * (f 1 * f 2) = b 10)
    (hb11 : f 0 * (f 3 * f 2) = b 11)
    (hb12 : f 5 * (f 4 * f 3) = b 12)
    (hb13 : f 2 * (f 6 * f 5) = b 13)
    (hb14 : f 4 * (f 3 * f 7) = b 14)
    : (reflectionWord.map f).prod = (blockOrder.map b).prod := by
  have hb : ∀ i : Fin 15, ((blockLetters i).map f).prod = b i := by
    intro i
    fin_cases i
    · simpa only [blockLetters, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one, Fin.reduceFinMk] using hb00
    · simpa only [blockLetters, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one, Fin.reduceFinMk] using hb01
    · simpa only [blockLetters, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one, Fin.reduceFinMk] using hb02
    · simpa only [blockLetters, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one, Fin.reduceFinMk] using hb03
    · simpa only [blockLetters, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one, Fin.reduceFinMk] using hb04
    · simpa only [blockLetters, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one, Fin.reduceFinMk] using hb05
    · simpa only [blockLetters, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one, Fin.reduceFinMk] using hb06
    · simpa only [blockLetters, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one, Fin.reduceFinMk] using hb07
    · simpa only [blockLetters, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one, Fin.reduceFinMk] using hb08
    · simpa only [blockLetters, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one, Fin.reduceFinMk] using hb09
    · simpa only [blockLetters, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one, Fin.reduceFinMk] using hb10
    · simpa only [blockLetters, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one, Fin.reduceFinMk] using hb11
    · simpa only [blockLetters, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one, Fin.reduceFinMk] using hb12
    · simpa only [blockLetters, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one, Fin.reduceFinMk] using hb13
    · simpa only [blockLetters, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one, Fin.reduceFinMk] using hb14
  rw [reflectionWord_eq_blocks, List.map_flatten, List.prod_flatten]
  simp only [List.map_map, Function.comp_def]
  exact congrArg List.prod (List.map_congr_left (fun i _ => hb i))

/-- Suffix assembly with the intermediate product kept as a list in the statement. -/
private theorem block_product_of_tails {M : Type*} [Monoid M]
    (b : Fin 15 → M) (t : Fin 20 → M)
    (ht18 : b 14 * t 19 = t 18)
    (ht17 : b 13 * t 18 = t 17)
    (ht16 : b 12 * t 17 = t 16)
    (ht15 : b 5 * t 16 = t 15)
    (ht14 : b 11 * t 15 = t 14)
    (ht13 : b 10 * t 14 = t 13)
    (ht12 : b 9 * t 13 = t 12)
    (ht11 : b 8 * t 12 = t 11)
    (ht10 : b 3 * t 11 = t 10)
    (ht09 : b 2 * t 10 = t 9)
    (ht08 : b 5 * t 9 = t 8)
    (ht07 : b 7 * t 8 = t 7)
    (ht06 : b 6 * t 7 = t 6)
    (ht05 : b 5 * t 6 = t 5)
    (ht04 : b 4 * t 5 = t 4)
    (ht03 : b 3 * t 4 = t 3)
    (ht02 : b 2 * t 3 = t 2)
    (ht01 : b 1 * t 2 = t 1)
    (ht00 : b 0 * t 1 = t 0)
    (hlast : b 9 = t 19) :
    (blockOrder.map b).prod = t 0 := by
  simp only [blockOrder, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  have h18 : b 14 * b 9 = t 18 :=
    (congrArg (fun z : M => b 14 * z) hlast).trans ht18
  rw [h18, ht17, ht16, ht15, ht14, ht13, ht12, ht11, ht10, ht09, ht08, ht07, ht06, ht05, ht04, ht03, ht02, ht01, ht00]

theorem reflectionWord_product :
    (reflectionWord.map reflectionMatrix).prod = quarterTurnCoefficients := by
  exact (word_product_of_blocks (M := Matrix (Fin 8) (Fin 8) ℤ)
    reflectionMatrix blocks
    block_00 block_01 block_02 block_03 block_04 block_05 block_06 block_07 block_08 block_09 block_10 block_11 block_12 block_13 block_14).trans
    (block_product_of_tails (M := Matrix (Fin 8) (Fin 8) ℤ) blocks tails
      tail_18 tail_17 tail_16 tail_15 tail_14 tail_13 tail_12 tail_11 tail_10 tail_09 tail_08 tail_07 tail_06 tail_05 tail_04 tail_03 tail_02 tail_01 tail_00
      rfl)

theorem reflectionWord_on_canonicalRows :
    (reflectionWord.map reflectionMatrix).prod * canonicalRows =
      canonicalRows * coordinateQuarterTurnMatrix := by
  rw [reflectionWord_product]
  exact quarterTurn_on_canonicalRows

end Feit.TypeA4QuarterTurnWordCertificateR20
