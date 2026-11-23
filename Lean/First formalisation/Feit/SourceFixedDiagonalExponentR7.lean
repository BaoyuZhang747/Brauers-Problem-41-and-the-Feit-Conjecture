import Feit.ClassicalBlockDiagonalTorusR7
import Feit.ActualSourceScalarLabelsR5

/-! Literal inverse-permutation diagonal fixedness gives the signed scalar
power equation. This is an equation of actual matrix entries, independent
of toral-duality evaluation. -/

noncomputable section
open scoped Classical
namespace Feit.SourceFixedDiagonalExponentR7
open Matrix ClassicalBlockRationalDLInterfaceR7 ProjectiveDiagonalCentralizerR6

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]

theorem fixed_tuple (n : ℕ) (v : Equiv.Perm (Fin n)) (b : Bool)
    (u : Fin n → Lˣ)
    (hu : matrixFrobenius F L n v.symm b (diagonalUnit L (Fin n) u) =
      diagonalUnit L (Fin n) u) :
    diagonalFrobenius F L n v.symm b u = u := by
  rw [ClassicalBlockDiagonalTorusR7.matrixFrobenius_diagonal] at hu
  funext i
  apply Units.ext
  have hi := congrArg (fun A : GeneralLinearGroup (Fin n) L => A.val i i) hu
  simpa only [diagonalUnit,Matrix.diagonal_apply_eq] using hi

theorem linear_fixed_power (n : ℕ) (v : Equiv.Perm (Fin n))
    (u : Fin n → Lˣ)
    (hu : matrixFrobenius F L n v.symm false (diagonalUnit L (Fin n) u) =
      diagonalUnit L (Fin n) u) (i : Fin n) :
    u (v i) ^ (Nat.card F : ℤ) = u i := by
  have hi := congrFun (fixed_tuple F L n v false u hu) i
  change FiniteMatrixPrimaryOrbitsR3.scalarFrobenius F L (u (v i)) = u i at hi
  rw [ActualSourceScalarLabelsR5.linear_power] at hi
  exact hi

theorem unitary_fixed_power (n : ℕ) (v : Equiv.Perm (Fin n))
    (u : Fin n → Lˣ)
    (hu : matrixFrobenius F L n v.symm true (diagonalUnit L (Fin n) u) =
      diagonalUnit L (Fin n) u) (i : Fin n) :
    u (v i) ^ (-(Nat.card F : ℤ)) = u i := by
  have hi := congrFun (fixed_tuple F L n v true u hu) i
  change FiniteUnitaryEigenKernelProfilesR3.inverseFrobenius F L (u (v i)) = u i at hi
  rw [ActualSourceScalarLabelsR5.unitary_power] at hi
  exact hi

end Feit.SourceFixedDiagonalExponentR7
