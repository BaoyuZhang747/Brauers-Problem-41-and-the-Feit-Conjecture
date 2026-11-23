import Feit.ClassicalBlockConcreteDatumR7
import Feit.WeightCentralizerFixedDeterminantR7

/-! The actual diagonal torus pair in the concrete type-A block model.
Both conjugators are identity matrices. Primal and dual Frobenius use the
prescribed permutation and its inverse, respectively. This constructs
torus coordinates and membership, not a toral-character comparison. -/

noncomputable section
open scoped Classical
namespace Feit.ClassicalBlockDiagonalTorusR7
open Matrix ClassicalBlockRationalDLInterfaceR7 ProjectiveDiagonalCentralizerR6
open GeneralLinearWeightCentralizerR6 WeightCentralizerFrobeniusPowerR6
open WeightCentralizerFixedDeterminantR7 PermutationDiagonalNormR7
open FiniteFieldFixedMatricesR3

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]

theorem matrixFrobenius_diagonal (n : ℕ) (e : Equiv.Perm (Fin n)) (b : Bool)
    (u : Fin n → Lˣ) :
    matrixFrobenius F L n e b (diagonalUnit L (Fin n) u)=
      diagonalUnit L (Fin n) (diagonalFrobenius F L n e b u) := by
  have h := congrArg Subtype.val
    (diagonal_action (Fin n) (fun _ => (0:ℤ)) L e (by simp) b (qFrobeniusEquiv F L) u)
  cases b <;> exact h

def diagonalPair (D : BlockDatum F L) (lower : Bool) : TorusPair F L D lower where
  primalConjugator := 1
  dualConjugator := 1
  permutation := D.permutation
  primal_equation u := by
    simpa only [one_mul,inv_one,mul_one] using
      matrixFrobenius_diagonal F L D.n D.permutation D.graph u
  dual_equation u := by
    simpa only [one_mul,inv_one,mul_one] using
      matrixFrobenius_diagonal F L D.n D.permutation.symm D.graph u
  lower_primal _ := (centralizer (Fin D.n) D.weight L).one_mem
  lower_dual _ := (centralizer (Fin D.n) D.weight L).one_mem

theorem diagonal_mem_torus (n : ℕ) (u : Fin n → Lˣ) :
    diagonalUnit L (Fin n) u∈diagonalTorus L n :=
  (WeightCentralizerFixedDeterminantR7.diagonal (Fin n) (fun i => (i.val:ℤ)) L u).property

theorem diagonal_mem_conjugate_one (n : ℕ) (u : Fin n → Lˣ) :
    diagonalUnit L (Fin n) u∈torusConjugate L n 1 := by
  refine ⟨diagonalUnit L (Fin n) u,diagonal_mem_torus L n u,?_⟩
  simp

theorem diagonal_mem_primal (D : BlockDatum F L) (lower : Bool)
    (g : rationalGroup F L D lower) (u : Fin D.n → Lˣ)
    (hg : g.val=diagonalUnit L (Fin D.n) u) :
    g∈torusPoints F L D lower (diagonalPair F L D lower) := by
  change g.val∈torusConjugate L D.n 1
  rw [hg]
  exact diagonal_mem_conjugate_one L D.n u

theorem diagonal_mem_dual (D : BlockDatum F L) (lower : Bool)
    (s : rationalDual F L D lower) (u : Fin D.n → Lˣ)
    (hs : s.val=ProjGenLinGroup.mk (diagonalUnit L (Fin D.n) u)) :
    s∈dualTorusPoints F L D lower (diagonalPair F L D lower) := by
  change s.val∈(torusConjugate L D.n 1).map ProjGenLinGroup.mk
  rw [hs]
  exact ⟨diagonalUnit L (Fin D.n) u,diagonal_mem_conjugate_one L D.n u,rfl⟩

end Feit.ClassicalBlockDiagonalTorusR7
