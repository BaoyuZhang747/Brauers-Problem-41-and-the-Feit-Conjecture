import Feit.ClassicalBlockMonomialActionR7

/-! Actual raw optional graph/prime-field actions on SAME ambient groups.
A zero-weight auxiliary datum constructs only finite group restrictions;
no equality of published columns or series across data is asserted or used.
No multiplicity invariance, Levi preservation, or DL input is assumed. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.ClassicalAmbientRawActionR8
open Matrix ClassicalBlockRationalDLInterfaceR7 ClassicalBlockDLEquivarianceInterfaceR7
open WeightCentralizerFrobeniusPowerR6

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]

def forgetWeights (D : BlockDatum F L) : BlockDatum F L :=
  { D with weight := fun _ => 0, fibers := by intro i j; rfl }

variable (p : ℕ) (D : BlockDatum F L) (b : Bool) (f : L≃+*L)
  (k : ℕ) (hf : ∀z : L,f z=z^(p^k))

def auxiliary : PairedBlockAction F L p (forgetWeights F L D) :=
  ClassicalBlockMonomialActionR7.pairedAction L F p (forgetWeights F L D)
    1 (by intro i j; rfl) (Commute.one_left _) b f k hf

def primalAction : MulAut (rationalGroup F L D false) :=
  (auxiliary F L p D b f k hf).primalAction false

def dualAction : MulAut (rationalDual F L D false) :=
  (auxiliary F L p D b f k hf).dualAction false

theorem primal_square (x : rationalGroup F L D false) :
    (primalAction F L p D b f k hf x).val=ambient (Fin D.n) L 1 b f x.val := rfl

theorem dual_square (x : rationalDual F L D false) :
    (dualAction F L p D b f k hf x).val=
      ProjectiveMatrixFrobeniusR7.action (Fin D.n) L 1 b f x.val := rfl

include hf in
theorem primal_commutes : Commute (matrixWord F L D 1 1 b f)
    (matrixFrobenius F L D.n D.permutation D.graph) :=
  (auxiliary F L p D b f k hf).primal_commutes

include hf in
theorem dual_commutes : Commute (matrixWord F L D 1 1 b f)
    (matrixFrobenius F L D.n D.permutation.symm D.graph) :=
  (auxiliary F L p D b f k hf).dual_commutes

theorem dual_matrix_square (x : rationalDual F L D false) (g : MatrixGL L D.n)
    (hg : ProjGenLinGroup.mk g=x.val) :
    (dualAction F L p D b f k hf x).val=ProjGenLinGroup.mk (matrixWord F L D 1 1 b f g) :=
  (auxiliary F L p D b f k hf).dual_square false x g hg

end Feit.ClassicalAmbientRawActionR8
