import Feit.ClassicalAmbientRawActionR8
import Feit.ClassicalAmbientDLEquivarianceInterfaceR8

/-! Actual raw words instantiate the registered ambient interface on SAME D.
No weight preservation or comparison of published sources across D is used. -/
noncomputable section
namespace Feit.ClassicalAmbientRawPairedR8
open Matrix ClassicalBlockRationalDLInterfaceR7 ClassicalBlockDLEquivarianceInterfaceR7
open ClassicalAmbientDLEquivarianceInterfaceR8

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) (D : BlockDatum F L) (b : Bool) (f : L≃+*L)
  (k : ℕ) (hf : ∀z : L,f z=z^(p^k))

def paired : PairedAmbientAction F L p D where
  exponent := k
  coefficient := f
  powerEquation := hf
  permutation := 1
  graph := b
  primalInner := 1
  dualInner := 1
  primal_commutes := ClassicalAmbientRawActionR8.primal_commutes F L p D b f k hf
  dual_commutes := ClassicalAmbientRawActionR8.dual_commutes F L p D b f k hf
  primalAction := ClassicalAmbientRawActionR8.primalAction F L p D b f k hf
  primal_square := by
    intro g
    rw [ClassicalAmbientRawActionR8.primal_square]
    change WeightCentralizerFrobeniusPowerR6.ambient (Fin D.n) L 1 b f g.val=
      1*WeightCentralizerFrobeniusPowerR6.ambient (Fin D.n) L 1 b f g.val*(1 : MatrixGL L D.n)⁻¹
    simp only [one_mul,inv_one,mul_one]
  dualAction := ClassicalAmbientRawActionR8.dualAction F L p D b f k hf
  dual_square := ClassicalAmbientRawActionR8.dual_matrix_square F L p D b f k hf

theorem primal_action : (paired F L p D b f k hf).primalAction=
    ClassicalAmbientRawActionR8.primalAction F L p D b f k hf := rfl

theorem dual_action : (paired F L p D b f k hf).dualAction=
    ClassicalAmbientRawActionR8.dualAction F L p D b f k hf := rfl

end Feit.ClassicalAmbientRawPairedR8
