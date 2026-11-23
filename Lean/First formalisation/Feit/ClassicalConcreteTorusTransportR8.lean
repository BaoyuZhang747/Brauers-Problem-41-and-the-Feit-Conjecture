import Feit.MatrixInverseDualConjugacyR8
import Feit.ClassicalBlockConcreteDatumR7

/-! Actual ambient TorusPair transport between distinct monomial data of
the SAME rank. The two matrix intertwiners preserve the identical torus
permutation and both diagonal tuples; the dual map is read contravariantly
by taking its inverse. No toral-column or series naturality is assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.ClassicalConcreteTorusTransportR8
open Matrix MatrixPermutationConjugationR3 StandardUnitaryMatrixActionsR7
open FiniteFieldFixedMatricesR3 ClassicalBlockRationalDLInterfaceR7
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (D : BlockDatum F L) (p : Equiv.Perm (Fin D.n)) (w : Fin D.n → ℤ)
  (hw : ∀i j,w (p i)=w (p j) ↔ w i=w j)
  (re rp : Equiv.Perm (Fin D.n))
  (he : re*D.permutation*re⁻¹=D.permutation⁻¹) (hp : rp*p*rp⁻¹=p⁻¹)
  (C : GeneralLinearGroup (Fin D.n) L)
  (hC : permutationUnit L D.permutation*matrixAction L (qFrobeniusEquiv F L) D.graph C=
    C*permutationUnit L p)

local notation "Dsource" => ClassicalBlockConcreteDatumR7.blockDatum F L D.n D.positive p D.graph w hw
local notation "Cd" => MatrixInverseDualConjugacyR8.dualMatrix (Fin D.n) L re rp C

def transportTorus (T : TorusPair F L Dsource false) : TorusPair F L D false where
  primalConjugator := C*(show GeneralLinearGroup (Fin D.n) L from T.primalConjugator)
  dualConjugator := Cd*(show GeneralLinearGroup (Fin D.n) L from T.dualConjugator)
  permutation := T.permutation
  primal_equation u := by
    change WeightCentralizerFrobeniusPowerR6.ambient (Fin D.n) L D.permutation D.graph
      (qFrobeniusEquiv F L) ((C*(show GeneralLinearGroup (Fin D.n) L from T.primalConjugator))*
        ProjectiveDiagonalCentralizerR6.diagonalUnit L (Fin D.n) u*(C*(show GeneralLinearGroup (Fin D.n) L from T.primalConjugator))⁻¹)=_
    calc
      _=WeightCentralizerFrobeniusPowerR6.ambient (Fin D.n) L D.permutation D.graph
        (qFrobeniusEquiv F L) (C*((show GeneralLinearGroup (Fin D.n) L from T.primalConjugator)*
          ProjectiveDiagonalCentralizerR6.diagonalUnit L (Fin D.n) u*(show GeneralLinearGroup (Fin D.n) L from T.primalConjugator)⁻¹)*C⁻¹) := by congr 1; group
      _=C*WeightCentralizerFrobeniusPowerR6.ambient (Fin D.n) L p D.graph
        (qFrobeniusEquiv F L) ((show GeneralLinearGroup (Fin D.n) L from T.primalConjugator)*
          ProjectiveDiagonalCentralizerR6.diagonalUnit L (Fin D.n) u*(show GeneralLinearGroup (Fin D.n) L from T.primalConjugator)⁻¹)*C⁻¹ :=
        MatrixFrobeniusConjugacyR8.matrix_square (Fin D.n) L D.permutation p D.graph
          (qFrobeniusEquiv F L) C hC _
      _=C*((show GeneralLinearGroup (Fin D.n) L from T.primalConjugator)*ProjectiveDiagonalCentralizerR6.diagonalUnit L (Fin D.n)
          (diagonalFrobenius F L D.n T.permutation D.graph u)*(show GeneralLinearGroup (Fin D.n) L from T.primalConjugator)⁻¹)*C⁻¹ :=
        congrArg (fun x => C*x*C⁻¹) (T.primal_equation u)
      _=_ := by group
  dual_equation u := by
    change WeightCentralizerFrobeniusPowerR6.ambient (Fin D.n) L D.permutation⁻¹ D.graph
      (qFrobeniusEquiv F L) ((Cd*(show GeneralLinearGroup (Fin D.n) L from T.dualConjugator))*
        ProjectiveDiagonalCentralizerR6.diagonalUnit L (Fin D.n) u*(Cd*(show GeneralLinearGroup (Fin D.n) L from T.dualConjugator))⁻¹)=_
    calc
      _=WeightCentralizerFrobeniusPowerR6.ambient (Fin D.n) L D.permutation⁻¹ D.graph
        (qFrobeniusEquiv F L) (Cd*((show GeneralLinearGroup (Fin D.n) L from T.dualConjugator)*
          ProjectiveDiagonalCentralizerR6.diagonalUnit L (Fin D.n) u*(show GeneralLinearGroup (Fin D.n) L from T.dualConjugator)⁻¹)*Cd⁻¹) := by congr 1; group
      _=Cd*WeightCentralizerFrobeniusPowerR6.ambient (Fin D.n) L p⁻¹ D.graph
        (qFrobeniusEquiv F L) ((show GeneralLinearGroup (Fin D.n) L from T.dualConjugator)*
          ProjectiveDiagonalCentralizerR6.diagonalUnit L (Fin D.n) u*(show GeneralLinearGroup (Fin D.n) L from T.dualConjugator)⁻¹)*Cd⁻¹ :=
        MatrixInverseDualConjugacyR8.dual_square (Fin D.n) L D.permutation p re rp he hp D.graph
          (qFrobeniusEquiv F L) C hC _
      _=Cd*((show GeneralLinearGroup (Fin D.n) L from T.dualConjugator)*ProjectiveDiagonalCentralizerR6.diagonalUnit L (Fin D.n)
          (diagonalFrobenius F L D.n T.permutation.symm D.graph u)*(show GeneralLinearGroup (Fin D.n) L from T.dualConjugator)⁻¹)*Cd⁻¹ :=
        congrArg (fun x => Cd*x*Cd⁻¹) (T.dual_equation u)
      _=_ := by group
  lower_primal h := Bool.noConfusion h
  lower_dual h := Bool.noConfusion h

theorem permutation_eq (T : TorusPair F L Dsource false) :
    (transportTorus F L D p w hw re rp he hp C hC T).permutation=T.permutation := rfl

theorem primal_coordinates (T : TorusPair F L Dsource false) (u : Fin D.n → Lˣ) :
    (transportTorus F L D p w hw re rp he hp C hC T).primalConjugator*
        ProjectiveDiagonalCentralizerR6.diagonalUnit L (Fin D.n) u*
        (transportTorus F L D p w hw re rp he hp C hC T).primalConjugator⁻¹=
      C*((show GeneralLinearGroup (Fin D.n) L from T.primalConjugator)*ProjectiveDiagonalCentralizerR6.diagonalUnit L (Fin D.n) u*
        (show GeneralLinearGroup (Fin D.n) L from T.primalConjugator)⁻¹)*C⁻¹ := by
  change (C*(show GeneralLinearGroup (Fin D.n) L from T.primalConjugator))*_* (C*(show GeneralLinearGroup (Fin D.n) L from T.primalConjugator))⁻¹=_
  group

theorem dual_coordinates (T : TorusPair F L Dsource false) (u : Fin D.n → Lˣ) :
    (transportTorus F L D p w hw re rp he hp C hC T).dualConjugator*
        ProjectiveDiagonalCentralizerR6.diagonalUnit L (Fin D.n) u*
        (transportTorus F L D p w hw re rp he hp C hC T).dualConjugator⁻¹=
      Cd*((show GeneralLinearGroup (Fin D.n) L from T.dualConjugator)*ProjectiveDiagonalCentralizerR6.diagonalUnit L (Fin D.n) u*
        (show GeneralLinearGroup (Fin D.n) L from T.dualConjugator)⁻¹)*Cd⁻¹ := by
  change (Cd*(show GeneralLinearGroup (Fin D.n) L from T.dualConjugator))*_* (Cd*(show GeneralLinearGroup (Fin D.n) L from T.dualConjugator))⁻¹=_
  group

end Feit.ClassicalConcreteTorusTransportR8
