import Feit.ClassicalConcreteTorusTransportR8
import Feit.GeneralLinearInnerSchemeR7

/-! The same transported torus conjugators satisfy their literal diagonal
matrix squares over every commutative base algebra. This is an all-algebra
conjugation statement, not an inference from finite rational points. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.ClassicalConcreteTorusBaseChangeR8
open Matrix MatrixPermutationConjugationR3 StandardUnitaryMatrixActionsR7
open FiniteFieldFixedMatricesR3 ClassicalBlockRationalDLInterfaceR7
open ClassicalConcreteTorusTransportR8 GeneralLinearInnerSchemeR7

def diagonalUnit (A I : Type) [CommRing A] [Fintype I] [DecidableEq I]
    (u : I → Aˣ) : GeneralLinearGroup I A where
  val := Matrix.diagonal (fun i => (u i:A))
  inv := Matrix.diagonal (fun i => ((u i)⁻¹:Aˣ))
  val_inv := by rw [Matrix.diagonal_mul_diagonal,Matrix.diagonal_eq_one]; funext i; simp
  inv_val := by rw [Matrix.diagonal_mul_diagonal,Matrix.diagonal_eq_one]; funext i; simp

theorem diagonalUnit_field (K I : Type) [Field K] [Fintype I] [DecidableEq I]
    (u : I → Kˣ) : diagonalUnit K I u=ProjectiveDiagonalCentralizerR6.diagonalUnit K I u :=
  Units.ext rfl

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


local notation "TT" => transportTorus F L D p w hw re rp he hp C hC

theorem primal_coordinates (T : TorusPair F L Dsource false)
    (A : Type) [CommRing A] [Algebra L A] (u : Fin D.n → Aˣ) :
    baseMatrix L (Fin D.n) (TT T).primalConjugator A*
      diagonalUnit A (Fin D.n) u*
      (baseMatrix L (Fin D.n) (TT T).primalConjugator A)⁻¹=
    baseMatrix L (Fin D.n) C A*
      (baseMatrix L (Fin D.n) (show GeneralLinearGroup (Fin D.n) L from T.primalConjugator) A*
        diagonalUnit A (Fin D.n) u*
        (baseMatrix L (Fin D.n) (show GeneralLinearGroup (Fin D.n) L from T.primalConjugator) A)⁻¹)*
      (baseMatrix L (Fin D.n) C A)⁻¹ := by
  change GeneralLinearGroup.map (algebraMap L A) (C*(show GeneralLinearGroup (Fin D.n) L from T.primalConjugator))*_*
    (GeneralLinearGroup.map (algebraMap L A) (C*(show GeneralLinearGroup (Fin D.n) L from T.primalConjugator)))⁻¹=_
  rw [map_mul]
  change (baseMatrix L (Fin D.n) C A*baseMatrix L (Fin D.n) (show GeneralLinearGroup (Fin D.n) L from T.primalConjugator) A)*_*
    (baseMatrix L (Fin D.n) C A*baseMatrix L (Fin D.n) (show GeneralLinearGroup (Fin D.n) L from T.primalConjugator) A)⁻¹=_
  group

theorem dual_coordinates (T : TorusPair F L Dsource false)
    (A : Type) [CommRing A] [Algebra L A] (u : Fin D.n → Aˣ) :
    baseMatrix L (Fin D.n) (TT T).dualConjugator A*
      diagonalUnit A (Fin D.n) u*
      (baseMatrix L (Fin D.n) (TT T).dualConjugator A)⁻¹=
    baseMatrix L (Fin D.n) Cd A*
      (baseMatrix L (Fin D.n) (show GeneralLinearGroup (Fin D.n) L from T.dualConjugator) A*
        diagonalUnit A (Fin D.n) u*
        (baseMatrix L (Fin D.n) (show GeneralLinearGroup (Fin D.n) L from T.dualConjugator) A)⁻¹)*
      (baseMatrix L (Fin D.n) Cd A)⁻¹ := by
  change GeneralLinearGroup.map (algebraMap L A) (Cd*(show GeneralLinearGroup (Fin D.n) L from T.dualConjugator))*_*
    (GeneralLinearGroup.map (algebraMap L A) (Cd*(show GeneralLinearGroup (Fin D.n) L from T.dualConjugator)))⁻¹=_
  rw [map_mul]
  change (baseMatrix L (Fin D.n) Cd A*baseMatrix L (Fin D.n) (show GeneralLinearGroup (Fin D.n) L from T.dualConjugator) A)*_*
    (baseMatrix L (Fin D.n) Cd A*baseMatrix L (Fin D.n) (show GeneralLinearGroup (Fin D.n) L from T.dualConjugator) A)⁻¹=_
  group

end Feit.ClassicalConcreteTorusBaseChangeR8
