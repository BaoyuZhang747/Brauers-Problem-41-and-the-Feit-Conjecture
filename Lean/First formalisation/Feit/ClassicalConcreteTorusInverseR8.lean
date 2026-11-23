import Feit.ClassicalConcreteTorusTransportR8

/-! The inverse transport of every actual ambient TorusPair, using the
same Cp/Cd conjugations. These inverse maps recover the original pair,
not merely an isomorphic finite group of points. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.ClassicalConcreteTorusInverseR8
open Matrix MatrixPermutationConjugationR3 StandardUnitaryMatrixActionsR7
open FiniteFieldFixedMatricesR3 ClassicalBlockRationalDLInterfaceR7
open ClassicalConcreteTorusTransportR8

theorem inverse_square {G : Type*} [Group G] (A B : G →* G) (C : G)
    (h : ∀g,A (C*g*C⁻¹)=C*B g*C⁻¹) (g : G) :
    B (C⁻¹*g*C)=C⁻¹*A g*C := by
  have hg : C*(C⁻¹*g*C)*C⁻¹=g := by group
  have hh:=h (C⁻¹*g*C)
  rw [hg] at hh
  calc
    B (C⁻¹*g*C)=C⁻¹*(C*B (C⁻¹*g*C)*C⁻¹)*C := by group
    _=C⁻¹*A g*C := congrArg (fun x=>C⁻¹*x*C) hh.symm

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

def inverseTorus (T : TorusPair F L D false) : TorusPair F L Dsource false where
  primalConjugator := C⁻¹*(show GeneralLinearGroup (Fin D.n) L from T.primalConjugator)
  dualConjugator := Cd⁻¹*(show GeneralLinearGroup (Fin D.n) L from T.dualConjugator)
  permutation := T.permutation
  primal_equation u := by
    change WeightCentralizerFrobeniusPowerR6.ambient (Fin D.n) L p D.graph
      (qFrobeniusEquiv F L) ((C⁻¹*(show GeneralLinearGroup (Fin D.n) L from T.primalConjugator))*
        ProjectiveDiagonalCentralizerR6.diagonalUnit L (Fin D.n) u*(C⁻¹*(show GeneralLinearGroup (Fin D.n) L from T.primalConjugator))⁻¹)=_
    calc
      _=WeightCentralizerFrobeniusPowerR6.ambient (Fin D.n) L p D.graph
        (qFrobeniusEquiv F L) (C⁻¹*((show GeneralLinearGroup (Fin D.n) L from T.primalConjugator)*
          ProjectiveDiagonalCentralizerR6.diagonalUnit L (Fin D.n) u*(show GeneralLinearGroup (Fin D.n) L from T.primalConjugator)⁻¹)*C) := by congr 1; group
      _=C⁻¹*WeightCentralizerFrobeniusPowerR6.ambient (Fin D.n) L D.permutation D.graph
        (qFrobeniusEquiv F L) ((show GeneralLinearGroup (Fin D.n) L from T.primalConjugator)*
          ProjectiveDiagonalCentralizerR6.diagonalUnit L (Fin D.n) u*(show GeneralLinearGroup (Fin D.n) L from T.primalConjugator)⁻¹)*C :=
        inverse_square
          (WeightCentralizerFrobeniusPowerR6.ambient (Fin D.n) L D.permutation D.graph
            (qFrobeniusEquiv F L)).toMonoidHom
          (WeightCentralizerFrobeniusPowerR6.ambient (Fin D.n) L p D.graph
            (qFrobeniusEquiv F L)).toMonoidHom C (MatrixFrobeniusConjugacyR8.matrix_square (Fin D.n) L D.permutation p D.graph
          (qFrobeniusEquiv F L) C hC) _
      _=C⁻¹*((show GeneralLinearGroup (Fin D.n) L from T.primalConjugator)*ProjectiveDiagonalCentralizerR6.diagonalUnit L (Fin D.n)
          (diagonalFrobenius F L D.n T.permutation D.graph u)*(show GeneralLinearGroup (Fin D.n) L from T.primalConjugator)⁻¹)*C :=
        congrArg (fun x => C⁻¹*x*C) (T.primal_equation u)
      _=_ := by
        dsimp only [ClassicalBlockConcreteDatumR7.blockDatum,
          ClassicalBlockConcreteDatumR7.frobeniusDatum]
        group
  dual_equation u := by
    change WeightCentralizerFrobeniusPowerR6.ambient (Fin D.n) L p⁻¹ D.graph
      (qFrobeniusEquiv F L) ((Cd⁻¹*(show GeneralLinearGroup (Fin D.n) L from T.dualConjugator))*
        ProjectiveDiagonalCentralizerR6.diagonalUnit L (Fin D.n) u*(Cd⁻¹*(show GeneralLinearGroup (Fin D.n) L from T.dualConjugator))⁻¹)=_
    calc
      _=WeightCentralizerFrobeniusPowerR6.ambient (Fin D.n) L p⁻¹ D.graph
        (qFrobeniusEquiv F L) (Cd⁻¹*((show GeneralLinearGroup (Fin D.n) L from T.dualConjugator)*
          ProjectiveDiagonalCentralizerR6.diagonalUnit L (Fin D.n) u*(show GeneralLinearGroup (Fin D.n) L from T.dualConjugator)⁻¹)*Cd) := by congr 1; group
      _=Cd⁻¹*WeightCentralizerFrobeniusPowerR6.ambient (Fin D.n) L D.permutation⁻¹ D.graph
        (qFrobeniusEquiv F L) ((show GeneralLinearGroup (Fin D.n) L from T.dualConjugator)*
          ProjectiveDiagonalCentralizerR6.diagonalUnit L (Fin D.n) u*(show GeneralLinearGroup (Fin D.n) L from T.dualConjugator)⁻¹)*Cd :=
        inverse_square
          (WeightCentralizerFrobeniusPowerR6.ambient (Fin D.n) L D.permutation⁻¹ D.graph
            (qFrobeniusEquiv F L)).toMonoidHom
          (WeightCentralizerFrobeniusPowerR6.ambient (Fin D.n) L p⁻¹ D.graph
            (qFrobeniusEquiv F L)).toMonoidHom Cd (MatrixInverseDualConjugacyR8.dual_square (Fin D.n) L D.permutation p re rp he hp D.graph
          (qFrobeniusEquiv F L) C hC) _
      _=Cd⁻¹*((show GeneralLinearGroup (Fin D.n) L from T.dualConjugator)*ProjectiveDiagonalCentralizerR6.diagonalUnit L (Fin D.n)
          (diagonalFrobenius F L D.n T.permutation.symm D.graph u)*(show GeneralLinearGroup (Fin D.n) L from T.dualConjugator)⁻¹)*Cd :=
        congrArg (fun x => Cd⁻¹*x*Cd) (T.dual_equation u)
      _=_ := by
        dsimp only [ClassicalBlockConcreteDatumR7.blockDatum,
          ClassicalBlockConcreteDatumR7.frobeniusDatum]
        group
  lower_primal h := Bool.noConfusion h
  lower_dual h := Bool.noConfusion h

theorem pair_ext (D : BlockDatum F L) (b : Bool) (T S : TorusPair F L D b)
    (hp : (show GeneralLinearGroup (Fin D.n) L from T.primalConjugator)=S.primalConjugator)
    (hd : (show GeneralLinearGroup (Fin D.n) L from T.dualConjugator)=S.dualConjugator) (he : T.permutation=S.permutation) : T=S := by
  cases T
  cases S
  cases hp
  cases hd
  cases he
  rfl

theorem transport_inverse (T : TorusPair F L D false) :
    transportTorus F L D p w hw re rp he hp C hC
      (inverseTorus F L D p w hw re rp he hp C hC T)=T := by
  apply pair_ext F L D false
  · change C*(C⁻¹*(show GeneralLinearGroup (Fin D.n) L from T.primalConjugator))=(show GeneralLinearGroup (Fin D.n) L from T.primalConjugator)
    group
  · change Cd*(Cd⁻¹*(show GeneralLinearGroup (Fin D.n) L from T.dualConjugator))=(show GeneralLinearGroup (Fin D.n) L from T.dualConjugator)
    group
  · rfl

theorem inverse_transport (T : TorusPair F L Dsource false) :
    inverseTorus F L D p w hw re rp he hp C hC
      (transportTorus F L D p w hw re rp he hp C hC T)=T := by
  apply pair_ext F L Dsource false
  · change C⁻¹*(C*(show GeneralLinearGroup (Fin D.n) L from T.primalConjugator))=(show GeneralLinearGroup (Fin D.n) L from T.primalConjugator)
    group
  · change Cd⁻¹*(Cd*(show GeneralLinearGroup (Fin D.n) L from T.dualConjugator))=(show GeneralLinearGroup (Fin D.n) L from T.dualConjugator)
    group
  · rfl

def pairEquiv : TorusPair F L Dsource false ≃ TorusPair F L D false where
  toFun := transportTorus F L D p w hw re rp he hp C hC
  invFun := inverseTorus F L D p w hw re rp he hp C hC
  left_inv := inverse_transport F L D p w hw re rp he hp C hC
  right_inv := transport_inverse F L D p w hw re rp he hp C hC

end Feit.ClassicalConcreteTorusInverseR8
