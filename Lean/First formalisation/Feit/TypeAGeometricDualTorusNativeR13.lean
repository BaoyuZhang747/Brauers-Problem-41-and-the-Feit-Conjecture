import Feit.TypeAGeometricDualTorusPresentationR12
import Feit.GeneralLinearConjugateDiagonalR12
import Feit.TypeAReferenceTorusReturnR9

/-! Every original native torus chart gives an actual five-field geometric
presentation. Its conjugators stay in the SAME weighted group, its whole
scalar square is categorical, and its local transition uses the chart's
own inverse permutation. The all-algebra word square is derived from the
original TorusPair equation, without a recognition or coverage premise. -/
noncomputable section
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
open CategoryTheory AlgebraicGeometry Opposite
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeAGeometricDualTorusNativeR13
open Matrix PairedCyclicProductToralDomainR9
open IntegerWeightSchemeCocharacterR6 GeneralLinearDiagonalWordR12

theorem native_word_point (L I : Type) [Field L] [Fintype I] [DecidableEq I]
    (p : ℕ) [Fact p.Prime] [CharP L p] (k : ℕ) (b : Bool)
    (e : Equiv.Perm I) (A : CommAlgCat.{0} L)
    (x : (algSpec (CommRingCat.of L)).obj (op A) ⟶ (diagonalGroup L I).X)
    (i : I) :
    pointCoordinates L I A
      (x ≫ (word L I e.symm (SignedPrimeTorusDenominatorR8.signedPrimePower p k b)).hom.hom) i =
      unitPower L p A k b (pointCoordinates L I A x (e i)) := by
  rw [word_point]
  exact (congrFun (TypeAReferenceTorusReturnR9.polynomial_tupleAction
    L I p A k b e.symm (pointCoordinates L I A x)) i).symm

variable (F L : Type) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (D0 : ClassicalBlockRationalDLInterfaceR7.BlockDatum F L)
  (r k : ℕ) (hk : 0 < k) (sgn : Bool) (v : Equiv.Perm (Fin D0.n))
  (hv : ∀ i j, D0.weight (v i) = D0.weight (v j) ↔ D0.weight i = D0.weight j)
  (H : Index r → GeneralLinearGroup (Fin D0.n) L)
  (hH : ∀ j, H j ∈ GeneralLinearWeightCentralizerR6.centralizer
    (Fin D0.n) D0.weight L)

local notation "P" => TypeAOrderedReturnIdentificationR10.ordered
  F L p D0 r k hk sgn v hv H hH
local notation "W" => PairedWordDatum.raw P

variable (lower : Bool) (T : TorusPair L p
  (PairedWordDatum.raw (TypeAOrderedReturnIdentificationR10.ordered
    F L p D0 r k hk sgn v hv H hH)) lower)

theorem dualConjugator_mem (j : Index r) :
    T.dualConjugator j ∈ GeneralLinearWeightCentralizerR6.centralizer
      (Fin D0.n) (fun i => if lower then D0.weight i else 0) L := by
  cases lower with
  | false =>
    apply (GeneralLinearWeightCentralizerR6.mem_centralizer
      (Fin D0.n) (fun _ => 0) L _).mpr
    intro i h hne
    exact (hne rfl).elim
  | true => exact T.lower_dual rfl j

def ofNative : TypeAGeometricDualTorusPresentationR12.PreimagePresentation
    F L p D0 r k hk sgn v hv H hH lower where
  embedding j := GeneralLinearConjugateDiagonalR12.embedding L (Fin D0.n)
    (fun i => if lower then D0.weight i else 0) (T.dualConjugator j)
    (dualConjugator_mem F L p D0 r k hk sgn v hv H hH lower T j)
  closed_embedding j := GeneralLinearConjugateDiagonalR12.embedding_isClosedImmersion
    L (Fin D0.n) (fun i => if lower then D0.weight i else 0) (T.dualConjugator j)
    (dualConjugator_mem F L p D0 r k hk sgn v hv H hH lower T j)
  scalar_square j := GeneralLinearConjugateDiagonalR12.scalar_square
    L (Fin D0.n) (fun i => if lower then D0.weight i else 0) (T.dualConjugator j)
    (dualConjugator_mem F L p D0 r k hk sgn v hv H hH lower T j)
  transition j := word L (Fin D0.n) (T.permutation j).symm
    (SignedPrimeTorusDenominatorR8.signedPrimePower p
      (MatrixData.step (WordDatum.toMatrixData W) j)
      (MatrixData.graph (WordDatum.toMatrixData W) j))
  word_square := by
    intro A x j
    rw [← Category.assoc (x (next r j))
      (word L (Fin D0.n) (T.permutation j).symm
        (SignedPrimeTorusDenominatorR8.signedPrimePower p
          (MatrixData.step (WordDatum.toMatrixData W) j)
          (MatrixData.graph (WordDatum.toMatrixData W) j))).hom.hom]
    rw [GeneralLinearConjugateDiagonalR12.embedding_point L (Fin D0.n)
      (fun i => if lower then D0.weight i else 0) (T.dualConjugator j)
      (dualConjugator_mem F L p D0 r k hk sgn v hv H hH lower T j) A]
    have hx : (fun i => GeneralLinearAffineGroupR6.pointEquiv L (Fin D0.n) A
        (x i ≫ (GeneralLinearConjugateDiagonalR12.embedding L (Fin D0.n)
          (fun h => if lower then D0.weight h else 0) (T.dualConjugator i)
          (dualConjugator_mem F L p D0 r k hk sgn v hv H hH lower T i)).hom.hom ≫
          (GeneralLinearCentralizerSchemeR6.inclusion L (Fin D0.n)
            (fun h => if lower then D0.weight h else 0)).hom.hom)) =
        conjugateDiagonal L A T.dualConjugator
          (fun i => pointCoordinates L (Fin D0.n) A (x i)) := by
      funext i
      exact GeneralLinearConjugateDiagonalR12.embedding_point L (Fin D0.n)
        (fun h => if lower then D0.weight h else 0) (T.dualConjugator i)
        (dualConjugator_mem F L p D0 r k hk sgn v hv H hH lower T i) A (x i)
    rw [hx]
    have hc : pointCoordinates L (Fin D0.n) A
        (x (next r j) ≫ (word L (Fin D0.n) (T.permutation j).symm
          (SignedPrimeTorusDenominatorR8.signedPrimePower p
            (MatrixData.step (WordDatum.toMatrixData W) j)
            (MatrixData.graph (WordDatum.toMatrixData W) j))).hom.hom) =
        fun i => unitPower L p A (MatrixData.step (WordDatum.toMatrixData W) j)
          (MatrixData.graph (WordDatum.toMatrixData W) j)
          (pointCoordinates L (Fin D0.n) A (x (next r j)) (T.permutation j i)) := by
      funext i
      exact native_word_point L (Fin D0.n) p _ _ _ A (x (next r j)) i
    rw [hc]
    exact (congrFun (T.dual_equation A
      (fun i => pointCoordinates L (Fin D0.n) A (x i))) j).symm

end Feit.TypeAGeometricDualTorusNativeR13
