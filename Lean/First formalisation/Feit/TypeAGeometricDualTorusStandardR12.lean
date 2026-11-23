import Feit.TypeAGeometricDualTorusPresentationR12
import Feit.GeneralLinearDiagonalCentralizerR12
import Feit.GeneralLinearDiagonalWordSquareR12

/-! The actual standard full diagonal presentations inhabit the five-field
object for the fixed ordered upper and lower data. Every field is derived
from represented maps: closed block embeddings, the whole scalar square,
and the literal opposite polynomial word on every coefficient algebra.
No quotient recognition, isogeny, native chart or coverage field is added. -/
noncomputable section
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
open CategoryTheory AlgebraicGeometry Opposite
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeAGeometricDualTorusStandardR12
open Matrix PairedCyclicProductToralDomainR9
open IntegerWeightSchemeCocharacterR6 GeneralLinearDiagonalWordR12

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

def standard (lower : Bool) :
    TypeAGeometricDualTorusPresentationR12.PreimagePresentation
      F L p D0 r k hk sgn v hv H hH lower where
  embedding _ := GeneralLinearDiagonalCentralizerR12.embedding L (Fin D0.n)
    (fun i => if lower then D0.weight i else 0)
  closed_embedding _ := GeneralLinearDiagonalCentralizerR12.embedding_isClosedImmersion
    L (Fin D0.n) (fun i => if lower then D0.weight i else 0)
  scalar_square _ := GeneralLinearDiagonalCentralizerR12.scalar_square
    L (Fin D0.n) (fun i => if lower then D0.weight i else 0)
  transition j := word L (Fin D0.n)
    (MatrixData.permutation (WordDatum.toMatrixData W) j).symm
    (SignedPrimeTorusDenominatorR8.signedPrimePower p
      (MatrixData.step (WordDatum.toMatrixData W) j)
      (MatrixData.graph (WordDatum.toMatrixData W) j))
  word_square := by
    intro A x j
    have hfac :
        (GeneralLinearDiagonalCentralizerR12.embedding L (Fin D0.n)
          (fun i => if lower then D0.weight i else 0)).hom.hom ≫
        (GeneralLinearCentralizerSchemeR6.inclusion L (Fin D0.n)
          (fun i => if lower then D0.weight i else 0)).hom.hom =
        (GeneralLinearDiagonalSchemeR6.diagonalEmbedding L (Fin D0.n)).hom.hom :=
      congrArg (fun f : diagonalGroup L (Fin D0.n) ⟶
        GeneralLinearAffineGroupR6.generalLinearGroup L (Fin D0.n) => f.hom.hom)
        (GeneralLinearDiagonalCentralizerR12.embedding_fac L (Fin D0.n)
          (fun i => if lower then D0.weight i else 0))
    have hinner : MatrixData.dualInner (WordDatum.toMatrixData W) j = 1 := rfl
    simp only [hfac, dualPolynomial, hinner, baseChange,
      map_one, one_mul, inv_one, mul_one]
    exact GeneralLinearDiagonalWordSquareR12.word_point_matrix L (Fin D0.n) p
      (MatrixData.step (WordDatum.toMatrixData W) j)
      (MatrixData.graph (WordDatum.toMatrixData W) j)
      (MatrixData.permutation (WordDatum.toMatrixData W) j).symm A (x (next r j))

end Feit.TypeAGeometricDualTorusStandardR12
