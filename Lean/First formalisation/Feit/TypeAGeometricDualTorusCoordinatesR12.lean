import Feit.TypeAGeometricDualTorusQuotientR12
import Feit.GeneralLinearDiagonalTupleMapR12

/-! The original five-field geometric presentation supplies an actual
transition on unit tuples. Its literal matrix square and projective
square are derived from the existing all-algebra word square. -/
noncomputable section
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
open CategoryTheory AlgebraicGeometry Opposite
namespace Feit.TypeAGeometricDualTorusCoordinatesR12
open Matrix PairedCyclicProductToralDomainR9
open TypeAGeometricDualTorusPresentationR12 TypeAGeometricDualTorusQuotientR12
open GeneralLinearDiagonalTuplePointR12 GeneralLinearDiagonalTupleMapR12

variable (F L : Type) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (D0 : ClassicalBlockRationalDLInterfaceR7.BlockDatum F L)
  (r k : ℕ) (hk : 0 < k) (sgn : Bool) (v : Equiv.Perm (Fin D0.n))
  (hv : ∀ i j, D0.weight (v i) = D0.weight (v j) ↔ D0.weight i = D0.weight j)
  (H : Index r → GeneralLinearGroup (Fin D0.n) L)
  (hH : ∀ j, H j ∈ GeneralLinearWeightCentralizerR6.centralizer
    (Fin D0.n) D0.weight L)
  (lower : Bool)
  (S : PreimagePresentation F L p D0 r k hk sgn v hv H hH lower)

local notation "P" => TypeAOrderedReturnIdentificationR10.ordered
  F L p D0 r k hk sgn v hv H hH
local notation "W" => PairedWordDatum.raw P

def tupleTransition (j : Index r) : (Fin D0.n → Lˣ) →* (Fin D0.n → Lˣ) :=
  tupleMap L (Fin D0.n) (CommAlgCat.of L L) (S.transition j)

theorem matrix_transition (t : Index r → Fin D0.n → Lˣ) (j : Index r) :
    tupleMatrix F L p D0 r k hk sgn v hv H hH lower S j
      (tupleTransition F L p D0 r k hk sgn v hv H hH lower S j (t (next r j))) =
    dualPolynomial L p (WordDatum.toMatrixData W) L
      (fun i => tupleMatrix F L p D0 r k hk sgn v hv H hH lower S i (t i)) j := by
  change GeneralLinearAffineGroupR6.pointEquiv L (Fin D0.n) (CommAlgCat.of L L)
      (tuplePoint L (Fin D0.n) (CommAlgCat.of L L)
        (tupleMap L (Fin D0.n) (CommAlgCat.of L L) (S.transition j) (t (next r j))) ≫
          (S.embedding j).hom.hom ≫
          (GeneralLinearCentralizerSchemeR6.inclusion L (Fin D0.n)
            (fun i => if lower then D0.weight i else 0)).hom.hom) =
    dualPolynomial L p (WordDatum.toMatrixData W) L
      (fun i => GeneralLinearAffineGroupR6.pointEquiv L (Fin D0.n) (CommAlgCat.of L L)
        (tuplePoint L (Fin D0.n) (CommAlgCat.of L L) (t i) ≫
          (S.embedding i).hom.hom ≫
          (GeneralLinearCentralizerSchemeR6.inclusion L (Fin D0.n)
            (fun a => if lower then D0.weight a else 0)).hom.hom)) j
  rw [tuplePoint_tupleMap, Category.assoc]
  exact S.word_square (CommAlgCat.of L L)
    (fun i => tuplePoint L (Fin D0.n) (CommAlgCat.of L L) (t i)) j

theorem projective_tuple_square (t : Index r → Fin D0.n → Lˣ) :
    WordDatum.dual W (fun j => ProjGenLinGroup.mk
      (tupleMatrix F L p D0 r k hk sgn v hv H hH lower S j (t j))) =
    fun j => ProjGenLinGroup.mk
      (tupleMatrix F L p D0 r k hk sgn v hv H hH lower S j
        (tupleTransition F L p D0 r k hk sgn v hv H hH lower S j (t (next r j)))) := by
  exact (WordDatum.dual_square W _).trans (funext (fun j =>
    congrArg ProjGenLinGroup.mk
      (matrix_transition F L p D0 r k hk sgn v hv H hH lower S t j).symm))

end Feit.TypeAGeometricDualTorusCoordinatesR12
