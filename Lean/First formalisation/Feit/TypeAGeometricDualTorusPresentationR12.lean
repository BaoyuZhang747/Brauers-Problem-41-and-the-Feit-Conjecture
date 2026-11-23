import Feit.TypeAOrderedReturnIdentificationR10
import Feit.GeneralLinearCentralizerClosedR6
import Feit.GeneralLinearDiagonalSchemeR6

/-! WORK ONLY: actual scalar-compatible closed torus presentations in the
GL preimage of one fixed ordered upper or lower projective model.

The fields give represented embeddings, the whole scalar square, and the
restriction of the literal positive dual word on every coefficient algebra.
They do not supply native charts, quotient recognition, an isogeny, a return
formula, rational conjugacy, geometric coverage, or a series conclusion.
The quotient retains one common scalar per original ambient factor, even
when the lower group has multiple weight blocks. No PGL functor is assumed.
-/
noncomputable section
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
open CategoryTheory AlgebraicGeometry Opposite
namespace Feit.TypeAGeometricDualTorusPresentationR12
open Matrix PairedCyclicProductToralDomainR9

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

/-- The fixed ordered datum determines every arrow in this condition.
The torus embeddings are arbitrary actual geometric objects. No native
TorusPair presentation or applicability predicate is a field. -/
structure PreimagePresentation (lower : Bool) where
  embedding : ∀ j : Index r,
    IntegerWeightSchemeCocharacterR6.diagonalGroup L (Fin D0.n) ⟶
      GeneralLinearCentralizerSchemeR6.centralizerGroup L (Fin D0.n)
        (fun i => if lower then D0.weight i else 0)
  closed_embedding : ∀ j, IsClosedImmersion (embedding j).hom.hom.left
  scalar_square : ∀ j,
    IntegerWeightSchemeCocharacterR6.cocharacter L (Fin D0.n) (fun _ => 1) ≫
      embedding j ≫ GeneralLinearCentralizerSchemeR6.inclusion L (Fin D0.n)
        (fun i => if lower then D0.weight i else 0) =
      GeneralLinearDiagonalSchemeR6.generalLinearCocharacter L (Fin D0.n) (fun _ => 1)
  transition : ∀ j : Index r,
    IntegerWeightSchemeCocharacterR6.diagonalGroup L (Fin D0.n) ⟶
      IntegerWeightSchemeCocharacterR6.diagonalGroup L (Fin D0.n)
  word_square : ∀ (A : CommAlgCat.{0} L)
    (x : Index r → ((algSpec (CommRingCat.of L)).obj (op A) ⟶
      (IntegerWeightSchemeCocharacterR6.diagonalGroup L (Fin D0.n)).X))
    (j : Index r),
    GeneralLinearAffineGroupR6.pointEquiv L (Fin D0.n) A
      (x (next r j) ≫ (transition j).hom.hom ≫ (embedding j).hom.hom ≫
        (GeneralLinearCentralizerSchemeR6.inclusion L (Fin D0.n)
          (fun i => if lower then D0.weight i else 0)).hom.hom) =
      dualPolynomial L p (WordDatum.toMatrixData W) A
        (fun i => GeneralLinearAffineGroupR6.pointEquiv L (Fin D0.n) A
          (x i ≫ (embedding i).hom.hom ≫
            (GeneralLinearCentralizerSchemeR6.inclusion L (Fin D0.n)
              (fun h => if lower then D0.weight h else 0)).hom.hom)) j

end Feit.TypeAGeometricDualTorusPresentationR12
