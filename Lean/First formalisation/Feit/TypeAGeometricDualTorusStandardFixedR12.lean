import Feit.GeneralLinearDiagonalProjectiveR12
import Feit.TypeAGeometricDualTorusStandardR12

/-! The represented projective projection of the SAME standard full diagonal
presentation intertwines its opposite transition with the actual native dual
point word. The faithful literal matrix-PGL embedding then identifies fixedness.
This concerns the constructed standard presentation only. It does not identify
arbitrary geometric tori or assume an ambient PGL quotient functor. -/
noncomputable section
open scoped Classical
open CategoryTheory AlgebraicGeometry Opposite
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeAGeometricDualTorusStandardFixedR12
open Matrix PairedCyclicProductToralDomainR9
open IntegerWeightSchemeCocharacterR6 GeneralLinearDiagonalWordR12
open GeneralLinearDiagonalProjectiveR12 TypeADiagonalTorusRepresentationR8
open TypeAProjectiveDiagonalEmbeddingR8 TypeAProjectiveOppositeCycleR8

variable (K I : Type) [Field K] [Fintype I] [DecidableEq I]

def quotientPoint (i₀ : I) (A : CommAlgCat.{0} K)
    (x : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (diagonalGroup K I).X) :
    ProjectiveDiagonal I Aˣ :=
  projectiveCoordinatePoints I K A i₀
    (((algSpec.fullyFaithful (R := CommRingCat.of K)).preimage
      (x ≫ (projection K I).hom.hom)).unop.hom)

theorem quotientPoint_embedding (i₀ : I)
    (x : (algSpec (CommRingCat.of K)).obj (op (CommAlgCat.of K K)) ⟶
      (diagonalGroup K I).X) :
    embedding I K (quotientPoint K I i₀ (CommAlgCat.of K K) x) =
      ProjGenLinGroup.mk (GeneralLinearAffineGroupR6.pointEquiv K I (CommAlgCat.of K K)
        (x ≫ (GeneralLinearDiagonalSchemeR6.diagonalEmbedding K I).hom.hom)) := by
  rw [quotientPoint, projection_point, embedding_mk,
    GeneralLinearDiagonalWordSquareR12.diagonal_point,
    ClassicalConcreteTorusBaseChangeR8.diagonalUnit_field]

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
local notation "S" => TypeAGeometricDualTorusStandardR12.standard
  F L p D0 r k hk sgn v hv H hH

theorem transition_projection (lower : Bool) (j : Index r) :
    ((S lower).transition j) ≫ projection L (Fin D0.n) =
      projection L (Fin D0.n) ≫ TypeADiagonalFrobeniusR8.projectiveWord L (Fin D0.n)
        (MatrixData.permutation (WordDatum.toMatrixData W) j)
        (SignedPrimeTorusDenominatorR8.signedPrimePower p
          (MatrixData.step (WordDatum.toMatrixData W) j)
          (MatrixData.graph (WordDatum.toMatrixData W) j)) :=
  GeneralLinearDiagonalProjectiveR12.word_square L (Fin D0.n) _ _

theorem native_point_square (lower : Bool) (i₀ : Fin D0.n)
    (x : Index r → ((algSpec (CommRingCat.of L)).obj (op (CommAlgCat.of L L)) ⟶
      (diagonalGroup L (Fin D0.n)).X)) :
    productEmbedding (Fin D0.n) L (Index r)
      (fun j => quotientPoint L (Fin D0.n) i₀ (CommAlgCat.of L L)
        (x (next r j) ≫ ((S lower).transition j).hom.hom)) =
      WordDatum.dual W (productEmbedding (Fin D0.n) L (Index r)
        (fun j => quotientPoint L (Fin D0.n) i₀ (CommAlgCat.of L L) (x j))) := by
  change (fun j => embedding (Fin D0.n) L
    (quotientPoint L (Fin D0.n) i₀ (CommAlgCat.of L L)
      (x (next r j) ≫ ((S lower).transition j).hom.hom))) =
    WordDatum.dual W (fun j => embedding (Fin D0.n) L
      (quotientPoint L (Fin D0.n) i₀ (CommAlgCat.of L L) (x j)))
  simp only [quotientPoint_embedding]
  rw [WordDatum.dual_square]
  funext j
  apply congrArg ProjGenLinGroup.mk
  have h := (S lower).word_square (CommAlgCat.of L L) x j
  have hfac (i : Index r) :
      ((S lower).embedding i).hom.hom ≫
        (GeneralLinearCentralizerSchemeR6.inclusion L (Fin D0.n)
          (fun a => if lower then D0.weight a else 0)).hom.hom =
        (GeneralLinearDiagonalSchemeR6.diagonalEmbedding L (Fin D0.n)).hom.hom :=
    congrArg (fun f : diagonalGroup L (Fin D0.n) ⟶
      GeneralLinearAffineGroupR6.generalLinearGroup L (Fin D0.n) => f.hom.hom)
      (GeneralLinearDiagonalCentralizerR12.embedding_fac L (Fin D0.n)
        (fun a => if lower then D0.weight a else 0))
  simpa only [hfac, Category.assoc] using h

theorem fixed_iff (lower : Bool) (i₀ : Fin D0.n)
    (x : Index r → ((algSpec (CommRingCat.of L)).obj (op (CommAlgCat.of L L)) ⟶
      (diagonalGroup L (Fin D0.n)).X)) :
    (fun j => quotientPoint L (Fin D0.n) i₀ (CommAlgCat.of L L)
      (x (next r j) ≫ ((S lower).transition j).hom.hom)) =
        (fun j => quotientPoint L (Fin D0.n) i₀ (CommAlgCat.of L L) (x j)) ↔
    WordDatum.dual W (productEmbedding (Fin D0.n) L (Index r)
      (fun j => quotientPoint L (Fin D0.n) i₀ (CommAlgCat.of L L) (x j))) =
        productEmbedding (Fin D0.n) L (Index r)
          (fun j => quotientPoint L (Fin D0.n) i₀ (CommAlgCat.of L L) (x j)) := by
  rw [← native_point_square F L p D0 r k hk sgn v hv H hH lower i₀ x]
  exact (productEmbedding_injective (Fin D0.n) L (Index r)).eq_iff.symm

end Feit.TypeAGeometricDualTorusStandardFixedR12
