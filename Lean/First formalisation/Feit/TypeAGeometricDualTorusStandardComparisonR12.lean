import Feit.TypeAGeometricDualTorusFixedR12
import Feit.TypeAGeometricDualTorusStandardR12
import Feit.TypeAProjectiveOppositeCycleR8

/-! The quotient embedding derived from the actual standard five-field
presentation is the existing native diagonal embedding, with literal matrix
values. The derived transition and fixedness therefore use that SAME native
map. No geometric recognition, quotient-scheme or coverage premise is added. -/
noncomputable section
open scoped Classical
open CategoryTheory AlgebraicGeometry Opposite
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeAGeometricDualTorusStandardComparisonR12
open Matrix PairedCyclicProductToralDomainR9 TypeADiagonalTorusRepresentationR8
open TypeAGeometricDualTorusQuotientR12 TypeAGeometricDualTorusTransitionR12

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

local notation "P" => TypeAOrderedReturnIdentificationR10.ordered
  F L p D0 r k hk sgn v hv H hH
local notation "W" => PairedWordDatum.raw P
local notation "S" => TypeAGeometricDualTorusStandardR12.standard
  F L p D0 r k hk sgn v hv H hH lower

theorem tupleMatrix_standard (j : Index r) (t : Fin D0.n → Lˣ) :
    tupleMatrix F L p D0 r k hk sgn v hv H hH lower S j t =
      ProjectiveDiagonalCentralizerR6.diagonalUnit L (Fin D0.n) t := by
  change GeneralLinearScalarTuplePointR12.tupleHom L (Fin D0.n) (CommAlgCat.of L L)
    (GeneralLinearDiagonalCentralizerR12.embedding L (Fin D0.n)
      (fun i => if lower then D0.weight i else 0) ≫
      GeneralLinearCentralizerSchemeR6.inclusion L (Fin D0.n)
        (fun i => if lower then D0.weight i else 0)) t = _
  rw [GeneralLinearDiagonalCentralizerR12.embedding_fac]
  change GeneralLinearAffineGroupR6.pointEquiv L (Fin D0.n) (CommAlgCat.of L L)
    (GeneralLinearDiagonalTuplePointR12.tuplePoint L (Fin D0.n) (CommAlgCat.of L L) t ≫
      (GeneralLinearDiagonalSchemeR6.diagonalEmbedding L (Fin D0.n)).hom.hom) = _
  rw [GeneralLinearDiagonalTuplePointR12.tuplePoint_diagonal,
    ClassicalConcreteTorusBaseChangeR8.diagonalUnit_field]

theorem projectiveEmbedding_standard (j : Index r) :
    projectiveEmbedding F L p D0 r k hk sgn v hv H hH lower S j =
      TypeAProjectiveDiagonalEmbeddingR8.embedding (Fin D0.n) L := by
  apply MonoidHom.ext
  intro z
  obtain ⟨t, rfl⟩ := QuotientGroup.mk'_surjective (commonScalar (Fin D0.n) Lˣ).range z
  rw [projectiveEmbedding_mk, TypeAProjectiveDiagonalEmbeddingR8.embedding_mk,
    tupleMatrix_standard]

theorem productEmbedding_standard :
    productEmbedding F L p D0 r k hk sgn v hv H hH lower S =
      TypeAProjectiveOppositeCycleR8.productEmbedding (Fin D0.n) L (Index r) := by
  apply MonoidHom.ext
  intro z
  funext j
  exact congrArg (fun f : ProjectiveDiagonal (Fin D0.n) Lˣ →*
    ProjGenLinGroup (Fin D0.n) L => f (z j))
      (projectiveEmbedding_standard F L p D0 r k hk sgn v hv H hH lower j)

theorem native_transition_square (z : Index r → ProjectiveDiagonal (Fin D0.n) Lˣ) :
    WordDatum.dual W (TypeAProjectiveOppositeCycleR8.productEmbedding (Fin D0.n) L (Index r) z) =
      TypeAProjectiveOppositeCycleR8.productEmbedding (Fin D0.n) L (Index r)
        (productTransition F L p D0 r k hk sgn v hv H hH lower S z) := by
  simpa only [productEmbedding_standard] using
    product_square F L p D0 r k hk sgn v hv H hH lower S z

theorem native_fixed_iff (z : Index r → ProjectiveDiagonal (Fin D0.n) Lˣ) :
    productTransition F L p D0 r k hk sgn v hv H hH lower S z = z ↔
      WordDatum.dual W (TypeAProjectiveOppositeCycleR8.productEmbedding (Fin D0.n) L (Index r) z) =
        TypeAProjectiveOppositeCycleR8.productEmbedding (Fin D0.n) L (Index r) z := by
  simpa only [productEmbedding_standard] using
    TypeAGeometricDualTorusFixedR12.fixed_iff F L p D0 r k hk sgn v hv H hH lower S z

end Feit.TypeAGeometricDualTorusStandardComparisonR12
