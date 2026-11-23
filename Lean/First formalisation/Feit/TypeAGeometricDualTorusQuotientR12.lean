import Feit.TypeAGeometricDualTorusPresentationR12
import Feit.GeneralLinearScalarTuplePointR12
import Feit.ScalarCompatibleProjectiveEmbeddingR12

/-! Every actual five-field preimage presentation gives faithful projective
point maps. The scalar law is derived from its literal cocharacter square,
and injectivity from its closed embedding and the closed block inclusion.
There is one common scalar quotient per original factor. No presentation
field, geometric coverage predicate, or ambient PGL scheme is added. -/
noncomputable section
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
open CategoryTheory AlgebraicGeometry Opposite
namespace Feit.TypeAGeometricDualTorusQuotientR12
open Matrix PairedCyclicProductToralDomainR9
open TypeADiagonalTorusRepresentationR8 TypeAGeometricDualTorusPresentationR12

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

def tupleMatrix (j : Index r) : (Fin D0.n → Lˣ) →* GeneralLinearGroup (Fin D0.n) L :=
  GeneralLinearScalarTuplePointR12.tupleHom L (Fin D0.n) (CommAlgCat.of L L)
    (S.embedding j ≫ GeneralLinearCentralizerSchemeR6.inclusion L (Fin D0.n)
      (fun i => if lower then D0.weight i else 0))

theorem tupleMatrix_injective (j : Index r) :
    Function.Injective (tupleMatrix F L p D0 r k hk sgn v hv H hH lower S j) := by
  letI := S.closed_embedding j
  letI := GeneralLinearCentralizerClosedR6.inclusion_isClosedImmersion L (Fin D0.n)
    (fun i => if lower then D0.weight i else 0)
  letI : Mono (S.embedding j).hom.hom := Over.mono_of_mono_left (S.embedding j).hom.hom
  letI : Mono (GeneralLinearCentralizerSchemeR6.inclusion L (Fin D0.n)
      (fun i => if lower then D0.weight i else 0)).hom.hom :=
    Over.mono_of_mono_left _
  letI : Mono (S.embedding j ≫ GeneralLinearCentralizerSchemeR6.inclusion L (Fin D0.n)
      (fun i => if lower then D0.weight i else 0)).hom.hom := by
    change Mono ((S.embedding j).hom.hom ≫
      (GeneralLinearCentralizerSchemeR6.inclusion L (Fin D0.n)
        (fun i => if lower then D0.weight i else 0)).hom.hom)
    infer_instance
  exact GeneralLinearScalarTuplePointR12.tupleHom_injective L (Fin D0.n)
    (CommAlgCat.of L L) _

theorem tupleMatrix_scalar (j : Index r) (c : Lˣ) :
    tupleMatrix F L p D0 r k hk sgn v hv H hH lower S j
      (commonScalar (Fin D0.n) Lˣ c) = GeneralLinearGroup.scalar (Fin D0.n) c :=
  GeneralLinearScalarTuplePointR12.tupleHom_scalar L (Fin D0.n) (CommAlgCat.of L L)
    _ (S.scalar_square j) c

def projectiveEmbedding (j : Index r) :
    ProjectiveDiagonal (Fin D0.n) Lˣ →* ProjGenLinGroup (Fin D0.n) L :=
  ScalarCompatibleProjectiveEmbeddingR12.embedding (Fin D0.n) L
    (tupleMatrix F L p D0 r k hk sgn v hv H hH lower S j)
    (tupleMatrix_scalar F L p D0 r k hk sgn v hv H hH lower S j)

theorem projectiveEmbedding_mk (j : Index r) (t : Fin D0.n → Lˣ) :
    projectiveEmbedding F L p D0 r k hk sgn v hv H hH lower S j
      (QuotientGroup.mk' (commonScalar (Fin D0.n) Lˣ).range t) =
        ProjGenLinGroup.mk (tupleMatrix F L p D0 r k hk sgn v hv H hH lower S j t) := rfl

theorem projectiveEmbedding_injective (j : Index r) :
    Function.Injective (projectiveEmbedding F L p D0 r k hk sgn v hv H hH lower S j) :=
  ScalarCompatibleProjectiveEmbeddingR12.embedding_injective (Fin D0.n) L _ _
    (tupleMatrix_injective F L p D0 r k hk sgn v hv H hH lower S j)

def productEmbedding : (Index r → ProjectiveDiagonal (Fin D0.n) Lˣ) →*
    (Index r → ProjGenLinGroup (Fin D0.n) L) where
  toFun t j := projectiveEmbedding F L p D0 r k hk sgn v hv H hH lower S j (t j)
  map_one' := by
    funext j
    exact (projectiveEmbedding F L p D0 r k hk sgn v hv H hH lower S j).map_one
  map_mul' t u := by
    funext j
    exact (projectiveEmbedding F L p D0 r k hk sgn v hv H hH lower S j).map_mul (t j) (u j)

theorem productEmbedding_injective :
    Function.Injective (productEmbedding F L p D0 r k hk sgn v hv H hH lower S) := by
  intro t u h
  funext j
  exact projectiveEmbedding_injective F L p D0 r k hk sgn v hv H hH lower S j
    (congrFun h j)

end Feit.TypeAGeometricDualTorusQuotientR12
