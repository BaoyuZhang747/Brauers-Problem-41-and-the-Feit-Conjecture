import Feit.TypeAGeometricDualTorusCoordinatesR12

/-! The actual transition preserves the whole common-scalar kernel, as
follows from its proved matrix word square and the faithful projective
embedding. Hence it descends to the same projective diagonal quotient.
No scalar-preservation, isogeny or recognition premise is introduced. -/
noncomputable section
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
open CategoryTheory AlgebraicGeometry Opposite
namespace Feit.TypeAGeometricDualTorusTransitionR12
open Matrix PairedCyclicProductToralDomainR9 TypeADiagonalTorusRepresentationR8
open TypeAGeometricDualTorusPresentationR12 TypeAGeometricDualTorusQuotientR12
open TypeAGeometricDualTorusCoordinatesR12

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

theorem tupleTransition_scalar (j : Index r) (c : Lˣ) :
    QuotientGroup.mk' (commonScalar (Fin D0.n) Lˣ).range
      (tupleTransition F L p D0 r k hk sgn v hv H hH lower S j
        (commonScalar (Fin D0.n) Lˣ c)) = 1 := by
  apply projectiveEmbedding_injective F L p D0 r k hk sgn v hv H hH lower S j
  rw [projectiveEmbedding_mk, map_one]
  have ht : (fun i : Index r => ProjGenLinGroup.mk
      (tupleMatrix F L p D0 r k hk sgn v hv H hH lower S i
        (commonScalar (Fin D0.n) Lˣ c))) = 1 := by
    funext i
    rw [tupleMatrix_scalar, ProjGenLinGroup.mk_scalar]
    rfl
  have h := congrFun
    (projective_tuple_square F L p D0 r k hk sgn v hv H hH lower S
      (fun _ => commonScalar (Fin D0.n) Lˣ c)) j
  rw [ht, map_one] at h
  exact h.symm

def projectiveTransition (j : Index r) :
    ProjectiveDiagonal (Fin D0.n) Lˣ →* ProjectiveDiagonal (Fin D0.n) Lˣ :=
  QuotientGroup.lift _
    ((QuotientGroup.mk' (commonScalar (Fin D0.n) Lˣ).range).comp
      (tupleTransition F L p D0 r k hk sgn v hv H hH lower S j)) (by
    rintro _ ⟨c, rfl⟩
    exact tupleTransition_scalar F L p D0 r k hk sgn v hv H hH lower S j c)

theorem projectiveTransition_mk (j : Index r) (t : Fin D0.n → Lˣ) :
    projectiveTransition F L p D0 r k hk sgn v hv H hH lower S j
      (QuotientGroup.mk' (commonScalar (Fin D0.n) Lˣ).range t) =
    QuotientGroup.mk' (commonScalar (Fin D0.n) Lˣ).range
      (tupleTransition F L p D0 r k hk sgn v hv H hH lower S j t) := rfl

def productTransition : (Index r → ProjectiveDiagonal (Fin D0.n) Lˣ) →*
    (Index r → ProjectiveDiagonal (Fin D0.n) Lˣ) where
  toFun t j := projectiveTransition F L p D0 r k hk sgn v hv H hH lower S j (t (next r j))
  map_one' := by
    funext j
    exact (projectiveTransition F L p D0 r k hk sgn v hv H hH lower S j).map_one
  map_mul' t u := by
    funext j
    exact (projectiveTransition F L p D0 r k hk sgn v hv H hH lower S j).map_mul
      (t (next r j)) (u (next r j))

theorem product_square (z : Index r → ProjectiveDiagonal (Fin D0.n) Lˣ) :
    WordDatum.dual W (productEmbedding F L p D0 r k hk sgn v hv H hH lower S z) =
    productEmbedding F L p D0 r k hk sgn v hv H hH lower S
      (productTransition F L p D0 r k hk sgn v hv H hH lower S z) := by
  choose t ht using fun j =>
    QuotientGroup.mk'_surjective (commonScalar (Fin D0.n) Lˣ).range (z j)
  have hz : (fun j => QuotientGroup.mk' (commonScalar (Fin D0.n) Lˣ).range (t j)) = z :=
    funext ht
  rw [← hz]
  change WordDatum.dual W (fun j => ProjGenLinGroup.mk
      (tupleMatrix F L p D0 r k hk sgn v hv H hH lower S j (t j))) =
    fun j => ProjGenLinGroup.mk
      (tupleMatrix F L p D0 r k hk sgn v hv H hH lower S j
        (tupleTransition F L p D0 r k hk sgn v hv H hH lower S j (t (next r j))))
  exact projective_tuple_square F L p D0 r k hk sgn v hv H hH lower S t

end Feit.TypeAGeometricDualTorusTransitionR12
