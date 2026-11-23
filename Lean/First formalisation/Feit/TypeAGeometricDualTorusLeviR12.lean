import Feit.TypeAGeometricDualTorusFixedR12

/-! The original presentation already factors through the literal weighted
GL centralizer. Its projective point image therefore lies in the SAME native
lower Levi. The derived finite fixed group embeds in the original rational
dual group, without any extra Levi or torus-recognition hypothesis. -/
noncomputable section
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
open CategoryTheory AlgebraicGeometry Opposite
namespace Feit.TypeAGeometricDualTorusLeviR12
open Matrix PairedCyclicProductToralDomainR9 TypeADiagonalTorusRepresentationR8
open TypeAGeometricDualTorusPresentationR12 TypeAGeometricDualTorusQuotientR12
open TypeAGeometricDualTorusFixedR12 GeneralLinearDiagonalTuplePointR12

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

theorem tupleMatrix_mem (j : Index r) (t : Fin D0.n → Lˣ) :
    tupleMatrix F L p D0 r k hk sgn v hv H hH lower S j t ∈
      GeneralLinearWeightCentralizerR6.centralizer (Fin D0.n)
        (fun i => if lower then D0.weight i else 0) L := by
  change GeneralLinearAffineGroupR6.pointEquiv L (Fin D0.n) (CommAlgCat.of L L)
    (tuplePoint L (Fin D0.n) (CommAlgCat.of L L) t ≫ (S.embedding j).hom.hom ≫
      (GeneralLinearCentralizerSchemeR6.inclusion L (Fin D0.n)
        (fun i => if lower then D0.weight i else 0)).hom.hom) ∈ _
  rw [← Category.assoc, GeneralLinearCentralizerSchemeR6.inclusion_point]
  exact (GeneralLinearCentralizerSchemeR6.pointEquiv L (Fin D0.n)
    (fun i => if lower then D0.weight i else 0) (CommAlgCat.of L L) _).property

theorem productEmbedding_lower (z : Index r → ProjectiveDiagonal (Fin D0.n) Lˣ) :
    productEmbedding F L p D0 r k hk sgn v hv H hH lower S z ∈
      if lower then geometricDualLevi L (WordDatum.toMatrixData W) else ⊤ := by
  cases lower with
  | false => trivial
  | true =>
    change ∀ j, projectiveEmbedding F L p D0 r k hk sgn v hv H hH true S j (z j) ∈
      (GeneralLinearWeightCentralizerR6.centralizer (Fin D0.n) D0.weight L).map
        ProjGenLinGroup.mk
    intro j
    obtain ⟨t, ht⟩ := QuotientGroup.mk'_surjective (commonScalar (Fin D0.n) Lˣ).range (z j)
    rw [← ht, projectiveEmbedding_mk]
    exact ⟨_, tupleMatrix_mem F L p D0 r k hk sgn v hv H hH true S j t, rfl⟩

def rationalEmbedding : fixedGroup F L p D0 r k hk sgn v hv H hH lower S →*
    rationalDual L p W lower where
  toFun z := ⟨productEmbedding F L p D0 r k hk sgn v hv H hH lower S z.val,
    ⟨(fixed_iff F L p D0 r k hk sgn v hv H hH lower S z.val).mp z.property,
      productEmbedding_lower F L p D0 r k hk sgn v hv H hH lower S z.val⟩⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' z t := Subtype.ext (map_mul _ z.val t.val)

theorem rationalEmbedding_injective :
    Function.Injective (rationalEmbedding F L p D0 r k hk sgn v hv H hH lower S) := by
  intro z t h
  apply Subtype.ext
  apply productEmbedding_injective F L p D0 r k hk sgn v hv H hH lower S
  exact congrArg (fun x : rationalDual L p W lower => x.val) h

theorem rational_image :
    (fixedGroup F L p D0 r k hk sgn v hv H hH lower S).map
      (productEmbedding F L p D0 r k hk sgn v hv H hH lower S) =
    rationalDual L p W lower ⊓
      (⊤ : Subgroup (Index r → ProjectiveDiagonal (Fin D0.n) Lˣ)).map
        (productEmbedding F L p D0 r k hk sgn v hv H hH lower S) := by
  rw [fixed_image]
  ext y
  constructor
  · rintro ⟨hy, z, _, rfl⟩
    exact ⟨⟨hy, productEmbedding_lower F L p D0 r k hk sgn v hv H hH lower S z⟩,
      ⟨z, trivial, rfl⟩⟩
  · rintro ⟨⟨hy, _⟩, hz⟩
    exact ⟨hy, hz⟩

end Feit.TypeAGeometricDualTorusLeviR12
