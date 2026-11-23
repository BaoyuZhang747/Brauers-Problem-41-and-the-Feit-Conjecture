import Feit.TypeAGeometricDualTorusTransitionR12

/-! The derived quotient transition of every actual five-field presentation
has the SAME native fixedness equation. Its fixed group embeds faithfully
in the existing native finite fixed group, and its image is exactly the
intersection with the original projective point image. No geometric torus
coverage, isogeny or recognition premise is introduced. -/
noncomputable section
open scoped Classical
namespace Feit.TypeAGeometricDualTorusFixedR12
open Matrix PairedCyclicProductToralDomainR9 TypeADiagonalTorusRepresentationR8
open TypeAGeometricDualTorusPresentationR12 TypeAGeometricDualTorusQuotientR12
open TypeAGeometricDualTorusTransitionR12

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

theorem fixed_iff (z : Index r → ProjectiveDiagonal (Fin D0.n) Lˣ) :
    productTransition F L p D0 r k hk sgn v hv H hH lower S z = z ↔
    WordDatum.dual W (productEmbedding F L p D0 r k hk sgn v hv H hH lower S z) =
      productEmbedding F L p D0 r k hk sgn v hv H hH lower S z := by
  rw [product_square]
  exact (productEmbedding_injective F L p D0 r k hk sgn v hv H hH lower S).eq_iff.symm

def fixedGroup : Subgroup (Index r → ProjectiveDiagonal (Fin D0.n) Lˣ) :=
  (productTransition F L p D0 r k hk sgn v hv H hH lower S).eqLocus
    (MonoidHom.id _)

def fixedEmbedding : fixedGroup F L p D0 r k hk sgn v hv H hH lower S →*
    LangFixedTransporterR3.fixedSubgroup (WordDatum.dual W) where
  toFun z := ⟨productEmbedding F L p D0 r k hk sgn v hv H hH lower S z.val,
    (fixed_iff F L p D0 r k hk sgn v hv H hH lower S z.val).mp z.property⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' z t := Subtype.ext (map_mul _ z.val t.val)

theorem fixedEmbedding_injective :
    Function.Injective (fixedEmbedding F L p D0 r k hk sgn v hv H hH lower S) := by
  intro z t h
  apply Subtype.ext
  apply productEmbedding_injective F L p D0 r k hk sgn v hv H hH lower S
  exact congrArg (fun x : LangFixedTransporterR3.fixedSubgroup (WordDatum.dual W) => x.val) h

theorem fixedGroup_finite : Finite (fixedGroup F L p D0 r k hk sgn v hv H hH lower S) :=
  Finite.of_injective (fixedEmbedding F L p D0 r k hk sgn v hv H hH lower S)
    (fixedEmbedding_injective F L p D0 r k hk sgn v hv H hH lower S)

theorem fixed_image :
    (fixedGroup F L p D0 r k hk sgn v hv H hH lower S).map
      (productEmbedding F L p D0 r k hk sgn v hv H hH lower S) =
    LangFixedTransporterR3.fixedSubgroup (WordDatum.dual W) ⊓
      (⊤ : Subgroup (Index r → ProjectiveDiagonal (Fin D0.n) Lˣ)).map
        (productEmbedding F L p D0 r k hk sgn v hv H hH lower S) := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨(fixed_iff F L p D0 r k hk sgn v hv H hH lower S z).mp hz, ⟨z, trivial, rfl⟩⟩
  · rintro ⟨hy, z, _, rfl⟩
    exact ⟨z, (fixed_iff F L p D0 r k hk sgn v hv H hH lower S z).mpr hy, rfl⟩

end Feit.TypeAGeometricDualTorusFixedR12
