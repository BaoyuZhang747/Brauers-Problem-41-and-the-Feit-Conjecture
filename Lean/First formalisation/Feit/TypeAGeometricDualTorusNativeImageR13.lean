import Feit.TypeAGeometricDualTorusNativeR13
import Feit.TypeAGeometricDualTorusLeviR12
import Feit.TypeATorusChartMembershipR10

/-! The geometric presentation constructed from an original native chart
has exactly that chart's original projective torus point image. Its finite
fixed image is the SAME native rational torus, without a reverse geometric
recognition premise or any assertion of full geometric coverage. -/
noncomputable section
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
open CategoryTheory AlgebraicGeometry Opposite
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeAGeometricDualTorusNativeImageR13
open Matrix PairedCyclicProductToralDomainR9 TypeADiagonalTorusRepresentationR8
open TypeAGeometricDualTorusQuotientR12 TypeAGeometricDualTorusFixedR12
open GeneralLinearDiagonalTuplePointR12

variable (F L : Type) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (D0 : ClassicalBlockRationalDLInterfaceR7.BlockDatum F L)
  (r k : ℕ) (hk : 0 < k) (sgn : Bool) (v : Equiv.Perm (Fin D0.n))
  (hv : ∀ i j, D0.weight (v i) = D0.weight (v j) ↔ D0.weight i = D0.weight j)
  (H : Index r → GeneralLinearGroup (Fin D0.n) L)
  (hH : ∀ j, H j ∈ GeneralLinearWeightCentralizerR6.centralizer
    (Fin D0.n) D0.weight L)
  (lower : Bool) (T : TorusPair L p
    (PairedWordDatum.raw (TypeAOrderedReturnIdentificationR10.ordered
      F L p D0 r k hk sgn v hv H hH)) lower)

local notation "P" => TypeAOrderedReturnIdentificationR10.ordered
  F L p D0 r k hk sgn v hv H hH
local notation "W" => PairedWordDatum.raw P
local notation "S" => TypeAGeometricDualTorusNativeR13.ofNative
  F L p D0 r k hk sgn v hv H hH lower T

theorem tupleMatrix_native (j : Index r) (t : Fin D0.n → Lˣ) :
    tupleMatrix F L p D0 r k hk sgn v hv H hH lower S j t =
      T.dualConjugator j * ProjectiveDiagonalCentralizerR6.diagonalUnit L (Fin D0.n) t *
        (T.dualConjugator j)⁻¹ := by
  change GeneralLinearAffineGroupR6.pointEquiv L (Fin D0.n) (CommAlgCat.of L L)
    (tuplePoint L (Fin D0.n) (CommAlgCat.of L L) t ≫
      (GeneralLinearConjugateDiagonalR12.embedding L (Fin D0.n)
        (fun i => if lower then D0.weight i else 0) (T.dualConjugator j)
        (TypeAGeometricDualTorusNativeR13.dualConjugator_mem
          F L p D0 r k hk sgn v hv H hH lower T j)).hom.hom ≫
      (GeneralLinearCentralizerSchemeR6.inclusion L (Fin D0.n)
        (fun i => if lower then D0.weight i else 0)).hom.hom) = _
  rw [GeneralLinearConjugateDiagonalR12.embedding_point, tuplePoint_coordinates,
    ClassicalConcreteTorusBaseChangeR8.diagonalUnit_field]
  have hb : GeneralLinearInnerSchemeR7.baseMatrix L (Fin D0.n)
      (T.dualConjugator j) (CommAlgCat.of L L) = T.dualConjugator j := Units.ext rfl
  rw [hb]

theorem component_image (j : Index r) (g : ProjGenLinGroup (Fin D0.n) L) :
    (∃ z, projectiveEmbedding F L p D0 r k hk sgn v hv H hH lower S j z = g) ↔
      g ∈ (ClassicalBlockRationalDLInterfaceR7.torusConjugate L D0.n
        (T.dualConjugator j)).map ProjGenLinGroup.mk := by
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨t, rfl⟩ := QuotientGroup.mk'_surjective (commonScalar (Fin D0.n) Lˣ).range z
    rw [projectiveEmbedding_mk, tupleMatrix_native]
    exact ⟨_, (TypeATorusChartMembershipR10.mem_iff_coordinates L D0.n _ _).mpr
      ⟨t, rfl⟩, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨t, rfl⟩ := (TypeATorusChartMembershipR10.mem_iff_coordinates
      L D0.n (T.dualConjugator j) a).mp ha
    refine ⟨QuotientGroup.mk' (commonScalar (Fin D0.n) Lˣ).range t, ?_⟩
    rw [projectiveEmbedding_mk, tupleMatrix_native]

theorem product_image :
    (⊤ : Subgroup (Index r → ProjectiveDiagonal (Fin D0.n) Lˣ)).map
      (productEmbedding F L p D0 r k hk sgn v hv H hH lower S) =
    productSubgroup (fun j => (ClassicalBlockRationalDLInterfaceR7.torusConjugate
      L D0.n (T.dualConjugator j)).map ProjGenLinGroup.mk) := by
  ext g
  constructor
  · rintro ⟨z, _, rfl⟩
    intro j
    exact (component_image F L p D0 r k hk sgn v hv H hH lower T j _).mp ⟨z j, rfl⟩
  · intro hg
    have hex : ∀ j, ∃ z, projectiveEmbedding F L p D0 r k hk sgn v hv H hH lower S j z =
        g j := fun j => (component_image F L p D0 r k hk sgn v hv H hH lower T j _).mpr (hg j)
    choose z hz using hex
    exact ⟨z, trivial, funext hz⟩

theorem native_torus_image :
    (⊤ : Subgroup (fixedGroup F L p D0 r k hk sgn v hv H hH lower S)).map
      (TypeAGeometricDualTorusLeviR12.rationalEmbedding
        F L p D0 r k hk sgn v hv H hH lower S) =
      dualTorusPoints L p W lower T := by
  ext g
  constructor
  · rintro ⟨z, _, rfl⟩
    change productEmbedding F L p D0 r k hk sgn v hv H hH lower S z.val ∈
      productSubgroup (fun j => (ClassicalBlockRationalDLInterfaceR7.torusConjugate
        L D0.n (T.dualConjugator j)).map ProjGenLinGroup.mk)
    rw [← product_image F L p D0 r k hk sgn v hv H hH lower T]
    exact ⟨z.val, trivial, rfl⟩
  · intro hg
    change g.val ∈ productSubgroup (fun j =>
      (ClassicalBlockRationalDLInterfaceR7.torusConjugate L D0.n
        (T.dualConjugator j)).map ProjGenLinGroup.mk) at hg
    rw [← product_image F L p D0 r k hk sgn v hv H hH lower T] at hg
    obtain ⟨z, _, hz⟩ := hg
    have hf : z ∈ fixedGroup F L p D0 r k hk sgn v hv H hH lower S := by
      apply (fixed_iff F L p D0 r k hk sgn v hv H hH lower S z).mpr
      rw [hz]
      exact g.property.1
    exact ⟨⟨z, hf⟩, trivial, Subtype.ext hz⟩

end Feit.TypeAGeometricDualTorusNativeImageR13
