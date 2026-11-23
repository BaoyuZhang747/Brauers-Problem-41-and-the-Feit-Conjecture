import Feit.ModularBlockGroupCoordinatesR2

/-!
# Covering defined by actual block idempotents

For a normal subgroup N of G, the upper block B covers the lower block b
when B times the image of b under the actual subgroup-algebra inclusion is
nonzero. Both blocks belong to group algebras over the same field. The purely
algebraic transport proofs work over any field, hence in particular over the
same characteristic-p field used for modular blocks. No abstract covering
relation, defect relation, or block-existence assertion is supplied.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Feit.ActualBlockCoveringR2
open ModularBlocks

universe u
variable {K G H : Type u} [Field K] [Group G] [Group H]

/-- The literal algebra inclusion on the subgroup basis. -/
def subgroupAlgebraMap (K : Type u) [Field K] (N : Subgroup G) :
    MonoidAlgebra K N →+* MonoidAlgebra K G :=
  MonoidAlgebra.mapDomainRingHom K N.subtype

@[simp] theorem subgroupAlgebraMap_single (N : Subgroup G) (n : N) (r : K) :
    subgroupAlgebraMap K N (MonoidAlgebra.single n r) =
      MonoidAlgebra.single (n : G) r := by
  simp [subgroupAlgebraMap]

theorem subgroupAlgebraMap_injective (N : Subgroup G) :
    Function.Injective (subgroupAlgebraMap K N) :=
  MonoidAlgebra.mapDomain_injective Subtype.val_injective

/-- Actual block covering for a normal subgroup, with the upper block first. -/
def Covers (N : Subgroup G) [N.Normal] (B : Block K G) (b : Block K N) : Prop :=
  B.val * subgroupAlgebraMap K N b.val ≠ 0

theorem covers_iff_product_ne_zero (N : Subgroup G) [N.Normal]
    (B : Block K G) (b : Block K N) :
    Covers N B b ↔ B.val * subgroupAlgebraMap K N b.val ≠ 0 := Iff.rfl

/-- Product orientation is immaterial because the upper block is central. -/
theorem covers_iff_reverse_product_ne_zero (N : Subgroup G) [N.Normal]
    (B : Block K G) (b : Block K N) :
    Covers N B b ↔ subgroupAlgebraMap K N b.val * B.val ≠ 0 := by
  unfold Covers
  rw [(B.property.central.comm _).eq]

/-- Group-algebra transport commutes with the actual subgroup inclusion. -/
theorem subgroupAlgebraMap_natural (N : Subgroup G) (M : Subgroup H)
    (e : G ≃* H) (f : N ≃* M) (hcomm : ∀ n : N, e n = (f n : H))
    (x : MonoidAlgebra K N) :
    MonoidAlgebra.mapDomainRingEquiv K e (subgroupAlgebraMap K N x) =
      subgroupAlgebraMap K M (MonoidAlgebra.mapDomainRingEquiv K f x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single n r => simp [hcomm]

/-- The nonzero product is transported by an actual ring equivalence. -/
theorem blockProduct_natural (N : Subgroup G) (M : Subgroup H)
    (e : G ≃* H) (f : N ≃* M) (hcomm : ∀ n : N, e n = (f n : H))
    (B : Block K G) (b : Block K N) :
    MonoidAlgebra.mapDomainRingEquiv K e (B.val * subgroupAlgebraMap K N b.val) =
      (blockGroupEquiv e B).val * subgroupAlgebraMap K M (blockGroupEquiv f b).val := by
  rw [map_mul, subgroupAlgebraMap_natural N M e f hcomm]
  rfl

/-- Covering is preserved and reflected by a commuting group-isomorphism square. -/
theorem covers_groupEquiv_iff (N : Subgroup G) (M : Subgroup H)
    [N.Normal] [M.Normal] (e : G ≃* H) (f : N ≃* M)
    (hcomm : ∀ n : N, e n = (f n : H)) (B : Block K G) (b : Block K N) :
    Covers M (blockGroupEquiv e B) (blockGroupEquiv f b) ↔ Covers N B b := by
  unfold Covers
  rw [← blockProduct_natural N M e f hcomm B b]
  exact map_ne_zero_iff (MonoidAlgebra.mapDomainRingEquiv K e)
    (MonoidAlgebra.mapDomainRingEquiv K e).injective

/-- The same result for compatible actual automorphisms of the ambient and
normal subgroup groups. -/
theorem covers_mapBlock_iff (N : Subgroup G) [N.Normal]
    (e : MulAut G) (f : MulAut N) (hcomm : ∀ n : N, e n = (f n : G))
    (B : Block K G) (b : Block K N) :
    Covers N (mapBlock e B) (mapBlock f b) ↔ Covers N B b :=
  covers_groupEquiv_iff N N e f hcomm B b

/-- If the actual upper block is fixed, its covered lower blocks are permuted
by every compatible automorphism. -/
theorem covers_lower_mapBlock_iff (N : Subgroup G) [N.Normal]
    (e : MulAut G) (f : MulAut N) (hcomm : ∀ n : N, e n = (f n : G))
    (B : Block K G) (b : Block K N) (hB : mapBlock e B = B) :
    Covers N B (mapBlock f b) ↔ Covers N B b := by
  simpa only [hB] using covers_mapBlock_iff N e f hcomm B b

/-- A fixed lower block similarly gives a stable set of actual covering blocks. -/
theorem covers_upper_mapBlock_iff (N : Subgroup G) [N.Normal]
    (e : MulAut G) (f : MulAut N) (hcomm : ∀ n : N, e n = (f n : G))
    (B : Block K G) (b : Block K N) (hb : mapBlock f b = b) :
    Covers N (mapBlock e B) b ↔ Covers N B b := by
  simpa only [hb] using covers_mapBlock_iff N e f hcomm B b

/-- A unique covering block of a fixed lower block is fixed; uniqueness is
an explicit auxiliary premise, not a claimed block-covering theorem. -/
theorem unique_covering_fixed (N : Subgroup G) [N.Normal]
    (e : MulAut G) (f : MulAut N) (hcomm : ∀ n : N, e n = (f n : G))
    (B : Block K G) (b : Block K N) (hcover : Covers N B b)
    (hunique : ∀ B' : Block K G, Covers N B' b → B' = B)
    (hb : mapBlock f b = b) : mapBlock e B = B :=
  hunique _ ((covers_upper_mapBlock_iff N e f hcomm B b hb).mpr hcover)

end Feit.ActualBlockCoveringR2
