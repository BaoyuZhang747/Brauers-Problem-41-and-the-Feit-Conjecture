import Feit.TypeA4LatticeDiscriminantR20
import Feit.A4PairDiscriminantGlueR19

/-! The literal glue preimage in the existing pair of A4 weight lattices.
Both index-five quotients are constructed from the proved discriminant maps.
This does not identify the resulting integral group with a Euclidean E8 lattice. -/
noncomputable section
namespace Feit.TypeA4PairGlueLatticeR20
open TypeADiagonalLatticesR8 TypeA4LatticeDiscriminantR20
open A4PairDiscriminantGlueR19

abbrev WeightPair := Character (Fin 5) × Character (Fin 5)

def pairDiscriminant : WeightPair →+ Discriminant :=
  discriminant.prodMap discriminant

def rootPair : AddSubgroup WeightPair :=
  rootInclusion.range.prod rootInclusion.range

theorem pairDiscriminant_surjective : Function.Surjective pairDiscriminant := by
  intro z
  obtain ⟨x, hx⟩ := discriminant_surjective z.1
  obtain ⟨y, hy⟩ := discriminant_surjective z.2
  exact ⟨(x, y), Prod.ext hx hy⟩

theorem rootPair_eq_kernel : rootPair = pairDiscriminant.ker := by
  ext x
  change (x.1 ∈ rootInclusion.range ∧ x.2 ∈ rootInclusion.range) ↔
    pairDiscriminant x = 0
  rw [root_range_eq_kernel]
  change (discriminant x.1 = 0 ∧ discriminant x.2 = 0) ↔
    (discriminant x.1, discriminant x.2) = (0, 0)
  exact ⟨fun h => Prod.ext h.1 h.2,
    fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩

def glued : AddSubgroup WeightPair := glue.comap pairDiscriminant

theorem mem_glued (x : WeightPair) :
    x ∈ glued ↔ discriminant x.2 = 2 * discriminant x.1 := Iff.rfl

theorem rootPair_le_glued : rootPair ≤ glued := by
  intro x hx
  rw [rootPair_eq_kernel] at hx
  change pairDiscriminant x = 0 at hx
  change pairDiscriminant x ∈ glue
  rw [hx]
  exact glue.zero_mem

def glueProjection : glued →+ glue where
  toFun x := ⟨pairDiscriminant x.val, x.property⟩
  map_zero' := Subtype.ext (map_zero pairDiscriminant)
  map_add' x y := Subtype.ext (map_add pairDiscriminant x.val y.val)

theorem glueProjection_surjective : Function.Surjective glueProjection := by
  rintro ⟨z, hz⟩
  obtain ⟨x, hx⟩ := pairDiscriminant_surjective z
  have hg : x ∈ glued := by
    change pairDiscriminant x ∈ glue
    rwa [hx]
  exact ⟨⟨x, hg⟩, Subtype.ext hx⟩

theorem rootPair_in_glued_eq_kernel :
    rootPair.comap glued.subtype = glueProjection.ker := by
  ext x
  change (x.val ∈ rootPair) ↔ glueProjection x = 0
  rw [rootPair_eq_kernel]
  change pairDiscriminant x.val = 0 ↔ glueProjection x = 0
  exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

/-- The new cosets over the actual root pair are precisely the original glue. -/
def glueQuotientEquiv : glued ⧸ rootPair.comap glued.subtype ≃+ glue :=
  (QuotientAddGroup.quotientAddEquivOfEq rootPair_in_glued_eq_kernel).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective
      glueProjection glueProjection_surjective)

theorem glueQuotientEquiv_mk (x : glued) :
    glueQuotientEquiv (QuotientAddGroup.mk' (rootPair.comap glued.subtype) x) =
      glueProjection x := rfl

def glueCoordinateEquiv : glue ≃+ ZMod 5 where
  toFun x := x.val.1
  invFun z := ⟨(z, 2 * z), rfl⟩
  left_inv x := Subtype.ext (Prod.ext rfl x.property.symm)
  right_inv _ := rfl
  map_add' _ _ := rfl

theorem glue_quotient_card : Nat.card (glued ⧸ rootPair.comap glued.subtype) = 5 := by
  rw [Nat.card_congr (glueQuotientEquiv.trans glueCoordinateEquiv).toEquiv]
  simp [Nat.card_eq_fintype_card, ZMod.card]

/-- The other index-five quotient measures the failure of the glue equation. -/
def defect : WeightPair →+ ZMod 5 where
  toFun x := discriminant x.2 - 2 * discriminant x.1
  map_zero' := by simp
  map_add' x y := by
    change discriminant (x.2 + y.2) - 2 * discriminant (x.1 + y.1) =
      (discriminant x.2 - 2 * discriminant x.1) +
        (discriminant y.2 - 2 * discriminant y.1)
    rw [map_add, map_add, mul_add]
    abel

theorem glued_eq_defect_kernel : glued = defect.ker := by
  ext x
  change discriminant x.2 = 2 * discriminant x.1 ↔
    discriminant x.2 - 2 * discriminant x.1 = 0
  exact sub_eq_zero.symm

theorem defect_surjective : Function.Surjective defect := by
  intro z
  obtain ⟨x, hx⟩ := discriminant_surjective z
  refine ⟨(0, x), ?_⟩
  change discriminant x - 2 * discriminant 0 = z
  rw [map_zero, mul_zero, sub_zero, hx]

def ambientQuotientEquiv : WeightPair ⧸ glued ≃+ ZMod 5 :=
  (QuotientAddGroup.quotientAddEquivOfEq glued_eq_defect_kernel).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective defect defect_surjective)

theorem ambientQuotientEquiv_mk (x : WeightPair) :
    ambientQuotientEquiv (QuotientAddGroup.mk' glued x) = defect x := rfl

theorem ambient_quotient_card : Nat.card (WeightPair ⧸ glued) = 5 := by
  rw [Nat.card_congr ambientQuotientEquiv.toEquiv]
  simp [Nat.card_eq_fintype_card, ZMod.card]

end Feit.TypeA4PairGlueLatticeR20
