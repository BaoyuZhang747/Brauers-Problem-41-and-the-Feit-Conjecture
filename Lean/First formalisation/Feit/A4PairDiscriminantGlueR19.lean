import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

/-! The literal discriminant calculation for the manuscript's A4 ⊥ A4
gluing. This identifies the signed coordinate maps preserving <(1,2)>
inside (ZMod 5)^2. No identification with an E8 lattice or Weyl group is
assumed or asserted by this finite arithmetic calculation. -/
namespace Feit.A4PairDiscriminantGlueR19

abbrev Discriminant := ZMod 5 × ZMod 5

def glue : AddSubgroup Discriminant where
  carrier := {v | v.2 = 2 * v.1}
  zero_mem' := by simp
  add_mem' := by
    intro v u hv hu
    change v.2 + u.2 = 2 * (v.1 + u.1)
    rw [hv, hu, mul_add]
  neg_mem' := by
    intro v hv
    change -v.2 = 2 * -v.1
    rw [hv, mul_neg]

theorem glue_eq_zmultiples :
    glue = AddSubgroup.zmultiples ((1, 2) : Discriminant) := by
  apply le_antisymm
  · intro v hv
    change v.2 = 2 * v.1 at hv
    apply AddSubgroup.mem_zmultiples_iff.mpr
    refine ⟨(v.1.val : ℤ), ?_⟩
    apply Prod.ext
    · change (v.1.val : ℤ) • (1 : ZMod 5) = v.1
      simp only [zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_zmod_val, mul_one]
    · change (v.1.val : ℤ) • (2 : ZMod 5) = v.2
      simpa only [zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_zmod_val, mul_comm]
        using hv.symm
  · apply AddSubgroup.zmultiples_le.mpr
    change (2 : ZMod 5) = 2 * 1
    exact (mul_one _).symm

def quarterTurn : Equiv.Perm Discriminant where
  toFun v := (v.2, -v.1)
  invFun v := (-v.2, v.1)
  left_inv v := by simp
  right_inv v := by simp

theorem quarterTurn_generator :
    quarterTurn ((1, 2) : Discriminant) = (2 : ℕ) • ((1, 2) : Discriminant) := by
  decide

theorem quarterTurn_square_apply (v : Discriminant) :
    (quarterTurn ^ 2) v = -v := rfl

theorem quarterTurn_four : quarterTurn ^ 4 = 1 := by decide

theorem quarterTurn_order : orderOf quarterTurn = 4 := by
  apply (orderOf_eq_iff (by decide : 0 < 4)).mpr
  refine ⟨quarterTurn_four, ?_⟩
  have h : ∀ m : Fin 4, 0 < m.val → quarterTurn ^ m.val ≠ 1 := by decide
  intro m hm hpos
  exact h ⟨m, hm⟩ hpos

def signedMap (swap negFirst negSecond : Bool) (v : Discriminant) : Discriminant :=
  let x := if swap then v.2 else v.1
  let y := if swap then v.1 else v.2
  (if negFirst then -x else x, if negSecond then -y else y)

def SignedFactorPermutation (f : Equiv.Perm Discriminant) : Prop :=
  ∃ swap negFirst negSecond : Bool, ∀ v, f v = signedMap swap negFirst negSecond v

def PreservesGlue (f : Equiv.Perm Discriminant) : Prop :=
  ∀ v, v.2 = 2 * v.1 ↔ (f v).2 = 2 * (f v).1

theorem preservesGlue_iff (f : Equiv.Perm Discriminant) :
    PreservesGlue f ↔ ∀ v, v ∈ glue ↔ f v ∈ glue := Iff.rfl

private theorem finite_classification :
    ∀ swap negFirst negSecond : Bool,
      (∀ v : Discriminant, v.2 = 2 * v.1 ↔
        (signedMap swap negFirst negSecond v).2 =
          2 * (signedMap swap negFirst negSecond v).1) ↔
      ∃ m : Fin 4, ∀ v, signedMap swap negFirst negSecond v = (quarterTurn ^ m.val) v := by
  decide

private theorem finite_powers :
    ∀ m : Fin 4, SignedFactorPermutation (quarterTurn ^ m.val) ∧
      PreservesGlue (quarterTurn ^ m.val) := by
  unfold SignedFactorPermutation PreservesGlue
  decide

theorem signed_preserves_iff (f : Equiv.Perm Discriminant) :
    SignedFactorPermutation f ∧ PreservesGlue f ↔
      ∃ m : Fin 4, f = quarterTurn ^ m.val := by
  constructor
  · rintro ⟨⟨swap, negFirst, negSecond, hf⟩, hp⟩
    have hs : ∀ v : Discriminant, v.2 = 2 * v.1 ↔
        (signedMap swap negFirst negSecond v).2 =
          2 * (signedMap swap negFirst negSecond v).1 := by
      intro v
      simpa only [hf v] using hp v
    obtain ⟨m, hm⟩ := (finite_classification swap negFirst negSecond).mp hs
    exact ⟨m, Equiv.ext fun v => (hf v).trans (hm v)⟩
  · rintro ⟨m, rfl⟩
    exact finite_powers m

def glueSymmetries : Subgroup (Equiv.Perm Discriminant) :=
  Subgroup.zpowers quarterTurn

theorem mem_glueSymmetries_iff (f : Equiv.Perm Discriminant) :
    f ∈ glueSymmetries ↔ SignedFactorPermutation f ∧ PreservesGlue f := by
  rw [signed_preserves_iff]
  change f ∈ Subgroup.zpowers quarterTurn ↔ _
  rw [mem_zpowers_iff_mem_range_orderOf, quarterTurn_order, Finset.mem_image]
  constructor
  · rintro ⟨m, hm, he⟩
    exact ⟨⟨m, Finset.mem_range.mp hm⟩, he.symm⟩
  · rintro ⟨m, rfl⟩
    exact ⟨m.val, Finset.mem_range.mpr m.isLt, rfl⟩

theorem glueSymmetries_cyclic : IsCyclic glueSymmetries := by
  change IsCyclic (Subgroup.zpowers quarterTurn)
  infer_instance

theorem glueSymmetries_card : Nat.card glueSymmetries = 4 := by
  rw [glueSymmetries, Nat.card_zpowers, quarterTurn_order]

end Feit.A4PairDiscriminantGlueR19
