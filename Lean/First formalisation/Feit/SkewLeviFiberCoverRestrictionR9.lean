import Feit.SkewLeviFiberEquiv
import Feit.OddDualityFiberGeometryR2

/-! Restricting the ambient group to the actual generated cover N join B
preserves the literal fibre product, its full normal pair and its entire
centralizer diagonal. No ambient character invariance is inferred here. -/
noncomputable section
namespace Feit.SkewLeviFiberCoverRestrictionR9
variable {A : Type} [Group A] (N B : Subgroup A) [N.Normal]

abbrev cover := N ⊔ B
abbrev normal := N.subgroupOf (cover N B)
abbrev lower := B.subgroupOf (cover N B)

theorem normal_sup_lower : normal N B ⊔ lower N B = ⊤ := by
  rw [normal,lower,←Subgroup.subgroupOf_sup le_sup_left le_sup_right,Subgroup.subgroupOf_self]

def normalEquiv : normal N B ≃* N := Subgroup.subgroupOfEquivOfLe le_sup_left

def lowerIntersectionEquiv : (normal N B).subgroupOf (lower N B) ≃* N.subgroupOf B where
  toFun m := ⟨⟨m.val.val.val,m.val.property⟩,m.property⟩
  invFun m := ⟨⟨⟨m.val.val,Subgroup.mem_sup_right m.val.property⟩,m.val.property⟩,m.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

theorem first_coordinate_mem (x : VirtualDiagonalCentralizer.Ambient N B) :
    x.val.1 ∈ cover N B := by
  obtain ⟨y,rfl⟩ := (SkewLeviFiberProduct.equivalence N B).surjective x
  exact (cover N B).mul_mem (Subgroup.mem_sup_left y.left.property) (Subgroup.mem_sup_right y.right.property)

def equivalence : VirtualDiagonalCentralizer.Ambient (normal N B) (lower N B) ≃*
    VirtualDiagonalCentralizer.Ambient N B where
  toFun x := ⟨(x.val.1.val,⟨x.val.2.val.val,x.val.2.property⟩),by
    apply QuotientGroup.eq_iff_div_mem.mpr
    have hx := (QuotientGroup.eq_iff_div_mem (N := normal N B)).mp x.property
    exact hx⟩
  invFun x := ⟨(⟨x.val.1,first_coordinate_mem N B x⟩,
    ⟨⟨x.val.2.val,Subgroup.mem_sup_right x.val.2.property⟩,x.val.2.property⟩),by
      apply QuotientGroup.eq_iff_div_mem.mpr
      have hx := (QuotientGroup.eq_iff_div_mem (N := N)).mp x.property
      exact hx⟩
  left_inv x := by
    apply Subtype.ext
    rfl
  right_inv x := by
    apply Subtype.ext
    rfl
  map_mul' x y := by
    apply Subtype.ext
    rfl

@[simp] theorem equivalence_fst
    (x : VirtualDiagonalCentralizer.Ambient (normal N B) (lower N B)) :
    (equivalence N B x).val.1=x.val.1.val := rfl

@[simp] theorem equivalence_snd
    (x : VirtualDiagonalCentralizer.Ambient (normal N B) (lower N B)) :
    (equivalence N B x).val.2.val=x.val.2.val.val := rfl

theorem normal_product (n : normal N B) (m : (normal N B).subgroupOf (lower N B)) :
    equivalence N B (VirtualDiagonalCentralizer.normalProductInclusion (normal N B) (lower N B) (n,m))=
      VirtualDiagonalCentralizer.normalProductInclusion N B (normalEquiv N B n,lowerIntersectionEquiv N B m) := by
  apply Subtype.ext
  rfl

def centralizerToOriginal : VirtualDiagonalCentralizer.centralizer (normal N B) →*
    VirtualDiagonalCentralizer.centralizer N where
  toFun c := ⟨c.val.val,by
    intro n hn
    exact congrArg Subtype.val (c.property (⟨n,Subgroup.mem_sup_left hn⟩ : cover N B) hn)⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem centralizer_le_lower (hC : VirtualDiagonalCentralizer.centralizer N ≤ B) :
    VirtualDiagonalCentralizer.centralizer (normal N B) ≤ lower N B := by
  intro c hc
  exact hC (centralizerToOriginal N B ⟨c,hc⟩).property

theorem diagonal (hC : VirtualDiagonalCentralizer.centralizer N ≤ B)
    (c : VirtualDiagonalCentralizer.centralizer (normal N B)) :
    equivalence N B
      (VirtualDiagonalCentralizer.diagonalInclusion (normal N B) (lower N B)
        (centralizer_le_lower N B hC) c)=
      VirtualDiagonalCentralizer.diagonalInclusion N B hC (centralizerToOriginal N B c) := by
  apply Subtype.ext
  rfl

end Feit.SkewLeviFiberCoverRestrictionR9
