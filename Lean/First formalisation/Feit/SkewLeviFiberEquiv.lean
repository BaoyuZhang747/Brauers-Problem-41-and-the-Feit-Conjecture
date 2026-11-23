import Feit.VirtualFiberProduct
import Mathlib.GroupTheory.SemidirectProduct

/-! The literal isomorphism (n,b) ↦ (nb,b) from the source semidirect group
onto the fibre product. This works for every subgroup B of the ambient group. -/

noncomputable section
namespace Feit.SkewLeviFiberProduct

variable {A : Type*} [Group A] (N : Subgroup A) [N.Normal] (B : Subgroup A)

def action : B →* MulAut N := (conjugationAction N).comp B.subtype

abbrev Fiber := VirtualFiberProduct.Ambient (QuotientGroup.mk' N)
  ((QuotientGroup.mk' N).comp B.subtype)

/-- The precise group isomorphism used before defining the geometric action. -/
def equivalence : (N ⋊[action N B] B) ≃* Fiber N B where
  toFun g := ⟨(g.left.val * g.right.val, g.right), by
    change QuotientGroup.mk' N (g.left.val * g.right.val) = QuotientGroup.mk' N g.right.val
    have hn : QuotientGroup.mk' N g.left.val = 1 := (QuotientGroup.eq_one_iff _).mpr g.left.property
    rw [map_mul, hn, one_mul]⟩
  invFun x :=
    { left := ⟨x.val.1 * x.val.2.val⁻¹, by
        apply (QuotientGroup.eq_one_iff _).mp
        change QuotientGroup.mk' N (x.val.1 * x.val.2.val⁻¹) = 1
        rw [map_mul, map_inv]
        have hx : QuotientGroup.mk' N x.val.1 = QuotientGroup.mk' N x.val.2.val := x.property
        rw [hx, mul_inv_cancel]⟩
      right := x.val.2 }
  left_inv g := by
    apply SemidirectProduct.ext
    · apply Subtype.ext
      exact mul_inv_cancel_right _ _
    · rfl
  right_inv x := by
    apply Subtype.ext
    apply Prod.ext
    · exact inv_mul_cancel_right _ _
    · rfl
  map_mul' g h := by
    apply Subtype.ext
    apply Prod.ext
    · change (g.left.val * (g.right.val * h.left.val * g.right.val⁻¹)) *
        (g.right.val * h.right.val) = (g.left.val * g.right.val) * (h.left.val * h.right.val)
      simp only [mul_assoc, inv_mul_cancel_left]
    · rfl

@[simp] theorem equivalence_fst (g : N ⋊[action N B] B) :
    (equivalence N B g).val.1 = g.left.val * g.right.val := rfl

@[simp] theorem equivalence_snd (g : N ⋊[action N B] B) :
    (equivalence N B g).val.2 = g.right := rfl

@[simp] theorem equivalence_symm_left (x : Fiber N B) :
    ((equivalence N B).symm x).left.val = x.val.1 * x.val.2.val⁻¹ := rfl

@[simp] theorem equivalence_symm_right (x : Fiber N B) :
    ((equivalence N B).symm x).right = x.val.2 := rfl

/-- The source pair (n,m) corresponds to (nm^-1,m), retaining its inverse. -/
theorem normal_pair (n : N) (m : N.subgroupOf B) :
    equivalence N B
      ⟨n * (⟨m.val.val, m.property⟩ : N)⁻¹, m.val⟩ =
      ⟨(n.val, m.val), by
        change QuotientGroup.mk' N n.val = QuotientGroup.mk' N m.val.val
        have hn : QuotientGroup.mk' N n.val = 1 := (QuotientGroup.eq_one_iff _).mpr n.property
        have hm : QuotientGroup.mk' N m.val.val = 1 := (QuotientGroup.eq_one_iff _).mpr m.property
        rw [hn, hm]⟩ := by
  apply Subtype.ext
  apply Prod.ext
  · exact inv_mul_cancel_right _ _
  · rfl

end Feit.SkewLeviFiberProduct
