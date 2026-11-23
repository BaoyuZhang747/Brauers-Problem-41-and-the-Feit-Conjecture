import Feit.OddDualityFiberGeometryR2

/-! The literal fibre product acts on the original normal subgroup by
(a,h) t = a t h^{-1}. Its full centralizer diagonal is in the actual
permutation kernel. -/

noncomputable section
namespace Feit.FiberBiregularActionR2
open OddDualityFiberGeometryR2

variable {A : Type} [Group A] (N H : Subgroup A) [N.Normal]

def move (g : Ambient N H) (t : N) : N :=
  ⟨g.val.1 * t.val * g.val.2.val⁻¹, by
    apply (QuotientGroup.eq_one_iff _).mp
    change QuotientGroup.mk' N (g.val.1 * t.val * g.val.2.val⁻¹) = 1
    have ht : QuotientGroup.mk' N t.val = 1 := (QuotientGroup.eq_one_iff t.val).mpr t.property
    have hg : QuotientGroup.mk' N g.val.1 = QuotientGroup.mk' N g.val.2.val := g.property
    rw [map_mul, map_mul, map_inv, ht, mul_one, hg, mul_inv_cancel]⟩

@[simp] theorem move_coe (g : Ambient N H) (t : N) :
    (move N H g t).val = g.val.1 * t.val * g.val.2.val⁻¹ := rfl

def action : Ambient N H →* Equiv.Perm N where
  toFun g := {
    toFun := move N H g
    invFun := move N H g⁻¹
    left_inv t := by
      apply Subtype.ext
      change g.val.1⁻¹ * (g.val.1 * t.val * g.val.2.val⁻¹) * (g.val.2.val⁻¹)⁻¹ = t.val
      simp [mul_assoc]
    right_inv t := by
      apply Subtype.ext
      change g.val.1 * (g.val.1⁻¹ * t.val * (g.val.2.val⁻¹)⁻¹) * g.val.2.val⁻¹ = t.val
      simp [mul_assoc] }
  map_one' := by
    apply Equiv.ext
    intro t
    apply Subtype.ext
    change (1 : A) * t.val * 1⁻¹ = t.val
    simp
  map_mul' g h := by
    apply Equiv.ext
    intro t
    apply Subtype.ext
    change (g.val.1 * h.val.1) * t.val * (g.val.2.val * h.val.2.val)⁻¹ =
      g.val.1 * (h.val.1 * t.val * h.val.2.val⁻¹) * g.val.2.val⁻¹
    simp only [mul_inv_rev, mul_assoc]

@[simp] theorem action_apply_coe (g : Ambient N H) (t : N) :
    (action N H g t).val = g.val.1 * t.val * g.val.2.val⁻¹ := rfl

theorem action_normal_fixed (n : N) (m : (N ⊓ H : Subgroup A)) (t : N) :
    action N H (normalInclusion N H (n, m)) t = t ↔
      n = t * ⟨m.val, m.property.1⟩ * t⁻¹ := by
  change n * t * (⟨m.val, m.property.1⟩ : N)⁻¹ = t ↔ _
  constructor
  · intro he
    calc
      n = (n * t * (⟨m.val, m.property.1⟩ : N)⁻¹) * ⟨m.val, m.property.1⟩ * t⁻¹ := by
        simp [mul_assoc]
      _ = _ := by rw [he]
  · intro he
    rw [he]
    simp [mul_assoc]

theorem action_diagonal (hC : Subgroup.centralizer (N : Set A) ≤ H)
    (c : Subgroup.centralizer (N : Set A)) :
    action N H (VirtualDiagonalCentralizer.diagonalInclusion N H hC c) = 1 := by
  apply Equiv.ext
  intro t
  apply Subtype.ext
  change c.val * t.val * c.val⁻¹ = t.val
  rw [← c.property t.val t.property, mul_inv_cancel_right]

end Feit.FiberBiregularActionR2
