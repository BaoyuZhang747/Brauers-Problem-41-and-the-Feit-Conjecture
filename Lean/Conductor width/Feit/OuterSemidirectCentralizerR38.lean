import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.Subgroup.Centralizer

/-! The centralizer calculation needed for the original odd-characteristic E7
field-automorphism ambient. The exact structural input says that no nonidentity
element of the given acting group induces an inner automorphism. -/
namespace Feit.OuterSemidirectCentralizerR38

variable {N Q : Type*} [Group N] [Group Q]

/-- The centralizer of the specified normal factor is its embedded centre. -/
theorem centralizer_normal
    (phi : Q →* MulAut N)
    (houter : ∀ q, phi q ∈ (MulAut.conj : N →* MulAut N).range → q = 1) :
    Subgroup.centralizer
        ((SemidirectProduct.inl : N →* N ⋊[phi] Q).range : Set (N ⋊[phi] Q)) =
      (Subgroup.center N).map (SemidirectProduct.inl : N →* N ⋊[phi] Q) := by
  classical
  apply le_antisymm
  · intro c hc
    have hcomm (x : N) : x * c.left = c.left * phi c.right x := by
      have h := congrArg SemidirectProduct.left
        ((Subgroup.mem_centralizer_iff.mp hc) (SemidirectProduct.inl x) ⟨x, rfl⟩)
      simpa only [SemidirectProduct.mul_left, SemidirectProduct.left_inl,
        SemidirectProduct.right_inl, map_one, MulAut.one_apply] using h
    have hinner : phi c.right = MulAut.conj c.left⁻¹ := by
      apply MulEquiv.ext
      intro x
      rw [MulAut.conj_apply, inv_inv]
      calc
        phi c.right x = c.left⁻¹ * (c.left * phi c.right x) :=
          (inv_mul_cancel_left c.left (phi c.right x)).symm
        _ = c.left⁻¹ * (x * c.left) :=
          congrArg (fun y => c.left⁻¹ * y) (hcomm x).symm
        _ = c.left⁻¹ * x * c.left := (mul_assoc _ _ _).symm
    have hr : c.right = 1 := houter c.right ⟨c.left⁻¹, hinner.symm⟩
    have hl : c.left ∈ Subgroup.center N := by
      apply Subgroup.mem_center_iff.mpr
      intro x
      simpa only [hr, map_one, MulAut.one_apply] using hcomm x
    exact ⟨c.left, hl, SemidirectProduct.ext rfl hr.symm⟩
  · rintro _ ⟨z, hz, rfl⟩
    apply Subgroup.mem_centralizer_iff.mpr
    rintro _ ⟨x, rfl⟩
    rw [← map_mul, ← map_mul]
    exact congrArg (SemidirectProduct.inl : N →* N ⋊[phi] Q)
      (Subgroup.mem_center_iff.mp hz x)

end Feit.OuterSemidirectCentralizerR38
