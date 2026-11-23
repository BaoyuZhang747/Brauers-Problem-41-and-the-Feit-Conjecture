import Feit.SkewLeviOriginalAction
import Feit.SkewLeviOriginalGeometry
import Feit.SkewLeviAmbientKernel
import Feit.VirtualDiagonalCentralizer

/-! The full-product M-inner action, the exact N×M restriction, and descent
through the diagonal of the entire original centralizer. -/

noncomputable section
namespace Feit.SkewLeviOriginalAction
open SkewFixedPoints SkewFixedPointAction SkewLeviFiberProduct

variable {A X : Type*} [Group A] [Group X]
variable (N : Subgroup A) [N.Normal] (B : Subgroup A)
  {H : Subgroup B} [H.Normal] {a : B} {r : ℕ}
variable (D : Data (X := X) H a r) (e : N ≃* fixedSubgroup D.F)
variable (hK : ∀ h : H, ∀ n : N,
    D.K h (e n).val = (e (conjugationAction N h.val.val n)).val)
  (ha : ∀ n : N, D.ψ (e n).val = (e (conjugationAction N a.val n)).val)
variable (hM : N.subgroupOf B ≤ H)
  (hinner : ∀ m : N.subgroupOf B,
    D.K ⟨m.val, hM m.property⟩ = MulAut.conj (e ⟨m.val.val, m.property⟩).val)

include hK ha hM hinner in
/-- The subgroup action is inner on every tuple, not only the skew fixed group. -/
theorem ambientAction_inner (m : N.subgroupOf B) :
    D.ambientAction m.val = MulAut.conj (D.fixedEmbedding (e ⟨m.val.val, m.property⟩)) := by
  rw [show D.ambientAction m.val = D.ambientK ⟨m.val, hM m.property⟩ from
    D.ambientAction_subgroup ⟨m.val, hM m.property⟩]
  apply MulEquiv.ext
  intro x
  funext i
  rw [D.ambientK_source_coordinate]
  let m' : N.subgroupOf B := conjugationAction (N.subgroupOf B) (a ^ i.val) m
  have hc : conjugationAction H (a ^ i.val) ⟨m.val, hM m.property⟩ =
      ⟨m'.val, hM m'.property⟩ := rfl
  rw [hc, hinner m']
  change (e ⟨m'.val.val, m'.property⟩).val * x i *
      ((e ⟨m'.val.val, m'.property⟩).val)⁻¹ = _
  have hm : (⟨m'.val.val, m'.property⟩ : N) =
      conjugationAction N (a.val ^ i.val) ⟨m.val.val, m.property⟩ := rfl
  rw [hm, conjugation_power N B D e hK ha]
  rfl

include hM hinner in
/-- The actual normal product acts by left multiplication and inverse right multiplication. -/
theorem action_normalPair (n : N) (m : N.subgroupOf B) (x : Fin (r + 1) → X) :
    action N B D e hK ha (normalPair N B (n, m)) x =
      D.fixedEmbedding (e n) * x * (D.fixedEmbedding (e ⟨m.val.val, m.property⟩))⁻¹ := by
  rw [normalPair_as_semidirect, action_of_semidirect,
    ambientAction_inner N B D e hK ha hM hinner m]
  change D.fixedEmbedding (e (n * (⟨m.val.val, m.property⟩ : N)⁻¹)) *
    (D.fixedEmbedding (e ⟨m.val.val, m.property⟩) * x *
      (D.fixedEmbedding (e ⟨m.val.val, m.property⟩))⁻¹) = _
  simp only [map_mul, map_inv, mul_assoc, inv_mul_cancel_left]

variable (hCH : centralizerInB N B ≤ H)
  (hKC : ∀ c : centralizerInB N B, D.K ⟨c.val, hCH c.property⟩ = 1)

include hCH hKC in
/-- The full original centralizer, intersected with B, is killed on all tuples. -/
theorem action_centralizerDiagonal (c : centralizerInB N B) (x : Fin (r + 1) → X) :
    action N B D e hK ha (centralizerDiagonal N B c) x = x := by
  rw [action_apply, centralizerDiagonal_inverse_left, map_one, map_one, one_mul]
  change D.ambientAction c.val x = x
  rw [D.ambientAction_normal_kernel (centralizerInB N B) hCH hKC c]
  rfl

variable (hCB : Subgroup.centralizer (N : Set A) ≤ B)

include hCH hKC in
theorem action_fullCentralizerDiagonal (c : Subgroup.centralizer (N : Set A))
    (x : Fin (r + 1) → X) :
    action N B D e hK ha (VirtualDiagonalCentralizer.diagonalInclusion N B hCB c) x = x := by
  exact action_centralizerDiagonal N B D e hK ha hCH hKC
    ⟨⟨c.val, hCB c.property⟩, c.property⟩ x

include hCH hKC in
theorem diagonal_le_action_kernel :
    VirtualDiagonalCentralizer.diagonal N B hCB ≤ (action N B D e hK ha).ker := by
  rintro g ⟨c, rfl⟩
  apply Equiv.ext
  intro x
  exact action_fullCentralizerDiagonal N B D e hK ha hCH hKC hCB c x

/-- The same actual permutation action descends through the full diagonal C. -/
def quotientAction : VirtualDiagonalCentralizer.Quotient N B hCB →*
    Equiv.Perm (Fin (r + 1) → X) :=
  QuotientGroup.lift (VirtualDiagonalCentralizer.diagonal N B hCB)
    (action N B D e hK ha) (diagonal_le_action_kernel N B D e hK ha hCH hKC hCB)

@[simp] theorem quotientAction_mk (g : SkewLeviFiberProduct.Fiber N B) :
    quotientAction N B D e hK ha hCH hKC hCB
      (VirtualDiagonalCentralizer.quotientMap N B hCB g) = action N B D e hK ha g := rfl

end Feit.SkewLeviOriginalAction
