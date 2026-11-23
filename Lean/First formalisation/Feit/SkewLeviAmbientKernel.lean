import Feit.SkewLeviSemidirectAction

/-! A normal subgroup killed by the given zero-field action is killed by the
constructed full-product action. This applies to the entire source centralizer. -/

noncomputable section
namespace Feit.SkewFixedPointAction.Data
open SkewFixedPoints

variable {B X : Type*} [Group B] [Group X]
variable {H : Subgroup B} [H.Normal] {a : B} {r : ℕ}
variable (D : Data (X := X) H a r)
variable (C : Subgroup B) [C.Normal] (hCH : C ≤ H)
  (hK : ∀ c : C, D.K ⟨c.val, hCH c.property⟩ = 1)

include hCH hK in
/-- Normality keeps every actual conjugated coordinate in the same kernel subgroup. -/
theorem ambientAction_normal_kernel (c : C) : D.ambientAction c.val = 1 := by
  have hc : D.ambientAction c.val = D.ambientK ⟨c.val, hCH c.property⟩ :=
    D.ambientAction_subgroup ⟨c.val, hCH c.property⟩
  rw [hc]
  ext x i
  rw [D.ambientK_source_coordinate]
  let d : H := conjugationAction H (a ^ i.val) ⟨c.val, hCH c.property⟩
  have hd : d.val ∈ C := by
    exact (inferInstance : C.Normal).conj_mem c.val c.property (a ^ i.val)
  have hk : D.K d = 1 := by
    have he : (⟨d.val, hCH hd⟩ : H) = d := rfl
    simpa only [he] using hK ⟨d.val, hd⟩
  change D.K d (x i) = x i
  rw [hk]
  rfl

include hCH hK in
/-- In the fibre product the diagonal (c,c) corresponds to this element (1,c). -/
theorem semidirectAction_normal_kernel (c : C) (x : Fin (r + 1) → X) :
    D.semidirectAction (⟨1, c.val⟩ : D.Semidirect) x = x := by
  rw [D.semidirectAction_apply]
  change D.fixedEmbedding 1 * D.ambientAction c.val x = x
  rw [map_one, D.ambientAction_normal_kernel C hCH hK c, one_mul]
  rfl

end Feit.SkewFixedPointAction.Data
