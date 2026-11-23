import Feit.SimpleProductInner
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.GroupTheory.Index

/-! Original automorphism-group identifications for the Tits case.
Neither a split extension nor an outer involution is used. -/
noncomputable section
namespace Feit.TitsAutomorphismGeometryR37

theorem center_and_inner_centralizer
    (G : Type*) [Group G] [IsSimpleGroup G] (hnonabelian : ¬ IsMulCommutative G) :
    Subgroup.center G = ⊥ ∧ Function.Injective (MulAut.conj : G →* MulAut G) ∧
      Subgroup.centralizer (innerAutomorphisms G : Set (MulAut G)) = ⊥ := by
  have hcenter : Subgroup.center G = ⊥ := by
    rcases (inferInstance : (Subgroup.center G).Normal).eq_bot_or_eq_top with h | h
    · exact h
    · exact False.elim (hnonabelian (Subgroup.center_eq_top_iff.mp h))
  have hker : (MulAut.conj : G →* MulAut G).ker = ⊥ := by
    apply le_bot_iff.mp
    intro g hg
    have hcg : g ∈ Subgroup.center G := by
      apply Subgroup.mem_center_iff.mpr
      intro x
      have he := congrArg (fun f : MulAut G => f x) (show MulAut.conj g = 1 from hg)
      simp only [MulAut.conj_apply, MulAut.one_apply] at he
      exact (mul_inv_eq_iff_eq_mul.mp he).symm
    exact hcenter ▸ hcg
  have hinj : Function.Injective (MulAut.conj : G →* MulAut G) :=
    (MonoidHom.ker_eq_bot_iff (MulAut.conj : G →* MulAut G)).mp hker
  refine ⟨hcenter, hinj, le_bot_iff.mp ?_⟩
  intro a ha
  apply Subgroup.mem_bot.mpr
  apply MulEquiv.ext
  intro g
  change a g = g
  apply hinj
  have hc : MulAut.conj g * a = a * MulAut.conj g :=
    Subgroup.mem_centralizer_iff.mp ha _ ⟨g, rfl⟩
  calc
    MulAut.conj (a g) = a * MulAut.conj g * a⁻¹ := by
      ext x
      simp [MulAut.conj_apply, map_mul, map_inv]
    _ = MulAut.conj g := by rw [← hc, mul_inv_cancel_right]

theorem index_two_full_stabilizer
    {E : Type*} [Group E] (T U : Subgroup E) (hindex : T.index = 2)
    (hTU : T ≤ U) (a : E) (ha : a ∉ T) :
    (a ∈ U → U = ⊤) ∧ (a ∉ U → U = T) := by
  have hprod (g : E) (hg : g ∉ T) : g * a ∈ T :=
    (Subgroup.mul_mem_iff_of_index_two hindex).2
      ⟨fun he => False.elim (hg he), fun he => False.elim (ha he)⟩
  constructor
  · intro haU
    apply top_unique
    intro g _
    by_cases hg : g ∈ T
    · exact hTU hg
    · have hm := U.mul_mem (hTU (hprod g hg)) (U.inv_mem haU)
      simpa only [mul_inv_cancel_right] using hm
  · intro haU
    apply le_antisymm _ hTU
    intro g hg
    by_contra hgT
    have hm := U.mul_mem (U.inv_mem hg) (hTU (hprod g hgT))
    exact haU (by simpa only [inv_mul_cancel_left] using hm)

end Feit.TitsAutomorphismGeometryR37
