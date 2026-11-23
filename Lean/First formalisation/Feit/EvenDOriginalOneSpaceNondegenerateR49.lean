import Feit.EvenDOriginalGraphSymmetryR49

/-! The original rational one-space nondegeneracy needed for D6.
Average over the SAME finite odd-order parameter subgroup. Invertibility
of its order and the ambient polar form produce a nonzero pairing inside
its fixed space. No orthogonal block decomposition or nondegenerate
restriction is assumed. Identification of this cyclic action/fixed space
with the original rational parameter remains explicit. -/
noncomputable section
set_option Elab.async false
open scoped BigOperators
namespace Feit.EvenDOriginalOneSpaceNondegenerateR49

theorem original_fixed_one_space_nondegenerate
    {K V H : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Group H] [Fintype H]
    (B : V →ₗ[K] V →ₗ[K] K) (rho : H →* (V ≃ₗ[K] V))
    (horder : (Fintype.card H : K)≠0)
    (hpolar : ∀ h x y, B (rho h x) (rho h y)=B x y)
    (hambient : ∀ v : V, v≠0 → ∃ x : V, B x v≠0)
    (W : Submodule K V)
    (hW : ∀ v : V, v∈W ↔ ∀ h : H, rho h v=v) :
    ∀ v : W, v≠0 → ∃ x : W, B x v≠0 := by
  classical
  intro v hv
  have hv0 : (v : V)≠0 := by
    intro he
    apply hv
    exact Subtype.ext he
  obtain ⟨x,hx⟩ := hambient v hv0
  let y : V := ∑ h : H, rho h x
  have hy : y∈W := by
    apply (hW y).mpr
    intro g
    change rho g (∑ h : H, rho h x)=∑ h : H, rho h x
    calc
      rho g (∑ h : H, rho h x) = ∑ h : H, rho g (rho h x) := map_sum _ _ _
      _ = ∑ h : H, rho (g*h) x := by
        apply Finset.sum_congr rfl
        intro h _
        change (rho g * rho h) x=rho (g*h) x
        rw [map_mul]
      _ = ∑ h : H, rho h x := Equiv.sum_comp (Equiv.mulLeft g) (fun h => rho h x)
  have hpair : B y v=(Fintype.card H : K)*B x v := by
    have hf (h : H) : B (rho h x) v=B x v := by
      simpa only [(hW v).mp v.property h] using hpolar h x v
    simp only [y,map_sum,LinearMap.sum_apply,hf,Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul]
  refine ⟨⟨y,hy⟩,?_⟩
  change B y v≠0
  rw [hpair]
  exact mul_ne_zero horder hx

#check original_fixed_one_space_nondegenerate
end Feit.EvenDOriginalOneSpaceNondegenerateR49
