import Mathlib.GroupTheory.Transfer

/-! Transfer of a fusion-invariant line, including the exact nested-subgroup
inclusion and original line value. No transfer restriction is an assumption. -/
noncomputable section
open scoped Classical
namespace Feit.SubgroupLineTransferR21

theorem restriction {G A : Type*} [Group G] [Finite G] [CommGroup A]
    (H : Subgroup G) (chi : H →* A)
    (hf : ∀ g : G, ∀ x : H, ∀ hx : g⁻¹ * (x : G) * g ∈ H,
      chi ⟨g⁻¹ * (x : G) * g, hx⟩ = chi x) (x : H) :
    chi.transfer (x : G) = chi x ^ H.index := by
  letI : Fintype (Quotient (MulAction.orbitRel
      (Subgroup.zpowers (x : G)) (G ⧸ H))) := Fintype.ofFinite _
  rw [MonoidHom.transfer_eq_prod_quotient_orbitRel_zpowers_quot]
  calc
    _ = ∏ q : Quotient (MulAction.orbitRel (Subgroup.zpowers (x : G)) (G ⧸ H)),
        chi x ^ Function.minimalPeriod ((x : G) • ·) q.out := by
      apply Finset.prod_congr rfl
      intro q _
      rw [← map_pow]
      exact hf q.out.out (x ^ Function.minimalPeriod ((x : G) • ·) q.out) _
    _ = chi x ^ H.index := by
      rw [Finset.prod_pow_eq_pow_sum, ← Subgroup.index_eq_sum_minimalPeriod]

theorem inclusion_restriction {G A : Type*} [Group G] [Finite G] [CommGroup A]
    (H K : Subgroup G) (h : H ≤ K) (chi : H →* A)
    (hf : ∀ g : K, ∀ x : H, ∀ hx : (g : G)⁻¹ * (x : G) * (g : G) ∈ H,
      chi ⟨(g : G)⁻¹ * (x : G) * (g : G), hx⟩ = chi x) (x : H) :
    (chi.comp (Subgroup.subgroupOfEquivOfLe h).toMonoidHom).transfer
      (Subgroup.inclusion h x) = chi x ^ (H.subgroupOf K).index := by
  let L := H.subgroupOf K
  let chi' := chi.comp (Subgroup.subgroupOfEquivOfLe h).toMonoidHom
  have hf' : ∀ g : K, ∀ y : L, ∀ hy : g⁻¹ * (y : K) * g ∈ L,
      chi' ⟨g⁻¹ * (y : K) * g, hy⟩ = chi' y := by
    intro g y hy
    change chi ⟨(g : G)⁻¹ * (y.val : G) * (g : G), hy⟩ =
      chi ⟨y.val, y.property⟩
    exact hf g ⟨y.val, y.property⟩ hy
  let y : L := ⟨Subgroup.inclusion h x, x.property⟩
  have ht := restriction L chi' hf' y
  have hy : chi' y = chi x := by
    change chi ((Subgroup.subgroupOfEquivOfLe h) y) = chi x
    apply congrArg chi
    exact Subtype.ext rfl
  rw [hy] at ht
  simpa only [y, chi'] using ht

end Feit.SubgroupLineTransferR21
