import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! Actual Sylow supplements used in the finite cover for central two-defect.
Surjectivity onto a p-group, and then onto an action group modulo the image
of a normal subgroup, are proved from Sylow maximality and quotient maps. -/

noncomputable section
namespace Feit.SylowSupplementR2

variable {G K : Type*} [Group G] [Group K] [Finite G]
  {p : ℕ} [Fact p.Prime]

/-- Every Sylow subgroup maps onto a p-group under a surjective homomorphism. -/
theorem map_eq_top (f : G →* K) (hf : Function.Surjective f)
    (hK : IsPGroup p K) (Q : Sylow p G) : (Q : Subgroup G).map f = ⊤ := by
  exact ((Q.mapSurjective hf).is_maximal' (hK.to_subgroup ⊤) le_top).symm

theorem restriction_surjective (f : G →* K) (hf : Function.Surjective f)
    (hK : IsPGroup p K) (Q : Sylow p G) :
    Function.Surjective (f.domRestrict (Q : Subgroup G)) := by
  intro k
  have hk : k ∈ (Q : Subgroup G).map f := by rw [map_eq_top f hf hK Q]; trivial
  obtain ⟨q, hq, hqk⟩ := hk
  exact ⟨⟨q, hq⟩, hqk⟩

omit [Finite G] [Fact p.Prime] in
/-- The quotient of the actual product `NQ` by `N` is a p-group. -/
theorem supplement_quotient_isPGroup (N : Subgroup G) [N.Normal] (Q : Sylow p G) :
    IsPGroup p ((N ⊔ (Q : Subgroup G) : Subgroup G) ⧸
      N.subgroupOf (N ⊔ (Q : Subgroup G))) := by
  rw [sup_comm N]
  exact (Q.isPGroup'.to_quotient (N.subgroupOf (Q : Subgroup G))).of_equiv
    (QuotientGroup.quotientInfEquivProdNormalQuotient (Q : Subgroup G) N)

/-- If the quotient by the normal subgroup's image is a p-group, the
actual supplement `NQ` still maps onto the whole target action group. -/
theorem supplement_action_surjective
    (f : G →* K) (hf : Function.Surjective f)
    (N : Subgroup G) (J : Subgroup K) [J.Normal]
    (himage : N.map f = J) (hquotient : IsPGroup p (K ⧸ J)) (Q : Sylow p G) :
    Function.Surjective (f.domRestrict (N ⊔ (Q : Subgroup G))) := by
  intro k
  let qmap : G →* K ⧸ J := (QuotientGroup.mk' J).comp f
  have hqmap : Function.Surjective qmap := (QuotientGroup.mk'_surjective J).comp hf
  obtain ⟨q, hq⟩ := restriction_surjective qmap hqmap hquotient Q (QuotientGroup.mk' J k)
  have hdiff : k * (f (q : G))⁻¹ ∈ J := by
    apply (QuotientGroup.eq_one_iff _).mp
    change QuotientGroup.mk' J (k * (f (q : G))⁻¹) = 1
    rw [map_mul, map_inv]
    change QuotientGroup.mk' J (f (q : G)) = QuotientGroup.mk' J k at hq
    rw [hq, mul_inv_cancel]
  rw [← himage] at hdiff
  obtain ⟨n, hn, hnk⟩ := hdiff
  refine ⟨⟨n * q.val, Subgroup.mul_mem_sup hn q.property⟩, ?_⟩
  change f (n * q.val) = k
  rw [map_mul, hnk, inv_mul_cancel_right]

end Feit.SylowSupplementR2
