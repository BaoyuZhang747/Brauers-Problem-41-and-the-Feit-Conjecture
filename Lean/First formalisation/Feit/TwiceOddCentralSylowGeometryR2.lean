import Feit.SylowSupplementR2
import Mathlib.GroupTheory.Subgroup.Center

/-! The central odd factor and Sylow two-subgroup calculation in
`twice_odd_degree.tex30–39`. All intersections and quotients are actual
subgroups. The operator-group construction and its scalar cardinality
are separate inputs to this general group calculation. -/

namespace Feit.TwiceOddCentralSylowGeometryR2

variable {E : Type*} [Group E] [Finite E]
  (N D : Subgroup E) [N.Normal] (Q : Sylow 2 E)

omit [Finite E] in
/-- Centrality supplies the normality needed to form the product quotient. -/
theorem central_normal (hcentral : D ≤ Subgroup.center E) : D.Normal := by
  constructor
  intro d hd g
  have hc := Subgroup.mem_center_iff.mp (hcentral hd) g
  simpa only [hc, mul_inv_cancel_right] using hd

omit [Finite E] in
/-- The image of D in E/N has exactly the order of its actual kernel quotient. -/
theorem quotient_image_card :
    Nat.card (D.map (QuotientGroup.mk' N)) = Nat.card (D ⧸ N.subgroupOf D) := by
  have h := Subgroup.relIndex_ker D (QuotientGroup.mk' N)
  simpa only [QuotientGroup.ker_mk', Subgroup.relIndex, Subgroup.index] using h.symm

/-- Odd order and two-power order make the two actual quotient images disjoint. -/
theorem quotient_images_disjoint (hodd : Odd (Nat.card (D ⧸ N.subgroupOf D))) :
    Disjoint (D.map (QuotientGroup.mk' N))
      ((Q : Subgroup E).map (QuotientGroup.mk' N)) := by
  have hDodd : Odd (Nat.card (D.map (QuotientGroup.mk' N))) := by
    rwa [quotient_image_card N D]
  obtain ⟨k, hk⟩ := (Q.isPGroup'.map (QuotientGroup.mk' N)).exists_card_eq
  apply Subgroup.disjoint_of_coprime_natCard
  rw [hk]
  exact hDodd.coprime_two_right.pow_right k

/-- Consequently, the actual intersection D with Q lies in N. -/
theorem central_sylow_inf_le (hodd : Odd (Nat.card (D ⧸ N.subgroupOf D))) :
    D ⊓ (Q : Subgroup E) ≤ N := by
  intro x hx
  have heq : QuotientGroup.mk' N x = 1 := by
    apply Subgroup.disjoint_def.mp (quotient_images_disjoint N D Q hodd)
    · exact ⟨x, hx.1, rfl⟩
    · exact ⟨x, hx.2, rfl⟩
  exact (QuotientGroup.eq_one_iff x).mp heq

omit [Finite E] [N.Normal] in
/-- The central intersection is a two-group because it embeds in Z(N). -/
theorem central_inf_isTwoGroup (hcentral : D ≤ Subgroup.center E)
    (hcenter : IsPGroup 2 (Subgroup.center N)) : IsPGroup 2 (N ⊓ D : Subgroup E) := by
  apply (hcenter.map N.subtype).to_le
  intro x hx
  refine ⟨⟨x, hx.1⟩, ?_, rfl⟩
  apply Subgroup.mem_center_iff.mpr
  intro n
  apply Subtype.ext
  exact Subgroup.mem_center_iff.mp (hcentral hx.2) (n : E)

omit [Finite E] in
/-- The normal central intersection therefore lies in every Sylow two-subgroup. -/
theorem normal_central_inf_le_sylow (hcentral : D ≤ Subgroup.center E)
    (hcenter : IsPGroup 2 (Subgroup.center N)) : N ⊓ D ≤ (Q : Subgroup E) := by
  let : D.Normal := central_normal D hcentral
  exact (central_inf_isTwoGroup N D hcentral hcenter).le_sylow_of_normal Q

/-- Literal source intersection: N intersect DQ is precisely N intersect Q. -/
theorem normal_intersection_central_sylow (hcentral : D ≤ Subgroup.center E)
    (hcenter : IsPGroup 2 (Subgroup.center N))
    (hodd : Odd (Nat.card (D ⧸ N.subgroupOf D))) :
    N ⊓ (D ⊔ (Q : Subgroup E)) = N ⊓ (Q : Subgroup E) := by
  let : D.Normal := central_normal D hcentral
  apply le_antisymm
  · intro x hx
    obtain ⟨d, hd, q, hq, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hx.2
    have hdq : QuotientGroup.mk' N d = (QuotientGroup.mk' N q)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← map_mul]
      exact (QuotientGroup.eq_one_iff (d * q)).mpr hx.1
    have hd1 : QuotientGroup.mk' N d = 1 := by
      apply Subgroup.disjoint_def.mp (quotient_images_disjoint N D Q hodd)
      · exact ⟨d, hd, rfl⟩
      · rw [hdq]
        exact ((Q : Subgroup E).map (QuotientGroup.mk' N)).inv_mem ⟨q, hq, rfl⟩
    have hdN : d ∈ N := (QuotientGroup.eq_one_iff d).mp hd1
    exact ⟨hx.1, (Q : Subgroup E).mul_mem
      (normal_central_inf_le_sylow N D Q hcentral hcenter ⟨hdN, hd⟩) hq⟩
  · exact inf_le_inf_left N le_sup_right

/-- A Sylow two-subgroup maps onto the two-group quotient, giving E=NDQ. -/
theorem supplement [D.Normal] (hquotient : IsPGroup 2 (E ⧸ (N ⊔ D))) :
    N ⊔ (D ⊔ (Q : Subgroup E)) = ⊤ := by
  have hmap := SylowSupplementR2.map_eq_top (QuotientGroup.mk' (N ⊔ D))
    (QuotientGroup.mk'_surjective (N ⊔ D)) hquotient Q
  have hcomap := congrArg (Subgroup.comap (QuotientGroup.mk' (N ⊔ D))) hmap
  simpa only [Subgroup.comap_map_eq, QuotientGroup.ker_mk', Subgroup.comap_top,
    sup_comm, sup_left_comm, sup_assoc] using hcomap

end Feit.TwiceOddCentralSylowGeometryR2
