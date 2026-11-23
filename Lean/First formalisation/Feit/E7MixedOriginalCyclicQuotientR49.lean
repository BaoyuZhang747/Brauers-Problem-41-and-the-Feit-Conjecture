import Feit.E7MixedOriginalCarrierGeometryR49

/-! Expose the actual cyclic quotient presentation needed by the lower
construction, from the already derived original H intersect D = B and
literal monomial words. No quotient order or cyclicity is a cited input. -/
noncomputable section
namespace Feit.E7MixedOriginalCyclicQuotientR49
open CyclicNormCarrier

theorem quotient_generated
    {H : Type*} [Group H] (B : Subgroup H) [B.Normal]
    (c u d : B) (h : H)
    (hwords : ∀ x : H, ∃ r t v k : ℕ, x=(c.val^r*u.val^t*d.val^v)*h^k) :
    Subgroup.zpowers (QuotientGroup.mk' B h)=⊤ := by
  apply top_unique
  intro q _
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective B q
  obtain ⟨r,t,v,k,rfl⟩ := hwords x
  have hc : QuotientGroup.mk' B c.val=1 := (QuotientGroup.eq_one_iff _).mpr c.property
  have hu : QuotientGroup.mk' B u.val=1 := (QuotientGroup.eq_one_iff _).mpr u.property
  have hd : QuotientGroup.mk' B d.val=1 := (QuotientGroup.eq_one_iff _).mpr d.property
  simpa only [map_mul,map_pow,hc,hu,hd,one_pow,one_mul] using
    (Subgroup.zpowers (QuotientGroup.mk' B h)).pow_mem (Subgroup.mem_zpowers _) k

theorem original_quotient_order
    {A : Type*} [Group A] [Finite A]
    (D B : Subgroup A) [D.Normal] (h : A)
    [(B.subgroupOf (carrier B h)).Normal]
    (hBD : B≤D) (hinter : carrier B h⊓D=B) :
    orderOf (QuotientGroup.mk' (B.subgroupOf (carrier B h)) (generator B h))=
      period D h := by
  change orderOf (QuotientGroup.mk' (B.subgroupOf (carrier B h)) (generator B h))=
    orderOf (QuotientGroup.mk' D h)
  apply orderOf_eq_orderOf_iff.mpr
  intro k
  simp only [←map_pow]
  constructor
  · intro hk
    have hb : (generator B h)^k∈B.subgroupOf (carrier B h) :=
      (QuotientGroup.eq_one_iff _).mp hk
    exact (QuotientGroup.eq_one_iff _).mpr (hBD hb)
  · intro hk
    have hd : h^k∈D := (QuotientGroup.eq_one_iff _).mp hk
    have hb : h^k∈B := hinter.le
      ⟨(carrier B h).pow_mem (generator_mem B h) k,hd⟩
    exact (QuotientGroup.eq_one_iff _).mpr
      (show (generator B h)^k∈B.subgroupOf (carrier B h) from hb)

theorem original_power_element
    {A : Type*} [Group A] [Finite A]
    (D B : Subgroup A) [D.Normal] (h : A)
    [(B.subgroupOf (carrier B h)).Normal]
    (hBD : B≤D) (hinter : carrier B h⊓D=B)
    (c : B) (m j : ℕ) (hpower : h^period D h=c.val^(m*j)) :
    CyclicQuotientActionExtension.powerElement (B.subgroupOf (carrier B h)) (generator B h)=
      ((Subgroup.subgroupOfEquivOfLe (le_carrier B h)).symm c)^(m*j) := by
  apply Subtype.ext
  apply Subtype.ext
  change h^orderOf (QuotientGroup.mk' (B.subgroupOf (carrier B h)) (generator B h))=
    c.val^(m*j)
  rw [original_quotient_order D B h hBD hinter]
  exact hpower

#check quotient_generated
#check original_quotient_order
#check original_power_element
end Feit.E7MixedOriginalCyclicQuotientR49
