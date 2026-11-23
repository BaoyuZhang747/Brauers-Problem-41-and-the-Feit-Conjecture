import Feit.CyclicQuotientActionExtension
import Feit.CoprimeMultiplicitySourceGeometryR2

/-! The actual quotient of <L,h>, where h normalizes L. The intersection,
quotient isomorphism and transported line are derived from the original
quotient order and h-power relation, without a centralization assumption. -/
noncomputable section
open scoped Pointwise
namespace Feit.NormalizerCyclicQuotientR14

variable {E : Type*} [Group E] (N L : Subgroup E) [N.Normal] (h : E)

def carrier : Subgroup E := L ⊔ Subgroup.zpowers h

theorem generator_mem : h ∈ carrier L h :=
  Subgroup.mem_sup_right (Subgroup.mem_zpowers h)

def generator : carrier L h := ⟨h, generator_mem L h⟩

theorem carrier_le_normalizer (hnorm : h ∈ Subgroup.normalizer (L : Set E)) :
    carrier L h ≤ Subgroup.normalizer (L : Set E) :=
  sup_le L.le_normalizer (Subgroup.zpowers_le.mpr hnorm)

theorem normal_in_carrier (hnorm : h ∈ Subgroup.normalizer (L : Set E)) :
    (L.subgroupOf (carrier L h)).Normal :=
  Subgroup.normal_subgroupOf_of_le_normalizer (carrier_le_normalizer L h hnorm)

theorem exists_zpow (hnorm : h ∈ Subgroup.normalizer (L : Set E))
    (x : carrier L h) : ∃ l : L, ∃ z : ℤ, (l : E) * h ^ z = x := by
  have hx := x.property
  change (x : E) ∈ (L ⊔ Subgroup.zpowers h : Subgroup E) at hx
  rw [← SetLike.mem_coe, Subgroup.coe_mul_of_right_le_normalizer_left L
    (Subgroup.zpowers h) (Subgroup.zpowers_le.mpr hnorm)] at hx
  obtain ⟨l, hl, t, ht, he⟩ := hx
  obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp ht
  exact ⟨⟨l, hl⟩, z, he⟩

theorem intersection (hLN : L ≤ N) (hnorm : h ∈ Subgroup.normalizer (L : Set E))
    (hpower : h ^ orderOf (QuotientGroup.mk' N h) ∈ L) :
    carrier L h ⊓ N = L := by
  apply le_antisymm
  · intro x hx
    obtain ⟨l, z, he⟩ := exists_zpow L h hnorm ⟨x, hx.1⟩
    change (l : E) * h ^ z = x at he
    have hq : QuotientGroup.mk' N h ^ z = 1 := by
      have heq := congrArg (QuotientGroup.mk' N) he
      have hl : QuotientGroup.mk' N (l : E) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr (hLN l.property)
      have hxN : QuotientGroup.mk' N x = 1 := (QuotientGroup.eq_one_iff _).mpr hx.2
      simpa only [map_mul, map_zpow, hl, one_mul, hxN] using heq
    obtain ⟨k, hk⟩ := orderOf_dvd_iff_zpow_eq_one.mpr hq
    have hz : h ^ z ∈ L := by
      rw [hk, zpow_mul, zpow_natCast]
      exact L.zpow_mem hpower k
    rw [← he]
    exact L.mul_mem l.property hz
  · exact le_inf le_sup_left hLN

theorem ambient_cover (hgen : Subgroup.zpowers (QuotientGroup.mk' N h) = ⊤) :
    N ⊔ carrier L h = ⊤ := by
  apply top_unique
  intro a _
  obtain ⟨x, rfl⟩ := CyclicQuotientActionExtension.toAmbient_surjective N h hgen a
  exact Subgroup.mul_mem_sup x.left.property
    (Subgroup.mem_sup_right (Subgroup.zpow_mem_zpowers h (Multiplicative.toAdd x.right)))

variable (hnorm : h ∈ Subgroup.normalizer (L : Set E))
include hnorm in
theorem lowerNormal : (L.subgroupOf (carrier L h)).Normal :=
  normal_in_carrier L h hnorm

include hnorm in
theorem subgroup_eq (hLN : L ≤ N)
    (hpower : h ^ orderOf (QuotientGroup.mk' N h) ∈ L) :
    L.subgroupOf (carrier L h) = N.subgroupOf (carrier L h) := by
  ext x
  constructor
  · exact fun hx => hLN hx
  · exact fun hx => (intersection N L h hLN hnorm hpower).le ⟨x.property, hx⟩

def eta (hLN : L ≤ N) (hpower : h ^ orderOf (QuotientGroup.mk' N h) ∈ L)
    (hgen : Subgroup.zpowers (QuotientGroup.mk' N h) = ⊤) :
    letI := lowerNormal L h hnorm
    carrier L h ⧸ L.subgroupOf (carrier L h) ≃* E ⧸ N := by
  letI := lowerNormal L h hnorm
  exact (QuotientGroup.quotientMulEquivOfEq (subgroup_eq N L h hnorm hLN hpower)).trans
    (CoprimeMultiplicitySourceGeometryR2.quotientEquiv N (carrier L h)
      (ambient_cover N L h hgen))

theorem eta_mk (hLN : L ≤ N) (hpower : h ^ orderOf (QuotientGroup.mk' N h) ∈ L)
    (hgen : Subgroup.zpowers (QuotientGroup.mk' N h) = ⊤) (x : carrier L h) :
    letI := lowerNormal L h hnorm
    eta N L h hnorm hLN hpower hgen (QuotientGroup.mk' (L.subgroupOf (carrier L h)) x) =
      QuotientGroup.mk' N (x : E) := by
  letI := lowerNormal L h hnorm
  rfl

theorem generator_order (hLN : L ≤ N)
    (hpower : h ^ orderOf (QuotientGroup.mk' N h) ∈ L)
    (hgen : Subgroup.zpowers (QuotientGroup.mk' N h) = ⊤) :
    letI := lowerNormal L h hnorm
    orderOf (QuotientGroup.mk' (L.subgroupOf (carrier L h)) (generator L h)) =
      orderOf (QuotientGroup.mk' N h) := by
  letI := lowerNormal L h hnorm
  exact ((eta N L h hnorm hLN hpower hgen).orderOf_eq
    (QuotientGroup.mk' (L.subgroupOf (carrier L h)) (generator L h))).symm

variable {Z : Type*} [Group Z]

def transportedLine (hLN : L ≤ N) (hpower : h ^ orderOf (QuotientGroup.mk' N h) ∈ L)
    (hgen : Subgroup.zpowers (QuotientGroup.mk' N h) = ⊤)
    (nu : letI := lowerNormal L h hnorm
      carrier L h ⧸ L.subgroupOf (carrier L h) →* Z) : E ⧸ N →* Z := by
  letI := lowerNormal L h hnorm
  exact nu.comp (eta N L h hnorm hLN hpower hgen).symm.toMonoidHom

theorem transportedLine_mk (hLN : L ≤ N)
    (hpower : h ^ orderOf (QuotientGroup.mk' N h) ∈ L)
    (hgen : Subgroup.zpowers (QuotientGroup.mk' N h) = ⊤)
    (nu : letI := lowerNormal L h hnorm
      carrier L h ⧸ L.subgroupOf (carrier L h) →* Z) (x : carrier L h) :
    letI := lowerNormal L h hnorm
    transportedLine N L h hnorm hLN hpower hgen nu (QuotientGroup.mk' N (x : E)) =
      nu (QuotientGroup.mk' (L.subgroupOf (carrier L h)) x) := by
  letI := lowerNormal L h hnorm
  change nu ((eta N L h hnorm hLN hpower hgen).symm (QuotientGroup.mk' N (x : E))) = _
  rw [← eta_mk N L h hnorm hLN hpower hgen x, MulEquiv.symm_apply_apply]

end Feit.NormalizerCyclicQuotientR14
