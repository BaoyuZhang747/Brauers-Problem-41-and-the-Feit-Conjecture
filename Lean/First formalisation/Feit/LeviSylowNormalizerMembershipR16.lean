import Feit.CarterLeviSylowR16

/-! Sylow adjustment and removal of the radical component. These are genuine
group arguments; the original root geometry supplies their intermediate data. -/
noncomputable section
open scoped Pointwise
namespace Feit.LeviSylowNormalizerMembershipR16
open Feit.CarterSplitRootCarrierR14

variable {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]

theorem sylow_adjustment (L : Subgroup G) (P : Sylow p L) (n : G)
    (hn : n ∈ Subgroup.normalizer (L : Set G)) :
    ∃ l : L, (l : G) * n ∈
      Subgroup.normalizer ((P : Subgroup L).map L.subtype : Set G) := by
  let e : MulAut L := L.normalizerMonoidHom ⟨n, hn⟩
  obtain ⟨l, hl⟩ := MulAction.exists_smul_eq L (e • P) P
  refine ⟨l, Subgroup.mem_normalizer_iff_map_conj_eq.mpr ?_⟩
  have hlocal : ((P : Subgroup L).map e.toMonoidHom).map
      (MulAut.conj l).toMonoidHom = (P : Subgroup L) :=
    congrArg Sylow.toSubgroup hl
  have hmap : ((P : Subgroup L).map L.subtype).map
      (MulAut.conj ((l : G) * n)) =
      (((P : Subgroup L).map e.toMonoidHom).map
        (MulAut.conj l).toMonoidHom).map L.subtype := by
    rw [Subgroup.map_map, Subgroup.map_map, Subgroup.map_map]
    congr 1
    ext x
    change ((l : G) * n) * (x : G) * ((l : G) * n)⁻¹ =
      (l : G) * (n * (x : G) * n⁻¹) * (l : G)⁻¹
    group
  rw [hmap, hlocal]

theorem mem_sup_of_normalizes (L R U B : Subgroup G)
    (P : Sylow p L)
    (hU : (P : Subgroup L).map L.subtype ⊔ R = U)
    (hLR : L ≤ Subgroup.normalizer (R : Set G))
    (hB : B ≤ L ⊔ R) (hNU : Subgroup.normalizer (U : Set G) = B)
    (n : G) (hnL : n ∈ Subgroup.normalizer (L : Set G))
    (hnR : n ∈ Subgroup.normalizer (R : Set G)) : n ∈ L ⊔ R := by
  obtain ⟨l, hl⟩ := sylow_adjustment L P n hnL
  have hR : (l : G) * n ∈ Subgroup.normalizer (R : Set G) :=
    (Subgroup.normalizer (R : Set G)).mul_mem (hLR l.property) hnR
  have hnorm : (l : G) * n ∈ Subgroup.normalizer (U : Set G) := by
    apply Subgroup.mem_normalizer_iff_map_conj_eq.mpr
    rw [← hU, Subgroup.map_sup,
      Subgroup.mem_normalizer_iff_map_conj_eq.mp hl,
      Subgroup.mem_normalizer_iff_map_conj_eq.mp hR]
  have hm : (l : G) * n ∈ L ⊔ R := hB (by simpa only [hNU] using hnorm)
  have hi : (l : G)⁻¹ ∈ L ⊔ R :=
    (L ⊔ R).inv_mem ((show L ≤ L ⊔ R from le_sup_left) l.property)
  simpa only [inv_mul_cancel_left] using (L ⊔ R).mul_mem hi hm

theorem radical_centralizes (L R : Subgroup G) (h : LeviSplit L R)
    (r : G) (hr : r ∈ R) (hnL : r ∈ Subgroup.normalizer (L : Set G)) :
    ∀ l ∈ L, r * l * r⁻¹ = l := by
  have hLR : L ≤ Subgroup.normalizer (R : Set G) :=
    le_sup_left.trans ((Subgroup.normal_subgroupOf_iff_le_normalizer
      (show R ≤ L ⊔ R from le_sup_right)).mp h.normal)
  intro l hl
  have hcommL : r * l * r⁻¹ * l⁻¹ ∈ L :=
    L.mul_mem ((Subgroup.mem_normalizer_iff.mp hnL l).mp hl) (L.inv_mem hl)
  have hcommR : r * l * r⁻¹ * l⁻¹ ∈ R := by
    have hh := (Subgroup.mem_normalizer_iff.mp (hLR hl) r⁻¹).mp (R.inv_mem hr)
    simpa only [mul_assoc] using R.mul_mem hr hh
  have he : r * l * r⁻¹ * l⁻¹ = 1 :=
    Subgroup.mem_bot.mp (h.disjoint ▸ (show r * l * r⁻¹ * l⁻¹ ∈ L ⊓ R from
      ⟨hcommL, hcommR⟩))
  exact mul_inv_eq_one.mp he

theorem mem_left_of_opposite_sylow (L R W S U : Subgroup G)
    (h : LeviSplit L R) (hpR : IsPGroup p R)
    (Q : Sylow p G) (hQ : W ⊔ S = (Q : Subgroup G))
    (hWL : W ≤ L) (hLS : L ≤ Subgroup.normalizer (S : Set G))
    (hRU : R ≤ U) (hdis : U ⊓ (Q : Subgroup G) = ⊥)
    (n : G) (hn : n ∈ L ⊔ R)
    (hnL : n ∈ Subgroup.normalizer (L : Set G))
    (hnS : n ∈ Subgroup.normalizer (S : Set G)) : n ∈ L := by
  obtain ⟨l, r, he⟩ := h.product ⟨n, hn⟩
  change n = (l : G) * (r : G) at he
  have hrL : (r : G) ∈ Subgroup.normalizer (L : Set G) := by
    have hh := (Subgroup.normalizer (L : Set G)).mul_mem
      ((Subgroup.normalizer (L : Set G)).inv_mem (Subgroup.le_normalizer l.property)) hnL
    simpa only [he, inv_mul_cancel_left] using hh
  have hrS : (r : G) ∈ Subgroup.normalizer (S : Set G) := by
    have hh := (Subgroup.normalizer (S : Set G)).mul_mem
      ((Subgroup.normalizer (S : Set G)).inv_mem (hLS l.property)) hnS
    simpa only [he, inv_mul_cancel_left] using hh
  have hc := radical_centralizes L R h (r : G) r.property hrL
  have hW : W.map (MulAut.conj (r : G)) = W := by
    apply le_antisymm
    · rintro x ⟨y, hy, rfl⟩
      change (r : G) * y * (r : G)⁻¹ ∈ W
      rw [hc y (hWL hy)]
      exact hy
    · intro x hx
      exact ⟨x, hx, hc x (hWL hx)⟩
  have hrQ : (r : G) ∈ Subgroup.normalizer (Q : Set G) := by
    apply Subgroup.mem_normalizer_iff_map_conj_eq.mpr
    rw [← hQ, Subgroup.map_sup, hW,
      Subgroup.mem_normalizer_iff_map_conj_eq.mp hrS]
  have hm : (r : G) ∈ R ⊓ (Q : Subgroup G) := by
    rw [← hpR.inf_normalizer_sylow Q]
    exact ⟨r.property, hrQ⟩
  have hrone : (r : G) = 1 :=
    Subgroup.mem_bot.mp (hdis ▸ (show (r : G) ∈ U ⊓ (Q : Subgroup G) from
      ⟨hRU r.property, hm.2⟩))
  rw [he, hrone, mul_one]
  exact l.property

end Feit.LeviSylowNormalizerMembershipR16
