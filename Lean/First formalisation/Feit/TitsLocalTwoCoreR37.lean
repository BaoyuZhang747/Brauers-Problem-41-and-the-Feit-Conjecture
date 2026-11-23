import Feit.NormalPCoreR6
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Index

/-! The literal local 5:4 quotients in the Tits argument. Faithfulness kills
the normal 2-core of the quotient; the two specified kernel orders then force
the larger 2-core outside the index-two subgroup. -/
noncomputable section
namespace Feit.TitsLocalTwoCoreR37
open NormalPCoreR6

theorem faithful_five_semidirect_two_core
    {N K : Type*} [CommGroup N] [Group K] [Finite N]
    (phi : K →* MulAut N) (hphi : Function.Injective phi)
    (hcard : Nat.card N = 5) :
    pCore 2 (SemidirectProduct N K phi) = ⊥ := by
  let P := pCore 2 (SemidirectProduct N K phi)
  let J := (SemidirectProduct.inl : N →* SemidirectProduct N K phi).range
  letI : J.Normal := by
    dsimp [J]
    rw [SemidirectProduct.range_inl_eq_ker_rightHom]
    infer_instance
  have hN : IsPGroup 5 N := IsPGroup.of_card (n := 1) (by simpa using hcard)
  have hJ : IsPGroup 5 J := hN.of_surjective
    (SemidirectProduct.inl : N →* SemidirectProduct N K phi).rangeRestrict
    (MonoidHom.rangeRestrict_surjective _)
  have hd : Disjoint P J := (pCore_isPGroup 2 _).disjoint_of_coprime hJ (by decide)
  have hz : ⁅P, J⁆ = ⊥ := Subgroup.commutator_eq_bot_of_disjoint hd
  apply le_bot_iff.mp
  intro x hx
  have hright : x.right = 1 := by
    apply hphi
    rw [map_one]
    apply MulEquiv.ext
    intro n
    have hc : x * SemidirectProduct.inl n = SemidirectProduct.inl n * x := by
      have hc := Subgroup.commutator_mem_commutator hx (show SemidirectProduct.inl n ∈ J from ⟨n, rfl⟩)
      rw [hz] at hc
      exact commutatorElement_eq_one_iff_mul_comm.mp (Subgroup.mem_bot.mp hc)
    have hl := congrArg SemidirectProduct.left hc
    simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl,
      SemidirectProduct.right_inl, map_one, MulAut.one_apply] at hl
    change phi x.right n = n
    exact mul_left_cancel (hl.trans (mul_comm n x.left))
  have hxJ : x ∈ J := by
    refine ⟨x.left, ?_⟩
    apply SemidirectProduct.ext
    · rfl
    · exact hright.symm
  exact Subgroup.mem_bot.mpr (Subgroup.disjoint_def.mp hd hx hxJ)

private theorem supplement_of_two_core_gap
    {H : Type*} [Group H] [Finite H] (L Q : Subgroup H) [Q.Normal]
    (hindex : L.index = 2) (hQ : IsPGroup 2 Q)
    (hgap : Nat.card (pCore 2 L) < Nat.card Q) :
    ¬ Q ≤ L ∧ L ⊔ Q = ⊤ ∧
      Function.Surjective ((QuotientGroup.mk' Q).comp L.subtype) := by
  have hnot : ¬ Q ≤ L := by
    intro hle
    have hp : Q.subgroupOf L ≤ pCore 2 L :=
      normal_pSubgroup_le_pCore 2 _ (hQ.comap_subtype (K := L))
    have hc : Nat.card Q ≤ Nat.card (pCore 2 L) := by
      rw [← Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv]
      exact Nat.card_le_card_of_injective (Subgroup.inclusion hp)
        (Subgroup.inclusion_injective hp)
    exact (Nat.not_le_of_gt hgap) hc
  obtain ⟨q, hqQ, hqL⟩ : ∃ q : H, q ∈ Q ∧ q ∉ L := by
    by_contra hn
    apply hnot
    intro q hqQ
    by_contra hqL
    exact hn ⟨q, hqQ, hqL⟩
  have hcoset (h : H) (hh : h ∉ L) : h * q ∈ L :=
    (Subgroup.mul_mem_iff_of_index_two hindex).2 ⟨fun he => False.elim (hh he),
      fun he => False.elim (hqL he)⟩
  have hsup : L ⊔ Q = ⊤ := by
    apply top_unique
    intro h _
    by_cases hh : h ∈ L
    · exact (show L ≤ L ⊔ Q from le_sup_left) hh
    · have hm : h * q * q⁻¹ ∈ L ⊔ Q :=
        (L ⊔ Q).mul_mem ((show L ≤ L ⊔ Q from le_sup_left) (hcoset h hh))
          ((show Q ≤ L ⊔ Q from le_sup_right) (Q.inv_mem hqQ))
      simpa only [mul_inv_cancel_right] using hm
  refine ⟨hnot, hsup, ?_⟩
  intro y
  obtain ⟨h, rfl⟩ := QuotientGroup.mk'_surjective Q y
  by_cases hh : h ∈ L
  · exact ⟨⟨h, hh⟩, rfl⟩
  · refine ⟨⟨h * q, hcoset h hh⟩, ?_⟩
    change QuotientGroup.mk' Q (h * q) = QuotientGroup.mk' Q h
    have hqone : QuotientGroup.mk' Q q = 1 :=
      (QuotientGroup.eq_one_iff q).2 hqQ
    rw [map_mul, hqone, mul_one]

theorem actual_local_quotient_surjective
    {H N K : Type*} [Group H] [Finite H] [CommGroup N] [Group K] [Finite N]
    (L Q : Subgroup H) [Q.Normal] (hindex : L.index = 2)
    (hQ : IsPGroup 2 Q) (hQcard : Nat.card Q = 1024)
    (phi : K →* MulAut N) (hphi : Function.Injective phi) (hNcard : Nat.card N = 5)
    (f : L →* SemidirectProduct N K phi) (hf : Function.Surjective f)
    (hker : IsPGroup 2 f.ker) (hkercard : Nat.card f.ker = 512) :
    Nat.card (pCore 2 L) = 512 ∧ ¬ Q ≤ L ∧ L ⊔ Q = ⊤ ∧
      Function.Surjective ((QuotientGroup.mk' Q).comp L.subtype) := by
  have hp : pCore 2 L = f.ker :=
    pCore_eq_ker 2 f hf hker (faithful_five_semidirect_two_core phi hphi hNcard)
  have hc : Nat.card (pCore 2 L) = 512 := by rw [hp, hkercard]
  exact ⟨hc, supplement_of_two_core_gap L Q hindex hQ (by rw [hc, hQcard]; decide)⟩

end Feit.TitsLocalTwoCoreR37
