import Feit.FinitePairedIntersectionR7
import Feit.TwoStepFieldKernelR7

/-! A genuine quotient of the corrected finite action groups. Algebraic
normalization and full power membership pass through the proved rational
intersection; the actual field projection detects the exact kernel. -/
noncomputable section
namespace Feit.FinitePairedFieldQuotientR7
open EmbeddedAutomorphismPairsR7 FinitePairedExtensionR7 FinitePairedWordGroupsR7
open FinitePairedIntersectionR7
variable {G H Q : Type*} [Group G] [Group H] [Group Q] (j : H→*G)

theorem middle_eq (M : Subgroup G) (t : pairs j) (z : H) :
    TwoStepWordExtensionR7.middle (inner j M) (MulAut.conj z*finiteAction j t) 1=B00 j M t z := by
  rw [TwoStepWordExtensionR7.middle,←Set.singleton_union,Subgroup.closure_union]
  simp only [←Subgroup.zpowers_eq_closure,Subgroup.zpowers_one_eq_bot,sup_bot_eq]
  rfl

theorem upper_eq (M : Subgroup G) (a t : pairs j) (y z : H) :
    TwoStepWordExtensionR7.upper (inner j M) (MulAut.conj z*finiteAction j t) 1
      (MulAut.conj y*finiteAction j a)=B0 j M a t y z := by
  rw [TwoStepWordExtensionR7.upper,middle_eq]
  rfl

theorem field_normalizes (hj : Function.Injective j) (M : Subgroup G)
    (a t r : pairs j) (y z : H) (hr0 : finiteAction j r=1)
    (ht : ∀x,(MulAut.conj (j z)*algebraic j t) x∈M ↔ x∈M)
    (hr : ∀x,algebraic j r x∈M ↔ x∈M)
    (hA : (⟨j y,a⟩ : Extension j)∈Subgroup.normalizer ((PairedSourceExtensionR7.B00 j M t r (j z)) : Set _)) :
    MulAut.conj y*finiteAction j a∈Subgroup.normalizer ((B00 j M t z) : Set _) := by
  have hn := FinitePairedIntersectionR7.field_normalizes_middle j hj M a t r y z ht hr hA
  have hh := (rawMiddle j M t r z).le_normalizer_map (action j)
    ⟨(⟨y,a⟩ : FiniteExtension j),hn,rfl⟩
  change MulAut.conj y*finiteAction j a∈Subgroup.normalizer (((rawMiddle j M t r z).map (action j)) : Set _) at hh
  rw [rawMiddle,action_middle j M t r z hr0] at hh
  exact hh

theorem power_mem (hj : Function.Injective j) (M : Subgroup G)
    (a t r : pairs j) (y z : H) (hr0 : finiteAction j r=1)
    (ht : ∀x,(MulAut.conj (j z)*algebraic j t) x∈M ↔ x∈M)
    (hr : ∀x,algebraic j r x∈M ↔ x∈M) (k : ℕ)
    (hp : (⟨j y,a⟩ : Extension j)^k∈PairedSourceExtensionR7.B00 j M t r (j z)) :
    (MulAut.conj y*finiteAction j a)^k∈B00 j M t z := by
  have hn := FinitePairedIntersectionR7.power_mem j hj M a t r y z ht hr k hp
  have hh : action j ((⟨y,a⟩ : FiniteExtension j)^k)∈(rawMiddle j M t r z).map (action j) :=
    ⟨_,hn,rfl⟩
  rw [map_pow,action_element,rawMiddle,action_middle j M t r z hr0] at hh
  exact hh

theorem middle_le_kernel (pi : MulAut H→*Q) (hinner : ∀v : H,pi (MulAut.conj v)=1)
    (M : Subgroup G) (t : pairs j) (z : H) (ht : pi (finiteAction j t)=1) :
    B00 j M t z≤pi.ker := by
  refine sup_le ?_ (Subgroup.zpowers_le.mpr ?_)
  · rintro x ⟨v,hv,rfl⟩
    exact hinner v
  · change pi (MulAut.conj z*finiteAction j t)=1
    rw [map_mul,hinner,ht,one_mul]

theorem actual_kernel (M : Subgroup G) (a t : pairs j) (y z : H) (pi : MulAut H→*Q)
    (hA : MulAut.conj y*finiteAction j a∈Subgroup.normalizer ((B00 j M t z) : Set _))
    (hzero : B00 j M t z≤pi.ker) (k : ℕ)
    (horder : orderOf (pi (MulAut.conj y*finiteAction j a))=k)
    (hp : (MulAut.conj y*finiteAction j a)^k∈B00 j M t z) :
    (pi.comp (B0 j M a t y z).subtype).ker=(B00 j M t z).subgroupOf (B0 j M a t y z) := by
  ext x
  constructor
  · intro hx
    have hxU := x.property
    change x.val∈(B00 j M t z⊔Subgroup.zpowers (MulAut.conj y*finiteAction j a)) at hxU
    rw [←SetLike.mem_coe,Subgroup.coe_mul_of_right_le_normalizer_left _ _
      (Subgroup.zpowers_le.mpr hA)] at hxU
    obtain ⟨m,hm,u,hu,he⟩ := hxU
    obtain ⟨i,rfl⟩ := Subgroup.mem_zpowers_iff.mp hu
    have hmi : pi m=1 := hzero hm
    have hxi : pi x.val=1 := hx
    have hi : pi (MulAut.conj y*finiteAction j a)^i=1 := by
      have hh := congrArg pi he
      simpa only [map_mul,map_zpow,hmi,one_mul,hxi] using hh
    have hd : (k:ℤ)∣i := by
      rw [←horder]
      exact orderOf_dvd_iff_zpow_eq_one.mpr hi
    obtain ⟨b,hb⟩ := hd
    have hpow : (MulAut.conj y*finiteAction j a)^i∈B00 j M t z := by
      rw [hb,zpow_mul,zpow_natCast]
      exact (B00 j M t z).zpow_mem hp b
    change x.val∈B00 j M t z
    rw [←he]
    exact (B00 j M t z).mul_mem hm hpow
  · intro hx
    exact hzero hx

theorem quotient_equiv (hj : Function.Injective j) (M : Subgroup G)
    (a t r : pairs j) (y z : H) (hr0 : finiteAction j r=1)
    (ht : ∀x,(MulAut.conj (j z)*algebraic j t) x∈M ↔ x∈M)
    (hr : ∀x,algebraic j r x∈M ↔ x∈M)
    (hA : (⟨j y,a⟩ : Extension j)∈Subgroup.normalizer ((PairedSourceExtensionR7.B00 j M t r (j z)) : Set _))
    (pi : MulAut H→*Q) (hinner : ∀v : H,pi (MulAut.conj v)=1)
    (hpiT : pi (finiteAction j t)=1) (k : ℕ) (horder : orderOf (pi (finiteAction j a))=k)
    (hp : (⟨j y,a⟩ : Extension j)^k∈PairedSourceExtensionR7.B00 j M t r (j z)) :
    ∃hN : ((B00 j M t z).subgroupOf (B0 j M a t y z)).Normal,
      letI := hN
      Nonempty ((B0 j M a t y z ⧸ (B00 j M t z).subgroupOf (B0 j M a t y z))≃*
        Subgroup.zpowers (pi (finiteAction j a))) := by
  have hAn := field_normalizes j hj M a t r y z hr0 ht hr hA
  have hpow := power_mem j hj M a t r y z hr0 ht hr k hp
  have hzero := middle_le_kernel j pi hinner M t z hpiT
  have horder' : orderOf (pi (MulAut.conj y*finiteAction j a))=k := by
    rw [map_mul,hinner,one_mul]
    exact horder
  have hk := actual_kernel j M a t y z pi hAn hzero k horder' hpow
  have hN : ((B00 j M t z).subgroupOf (B0 j M a t y z)).Normal := by
    rw [←hk]
    infer_instance
  refine ⟨hN,?_⟩
  letI := hN
  have hrange : (pi.comp (B0 j M a t y z).subtype).range=Subgroup.zpowers (pi (finiteAction j a)) := by
    rw [MonoidHom.range_comp,Subgroup.range_subtype,
      FinitePairedWordGroupsR7.field_image j pi hinner M a t y z hpiT]
  exact ⟨(QuotientGroup.quotientMulEquivOfEq hk.symm).trans
    ((QuotientGroup.quotientKerEquivRange (pi.comp (B0 j M a t y z).subtype)).trans
      (MulEquiv.subgroupCongr hrange))⟩

end Feit.FinitePairedFieldQuotientR7
