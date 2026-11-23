import Feit.TwoStepWordExtensionR7

/-! The genuine field projection identifies the quotient, beyond a cardinal
comparison. Its kernel inside the generated carrier is exactly B00, using the
FULL power defect and the actual order of the projected field generator. -/
noncomputable section
open scoped Pointwise
namespace Feit.TwoStepFieldKernelR7
open TwoStepWordExtensionR7
variable {G Q : Type*} [Group G] [Group Q]
  (M : Subgroup G) (T R A : G) (pi : G→*Q)

def restricted : upper M T R A→*Q := pi.comp (upper M T R A).subtype

theorem restricted_range (hzero : middle M T R≤pi.ker) :
    (restricted M T R A pi).range=Subgroup.zpowers (pi A) := by
  rw [restricted,MonoidHom.range_comp,Subgroup.range_subtype]
  change (middle M T R⊔Subgroup.zpowers A).map pi=_
  rw [Subgroup.map_sup,MonoidHom.map_zpowers,(Subgroup.map_eq_bot_iff _).mpr hzero,bot_sup_eq]

theorem restricted_kernel (hA : A∈Subgroup.normalizer ((middle M T R):Set G))
    (hzero : middle M T R≤pi.ker) (r : ℕ) (horder : orderOf (pi A)=r)
    (hp : A^r∈middle M T R) :
    (restricted M T R A pi).ker=(middle M T R).subgroupOf (upper M T R A) := by
  ext x
  constructor
  · intro hx
    have hxU := x.property
    change (x:G)∈(middle M T R⊔Subgroup.zpowers A) at hxU
    rw [←SetLike.mem_coe,Subgroup.coe_mul_of_right_le_normalizer_left _ _
      (Subgroup.zpowers_le.mpr hA)] at hxU
    obtain ⟨m,hm,t,ht,he⟩ := hxU
    obtain ⟨k,rfl⟩ := Subgroup.mem_zpowers_iff.mp ht
    have hmk : pi m=1 := hzero hm
    have hxk : pi (x:G)=1 := hx
    have hk : pi A^k=1 := by
      have hh := congrArg pi he
      simpa only [map_mul,map_zpow,hmk,one_mul,hxk] using hh
    have hd : (r:ℤ)∣k := by
      rw [←horder]
      exact orderOf_dvd_iff_zpow_eq_one.mpr hk
    obtain ⟨j,hj⟩ := hd
    have hpow : A^k∈middle M T R := by
      rw [hj,zpow_mul,zpow_natCast]
      exact (middle M T R).zpow_mem hp j
    change (x:G)∈middle M T R
    rw [←he]
    exact (middle M T R).mul_mem hm hpow
  · intro hx
    exact hzero hx

def quotientEquiv (hA : A∈Subgroup.normalizer ((middle M T R):Set G))
    (hzero : middle M T R≤pi.ker) (r : ℕ) (horder : orderOf (pi A)=r)
    (hp : A^r∈middle M T R)
    [((middle M T R).subgroupOf (upper M T R A)).Normal] :
    (upper M T R A ⧸ (middle M T R).subgroupOf (upper M T R A))≃*Subgroup.zpowers (pi A) :=
  (QuotientGroup.quotientMulEquivOfEq (restricted_kernel M T R A pi hA hzero r horder hp).symm).trans
    ((QuotientGroup.quotientKerEquivRange (restricted M T R A pi)).trans
      (MulEquiv.subgroupCongr (restricted_range M T R A pi hzero)))
end Feit.TwoStepFieldKernelR7
