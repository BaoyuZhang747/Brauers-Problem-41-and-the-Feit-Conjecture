import Feit.E7OrderSixOriginalTorusQuotientR50
import Feit.E7MixedOriginalAmbientCoordinatesR49

/-! The original order-six lower product inside the same field ambient.
The positive field generators are identified by their actual common order.
The normal intersection and supplement follow from the literal torus
quotient and the original normal copy, not from lower-subgroup outcomes. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7OrderSixOriginalLowerAmbientR50
open CyclicAutomorphismAmbient E7MixedOriginalAmbientCoordinatesR49
open E7OrderSixOriginalTorusQuotientR50 SemidirectProduct

variable {H G C : Type*} [Group H] [Group G] [CommGroup C]
  (j : G →* H) (tau : C × C →* H)
  (hcomm : ∀ g c, Commute (j g) (tau c))
  (psi : MulAut (G × (C × C))) (phi : MulAut H)
  (f : ℕ) (hpsi : orderOf psi=f) (hphi : orderOf phi=f)

def fieldEquiv : Subgroup.zpowers psi ≃* Subgroup.zpowers phi :=
  (cyclicEquiv psi f hpsi).symm.trans (cyclicEquiv phi f hphi)

theorem fieldEquiv_generator :
    fieldEquiv psi phi f hpsi hphi (generatorAut psi)=generatorAut phi := by
  change cyclicEquiv phi f hphi ((cyclicEquiv psi f hpsi).symm (generatorAut psi))=_
  rw [←cyclicEquiv_generator psi f hpsi,MulEquiv.symm_apply_apply,
    cyclicEquiv_generator]

include hcomm in
theorem original_base_field (p : ℕ)
    (hPsi : ∀ x : G × (C × C), psi x=(x.1,x.2.1^p,x.2.2^p))
    (hj : ∀ g, phi (j g)=j g)
    (htau : ∀ x y, phi (tau (x,y))=tau (x^p,y^p))
    (x : G × (C × C)) :
    base j tau hcomm (psi x)=phi (base j tau hcomm x) := by
  rw [hPsi]
  change j x.1*tau (x.2.1^p,x.2.2^p)=phi (j x.1*tau (x.2.1,x.2.2))
  rw [map_mul,hj,htau]

variable (hfield : ∀ x, base j tau hcomm (psi x)=phi (base j tau hcomm x))

include hfield in
private theorem field_compatible (a : Subgroup.zpowers psi) :
    (base j tau hcomm).comp a.val.toMonoidHom =
      (fieldEquiv psi phi f hpsi hphi a).val.toMonoidHom.comp (base j tau hcomm) := by
  have hinv (x : G × (C × C)) :
      base j tau hcomm (psi⁻¹ x)=phi⁻¹ (base j tau hcomm x) := by
    apply phi.injective
    rw [MulAut.apply_inv_self,←hfield,MulAut.apply_inv_self]
  obtain ⟨k,hk⟩ := Subgroup.mem_zpowers_iff.mp (field_generator_spans psi a)
  rw [←hk]
  have hp : ∀ x, base j tau hcomm (((generatorAut psi)^k).val x)=
      (fieldEquiv psi phi f hpsi hphi ((generatorAut psi)^k)).val
        (base j tau hcomm x) := by
    apply zpow_induction_left (g := generatorAut psi)
      (P := fun z => ∀ x, base j tau hcomm (z.val x)=
        (fieldEquiv psi phi f hpsi hphi z).val (base j tau hcomm x))
    · intro x
      simp only [Subgroup.coe_one,MulAut.one_apply,map_one]
    · intro z hz x
      simp only [Subgroup.coe_mul,MulAut.mul_apply,map_mul,fieldEquiv_generator]
      change base j tau hcomm (psi (z.val x))=
        phi ((fieldEquiv psi phi f hpsi hphi z).val (base j tau hcomm x))
      rw [hfield,hz]
    · intro z hz x
      simp only [Subgroup.coe_mul,Subgroup.coe_inv,MulAut.mul_apply,map_mul,map_inv,
        fieldEquiv_generator]
      change base j tau hcomm (psi⁻¹ (z.val x))=
        phi⁻¹ ((fieldEquiv psi phi f hpsi hphi z).val (base j tau hcomm x))
      rw [hinv,hz]
  exact MonoidHom.ext hp

def lowerMap : Ambient psi →* Ambient phi :=
  SemidirectProduct.map (base j tau hcomm)
    (fieldEquiv psi phi f hpsi hphi).toMonoidHom
    (field_compatible j tau hcomm psi phi f hpsi hphi hfield)

theorem lowerMap_left (w : Ambient psi) :
    (lowerMap j tau hcomm psi phi f hpsi hphi hfield w).left=
      base j tau hcomm w.left := rfl

theorem lowerMap_right (w : Ambient psi) :
    (lowerMap j tau hcomm psi phi f hpsi hphi hfield w).right=
      fieldEquiv psi phi f hpsi hphi w.right := rfl

theorem lowerMap_inl (x : G × (C × C)) :
    lowerMap j tau hcomm psi phi f hpsi hphi hfield (inl x)=
      inl (base j tau hcomm x) := by
  exact SemidirectProduct.map_inl _ _ _ x

theorem lowerMap_inr (a : Subgroup.zpowers psi) :
    lowerMap j tau hcomm psi phi f hpsi hphi hfield (inr a)=
      inr (fieldEquiv psi phi f hpsi hphi a) := by
  exact SemidirectProduct.map_inr _ _ _ a

theorem lowerMap_generator :
    lowerMap j tau hcomm psi phi f hpsi hphi hfield (inr (generatorAut psi))=
      inr (generatorAut phi) := by
  rw [lowerMap_inr,fieldEquiv_generator]

theorem lowerMap_injective (hj : Function.Injective j) (htau : Function.Injective tau)
    (hdisjoint : Disjoint j.range tau.range) :
    Function.Injective (lowerMap j tau hcomm psi phi f hpsi hphi hfield) := by
  intro x y h
  apply SemidirectProduct.ext
  · exact base_injective j tau hcomm hj htau hdisjoint
      (congrArg SemidirectProduct.left h)
  · exact (fieldEquiv psi phi f hpsi hphi).injective
      (congrArg SemidirectProduct.right h)

theorem original_normal_copy (pi : H →* C) (N : Subgroup H)
    (hN : pi.ker=N) (M : Subgroup (Ambient phi)) (eN : N ≃* M)
    (hCopy : ∀ n : N, (eN n : Ambient phi)=inl (n : H)) :
    M=pi.ker.map (inl : H →* Ambient phi) := by
  subst N
  ext w
  constructor
  · intro hw
    obtain ⟨n,hn⟩ := eN.surjective ⟨w,hw⟩
    exact Subgroup.mem_map.mpr ⟨n,n.property,
      (hCopy n).symm.trans (congrArg Subtype.val hn)⟩
  · rintro ⟨n,hn,rfl⟩
    rw [←hCopy ⟨n,hn⟩]
    exact (eN ⟨n,hn⟩).property

private theorem normal_copy_mem (pi : H →* C)
    (M : Subgroup (Ambient phi)) (hM : M=pi.ker.map (inl : H →* Ambient phi))
    (w : Ambient phi) : w∈M ↔ w.right=1 ∧ w.left∈pi.ker := by
  rw [hM]
  constructor
  · rintro ⟨n,hn,rfl⟩
    exact ⟨rfl,hn⟩
  · rintro ⟨hr,hl⟩
    refine Subgroup.mem_map.mpr ⟨w.left,hl,?_⟩
    exact SemidirectProduct.ext rfl hr.symm

theorem original_lower_normal (pi : H →* C)
    (hjN : ∀ g, pi (j g)=1) (htauQ : ∀ x y, pi (tau (x,y))=y^2/x)
    (M : Subgroup (Ambient phi)) (hM : M=pi.ker.map (inl : H →* Ambient phi))
    (w : Ambient psi) :
    lowerMap j tau hcomm psi phi f hpsi hphi hfield w∈M ↔
      w.right=1 ∧ w.left.2.1=w.left.2.2^2 := by
  rw [normal_copy_mem phi pi M hM,lowerMap_left,lowerMap_right,
    original_base_normal j tau hcomm pi hjN htauQ]
  have he : fieldEquiv psi phi f hpsi hphi w.right=1 ↔ w.right=1 := by
    rw [←map_one (fieldEquiv psi phi f hpsi hphi)]
    exact (fieldEquiv psi phi f hpsi hphi).injective.eq_iff
  rw [he]

theorem original_lower_supplement (pi : H →* C)
    (hjN : ∀ g, pi (j g)=1) (htauQ : ∀ x y, pi (tau (x,y))=y^2/x)
    (M : Subgroup (Ambient phi)) (hM : M=pi.ker.map (inl : H →* Ambient phi)) :
    M ⊔ (lowerMap j tau hcomm psi phi f hpsi hphi hfield).range=⊤ := by
  let S := M ⊔ (lowerMap j tau hcomm psi phi f hpsi hphi hfield).range
  have hbase : pi.ker ⊔ (base j tau hcomm).range ≤
      S.comap (inl : H →* Ambient phi) := by
    apply sup_le
    · intro n hn
      apply Subgroup.mem_sup_left
      rw [hM]
      exact Subgroup.mem_map.mpr ⟨n,hn,rfl⟩
    · rintro _ ⟨x,rfl⟩
      apply Subgroup.mem_sup_right
      exact ⟨inl x,lowerMap_inl j tau hcomm psi phi f hpsi hphi hfield x⟩
  rw [original_base_supplement j tau hcomm pi hjN htauQ] at hbase
  apply top_unique
  intro w _
  have hl : inl w.left∈S := hbase (Subgroup.mem_top w.left)
  obtain ⟨a,ha⟩ := (fieldEquiv psi phi f hpsi hphi).surjective w.right
  have hr : inr w.right∈S := Subgroup.mem_sup_right
    ⟨inr a,(lowerMap_inr j tau hcomm psi phi f hpsi hphi hfield a).trans
      (congrArg inr ha)⟩
  simpa only [inl_left_mul_inr_right] using S.mul_mem hl hr

theorem original_lower_scalar (c : C) :
    lowerMap j tau hcomm psi phi f hpsi hphi hfield (inl (1,1,c))=inl (tau (1,c)) := by
  rw [lowerMap_inl,original_base_scalar]

set_option pp.maxSteps 20000 in
#check lowerMap
#check lowerMap_injective
#check original_normal_copy
#check original_lower_normal
#check original_lower_supplement
#check original_lower_scalar
end Feit.E7OrderSixOriginalLowerAmbientR50
