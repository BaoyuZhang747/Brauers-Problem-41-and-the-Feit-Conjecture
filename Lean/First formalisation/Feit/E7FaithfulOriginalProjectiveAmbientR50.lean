import Feit.E7OrderSixOriginalLowerAmbientR50
import Feit.E7FixedOriginalCoordinatesR50

/-! The projective map between the SAME regular and adjoint field ambients.
The common positive field order identifies their cyclic factors. Its kernel
and image of the original normal copy are calculated from the original base
projective map. No scalar-centralizer outcome is assumed. Original regular
embedding, scalar kernel and derived-image applicability remain precise inputs. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7FaithfulOriginalProjectiveAmbientR50
open CyclicAutomorphismAmbient E7MixedOriginalAmbientCoordinatesR49
open SemidirectProduct

variable {H D : Type*} [Group H] [Group D]
  (pi : H →* D) (phiH : MulAut H) (phiD : MulAut D)
  (f : ℕ) (hH : orderOf phiH=f) (hD : orderOf phiD=f)

/- The identical cyclicEquiv construction used in LowerAmbient.fieldEquiv,
with arbitrary base groups rather than the lower product's specialized type. -/
def fieldEquiv : Subgroup.zpowers phiH ≃* Subgroup.zpowers phiD :=
  (cyclicEquiv phiH f hH).symm.trans (cyclicEquiv phiD f hD)

theorem fieldEquiv_generator :
    fieldEquiv phiH phiD f hH hD (generatorAut phiH)=generatorAut phiD := by
  change cyclicEquiv phiD f hD ((cyclicEquiv phiH f hH).symm (generatorAut phiH))=_
  rw [←cyclicEquiv_generator phiH f hH,MulEquiv.symm_apply_apply,
    cyclicEquiv_generator]

variable (hfield : ∀ x, pi (phiH x)=phiD (pi x))

include hfield in
private theorem field_compatible (a : Subgroup.zpowers phiH) :
    pi.comp a.val.toMonoidHom =
      (fieldEquiv phiH phiD f hH hD a).val.toMonoidHom.comp pi := by
  have hinv (x : H) : pi (phiH⁻¹ x)=phiD⁻¹ (pi x) := by
    apply phiD.injective
    rw [MulAut.apply_inv_self,←hfield,MulAut.apply_inv_self]
  obtain ⟨k,hk⟩ := Subgroup.mem_zpowers_iff.mp (field_generator_spans phiH a)
  rw [←hk]
  have hp : ∀ x, pi (((generatorAut phiH)^k).val x)=
      (fieldEquiv phiH phiD f hH hD ((generatorAut phiH)^k)).val (pi x) := by
    apply zpow_induction_left (g := generatorAut phiH)
      (P := fun z => ∀ x, pi (z.val x)=
        (fieldEquiv phiH phiD f hH hD z).val (pi x))
    · intro x
      simp only [Subgroup.coe_one,MulAut.one_apply,map_one]
    · intro z hz x
      simp only [Subgroup.coe_mul,MulAut.mul_apply,map_mul,fieldEquiv_generator]
      change pi (phiH (z.val x))=
        phiD ((fieldEquiv phiH phiD f hH hD z).val (pi x))
      rw [hfield,hz]
    · intro z hz x
      simp only [Subgroup.coe_mul,Subgroup.coe_inv,MulAut.mul_apply,map_mul,map_inv,
        fieldEquiv_generator]
      change pi (phiH⁻¹ (z.val x))=
        phiD⁻¹ ((fieldEquiv phiH phiD f hH hD z).val (pi x))
      rw [hinv,hz]
  exact MonoidHom.ext hp

def projection : Ambient phiH →* Ambient phiD :=
  SemidirectProduct.map pi (fieldEquiv phiH phiD f hH hD).toMonoidHom
    (field_compatible pi phiH phiD f hH hD hfield)

theorem projection_inl (h : H) :
    projection pi phiH phiD f hH hD hfield (inl h)=inl (pi h) :=
  SemidirectProduct.map_inl _ _ _ h

theorem projection_generator :
    projection pi phiH phiD f hH hD hfield (inr (generatorAut phiH))=
      inr (generatorAut phiD) := by
  apply SemidirectProduct.ext
  · exact pi.map_one
  · exact fieldEquiv_generator phiH phiD f hH hD

theorem projection_surjective (hpi : Function.Surjective pi) :
    Function.Surjective (projection pi phiH phiD f hH hD hfield) := by
  intro w
  obtain ⟨h,hh⟩ := hpi w.left
  obtain ⟨a,ha⟩ := (fieldEquiv phiH phiD f hH hD).surjective w.right
  exact ⟨⟨h,a⟩,SemidirectProduct.ext hh ha⟩

theorem projection_kernel :
    (projection pi phiH phiD f hH hD hfield).ker=
      pi.ker.map (inl : H →* Ambient phiH) := by
  ext w
  constructor
  · intro hw
    have hw' : projection pi phiH phiD f hH hD hfield w=1 := hw
    have hl : pi w.left=1 := congrArg SemidirectProduct.left hw'
    have hr : fieldEquiv phiH phiD f hH hD w.right=1 :=
      congrArg SemidirectProduct.right hw'
    have hr' : w.right=1 := (fieldEquiv phiH phiD f hH hD).injective
      (hr.trans (map_one (fieldEquiv phiH phiD f hH hD)).symm)
    exact Subgroup.mem_map.mpr ⟨w.left,hl,SemidirectProduct.ext rfl hr'.symm⟩
  · rintro ⟨h,hh,rfl⟩
    change projection pi phiH phiD f hH hD hfield (inl h)=1
    rw [projection_inl]
    change pi h=1 at hh
    rw [hh,map_one]

theorem projection_scalar_kernel {C : Type*} [Group C] (scalar : C →* H)
    (hker : pi.ker=scalar.range) :
    (projection pi phiH phiD f hH hD hfield).ker=
      ((inl : H →* Ambient phiH).comp scalar).range := by
  rw [projection_kernel,hker]
  ext w
  constructor
  · rintro ⟨h,⟨c,rfl⟩,rfl⟩
    exact ⟨c,rfl⟩
  · rintro ⟨c,rfl⟩
    exact Subgroup.mem_map.mpr ⟨scalar c,⟨c,rfl⟩,rfl⟩

theorem projection_normal_image (N : Subgroup H) :
    (N.map (inl : H →* Ambient phiH)).map
      (projection pi phiH phiD f hH hD hfield)=
      (N.map pi).map (inl : D →* Ambient phiD) := by
  rw [Subgroup.map_map,Subgroup.map_map]
  congr 1
  exact SemidirectProduct.map_comp_inl _ _ _

theorem projection_original_image (N : Subgroup H)
    (M : Subgroup (Ambient phiH)) (eN : N ≃* M)
    (hCopy : ∀ n : N, (eN n : Ambient phiH)=inl (n : H))
    (himage : N.map pi=commutator D) :
    M.map (projection pi phiH phiD f hH hD hfield)=
      (commutator D).map (inl : D →* Ambient phiD) := by
  have hM : M=N.map (inl : H →* Ambient phiH) := by
    ext w
    constructor
    · intro hw
      obtain ⟨n,hn⟩ := eN.surjective ⟨w,hw⟩
      exact Subgroup.mem_map.mpr ⟨n,n.property,
        (hCopy n).symm.trans (congrArg Subtype.val hn)⟩
    · rintro ⟨n,hn,rfl⟩
      rw [←hCopy ⟨n,hn⟩]
      exact (eN ⟨n,hn⟩).property
  rw [hM,projection_normal_image,himage]

set_option pp.maxSteps 20000 in
#check fieldEquiv
#check fieldEquiv_generator
#check projection
#check projection_inl
#check projection_generator
#check projection_surjective
#check projection_kernel
#check projection_scalar_kernel
#check projection_normal_image
#check projection_original_image
end Feit.E7FaithfulOriginalProjectiveAmbientR50
