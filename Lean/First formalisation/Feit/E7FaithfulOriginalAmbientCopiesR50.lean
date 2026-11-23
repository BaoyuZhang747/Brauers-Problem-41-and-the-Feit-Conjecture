import Feit.E7OrderSixOriginalFamilyInputsR48
import Feit.E7FaithfulOriginalProjectiveAmbientR50

/-! Canonical normal and field copies for the SAME original regular cover.
The source's original field square supplies stability and the restriction
of the field action. Only the original equality of field orders is needed
for the cyclic-factor identification. No chosen subgroup, copy equivalence,
or normal/generator coordinate outcome is an input. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7FaithfulOriginalAmbientCopiesR50
open CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14
open E7OrderSixOriginalFamilyInputsR48 SemidirectProduct

variable {N I : Type} [Group N] [Fintype N] {tau : I → I}
  (P : FamilySource N I tau)

theorem original_field_square (n : P.jdM) :
    ((MulAut.congr P.jdEmbedding P.phi) n : P.jdH)=P.jdFieldH (n : P.jdH) := by
  obtain ⟨x,rfl⟩ := P.jdEmbedding.surjective n
  simpa only [MulAut.congr_apply,MulEquiv.trans_apply,MulEquiv.symm_apply_apply] using
    (P.jdHfieldEmbedding x).symm

private theorem original_field_inverse (n : P.jdM) :
    ((MulAut.congr P.jdEmbedding P.phi)⁻¹ n : P.jdH)=P.jdFieldH⁻¹ (n : P.jdH) := by
  apply P.jdFieldH.injective
  rw [MulAut.apply_inv_self,←original_field_square,MulAut.apply_inv_self]

private theorem field_mem (a : Subgroup.zpowers P.jdFieldH) (n : P.jdM) :
    (a.val (n : P.jdH))∈P.jdM := by
  obtain ⟨k,hk⟩ := Subgroup.mem_zpowers_iff.mp a.property
  have hp : ∀ n : P.jdM, (P.jdFieldH^k) (n : P.jdH)∈P.jdM := by
    apply zpow_induction_left (g := P.jdFieldH)
      (P := fun z => ∀ n : P.jdM, z (n : P.jdH)∈P.jdM)
    · intro n
      simpa only [MulAut.one_apply] using n.property
    · intro z hz n
      simp only [MulAut.mul_apply]
      rw [←original_field_square P ⟨z (n : P.jdH),hz n⟩]
      exact ((MulAut.congr P.jdEmbedding P.phi) ⟨z (n : P.jdH),hz n⟩).property
    · intro z hz n
      simp only [MulAut.mul_apply]
      rw [←original_field_inverse P ⟨z (n : P.jdH),hz n⟩]
      exact ((MulAut.congr P.jdEmbedding P.phi)⁻¹ ⟨z (n : P.jdH),hz n⟩).property
  rw [←hk]
  exact hp n

def normalCopy : Subgroup (Ambient P.jdFieldH) :=
  P.jdM.map (inl : P.jdH →* Ambient P.jdFieldH)

instance normalCopy_normal : (normalCopy P).Normal := by
  constructor
  intro x hx g
  obtain ⟨n,hn,rfl⟩ := hx
  have he : g*inl n*g⁻¹=inl (g.left*g.right.val n*g.left⁻¹) := by
    apply mul_inv_eq_iff_eq_mul.mpr
    apply SemidirectProduct.ext
    · change g.left*g.right.val n=(g.left*g.right.val n*g.left⁻¹)*g.left
      group
    · simp
  rw [he]
  exact Subgroup.mem_map.mpr ⟨_,
    (inferInstance : P.jdM.Normal).conj_mem _ (field_mem P g.right ⟨n,hn⟩) g.left,rfl⟩

def normalEquiv : P.jdM ≃* normalCopy P :=
  P.jdM.equivMapOfInjective (inl : P.jdH →* Ambient P.jdFieldH) inl_injective

theorem original_normal_copy (n : P.jdM) :
    (normalEquiv P n : Ambient P.jdFieldH)=inl (n : P.jdH) := rfl

variable (horder : orderOf P.jdFieldH=orderOf (MulAut.congr P.jdEmbedding P.phi))

def ambientMap : Ambient (MulAut.congr P.jdEmbedding P.phi) →* Ambient P.jdFieldH :=
  E7FaithfulOriginalProjectiveAmbientR50.projection P.jdM.subtype
    (MulAut.congr P.jdEmbedding P.phi) P.jdFieldH
    (orderOf (MulAut.congr P.jdEmbedding P.phi)) rfl horder
    (original_field_square P)

theorem ambientMap_injective : Function.Injective (ambientMap P horder) := by
  intro x y h
  apply SemidirectProduct.ext
  · exact Subtype.val_injective (congrArg SemidirectProduct.left h)
  · exact (E7FaithfulOriginalProjectiveAmbientR50.fieldEquiv
      (MulAut.congr P.jdEmbedding P.phi) P.jdFieldH
      (orderOf (MulAut.congr P.jdEmbedding P.phi)) rfl horder).injective
      (congrArg SemidirectProduct.right h)

def fieldCopy : Subgroup (Ambient P.jdFieldH) := (ambientMap P horder).range

def fieldEquiv : Ambient (MulAut.congr P.jdEmbedding P.phi) ≃* fieldCopy P horder :=
  MonoidHom.ofInjective (ambientMap_injective P horder)

theorem original_field_normal (n : P.jdM) :
    (fieldEquiv P horder (inl n) : Ambient P.jdFieldH)=inl (n : P.jdH) :=
  E7FaithfulOriginalProjectiveAmbientR50.projection_inl P.jdM.subtype
    (MulAut.congr P.jdEmbedding P.phi) P.jdFieldH
    (orderOf (MulAut.congr P.jdEmbedding P.phi)) rfl horder
    (original_field_square P) n

theorem original_field_generator :
    (fieldEquiv P horder (generatorElement (MulAut.congr P.jdEmbedding P.phi)) :
      Ambient P.jdFieldH)=generatorElement P.jdFieldH :=
  E7FaithfulOriginalProjectiveAmbientR50.projection_generator P.jdM.subtype
    (MulAut.congr P.jdEmbedding P.phi) P.jdFieldH
    (orderOf (MulAut.congr P.jdEmbedding P.phi)) rfl horder
    (original_field_square P)

set_option pp.maxSteps 20000 in
#check original_field_square
#check normalCopy
#check normalCopy_normal
#check normalEquiv
#check original_normal_copy
#check ambientMap
#check ambientMap_injective
#check fieldCopy
#check fieldEquiv
#check original_field_normal
#check original_field_generator
end Feit.E7FaithfulOriginalAmbientCopiesR50
