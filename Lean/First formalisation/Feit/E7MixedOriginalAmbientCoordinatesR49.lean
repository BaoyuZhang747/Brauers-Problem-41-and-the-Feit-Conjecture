import Feit.CyclicAutomorphismAmbient
import Feit.E7MixedQuotientCocycleR48

/-! Exact positive cyclic coordinates on the original Lang ambient group.
Mathlib's generator-preserving cyclic equivalence and semidirect congruence
identify D semidirect <phi> with D semidirect C_f, preserving the original
D coordinate and positive field generator. No alternate ambient is chosen. -/
noncomputable section
namespace Feit.E7MixedOriginalAmbientCoordinatesR49
open CyclicAutomorphismAmbient E7MixedQuotientCocycleR48

variable {D : Type*} [Group D] (phi : MulAut D) (f : ℕ) (horder : orderOf phi=f)

theorem field_generator_spans (x : Subgroup.zpowers phi) :
    x∈Subgroup.zpowers (generatorAut phi) := by
  obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp x.property
  exact Subgroup.mem_zpowers_iff.mpr ⟨n,Subtype.ext hn⟩

def cyclicEquiv : Cf f ≃* Subgroup.zpowers phi :=
  zmodMulEquivOfGenerator (field_generator_spans phi)
    (by rw [Nat.card_zpowers,horder])

theorem cyclicEquiv_generator :
    cyclicEquiv phi f horder (Multiplicative.ofAdd (1 : ZMod f))=generatorAut phi :=
  zmodMulEquivOfGenerator_apply_ofAdd_one _ _

def action : Cf f→*MulAut D :=
  (Subgroup.zpowers phi).subtype.comp (cyclicEquiv phi f horder).toMonoidHom

theorem action_generator : action phi f horder (Multiplicative.ofAdd (1 : ZMod f))=phi := by
  change (cyclicEquiv phi f horder (Multiplicative.ofAdd (1 : ZMod f))).val=phi
  rw [cyclicEquiv_generator]
  rfl

def ambientEquiv : (D ⋊[action phi f horder] Cf f) ≃* Ambient phi :=
  SemidirectProduct.congr (MulEquiv.refl D) (cyclicEquiv phi f horder)
    (fun _ => by ext; rfl)

theorem ambientEquiv_left (x : D ⋊[action phi f horder] Cf f) :
    (ambientEquiv phi f horder x).left=x.left := rfl

theorem ambientEquiv_right (x : D ⋊[action phi f horder] Cf f) :
    (ambientEquiv phi f horder x).right=cyclicEquiv phi f horder x.right := rfl

theorem ambientEquiv_inl (d : D) :
    ambientEquiv phi f horder (SemidirectProduct.inl d)=SemidirectProduct.inl d := by
  apply SemidirectProduct.ext
  · rfl
  · exact map_one (cyclicEquiv phi f horder)

theorem ambientEquiv_generator :
    ambientEquiv phi f horder
      (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod f)))=
      SemidirectProduct.inr (generatorAut phi) := by
  apply SemidirectProduct.ext
  · rfl
  · exact cyclicEquiv_generator phi f horder

theorem original_normal_transport :
    (normal phi).comap (ambientEquiv phi f horder).toMonoidHom=
      (SemidirectProduct.rightHom : (D ⋊[action phi f horder] Cf f)→*Cf f).ker := by
  ext x
  change cyclicEquiv phi f horder x.right=1 ↔ x.right=1
  constructor
  · intro hx
    exact (cyclicEquiv phi f horder).injective (hx.trans (map_one _).symm)
  · intro hx
    rw [hx,map_one]

theorem original_corrected_element_coordinates (x : Ambient phi)
    (hx : x.right=generatorAut phi) :
    ((ambientEquiv phi f horder).symm x).left=x.left ∧
      ((ambientEquiv phi f horder).symm x).right=Multiplicative.ofAdd (1 : ZMod f) := by
  refine ⟨rfl,?_⟩
  change (cyclicEquiv phi f horder).symm x.right=Multiplicative.ofAdd (1 : ZMod f)
  rw [hx,←cyclicEquiv_generator phi f horder,MulEquiv.symm_apply_apply]

#check field_generator_spans
#check cyclicEquiv
#check cyclicEquiv_generator
#check action
#check action_generator
#check ambientEquiv
#check ambientEquiv_left
#check ambientEquiv_right
#check ambientEquiv_inl
#check ambientEquiv_generator
#check original_normal_transport
#check original_corrected_element_coordinates
end Feit.E7MixedOriginalAmbientCoordinatesR49
