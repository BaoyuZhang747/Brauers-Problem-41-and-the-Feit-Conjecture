import Feit.EvenDOriginalBranchEmbeddingR46
import Feit.EvenDOriginalEmbeddedFibreR46

/-! Identify the SAME original S inside the full character stabilizer and
both independently conjugated branches. The common upper character is the
original chi, with inner-class-function invariance proving compatibility.
Full normal-character invariance follows from the defining full stabilizer,
not from an additional full-actor invariance assumption. -/

noncomputable section
set_option Elab.async false
namespace Feit.EvenDOriginalCommonNormalR46
open EvenDOriginalBranchEmbeddingR46 VirtualFiberProduct
open SelectorStabilizerGeometryR2

variable {S : Type} [Group S] (chi : Irr S)

def normalPoint : S →* fullNormal chi :=
  (inner chi).codRestrict (fullNormal chi) (fun s => ⟨s,rfl⟩)

theorem normalPoint_injective (hcentre : Subgroup.center S=⊥) :
    Function.Injective (normalPoint chi) := by
  intro x y h
  have hxy : MulAut.conj x=MulAut.conj y :=
    congrArg (fun z : fullNormal chi => z.val.val) h
  have hz : MulAut.conj (x*y⁻¹)=1 := by
    rw [map_mul,map_inv,hxy,mul_inv_cancel]
  have hc : x*y⁻¹ ∈ Subgroup.center S := by
    apply Subgroup.mem_center_iff.mpr
    intro z
    have he := congrArg (fun f : MulAut S => f z) hz
    change (x*y⁻¹)*z*(x*y⁻¹)⁻¹=z at he
    have hm := congrArg (fun w : S => w*(x*y⁻¹)) he
    simpa only [mul_assoc,inv_mul_cancel,mul_one] using hm.symm
  exact mul_inv_eq_one.mp (Subgroup.mem_bot.mp (hcentre.le hc))

theorem normalPoint_surjective : Function.Surjective (normalPoint chi) := by
  intro n
  obtain ⟨s,hs⟩ := n.property
  exact ⟨s,Subtype.ext (Subtype.ext hs)⟩

def normalEquiv (hcentre : Subgroup.center S=⊥) : S ≃* fullNormal chi :=
  MulEquiv.ofBijective (normalPoint chi)
    ⟨normalPoint_injective chi hcentre,normalPoint_surjective chi⟩

def upper (hcentre : Subgroup.center S=⊥) : Irr (fullNormal chi) :=
  pullbackIrr (normalEquiv chi hcentre).symm chi

theorem normal_conjugation (hcentre : Subgroup.center S=⊥)
    (f : fullAmbient chi) (s : S) :
    conjugationAction (fullNormal chi) f (normalEquiv chi hcentre s)=
      normalEquiv chi hcentre (f.val s) := by
  apply Subtype.ext
  apply Subtype.ext
  ext x
  change f.val (s*f.val.symm x*s⁻¹)=(f.val s)*x*(f.val s)⁻¹
  rw [map_mul,map_mul,map_inv,MulEquiv.apply_symm_apply]

theorem upper_invariant (hcentre : Subgroup.center S=⊥)
    (f : fullAmbient chi) (n : fullNormal chi) :
    upper chi hcentre (conjugationAction (fullNormal chi) f n)=upper chi hcentre n := by
  obtain ⟨s,rfl⟩ := (normalEquiv chi hcentre).surjective n
  rw [normal_conjugation]
  simp only [upper,pullbackIrr_apply,MulEquiv.symm_apply_apply]
  exact automorphisms_fixed chi f s

variable {B : Type} [Group B] (a : B →* MulAut S)
  (hchi : ∀ z s, chi (a z s)=chi s)
  (c : S) (hcentre : Subgroup.center S=⊥)
  (houter : ∀ z, a z ∈ (MulAut.conj : S →* MulAut S).range → z=1)

/-- The explicitly transported branch normal element is the original
inner conjugate csc inverse in the SAME global normal S. -/
theorem original_normal_coordinates (s : S) :
    EvenDOriginalEmbeddedFibreR46.normalEquiv (EvenDOriginalAmbientFibreR44.normal a)
      (fullNormal chi) (embedding a chi hchi c)
      (embedding_injective a chi hchi c hcentre houter)
      (original_normal_image a chi hchi c)
      (EvenDOriginalAmbientFibreR44.normalEquiv a s)=
    normalEquiv chi hcentre (c*s*c⁻¹) := by
  apply Subtype.ext
  change (EvenDOriginalEmbeddedFibreR46.normalEquiv
    (EvenDOriginalAmbientFibreR44.normal a) (fullNormal chi) (embedding a chi hchi c)
    (embedding_injective a chi hchi c hcentre houter) (original_normal_image a chi hchi c)
    (EvenDOriginalAmbientFibreR44.normalEquiv a s) : fullAmbient chi)=inner chi (c*s*c⁻¹)
  rw [EvenDOriginalEmbeddedFibreR46.normalEquiv_val]
  exact embedding_inl a chi hchi c s

/-- Independently conjugated branch characters transport to the SAME actual
upper character. No common-upper matching equation is postulated. -/
theorem original_upper_transport :
    pullbackIrr (EvenDOriginalEmbeddedFibreR46.normalEquiv
      (EvenDOriginalAmbientFibreR44.normal a) (fullNormal chi) (embedding a chi hchi c)
      (embedding_injective a chi hchi c hcentre houter)
      (original_normal_image a chi hchi c)).symm
      (EvenDOriginalVirtualMatchedR44.upper a chi)=upper chi hcentre := by
  apply Irr.ext
  intro n
  obtain ⟨m,rfl⟩ := (EvenDOriginalEmbeddedFibreR46.normalEquiv
    (EvenDOriginalAmbientFibreR44.normal a) (fullNormal chi) (embedding a chi hchi c)
    (embedding_injective a chi hchi c hcentre houter)
    (original_normal_image a chi hchi c)).surjective n
  obtain ⟨s,rfl⟩ := (EvenDOriginalAmbientFibreR44.normalEquiv a).surjective m
  simp only [EvenDOriginalVirtualMatchedR44.upper,upper,pullbackIrr_apply,
    MulEquiv.symm_apply_apply]
  rw [original_normal_coordinates chi a hchi c hcentre houter,MulEquiv.symm_apply_apply]
  exact (chi.apply_conj s c).symm

end Feit.EvenDOriginalCommonNormalR46
