import Feit.SpecialWeightCentralizerLangR7
import Feit.LangInnerTwistSurjectivityR6

/-! The literal image of the SAME special weight centralizer in ambient GL.
Its action and Lang maps are transported through the actual SL inclusion,
retaining every matrix entry and the already proved determinant correction. -/
noncomputable section
namespace Feit.SpecialCentralizerImageLangR7
open Matrix GeneralLinearWeightCentralizerR6 SpecialLinearWeightBlocksR6
open SpecialWeightCentralizerLangR7 WeightCentralizerFrobeniusPowerR6
variable (I : Type*) [Fintype I] [DecidableEq I] (w : I→ℤ) (L : Type*) [Field L]

def image : Subgroup (GeneralLinearGroup I L) :=
  (specialCentralizer I w L).map SpecialLinearGroup.toGL

def imageEquiv : specialCentralizer I w L ≃* image I w L :=
  (specialCentralizer I w L).equivMapOfInjective SpecialLinearGroup.toGL
    SpecialLinearGroup.toGL_injective

theorem imageEquiv_val (g : specialCentralizer I w L) :
    (imageEquiv I w L g).val=SpecialLinearGroup.toGL g.val := rfl

theorem image_le_det_ker : image I w L≤GeneralLinearGroup.det.ker := by
  rintro g ⟨s,hs,rfl⟩
  exact Units.ext s.property

theorem image_eq : image I w L=centralizer I w L ⊓ GeneralLinearGroup.det.ker := by
  ext g
  constructor
  · rintro ⟨s,hs,rfl⟩
    exact ⟨hs,Units.ext s.property⟩
  · rintro ⟨hc,hd⟩
    let s : SpecialLinearGroup I L := ⟨g.val,congrArg Units.val hd⟩
    have hs : SpecialLinearGroup.toGL s=g := Units.ext rfl
    refine ⟨s,?_,hs⟩
    change SpecialLinearGroup.toGL s∈centralizer I w L
    rw [hs]
    exact hc

def imageAction (a : MulAut (specialCentralizer I w L)) : MulAut (image I w L) :=
  ((imageEquiv I w L).symm.trans a).trans (imageEquiv I w L)

theorem imageAction_equiv (a : MulAut (specialCentralizer I w L))
    (g : specialCentralizer I w L) :
    imageAction I w L a (imageEquiv I w L g)=imageEquiv I w L (a g) := by
  simp only [imageAction,MulEquiv.trans_apply,MulEquiv.symm_apply_apply]

theorem imageAction_lang (a : MulAut (specialCentralizer I w L))
    (hLang : Function.Surjective (fun x : specialCentralizer I w L => x⁻¹*a x)) :
    Function.Surjective (fun x : image I w L => x⁻¹*imageAction I w L a x) :=
  (LangInnerTwistSurjectivityR6.surjective_iff (imageAction I w L a) a
    (imageEquiv I w L) (imageAction_equiv I w L a)).mpr hLang

theorem action_square (e : Equiv.Perm I)
    (he : ∀ i j,w (e i)=w (e j) ↔ w i=w j)
    (b : Bool) (f : L≃+*L) (g : image I w L) :
    (imageAction I w L (specialAction I w L e he b f) g).val=
      ambient I L e b f g.val := by
  obtain ⟨s,rfl⟩ := (imageEquiv I w L).surjective g
  rw [imageAction_equiv,imageEquiv_val,imageEquiv_val]
  exact specialAmbient_toGL I L e b f s.val

end Feit.SpecialCentralizerImageLangR7
