import Feit.SpecialCentralizerImageLangR7
import Feit.FullProjectiveCentralizerTransportR6

/-! Scalar-compatible, determinant-preserving actual matrix coordinates
carry the full projective-centralizer containment into the literal image
of the determinant-one subgroup. This is a transport lemma only. -/
noncomputable section
namespace Feit.ProjectiveSpecialImageR7
open Matrix GeneralLinearWeightCentralizerR6 SpecialLinearWeightBlocksR6
open FullProjectiveCentralizerR6
variable (I J L : Type*) [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Field L]

theorem full_special_map (w : I→ℤ) (s : GeneralLinearGroup I L)
    (e : GeneralLinearGroup I L≃*GeneralLinearGroup J L)
    (hscalar : ∀ c,e (GeneralLinearGroup.scalar I c)=GeneralLinearGroup.scalar J c)
    (hdet : ∀ a,GeneralLinearGroup.det (e a)=GeneralLinearGroup.det a)
    (hfull : fullCentralizer L I s≤centralizer I w L)
    (g : GeneralLinearGroup J L) (hg : g∈fullCentralizer L J (e s))
    (hd : GeneralLinearGroup.det g=1) :
    g∈(specialCentralizer I w L).map (e.toMonoidHom.comp SpecialLinearGroup.toGL) := by
  have ha : e.symm g∈fullCentralizer L I s :=
    (FullProjectiveCentralizerTransportR6.equiv_mem e (MulEquiv.refl Lˣ) hscalar s _).mp
      (by simpa only [MulEquiv.apply_symm_apply] using hg)
  have had : GeneralLinearGroup.det (e.symm g)=1 := by
    rw [←hdet, MulEquiv.apply_symm_apply]
    exact hd
  have hm : e.symm g∈SpecialCentralizerImageLangR7.image I w L := by
    rw [SpecialCentralizerImageLangR7.image_eq]
    exact ⟨hfull ha,had⟩
  obtain ⟨u,hu,he⟩ := hm
  refine ⟨u,hu,?_⟩
  change e (SpecialLinearGroup.toGL u)=g
  rw [he,MulEquiv.apply_symm_apply]

end Feit.ProjectiveSpecialImageR7
