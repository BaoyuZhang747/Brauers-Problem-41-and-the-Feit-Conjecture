import Feit.SpecialLinearInnerSchemeR8
import Feit.SpecialLinearAmbientSchemeR6

/-! The actual source weight centralizer, embedded into ambient SL by the
same base-ring conjugator. The source scheme is retained; its new closed
inclusion has precisely the conjugated point image over every base algebra. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Matrix
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Feit.SpecialLinearConjugateAmbientSchemeR8
open SpecialLinearCentralizerSchemeR6 SpecialLinearAmbientSchemeR6
open SpecialLinearWeightBlocksR6 GeneralLinearInnerSchemeR7
universe u
variable (K I : Type u) [CommRing K] [Fintype I] [DecidableEq I]
  (w : I → ℤ) (C : GeneralLinearGroup I K)

def inclusion : specialGroup K I w ⟶ specialGroup K I (fun _=>0) :=
  ambientInclusion K I w ≫ (SpecialLinearInnerSchemeR8.schemeIso K I C).hom

theorem inclusion_hom : (inclusion K I w C).hom.hom=
    (ambientInclusion K I w).hom.hom ≫
      (SpecialLinearInnerSchemeR8.schemeIso K I C).hom.hom.hom := rfl

theorem inclusion_isClosedImmersion : IsClosedImmersion (inclusion K I w C).hom.hom.left := by
  letI := ambientInclusion_isClosedImmersion K I w
  change IsClosedImmersion ((ambientInclusion K I w).hom.hom.left ≫
    (SpecialLinearInnerSchemeR8.schemeIso K I C).hom.hom.hom.left)
  infer_instance

theorem inner_point (A : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (specialGroup K I (fun _=>0)).X) :
    ambientPointEquiv K I A
      (f ≫ (SpecialLinearInnerSchemeR8.schemeIso K I C).hom.hom.hom)=
      SpecialLinearConjugateCoordinatesR7.conjugation I A (baseMatrix K I C A)
        (ambientPointEquiv K I A f) := by
  apply SpecialLinearGroup.toGL_injective
  rw [SpecialLinearConjugateCoordinatesR7.conjugation_toGL]
  exact SpecialLinearInnerSchemeR8.schemeIso_point_toGL K I C A f

theorem inclusion_point (A : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (specialGroup K I w).X) :
    ambientPointEquiv K I A (f ≫ (inclusion K I w C).hom.hom)=
      SpecialLinearConjugateCoordinatesR7.conjugation I A (baseMatrix K I C A)
        (pointEquiv K I w A f).val := by
  rw [inclusion_hom,←Category.assoc,inner_point,ambientPointEquiv_inclusion]

theorem inclusion_point_toGL (A : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (specialGroup K I w).X) :
    SpecialLinearGroup.toGL (ambientPointEquiv K I A (f ≫ (inclusion K I w C).hom.hom))=
      baseMatrix K I C A*SpecialLinearGroup.toGL (pointEquiv K I w A f).val*
        (baseMatrix K I C A)⁻¹ := by
  rw [inclusion_point,SpecialLinearConjugateCoordinatesR7.conjugation_toGL]

theorem factors_iff (A : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (specialGroup K I (fun _=>0)).X) :
    (∃ g : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (specialGroup K I w).X,
      g ≫ (inclusion K I w C).hom.hom=f) ↔
      (SpecialLinearConjugateCoordinatesR7.conjugation I A (baseMatrix K I C A)).symm
        (ambientPointEquiv K I A f)∈specialCentralizer I w A := by
  constructor
  · rintro ⟨g,rfl⟩
    rw [inclusion_point,MulEquiv.symm_apply_apply]
    exact (pointEquiv K I w A g).property
  · intro hf
    refine ⟨(pointEquiv K I w A).symm ⟨_,hf⟩,?_⟩
    apply (ambientPointEquiv K I A).injective
    rw [inclusion_point,MulEquiv.apply_symm_apply]
    exact MulEquiv.apply_symm_apply _ _

theorem inclusion_not_isIso (h : specialCentralizer I w K≠⊤) :
    ¬IsIso (inclusion K I w C).hom.hom := by
  intro hi
  letI := hi
  apply h
  apply top_unique
  intro s _
  let A:=CommAlgCat.of K K
  let f:=(ambientPointEquiv K I A).symm
    (SpecialLinearConjugateCoordinatesR7.conjugation I K (baseMatrix K I C K) s)
  have hf : ∃ g : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (specialGroup K I w).X,
      g ≫ (inclusion K I w C).hom.hom=f :=
    ⟨f ≫ inv (inclusion K I w C).hom.hom,by simp⟩
  have hs := (factors_iff K I w C A f).mp hf
  simpa only [f,A,MulEquiv.apply_symm_apply,MulEquiv.symm_apply_apply] using hs

end Feit.SpecialLinearConjugateAmbientSchemeR8
