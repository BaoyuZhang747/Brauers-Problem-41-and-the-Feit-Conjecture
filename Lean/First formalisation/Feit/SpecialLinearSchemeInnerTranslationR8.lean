import Feit.AlgebraicSchemeBasePointsR8
import Feit.SchemeGroupTranslationsR8
import Feit.SpecialLinearInnerGraphSchemePointsR8

/-! Literal equality between matrix inner conjugation and two-sided
translation on the represented SL group scheme. Base extension is
calculated on every commutative algebra; no density of field points is
used. This supplies the concrete ambient identity for the normal
restriction of the Lang fibre-product action. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Matrix
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.SpecialLinearSchemeInnerTranslationR8
open AlgebraicSchemeActionR8 SpecialLinearAmbientSchemeR6
open SpecialLinearCentralizerSchemeR6 SpecialLinearCentralizerCoordinateR6
open SpecialLinearInnerGraphSchemeR8
variable (K I : Type) [Field K] [Fintype I] [DecidableEq I]
local notation "G" => specialGroup K I (fun _=>0)

def point : SpecialLinearGroup I K →* (base K ⟶ (G).X) :=
  (AlgebraicSchemeBasePointsR8.pointEquiv K G).toMonoidHom.comp
    (ambientPointEquiv K I (CommAlgCat.of K K)).symm.toMonoidHom

theorem base_map (A : CommAlgCat K) :
    baseMap K ((algSpec (CommRingCat.of K)).obj (op A)) ≫
      (AlgebraicSchemeBasePointsR8.baseIso K).hom=
      (algSpec (CommRingCat.of K)).map (CommAlgCat.ofHom (Algebra.ofId K A)).op := by
  apply Over.OverMorphism.ext
  change Spec.map (CommRingCat.ofHom (algebraMap K A)) ≫ (𝟙 _)=_
  exact Category.comp_id _

theorem point_base_change (A : CommAlgCat K) (h : SpecialLinearGroup I K) :
    ambientPointEquiv K I A
      (baseMap K ((algSpec (CommRingCat.of K)).obj (op A)) ≫ point K I h)=
      SpecialLinearGroup.map (algebraMap K A) h := by
  change ambientPointEquiv K I A
    (baseMap K ((algSpec (CommRingCat.of K)).obj (op A)) ≫
      ((AlgebraicSchemeBasePointsR8.baseIso K).hom ≫
        (ambientPointEquiv K I (CommAlgCat.of K K)).symm h))=_
  rw [←Category.assoc,base_map]
  change (pointEquiv K I (fun _=>0) A
    ((algSpec (CommRingCat.of K)).map (CommAlgCat.ofHom (Algebra.ofId K A)).op ≫
      (ambientPointEquiv K I (CommAlgCat.of K K)).symm h)).val=_
  rw [pointEquiv_comp]
  change SpecialLinearGroup.map (algebraMap K A)
    (ambientPointEquiv K I (CommAlgCat.of K K)
      ((ambientPointEquiv K I (CommAlgCat.of K K)).symm h))=_
  rw [MulEquiv.apply_symm_apply]

theorem inner_translation (h : SpecialLinearGroup I K) :
    (innerHom K I (SpecialLinearGroup.toGL h)).hom.hom.hom=
      SchemeGroupTranslationsR8.translate K G (point K I h) (point K I h) := by
  have hall (A : CommAlgCat K)
      (x : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (G).X) :
      ambientPointEquiv K I A (x ≫ (innerHom K I (SpecialLinearGroup.toGL h)).hom.hom.hom)=
        ambientPointEquiv K I A
          (x ≫ SchemeGroupTranslationsR8.translate K G (point K I h) (point K I h)) := by
    change ambientPointEquiv K I A
      (x ≫ (SpecialLinearInnerSchemeR8.schemeIso K I (SpecialLinearGroup.toGL h)).hom.hom.hom)=_
    rw [SpecialLinearInnerGraphSchemeR8.inner_point,SchemeGroupTranslationsR8.translate_point,
      map_mul,map_mul,map_inv,point_base_change]
    apply SpecialLinearGroup.toGL_injective
    rw [SpecialLinearConjugateCoordinatesR7.conjugation_toGL,map_mul,map_mul,map_inv]
    have hm := SpecialLinearConjugateCoordinatesR7.toGL_map I K (algebraMap K A) h
    change SpecialLinearGroup.toGL (SpecialLinearGroup.map (algebraMap K A) h)=
      GeneralLinearInnerSchemeR7.baseMatrix K I (SpecialLinearGroup.toGL h) A at hm
    rw [hm]
  let A := CommAlgCat.of K (SpecialRing K I (fun _=>0))
  have he := (ambientPointEquiv K I A).injective (hall A (𝟙 (G).X))
  exact (Category.id_comp _).symm.trans (he.trans (Category.id_comp _))

end Feit.SpecialLinearSchemeInnerTranslationR8
