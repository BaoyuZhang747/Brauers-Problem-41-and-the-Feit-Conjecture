import Feit.GeneralLinearInnerSchemeR7
import Feit.GeneralLinearCentralizerClosedR6
import Feit.SpecialLinearCentralizerSchemeR6

/-! Actual embedded conjugate centralizers over every base algebra.
The carrier schemes are retained, with inclusion conjugated by the original
base-ring matrix. This does not assert effective rational descent or Levi status. -/

noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Matrix
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.GeneralLinearConjugateCentralizerSchemeR7
open GeneralLinearInnerSchemeR7

universe u
variable (K I : Type u) [CommRing K] [Fintype I] [DecidableEq I]
  (w : I → ℤ) (h : GeneralLinearGroup I K)

def inclusion : GeneralLinearCentralizerSchemeR6.centralizerGroup K I w ⟶
    GeneralLinearAffineGroupR6.generalLinearGroup K I :=
  GeneralLinearCentralizerSchemeR6.inclusion K I w ≫ (schemeIso K I h).hom

def specialInclusion : SpecialLinearCentralizerSchemeR6.specialGroup K I w ⟶
    GeneralLinearAffineGroupR6.generalLinearGroup K I :=
  SpecialLinearCentralizerSchemeR6.inclusion K I w ≫ inclusion K I w h

theorem inclusion_isClosedImmersion : IsClosedImmersion (inclusion K I w h).hom.hom.left := by
  letI := GeneralLinearCentralizerClosedR6.inclusion_isClosedImmersion K I w
  change IsClosedImmersion
    ((GeneralLinearCentralizerSchemeR6.inclusion K I w).hom.hom.left ≫
      (schemeIso K I h).hom.hom.hom.left)
  infer_instance

theorem specialInclusion_isClosedImmersion :
    IsClosedImmersion (specialInclusion K I w h).hom.hom.left := by
  letI := SpecialLinearCentralizerSchemeR6.inclusion_isClosedImmersion K I w
  letI := inclusion_isClosedImmersion K I w h
  change IsClosedImmersion
    ((SpecialLinearCentralizerSchemeR6.inclusion K I w).hom.hom.left ≫
      (inclusion K I w h).hom.hom.left)
  infer_instance

theorem inclusion_point (A : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶
      (GeneralLinearCentralizerSchemeR6.centralizerGroup K I w).X) :
    GeneralLinearAffineGroupR6.pointEquiv K I A (f ≫ (inclusion K I w h).hom.hom) =
      conjugation K I h A (GeneralLinearCentralizerSchemeR6.pointEquiv K I w A f).val := by
  change GeneralLinearAffineGroupR6.pointEquiv K I A
    (f ≫ (GeneralLinearCentralizerSchemeR6.inclusion K I w).hom.hom ≫
      (schemeIso K I h).hom.hom.hom) = _
  rw [← Category.assoc, schemeIso_point, GeneralLinearCentralizerSchemeR6.inclusion_point]

theorem specialInclusion_point (A : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶
      (SpecialLinearCentralizerSchemeR6.specialGroup K I w).X) :
    GeneralLinearAffineGroupR6.pointEquiv K I A (f ≫ (specialInclusion K I w h).hom.hom) =
      conjugation K I h A
        (SpecialLinearGroup.toGL (SpecialLinearCentralizerSchemeR6.pointEquiv K I w A f).val) := by
  change GeneralLinearAffineGroupR6.pointEquiv K I A
    (f ≫ (SpecialLinearCentralizerSchemeR6.inclusion K I w).hom.hom ≫
      (inclusion K I w h).hom.hom) = _
  rw [← Category.assoc, inclusion_point, SpecialLinearCentralizerSchemeR6.inclusion_point]
  rfl

theorem factors_iff (A : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶
      (GeneralLinearAffineGroupR6.generalLinearGroup K I).X) :
    (∃ g : (algSpec (CommRingCat.of K)).obj (op A) ⟶
        (GeneralLinearCentralizerSchemeR6.centralizerGroup K I w).X,
      g ≫ (inclusion K I w h).hom.hom = f) ↔
      (conjugation K I h A).symm (GeneralLinearAffineGroupR6.pointEquiv K I A f) ∈
        GeneralLinearWeightCentralizerR6.centralizer I w A := by
  constructor
  · rintro ⟨g, rfl⟩
    rw [inclusion_point, MulEquiv.symm_apply_apply]
    exact (GeneralLinearCentralizerSchemeR6.pointEquiv K I w A g).property
  · intro hf
    refine ⟨(GeneralLinearCentralizerSchemeR6.pointEquiv K I w A).symm ⟨_, hf⟩, ?_⟩
    apply (GeneralLinearAffineGroupR6.pointEquiv K I A).injective
    rw [inclusion_point, MulEquiv.apply_symm_apply]
    exact MulEquiv.apply_symm_apply _ _

theorem special_factors_iff (A : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶
      (GeneralLinearAffineGroupR6.generalLinearGroup K I).X) :
    (∃ g : (algSpec (CommRingCat.of K)).obj (op A) ⟶
        (SpecialLinearCentralizerSchemeR6.specialGroup K I w).X,
      g ≫ (specialInclusion K I w h).hom.hom = f) ↔
      (conjugation K I h A).symm (GeneralLinearAffineGroupR6.pointEquiv K I A f) ∈
        GeneralLinearWeightCentralizerR6.centralizer I w A ∧
      GeneralLinearGroup.det (GeneralLinearAffineGroupR6.pointEquiv K I A f) = 1 := by
  constructor
  · rintro ⟨g, rfl⟩
    rw [specialInclusion_point, MulEquiv.symm_apply_apply]
    refine ⟨(SpecialLinearCentralizerSchemeR6.pointEquiv K I w A g).property, ?_⟩
    rw [conjugation_apply, map_mul, map_mul, map_inv]
    have hd : GeneralLinearGroup.det (SpecialLinearGroup.toGL
        (SpecialLinearCentralizerSchemeR6.pointEquiv K I w A g).val) = 1 :=
      Units.ext (SpecialLinearCentralizerSchemeR6.pointEquiv K I w A g).val.property
    rw [hd, mul_one, mul_inv_cancel]
  · rintro ⟨hf, hd⟩
    let c : GeneralLinearWeightCentralizerR6.centralizer I w A := ⟨_, hf⟩
    have hc : GeneralLinearCentralizerDeterminantR6.determinant I w A c = 1 := by
      change GeneralLinearGroup.det
        ((baseMatrix K I h A)⁻¹ * GeneralLinearAffineGroupR6.pointEquiv K I A f *
          baseMatrix K I h A) = 1
      rw [map_mul, map_mul, map_inv, hd, mul_one, inv_mul_cancel]
    have hr : c ∈ (GeneralLinearCentralizerDeterminantR6.specialInclusion I w A).range := by
      rw [← GeneralLinearCentralizerDeterminantR6.determinant_ker]
      exact hc
    obtain ⟨s, hs⟩ := hr
    refine ⟨(SpecialLinearCentralizerSchemeR6.pointEquiv K I w A).symm s, ?_⟩
    apply (GeneralLinearAffineGroupR6.pointEquiv K I A).injective
    rw [specialInclusion_point, MulEquiv.apply_symm_apply]
    have he := congrArg Subtype.val hs
    change SpecialLinearGroup.toGL s.val = (conjugation K I h A).symm
      (GeneralLinearAffineGroupR6.pointEquiv K I A f) at he
    rw [he, MulEquiv.apply_symm_apply]

end Feit.GeneralLinearConjugateCentralizerSchemeR7
