import Feit.SpecialLinearStrictAffineR6
import Feit.SpecialLinearTriangularLimitR6

/-! The same represented strict kernel is exactly the cocharacter identity-limit
functor on every base algebra: conjugation extends to the affine line and its
value at zero is the identity. No radical maximality or Levi input is used. -/

noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Matrix
open scoped Polynomial BigOperators CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.SpecialLinearStrictLimitR6

universe u
variable (K I : Type u) [CommRing K] [Fintype I] [DecidableEq I] (w : I → ℤ)

private theorem extension_unique (A : Type u) [CommRing A] (hw : ∑i,w i=0)
    (g : SpecialLinearWeightedTriangularR6.specialTriangularGroup I w A)
    (h : SpecialLinearGroup I A[X])
    (hh : SpecialLinearGroup.map Polynomial.toLaurent h=
      SpecialLinearCocharacterLimitR6.conjugation I w A hw g.val) :
    h=SpecialLinearCocharacterLimitR6.extension I w A g.val g.property := by
  apply Subtype.ext
  apply GeneralLinearCocharacterLimitR6.matrix_toLaurent_injective I A
  exact congrArg Subtype.val (hh.trans
    (SpecialLinearCocharacterLimitR6.extension_map I w A hw g.val g.property).symm)

theorem extension_zero_iff (A : Type u) [CommRing A]
    (g : SpecialLinearWeightedTriangularR6.specialTriangularGroup I w A) :
    SpecialLinearGroup.map (Polynomial.evalRingHom 0)
      (SpecialLinearCocharacterLimitR6.extension I w A g.val g.property)=1 ↔
        g∈SpecialLinearWeightedTriangularR6.strictKernel I w A := by
  have he : SpecialLinearGroup.map (Polynomial.evalRingHom 0)
      (SpecialLinearCocharacterLimitR6.extension I w A g.val g.property)=
      (SpecialLinearWeightedTriangularR6.projection I w A g).val := by
    apply SpecialLinearGroup.toGL_injective
    rw [SpecialLinearCocharacterLimitR6.extension_at_zero]
    exact (congrArg Subtype.val
      (SpecialLinearWeightedTriangularR6.projection_toGL I w A g)).symm
  rw [he]
  change (SpecialLinearWeightedTriangularR6.projection I w A g).val=1 ↔
    SpecialLinearWeightedTriangularR6.projection I w A g=1
  exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩

theorem factors_iff_identity_extension (hw : ∑i,w i=0) (A : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶
      (SpecialLinearTriangularSchemeR6.specialGroup K I w).X) :
    (∃ g : (algSpec (CommRingCat.of K)).obj (op A) ⟶
      (SpecialLinearStrictSchemeR6.kernelGroup K I w).X,
      g ≫ (SpecialLinearStrictSchemeR6.inclusion K I w).hom.hom=f) ↔
    ∃ h : SpecialLinearGroup I A[X],
      SpecialLinearGroup.map Polynomial.toLaurent h=
        SpecialLinearCocharacterLimitR6.conjugation I w A hw
          (SpecialLinearTriangularSchemeR6.pointEquiv K I w A f).val ∧
      SpecialLinearGroup.map (Polynomial.evalRingHom 0) h=1 := by
  rw [SpecialLinearStrictSchemeR6.factors_iff]
  constructor
  · intro hf
    refine ⟨SpecialLinearCocharacterLimitR6.extension I w A
      (SpecialLinearTriangularSchemeR6.pointEquiv K I w A f).val
      (SpecialLinearTriangularSchemeR6.pointEquiv K I w A f).property,
      SpecialLinearCocharacterLimitR6.extension_map I w A hw _ _,?_⟩
    exact (extension_zero_iff I w A _).mpr hf
  · rintro ⟨h,hh,hzero⟩
    rw [extension_unique I w A hw _ h hh] at hzero
    exact (extension_zero_iff I w A _).mp hzero

def ambientInclusion : SpecialLinearStrictSchemeR6.kernelGroup K I w ⟶
    SpecialLinearCentralizerSchemeR6.specialGroup K I (fun _ => 0) :=
  SpecialLinearStrictSchemeR6.inclusion K I w ≫
    SpecialLinearTriangularAmbientR6.ambientInclusion K I w

theorem ambientInclusion_point (A : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶
      (SpecialLinearStrictSchemeR6.kernelGroup K I w).X) :
    SpecialLinearAmbientSchemeR6.ambientPointEquiv K I A
      (f ≫ (ambientInclusion K I w).hom.hom)=
      (SpecialLinearStrictSchemeR6.pointEquiv K I w A f).val.val := by
  change SpecialLinearAmbientSchemeR6.ambientPointEquiv K I A
    (f ≫ (SpecialLinearStrictSchemeR6.inclusion K I w).hom.hom ≫
      (SpecialLinearTriangularAmbientR6.ambientInclusion K I w).hom.hom)=_
  rw [← Category.assoc,SpecialLinearTriangularAmbientR6.ambientPointEquiv_inclusion,
    SpecialLinearStrictSchemeR6.inclusion_point]

theorem ambientInclusion_isClosedImmersion :
    IsClosedImmersion (ambientInclusion K I w).hom.hom.left := by
  let := SpecialLinearStrictSchemeR6.inclusion_isClosedImmersion K I w
  let := SpecialLinearTriangularAmbientR6.ambientInclusion_isClosedImmersion K I w
  change IsClosedImmersion
    ((SpecialLinearStrictSchemeR6.inclusion K I w).hom.hom.left ≫
      (SpecialLinearTriangularAmbientR6.ambientInclusion K I w).hom.hom.left)
  infer_instance

set_option maxHeartbeats 800000 in
theorem ambient_factors_iff_identity_extension (hw : ∑i,w i=0) (A : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶
      (SpecialLinearCentralizerSchemeR6.specialGroup K I (fun _ => 0)).X) :
    (∃ g : (algSpec (CommRingCat.of K)).obj (op A) ⟶
      (SpecialLinearStrictSchemeR6.kernelGroup K I w).X,
      g ≫ (ambientInclusion K I w).hom.hom=f) ↔
    ∃ h : SpecialLinearGroup I A[X],
      SpecialLinearGroup.map Polynomial.toLaurent h=
        SpecialLinearCocharacterLimitR6.conjugation I w A hw
          (SpecialLinearAmbientSchemeR6.ambientPointEquiv K I A f) ∧
      SpecialLinearGroup.map (Polynomial.evalRingHom 0) h=1 := by
  constructor
  · rintro ⟨g,rfl⟩
    have hfac : ∃ u : (algSpec (CommRingCat.of K)).obj (op A) ⟶
        (SpecialLinearStrictSchemeR6.kernelGroup K I w).X,
        u ≫ (SpecialLinearStrictSchemeR6.inclusion K I w).hom.hom=
          g ≫ (SpecialLinearStrictSchemeR6.inclusion K I w).hom.hom := ⟨g,rfl⟩
    obtain ⟨h,hh,hzero⟩ := (factors_iff_identity_extension K I w hw A _).mp hfac
    refine ⟨h,?_,hzero⟩
    rw [ambientInclusion_point]
    exact hh.trans (congrArg (SpecialLinearCocharacterLimitR6.conjugation I w A hw)
      (congrArg Subtype.val (SpecialLinearStrictSchemeR6.inclusion_point K I w A g)))
  · rintro ⟨h,hh,hzero⟩
    obtain ⟨g,hg⟩ := (SpecialLinearTriangularLimitR6.factors_iff_extension K I w hw A f).mpr
      ⟨h,hh⟩
    have he := congrArg (SpecialLinearAmbientSchemeR6.ambientPointEquiv K I A) hg
    rw [SpecialLinearTriangularAmbientR6.ambientPointEquiv_inclusion] at he
    obtain ⟨u,hu⟩ := (factors_iff_identity_extension K I w hw A g).mpr
      ⟨h,by rw [he];exact hh,hzero⟩
    refine ⟨u,?_⟩
    change u ≫ (SpecialLinearStrictSchemeR6.inclusion K I w).hom.hom ≫
      (SpecialLinearTriangularAmbientR6.ambientInclusion K I w).hom.hom=f
    rw [← Category.assoc,hu,hg]

end Feit.SpecialLinearStrictLimitR6
