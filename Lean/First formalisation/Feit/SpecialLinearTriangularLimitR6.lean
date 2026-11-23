import Feit.SpecialLinearTriangularAmbientR6
import Feit.SpecialLinearCocharacterLimitR6

/-! The same determinant-one triangular subgroup scheme represents precisely
those actual SL matrices whose conjugation by the balanced cocharacter extends
to the affine line. Evaluation at zero is its actual diagonal projection. -/

noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Matrix
open scoped Polynomial BigOperators CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
namespace Feit.SpecialLinearTriangularLimitR6

universe u
variable (K I : Type u) [CommRing K] [Fintype I] [DecidableEq I] (w : I → ℤ)

theorem factors_iff_extension (hw : ∑i,w i=0) (A : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶
      (SpecialLinearCentralizerSchemeR6.specialGroup K I (fun _ => 0)).X) :
    (∃ g : (algSpec (CommRingCat.of K)).obj (op A) ⟶
      (SpecialLinearTriangularSchemeR6.specialGroup K I w).X,
      g ≫ (SpecialLinearTriangularAmbientR6.ambientInclusion K I w).hom.hom=f) ↔
    ∃ h : SpecialLinearGroup I A[X],SpecialLinearGroup.map Polynomial.toLaurent h=
      SpecialLinearCocharacterLimitR6.conjugation I w A hw
        (SpecialLinearAmbientSchemeR6.ambientPointEquiv K I A f) :=
  (SpecialLinearTriangularAmbientR6.factors_iff K I w A f).trans
    (SpecialLinearCocharacterLimitR6.extends_iff I w A hw _).symm

theorem extension_at_zero (A : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶
      (SpecialLinearTriangularSchemeR6.specialGroup K I w).X) :
    SpecialLinearGroup.map (Polynomial.evalRingHom 0)
      (SpecialLinearCocharacterLimitR6.extension I w A
        (SpecialLinearTriangularSchemeR6.pointEquiv K I w A f).val
        (SpecialLinearTriangularSchemeR6.pointEquiv K I w A f).property)=
      (SpecialLinearCentralizerSchemeR6.pointEquiv K I w A
        (f ≫ (SpecialLinearTriangularProjectionSchemeR6.projection K I w).hom.hom)).val := by
  apply SpecialLinearGroup.toGL_injective
  rw [SpecialLinearCocharacterLimitR6.extension_at_zero,
    SpecialLinearTriangularProjectionSchemeR6.projection_point]
  exact (congrArg Subtype.val (SpecialLinearWeightedTriangularR6.projection_toGL I w A
    (SpecialLinearTriangularSchemeR6.pointEquiv K I w A f))).symm

end Feit.SpecialLinearTriangularLimitR6
