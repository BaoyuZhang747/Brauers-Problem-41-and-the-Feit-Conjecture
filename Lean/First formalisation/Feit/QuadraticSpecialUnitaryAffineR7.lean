import Feit.QuadraticUnitarySubalgebraSpecialSchemeR7
import Feit.QuadraticUnitarySubalgebraTopR7

/-! The concrete special unitary F-group, obtained from the determinant-one
quotient with the full matrix algebra. Its points on every F-algebra are the
actual tensor SU matrices, and its inclusion in GU is closed. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj TensorProduct
set_option backward.isDefEq.respectTransparency false
namespace Feit.QuadraticSpecialUnitaryAffineR7

universe u
variable (I F K : Type u) [Fintype I] [DecidableEq I]
  [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K=2)

abbrev group : Grp (Over (Spec (CommRingCat.of F))) :=
  QuadraticUnitarySubalgebraSpecialSchemeR7.group I F K hquad ⊤

def inclusion : group I F K hquad ⟶ QuadraticUnitaryAffineR7.group I F K hquad :=
  QuadraticUnitarySubalgebraSpecialSchemeR7.inclusion I F K hquad ⊤ ≫
    QuadraticUnitarySubalgebraSchemeR7.inclusion I F K hquad ⊤

theorem inclusion_isClosedImmersion : IsClosedImmersion (inclusion I F K hquad).hom.hom.left := by
  letI := QuadraticUnitarySubalgebraSpecialSchemeR7.inclusion_isClosedImmersion I F K hquad ⊤
  letI := QuadraticUnitarySubalgebraSchemeR7.inclusion_isClosedImmersion I F K hquad ⊤
  change IsClosedImmersion
    ((QuadraticUnitarySubalgebraSpecialSchemeR7.inclusion I F K hquad ⊤).hom.hom.left ≫
      (QuadraticUnitarySubalgebraSchemeR7.inclusion I F K hquad ⊤).hom.hom.left)
  infer_instance

def pointEquiv (A : CommAlgCat.{u} F) :
    ((algSpec (CommRingCat.of F)).obj (op A) ⟶ (group I F K hquad).X) ≃*
      QuadraticSplitUnitaryCoordinatesR7.special I F K hquad A :=
  (QuadraticUnitarySubalgebraSpecialSchemeR7.pointEquiv I F K hquad ⊤ A).trans
    (QuadraticUnitarySubalgebraTopR7.specialPointEquiv I F K hquad A)

theorem pointEquiv_apply (A : CommAlgCat.{u} F)
    (f : (algSpec (CommRingCat.of F)).obj (op A) ⟶ (group I F K hquad).X) :
    pointEquiv I F K hquad A f=
      (QuadraticUnitarySubalgebraSpecialSchemeR7.pointEquiv I F K hquad ⊤ A f).val := rfl

theorem pointEquiv_comp (A B : CommAlgCat.{u} F)
    (f : (algSpec (CommRingCat.of F)).obj (op A) ⟶ (group I F K hquad).X)
    (g : A ⟶ B) :
    pointEquiv I F K hquad B ((algSpec (CommRingCat.of F)).map g.op ≫ f)=
      QuadraticSplitUnitaryCoordinatesR7.specialMap I F K hquad F A B g.hom
        (pointEquiv I F K hquad A f) := by
  rw [pointEquiv_apply,QuadraticUnitarySubalgebraSpecialSchemeR7.pointEquiv_comp]
  rfl

theorem inclusion_point (A : CommAlgCat.{u} F)
    (f : (algSpec (CommRingCat.of F)).obj (op A) ⟶ (group I F K hquad).X) :
    QuadraticUnitaryAffineR7.pointEquiv I F K hquad A
      (f ≫ (inclusion I F K hquad).hom.hom)=(pointEquiv I F K hquad A f).val := by
  change QuadraticUnitaryAffineR7.pointEquiv I F K hquad A
    ((f ≫ (QuadraticUnitarySubalgebraSpecialSchemeR7.inclusion I F K hquad ⊤).hom.hom) ≫
      (QuadraticUnitarySubalgebraSchemeR7.inclusion I F K hquad ⊤).hom.hom)=_
  rw [QuadraticUnitarySubalgebraSchemeR7.inclusion_point,
    QuadraticUnitarySubalgebraSpecialSchemeR7.inclusion_point]
  rfl

theorem factors_iff (A : CommAlgCat.{u} F)
    (f : (algSpec (CommRingCat.of F)).obj (op A) ⟶ (QuadraticUnitaryAffineR7.group I F K hquad).X) :
    (∃ g : (algSpec (CommRingCat.of F)).obj (op A) ⟶ (group I F K hquad).X,
      g ≫ (inclusion I F K hquad).hom.hom=f) ↔
      Matrix.GeneralLinearGroup.det (QuadraticUnitaryAffineR7.pointEquiv I F K hquad A f).val=1 := by
  constructor
  · rintro ⟨g,rfl⟩
    rw [inclusion_point]
    exact (pointEquiv I F K hquad A g).property
  · intro hf
    let x : QuadraticSplitUnitaryCoordinatesR7.special I F K hquad A :=
      ⟨QuadraticUnitaryAffineR7.pointEquiv I F K hquad A f,hf⟩
    refine ⟨(pointEquiv I F K hquad A).symm x,?_⟩
    apply (QuadraticUnitaryAffineR7.pointEquiv I F K hquad A).injective
    rw [inclusion_point,MulEquiv.apply_symm_apply]

end Feit.QuadraticSpecialUnitaryAffineR7
