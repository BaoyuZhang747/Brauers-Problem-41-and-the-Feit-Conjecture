import Feit.MatrixSubalgebraSpecialHopfR7
import Feit.MatrixSubalgebraUnitSchemeR7

/-! Actual determinant-one matrix-algebra group structure, retaining the literal inclusion and every test-algebra point. No new mathematical input. -/

noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.MatrixSubalgebraSpecialSchemeR7
open MatrixSubalgebraSpecialCoordinateR7 MatrixSubalgebraSpecialHopfR7
open MatrixSubalgebraSpecialFunctorR7 MatrixSubalgebraSpecialFunctorR7

universe u
variable (F I : Type u) [Field F] [Fintype I] [DecidableEq I] (B : Subalgebra F (Matrix I I F))

abbrev specialGroup : Grp (Over (Spec (CommRingCat.of F))) :=
  (hopfSpec (CommRingCat.of F)).obj (op (CommHopfAlgCat.of F (SpecialRing F I B)))

def inclusion : specialGroup F I B ⟶ MatrixSubalgebraUnitSchemeR7.unitGroup F I B :=
  (hopfSpec (CommRingCat.of F)).map (CommHopfAlgCat.ofHom (specialQuotientBialgHom F I B)).op

theorem inclusion_underlying : (inclusion F I B).hom.hom.left=
    Spec.map (CommRingCat.ofHom (specialQuotient F I B).toRingHom) := rfl

theorem inclusion_isClosedImmersion : IsClosedImmersion (inclusion F I B).hom.hom.left := by
  rw [inclusion_underlying]
  exact IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective

def pointEquiv (A : CommAlgCat.{u} F) :
    ((algSpec (CommRingCat.of F)).obj (op A) ⟶ (specialGroup F I B).X) ≃*
      specialPoints F I B A :=
  letI : (algSpec (CommRingCat.of F)).Monoidal :=
    (braidedAlgSpec (R := CommRingCat.of F)).toMonoidal
  ((algSpec.fullyFaithful (R := CommRingCat.of F)).homMulEquiv
    (X := op A) (M := coordinateObject F I B)).symm.trans (pointMulEquiv F I B A)

def coordinatePullback (A : CommAlgCat.{u} F)
    (f : (algSpec (CommRingCat.of F)).obj (op A) ⟶ (specialGroup F I B).X) :
    SpecialRing F I B →ₐ[F] A :=
  ((algSpec.fullyFaithful (R := CommRingCat.of F)).preimage f).unop.hom

theorem pointEquiv_apply (A : CommAlgCat.{u} F)
    (f : (algSpec (CommRingCat.of F)).obj (op A) ⟶ (specialGroup F I B).X) :
    pointEquiv F I B A f=toSpecial F I B (coordinatePullback F I B A f) := rfl

theorem pointEquiv_entry (A : CommAlgCat.{u} F)
    (f : (algSpec (CommRingCat.of F)).obj (op A) ⟶ (specialGroup F I B).X) (i j : I) :
    (pointEquiv F I B A f).val.val i j=coordinatePullback F I B A f
      (specialQuotient F I B (MatrixSubalgebraUnitCoordinateR7.quotientMap F I B
        (GeneralLinearCoordinateAlgebraR6.entry F I i j))) := by
  rw [pointEquiv_apply,toSpecial_entry]

theorem pointEquiv_symm_underlying (A : CommAlgCat.{u} F) (g : specialPoints F I B A) :
    ((pointEquiv F I B A).symm g).left=
      Spec.map (CommRingCat.ofHom (fromSpecial F I B g).toRingHom) := rfl

theorem coordinatePullback_comp (A C : CommAlgCat.{u} F)
    (f : (algSpec (CommRingCat.of F)).obj (op A) ⟶ (specialGroup F I B).X) (g : A ⟶ C) :
    coordinatePullback F I B C ((algSpec (CommRingCat.of F)).map g.op ≫ f)=
      g.hom.comp (coordinatePullback F I B A f) := by
  unfold coordinatePullback
  rw [Functor.FullyFaithful.preimage_comp,Functor.FullyFaithful.preimage_map]
  rfl

theorem pointEquiv_comp (A C : CommAlgCat.{u} F)
    (f : (algSpec (CommRingCat.of F)).obj (op A) ⟶ (specialGroup F I B).X) (g : A ⟶ C) :
    pointEquiv F I B C ((algSpec (CommRingCat.of F)).map g.op ≫ f)=
      MatrixSubalgebraSpecialFunctorR7.map F I B A C g.hom (pointEquiv F I B A f) := by
  rw [pointEquiv_apply,coordinatePullback_comp,toSpecial_comp,pointEquiv_apply]

theorem inclusion_point (A : CommAlgCat.{u} F)
    (f : (algSpec (CommRingCat.of F)).obj (op A) ⟶ (specialGroup F I B).X) :
    MatrixSubalgebraUnitSchemeR7.pointEquiv F I B A (f ≫ (inclusion F I B).hom.hom)=
      MatrixSubalgebraSpecialFunctorR7.inclusion F I B A (pointEquiv F I B A f) := by
  rw [MatrixSubalgebraUnitSchemeR7.pointEquiv_apply,pointEquiv_apply]
  unfold MatrixSubalgebraUnitSchemeR7.coordinatePullback
  change MatrixSubalgebraUnitCoordinateR7.toPoints F I B
    (((algSpec.fullyFaithful (R := CommRingCat.of F)).preimage
      (f ≫ (algSpec (CommRingCat.of F)).map (CommAlgCat.ofHom (specialQuotient F I B)).op)).unop.hom)=_
  rw [Functor.FullyFaithful.preimage_comp,Functor.FullyFaithful.preimage_map]
  apply Subtype.ext
  exact (toSpecial_toGL F I B (coordinatePullback F I B A f)).symm

theorem factors_iff_determinant (A : CommAlgCat.{u} F)
    (f : (algSpec (CommRingCat.of F)).obj (op A) ⟶
      (MatrixSubalgebraUnitSchemeR7.unitGroup F I B).X) :
    (∃ g : (algSpec (CommRingCat.of F)).obj (op A) ⟶ (specialGroup F I B).X,
      g ≫ (inclusion F I B).hom.hom=f) ↔
      determinant F I B A (MatrixSubalgebraUnitSchemeR7.pointEquiv F I B A f)=1 := by
  constructor
  · rintro ⟨g,rfl⟩
    rw [inclusion_point]
    exact Units.ext (pointEquiv F I B A g).val.property
  · intro hf
    have hr : MatrixSubalgebraUnitSchemeR7.pointEquiv F I B A f∈
        (MatrixSubalgebraSpecialFunctorR7.inclusion F I B A).range := by
      rw [← determinant_ker]
      exact hf
    obtain ⟨s,hs⟩ := hr
    refine ⟨(pointEquiv F I B A).symm s,?_⟩
    apply (MatrixSubalgebraUnitSchemeR7.pointEquiv F I B A).injective
    rw [inclusion_point,MulEquiv.apply_symm_apply]
    exact hs

end Feit.MatrixSubalgebraSpecialSchemeR7
