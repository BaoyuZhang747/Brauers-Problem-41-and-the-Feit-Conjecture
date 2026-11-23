import Feit.MatrixSubalgebraUnitHopfR7
import Feit.GeneralLinearAffineGroupR6
import Feit.ImportedAlgebraicGeometryMorphismsClosedImmersionR6

/-! The actual affine F-group scheme of units in a concrete matrix algebra,
as a closed subgroup of the original GL. The point characterization is on
every commutative F-algebra, not inferred from rational points. -/

noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.MatrixSubalgebraUnitSchemeR7
open MatrixSubalgebraUnitCoordinateR7 MatrixSubalgebraUnitHopfR7

universe u
variable (F I : Type u) [Field F] [Fintype I] [DecidableEq I]
  (B : Subalgebra F (Matrix I I F))

abbrev unitGroup : Grp (Over (Spec (CommRingCat.of F))) :=
  (hopfSpec (CommRingCat.of F)).obj
    (op (CommHopfAlgCat.of F (UnitRing F I B)))

def inclusion : unitGroup F I B ⟶ GeneralLinearAffineGroupR6.generalLinearGroup F I :=
  (hopfSpec (CommRingCat.of F)).map (CommHopfAlgCat.ofHom (quotientBialgHom F I B)).op

theorem inclusion_underlying : (inclusion F I B).hom.hom.left=
    Spec.map (CommRingCat.ofHom (quotientMap F I B).toRingHom) := rfl

theorem inclusion_isClosedImmersion : IsClosedImmersion (inclusion F I B).hom.hom.left := by
  rw [inclusion_underlying]
  exact IsClosedImmersion.spec_of_surjective _ (quotientMap_surjective F I B)

def pointEquiv (A : CommAlgCat.{u} F) :
    ((algSpec (CommRingCat.of F)).obj (op A) ⟶ (unitGroup F I B).X) ≃*
      MatrixSubalgebraUnitFunctorR7.points F A I B :=
  letI : (algSpec (CommRingCat.of F)).Monoidal :=
    (braidedAlgSpec (R := CommRingCat.of F)).toMonoidal
  ((algSpec.fullyFaithful (R := CommRingCat.of F)).homMulEquiv
    (X := op A) (M := coordinateObject F I B)).symm.trans
    (pointMulEquiv F I B A)

def coordinatePullback (A : CommAlgCat.{u} F)
    (f : (algSpec (CommRingCat.of F)).obj (op A) ⟶ (unitGroup F I B).X) :
    UnitRing F I B →ₐ[F] A :=
  ((algSpec.fullyFaithful (R := CommRingCat.of F)).preimage f).unop.hom

theorem pointEquiv_apply (A : CommAlgCat.{u} F)
    (f : (algSpec (CommRingCat.of F)).obj (op A) ⟶ (unitGroup F I B).X) :
    pointEquiv F I B A f=toPoints F I B (coordinatePullback F I B A f) := rfl

theorem pointEquiv_symm_underlying (A : CommAlgCat.{u} F)
    (g : MatrixSubalgebraUnitFunctorR7.points F A I B) :
    ((pointEquiv F I B A).symm g).left=
      Spec.map (CommRingCat.ofHom (fromPoints F I B g).toRingHom) := rfl

theorem coordinatePullback_comp (A C : CommAlgCat.{u} F)
    (f : (algSpec (CommRingCat.of F)).obj (op A) ⟶ (unitGroup F I B).X)
    (g : A ⟶ C) :
    coordinatePullback F I B C ((algSpec (CommRingCat.of F)).map g.op ≫ f)=
      g.hom.comp (coordinatePullback F I B A f) := by
  unfold coordinatePullback
  rw [Functor.FullyFaithful.preimage_comp,Functor.FullyFaithful.preimage_map]
  rfl

theorem pointEquiv_comp (A C : CommAlgCat.{u} F)
    (f : (algSpec (CommRingCat.of F)).obj (op A) ⟶ (unitGroup F I B).X)
    (g : A ⟶ C) :
    pointEquiv F I B C ((algSpec (CommRingCat.of F)).map g.op ≫ f)=
      MatrixSubalgebraUnitFunctorR7.pointsMap F A I B C g.hom (pointEquiv F I B A f) := by
  rw [pointEquiv_apply,coordinatePullback_comp,toPoints_comp,pointEquiv_apply]

theorem inclusion_point (A : CommAlgCat.{u} F)
    (f : (algSpec (CommRingCat.of F)).obj (op A) ⟶ (unitGroup F I B).X) :
    GeneralLinearAffineGroupR6.pointEquiv F I A (f ≫ (inclusion F I B).hom.hom)=
      (pointEquiv F I B A f).val := by
  rw [GeneralLinearAffineGroupR6.pointEquiv_apply,pointEquiv_apply]
  unfold GeneralLinearAffineGroupR6.coordinatePullback
  change GeneralLinearCoordinateAlgebraR6.toMatrix F I
    (((algSpec.fullyFaithful (R := CommRingCat.of F)).preimage
      (f ≫ (algSpec (CommRingCat.of F)).map (CommAlgCat.ofHom (quotientMap F I B)).op)).unop.hom)=_
  rw [Functor.FullyFaithful.preimage_comp,Functor.FullyFaithful.preimage_map]
  rfl

theorem factors_iff (A : CommAlgCat.{u} F)
    (f : (algSpec (CommRingCat.of F)).obj (op A) ⟶
      (GeneralLinearAffineGroupR6.generalLinearGroup F I).X) :
    (∃ g : (algSpec (CommRingCat.of F)).obj (op A) ⟶ (unitGroup F I B).X,
      g ≫ (inclusion F I B).hom.hom=f) ↔
      GeneralLinearAffineGroupR6.pointEquiv F I A f ∈ MatrixSubalgebraUnitFunctorR7.points F A I B := by
  constructor
  · rintro ⟨g,rfl⟩
    rw [inclusion_point]
    exact (pointEquiv F I B A g).property
  · intro hf
    refine ⟨(pointEquiv F I B A).symm ⟨GeneralLinearAffineGroupR6.pointEquiv F I A f,hf⟩,?_⟩
    apply (GeneralLinearAffineGroupR6.pointEquiv F I A).injective
    rw [inclusion_point,MulEquiv.apply_symm_apply]

end Feit.MatrixSubalgebraUnitSchemeR7
