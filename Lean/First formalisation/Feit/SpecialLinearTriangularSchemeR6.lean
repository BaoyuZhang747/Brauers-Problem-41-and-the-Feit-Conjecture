import Feit.SpecialLinearTriangularHopfR6
import Feit.GeneralLinearTriangularSchemeR6
import Feit.ImportedAlgebraicGeometryMorphismsClosedImmersionR6

/-! The literal determinant-one weighted triangular group is represented by an affine group
scheme and its actual closed subgroup map into the GL weighted triangular group.
Its points are the original SL matrices, and its image is exactly determinant one. -/

noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.SpecialLinearTriangularSchemeR6
open SpecialLinearTriangularCoordinateR6 SpecialLinearTriangularHopfR6
open SpecialLinearWeightedTriangularR6 SpecialLinearWeightedTriangularR6

universe u
variable (K I : Type u) [CommRing K] [Fintype I] [DecidableEq I] (w : I → ℤ)

abbrev specialGroup : Grp (Over (Spec (CommRingCat.of K))) :=
  (hopfSpec (CommRingCat.of K)).obj (op (CommHopfAlgCat.of K (SpecialRing K I w)))

def inclusion : specialGroup K I w ⟶ GeneralLinearTriangularSchemeR6.triangularScheme K I w :=
  (hopfSpec (CommRingCat.of K)).map (CommHopfAlgCat.ofHom (specialQuotientBialgHom K I w)).op

theorem inclusion_underlying : (inclusion K I w).hom.hom.left=
    Spec.map (CommRingCat.ofHom (specialQuotient K I w).toRingHom) := rfl

theorem inclusion_isClosedImmersion : IsClosedImmersion (inclusion K I w).hom.hom.left := by
  rw [inclusion_underlying]
  exact IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective

def pointEquiv (A : CommAlgCat.{u} K) :
    ((algSpec (CommRingCat.of K)).obj (op A) ⟶ (specialGroup K I w).X) ≃*
      specialTriangularGroup I w A :=
  letI : (algSpec (CommRingCat.of K)).Monoidal :=
    (braidedAlgSpec (R := CommRingCat.of K)).toMonoidal
  ((algSpec.fullyFaithful (R := CommRingCat.of K)).homMulEquiv
    (X := op A) (M := coordinateObject K I w)).symm.trans (pointMulEquiv K I w A)

def coordinatePullback (A : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (specialGroup K I w).X) :
    SpecialRing K I w →ₐ[K] A :=
  ((algSpec.fullyFaithful (R := CommRingCat.of K)).preimage f).unop.hom

theorem pointEquiv_apply (A : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (specialGroup K I w).X) :
    pointEquiv K I w A f=toSpecial K I w (coordinatePullback K I w A f) := rfl

theorem pointEquiv_entry (A : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (specialGroup K I w).X) (i j : I) :
    (pointEquiv K I w A f).val.val i j=coordinatePullback K I w A f
      (specialQuotient K I w (GeneralLinearTriangularCoordinateR6.quotientMap K I w
        (GeneralLinearCoordinateAlgebraR6.entry K I i j))) := by
  rw [pointEquiv_apply,toSpecial_entry]

theorem pointEquiv_symm_underlying (A : CommAlgCat.{u} K) (g : specialTriangularGroup I w A) :
    ((pointEquiv K I w A).symm g).left=
      Spec.map (CommRingCat.ofHom (fromSpecial K I w g).toRingHom) := rfl

theorem coordinatePullback_comp (A B : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (specialGroup K I w).X) (g : A ⟶ B) :
    coordinatePullback K I w B ((algSpec (CommRingCat.of K)).map g.op ≫ f)=
      g.hom.comp (coordinatePullback K I w A f) := by
  unfold coordinatePullback
  rw [Functor.FullyFaithful.preimage_comp,Functor.FullyFaithful.preimage_map]
  rfl

theorem pointEquiv_comp (A B : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (specialGroup K I w).X) (g : A ⟶ B) :
    pointEquiv K I w B ((algSpec (CommRingCat.of K)).map g.op ≫ f)=
      specialMap I w g.hom.toRingHom (pointEquiv K I w A f) := by
  rw [pointEquiv_apply,coordinatePullback_comp,toSpecial_comp,pointEquiv_apply]

theorem inclusion_point (A : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (specialGroup K I w).X) :
    GeneralLinearTriangularSchemeR6.pointEquiv K I w A (f ≫ (inclusion K I w).hom.hom)=
      specialInclusion I w A (pointEquiv K I w A f) := by
  rw [GeneralLinearTriangularSchemeR6.pointEquiv_apply,pointEquiv_apply]
  unfold GeneralLinearTriangularSchemeR6.coordinatePullback
  change GeneralLinearTriangularCoordinateR6.toTriangular K I w
    (((algSpec.fullyFaithful (R := CommRingCat.of K)).preimage
      (f ≫ (algSpec (CommRingCat.of K)).map (CommAlgCat.ofHom (specialQuotient K I w)).op)).unop.hom)=_
  rw [Functor.FullyFaithful.preimage_comp,Functor.FullyFaithful.preimage_map]
  apply Subtype.ext
  exact (toSpecial_toGL K I w (coordinatePullback K I w A f)).symm

theorem factors_iff_determinant (A : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶
      (GeneralLinearTriangularSchemeR6.triangularScheme K I w).X) :
    (∃ g : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (specialGroup K I w).X,
      g ≫ (inclusion K I w).hom.hom=f) ↔
      determinant I w A (GeneralLinearTriangularSchemeR6.pointEquiv K I w A f)=1 := by
  constructor
  · rintro ⟨g,rfl⟩
    rw [inclusion_point]
    exact Units.ext (pointEquiv K I w A g).val.property
  · intro hf
    have hr : GeneralLinearTriangularSchemeR6.pointEquiv K I w A f∈
        (specialInclusion I w A).range := by
      rw [← determinant_ker]
      exact hf
    obtain ⟨s,hs⟩ := hr
    refine ⟨(pointEquiv K I w A).symm s,?_⟩
    apply (GeneralLinearTriangularSchemeR6.pointEquiv K I w A).injective
    rw [inclusion_point,MulEquiv.apply_symm_apply]
    exact hs

end Feit.SpecialLinearTriangularSchemeR6
