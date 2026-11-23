import Feit.GeneralLinearTriangularHopfR6
import Feit.GeneralLinearAffineGroupR6
import Feit.ImportedAlgebraicGeometryMorphismsClosedImmersionR6

/-! The genuine affine group scheme representing the weighted triangular
matrix subgroup, with its literal closed immersion into GL. Its points and
factorization criterion over every commutative base algebra are derived from
the actual coordinate quotient, not supplied by a comparison premise. -/

noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.GeneralLinearTriangularSchemeR6
open GeneralLinearTriangularCoordinateR6 GeneralLinearTriangularHopfR6
open GeneralLinearWeightedTriangularR6

universe u
variable (K I : Type u) [CommRing K] [Fintype I] [DecidableEq I] (w : I → ℤ)

abbrev triangularScheme : Grp (Over (Spec (CommRingCat.of K))) :=
  (hopfSpec (CommRingCat.of K)).obj
    (op (CommHopfAlgCat.of K (TriangularRing K I w)))

def inclusion : triangularScheme K I w ⟶ GeneralLinearAffineGroupR6.generalLinearGroup K I :=
  (hopfSpec (CommRingCat.of K)).map (CommHopfAlgCat.ofHom (quotientBialgHom K I w)).op

theorem inclusion_underlying : (inclusion K I w).hom.hom.left=
    Spec.map (CommRingCat.ofHom (quotientMap K I w).toRingHom) := rfl

def pointEquiv (A : CommAlgCat.{u} K) :
    ((algSpec (CommRingCat.of K)).obj (op A) ⟶ (triangularScheme K I w).X) ≃*
      triangularGroup I w A :=
  letI : (algSpec (CommRingCat.of K)).Monoidal :=
    (braidedAlgSpec (R := CommRingCat.of K)).toMonoidal
  ((algSpec.fullyFaithful (R := CommRingCat.of K)).homMulEquiv
    (X := op A) (M := coordinateObject K I w)).symm.trans
    (pointMulEquiv K I w A)

def coordinatePullback (A : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (triangularScheme K I w).X) :
    TriangularRing K I w →ₐ[K] A :=
  ((algSpec.fullyFaithful (R := CommRingCat.of K)).preimage f).unop.hom

theorem pointEquiv_apply (A : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (triangularScheme K I w).X) :
    pointEquiv K I w A f=toTriangular K I w (coordinatePullback K I w A f) := rfl

theorem pointEquiv_entry (A : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (triangularScheme K I w).X)
    (i j : I) :
    (pointEquiv K I w A f).val i j=
      coordinatePullback K I w A f (quotientMap K I w (GeneralLinearCoordinateAlgebraR6.entry K I i j)) := by
  rw [pointEquiv_apply,toTriangular_entry]

theorem pointEquiv_symm_underlying (A : CommAlgCat.{u} K)
    (g : triangularGroup I w A) :
    ((pointEquiv K I w A).symm g).left=
      Spec.map (CommRingCat.ofHom (fromTriangular K I w g).toRingHom) := rfl

theorem coordinatePullback_comp (A B : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (triangularScheme K I w).X)
    (g : A ⟶ B) :
    coordinatePullback K I w B ((algSpec (CommRingCat.of K)).map g.op ≫ f)=
      g.hom.comp (coordinatePullback K I w A f) := by
  unfold coordinatePullback
  rw [Functor.FullyFaithful.preimage_comp,Functor.FullyFaithful.preimage_map]
  rfl

theorem pointEquiv_comp (A B : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (triangularScheme K I w).X)
    (g : A ⟶ B) :
    pointEquiv K I w B ((algSpec (CommRingCat.of K)).map g.op ≫ f)=
      GeneralLinearWeightedTriangularR6.map I w g.hom.toRingHom (pointEquiv K I w A f) := by
  rw [pointEquiv_apply,coordinatePullback_comp,toTriangular_comp,pointEquiv_apply]

theorem inclusion_point (A : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (triangularScheme K I w).X) :
    GeneralLinearAffineGroupR6.pointEquiv K I A (f ≫ (inclusion K I w).hom.hom)=
      (pointEquiv K I w A f).val := by
  rw [GeneralLinearAffineGroupR6.pointEquiv_apply,pointEquiv_apply]
  unfold GeneralLinearAffineGroupR6.coordinatePullback
  change GeneralLinearCoordinateAlgebraR6.toMatrix K I
    (((algSpec.fullyFaithful (R := CommRingCat.of K)).preimage
      (f ≫ (algSpec (CommRingCat.of K)).map (CommAlgCat.ofHom (quotientMap K I w)).op)).unop.hom)=_
  rw [Functor.FullyFaithful.preimage_comp,Functor.FullyFaithful.preimage_map]
  rfl

/-- A GL point factors through this actual scheme morphism exactly when it
is an actual weighted triangular matrix. -/
theorem factors_iff (A : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶
      (GeneralLinearAffineGroupR6.generalLinearGroup K I).X) :
    (∃ g : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (triangularScheme K I w).X,
      g ≫ (inclusion K I w).hom.hom=f) ↔
      GeneralLinearAffineGroupR6.pointEquiv K I A f∈triangularGroup I w A := by
  constructor
  · rintro ⟨g,rfl⟩
    rw [inclusion_point]
    exact (pointEquiv K I w A g).property
  · intro hf
    refine ⟨(pointEquiv K I w A).symm ⟨GeneralLinearAffineGroupR6.pointEquiv K I A f,hf⟩,?_⟩
    apply (GeneralLinearAffineGroupR6.pointEquiv K I A).injective
    rw [inclusion_point,MulEquiv.apply_symm_apply]

theorem inclusion_isClosedImmersion : IsClosedImmersion (inclusion K I w).hom.hom.left := by
  rw [inclusion_underlying]
  exact IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective

end Feit.GeneralLinearTriangularSchemeR6
