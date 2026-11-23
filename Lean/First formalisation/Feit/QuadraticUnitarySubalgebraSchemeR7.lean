import Feit.QuadraticUnitarySubalgebraHopfR7
import Feit.QuadraticUnitaryAffineR7
import Feit.ImportedAlgebraicGeometryMorphismsClosedImmersionR6

/-! The actual lower unitary group of a K-matrix subalgebra is a closed
F-subgroup of the constructed ambient unitary F-group. Its exact all-algebra
factorization criterion retains both matrix and inverse membership. This is
not a geometric Levi recognition or a claim of properness. -/

noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.QuadraticUnitarySubalgebraSchemeR7
open QuadraticUnitarySubalgebraCoordinateR7 QuadraticUnitarySubalgebraHopfR7

universe u
variable (I F K : Type u) [Fintype I] [DecidableEq I]
  [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2) (E : Subalgebra K (Matrix I I K))

abbrev group : Grp (Over (Spec (CommRingCat.of F))) :=
  (hopfSpec (CommRingCat.of F)).obj
    (op (CommHopfAlgCat.of F (CoordinateRing I F K hquad E)))

def inclusion : group I F K hquad E ⟶ QuadraticUnitaryAffineR7.group I F K hquad :=
  (hopfSpec (CommRingCat.of F)).map (CommHopfAlgCat.ofHom (quotientBialgHom I F K hquad E)).op

theorem inclusion_underlying : (inclusion I F K hquad E).hom.hom.left =
    Spec.map (CommRingCat.ofHom (quotientMap I F K hquad E).toRingHom) := rfl

theorem inclusion_isClosedImmersion : IsClosedImmersion (inclusion I F K hquad E).hom.hom.left := by
  rw [inclusion_underlying]
  exact IsClosedImmersion.spec_of_surjective _ (quotientMap_surjective I F K hquad E)

def pointEquiv (A : CommAlgCat.{u} F) :
    ((algSpec (CommRingCat.of F)).obj (op A) ⟶ (group I F K hquad E).X) ≃*
      QuadraticUnitarySubalgebraPointsR7.points I F K hquad E A :=
  letI : (algSpec (CommRingCat.of F)).Monoidal :=
    (braidedAlgSpec (R := CommRingCat.of F)).toMonoidal
  ((algSpec.fullyFaithful (R := CommRingCat.of F)).homMulEquiv
    (X := op A) (M := coordinateObject I F K hquad E)).symm.trans
    (pointMulEquiv I F K hquad E A)

def coordinatePullback (A : CommAlgCat.{u} F)
    (f : (algSpec (CommRingCat.of F)).obj (op A) ⟶ (group I F K hquad E).X) :
    CoordinateRing I F K hquad E →ₐ[F] A :=
  ((algSpec.fullyFaithful (R := CommRingCat.of F)).preimage f).unop.hom

theorem pointEquiv_apply (A : CommAlgCat.{u} F)
    (f : (algSpec (CommRingCat.of F)).obj (op A) ⟶ (group I F K hquad E).X) :
    pointEquiv I F K hquad E A f = toPoints I F K hquad E (coordinatePullback I F K hquad E A f) := rfl

theorem pointEquiv_symm_underlying (A : CommAlgCat.{u} F)
    (g : QuadraticUnitarySubalgebraPointsR7.points I F K hquad E A) :
    ((pointEquiv I F K hquad E A).symm g).left =
      Spec.map (CommRingCat.ofHom (fromPoints I F K hquad E g).toRingHom) := rfl

theorem coordinatePullback_comp (A B : CommAlgCat.{u} F)
    (f : (algSpec (CommRingCat.of F)).obj (op A) ⟶ (group I F K hquad E).X)
    (g : A ⟶ B) :
    coordinatePullback I F K hquad E B ((algSpec (CommRingCat.of F)).map g.op ≫ f) =
      g.hom.comp (coordinatePullback I F K hquad E A f) := by
  unfold coordinatePullback
  rw [Functor.FullyFaithful.preimage_comp,Functor.FullyFaithful.preimage_map]
  rfl

theorem pointEquiv_comp (A B : CommAlgCat.{u} F)
    (f : (algSpec (CommRingCat.of F)).obj (op A) ⟶ (group I F K hquad E).X)
    (g : A ⟶ B) :
    pointEquiv I F K hquad E B ((algSpec (CommRingCat.of F)).map g.op ≫ f) =
      QuadraticUnitarySubalgebraPointsR7.map I F K hquad E A B g.hom
        (pointEquiv I F K hquad E A f) := by
  rw [pointEquiv_apply,coordinatePullback_comp,toPoints_comp,pointEquiv_apply]

theorem inclusion_point (A : CommAlgCat.{u} F)
    (f : (algSpec (CommRingCat.of F)).obj (op A) ⟶ (group I F K hquad E).X) :
    QuadraticUnitaryAffineR7.pointEquiv I F K hquad A (f ≫ (inclusion I F K hquad E).hom.hom) =
      (pointEquiv I F K hquad E A f).val := by
  rw [QuadraticUnitaryAffineR7.pointEquiv_apply,pointEquiv_apply]
  unfold QuadraticUnitaryAffineR7.coordinatePullback
  change QuadraticUnitaryCoordinateR7.toPoints I F K hquad
    (((algSpec.fullyFaithful (R := CommRingCat.of F)).preimage
      (f ≫ (algSpec (CommRingCat.of F)).map (CommAlgCat.ofHom (quotientMap I F K hquad E)).op)).unop.hom) = _
  rw [Functor.FullyFaithful.preimage_comp,Functor.FullyFaithful.preimage_map]
  rfl

theorem factors_iff (A : CommAlgCat.{u} F)
    (f : (algSpec (CommRingCat.of F)).obj (op A) ⟶ (QuadraticUnitaryAffineR7.group I F K hquad).X) :
    (∃ g : (algSpec (CommRingCat.of F)).obj (op A) ⟶ (group I F K hquad E).X,
      g ≫ (inclusion I F K hquad E).hom.hom = f) ↔
      QuadraticUnitaryAffineR7.pointEquiv I F K hquad A f ∈
        QuadraticUnitarySubalgebraPointsR7.points I F K hquad E A := by
  constructor
  · rintro ⟨g,rfl⟩
    rw [inclusion_point]
    exact (pointEquiv I F K hquad E A g).property
  · intro hf
    refine ⟨(pointEquiv I F K hquad E A).symm
      ⟨QuadraticUnitaryAffineR7.pointEquiv I F K hquad A f,hf⟩,?_⟩
    apply (QuadraticUnitaryAffineR7.pointEquiv I F K hquad A).injective
    rw [inclusion_point,MulEquiv.apply_symm_apply]

end Feit.QuadraticUnitarySubalgebraSchemeR7
