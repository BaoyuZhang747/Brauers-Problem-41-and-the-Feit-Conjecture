import Feit.QuadraticUnitarySubalgebraSpecialHopfR7
import Feit.QuadraticUnitarySubalgebraSchemeR7
import Feit.ImportedAlgebraicGeometryMorphismsClosedImmersionR6

/-! The two-coordinate determinant quotient is the actual closed special
lower unitary F-subgroup. Its points are the ambient-SU preimage of the same
lower GU group, on every commutative F-algebra. -/

noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.QuadraticUnitarySubalgebraSpecialSchemeR7
open QuadraticUnitarySubalgebraSpecialCoordinateR7 QuadraticUnitarySubalgebraSpecialHopfR7

universe u
variable (I F K : Type u) [Fintype I] [DecidableEq I]
  [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2) (E : Subalgebra K (Matrix I I K))

local instance lowerCommRing : CommRing (LowerRing I F K hquad E) :=
  inferInstanceAs (CommRing (QuadraticUnitarySubalgebraCoordinateR7.AmbientRing I F K hquad ⧸
    QuadraticUnitarySubalgebraCoordinateR7.equationIdeal I F K hquad E))

local instance specialCommRing : CommRing (SpecialRing I F K hquad E) :=
  inferInstanceAs (CommRing (LowerRing I F K hquad E ⧸ determinantIdeal I F K hquad E))

abbrev group : Grp (Over (Spec (CommRingCat.of F))) :=
  (hopfSpec (CommRingCat.of F)).obj
    (op (CommHopfAlgCat.of F (SpecialRing I F K hquad E)))

def inclusion : group I F K hquad E ⟶ QuadraticUnitarySubalgebraSchemeR7.group I F K hquad E :=
  (hopfSpec (CommRingCat.of F)).map (CommHopfAlgCat.ofHom (specialQuotientBialgHom I F K hquad E)).op

theorem inclusion_underlying : (inclusion I F K hquad E).hom.hom.left =
    Spec.map (CommRingCat.ofHom (specialQuotient I F K hquad E).toRingHom) := rfl

theorem inclusion_isClosedImmersion : IsClosedImmersion (inclusion I F K hquad E).hom.hom.left := by
  rw [inclusion_underlying]
  exact IsClosedImmersion.spec_of_surjective _ ((Ideal.Quotient.mkₐ_surjective F (determinantIdeal I F K hquad E)))

def pointEquiv (A : CommAlgCat.{u} F) :
    ((algSpec (CommRingCat.of F)).obj (op A) ⟶ (group I F K hquad E).X) ≃*
      QuadraticUnitarySubalgebraSpecialR7.points I F K hquad E A :=
  letI : (algSpec (CommRingCat.of F)).Monoidal :=
    (braidedAlgSpec (R := CommRingCat.of F)).toMonoidal
  ((algSpec.fullyFaithful (R := CommRingCat.of F)).homMulEquiv
    (X := op A) (M := coordinateObject I F K hquad E)).symm.trans
    (pointMulEquiv I F K hquad E A)

def coordinatePullback (A : CommAlgCat.{u} F)
    (f : (algSpec (CommRingCat.of F)).obj (op A) ⟶ (group I F K hquad E).X) :
    SpecialRing I F K hquad E →ₐ[F] A :=
  ((algSpec.fullyFaithful (R := CommRingCat.of F)).preimage f).unop.hom

theorem pointEquiv_apply (A : CommAlgCat.{u} F)
    (f : (algSpec (CommRingCat.of F)).obj (op A) ⟶ (group I F K hquad E).X) :
    pointEquiv I F K hquad E A f = toSpecial I F K hquad E (coordinatePullback I F K hquad E A f) := rfl

theorem pointEquiv_symm_underlying (A : CommAlgCat.{u} F)
    (g : QuadraticUnitarySubalgebraSpecialR7.points I F K hquad E A) :
    ((pointEquiv I F K hquad E A).symm g).left =
      Spec.map (CommRingCat.ofHom (fromSpecial I F K hquad E g).toRingHom) := rfl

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
      QuadraticUnitarySubalgebraSpecialR7.map I F K hquad E A B g.hom
        (pointEquiv I F K hquad E A f) := by
  change toSpecial I F K hquad E
    (coordinatePullback I F K hquad E B ((algSpec (CommRingCat.of F)).map g.op ≫ f)) =
      QuadraticUnitarySubalgebraSpecialR7.map I F K hquad E A B g.hom
        (toSpecial I F K hquad E (coordinatePullback I F K hquad E A f))
  exact (congrArg (toSpecial I F K hquad E (A := B))
    (coordinatePullback_comp I F K hquad E A B f g)).trans
      (toSpecial_comp I F K hquad E (A := A) (B := B)
        (coordinatePullback I F K hquad E A f) g.hom)

theorem inclusion_point (A : CommAlgCat.{u} F)
    (f : (algSpec (CommRingCat.of F)).obj (op A) ⟶ (group I F K hquad E).X) :
    QuadraticUnitarySubalgebraSchemeR7.pointEquiv I F K hquad E A (f ≫ (inclusion I F K hquad E).hom.hom) =
      QuadraticUnitarySubalgebraSpecialR7.inclusion I F K hquad E A
        (pointEquiv I F K hquad E A f) := by
  rw [QuadraticUnitarySubalgebraSchemeR7.pointEquiv_apply,pointEquiv_apply]
  unfold QuadraticUnitarySubalgebraSchemeR7.coordinatePullback
  change QuadraticUnitarySubalgebraCoordinateR7.toPoints I F K hquad E
    (((algSpec.fullyFaithful (R := CommRingCat.of F)).preimage
      (f ≫ (algSpec (CommRingCat.of F)).map (CommAlgCat.ofHom (specialQuotient I F K hquad E)).op)).unop.hom) = _
  rw [Functor.FullyFaithful.preimage_comp,Functor.FullyFaithful.preimage_map]
  rfl

theorem factors_iff (A : CommAlgCat.{u} F)
    (f : (algSpec (CommRingCat.of F)).obj (op A) ⟶
      (QuadraticUnitarySubalgebraSchemeR7.group I F K hquad E).X) :
    (∃ g : (algSpec (CommRingCat.of F)).obj (op A) ⟶ (group I F K hquad E).X,
      g ≫ (inclusion I F K hquad E).hom.hom = f) ↔
      QuadraticUnitarySubalgebraSpecialR7.determinant I F K hquad E A
        (QuadraticUnitarySubalgebraSchemeR7.pointEquiv I F K hquad E A f)=1 := by
  constructor
  · rintro ⟨g,rfl⟩
    rw [inclusion_point]
    exact QuadraticUnitarySubalgebraSpecialR7.inclusion_determinant I F K hquad E A _
  · intro hf
    obtain ⟨x,hx⟩ := (QuadraticUnitarySubalgebraSpecialR7.range_inclusion_iff
      I F K hquad E A _).mpr hf
    refine ⟨(pointEquiv I F K hquad E A).symm x,?_⟩
    apply (QuadraticUnitarySubalgebraSchemeR7.pointEquiv I F K hquad E A).injective
    rw [inclusion_point,MulEquiv.apply_symm_apply]
    exact hx

end Feit.QuadraticUnitarySubalgebraSpecialSchemeR7
