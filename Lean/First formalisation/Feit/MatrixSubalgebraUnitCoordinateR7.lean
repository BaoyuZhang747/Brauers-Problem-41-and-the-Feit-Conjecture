import Feit.MatrixSubalgebraProjectionR7
import Feit.GeneralLinearCoordinateAlgebraR6
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! An explicit coordinate quotient representing the units of the scalar
extension of an actual matrix F-subalgebra. Both matrix and inverse satisfy
the constructed projection equations. This works over every commutative
F-algebra, without a representability hypothesis or a density argument. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.MatrixSubalgebraUnitCoordinateR7
open GeneralLinearCoordinateAlgebraR6 MatrixSubalgebraProjectionR7

universe u v z
variable (F I : Type u) [Field F] [Fintype I] [DecidableEq I]
  (B : Subalgebra F (Matrix I I F))

def selectedMatrix {I : Type u} [Fintype I] [DecidableEq I]
    {A : Type v} [CommRing A] (s : Bool)
    (g : Matrix.GeneralLinearGroup I A) : Matrix I I A := if s then g.inv else g.val

def relation (s : Bool) (i j : I) : CoordinateRing F I :=
  projection F I B (CoordinateRing F I) (selectedMatrix s (universal F I)) i j -
    selectedMatrix s (universal F I) i j

def equationIdeal : Ideal (CoordinateRing F I) :=
  Ideal.span (Set.range (fun k : Bool × (I × I) => relation F I B k.1 k.2.1 k.2.2))

abbrev UnitRing := CoordinateRing F I ⧸ equationIdeal F I B

def quotientMap : CoordinateRing F I →ₐ[F] UnitRing F I B :=
  Ideal.Quotient.mkₐ F (equationIdeal F I B)

variable {A : Type v} [CommRing A] [Algebra F A]

theorem selectedMatrix_toMatrix (s : Bool) (f : CoordinateRing F I →ₐ[F] A) :
    selectedMatrix s (toMatrix F I f) = f.mapMatrix (selectedMatrix s (universal F I)) := by
  cases s <;> rfl

theorem relation_map (f : CoordinateRing F I →ₐ[F] A) (s : Bool) (i j : I) :
    f (relation F I B s i j) =
      projection F I B A (selectedMatrix s (toMatrix F I f)) i j -
        selectedMatrix s (toMatrix F I f) i j := by
  unfold relation
  rw [map_sub,selectedMatrix_toMatrix]
  have hn := congrArg (fun M : Matrix I I A => M i j)
    (MatrixSubalgebraProjectionR7.naturality F I B (CoordinateRing F I) A f
      (selectedMatrix s (universal F I)))
  exact congrArg₂ (fun x y : A => x-y) hn rfl

theorem equationIdeal_le_ker_iff (f : CoordinateRing F I →ₐ[F] A) :
    equationIdeal F I B ≤ RingHom.ker f.toRingHom ↔
      toMatrix F I f ∈ MatrixSubalgebraUnitFunctorR7.points F A I B := by
  rw [MatrixSubalgebraProjectionR7.mem_points_iff_projection]
  constructor
  · intro hf
    have hrel (s : Bool) (i j : I) : f (relation F I B s i j)=0 :=
      hf (Ideal.subset_span ⟨(s,(i,j)),rfl⟩)
    constructor
    · ext i j
      have hz := hrel false i j
      rw [relation_map] at hz
      exact sub_eq_zero.mp hz
    · ext i j
      have hz := hrel true i j
      rw [relation_map] at hz
      exact sub_eq_zero.mp hz
  · rintro ⟨hv,hi⟩
    apply Ideal.span_le.mpr
    rintro _ ⟨⟨s,i,j⟩,rfl⟩
    change f (relation F I B s i j)=0
    rw [relation_map]
    cases s
    · change projection F I B A (toMatrix F I f).val i j - (toMatrix F I f).val i j=0
      rw [hv,sub_self]
    · change projection F I B A (toMatrix F I f).inv i j - (toMatrix F I f).inv i j=0
      rw [hi,sub_self]

def toPoints (f : UnitRing F I B →ₐ[F] A) : MatrixSubalgebraUnitFunctorR7.points F A I B :=
  ⟨toMatrix F I (f.comp (quotientMap F I B)),
    (equationIdeal_le_ker_iff F I B _).mp (by
      intro x hx
      change f (quotientMap F I B x)=0
      have hq : quotientMap F I B x=0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx
      rw [hq,map_zero])⟩

theorem equationIdeal_le_ker (g : MatrixSubalgebraUnitFunctorR7.points F A I B) :
    equationIdeal F I B ≤ RingHom.ker (fromMatrix F I g.val).toRingHom := by
  apply (equationIdeal_le_ker_iff F I B _).mpr
  rw [toMatrix_fromMatrix]
  exact g.property

def fromPoints (g : MatrixSubalgebraUnitFunctorR7.points F A I B) : UnitRing F I B →ₐ[F] A :=
  Ideal.Quotient.liftₐ (equationIdeal F I B) (fromMatrix F I g.val)
    (fun _ hx => equationIdeal_le_ker F I B g hx)

theorem fromPoints_comp (g : MatrixSubalgebraUnitFunctorR7.points F A I B) :
    (fromPoints F I B g).comp (quotientMap F I B)=fromMatrix F I g.val :=
  Ideal.Quotient.liftₐ_comp _ _ _

theorem toPoints_fromPoints (g : MatrixSubalgebraUnitFunctorR7.points F A I B) :
    toPoints F I B (fromPoints F I B g)=g := by
  apply Subtype.ext
  change toMatrix F I ((fromPoints F I B g).comp (quotientMap F I B))=g.val
  rw [fromPoints_comp,toMatrix_fromMatrix]

theorem fromPoints_toPoints (f : UnitRing F I B →ₐ[F] A) :
    fromPoints F I B (toPoints F I B f)=f := by
  apply Ideal.Quotient.algHom_ext
  change (fromPoints F I B (toPoints F I B f)).comp (quotientMap F I B)=
    f.comp (quotientMap F I B)
  rw [fromPoints_comp]
  exact fromMatrix_toMatrix F I _

def coordinateEquiv : (UnitRing F I B →ₐ[F] A) ≃ MatrixSubalgebraUnitFunctorR7.points F A I B where
  toFun := toPoints F I B
  invFun := fromPoints F I B
  left_inv := fromPoints_toPoints F I B
  right_inv := toPoints_fromPoints F I B

variable {C : Type z} [CommRing C] [Algebra F C]

theorem toPoints_comp (f : UnitRing F I B →ₐ[F] A) (g : A →ₐ[F] C) :
    toPoints F I B (g.comp f)=
      MatrixSubalgebraUnitFunctorR7.pointsMap F A I B C g (toPoints F I B f) := by
  apply Subtype.ext
  change toMatrix F I ((g.comp f).comp (quotientMap F I B))=
    Matrix.GeneralLinearGroup.map g.toRingHom (toMatrix F I (f.comp (quotientMap F I B)))
  exact toMatrix_comp F I (f.comp (quotientMap F I B)) g

theorem quotientMap_surjective : Function.Surjective (quotientMap F I B) :=
  Ideal.Quotient.mk_surjective

end Feit.MatrixSubalgebraUnitCoordinateR7
