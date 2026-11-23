import Feit.QuadraticUnitarySubalgebraSpecialR7
import Feit.QuadraticUnitarySubalgebraCoordinateR7

/-! Both quadratic F-coordinates of det(g)-1 cut out the actual lower SU
points. The construction works on every commutative F-algebra, retaining
both lower-subalgebra matrix conditions. -/
noncomputable section
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
namespace Feit.QuadraticUnitarySubalgebraSpecialCoordinateR7
open QuadraticTensorCoordinatesR7 QuadraticUnitarySubalgebraCoordinateR7
open QuadraticUnitarySubalgebraSpecialR7

variable (I F K : Type*) [Fintype I] [DecidableEq I]
  [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K=2) (E : Subalgebra K (Matrix I I K))

abbrev LowerRing := QuadraticUnitarySubalgebraCoordinateR7.CoordinateRing I F K hquad E

local instance lowerCommRing : CommRing (LowerRing I F K hquad E) :=
  inferInstanceAs (CommRing (QuadraticUnitarySubalgebraCoordinateR7.AmbientRing I F K hquad ⧸
    QuadraticUnitarySubalgebraCoordinateR7.equationIdeal I F K hquad E))

def relation (c : Fin 2) : LowerRing I F K hquad E :=
  coordinate F K hquad (LowerRing I F K hquad E)
    ((determinant I F K hquad E (LowerRing I F K hquad E)
      (toPoints I F K hquad E (AlgHom.id F _))).val-1) c

def determinantIdeal : Ideal (LowerRing I F K hquad E) :=
  Ideal.span (Set.range (relation I F K hquad E))

abbrev SpecialRing := LowerRing I F K hquad E ⧸ determinantIdeal I F K hquad E

local instance specialCommRing : CommRing (SpecialRing I F K hquad E) :=
  inferInstanceAs (CommRing (LowerRing I F K hquad E ⧸ determinantIdeal I F K hquad E))

def specialQuotient : LowerRing I F K hquad E →ₐ[F] SpecialRing I F K hquad E :=
  Ideal.Quotient.mkₐ F (determinantIdeal I F K hquad E)

variable {A : Type*} [CommRing A] [Algebra F A]

theorem relation_map (f : LowerRing I F K hquad E →ₐ[F] A) (c : Fin 2) :
    f (relation I F K hquad E c)=coordinate F K hquad A
      ((determinant I F K hquad E A (toPoints I F K hquad E f)).val-1) c := by
  have ht := toPoints_comp I F K hquad E (A := LowerRing I F K hquad E) (B := A)
    (AlgHom.id F (LowerRing I F K hquad E)) f
  rw [AlgHom.comp_id] at ht
  have hd := congrArg (fun g : QuadraticUnitarySubalgebraPointsR7.points I F K hquad E A =>
    Matrix.det g.val.val.val) ht
  change Matrix.det (toPoints I F K hquad E f).val.val.val =
    Matrix.det ((QuadraticUnitarySubalgebraPointsR7.tensorMap F K (LowerRing I F K hquad E) A f).mapMatrix
      (toPoints I F K hquad E (AlgHom.id F (LowerRing I F K hquad E))).val.val.val) at hd
  rw [← AlgHom.map_det] at hd
  rw [relation,← coordinate_map]
  change coordinate F K hquad A
    ((QuadraticUnitarySubalgebraPointsR7.tensorMap F K _ A f)
      (Matrix.det (toPoints I F K hquad E (AlgHom.id F (LowerRing I F K hquad E))).val.val.val-1)) c = _
  rw [map_sub,map_one,←hd]
  rfl

theorem determinantIdeal_le_ker_iff (f : LowerRing I F K hquad E →ₐ[F] A) :
    determinantIdeal I F K hquad E ≤ RingHom.ker f.toRingHom ↔
      determinant I F K hquad E A (toPoints I F K hquad E f)=1 := by
  constructor
  · intro hf
    apply Units.ext
    apply sub_eq_zero.mp
    apply coordinate_injective F K hquad A
    intro c
    rw [coordinate_zero]
    have hc : f (relation I F K hquad E c)=0 := hf (Ideal.subset_span ⟨c,rfl⟩)
    exact (relation_map I F K hquad E f c).symm.trans hc
  · intro hf
    apply Ideal.span_le.mpr
    rintro _ ⟨c,rfl⟩
    change f (relation I F K hquad E c)=0
    rw [relation_map]
    have hd := congrArg Units.val hf
    change (determinant I F K hquad E A (toPoints I F K hquad E f)).val=1 at hd
    rw [hd,sub_self,coordinate_zero]

def toSpecial (f : SpecialRing I F K hquad E →ₐ[F] A) : points I F K hquad E A := by
  let g := toPoints I F K hquad E (f.comp (specialQuotient I F K hquad E))
  have hg : determinant I F K hquad E A g=1 :=
    (determinantIdeal_le_ker_iff I F K hquad E _).mp (by
      intro x hx
      change f (specialQuotient I F K hquad E x)=0
      have hq : specialQuotient I F K hquad E x=0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx
      rw [hq,map_zero])
  exact ⟨⟨g.val,hg⟩,g.property⟩

theorem toSpecial_inclusion (f : SpecialRing I F K hquad E →ₐ[F] A) :
    inclusion I F K hquad E A (toSpecial I F K hquad E f)=
      toPoints I F K hquad E (f.comp (specialQuotient I F K hquad E)) := rfl

theorem determinantIdeal_le_ker (g : points I F K hquad E A) :
    determinantIdeal I F K hquad E ≤ RingHom.ker
      (fromPoints I F K hquad E (inclusion I F K hquad E A g)).toRingHom := by
  apply (determinantIdeal_le_ker_iff I F K hquad E _).mpr
  rw [toPoints_fromPoints]
  exact inclusion_determinant I F K hquad E A g

def fromSpecial (g : points I F K hquad E A) : SpecialRing I F K hquad E →ₐ[F] A :=
  Ideal.Quotient.liftₐ (determinantIdeal I F K hquad E)
    (fromPoints I F K hquad E (inclusion I F K hquad E A g))
    (fun _ hx => determinantIdeal_le_ker I F K hquad E g hx)

theorem fromSpecial_comp (g : points I F K hquad E A) :
    (fromSpecial I F K hquad E g).comp (specialQuotient I F K hquad E)=
      fromPoints I F K hquad E (inclusion I F K hquad E A g) := Ideal.Quotient.liftₐ_comp _ _ _

theorem toSpecial_fromSpecial (g : points I F K hquad E A) :
    toSpecial I F K hquad E (fromSpecial I F K hquad E g)=g := by
  apply inclusion_injective I F K hquad E A
  rw [toSpecial_inclusion,fromSpecial_comp,toPoints_fromPoints]

theorem fromSpecial_toSpecial (f : SpecialRing I F K hquad E →ₐ[F] A) :
    fromSpecial I F K hquad E (toSpecial I F K hquad E f)=f := by
  apply Ideal.Quotient.algHom_ext
  change (fromSpecial I F K hquad E (toSpecial I F K hquad E f)).comp
    (specialQuotient I F K hquad E)=f.comp (specialQuotient I F K hquad E)
  rw [fromSpecial_comp,toSpecial_inclusion,fromPoints_toPoints]

def coordinateEquiv : (SpecialRing I F K hquad E →ₐ[F] A) ≃ points I F K hquad E A where
  toFun := toSpecial I F K hquad E
  invFun := fromSpecial I F K hquad E
  left_inv := fromSpecial_toSpecial I F K hquad E
  right_inv := toSpecial_fromSpecial I F K hquad E

variable {B : Type*} [CommRing B] [Algebra F B]

theorem toSpecial_comp (f : SpecialRing I F K hquad E →ₐ[F] A) (g : A →ₐ[F] B) :
    toSpecial I F K hquad E (g.comp f)=
      QuadraticUnitarySubalgebraSpecialR7.map I F K hquad E A B g (toSpecial I F K hquad E f) := by
  apply inclusion_injective I F K hquad E B
  rw [toSpecial_inclusion,inclusion_map,toSpecial_inclusion]
  exact toPoints_comp I F K hquad E (f.comp (specialQuotient I F K hquad E)) g

end Feit.QuadraticUnitarySubalgebraSpecialCoordinateR7
