import Feit.MatrixSubalgebraUnitHopfR7
import Feit.MatrixSubalgebraSpecialFunctorR7

/-! The determinant-one equation on the actual matrix-subalgebra unit
coordinate ring represents the literal special-linear subgroup over every
commutative F-algebra. Entries and the natural inclusion are retained. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.MatrixSubalgebraSpecialCoordinateR7
open MatrixSubalgebraUnitCoordinateR7 MatrixSubalgebraUnitHopfR7
open MatrixSubalgebraSpecialFunctorR7

universe u v z
variable (F I : Type u) [Field F] [Fintype I] [DecidableEq I] (B : Subalgebra F (Matrix I I F))

def determinantCoordinate : UnitRing F I B :=
  Matrix.det (toPoints F I B (AlgHom.id F (UnitRing F I B))).val.val

def determinantIdeal : Ideal (UnitRing F I B) :=
  Ideal.span {determinantCoordinate F I B-1}

abbrev SpecialRing := UnitRing F I B ⧸ determinantIdeal F I B

def specialQuotient : UnitRing F I B →ₐ[F] SpecialRing F I B :=
  Ideal.Quotient.mkₐ F (determinantIdeal F I B)

theorem specialQuotient_determinant :
    specialQuotient F I B (determinantCoordinate F I B)=1 := by
  have h : specialQuotient F I B (determinantCoordinate F I B-1)=0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact Ideal.subset_span (Set.mem_singleton _)
  simpa only [map_sub,map_one,sub_eq_zero] using h

variable {A : Type v} [CommRing A] [Algebra F A]

theorem toPoints_determinant (f : UnitRing F I B →ₐ[F] A) :
    Matrix.det (toPoints F I B f).val.val=f (determinantCoordinate F I B) := by
  rw [determinantCoordinate,AlgHom.map_det]
  congr 1

theorem fromPoints_determinant (g : MatrixSubalgebraUnitFunctorR7.points F A I B) :
    fromPoints F I B g (determinantCoordinate F I B)=Matrix.det g.val.val := by
  have h := toPoints_determinant F I B (fromPoints F I B g)
  rw [toPoints_fromPoints] at h
  exact h.symm

def toSpecial (f : SpecialRing F I B →ₐ[F] A) : specialPoints F I B A :=
  let g := toPoints F I B (f.comp (specialQuotient F I B))
  ⟨⟨g.val.val,by
      change Matrix.det (toPoints F I B (f.comp (specialQuotient F I B))).val.val=1
      rw [toPoints_determinant,AlgHom.comp_apply,specialQuotient_determinant,map_one]⟩,by
    change Matrix.SpecialLinearGroup.toGL _∈MatrixSubalgebraUnitFunctorR7.points F A I B
    have he : Matrix.SpecialLinearGroup.toGL (⟨g.val.val,by
      change Matrix.det (toPoints F I B (f.comp (specialQuotient F I B))).val.val=1
      rw [toPoints_determinant,AlgHom.comp_apply,specialQuotient_determinant,map_one]⟩:
        Matrix.SpecialLinearGroup I A)=g.val := Units.ext rfl
    rw [he]
    exact g.property⟩

theorem toSpecial_toGL (f : SpecialRing F I B →ₐ[F] A) :
    Matrix.SpecialLinearGroup.toGL (toSpecial F I B f).val=
      (toPoints F I B (f.comp (specialQuotient F I B))).val := Units.ext rfl

theorem toSpecial_entry (f : SpecialRing F I B →ₐ[F] A) (i j : I) :
    (toSpecial F I B f).val.val i j=
      f (specialQuotient F I B (quotientMap F I B
        (GeneralLinearCoordinateAlgebraR6.entry F I i j))) :=
  GeneralLinearCoordinateAlgebraR6.toMatrix_apply F I
    ((f.comp (specialQuotient F I B)).comp (quotientMap F I B)) i j

theorem determinantIdeal_le_ker (g : specialPoints F I B A) :
    determinantIdeal F I B ≤ RingHom.ker
      (fromPoints F I B (inclusion F I B A g)).toRingHom := by
  apply Ideal.span_le.mpr
  intro a ha
  obtain rfl := Set.mem_singleton_iff.mp ha
  change fromPoints F I B (inclusion F I B A g)
    (determinantCoordinate F I B-1)=0
  rw [map_sub,map_one,fromPoints_determinant]
  exact sub_eq_zero.mpr g.val.property

def fromSpecial (g : specialPoints F I B A) : SpecialRing F I B →ₐ[F] A :=
  Ideal.Quotient.liftₐ (determinantIdeal F I B)
    (fromPoints F I B (inclusion F I B A g))
    (fun _ ha => determinantIdeal_le_ker F I B g ha)

theorem fromSpecial_comp (g : specialPoints F I B A) :
    (fromSpecial F I B g).comp (specialQuotient F I B)=
      fromPoints F I B (inclusion F I B A g) :=
  Ideal.Quotient.liftₐ_comp _ _ _

theorem fromSpecial_entry (g : specialPoints F I B A) (i j : I) :
    fromSpecial F I B g (specialQuotient F I B (quotientMap F I B
      (GeneralLinearCoordinateAlgebraR6.entry F I i j)))=g.val.val i j := by
  change ((fromSpecial F I B g).comp (specialQuotient F I B))
    (quotientMap F I B (GeneralLinearCoordinateAlgebraR6.entry F I i j))=_
  rw [fromSpecial_comp]
  change ((fromPoints F I B (inclusion F I B A g)).comp (quotientMap F I B)) _=_
  rw [fromPoints_comp,GeneralLinearCoordinateAlgebraR6.fromMatrix_entry]
  rfl

theorem toSpecial_fromSpecial (g : specialPoints F I B A) :
    toSpecial F I B (fromSpecial F I B g)=g := by
  apply Subtype.ext
  apply Subtype.ext
  ext i j
  rw [toSpecial_entry,fromSpecial_entry]

theorem fromSpecial_toSpecial (f : SpecialRing F I B →ₐ[F] A) :
    fromSpecial F I B (toSpecial F I B f)=f := by
  apply Ideal.Quotient.algHom_ext
  change (fromSpecial F I B (toSpecial F I B f)).comp (specialQuotient F I B)=
    f.comp (specialQuotient F I B)
  rw [fromSpecial_comp]
  apply (coordinateEquiv F I B).injective
  change toPoints F I B
    (fromPoints F I B (inclusion F I B A (toSpecial F I B f)))=_
  rw [toPoints_fromPoints]
  apply Subtype.ext
  exact toSpecial_toGL F I B f

def coordinateEquiv : (SpecialRing F I B →ₐ[F] A) ≃ specialPoints F I B A where
  toFun := toSpecial F I B
  invFun := fromSpecial F I B
  left_inv := fromSpecial_toSpecial F I B
  right_inv := toSpecial_fromSpecial F I B

variable {C : Type z} [CommRing C] [Algebra F C]

theorem toSpecial_comp (f : SpecialRing F I B →ₐ[F] A) (g : A →ₐ[F] C) :
    toSpecial F I B (g.comp f)=MatrixSubalgebraSpecialFunctorR7.map F I B A C g (toSpecial F I B f) := by
  apply Subtype.ext
  apply Subtype.ext
  ext i j
  change (g.comp f) (specialQuotient F I B (quotientMap F I B
    (GeneralLinearCoordinateAlgebraR6.entry F I i j)))=
      g ((toSpecial F I B f).val.val i j)
  rw [toSpecial_entry]
  rfl

end Feit.MatrixSubalgebraSpecialCoordinateR7
