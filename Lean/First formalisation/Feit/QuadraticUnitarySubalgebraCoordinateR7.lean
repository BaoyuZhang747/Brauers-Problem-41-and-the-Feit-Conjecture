import Feit.QuadraticUnitarySubalgebraPointsR7
import Feit.QuadraticUnitaryCoordinateR7

/-! Explicit F-polynomial equations for the actual lower unitary group of
an arbitrary K-matrix subalgebra. Both original matrix and inverse satisfy
the constructed scalar-extension projection, in both quadratic coordinates.
This is a quotient of the genuine ambient unitary coordinate algebra. -/

noncomputable section
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
namespace Feit.QuadraticUnitarySubalgebraCoordinateR7
open QuadraticTensorCoordinatesR7
open QuadraticUnitarySubalgebraPointsR7

variable (I F K : Type*) [Fintype I] [DecidableEq I]
  [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2) (E : Subalgebra K (Matrix I I K))

abbrev AmbientRing := QuadraticUnitaryCoordinateR7.CoordinateRing I F K hquad

def universal : QuadraticSplitUnitaryCoordinatesR7.unitary I F K hquad (AmbientRing I F K hquad) :=
  QuadraticUnitaryCoordinateR7.toPoints I F K hquad (AlgHom.id F _)

def selectedMatrix {A : Type*} [CommRing A] [Algebra F A] (s : Bool)
    (g : QuadraticSplitUnitaryCoordinatesR7.unitary I F K hquad A) : Matrix I I (K ⊗[F] A) :=
  if s then g.val.inv else g.val.val

def relation (s : Bool) (i j : I) (c : Fin 2) : AmbientRing I F K hquad :=
  coordinate F K hquad (AmbientRing I F K hquad)
    ((MatrixSubalgebraProjectionR7.projection K I E (K ⊗[F] AmbientRing I F K hquad)
      (selectedMatrix I F K hquad s (universal I F K hquad))) i j -
        selectedMatrix I F K hquad s (universal I F K hquad) i j) c

def equationIdeal : Ideal (AmbientRing I F K hquad) :=
  Ideal.span (Set.range (fun k : Bool × (I × I) × Fin 2 => relation I F K hquad E k.1 k.2.1.1 k.2.1.2 k.2.2))

abbrev CoordinateRing := AmbientRing I F K hquad ⧸ equationIdeal I F K hquad E

def quotientMap : AmbientRing I F K hquad →ₐ[F] CoordinateRing I F K hquad E :=
  Ideal.Quotient.mkₐ F (equationIdeal I F K hquad E)

variable {A : Type*} [CommRing A] [Algebra F A]

theorem selectedMatrix_toPoints (s : Bool) (f : AmbientRing I F K hquad →ₐ[F] A) :
    selectedMatrix I F K hquad s (QuadraticUnitaryCoordinateR7.toPoints I F K hquad f) =
      (selectedMatrix I F K hquad s (universal I F K hquad)).map (tensorMap F K _ A f) := by
  have hp := QuadraticUnitaryCoordinateR7.toPoints_comp I F K hquad
    (AlgHom.id F (AmbientRing I F K hquad)) f
  rw [AlgHom.comp_id] at hp
  rw [hp]
  cases s <;> rfl

theorem relation_map (f : AmbientRing I F K hquad →ₐ[F] A) (s : Bool) (i j : I) (c : Fin 2) :
    f (relation I F K hquad E s i j c) =
      coordinate F K hquad A
        ((MatrixSubalgebraProjectionR7.projection K I E (K ⊗[F] A)
          (selectedMatrix I F K hquad s (QuadraticUnitaryCoordinateR7.toPoints I F K hquad f))) i j -
          selectedMatrix I F K hquad s (QuadraticUnitaryCoordinateR7.toPoints I F K hquad f) i j) c := by
  let M := selectedMatrix I F K hquad s (universal I F K hquad)
  let k := tensorMap F K (AmbientRing I F K hquad) A f
  have hn := congrArg (fun X : Matrix I I (K ⊗[F] A) => X i j)
    (MatrixSubalgebraProjectionR7.naturality K I E
      (K ⊗[F] AmbientRing I F K hquad) (K ⊗[F] A) k M)
  rw [relation,← coordinate_map,selectedMatrix_toPoints]
  change coordinate F K hquad A
    (k ((MatrixSubalgebraProjectionR7.projection K I E (K ⊗[F] AmbientRing I F K hquad) M) i j - M i j)) c =
    coordinate F K hquad A
      ((MatrixSubalgebraProjectionR7.projection K I E (K ⊗[F] A) (M.map k)) i j - k (M i j)) c
  rw [map_sub]
  exact congrArg (fun z => coordinate F K hquad A (z-k (M i j)) c) hn

theorem equationIdeal_le_ker_iff (f : AmbientRing I F K hquad →ₐ[F] A) :
    equationIdeal I F K hquad E ≤ RingHom.ker f.toRingHom ↔
      QuadraticUnitaryCoordinateR7.toPoints I F K hquad f ∈ points I F K hquad E A := by
  rw [mem_points_iff_projection]
  constructor
  · intro hf
    have hrel (s : Bool) (i j : I) (c : Fin 2) : f (relation I F K hquad E s i j c)=0 :=
      hf (Ideal.subset_span ⟨(s,(i,j),c),rfl⟩)
    have heq (s : Bool) :
        MatrixSubalgebraProjectionR7.projection K I E (K ⊗[F] A)
          (selectedMatrix I F K hquad s (QuadraticUnitaryCoordinateR7.toPoints I F K hquad f)) =
        selectedMatrix I F K hquad s (QuadraticUnitaryCoordinateR7.toPoints I F K hquad f) := by
      ext i j
      apply sub_eq_zero.mp
      apply coordinate_injective F K hquad A
      intro c
      rw [coordinate_zero]
      exact (relation_map I F K hquad E f s i j c).symm.trans (hrel s i j c)
    exact ⟨heq false,heq true⟩
  · rintro ⟨hv,hi⟩
    apply Ideal.span_le.mpr
    rintro _ ⟨⟨s,⟨i,j⟩,c⟩,rfl⟩
    change f (relation I F K hquad E s i j c)=0
    rw [relation_map]
    cases s
    · change coordinate F K hquad A
        ((MatrixSubalgebraProjectionR7.projection K I E (K ⊗[F] A)
          (QuadraticUnitaryCoordinateR7.toPoints I F K hquad f).val.val) i j -
          (QuadraticUnitaryCoordinateR7.toPoints I F K hquad f).val.val i j) c = 0
      rw [hv,sub_self,coordinate_zero]
    · change coordinate F K hquad A
        ((MatrixSubalgebraProjectionR7.projection K I E (K ⊗[F] A)
          (QuadraticUnitaryCoordinateR7.toPoints I F K hquad f).val.inv) i j -
          (QuadraticUnitaryCoordinateR7.toPoints I F K hquad f).val.inv i j) c = 0
      rw [hi,sub_self,coordinate_zero]

def toPoints (f : CoordinateRing I F K hquad E →ₐ[F] A) : points I F K hquad E A :=
  ⟨QuadraticUnitaryCoordinateR7.toPoints I F K hquad (f.comp (quotientMap I F K hquad E)),
    (equationIdeal_le_ker_iff I F K hquad E _).mp (by
      intro x hx
      change f (quotientMap I F K hquad E x)=0
      have hq : quotientMap I F K hquad E x=0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx
      rw [hq,map_zero])⟩

theorem equationIdeal_le_ker (g : points I F K hquad E A) :
    equationIdeal I F K hquad E ≤ RingHom.ker
      (QuadraticUnitaryCoordinateR7.fromPoints I F K hquad g.val).toRingHom := by
  apply (equationIdeal_le_ker_iff I F K hquad E _).mpr
  rw [QuadraticUnitaryCoordinateR7.toPoints_fromPoints]
  exact g.property

def fromPoints (g : points I F K hquad E A) : CoordinateRing I F K hquad E →ₐ[F] A :=
  Ideal.Quotient.liftₐ (equationIdeal I F K hquad E)
    (QuadraticUnitaryCoordinateR7.fromPoints I F K hquad g.val)
      (fun _ hx => equationIdeal_le_ker I F K hquad E g hx)

theorem fromPoints_comp (g : points I F K hquad E A) :
    (fromPoints I F K hquad E g).comp (quotientMap I F K hquad E) =
      QuadraticUnitaryCoordinateR7.fromPoints I F K hquad g.val := Ideal.Quotient.liftₐ_comp _ _ _

theorem toPoints_fromPoints (g : points I F K hquad E A) :
    toPoints I F K hquad E (fromPoints I F K hquad E g) = g := by
  apply Subtype.ext
  change QuadraticUnitaryCoordinateR7.toPoints I F K hquad
    ((fromPoints I F K hquad E g).comp (quotientMap I F K hquad E)) = g.val
  rw [fromPoints_comp,QuadraticUnitaryCoordinateR7.toPoints_fromPoints]

theorem fromPoints_toPoints (f : CoordinateRing I F K hquad E →ₐ[F] A) :
    fromPoints I F K hquad E (toPoints I F K hquad E f) = f := by
  apply Ideal.Quotient.algHom_ext
  change (fromPoints I F K hquad E (toPoints I F K hquad E f)).comp (quotientMap I F K hquad E) =
    f.comp (quotientMap I F K hquad E)
  rw [fromPoints_comp]
  exact QuadraticUnitaryCoordinateR7.fromPoints_toPoints I F K hquad _

def coordinateEquiv : (CoordinateRing I F K hquad E →ₐ[F] A) ≃ points I F K hquad E A where
  toFun := toPoints I F K hquad E
  invFun := fromPoints I F K hquad E
  left_inv := fromPoints_toPoints I F K hquad E
  right_inv := toPoints_fromPoints I F K hquad E

variable {B : Type*} [CommRing B] [Algebra F B]

theorem toPoints_comp (f : CoordinateRing I F K hquad E →ₐ[F] A) (g : A →ₐ[F] B) :
    toPoints I F K hquad E (g.comp f) =
      QuadraticUnitarySubalgebraPointsR7.map I F K hquad E A B g (toPoints I F K hquad E f) := by
  apply Subtype.ext
  exact QuadraticUnitaryCoordinateR7.toPoints_comp I F K hquad
    (f.comp (quotientMap I F K hquad E)) g

theorem quotientMap_surjective : Function.Surjective (quotientMap I F K hquad E) :=
  Ideal.Quotient.mk_surjective

end Feit.QuadraticUnitarySubalgebraCoordinateR7
