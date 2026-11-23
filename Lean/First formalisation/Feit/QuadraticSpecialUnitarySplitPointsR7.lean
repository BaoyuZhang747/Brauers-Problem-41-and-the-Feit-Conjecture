import Feit.SpecialLinearConjugateCoordinatesR7
import Feit.QuadraticUnitarySubalgebraSpecialCoordinateR7
import Feit.QuadraticUnitarySubalgebraTopR7
import Feit.SpecialLinearCentralizerCoordinateR6

/-! Natural points of the actual ambient determinant-one quadratic F-form
split over the specified quadratic embedding. The coordinate change retains
an actual matrix h and index equivalence; it is derived on every algebra. -/
noncomputable section
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
namespace Feit.QuadraticSpecialUnitarySplitPointsR7
attribute [local instance] Algebra.TensorProduct.rightAlgebra
open Matrix
variable (I J F K : Type) [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Field F] [Finite F] [Field K] [Algebra F K] (hquad : Module.finrank F K=2)
  (L : Type) [Field L] [Algebra F L] (e : K →ₐ[F] L) (v : J ≃ I)
  (h : GeneralLinearGroup I L)

abbrev RationalRing := QuadraticUnitarySubalgebraSpecialCoordinateR7.SpecialRing I F K hquad ⊤
local instance lowerCommRing : CommRing
    (QuadraticUnitarySubalgebraSpecialCoordinateR7.LowerRing I F K hquad ⊤) :=
  inferInstanceAs (CommRing (QuadraticUnitarySubalgebraCoordinateR7.AmbientRing I F K hquad ⧸
    QuadraticUnitarySubalgebraCoordinateR7.equationIdeal I F K hquad ⊤))
instance rationalCommRing : CommRing (RationalRing I F K hquad) :=
  inferInstanceAs (CommRing (QuadraticUnitarySubalgebraSpecialCoordinateR7.LowerRing I F K hquad ⊤ ⧸
    QuadraticUnitarySubalgebraSpecialCoordinateR7.determinantIdeal I F K hquad ⊤))
abbrev BaseRing := L ⊗[F] RationalRing I F K hquad
instance baseCommRing : CommRing (BaseRing I F K hquad L) :=
  inferInstanceAs (CommRing (L ⊗[F] RationalRing I F K hquad))

variable (A : Type) [CommRing A] [Algebra L A] [Algebra F A] [IsScalarTower F L A]

def restrict (f : BaseRing I F K hquad L →ₐ[L] A) : RationalRing I F K hquad →ₐ[F] A :=
  (AlgHom.liftEquiv F L (RationalRing I F K hquad) A).symm f

def pointEquiv : QuadraticUnitarySubalgebraSpecialR7.points I F K hquad ⊤ A ≃*
    SpecialLinearWeightBlocksR6.specialCentralizer J (fun _=>0) A :=
  (((QuadraticUnitarySubalgebraTopR7.specialPointEquiv I F K hquad A).trans
    (QuadraticSplitUnitaryCoordinatesR7.specialEquiv I F K hquad L e A)).trans
    (SpecialLinearConjugateCoordinatesR7.pullback I J A L v h)).trans
    (SpecialLinearWeightProperR6.zeroEquiv J A).symm

theorem pointEquiv_toGL (g : QuadraticUnitarySubalgebraSpecialR7.points I F K hquad ⊤ A) :
    SpecialLinearGroup.toGL (pointEquiv I J F K hquad L e v h A g).val=
      Units.mapEquiv (Matrix.reindexRingEquiv A v.symm).toMulEquiv
        ((GeneralLinearInnerSchemeR7.baseMatrix L I h A)⁻¹ *
          QuadraticSplitUnitaryCoordinatesR7.equiv I F K hquad L e A g.val.val *
            GeneralLinearInnerSchemeR7.baseMatrix L I h A) := by
  change SpecialLinearGroup.toGL (SpecialLinearConjugateCoordinatesR7.pullback I J A L v h
    (QuadraticSplitUnitaryCoordinatesR7.specialEquiv I F K hquad L e A g.val))=_
  rw [SpecialLinearConjugateCoordinatesR7.pullback_toGL,
    QuadraticSplitUnitaryCoordinatesR7.specialEquiv_toGL]

def homEquiv : (BaseRing I F K hquad L →ₐ[L] A) ≃
    (SpecialLinearCentralizerCoordinateR6.SpecialRing L J (fun _=>0) →ₐ[L] A) :=
  (((AlgHom.liftEquiv F L (RationalRing I F K hquad) A).symm.trans
    (QuadraticUnitarySubalgebraSpecialCoordinateR7.coordinateEquiv I F K hquad ⊤)).trans
    (pointEquiv I J F K hquad L e v h A).toEquiv).trans
    (SpecialLinearCentralizerCoordinateR6.coordinateEquiv L J (fun _=>0)).symm

theorem homEquiv_points (f : BaseRing I F K hquad L →ₐ[L] A) :
    SpecialLinearCentralizerCoordinateR6.toSpecial L J (fun _=>0)
      (homEquiv I J F K hquad L e v h A f)=
    pointEquiv I J F K hquad L e v h A
      (QuadraticUnitarySubalgebraSpecialCoordinateR7.toSpecial I F K hquad ⊤
        (restrict I F K hquad L A f)) :=
  SpecialLinearCentralizerCoordinateR6.toSpecial_fromSpecial L J (fun _=>0) _

variable (B : Type) [CommRing B] [Algebra L B] [Algebra F B] [IsScalarTower F L B]

theorem restrict_comp (f : BaseRing I F K hquad L →ₐ[L] A) (g : A →ₐ[L] B) :
    restrict I F K hquad L B (g.comp f)=
      (g.restrictScalars F).comp (restrict I F K hquad L A f) := by
  ext x
  rfl

theorem pointEquiv_natural (f : A →ₐ[L] B)
    (g : QuadraticUnitarySubalgebraSpecialR7.points I F K hquad ⊤ A) :
    pointEquiv I J F K hquad L e v h B
      (QuadraticUnitarySubalgebraSpecialR7.map I F K hquad ⊤ A B (f.restrictScalars F) g)=
    SpecialLinearWeightBlocksR6.specialMap J (fun _=>0) f.toRingHom
      (pointEquiv I J F K hquad L e v h A g) := by
  apply Subtype.ext
  change SpecialLinearConjugateCoordinatesR7.pullback I J B L v h
    (QuadraticSplitUnitaryCoordinatesR7.specialEquiv I F K hquad L e B
      (QuadraticSplitUnitaryCoordinatesR7.specialMap I F K hquad L A B f g.val))=
    SpecialLinearGroup.map f.toRingHom
      (SpecialLinearConjugateCoordinatesR7.pullback I J A L v h
        (QuadraticSplitUnitaryCoordinatesR7.specialEquiv I F K hquad L e A g.val))
  exact (congrArg (SpecialLinearConjugateCoordinatesR7.pullback I J B L v h)
    (QuadraticSplitUnitaryCoordinatesR7.specialEquiv_natural I F K hquad L e A B f g.val)).trans
      (SpecialLinearConjugateCoordinatesR7.pullback_natural I J A L v h B f _).symm

theorem homEquiv_natural (f : BaseRing I F K hquad L →ₐ[L] A) (g : A →ₐ[L] B) :
    homEquiv I J F K hquad L e v h B (g.comp f)=
      g.comp (homEquiv I J F K hquad L e v h A f) := by
  apply (SpecialLinearCentralizerCoordinateR6.coordinateEquiv L J (fun _=>0)).injective
  change SpecialLinearCentralizerCoordinateR6.toSpecial L J (fun _=>0) _=
    SpecialLinearCentralizerCoordinateR6.toSpecial L J (fun _=>0) _
  rw [homEquiv_points,SpecialLinearCentralizerCoordinateR6.toSpecial_comp,
    homEquiv_points,restrict_comp,QuadraticUnitarySubalgebraSpecialCoordinateR7.toSpecial_comp]
  exact pointEquiv_natural I J F K hquad L e v h A B g _

end Feit.QuadraticSpecialUnitarySplitPointsR7
