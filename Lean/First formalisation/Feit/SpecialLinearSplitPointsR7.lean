import Feit.SpecialLinearConjugateCoordinatesR7
import Feit.SpecialLinearCentralizerCoordinateR6

/-! The actual ambient SL coordinate functor after scalar extension,
with an explicitly chosen conjugating matrix and index equivalence.
Every algebra point retains the literal inverse-conjugation matrix. -/
noncomputable section
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
namespace Feit.SpecialLinearSplitPointsR7
open Matrix
universe u
variable (I J F L : Type u) [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [CommRing F] [CommRing L] [Algebra F L] (v : J ≃ I) (h : GeneralLinearGroup I L)

abbrev RationalRing := SpecialLinearCentralizerCoordinateR6.SpecialRing F I (fun _=>0)
instance rationalCommRing : CommRing (RationalRing I F) :=
  inferInstanceAs (CommRing (GeneralLinearCentralizerCoordinateR6.CentralizerRing F I (fun _=>0) ⧸
    SpecialLinearCentralizerCoordinateR6.determinantIdeal F I (fun _=>0)))
abbrev BaseRing := L ⊗[F] RationalRing I F
instance baseCommRing : CommRing (BaseRing I F L) :=
  Algebra.TensorProduct.instCommRing (R := F) (A := L) (B := RationalRing I F)

variable (A : Type u) [CommRing A] [Algebra L A] [Algebra F A] [IsScalarTower F L A]

def restrict (f : BaseRing I F L →ₐ[L] A) : RationalRing I F →ₐ[F] A :=
  (AlgHom.liftEquiv F L (RationalRing I F) A).symm f

def pointEquiv : SpecialLinearWeightBlocksR6.specialCentralizer I (fun _=>0) A ≃*
    SpecialLinearWeightBlocksR6.specialCentralizer J (fun _=>0) A :=
  ((SpecialLinearWeightProperR6.zeroEquiv I A).trans
    (SpecialLinearConjugateCoordinatesR7.pullback I J A L v h)).trans
    (SpecialLinearWeightProperR6.zeroEquiv J A).symm

theorem pointEquiv_toGL (g : SpecialLinearWeightBlocksR6.specialCentralizer I (fun _=>0) A) :
    SpecialLinearGroup.toGL (pointEquiv I J L v h A g).val=
      Units.mapEquiv (Matrix.reindexRingEquiv A v.symm).toMulEquiv
        ((GeneralLinearInnerSchemeR7.baseMatrix L I h A)⁻¹ *
          SpecialLinearGroup.toGL g.val * GeneralLinearInnerSchemeR7.baseMatrix L I h A) :=
  SpecialLinearConjugateCoordinatesR7.pullback_toGL I J A L v h g.val

def homEquiv : (BaseRing I F L →ₐ[L] A) ≃
    (SpecialLinearCentralizerCoordinateR6.SpecialRing L J (fun _=>0) →ₐ[L] A) :=
  (((AlgHom.liftEquiv F L (RationalRing I F) A).symm.trans
    (SpecialLinearCentralizerCoordinateR6.coordinateEquiv F I (fun _=>0))).trans
    (pointEquiv I J L v h A).toEquiv).trans
    (SpecialLinearCentralizerCoordinateR6.coordinateEquiv L J (fun _=>0)).symm

theorem homEquiv_points (f : BaseRing I F L →ₐ[L] A) :
    SpecialLinearCentralizerCoordinateR6.toSpecial L J (fun _=>0)
      (homEquiv I J F L v h A f)=
    pointEquiv I J L v h A
      (SpecialLinearCentralizerCoordinateR6.toSpecial F I (fun _=>0) (restrict I F L A f)) :=
  SpecialLinearCentralizerCoordinateR6.toSpecial_fromSpecial L J (fun _=>0) _

variable (B : Type u) [CommRing B] [Algebra L B] [Algebra F B] [IsScalarTower F L B]

theorem restrict_comp (f : BaseRing I F L →ₐ[L] A) (g : A →ₐ[L] B) :
    restrict I F L B (g.comp f)=(g.restrictScalars F).comp (restrict I F L A f) := by
  ext x
  rfl

theorem pointEquiv_natural (f : A →ₐ[L] B)
    (g : SpecialLinearWeightBlocksR6.specialCentralizer I (fun _=>0) A) :
    pointEquiv I J L v h B (SpecialLinearWeightBlocksR6.specialMap I (fun _=>0) f.toRingHom g)=
      SpecialLinearWeightBlocksR6.specialMap J (fun _=>0) f.toRingHom
        (pointEquiv I J L v h A g) := by
  apply Subtype.ext
  exact (SpecialLinearConjugateCoordinatesR7.pullback_natural I J A L v h B f g.val).symm

theorem homEquiv_natural (f : BaseRing I F L →ₐ[L] A) (g : A →ₐ[L] B) :
    homEquiv I J F L v h B (g.comp f)=g.comp (homEquiv I J F L v h A f) := by
  apply (SpecialLinearCentralizerCoordinateR6.coordinateEquiv L J (fun _=>0)).injective
  change SpecialLinearCentralizerCoordinateR6.toSpecial L J (fun _=>0) _=
    SpecialLinearCentralizerCoordinateR6.toSpecial L J (fun _=>0) _
  rw [homEquiv_points,SpecialLinearCentralizerCoordinateR6.toSpecial_comp,
    homEquiv_points,restrict_comp,SpecialLinearCentralizerCoordinateR6.toSpecial_comp]
  exact pointEquiv_natural I J L v h A B g _

end Feit.SpecialLinearSplitPointsR7
