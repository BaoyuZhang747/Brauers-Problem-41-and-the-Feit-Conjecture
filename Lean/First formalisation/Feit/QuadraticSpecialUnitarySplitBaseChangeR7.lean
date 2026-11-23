import Feit.QuadraticSpecialUnitarySplitPointsR7
import Feit.TowerAlgHomRepresentabilityR7

/-! The explicit natural splitting of the actual ambient quadratic SU
functor induces its coordinate-algebra isomorphism. The arbitrary actual
matrix h and reindexing v remain visible in the universal matrix diagram. -/
noncomputable section
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
namespace Feit.QuadraticSpecialUnitarySplitBaseChangeR7

private theorem represented_precompose (F L R S : Type) [CommRing F] [CommRing L]
    [Algebra F L] [CommRing R] [Algebra F R] [Algebra L R] [IsScalarTower F L R]
    [CommRing S] [Algebra F S] [Algebra L S] [IsScalarTower F L S]
    (E : ∀ (A : Type) [CommRing A] [Algebra F A] [Algebra L A] [IsScalarTower F L A],
      (R →ₐ[L] A) ≃ (S →ₐ[L] A))
    (hE : ∀ (A B : Type) [CommRing A] [Algebra F A] [Algebra L A] [IsScalarTower F L A]
      [CommRing B] [Algebra F B] [Algebra L B] [IsScalarTower F L B]
      (f : R →ₐ[L] A) (g : A →ₐ[L] B), E B (g.comp f)=g.comp (E A f))
    (A : Type) [CommRing A] [Algebra F A] [Algebra L A] [IsScalarTower F L A]
    (f : S →ₐ[L] A) :
    E A (f.comp (TowerAlgHomRepresentabilityR7.equiv F L R S E hE).toAlgHom)=f := by
  rw [hE]
  change f.comp (E S ((E S).symm (AlgHom.id L S)))=f
  rw [Equiv.apply_symm_apply]
  rfl

open Matrix QuadraticSpecialUnitarySplitPointsR7
variable (I J F K : Type) [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Field F] [Finite F] [Field K] [Algebra F K] (hquad : Module.finrank F K=2)
  (L : Type) [Field L] [Algebra F L] (e : K →ₐ[F] L) (v : J ≃ I)
  (h : GeneralLinearGroup I L)
local instance baseTower : IsScalarTower F L (BaseRing I F K hquad L) :=
  TensorProduct.isScalarTower_left (R := F) (M := L)
    (N := RationalRing I F K hquad) (R' := L) (R'₂ := F)
local notation "R" => BaseRing I F K hquad L
local notation "S" => SpecialLinearCentralizerCoordinateR6.SpecialRing L J (fun _=>0)

def equiv : R ≃ₐ[L] S :=
  TowerAlgHomRepresentabilityR7.equiv F L R S
    (fun A _ _ _ _ => homEquiv I J F K hquad L e v h A)
    (fun A B _ _ _ _ _ _ _ _ f g => homEquiv_natural I J F K hquad L e v h A B f g)

theorem homEquiv_equiv :
    homEquiv I J F K hquad L e v h S (equiv I J F K hquad L e v h).toAlgHom=AlgHom.id L S := by
  change (homEquiv I J F K hquad L e v h S) ((homEquiv I J F K hquad L e v h S).symm _)=_
  exact Equiv.apply_symm_apply _ _

variable (A : Type) [CommRing A] [Algebra L A] [Algebra F A] [IsScalarTower F L A]

theorem homEquiv_precompose (f : S →ₐ[L] A) :
    homEquiv I J F K hquad L e v h A (f.comp (equiv I J F K hquad L e v h).toAlgHom)=f := by
  exact represented_precompose F L R S
    (fun T _ _ _ _ => homEquiv I J F K hquad L e v h T)
    (fun T V _ _ _ _ _ _ _ _ f g => homEquiv_natural I J F K hquad L e v h T V f g) A f

theorem points_diagram (f : S →ₐ[L] A) :
    pointEquiv I J F K hquad L e v h A
      (QuadraticUnitarySubalgebraSpecialCoordinateR7.toSpecial I F K hquad ⊤
        (restrict I F K hquad L A (f.comp (equiv I J F K hquad L e v h).toAlgHom)))=
    SpecialLinearCentralizerCoordinateR6.toSpecial L J (fun _=>0) f := by
  rw [←homEquiv_points,homEquiv_precompose]

theorem matrix_diagram (f : S →ₐ[L] A) :
    Units.mapEquiv (Matrix.reindexRingEquiv A v.symm).toMulEquiv
      ((GeneralLinearInnerSchemeR7.baseMatrix L I h A)⁻¹ *
        QuadraticSplitUnitaryCoordinatesR7.equiv I F K hquad L e A
          (QuadraticUnitarySubalgebraSpecialCoordinateR7.toSpecial I F K hquad ⊤
            (restrict I F K hquad L A (f.comp (equiv I J F K hquad L e v h).toAlgHom))).val.val *
              GeneralLinearInnerSchemeR7.baseMatrix L I h A)=
    SpecialLinearGroup.toGL (SpecialLinearCentralizerCoordinateR6.toSpecial L J (fun _=>0) f).val :=
  (pointEquiv_toGL I J F K hquad L e v h A _).symm.trans
    (congrArg (fun g : SpecialLinearWeightBlocksR6.specialCentralizer J (fun _=>0) A =>
      SpecialLinearGroup.toGL g.val) (points_diagram I J F K hquad L e v h A f))

end Feit.QuadraticSpecialUnitarySplitBaseChangeR7
