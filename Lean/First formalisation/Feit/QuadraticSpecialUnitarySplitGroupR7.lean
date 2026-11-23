import Feit.QuadraticSpecialUnitarySplitHopfR7
import Feit.QuadraticSpecialUnitaryAffineR7
import Feit.ScalarExtensionHopfPullbackR7
import Feit.SpecialLinearCentralizerSchemeR6

/-! Actual categorical group base change of the ambient determinant-one unitary
F-group. Its target is the zero-weight special-linear model.
The coordinate isomorphism was derived from all-algebra explicit conjugate splitting,
and its existing group laws were checked through genuine Hopf squares. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Classical TensorProduct CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.QuadraticSpecialUnitarySplitGroupR7
open Matrix
variable (I J F K : Type) [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Field F] [Finite F] [Field K] [Algebra F K] (hquad : Module.finrank F K=2)
  (L : Type) [Field L] [Algebra F L] (e : K →ₐ[F] L) (v : J ≃ I)
  (h : GeneralLinearGroup I L)
local notation "B₀" => (⊤ : Subalgebra K (Matrix I I K))
local notation "R" => QuadraticSpecialUnitarySplitPointsR7.RationalRing I F K hquad
local notation "S" => SpecialLinearCentralizerCoordinateR6.SpecialRing L J (fun _=>0)

def pullbackGroup : Grp (Over (Spec (CommRingCat.of L))) :=
  (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap F L)))).mapGrp.obj
    (QuadraticSpecialUnitaryAffineR7.group I F K hquad)

def groupIso : pullbackGroup I F K hquad L ≅
    SpecialLinearCentralizerSchemeR6.specialGroup L J (fun _=>0) :=
  ScalarExtensionHopfPullbackR7.groupIso F L R ≪≫
    ScalarExtensionHopfSpecR7.groupIso F L R S
      (QuadraticSpecialUnitarySplitHopfR7.equiv I J F K hquad L e v h)

theorem groupIso_underlying :
    (groupIso I J F K hquad L e v h).hom.hom.hom.left=
      (pullbackSymmetry ..).hom ≫ (pullbackSpecIso F L R).hom ≫
        Spec.map (CommRingCat.ofHom
          (QuadraticSpecialUnitarySplitBaseChangeR7.equiv I J F K hquad L e v h).symm.toRingHom) := by
  change ((_ ≫ _) ≫ _)=(_ ≫ (_ ≫ _))
  rw [Category.assoc]
  rfl

theorem groupIso_projection :
    (groupIso I J F K hquad L e v h).hom.hom.hom.left ≫
      (SpecialLinearCentralizerSchemeR6.specialGroup L J (fun _=>0)).X.hom=
        pullback.snd (QuadraticSpecialUnitaryAffineR7.group I F K hquad).X.hom
          (Spec.map (CommRingCat.ofHom (algebraMap F L))) :=
  (groupIso I J F K hquad L e v h).hom.hom.hom.w

theorem groupIso_inverse :
    GrpObj.inv (X := (pullbackGroup I F K hquad L).X) ≫
      (groupIso I J F K hquad L e v h).hom.hom.hom=
    (groupIso I J F K hquad L e v h).hom.hom.hom ≫
      GrpObj.inv (X := (SpecialLinearCentralizerSchemeR6.specialGroup L J (fun _=>0)).X) :=
  GrpObj.inv_hom _

end Feit.QuadraticSpecialUnitarySplitGroupR7
