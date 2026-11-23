import Feit.SpecialLinearSplitHopfR7
import Feit.ScalarExtensionHopfPullbackR7
import Feit.SpecialLinearCentralizerSchemeR6

/-! Actual categorical scalar extension of ambient SL, retaining the
specified inverse conjugation and reindexing in its underlying Spec map.
The Hopf comparison proves compatibility with the existing group law. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped TensorProduct CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.SpecialLinearSplitGroupR7
open Matrix
variable (I J F L : Type) [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [CommRing F] [CommRing L] [Algebra F L] (v : J ≃ I) (h : GeneralLinearGroup I L)
local notation "R" => SpecialLinearSplitPointsR7.RationalRing I F
local notation "S" => SpecialLinearCentralizerCoordinateR6.SpecialRing L J (fun _=>0)

def pullbackGroup : Grp (Over (Spec (CommRingCat.of L))) :=
  (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap F L)))).mapGrp.obj
    (SpecialLinearCentralizerSchemeR6.specialGroup F I (fun _=>0))

def groupIso : pullbackGroup I F L ≅ SpecialLinearCentralizerSchemeR6.specialGroup L J (fun _=>0) :=
  ScalarExtensionHopfPullbackR7.groupIso F L R ≪≫
    ScalarExtensionHopfSpecR7.groupIso F L R S (SpecialLinearSplitHopfR7.equiv I J F L v h)

theorem groupIso_underlying : (groupIso I J F L v h).hom.hom.hom.left=
    (pullbackSymmetry ..).hom ≫ (pullbackSpecIso F L R).hom ≫
      Spec.map (CommRingCat.ofHom (SpecialLinearSplitBaseChangeR7.equiv I J F L v h).symm.toRingHom) := by
  change ((_ ≫ _) ≫ _)=(_ ≫ (_ ≫ _))
  rw [Category.assoc]
  rfl

theorem groupIso_projection : (groupIso I J F L v h).hom.hom.hom.left ≫
    (SpecialLinearCentralizerSchemeR6.specialGroup L J (fun _=>0)).X.hom=
      pullback.snd (SpecialLinearCentralizerSchemeR6.specialGroup F I (fun _=>0)).X.hom
        (Spec.map (CommRingCat.ofHom (algebraMap F L))) :=
  (groupIso I J F L v h).hom.hom.hom.w

end Feit.SpecialLinearSplitGroupR7
