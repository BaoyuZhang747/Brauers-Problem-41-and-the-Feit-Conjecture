import Feit.StandardWeightBlockCoordinatesR6
import Feit.GeneralLinearCentralizerSchemeR6
import Feit.SpecialLinearCentralizerSchemeR6

/-! The actual coefficient-natural simultaneous row/column reindexings induce
isomorphisms of the represented GL and SL centralizer group schemes. The final
standard block schemes use exactly the original weight-fiber dimensions and
retain explicit matrix-entry formulas. No reductivity or Levi axiom is used. -/

noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit
namespace WeightCentralizerReindexSchemeR6
open WeightCentralizerReindexR6 StandardWeightBlockCoordinatesR6

universe u
variable (K I J : Type u) [CommRing K] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] (e : I ≃ J) (w : I → ℤ) (v : J → ℤ)
  (hw : ∀ i,v (e i)=w i)

/-- The two literal mutually inverse permutation matrices between the index types. -/
def forwardMatrix (A : Type*) [CommRing A] : Matrix J I A :=
  (1 : Matrix I I A).submatrix e.symm id

def backwardMatrix (A : Type*) [CommRing A] : Matrix I J A :=
  (1 : Matrix I I A).submatrix id e.symm

theorem forward_backward (A : Type*) [CommRing A] :
    forwardMatrix I J e A * backwardMatrix I J e A=1 := by
  change (1 : Matrix I I A).submatrix e.symm (Equiv.refl I) *
    (1 : Matrix I I A).submatrix (Equiv.refl I) e.symm=1
  rw [Matrix.submatrix_mul_equiv,Matrix.mul_one,Matrix.submatrix_one_equiv]

theorem backward_forward (A : Type*) [CommRing A] :
    backwardMatrix I J e A * forwardMatrix I J e A=1 := by
  change (1 : Matrix I I A).submatrix id e.symm *
    (1 : Matrix I I A).submatrix e.symm id=1
  rw [Matrix.submatrix_mul_equiv,Matrix.mul_one,Matrix.submatrix_id_id]

theorem permutation_conjugation (A : Type*) [CommRing A] (M : Matrix I I A) :
    forwardMatrix I J e A * M * backwardMatrix I J e A=Matrix.reindex e e M := by
  change (1 : Matrix I I A).submatrix e.symm (Equiv.refl I) * M *
    (1 : Matrix I I A).submatrix (Equiv.refl I) e.symm=Matrix.reindex e e M
  rw [Matrix.one_submatrix_mul,Matrix.mul_submatrix_one]
  rfl

local instance specMonoidal : (algSpec (CommRingCat.of K)).Monoidal :=
  (braidedAlgSpec (R := CommRingCat.of K)).toMonoidal

def linearPointsIso : GeneralLinearCentralizerHopfR6.points K I w ≅ GeneralLinearCentralizerHopfR6.points K J v :=
  NatIso.ofComponents (fun A => (centralizerEquiv e w v hw A.unop.unop).toMonCatIso)
    (fun f => MonCat.hom_ext (MonoidHom.ext (fun g =>
      centralizerEquiv_natural e w v hw f.unop.unop.hom.toRingHom g)))

def linearRepresentedPointsIso :
    yonedaMon.obj (Mon.mk (GeneralLinearCentralizerHopfR6.coordinateObject K I w)) ≅
      yonedaMon.obj (Mon.mk (GeneralLinearCentralizerHopfR6.coordinateObject K J v)) :=
  yonedaMonObjIsoOfRepresentableBy (GeneralLinearCentralizerHopfR6.coordinateObject K I w)
      (GeneralLinearCentralizerHopfR6.points K I w) (GeneralLinearCentralizerHopfR6.represented K I w) ≪≫
    linearPointsIso K I J e w v hw ≪≫
    (yonedaMonObjIsoOfRepresentableBy (GeneralLinearCentralizerHopfR6.coordinateObject K J v)
      (GeneralLinearCentralizerHopfR6.points K J v) (GeneralLinearCentralizerHopfR6.represented K J v)).symm

def linearCoordinateMonIso : Mon.mk (GeneralLinearCentralizerHopfR6.coordinateObject K I w) ≅
    Mon.mk (GeneralLinearCentralizerHopfR6.coordinateObject K J v) :=
  yonedaMonFullyFaithful.preimageIso (linearRepresentedPointsIso K I J e w v hw)

def linearCoordinateGroupIso : Grp.mk (GeneralLinearCentralizerHopfR6.coordinateObject K I w) ≅
    Grp.mk (GeneralLinearCentralizerHopfR6.coordinateObject K J v) :=
  (Grp.fullyFaithfulForget₂Mon ((CommAlgCat.{u} K)ᵒᵖ)).preimageIso
    (linearCoordinateMonIso K I J e w v hw)

theorem linearCoordinateGroupIso_point (A : CommAlgCat.{u} K)
    (f : op A ⟶ GeneralLinearCentralizerHopfR6.coordinateObject K I w) :
    GeneralLinearCentralizerHopfR6.pointMulEquiv K J v A
      (f ≫ (linearCoordinateGroupIso K I J e w v hw).hom.hom.hom)=
      centralizerEquiv e w v hw A (GeneralLinearCentralizerHopfR6.pointMulEquiv K I w A f) := by
  have h := congrArg (fun α => ((α.app (op (op A))).hom f))
    (yonedaMonFullyFaithful.map_preimage (linearRepresentedPointsIso K I J e w v hw).hom)
  change (f ≫ (linearCoordinateGroupIso K I J e w v hw).hom.hom.hom)=
    (GeneralLinearCentralizerHopfR6.pointMulEquiv K J v A).symm
      (centralizerEquiv e w v hw A (GeneralLinearCentralizerHopfR6.pointMulEquiv K I w A f)) at h
  rw [h,MulEquiv.apply_symm_apply]

def linearSchemeIso : GeneralLinearCentralizerSchemeR6.centralizerGroup K I w ≅ GeneralLinearCentralizerSchemeR6.centralizerGroup K J v :=
  ((algSpec (CommRingCat.of K)).mapGrp).mapIso (linearCoordinateGroupIso K I J e w v hw)

theorem linearSchemeIso_point (A : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (GeneralLinearCentralizerSchemeR6.centralizerGroup K I w).X) :
    GeneralLinearCentralizerSchemeR6.pointEquiv K J v A (f ≫ (linearSchemeIso K I J e w v hw).hom.hom.hom)=
      centralizerEquiv e w v hw A (GeneralLinearCentralizerSchemeR6.pointEquiv K I w A f) := by
  change GeneralLinearCentralizerHopfR6.pointMulEquiv K J v A
    ((algSpec.fullyFaithful (R := CommRingCat.of K)).preimage
      (f ≫ (algSpec (CommRingCat.of K)).map
        (linearCoordinateGroupIso K I J e w v hw).hom.hom.hom))=_
  rw [Functor.FullyFaithful.preimage_comp,Functor.FullyFaithful.preimage_map]
  exact linearCoordinateGroupIso_point K I J e w v hw A _

theorem linearSchemeIso_entry (A : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (GeneralLinearCentralizerSchemeR6.centralizerGroup K I w).X)
    (i j : J) :
    (GeneralLinearCentralizerSchemeR6.pointEquiv K J v A
      (f ≫ (linearSchemeIso K I J e w v hw).hom.hom.hom)).val.val i j=
      (GeneralLinearCentralizerSchemeR6.pointEquiv K I w A f).val.val (e.symm i) (e.symm j) := by
  rw [linearSchemeIso_point]
  rfl

def specialPointsIso : SpecialLinearCentralizerHopfR6.points K I w ≅ SpecialLinearCentralizerHopfR6.points K J v :=
  NatIso.ofComponents (fun A => (specialCentralizerEquiv e w v hw A.unop.unop).toMonCatIso)
    (fun f => MonCat.hom_ext (MonoidHom.ext (fun g =>
      specialCentralizerEquiv_natural e w v hw f.unop.unop.hom.toRingHom g)))

def specialRepresentedPointsIso :
    yonedaMon.obj (Mon.mk (SpecialLinearCentralizerHopfR6.coordinateObject K I w)) ≅
      yonedaMon.obj (Mon.mk (SpecialLinearCentralizerHopfR6.coordinateObject K J v)) :=
  yonedaMonObjIsoOfRepresentableBy (SpecialLinearCentralizerHopfR6.coordinateObject K I w)
      (SpecialLinearCentralizerHopfR6.points K I w) (SpecialLinearCentralizerHopfR6.represented K I w) ≪≫
    specialPointsIso K I J e w v hw ≪≫
    (yonedaMonObjIsoOfRepresentableBy (SpecialLinearCentralizerHopfR6.coordinateObject K J v)
      (SpecialLinearCentralizerHopfR6.points K J v) (SpecialLinearCentralizerHopfR6.represented K J v)).symm

def specialCoordinateMonIso : Mon.mk (SpecialLinearCentralizerHopfR6.coordinateObject K I w) ≅
    Mon.mk (SpecialLinearCentralizerHopfR6.coordinateObject K J v) :=
  yonedaMonFullyFaithful.preimageIso (specialRepresentedPointsIso K I J e w v hw)

def specialCoordinateGroupIso : Grp.mk (SpecialLinearCentralizerHopfR6.coordinateObject K I w) ≅
    Grp.mk (SpecialLinearCentralizerHopfR6.coordinateObject K J v) :=
  (Grp.fullyFaithfulForget₂Mon ((CommAlgCat.{u} K)ᵒᵖ)).preimageIso
    (specialCoordinateMonIso K I J e w v hw)

theorem specialCoordinateGroupIso_point (A : CommAlgCat.{u} K)
    (f : op A ⟶ SpecialLinearCentralizerHopfR6.coordinateObject K I w) :
    SpecialLinearCentralizerHopfR6.pointMulEquiv K J v A
      (f ≫ (specialCoordinateGroupIso K I J e w v hw).hom.hom.hom)=
      specialCentralizerEquiv e w v hw A (SpecialLinearCentralizerHopfR6.pointMulEquiv K I w A f) := by
  have h := congrArg (fun α => ((α.app (op (op A))).hom f))
    (yonedaMonFullyFaithful.map_preimage (specialRepresentedPointsIso K I J e w v hw).hom)
  change (f ≫ (specialCoordinateGroupIso K I J e w v hw).hom.hom.hom)=
    (SpecialLinearCentralizerHopfR6.pointMulEquiv K J v A).symm
      (specialCentralizerEquiv e w v hw A (SpecialLinearCentralizerHopfR6.pointMulEquiv K I w A f)) at h
  rw [h,MulEquiv.apply_symm_apply]

def specialSchemeIso : SpecialLinearCentralizerSchemeR6.specialGroup K I w ≅ SpecialLinearCentralizerSchemeR6.specialGroup K J v :=
  ((algSpec (CommRingCat.of K)).mapGrp).mapIso (specialCoordinateGroupIso K I J e w v hw)

theorem specialSchemeIso_point (A : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (SpecialLinearCentralizerSchemeR6.specialGroup K I w).X) :
    SpecialLinearCentralizerSchemeR6.pointEquiv K J v A (f ≫ (specialSchemeIso K I J e w v hw).hom.hom.hom)=
      specialCentralizerEquiv e w v hw A (SpecialLinearCentralizerSchemeR6.pointEquiv K I w A f) := by
  change SpecialLinearCentralizerHopfR6.pointMulEquiv K J v A
    ((algSpec.fullyFaithful (R := CommRingCat.of K)).preimage
      (f ≫ (algSpec (CommRingCat.of K)).map
        (specialCoordinateGroupIso K I J e w v hw).hom.hom.hom))=_
  rw [Functor.FullyFaithful.preimage_comp,Functor.FullyFaithful.preimage_map]
  exact specialCoordinateGroupIso_point K I J e w v hw A _

theorem specialSchemeIso_entry (A : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (SpecialLinearCentralizerSchemeR6.specialGroup K I w).X)
    (i j : J) :
    (SpecialLinearCentralizerSchemeR6.pointEquiv K J v A
      (f ≫ (specialSchemeIso K I J e w v hw).hom.hom.hom)).val.val i j=
      (SpecialLinearCentralizerSchemeR6.pointEquiv K I w A f).val.val (e.symm i) (e.symm j) := by
  rw [specialSchemeIso_point]
  rfl

theorem special_inclusion_point (A : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶
      (SpecialLinearCentralizerSchemeR6.specialGroup K I w).X) :
    (f ≫ (specialSchemeIso K I J e w v hw).hom.hom.hom) ≫
      (SpecialLinearCentralizerSchemeR6.inclusion K J v).hom.hom=
    (f ≫ (SpecialLinearCentralizerSchemeR6.inclusion K I w).hom.hom) ≫
      (linearSchemeIso K I J e w v hw).hom.hom.hom := by
  apply (GeneralLinearCentralizerSchemeR6.pointEquiv K J v A).injective
  rw [SpecialLinearCentralizerSchemeR6.inclusion_point,specialSchemeIso_point,
    linearSchemeIso_point,SpecialLinearCentralizerSchemeR6.inclusion_point]
  apply Subtype.ext
  exact specialEquiv_toGL e A _

theorem special_inclusion_square :
    (specialSchemeIso K I J e w v hw).hom ≫ SpecialLinearCentralizerSchemeR6.inclusion K J v=
      SpecialLinearCentralizerSchemeR6.inclusion K I w ≫ (linearSchemeIso K I J e w v hw).hom := by
  apply Grp.hom_ext
  have h := special_inclusion_point K I J e w v hw
    (CommAlgCat.of K (SpecialLinearCentralizerCoordinateR6.SpecialRing K I w))
    (𝟙 (SpecialLinearCentralizerSchemeR6.specialGroup K I w).X)
  change (𝟙 (SpecialLinearCentralizerSchemeR6.specialGroup K I w).X ≫
      (specialSchemeIso K I J e w v hw).hom.hom.hom) ≫
        (SpecialLinearCentralizerSchemeR6.inclusion K J v).hom.hom=
      (𝟙 (SpecialLinearCentralizerSchemeR6.specialGroup K I w).X ≫
        (SpecialLinearCentralizerSchemeR6.inclusion K I w).hom.hom) ≫
        (linearSchemeIso K I J e w v hw).hom.hom.hom at h
  simp only [Category.id_comp] at h
  exact h

theorem linearSchemeIso_conjugation (A : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶
      (GeneralLinearCentralizerSchemeR6.centralizerGroup K I w).X) :
    (GeneralLinearCentralizerSchemeR6.pointEquiv K J v A
      (f ≫ (linearSchemeIso K I J e w v hw).hom.hom.hom)).val.val=
    forwardMatrix I J e A * (GeneralLinearCentralizerSchemeR6.pointEquiv K I w A f).val.val *
      backwardMatrix I J e A := by
  rw [permutation_conjugation]
  apply Matrix.ext
  intro i j
  exact linearSchemeIso_entry K I J e w v hw A f i j

theorem specialSchemeIso_conjugation (A : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶
      (SpecialLinearCentralizerSchemeR6.specialGroup K I w).X) :
    (SpecialLinearCentralizerSchemeR6.pointEquiv K J v A
      (f ≫ (specialSchemeIso K I J e w v hw).hom.hom.hom)).val.val=
    forwardMatrix I J e A * (SpecialLinearCentralizerSchemeR6.pointEquiv K I w A f).val.val *
      backwardMatrix I J e A := by
  rw [permutation_conjugation]
  apply Matrix.ext
  intro i j
  exact specialSchemeIso_entry K I J e w v hw A f i j

end WeightCentralizerReindexSchemeR6

namespace StandardWeightBlockSchemeR6
open StandardWeightBlockCoordinatesR6 WeightCentralizerReindexSchemeR6
open WeightedZeroGradeBlocksR3 (Weight Fiber)

universe u
variable (K I : Type u) [CommRing K] [Fintype I] [DecidableEq I] (w : I → ℤ)

/-- Universe lift only: the finite blocks and their dimensions are unchanged. -/
abbrev SchemeIndex := ULift.{u} (BlockIndex I w)

def schemeIndexEquiv : I ≃ SchemeIndex I w := (blockIndexEquiv I w).trans Equiv.ulift.symm

def schemeWeights (i : SchemeIndex I w) : ℤ := standardWeights I w i.down

theorem schemeWeights_index (i : I) : schemeWeights I w (schemeIndexEquiv I w i)=w i :=
  standardWeights_index I w i

def linearIso : GeneralLinearCentralizerSchemeR6.centralizerGroup K I w ≅
    GeneralLinearCentralizerSchemeR6.centralizerGroup K (SchemeIndex I w) (schemeWeights I w) :=
  linearSchemeIso K I (SchemeIndex I w) (schemeIndexEquiv I w) w (schemeWeights I w)
    (schemeWeights_index I w)

def specialIso : SpecialLinearCentralizerSchemeR6.specialGroup K I w ≅
    SpecialLinearCentralizerSchemeR6.specialGroup K (SchemeIndex I w) (schemeWeights I w) :=
  specialSchemeIso K I (SchemeIndex I w) (schemeIndexEquiv I w) w (schemeWeights I w)
    (schemeWeights_index I w)

theorem linearIso_entry (A : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶
      (GeneralLinearCentralizerSchemeR6.centralizerGroup K I w).X)
    (a b : Weight w) (i : Fin (blockDimension I w a)) (j : Fin (blockDimension I w b)) :
    (GeneralLinearCentralizerSchemeR6.pointEquiv K (SchemeIndex I w) (schemeWeights I w) A
      (f ≫ (linearIso K I w).hom.hom.hom)).val.val (ULift.up ⟨a,i⟩) (ULift.up ⟨b,j⟩)=
      (GeneralLinearCentralizerSchemeR6.pointEquiv K I w A f).val.val
        ((Fintype.equivFin (Fiber w a)).symm i).val ((Fintype.equivFin (Fiber w b)).symm j).val :=
  linearSchemeIso_entry K I (SchemeIndex I w) (schemeIndexEquiv I w) w (schemeWeights I w)
    (schemeWeights_index I w) A f (ULift.up ⟨a,i⟩) (ULift.up ⟨b,j⟩)

theorem specialIso_entry (A : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶
      (SpecialLinearCentralizerSchemeR6.specialGroup K I w).X)
    (a b : Weight w) (i : Fin (blockDimension I w a)) (j : Fin (blockDimension I w b)) :
    (SpecialLinearCentralizerSchemeR6.pointEquiv K (SchemeIndex I w) (schemeWeights I w) A
      (f ≫ (specialIso K I w).hom.hom.hom)).val.val (ULift.up ⟨a,i⟩) (ULift.up ⟨b,j⟩)=
      (SpecialLinearCentralizerSchemeR6.pointEquiv K I w A f).val.val
        ((Fintype.equivFin (Fiber w a)).symm i).val ((Fintype.equivFin (Fiber w b)).symm j).val :=
  specialSchemeIso_entry K I (SchemeIndex I w) (schemeIndexEquiv I w) w (schemeWeights I w)
    (schemeWeights_index I w) A f (ULift.up ⟨a,i⟩) (ULift.up ⟨b,j⟩)

end StandardWeightBlockSchemeR6
end Feit
