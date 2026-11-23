import Feit.GeneralLinearTriangularSchemeR6
import Feit.GeneralLinearCentralizerSchemeR6

/-! Actual morphisms of affine group schemes for the weighted diagonal-block
projection and its section. The maps are derived from the original matrix
operations over every base algebra. Their composite, ambient inclusion square,
and the nilpotence of strict-kernel points are proved literally. -/

noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.GeneralLinearTriangularProjectionSchemeR6

universe u
variable (K I : Type u) [CommRing K] [Fintype I] [DecidableEq I] (w : I → ℤ)

local instance specMonoidal : (algSpec (CommRingCat.of K)).Monoidal :=
  (braidedAlgSpec (R := CommRingCat.of K)).toMonoidal

def projectionPoints : GeneralLinearTriangularHopfR6.points K I w ⟶ GeneralLinearCentralizerHopfR6.points K I w where
  app A := MonCat.ofHom (GeneralLinearWeightedTriangularR6.projection I w A.unop.unop)
  naturality := by
    intro X Y f
    exact MonCat.hom_ext (MonoidHom.ext (fun g =>
      GeneralLinearWeightedTriangularR6.projection_natural I w f.unop.unop.hom.toRingHom g))

def projectionRepresented :
    yonedaMon.obj (Mon.mk (GeneralLinearTriangularHopfR6.coordinateObject K I w)) ⟶
      yonedaMon.obj (Mon.mk (GeneralLinearCentralizerHopfR6.coordinateObject K I w)) :=
  (yonedaMonObjIsoOfRepresentableBy (GeneralLinearTriangularHopfR6.coordinateObject K I w)
    (GeneralLinearTriangularHopfR6.points K I w) (GeneralLinearTriangularHopfR6.represented K I w)).hom ≫
      projectionPoints K I w ≫
  (yonedaMonObjIsoOfRepresentableBy (GeneralLinearCentralizerHopfR6.coordinateObject K I w)
    (GeneralLinearCentralizerHopfR6.points K I w) (GeneralLinearCentralizerHopfR6.represented K I w)).inv

def projectionCoordinateMon : Mon.mk (GeneralLinearTriangularHopfR6.coordinateObject K I w) ⟶
    Mon.mk (GeneralLinearCentralizerHopfR6.coordinateObject K I w) :=
  yonedaMonFullyFaithful.preimage (projectionRepresented K I w)

def projectionCoordinateGroup : Grp.mk (GeneralLinearTriangularHopfR6.coordinateObject K I w) ⟶
    Grp.mk (GeneralLinearCentralizerHopfR6.coordinateObject K I w) :=
  (Grp.fullyFaithfulForget₂Mon ((CommAlgCat.{u} K)ᵒᵖ)).preimage (projectionCoordinateMon K I w)

theorem projectionCoordinate_point (A : CommAlgCat.{u} K)
    (f : op A ⟶ GeneralLinearTriangularHopfR6.coordinateObject K I w) :
    GeneralLinearCentralizerHopfR6.pointMulEquiv K I w A (f ≫ (projectionCoordinateGroup K I w).hom.hom)=
      GeneralLinearWeightedTriangularR6.projection I w A (GeneralLinearTriangularHopfR6.pointMulEquiv K I w A f) := by
  have h := congrArg (fun α => ((α.app (op (op A))).hom f))
    (yonedaMonFullyFaithful.map_preimage (projectionRepresented K I w))
  change (f ≫ (projectionCoordinateGroup K I w).hom.hom)=
    (GeneralLinearCentralizerHopfR6.pointMulEquiv K I w A).symm
      (GeneralLinearWeightedTriangularR6.projection I w A (GeneralLinearTriangularHopfR6.pointMulEquiv K I w A f)) at h
  rw [h,MulEquiv.apply_symm_apply]

def projection : GeneralLinearTriangularSchemeR6.triangularScheme K I w ⟶ GeneralLinearCentralizerSchemeR6.centralizerGroup K I w :=
  ((algSpec (CommRingCat.of K)).mapGrp).map (projectionCoordinateGroup K I w)

theorem projection_point (A : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (GeneralLinearTriangularSchemeR6.triangularScheme K I w).X) :
    GeneralLinearCentralizerSchemeR6.pointEquiv K I w A (f ≫ (projection K I w).hom.hom)=
      GeneralLinearWeightedTriangularR6.projection I w A (GeneralLinearTriangularSchemeR6.pointEquiv K I w A f) := by
  change GeneralLinearCentralizerHopfR6.pointMulEquiv K I w A
    ((algSpec.fullyFaithful (R := CommRingCat.of K)).preimage
      (f ≫ (algSpec (CommRingCat.of K)).map (projectionCoordinateGroup K I w).hom.hom))=_
  rw [Functor.FullyFaithful.preimage_comp,Functor.FullyFaithful.preimage_map]
  exact projectionCoordinate_point K I w A _

def inclusionPoints : GeneralLinearCentralizerHopfR6.points K I w ⟶ GeneralLinearTriangularHopfR6.points K I w where
  app A := MonCat.ofHom (GeneralLinearWeightedTriangularR6.inclusion I w A.unop.unop)
  naturality := by
    intro X Y f
    exact MonCat.hom_ext (MonoidHom.ext (fun g =>
      GeneralLinearWeightedTriangularR6.inclusion_natural I w f.unop.unop.hom.toRingHom g))

def inclusionRepresented :
    yonedaMon.obj (Mon.mk (GeneralLinearCentralizerHopfR6.coordinateObject K I w)) ⟶
      yonedaMon.obj (Mon.mk (GeneralLinearTriangularHopfR6.coordinateObject K I w)) :=
  (yonedaMonObjIsoOfRepresentableBy (GeneralLinearCentralizerHopfR6.coordinateObject K I w)
    (GeneralLinearCentralizerHopfR6.points K I w) (GeneralLinearCentralizerHopfR6.represented K I w)).hom ≫
      inclusionPoints K I w ≫
  (yonedaMonObjIsoOfRepresentableBy (GeneralLinearTriangularHopfR6.coordinateObject K I w)
    (GeneralLinearTriangularHopfR6.points K I w) (GeneralLinearTriangularHopfR6.represented K I w)).inv

def inclusionCoordinateMon : Mon.mk (GeneralLinearCentralizerHopfR6.coordinateObject K I w) ⟶
    Mon.mk (GeneralLinearTriangularHopfR6.coordinateObject K I w) :=
  yonedaMonFullyFaithful.preimage (inclusionRepresented K I w)

def inclusionCoordinateGroup : Grp.mk (GeneralLinearCentralizerHopfR6.coordinateObject K I w) ⟶
    Grp.mk (GeneralLinearTriangularHopfR6.coordinateObject K I w) :=
  (Grp.fullyFaithfulForget₂Mon ((CommAlgCat.{u} K)ᵒᵖ)).preimage (inclusionCoordinateMon K I w)

theorem inclusionCoordinate_point (A : CommAlgCat.{u} K)
    (f : op A ⟶ GeneralLinearCentralizerHopfR6.coordinateObject K I w) :
    GeneralLinearTriangularHopfR6.pointMulEquiv K I w A (f ≫ (inclusionCoordinateGroup K I w).hom.hom)=
      GeneralLinearWeightedTriangularR6.inclusion I w A (GeneralLinearCentralizerHopfR6.pointMulEquiv K I w A f) := by
  have h := congrArg (fun α => ((α.app (op (op A))).hom f))
    (yonedaMonFullyFaithful.map_preimage (inclusionRepresented K I w))
  change (f ≫ (inclusionCoordinateGroup K I w).hom.hom)=
    (GeneralLinearTriangularHopfR6.pointMulEquiv K I w A).symm
      (GeneralLinearWeightedTriangularR6.inclusion I w A (GeneralLinearCentralizerHopfR6.pointMulEquiv K I w A f)) at h
  rw [h,MulEquiv.apply_symm_apply]

def inclusion : GeneralLinearCentralizerSchemeR6.centralizerGroup K I w ⟶ GeneralLinearTriangularSchemeR6.triangularScheme K I w :=
  ((algSpec (CommRingCat.of K)).mapGrp).map (inclusionCoordinateGroup K I w)

theorem inclusion_point (A : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (GeneralLinearCentralizerSchemeR6.centralizerGroup K I w).X) :
    GeneralLinearTriangularSchemeR6.pointEquiv K I w A (f ≫ (inclusion K I w).hom.hom)=
      GeneralLinearWeightedTriangularR6.inclusion I w A (GeneralLinearCentralizerSchemeR6.pointEquiv K I w A f) := by
  change GeneralLinearTriangularHopfR6.pointMulEquiv K I w A
    ((algSpec.fullyFaithful (R := CommRingCat.of K)).preimage
      (f ≫ (algSpec (CommRingCat.of K)).map (inclusionCoordinateGroup K I w).hom.hom))=_
  rw [Functor.FullyFaithful.preimage_comp,Functor.FullyFaithful.preimage_map]
  exact inclusionCoordinate_point K I w A _

theorem inclusion_projection : inclusion K I w ≫ projection K I w=
    𝟙 (GeneralLinearCentralizerSchemeR6.centralizerGroup K I w) := by
  apply Grp.hom_ext
  apply (GeneralLinearCentralizerSchemeR6.pointEquiv K I w
    (CommAlgCat.of K (GeneralLinearCentralizerCoordinateR6.CentralizerRing K I w))).injective
  change GeneralLinearCentralizerSchemeR6.pointEquiv K I w _
    ((𝟙 (GeneralLinearCentralizerSchemeR6.centralizerGroup K I w).X ≫ (inclusion K I w).hom.hom) ≫
      (projection K I w).hom.hom)=_
  rw [projection_point,inclusion_point,GeneralLinearWeightedTriangularR6.projection_inclusion]
  rfl

theorem inclusion_ambient : inclusion K I w ≫ GeneralLinearTriangularSchemeR6.inclusion K I w=
    GeneralLinearCentralizerSchemeR6.inclusion K I w := by
  apply Grp.hom_ext
  apply (GeneralLinearAffineGroupR6.pointEquiv K I
    (CommAlgCat.of K (GeneralLinearCentralizerCoordinateR6.CentralizerRing K I w))).injective
  change GeneralLinearAffineGroupR6.pointEquiv K I _
    ((𝟙 (GeneralLinearCentralizerSchemeR6.centralizerGroup K I w).X ≫ (inclusion K I w).hom.hom) ≫
      (GeneralLinearTriangularSchemeR6.inclusion K I w).hom.hom)=
    GeneralLinearAffineGroupR6.pointEquiv K I _
      (𝟙 (GeneralLinearCentralizerSchemeR6.centralizerGroup K I w).X ≫
        (GeneralLinearCentralizerSchemeR6.inclusion K I w).hom.hom)
  rw [GeneralLinearTriangularSchemeR6.inclusion_point,inclusion_point,
    GeneralLinearCentralizerSchemeR6.inclusion_point]
  rfl

theorem projection_entry (A : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶
      (GeneralLinearTriangularSchemeR6.triangularScheme K I w).X) (i j : I) :
    (GeneralLinearCentralizerSchemeR6.pointEquiv K I w A (f ≫ (projection K I w).hom.hom)).val.val i j=
      if w i=w j then (GeneralLinearTriangularSchemeR6.pointEquiv K I w A f).val.val i j else 0 := by
  rw [projection_point]
  rfl

theorem strict_kernel_nilpotent (A : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶
      (GeneralLinearTriangularSchemeR6.triangularScheme K I w).X)
    (hf : f ≫ (projection K I w).hom.hom=1) :
    IsNilpotent ((GeneralLinearTriangularSchemeR6.pointEquiv K I w A f).val.val-1) := by
  have hker : GeneralLinearTriangularSchemeR6.pointEquiv K I w A f∈
      GeneralLinearWeightedTriangularR6.strictKernel I w A := by
    change GeneralLinearWeightedTriangularR6.projection I w A
      (GeneralLinearTriangularSchemeR6.pointEquiv K I w A f)=1
    rw [← projection_point,hf,map_one]
  exact GeneralLinearWeightedTriangularR6.strict_isNilpotent I w A
    ⟨GeneralLinearTriangularSchemeR6.pointEquiv K I w A f,hker⟩

end Feit.GeneralLinearTriangularProjectionSchemeR6
