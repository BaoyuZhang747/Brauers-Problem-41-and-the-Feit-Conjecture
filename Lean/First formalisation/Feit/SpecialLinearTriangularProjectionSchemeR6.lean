import Feit.SpecialLinearTriangularSchemeR6
import Feit.SpecialLinearCentralizerSchemeR6

/-! Actual morphisms of affine group schemes for the weighted diagonal-block
projection and its section. The maps are derived from the original matrix
operations over every base algebra. Their composite, ambient inclusion square,
and the nilpotence of strict-kernel points are proved literally. -/

noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.SpecialLinearTriangularProjectionSchemeR6

universe u
variable (K I : Type u) [CommRing K] [Fintype I] [DecidableEq I] (w : I → ℤ)

local instance specMonoidal : (algSpec (CommRingCat.of K)).Monoidal :=
  (braidedAlgSpec (R := CommRingCat.of K)).toMonoidal

def projectionPoints : SpecialLinearTriangularHopfR6.points K I w ⟶ SpecialLinearCentralizerHopfR6.points K I w where
  app A := MonCat.ofHom (SpecialLinearWeightedTriangularR6.projection I w A.unop.unop)
  naturality := by
    intro X Y f
    exact MonCat.hom_ext (MonoidHom.ext (fun g =>
      SpecialLinearWeightedTriangularR6.projection_natural I w f.unop.unop.hom.toRingHom g))

def projectionRepresented :
    yonedaMon.obj (Mon.mk (SpecialLinearTriangularHopfR6.coordinateObject K I w)) ⟶
      yonedaMon.obj (Mon.mk (SpecialLinearCentralizerHopfR6.coordinateObject K I w)) :=
  (yonedaMonObjIsoOfRepresentableBy (SpecialLinearTriangularHopfR6.coordinateObject K I w)
    (SpecialLinearTriangularHopfR6.points K I w) (SpecialLinearTriangularHopfR6.represented K I w)).hom ≫
      projectionPoints K I w ≫
  (yonedaMonObjIsoOfRepresentableBy (SpecialLinearCentralizerHopfR6.coordinateObject K I w)
    (SpecialLinearCentralizerHopfR6.points K I w) (SpecialLinearCentralizerHopfR6.represented K I w)).inv

def projectionCoordinateMon : Mon.mk (SpecialLinearTriangularHopfR6.coordinateObject K I w) ⟶
    Mon.mk (SpecialLinearCentralizerHopfR6.coordinateObject K I w) :=
  yonedaMonFullyFaithful.preimage (projectionRepresented K I w)

def projectionCoordinateGroup : Grp.mk (SpecialLinearTriangularHopfR6.coordinateObject K I w) ⟶
    Grp.mk (SpecialLinearCentralizerHopfR6.coordinateObject K I w) :=
  (Grp.fullyFaithfulForget₂Mon ((CommAlgCat.{u} K)ᵒᵖ)).preimage (projectionCoordinateMon K I w)

theorem projectionCoordinate_point (A : CommAlgCat.{u} K)
    (f : op A ⟶ SpecialLinearTriangularHopfR6.coordinateObject K I w) :
    SpecialLinearCentralizerHopfR6.pointMulEquiv K I w A (f ≫ (projectionCoordinateGroup K I w).hom.hom)=
      SpecialLinearWeightedTriangularR6.projection I w A (SpecialLinearTriangularHopfR6.pointMulEquiv K I w A f) := by
  have h := congrArg (fun α => ((α.app (op (op A))).hom f))
    (yonedaMonFullyFaithful.map_preimage (projectionRepresented K I w))
  change (f ≫ (projectionCoordinateGroup K I w).hom.hom)=
    (SpecialLinearCentralizerHopfR6.pointMulEquiv K I w A).symm
      (SpecialLinearWeightedTriangularR6.projection I w A (SpecialLinearTriangularHopfR6.pointMulEquiv K I w A f)) at h
  rw [h,MulEquiv.apply_symm_apply]

def projection : SpecialLinearTriangularSchemeR6.specialGroup K I w ⟶ SpecialLinearCentralizerSchemeR6.specialGroup K I w :=
  ((algSpec (CommRingCat.of K)).mapGrp).map (projectionCoordinateGroup K I w)

theorem projection_point (A : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (SpecialLinearTriangularSchemeR6.specialGroup K I w).X) :
    SpecialLinearCentralizerSchemeR6.pointEquiv K I w A (f ≫ (projection K I w).hom.hom)=
      SpecialLinearWeightedTriangularR6.projection I w A (SpecialLinearTriangularSchemeR6.pointEquiv K I w A f) := by
  change SpecialLinearCentralizerHopfR6.pointMulEquiv K I w A
    ((algSpec.fullyFaithful (R := CommRingCat.of K)).preimage
      (f ≫ (algSpec (CommRingCat.of K)).map (projectionCoordinateGroup K I w).hom.hom))=_
  rw [Functor.FullyFaithful.preimage_comp,Functor.FullyFaithful.preimage_map]
  exact projectionCoordinate_point K I w A _

def inclusionPoints : SpecialLinearCentralizerHopfR6.points K I w ⟶ SpecialLinearTriangularHopfR6.points K I w where
  app A := MonCat.ofHom (SpecialLinearWeightedTriangularR6.inclusion I w A.unop.unop)
  naturality := by
    intro X Y f
    exact MonCat.hom_ext (MonoidHom.ext (fun g =>
      SpecialLinearWeightedTriangularR6.inclusion_natural I w f.unop.unop.hom.toRingHom g))

def inclusionRepresented :
    yonedaMon.obj (Mon.mk (SpecialLinearCentralizerHopfR6.coordinateObject K I w)) ⟶
      yonedaMon.obj (Mon.mk (SpecialLinearTriangularHopfR6.coordinateObject K I w)) :=
  (yonedaMonObjIsoOfRepresentableBy (SpecialLinearCentralizerHopfR6.coordinateObject K I w)
    (SpecialLinearCentralizerHopfR6.points K I w) (SpecialLinearCentralizerHopfR6.represented K I w)).hom ≫
      inclusionPoints K I w ≫
  (yonedaMonObjIsoOfRepresentableBy (SpecialLinearTriangularHopfR6.coordinateObject K I w)
    (SpecialLinearTriangularHopfR6.points K I w) (SpecialLinearTriangularHopfR6.represented K I w)).inv

def inclusionCoordinateMon : Mon.mk (SpecialLinearCentralizerHopfR6.coordinateObject K I w) ⟶
    Mon.mk (SpecialLinearTriangularHopfR6.coordinateObject K I w) :=
  yonedaMonFullyFaithful.preimage (inclusionRepresented K I w)

def inclusionCoordinateGroup : Grp.mk (SpecialLinearCentralizerHopfR6.coordinateObject K I w) ⟶
    Grp.mk (SpecialLinearTriangularHopfR6.coordinateObject K I w) :=
  (Grp.fullyFaithfulForget₂Mon ((CommAlgCat.{u} K)ᵒᵖ)).preimage (inclusionCoordinateMon K I w)

theorem inclusionCoordinate_point (A : CommAlgCat.{u} K)
    (f : op A ⟶ SpecialLinearCentralizerHopfR6.coordinateObject K I w) :
    SpecialLinearTriangularHopfR6.pointMulEquiv K I w A (f ≫ (inclusionCoordinateGroup K I w).hom.hom)=
      SpecialLinearWeightedTriangularR6.inclusion I w A (SpecialLinearCentralizerHopfR6.pointMulEquiv K I w A f) := by
  have h := congrArg (fun α => ((α.app (op (op A))).hom f))
    (yonedaMonFullyFaithful.map_preimage (inclusionRepresented K I w))
  change (f ≫ (inclusionCoordinateGroup K I w).hom.hom)=
    (SpecialLinearTriangularHopfR6.pointMulEquiv K I w A).symm
      (SpecialLinearWeightedTriangularR6.inclusion I w A (SpecialLinearCentralizerHopfR6.pointMulEquiv K I w A f)) at h
  rw [h,MulEquiv.apply_symm_apply]

def inclusion : SpecialLinearCentralizerSchemeR6.specialGroup K I w ⟶ SpecialLinearTriangularSchemeR6.specialGroup K I w :=
  ((algSpec (CommRingCat.of K)).mapGrp).map (inclusionCoordinateGroup K I w)

theorem inclusion_point (A : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (SpecialLinearCentralizerSchemeR6.specialGroup K I w).X) :
    SpecialLinearTriangularSchemeR6.pointEquiv K I w A (f ≫ (inclusion K I w).hom.hom)=
      SpecialLinearWeightedTriangularR6.inclusion I w A (SpecialLinearCentralizerSchemeR6.pointEquiv K I w A f) := by
  change SpecialLinearTriangularHopfR6.pointMulEquiv K I w A
    ((algSpec.fullyFaithful (R := CommRingCat.of K)).preimage
      (f ≫ (algSpec (CommRingCat.of K)).map (inclusionCoordinateGroup K I w).hom.hom))=_
  rw [Functor.FullyFaithful.preimage_comp,Functor.FullyFaithful.preimage_map]
  exact inclusionCoordinate_point K I w A _

theorem inclusion_projection : inclusion K I w ≫ projection K I w=
    𝟙 (SpecialLinearCentralizerSchemeR6.specialGroup K I w) := by
  apply Grp.hom_ext
  apply (SpecialLinearCentralizerSchemeR6.pointEquiv K I w
    (CommAlgCat.of K (SpecialLinearCentralizerCoordinateR6.SpecialRing K I w))).injective
  change SpecialLinearCentralizerSchemeR6.pointEquiv K I w _
    ((𝟙 (SpecialLinearCentralizerSchemeR6.specialGroup K I w).X ≫ (inclusion K I w).hom.hom) ≫
      (projection K I w).hom.hom)=_
  rw [projection_point,inclusion_point,SpecialLinearWeightedTriangularR6.projection_inclusion]
  rfl

theorem projection_entry (A : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶
      (SpecialLinearTriangularSchemeR6.specialGroup K I w).X) (i j : I) :
    (SpecialLinearCentralizerSchemeR6.pointEquiv K I w A (f ≫ (projection K I w).hom.hom)).val.val i j=
      if w i=w j then (SpecialLinearTriangularSchemeR6.pointEquiv K I w A f).val.val i j else 0 := by
  rw [projection_point]
  rfl

theorem strict_kernel_nilpotent (A : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶
      (SpecialLinearTriangularSchemeR6.specialGroup K I w).X)
    (hf : f ≫ (projection K I w).hom.hom=1) :
    IsNilpotent ((SpecialLinearTriangularSchemeR6.pointEquiv K I w A f).val.val-1) := by
  have hker : SpecialLinearTriangularSchemeR6.pointEquiv K I w A f∈
      SpecialLinearWeightedTriangularR6.strictKernel I w A := by
    change SpecialLinearWeightedTriangularR6.projection I w A
      (SpecialLinearTriangularSchemeR6.pointEquiv K I w A f)=1
    rw [← projection_point,hf,map_one]
  exact SpecialLinearWeightedTriangularR6.strict_isNilpotent I w A
    ⟨SpecialLinearTriangularSchemeR6.pointEquiv K I w A f,hker⟩

end Feit.SpecialLinearTriangularProjectionSchemeR6
