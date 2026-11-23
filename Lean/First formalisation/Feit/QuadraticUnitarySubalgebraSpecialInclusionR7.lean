import Feit.QuadraticSpecialUnitaryAffineR7

/-! The actual lower SU group is a closed F-subgroup of the actual ambient
SU group. The map is constructed from the literal natural inclusion on
all algebra points; its GU inclusion square and factorization criterion
are proved, with no density or supplied morphism premise. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.QuadraticUnitarySubalgebraSpecialInclusionR7
open QuadraticUnitarySubalgebraSpecialHopfR7 QuadraticUnitarySubalgebraSpecialCoordinateR7

universe u
variable (I F K : Type u) [Fintype I] [DecidableEq I]
  [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K=2) (E : Subalgebra K (Matrix I I K))

local instance lowerCommRing : CommRing (LowerRing I F K hquad E) :=
  inferInstanceAs (CommRing (QuadraticUnitarySubalgebraCoordinateR7.AmbientRing I F K hquad ⧸
    QuadraticUnitarySubalgebraCoordinateR7.equationIdeal I F K hquad E))

local instance specialCommRing : CommRing (SpecialRing I F K hquad E) :=
  inferInstanceAs (CommRing (LowerRing I F K hquad E ⧸ determinantIdeal I F K hquad E))

local instance specMonoidal : (algSpec (CommRingCat.of F)).Monoidal :=
  (braidedAlgSpec (R := CommRingCat.of F)).toMonoidal

def pointInclusion (A : Type u) [CommRing A] [Algebra F A] :
    QuadraticUnitarySubalgebraSpecialR7.points I F K hquad E A →*
      QuadraticUnitarySubalgebraSpecialR7.points I F K hquad ⊤ A where
  toFun g := ⟨g.val,by rw [QuadraticUnitarySubalgebraTopR7.special_points_top]; trivial⟩
  map_one' := rfl
  map_mul' _ _ := rfl

def inclusionPoints : points I F K hquad E ⟶ points I F K hquad ⊤ where
  app A := MonCat.ofHom (pointInclusion I F K hquad E A.unop.unop)
  naturality := by
    intro X Y f
    apply MonCat.hom_ext
    apply MonoidHom.ext
    intro g
    rfl

def inclusionRepresented :
    yonedaMon.obj (Mon.mk (coordinateObject I F K hquad E)) ⟶
      yonedaMon.obj (Mon.mk (coordinateObject I F K hquad ⊤)) :=
  (yonedaMonObjIsoOfRepresentableBy (coordinateObject I F K hquad E)
    (points I F K hquad E) (represented I F K hquad E)).hom ≫
      inclusionPoints I F K hquad E ≫
  (yonedaMonObjIsoOfRepresentableBy (coordinateObject I F K hquad ⊤)
    (points I F K hquad ⊤) (represented I F K hquad ⊤)).inv

def inclusionCoordinateMon : Mon.mk (coordinateObject I F K hquad E) ⟶
    Mon.mk (coordinateObject I F K hquad ⊤) :=
  yonedaMonFullyFaithful.preimage (inclusionRepresented I F K hquad E)

def inclusionCoordinateGroup : Grp.mk (coordinateObject I F K hquad E) ⟶
    Grp.mk (coordinateObject I F K hquad ⊤) :=
  (Grp.fullyFaithfulForget₂Mon ((CommAlgCat.{u} F)ᵒᵖ)).preimage
    (inclusionCoordinateMon I F K hquad E)

theorem inclusionCoordinate_point (A : CommAlgCat.{u} F)
    (f : op A ⟶ coordinateObject I F K hquad E) :
    pointMulEquiv I F K hquad ⊤ A (f ≫ (inclusionCoordinateGroup I F K hquad E).hom.hom)=
      pointInclusion I F K hquad E A (pointMulEquiv I F K hquad E A f) := by
  have h := congrArg (fun α => ((α.app (op (op A))).hom f))
    (yonedaMonFullyFaithful.map_preimage (inclusionRepresented I F K hquad E))
  change (f ≫ (inclusionCoordinateGroup I F K hquad E).hom.hom)=
    (pointMulEquiv I F K hquad ⊤ A).symm
      (pointInclusion I F K hquad E A (pointMulEquiv I F K hquad E A f)) at h
  rw [h,MulEquiv.apply_symm_apply]

def inclusion : QuadraticUnitarySubalgebraSpecialSchemeR7.group I F K hquad E ⟶
    QuadraticSpecialUnitaryAffineR7.group I F K hquad :=
  ((algSpec (CommRingCat.of F)).mapGrp).map (inclusionCoordinateGroup I F K hquad E)

theorem inclusion_raw_point (A : CommAlgCat.{u} F)
    (f : (algSpec (CommRingCat.of F)).obj (op A) ⟶
      (QuadraticUnitarySubalgebraSpecialSchemeR7.group I F K hquad E).X) :
    QuadraticUnitarySubalgebraSpecialSchemeR7.pointEquiv I F K hquad ⊤ A
      (f ≫ (inclusion I F K hquad E).hom.hom)=
      pointInclusion I F K hquad E A
        (QuadraticUnitarySubalgebraSpecialSchemeR7.pointEquiv I F K hquad E A f) := by
  change pointMulEquiv I F K hquad ⊤ A
    ((algSpec.fullyFaithful (R := CommRingCat.of F)).preimage
      (f ≫ (algSpec (CommRingCat.of F)).map (inclusionCoordinateGroup I F K hquad E).hom.hom))=_
  rw [Functor.FullyFaithful.preimage_comp,Functor.FullyFaithful.preimage_map]
  exact inclusionCoordinate_point I F K hquad E A _

theorem inclusion_point (A : CommAlgCat.{u} F)
    (f : (algSpec (CommRingCat.of F)).obj (op A) ⟶
      (QuadraticUnitarySubalgebraSpecialSchemeR7.group I F K hquad E).X) :
    QuadraticSpecialUnitaryAffineR7.pointEquiv I F K hquad A
      (f ≫ (inclusion I F K hquad E).hom.hom)=
      (QuadraticUnitarySubalgebraSpecialSchemeR7.pointEquiv I F K hquad E A f).val := by
  rw [QuadraticSpecialUnitaryAffineR7.pointEquiv_apply,inclusion_raw_point]
  rfl

theorem inclusion_ambient : inclusion I F K hquad E ≫ QuadraticSpecialUnitaryAffineR7.inclusion I F K hquad=
    QuadraticUnitarySubalgebraSpecialSchemeR7.inclusion I F K hquad E ≫
      QuadraticUnitarySubalgebraSchemeR7.inclusion I F K hquad E := by
  apply Grp.hom_ext
  apply (QuadraticUnitaryAffineR7.pointEquiv I F K hquad
    (CommAlgCat.of F (QuadraticUnitarySubalgebraSpecialCoordinateR7.SpecialRing I F K hquad E))).injective
  change QuadraticUnitaryAffineR7.pointEquiv I F K hquad _
    ((𝟙 (QuadraticUnitarySubalgebraSpecialSchemeR7.group I F K hquad E).X ≫
      (inclusion I F K hquad E).hom.hom) ≫ (QuadraticSpecialUnitaryAffineR7.inclusion I F K hquad).hom.hom)=
    QuadraticUnitaryAffineR7.pointEquiv I F K hquad _
      ((𝟙 (QuadraticUnitarySubalgebraSpecialSchemeR7.group I F K hquad E).X ≫
        (QuadraticUnitarySubalgebraSpecialSchemeR7.inclusion I F K hquad E).hom.hom) ≫
          (QuadraticUnitarySubalgebraSchemeR7.inclusion I F K hquad E).hom.hom)
  let A : CommAlgCat.{u} F := CommAlgCat.of F (SpecialRing I F K hquad E)
  let p : (algSpec (CommRingCat.of F)).obj (op A) ⟶
      (QuadraticUnitarySubalgebraSpecialSchemeR7.group I F K hquad E).X := 𝟙 _
  have hl := QuadraticSpecialUnitaryAffineR7.inclusion_point I F K hquad A
    (p ≫ (inclusion I F K hquad E).hom.hom)
  have hl' := congrArg
    (fun x : QuadraticSplitUnitaryCoordinatesR7.special I F K hquad A => x.val)
    (inclusion_point I F K hquad E A p)
  have hr := QuadraticUnitarySubalgebraSchemeR7.inclusion_point I F K hquad E A
    (p ≫ (QuadraticUnitarySubalgebraSpecialSchemeR7.inclusion I F K hquad E).hom.hom)
  have hr' := congrArg
    (fun x : QuadraticUnitarySubalgebraPointsR7.points I F K hquad E A => x.val)
    (QuadraticUnitarySubalgebraSpecialSchemeR7.inclusion_point I F K hquad E A p)
  exact (hl.trans hl').trans (hr.trans hr').symm

theorem inclusion_isClosedImmersion : IsClosedImmersion (inclusion I F K hquad E).hom.hom.left := by
  letI := QuadraticSpecialUnitaryAffineR7.inclusion_isClosedImmersion I F K hquad
  letI := QuadraticUnitarySubalgebraSpecialSchemeR7.inclusion_isClosedImmersion I F K hquad E
  letI := QuadraticUnitarySubalgebraSchemeR7.inclusion_isClosedImmersion I F K hquad E
  haveI : IsClosedImmersion ((inclusion I F K hquad E).hom.hom.left ≫
      (QuadraticSpecialUnitaryAffineR7.inclusion I F K hquad).hom.hom.left) := by
    change IsClosedImmersion ((inclusion I F K hquad E ≫
      QuadraticSpecialUnitaryAffineR7.inclusion I F K hquad).hom.hom.left)
    rw [inclusion_ambient]
    change IsClosedImmersion
      ((QuadraticUnitarySubalgebraSpecialSchemeR7.inclusion I F K hquad E).hom.hom.left ≫
        (QuadraticUnitarySubalgebraSchemeR7.inclusion I F K hquad E).hom.hom.left)
    infer_instance
  exact IsClosedImmersion.of_comp_isClosedImmersion
    (inclusion I F K hquad E).hom.hom.left
    (QuadraticSpecialUnitaryAffineR7.inclusion I F K hquad).hom.hom.left

theorem factors_iff (A : CommAlgCat.{u} F)
    (f : (algSpec (CommRingCat.of F)).obj (op A) ⟶ (QuadraticSpecialUnitaryAffineR7.group I F K hquad).X) :
    (∃ g : (algSpec (CommRingCat.of F)).obj (op A) ⟶
      (QuadraticUnitarySubalgebraSpecialSchemeR7.group I F K hquad E).X,
      g ≫ (inclusion I F K hquad E).hom.hom=f) ↔
      QuadraticSpecialUnitaryAffineR7.pointEquiv I F K hquad A f∈
        QuadraticUnitarySubalgebraSpecialR7.points I F K hquad E A := by
  constructor
  · rintro ⟨g,rfl⟩
    rw [inclusion_point]
    exact (QuadraticUnitarySubalgebraSpecialSchemeR7.pointEquiv I F K hquad E A g).property
  · intro hf
    refine ⟨(QuadraticUnitarySubalgebraSpecialSchemeR7.pointEquiv I F K hquad E A).symm
      ⟨QuadraticSpecialUnitaryAffineR7.pointEquiv I F K hquad A f,hf⟩,?_⟩
    apply (QuadraticSpecialUnitaryAffineR7.pointEquiv I F K hquad A).injective
    rw [inclusion_point,MulEquiv.apply_symm_apply]

end Feit.QuadraticUnitarySubalgebraSpecialInclusionR7
