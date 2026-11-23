import Feit.SpecialLinearTriangularSchemeR6
import Feit.SpecialLinearAmbientSchemeR6
import Feit.SpecialLinearTriangularProjectionSchemeR6

/-! The actual determinant-one weighted triangular group is a closed subgroup
of ambient SL and is precisely the original weight-flag stabilizer on every
base algebra. Its diagonal section agrees with the existing SL centralizer inclusion. -/

noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Matrix
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.SpecialLinearTriangularAmbientR6

universe u
variable (K I : Type u) [CommRing K] [Fintype I] [DecidableEq I] (w : I → ℤ)

local instance specMonoidal : (algSpec (CommRingCat.of K)).Monoidal :=
  (braidedAlgSpec (R := CommRingCat.of K)).toMonoidal

/-- The actual SL matrix, regarded in the zero-weight ambient model. -/
def forgetWeights (A : Type u) [CommRing A] :
    SpecialLinearWeightedTriangularR6.specialTriangularGroup I w A →*
      SpecialLinearWeightBlocksR6.specialCentralizer I (fun _ => 0) A where
  toFun g := ⟨g.val,by rw [SpecialLinearWeightProperR6.special_zero_eq_top];trivial⟩
  map_one' := rfl
  map_mul' g h := rfl

def ambientInclusionPoints : SpecialLinearTriangularHopfR6.points K I w ⟶ SpecialLinearCentralizerHopfR6.points K I (fun _ => 0) where
  app A := MonCat.ofHom (forgetWeights I w A.unop.unop)
  naturality := by
    intro X Y f
    exact MonCat.hom_ext (MonoidHom.ext (fun g =>
      (show forgetWeights I w Y.unop.unop (SpecialLinearWeightedTriangularR6.specialMap I w f.unop.unop.hom.toRingHom g)=SpecialLinearWeightBlocksR6.specialMap I (fun _ => 0) f.unop.unop.hom.toRingHom (forgetWeights I w X.unop.unop g) from rfl)))

def ambientInclusionRepresented :
    yonedaMon.obj (Mon.mk (SpecialLinearTriangularHopfR6.coordinateObject K I w)) ⟶
      yonedaMon.obj (Mon.mk (SpecialLinearCentralizerHopfR6.coordinateObject K I (fun _ => 0))) :=
  (yonedaMonObjIsoOfRepresentableBy (SpecialLinearTriangularHopfR6.coordinateObject K I w)
    (SpecialLinearTriangularHopfR6.points K I w) (SpecialLinearTriangularHopfR6.represented K I w)).hom ≫
      ambientInclusionPoints K I w ≫
  (yonedaMonObjIsoOfRepresentableBy (SpecialLinearCentralizerHopfR6.coordinateObject K I (fun _ => 0))
    (SpecialLinearCentralizerHopfR6.points K I (fun _ => 0)) (SpecialLinearCentralizerHopfR6.represented K I (fun _ => 0))).inv

def ambientInclusionCoordinateMon : Mon.mk (SpecialLinearTriangularHopfR6.coordinateObject K I w) ⟶
    Mon.mk (SpecialLinearCentralizerHopfR6.coordinateObject K I (fun _ => 0)) :=
  yonedaMonFullyFaithful.preimage (ambientInclusionRepresented K I w)

def ambientInclusionCoordinateGroup : Grp.mk (SpecialLinearTriangularHopfR6.coordinateObject K I w) ⟶
    Grp.mk (SpecialLinearCentralizerHopfR6.coordinateObject K I (fun _ => 0)) :=
  (Grp.fullyFaithfulForget₂Mon ((CommAlgCat.{u} K)ᵒᵖ)).preimage (ambientInclusionCoordinateMon K I w)

theorem ambientInclusionCoordinate_point (A : CommAlgCat.{u} K)
    (f : op A ⟶ SpecialLinearTriangularHopfR6.coordinateObject K I w) :
    SpecialLinearCentralizerHopfR6.pointMulEquiv K I (fun _ => 0) A (f ≫ (ambientInclusionCoordinateGroup K I w).hom.hom)=
      forgetWeights I w A (SpecialLinearTriangularHopfR6.pointMulEquiv K I w A f) := by
  have h := congrArg (fun α => ((α.app (op (op A))).hom f))
    (yonedaMonFullyFaithful.map_preimage (ambientInclusionRepresented K I w))
  change (f ≫ (ambientInclusionCoordinateGroup K I w).hom.hom)=
    (SpecialLinearCentralizerHopfR6.pointMulEquiv K I (fun _ => 0) A).symm
      (forgetWeights I w A (SpecialLinearTriangularHopfR6.pointMulEquiv K I w A f)) at h
  rw [h,MulEquiv.apply_symm_apply]

def ambientInclusion : SpecialLinearTriangularSchemeR6.specialGroup K I w ⟶ SpecialLinearCentralizerSchemeR6.specialGroup K I (fun _ => 0) :=
  ((algSpec (CommRingCat.of K)).mapGrp).map (ambientInclusionCoordinateGroup K I w)

theorem ambientInclusion_point (A : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (SpecialLinearTriangularSchemeR6.specialGroup K I w).X) :
    SpecialLinearCentralizerSchemeR6.pointEquiv K I (fun _ => 0) A (f ≫ (ambientInclusion K I w).hom.hom)=
      forgetWeights I w A (SpecialLinearTriangularSchemeR6.pointEquiv K I w A f) := by
  change SpecialLinearCentralizerHopfR6.pointMulEquiv K I (fun _ => 0) A
    ((algSpec.fullyFaithful (R := CommRingCat.of K)).preimage
      (f ≫ (algSpec (CommRingCat.of K)).map (ambientInclusionCoordinateGroup K I w).hom.hom))=_
  rw [Functor.FullyFaithful.preimage_comp,Functor.FullyFaithful.preimage_map]
  exact ambientInclusionCoordinate_point K I w A _


theorem ambientPointEquiv_inclusion (A : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶
      (SpecialLinearTriangularSchemeR6.specialGroup K I w).X) :
    SpecialLinearAmbientSchemeR6.ambientPointEquiv K I A
      (f ≫ (ambientInclusion K I w).hom.hom)=
        (SpecialLinearTriangularSchemeR6.pointEquiv K I w A f).val := by
  change SpecialLinearWeightProperR6.zeroEquiv I A
    (SpecialLinearCentralizerSchemeR6.pointEquiv K I (fun _ => 0) A
      (f ≫ (ambientInclusion K I w).hom.hom))=_
  rw [ambientInclusion_point]
  rfl

def ambientPullback :
    SpecialLinearCentralizerCoordinateR6.SpecialRing K I (fun _ => 0) →ₐ[K]
      SpecialLinearTriangularCoordinateR6.SpecialRing K I w :=
  (ambientInclusionCoordinateGroup K I w).hom.hom.unop.hom

theorem ambientPullback_entry (i j : I) :
    ambientPullback K I w
      (SpecialLinearCentralizerCoordinateR6.specialQuotient K I (fun _ => 0)
        (GeneralLinearCentralizerCoordinateR6.quotientMap K I (fun _ => 0)
          (GeneralLinearCoordinateAlgebraR6.entry K I i j)))=
      SpecialLinearTriangularCoordinateR6.specialQuotient K I w
        (GeneralLinearTriangularCoordinateR6.quotientMap K I w
          (GeneralLinearCoordinateAlgebraR6.entry K I i j)) := by
  have h := congrArg (fun g : SpecialLinearWeightBlocksR6.specialCentralizer I (fun _ => 0)
      (SpecialLinearTriangularCoordinateR6.SpecialRing K I w) => g.val.val i j)
    (ambientInclusionCoordinate_point K I w
      (CommAlgCat.of K (SpecialLinearTriangularCoordinateR6.SpecialRing K I w)) (𝟙 _))
  exact h

theorem ambientPullback_original :
    (ambientPullback K I w).comp
      ((SpecialLinearCentralizerCoordinateR6.specialQuotient K I (fun _ => 0)).comp
        (GeneralLinearCentralizerCoordinateR6.quotientMap K I (fun _ => 0)))=
    (SpecialLinearTriangularCoordinateR6.specialQuotient K I w).comp
      (GeneralLinearTriangularCoordinateR6.quotientMap K I w) := by
  apply GeneralLinearDiagonalHopfR6.coordinate_algHom_ext K I
    (A := SpecialLinearTriangularCoordinateR6.SpecialRing K I w)
  intro i j
  exact ambientPullback_entry K I w i j

theorem ambientPullback_surjective : Function.Surjective (ambientPullback K I w) := by
  intro a
  obtain ⟨b,hb⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨c,hc⟩ := Ideal.Quotient.mk_surjective b
  refine ⟨SpecialLinearCentralizerCoordinateR6.specialQuotient K I (fun _ => 0)
    (GeneralLinearCentralizerCoordinateR6.quotientMap K I (fun _ => 0) c),?_⟩
  have h := AlgHom.congr_fun (ambientPullback_original K I w) c
  exact h.trans ((congrArg (SpecialLinearTriangularCoordinateR6.specialQuotient K I w) hc).trans hb)

theorem ambientInclusion_underlying : (ambientInclusion K I w).hom.hom.left=
    Spec.map (CommRingCat.ofHom (ambientPullback K I w).toRingHom) := rfl

theorem ambientInclusion_isClosedImmersion :
    IsClosedImmersion (ambientInclusion K I w).hom.hom.left := by
  rw [ambientInclusion_underlying]
  exact IsClosedImmersion.spec_of_surjective _ (ambientPullback_surjective K I w)

theorem factors_iff (A : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶
      (SpecialLinearCentralizerSchemeR6.specialGroup K I (fun _ => 0)).X) :
    (∃ g : (algSpec (CommRingCat.of K)).obj (op A) ⟶
      (SpecialLinearTriangularSchemeR6.specialGroup K I w).X,
      g ≫ (ambientInclusion K I w).hom.hom=f) ↔
      SpecialLinearAmbientSchemeR6.ambientPointEquiv K I A f∈
        SpecialLinearWeightedTriangularR6.specialTriangularGroup I w A := by
  constructor
  · rintro ⟨g,rfl⟩
    rw [ambientPointEquiv_inclusion]
    exact (SpecialLinearTriangularSchemeR6.pointEquiv K I w A g).property
  · intro hf
    let s : SpecialLinearWeightedTriangularR6.specialTriangularGroup I w A :=
      ⟨SpecialLinearAmbientSchemeR6.ambientPointEquiv K I A f,hf⟩
    refine ⟨(SpecialLinearTriangularSchemeR6.pointEquiv K I w A).symm s,?_⟩
    apply (SpecialLinearAmbientSchemeR6.ambientPointEquiv K I A).injective
    rw [ambientPointEquiv_inclusion,MulEquiv.apply_symm_apply]

theorem factors_iff_flag_stabilizer (A : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶
      (SpecialLinearCentralizerSchemeR6.specialGroup K I (fun _ => 0)).X) :
    (∃ g : (algSpec (CommRingCat.of K)).obj (op A) ⟶
      (SpecialLinearTriangularSchemeR6.specialGroup K I w).X,
      g ≫ (ambientInclusion K I w).hom.hom=f) ↔ ∀ t,
      (fun x => (SpecialLinearAmbientSchemeR6.ambientPointEquiv K I A f).val*ᵥx) ''
        (GeneralLinearWeightedFlagR6.flagSpace I w A t:Set (I → A))=
          GeneralLinearWeightedFlagR6.flagSpace I w A t :=
  (factors_iff K I w A f).trans
    (SpecialLinearWeightedTriangularR6.mem_iff_flag_stabilizer I w A _)

theorem section_ambient : SpecialLinearTriangularProjectionSchemeR6.inclusion K I w ≫
    ambientInclusion K I w=SpecialLinearAmbientSchemeR6.ambientInclusion K I w := by
  apply Grp.hom_ext
  apply (SpecialLinearAmbientSchemeR6.ambientPointEquiv K I
    (CommAlgCat.of K (SpecialLinearCentralizerCoordinateR6.SpecialRing K I w))).injective
  change SpecialLinearAmbientSchemeR6.ambientPointEquiv K I _
    ((𝟙 (SpecialLinearCentralizerSchemeR6.specialGroup K I w).X ≫
      (SpecialLinearTriangularProjectionSchemeR6.inclusion K I w).hom.hom) ≫
      (ambientInclusion K I w).hom.hom)=
    SpecialLinearAmbientSchemeR6.ambientPointEquiv K I _
      (𝟙 (SpecialLinearCentralizerSchemeR6.specialGroup K I w).X ≫
        (SpecialLinearAmbientSchemeR6.ambientInclusion K I w).hom.hom)
  rw [ambientPointEquiv_inclusion,SpecialLinearTriangularProjectionSchemeR6.inclusion_point,
    SpecialLinearAmbientSchemeR6.ambientPointEquiv_inclusion]
  rfl

end Feit.SpecialLinearTriangularAmbientR6
