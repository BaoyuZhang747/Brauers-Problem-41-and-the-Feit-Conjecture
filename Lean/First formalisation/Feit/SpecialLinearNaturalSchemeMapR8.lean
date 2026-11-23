import Feit.SpecialLinearAmbientSchemeR6

/-! A natural homomorphism of literal SL matrix groups on all test algebras
is represented on the existing zero-weight SL group scheme. The generic
construction retains the point formula and has a pointwise extensionality
theorem; concrete polynomial operations discharge its naturality argument. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Matrix
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.SpecialLinearNaturalSchemeMapR8
open SpecialLinearCentralizerHopfR6 SpecialLinearWeightBlocksR6 SpecialLinearWeightProperR6
universe u
variable (K I : Type u) [CommRing K] [Fintype I] [DecidableEq I]
  (a : ∀ (A : Type u) [CommRing A] [Algebra K A], SpecialLinearGroup I A →* SpecialLinearGroup I A)
  (ha : ∀ (A B : Type u) [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    (f : A →ₐ[K] B) (g : SpecialLinearGroup I A),
    SpecialLinearGroup.map f.toRingHom (a A g)=a B (SpecialLinearGroup.map f.toRingHom g))

def zeroMap (A : Type u) [CommRing A] [Algebra K A] :
    specialCentralizer I (fun _=>0) A →* specialCentralizer I (fun _=>0) A :=
  (zeroEquiv I A).symm.toMonoidHom.comp ((a A).comp (zeroEquiv I A).toMonoidHom)

include ha in
theorem zeroMap_natural (A B : Type u) [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (f : A →ₐ[K] B)
    (g : specialCentralizer I (fun _=>0) A) :
    specialMap I (fun _=>0) f.toRingHom (zeroMap K I a A g)=
      zeroMap K I a B (specialMap I (fun _=>0) f.toRingHom g) := by
  apply Subtype.ext
  exact ha A B f g.val

def pointsMap : points K I (fun _=>0) ⟶ points K I (fun _=>0) where
  app A := MonCat.ofHom (zeroMap K I a A.unop.unop)
  naturality := by
    intro X Y f
    apply MonCat.hom_ext
    apply MonoidHom.ext
    intro g
    exact (zeroMap_natural K I a ha _ _ f.unop.unop.hom g).symm

def representedMap :
    yonedaMon.obj (Mon.mk (coordinateObject K I (fun _=>0))) ⟶
      yonedaMon.obj (Mon.mk (coordinateObject K I (fun _=>0))) :=
  (yonedaMonObjIsoOfRepresentableBy (coordinateObject K I (fun _=>0))
    (points K I (fun _=>0)) (represented K I (fun _=>0))).hom ≫
    pointsMap K I a ha ≫
  (yonedaMonObjIsoOfRepresentableBy (coordinateObject K I (fun _=>0))
    (points K I (fun _=>0)) (represented K I (fun _=>0))).inv

def coordinateMonMap : Mon.mk (coordinateObject K I (fun _=>0)) ⟶
    Mon.mk (coordinateObject K I (fun _=>0)) :=
  yonedaMonFullyFaithful.preimage (representedMap K I a ha)

def coordinateGroupMap : Grp.mk (coordinateObject K I (fun _=>0)) ⟶
    Grp.mk (coordinateObject K I (fun _=>0)) :=
  (Grp.fullyFaithfulForget₂Mon ((CommAlgCat.{u} K)ᵒᵖ)).preimage (coordinateMonMap K I a ha)

theorem coordinateGroupMap_point (A : CommAlgCat.{u} K)
    (f : op A ⟶ coordinateObject K I (fun _=>0)) :
    pointMulEquiv K I (fun _=>0) A (f ≫ (coordinateGroupMap K I a ha).hom.hom)=
      zeroMap K I a A (pointMulEquiv K I (fun _=>0) A f) := by
  have hh := congrArg (fun α=>((α.app (op (op A))).hom f))
    (yonedaMonFullyFaithful.map_preimage (representedMap K I a ha))
  change (f ≫ (coordinateGroupMap K I a ha).hom.hom)=
    (pointMulEquiv K I (fun _=>0) A).symm
      (zeroMap K I a A (pointMulEquiv K I (fun _=>0) A f)) at hh
  rw [hh,MulEquiv.apply_symm_apply]

local instance specMonoidal : (algSpec (CommRingCat.of K)).Monoidal :=
  (braidedAlgSpec (R := CommRingCat.of K)).toMonoidal

def schemeMap : SpecialLinearCentralizerSchemeR6.specialGroup K I (fun _=>0) ⟶
    SpecialLinearCentralizerSchemeR6.specialGroup K I (fun _=>0) :=
  ((algSpec (CommRingCat.of K)).mapGrp).map (coordinateGroupMap K I a ha)

theorem schemeMap_raw_point (A : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶
      (SpecialLinearCentralizerSchemeR6.specialGroup K I (fun _=>0)).X) :
    SpecialLinearCentralizerSchemeR6.pointEquiv K I (fun _=>0) A
      (f ≫ (schemeMap K I a ha).hom.hom)=
    zeroMap K I a A (SpecialLinearCentralizerSchemeR6.pointEquiv K I (fun _=>0) A f) := by
  change pointMulEquiv K I (fun _=>0) A
    ((algSpec.fullyFaithful (R := CommRingCat.of K)).preimage
      (f ≫ (algSpec (CommRingCat.of K)).map (coordinateGroupMap K I a ha).hom.hom))=_
  rw [Functor.FullyFaithful.preimage_comp,Functor.FullyFaithful.preimage_map]
  exact coordinateGroupMap_point K I a ha A _

theorem schemeMap_point (A : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶
      (SpecialLinearCentralizerSchemeR6.specialGroup K I (fun _=>0)).X) :
    SpecialLinearAmbientSchemeR6.ambientPointEquiv K I A (f ≫ (schemeMap K I a ha).hom.hom)=
      a A (SpecialLinearAmbientSchemeR6.ambientPointEquiv K I A f) :=
  congrArg Subtype.val (schemeMap_raw_point K I a ha A f)

theorem scheme_hom_ext
    (f g : SpecialLinearCentralizerSchemeR6.specialGroup K I (fun _=>0) ⟶
      SpecialLinearCentralizerSchemeR6.specialGroup K I (fun _=>0))
    (hfg : ∀ (A : CommAlgCat.{u} K)
      (x : (algSpec (CommRingCat.of K)).obj (op A) ⟶
        (SpecialLinearCentralizerSchemeR6.specialGroup K I (fun _=>0)).X),
      SpecialLinearAmbientSchemeR6.ambientPointEquiv K I A (x ≫ f.hom.hom)=
        SpecialLinearAmbientSchemeR6.ambientPointEquiv K I A (x ≫ g.hom.hom)) : f=g := by
  apply Grp.hom_ext
  apply (SpecialLinearAmbientSchemeR6.ambientPointEquiv K I
    (CommAlgCat.of K (SpecialLinearCentralizerCoordinateR6.SpecialRing K I (fun _=>0)))).injective
  simpa only [Category.id_comp] using hfg
    (CommAlgCat.of K (SpecialLinearCentralizerCoordinateR6.SpecialRing K I (fun _=>0))) (𝟙 _)

end Feit.SpecialLinearNaturalSchemeMapR8
