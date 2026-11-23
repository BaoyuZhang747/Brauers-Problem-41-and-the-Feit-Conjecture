import Feit.GeneralLinearAffineGroupR6

/-! Literal conjugation by a base-ring invertible matrix is represented by
an automorphism of the actual GL affine group scheme. The formula is proved
on every commutative base algebra, retaining the original ambient inclusion. -/

noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Matrix
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.GeneralLinearInnerSchemeR7
open GeneralLinearRepresentableHopfR6

universe u
variable (K I : Type u) [CommRing K] [Fintype I] [DecidableEq I]
  (h : GeneralLinearGroup I K)

def baseMatrix (A : Type u) [CommRing A] [Algebra K A] : GeneralLinearGroup I A :=
  GeneralLinearGroup.map (algebraMap K A) h

def conjugation (A : Type u) [CommRing A] [Algebra K A] : MulAut (GeneralLinearGroup I A) :=
  MulAut.conj (baseMatrix K I h A)

theorem conjugation_apply (A : Type u) [CommRing A] [Algebra K A]
    (g : GeneralLinearGroup I A) :
    conjugation K I h A g = baseMatrix K I h A * g * (baseMatrix K I h A)⁻¹ := rfl

theorem baseMatrix_natural (A B : Type u) [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (f : A →ₐ[K] B) :
    GeneralLinearGroup.map f.toRingHom (baseMatrix K I h A) = baseMatrix K I h B := by
  apply GeneralLinearGroup.ext
  intro i j
  exact f.commutes (h i j)

theorem conjugation_natural (A B : Type u) [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (f : A →ₐ[K] B) (g : GeneralLinearGroup I A) :
    GeneralLinearGroup.map f.toRingHom (conjugation K I h A g) =
      conjugation K I h B (GeneralLinearGroup.map f.toRingHom g) := by
  simp only [conjugation_apply, map_mul, map_inv, baseMatrix_natural]

def pointsIso : points K I ≅ points K I :=
  NatIso.ofComponents (fun A => (conjugation K I h A.unop.unop).toMonCatIso)
    (fun f => MonCat.hom_ext (MonoidHom.ext (fun g =>
      (conjugation_natural K I h _ _ f.unop.unop.hom g).symm)))

def representedPointsIso : yonedaMon.obj (Mon.mk (coordinateObject K I)) ≅
    yonedaMon.obj (Mon.mk (coordinateObject K I)) :=
  yonedaMonObjIsoOfRepresentableBy (coordinateObject K I) (points K I) (represented K I) ≪≫
    pointsIso K I h ≪≫
      (yonedaMonObjIsoOfRepresentableBy (coordinateObject K I) (points K I) (represented K I)).symm

def coordinateMonIso : Mon.mk (coordinateObject K I) ≅ Mon.mk (coordinateObject K I) :=
  yonedaMonFullyFaithful.preimageIso (representedPointsIso K I h)

def coordinateGroupIso : Grp.mk (coordinateObject K I) ≅ Grp.mk (coordinateObject K I) :=
  (Grp.fullyFaithfulForget₂Mon ((CommAlgCat.{u} K)ᵒᵖ)).preimageIso (coordinateMonIso K I h)

theorem coordinateGroupIso_point (A : CommAlgCat.{u} K)
    (f : op A ⟶ coordinateObject K I) :
    pointMulEquiv K I A (f ≫ (coordinateGroupIso K I h).hom.hom.hom) =
      conjugation K I h A (pointMulEquiv K I A f) := by
  have hh := congrArg (fun α => ((α.app (op (op A))).hom f))
    (yonedaMonFullyFaithful.map_preimage (representedPointsIso K I h).hom)
  change (f ≫ (coordinateGroupIso K I h).hom.hom.hom) =
    (pointMulEquiv K I A).symm (conjugation K I h A (pointMulEquiv K I A f)) at hh
  rw [hh, MulEquiv.apply_symm_apply]

local instance specMonoidal : (algSpec (CommRingCat.of K)).Monoidal :=
  (braidedAlgSpec (R := CommRingCat.of K)).toMonoidal

def schemeIso : GeneralLinearAffineGroupR6.generalLinearGroup K I ≅
    GeneralLinearAffineGroupR6.generalLinearGroup K I :=
  ((algSpec (CommRingCat.of K)).mapGrp).mapIso (coordinateGroupIso K I h)

theorem schemeIso_point (A : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶
      (GeneralLinearAffineGroupR6.generalLinearGroup K I).X) :
    GeneralLinearAffineGroupR6.pointEquiv K I A (f ≫ (schemeIso K I h).hom.hom.hom) =
      conjugation K I h A (GeneralLinearAffineGroupR6.pointEquiv K I A f) := by
  change pointMulEquiv K I A ((algSpec.fullyFaithful (R := CommRingCat.of K)).preimage
    (f ≫ (algSpec (CommRingCat.of K)).map (coordinateGroupIso K I h).hom.hom.hom)) = _
  rw [Functor.FullyFaithful.preimage_comp, Functor.FullyFaithful.preimage_map]
  exact coordinateGroupIso_point K I h A _

theorem schemeIso_point_formula (A : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶
      (GeneralLinearAffineGroupR6.generalLinearGroup K I).X) :
    GeneralLinearAffineGroupR6.pointEquiv K I A (f ≫ (schemeIso K I h).hom.hom.hom) =
      baseMatrix K I h A * GeneralLinearAffineGroupR6.pointEquiv K I A f *
        (baseMatrix K I h A)⁻¹ := by
  rw [schemeIso_point, conjugation_apply]

end Feit.GeneralLinearInnerSchemeR7
