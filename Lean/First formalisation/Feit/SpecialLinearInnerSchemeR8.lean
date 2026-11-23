import Feit.SpecialLinearConjugateCoordinatesR7
import Feit.SpecialLinearCentralizerSchemeR6

/-! Conjugation by an actual base-ring GL matrix is an automorphism of
actual ambient SL, represented by the zero-weight determinant-one scheme.
The natural transformation and its literal matrix formula are proved over
every commutative base algebra. No finite-point density is used. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Matrix
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.SpecialLinearInnerSchemeR8
open SpecialLinearWeightBlocksR6 SpecialLinearCentralizerHopfR6
universe u
variable (K I : Type u) [CommRing K] [Fintype I] [DecidableEq I]
  (h : GeneralLinearGroup I K)

def zeroEquiv (A : Type u) [CommRing A] :
    specialCentralizer I (fun _ => 0) A ≃* SpecialLinearGroup I A where
  toFun g := g.val
  invFun g := ⟨g,by
    apply (mem_specialCentralizer I (fun _ => 0) A g).mpr
    intro i j hij
    exact (hij rfl).elim⟩
  left_inv g := Subtype.ext rfl
  right_inv g := rfl
  map_mul' g k := rfl

def conjugation (A : Type u) [CommRing A] [Algebra K A] :
    MulAut (specialCentralizer I (fun _ => 0) A) :=
  ((zeroEquiv I A).trans (SpecialLinearConjugateCoordinatesR7.conjugation I A
    (GeneralLinearInnerSchemeR7.baseMatrix K I h A))).trans (zeroEquiv I A).symm

theorem conjugation_val (A : Type u) [CommRing A] [Algebra K A]
    (g : specialCentralizer I (fun _ => 0) A) :
    (conjugation K I h A g).val=SpecialLinearConjugateCoordinatesR7.conjugation I A
      (GeneralLinearInnerSchemeR7.baseMatrix K I h A) g.val := rfl

theorem conjugation_toGL (A : Type u) [CommRing A] [Algebra K A]
    (g : specialCentralizer I (fun _ => 0) A) :
    SpecialLinearGroup.toGL (conjugation K I h A g).val=
      GeneralLinearInnerSchemeR7.baseMatrix K I h A*SpecialLinearGroup.toGL g.val*
        (GeneralLinearInnerSchemeR7.baseMatrix K I h A)⁻¹ :=
  SpecialLinearConjugateCoordinatesR7.conjugation_toGL I A _ _

theorem conjugation_natural (A B : Type u) [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (f : A →ₐ[K] B)
    (g : specialCentralizer I (fun _ => 0) A) :
    specialMap I (fun _ => 0) f.toRingHom (conjugation K I h A g)=
      conjugation K I h B (specialMap I (fun _ => 0) f.toRingHom g) := by
  apply Subtype.ext
  apply SpecialLinearGroup.toGL_injective
  change SpecialLinearGroup.toGL (SpecialLinearGroup.map f.toRingHom
    (conjugation K I h A g).val)=_
  rw [SpecialLinearConjugateCoordinatesR7.toGL_map,conjugation_toGL,conjugation_toGL]
  change GeneralLinearGroup.map f.toRingHom _=
    GeneralLinearInnerSchemeR7.baseMatrix K I h B*
      SpecialLinearGroup.toGL (SpecialLinearGroup.map f.toRingHom g.val)*
        (GeneralLinearInnerSchemeR7.baseMatrix K I h B)⁻¹
  rw [SpecialLinearConjugateCoordinatesR7.toGL_map,map_mul,map_mul,map_inv,
    GeneralLinearInnerSchemeR7.baseMatrix_natural]

def pointsIso : points K I (fun _ => 0) ≅ points K I (fun _ => 0) :=
  NatIso.ofComponents (fun A => (conjugation K I h A.unop.unop).toMonCatIso)
    (fun f => MonCat.hom_ext (MonoidHom.ext (fun g =>
      (conjugation_natural K I h _ _ f.unop.unop.hom g).symm)))

def representedPointsIso : yonedaMon.obj (Mon.mk (coordinateObject K I (fun _ => 0))) ≅
    yonedaMon.obj (Mon.mk (coordinateObject K I (fun _ => 0))) :=
  yonedaMonObjIsoOfRepresentableBy (coordinateObject K I (fun _ => 0))
      (points K I (fun _ => 0)) (represented K I (fun _ => 0)) ≪≫
    pointsIso K I h ≪≫
      (yonedaMonObjIsoOfRepresentableBy (coordinateObject K I (fun _ => 0))
        (points K I (fun _ => 0)) (represented K I (fun _ => 0))).symm

def coordinateMonIso : Mon.mk (coordinateObject K I (fun _ => 0)) ≅
    Mon.mk (coordinateObject K I (fun _ => 0)) :=
  yonedaMonFullyFaithful.preimageIso (representedPointsIso K I h)

def coordinateGroupIso : Grp.mk (coordinateObject K I (fun _ => 0)) ≅
    Grp.mk (coordinateObject K I (fun _ => 0)) :=
  (Grp.fullyFaithfulForget₂Mon ((CommAlgCat.{u} K)ᵒᵖ)).preimageIso (coordinateMonIso K I h)

theorem coordinateGroupIso_point (A : CommAlgCat.{u} K)
    (f : op A ⟶ coordinateObject K I (fun _ => 0)) :
    pointMulEquiv K I (fun _ => 0) A (f ≫ (coordinateGroupIso K I h).hom.hom.hom)=
      conjugation K I h A (pointMulEquiv K I (fun _ => 0) A f) := by
  have hh := congrArg (fun α => ((α.app (op (op A))).hom f))
    (yonedaMonFullyFaithful.map_preimage (representedPointsIso K I h).hom)
  change (f ≫ (coordinateGroupIso K I h).hom.hom.hom)=
    (pointMulEquiv K I (fun _ => 0) A).symm
      (conjugation K I h A (pointMulEquiv K I (fun _ => 0) A f)) at hh
  rw [hh,MulEquiv.apply_symm_apply]

local instance specMonoidal : (algSpec (CommRingCat.of K)).Monoidal :=
  (braidedAlgSpec (R := CommRingCat.of K)).toMonoidal

def schemeIso : SpecialLinearCentralizerSchemeR6.specialGroup K I (fun _ => 0) ≅
    SpecialLinearCentralizerSchemeR6.specialGroup K I (fun _ => 0) :=
  ((algSpec (CommRingCat.of K)).mapGrp).mapIso (coordinateGroupIso K I h)

theorem schemeIso_point (A : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶
      (SpecialLinearCentralizerSchemeR6.specialGroup K I (fun _ => 0)).X) :
    SpecialLinearCentralizerSchemeR6.pointEquiv K I (fun _ => 0) A
        (f ≫ (schemeIso K I h).hom.hom.hom)=
      conjugation K I h A (SpecialLinearCentralizerSchemeR6.pointEquiv K I (fun _ => 0) A f) := by
  change pointMulEquiv K I (fun _ => 0) A
    ((algSpec.fullyFaithful (R := CommRingCat.of K)).preimage
      (f ≫ (algSpec (CommRingCat.of K)).map (coordinateGroupIso K I h).hom.hom.hom))=_
  rw [Functor.FullyFaithful.preimage_comp,Functor.FullyFaithful.preimage_map]
  exact coordinateGroupIso_point K I h A _

theorem schemeIso_point_toGL (A : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶
      (SpecialLinearCentralizerSchemeR6.specialGroup K I (fun _ => 0)).X) :
    SpecialLinearGroup.toGL (SpecialLinearCentralizerSchemeR6.pointEquiv K I (fun _ => 0) A
      (f ≫ (schemeIso K I h).hom.hom.hom)).val=
      GeneralLinearInnerSchemeR7.baseMatrix K I h A*
        SpecialLinearGroup.toGL (SpecialLinearCentralizerSchemeR6.pointEquiv K I (fun _ => 0) A f).val*
          (GeneralLinearInnerSchemeR7.baseMatrix K I h A)⁻¹ := by
  rw [schemeIso_point,conjugation_toGL]

end Feit.SpecialLinearInnerSchemeR8
