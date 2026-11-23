import Feit.SpecialLinearStrictSchemeR6

/-! Actual natural homomorphisms between two literal strict weighted kernels
are represented by morphisms of their existing group schemes. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.SpecialLinearStrictNaturalMapR8
open SpecialLinearStrictHopfR6 SpecialLinearWeightedTriangularR6 SpecialLinearStrictEntriesR6
universe u
variable (K I : Type u) [CommRing K] [Fintype I] [DecidableEq I] (w v : I → ℤ)
  (a : ∀ (A : Type u) [CommRing A] [Algebra K A],strictKernel I w A →* strictKernel I v A)
  (ha : ∀ (A B : Type u) [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    (f : A →ₐ[K] B) (g : strictKernel I w A),
    kernelMap I v f.toRingHom (a A g)=a B (kernelMap I w f.toRingHom g))

def pointsMap : points K I w ⟶ points K I v where
  app A := MonCat.ofHom (a A.unop.unop)
  naturality := by
    intro X Y f
    apply MonCat.hom_ext
    apply MonoidHom.ext
    intro g
    exact (ha _ _ f.unop.unop.hom g).symm

def representedMap : yonedaMon.obj (Mon.mk (coordinateObject K I w)) ⟶
    yonedaMon.obj (Mon.mk (coordinateObject K I v)) :=
  (yonedaMonObjIsoOfRepresentableBy (coordinateObject K I w)
    (points K I w) (represented K I w)).hom ≫ pointsMap K I w v a ha ≫
  (yonedaMonObjIsoOfRepresentableBy (coordinateObject K I v)
    (points K I v) (represented K I v)).inv

def coordinateMonMap : Mon.mk (coordinateObject K I w) ⟶ Mon.mk (coordinateObject K I v) :=
  yonedaMonFullyFaithful.preimage (representedMap K I w v a ha)

def coordinateGroupMap : Grp.mk (coordinateObject K I w) ⟶ Grp.mk (coordinateObject K I v) :=
  (Grp.fullyFaithfulForget₂Mon ((CommAlgCat.{u} K)ᵒᵖ)).preimage (coordinateMonMap K I w v a ha)

theorem coordinateGroupMap_point (A : CommAlgCat.{u} K) (f : op A ⟶ coordinateObject K I w) :
    pointMulEquiv K I v A (f ≫ (coordinateGroupMap K I w v a ha).hom.hom)=
      a A (pointMulEquiv K I w A f) := by
  have hh := congrArg (fun α=>((α.app (op (op A))).hom f))
    (yonedaMonFullyFaithful.map_preimage (representedMap K I w v a ha))
  change (f ≫ (coordinateGroupMap K I w v a ha).hom.hom)=
    (pointMulEquiv K I v A).symm (a A (pointMulEquiv K I w A f)) at hh
  rw [hh,MulEquiv.apply_symm_apply]

local instance specMonoidal : (algSpec (CommRingCat.of K)).Monoidal :=
  (braidedAlgSpec (R := CommRingCat.of K)).toMonoidal

def schemeMap : SpecialLinearStrictSchemeR6.kernelGroup K I w ⟶
    SpecialLinearStrictSchemeR6.kernelGroup K I v :=
  ((algSpec (CommRingCat.of K)).mapGrp).map (coordinateGroupMap K I w v a ha)

theorem schemeMap_point (A : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶
      (SpecialLinearStrictSchemeR6.kernelGroup K I w).X) :
    SpecialLinearStrictSchemeR6.pointEquiv K I v A (f ≫ (schemeMap K I w v a ha).hom.hom)=
      a A (SpecialLinearStrictSchemeR6.pointEquiv K I w A f) := by
  change pointMulEquiv K I v A
    ((algSpec.fullyFaithful (R := CommRingCat.of K)).preimage
      (f ≫ (algSpec (CommRingCat.of K)).map (coordinateGroupMap K I w v a ha).hom.hom))=_
  rw [Functor.FullyFaithful.preimage_comp,Functor.FullyFaithful.preimage_map]
  exact coordinateGroupMap_point K I w v a ha A _

end Feit.SpecialLinearStrictNaturalMapR8
