import Feit.SpecialLinearStrictNaturalMapR8

/-! The coordinate homomorphism of an actual natural strict-kernel map,
including the injectivity consequence of surjectivity at the universal point.
No geometric image or comparison is assumed. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
set_option backward.isDefEq.respectTransparency false
namespace Feit.SpecialLinearStrictCoordinateMapR8
open SpecialLinearStrictCoordinateR6 SpecialLinearStrictHopfR6
open SpecialLinearStrictEntriesR6 SpecialLinearWeightedTriangularR6
universe u
variable (K I : Type u) [CommRing K] [Fintype I] [DecidableEq I] (w v : I → ℤ)
  (a : ∀ (A : Type u) [CommRing A] [Algebra K A],strictKernel I w A →* strictKernel I v A)
  (ha : ∀ (A B : Type u) [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    (f : A →ₐ[K] B) (g : strictKernel I w A),
    kernelMap I v f.toRingHom (a A g)=a B (kernelMap I w f.toRingHom g))

def pullback : KernelRing K I v →ₐ[K] KernelRing K I w :=
  (SpecialLinearStrictNaturalMapR8.coordinateGroupMap K I w v a ha).hom.hom.unop.hom

theorem pullback_points (A : Type u) [CommRing A] [Algebra K A]
    (f : KernelRing K I w →ₐ[K] A) :
    toKernel K I v (f.comp (pullback K I w v a ha))=a A (toKernel K I w f) :=
  SpecialLinearStrictNaturalMapR8.coordinateGroupMap_point K I w v a ha
    (CommAlgCat.of K A) (CommAlgCat.ofHom f).op

theorem pullback_injective
    (hs : Function.Surjective (a (KernelRing K I v))) :
    Function.Injective (pullback K I w v a ha) := by
  obtain ⟨g,hg⟩ := hs (toKernel K I v (AlgHom.id K _))
  have hleft : (fromKernel K I w g).comp (pullback K I w v a ha)=AlgHom.id K _ := by
    apply (coordinateEquiv K I v).injective
    change toKernel K I v _=toKernel K I v _
    rw [pullback_points,toKernel_fromKernel]
    exact hg
  intro x y hxy
  have hh := congrArg (fromKernel K I w g) hxy
  have hx := AlgHom.congr_fun hleft x
  have hy := AlgHom.congr_fun hleft y
  exact hx.symm.trans (hh.trans hy)

theorem schemeMap_underlying :
    (SpecialLinearStrictNaturalMapR8.schemeMap K I w v a ha).hom.hom.left=
      Spec.map (CommRingCat.ofHom (pullback K I w v a ha).toRingHom) := rfl

end Feit.SpecialLinearStrictCoordinateMapR8
