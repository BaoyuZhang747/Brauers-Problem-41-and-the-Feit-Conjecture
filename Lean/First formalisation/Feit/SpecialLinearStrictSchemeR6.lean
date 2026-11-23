import Feit.SpecialLinearStrictHopfR6

/-! The actual affine group scheme of the literal identity-fiber quotient,
with its closed inclusion into the same SL triangular scheme. On every base
algebra it represents the strict matrix kernel, and factorization is equivalent
to the actual diagonal projection being the identity. -/

noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.SpecialLinearStrictSchemeR6
open SpecialLinearStrictCoordinateR6 SpecialLinearStrictHopfR6
open SpecialLinearWeightedTriangularR6 SpecialLinearStrictEntriesR6

universe u
variable (K I : Type u) [CommRing K] [Fintype I] [DecidableEq I] (w : I → ℤ)

abbrev kernelGroup : Grp (Over (Spec (CommRingCat.of K))) :=
  (hopfSpec (CommRingCat.of K)).obj (op (CommHopfAlgCat.of K (KernelRing K I w)))

def inclusion : kernelGroup K I w ⟶ SpecialLinearTriangularSchemeR6.specialGroup K I w :=
  (hopfSpec (CommRingCat.of K)).map (CommHopfAlgCat.ofHom (kernelQuotientBialgHom K I w)).op

theorem inclusion_underlying : (inclusion K I w).hom.hom.left=
    Spec.map (CommRingCat.ofHom (kernelQuotient K I w).toRingHom) := rfl

theorem inclusion_isClosedImmersion : IsClosedImmersion (inclusion K I w).hom.hom.left := by
  rw [inclusion_underlying]
  exact IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective

def pointEquiv (A : CommAlgCat.{u} K) :
    ((algSpec (CommRingCat.of K)).obj (op A) ⟶ (kernelGroup K I w).X) ≃*
      strictKernel I w A :=
  letI : (algSpec (CommRingCat.of K)).Monoidal :=
    (braidedAlgSpec (R := CommRingCat.of K)).toMonoidal
  ((algSpec.fullyFaithful (R := CommRingCat.of K)).homMulEquiv
    (X := op A) (M := coordinateObject K I w)).symm.trans (pointMulEquiv K I w A)

def coordinatePullback (A : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (kernelGroup K I w).X) :
    KernelRing K I w →ₐ[K] A :=
  ((algSpec.fullyFaithful (R := CommRingCat.of K)).preimage f).unop.hom

theorem pointEquiv_apply (A : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (kernelGroup K I w).X) :
    pointEquiv K I w A f=toKernel K I w (coordinatePullback K I w A f) := rfl

theorem pointEquiv_entry (A : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (kernelGroup K I w).X) (i j : I) :
    (pointEquiv K I w A f).val.val.val i j=
      coordinatePullback K I w A f (entry K I w i j) := by
  rw [pointEquiv_apply,toKernel_entry]
  rfl

theorem pointEquiv_symm_underlying (A : CommAlgCat.{u} K) (g : strictKernel I w A) :
    ((pointEquiv K I w A).symm g).left=
      Spec.map (CommRingCat.ofHom (fromKernel K I w g).toRingHom) := rfl

theorem coordinatePullback_comp (A B : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (kernelGroup K I w).X) (g : A ⟶ B) :
    coordinatePullback K I w B ((algSpec (CommRingCat.of K)).map g.op ≫ f)=
      g.hom.comp (coordinatePullback K I w A f) := by
  unfold coordinatePullback
  rw [Functor.FullyFaithful.preimage_comp,Functor.FullyFaithful.preimage_map]
  rfl

theorem pointEquiv_comp (A B : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (kernelGroup K I w).X) (g : A ⟶ B) :
    pointEquiv K I w B ((algSpec (CommRingCat.of K)).map g.op ≫ f)=
      kernelMap I w g.hom.toRingHom (pointEquiv K I w A f) := by
  rw [pointEquiv_apply,coordinatePullback_comp,toKernel_comp,pointEquiv_apply]

theorem inclusion_algSpec : (inclusion K I w).hom.hom=
    (algSpec (CommRingCat.of K)).map (CommAlgCat.ofHom (kernelQuotient K I w)).op := rfl

set_option maxHeartbeats 800000 in
theorem inclusion_point (A : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (kernelGroup K I w).X) :
    SpecialLinearTriangularSchemeR6.pointEquiv K I w A (f ≫ (inclusion K I w).hom.hom)=
      (pointEquiv K I w A f).val := by
  rw [inclusion_algSpec,SpecialLinearTriangularSchemeR6.pointEquiv_apply,pointEquiv_apply]
  unfold SpecialLinearTriangularSchemeR6.coordinatePullback
  rw [Functor.FullyFaithful.preimage_comp,Functor.FullyFaithful.preimage_map]
  rfl

theorem factors_iff (A : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶
      (SpecialLinearTriangularSchemeR6.specialGroup K I w).X) :
    (∃ g : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (kernelGroup K I w).X,
      g ≫ (inclusion K I w).hom.hom=f) ↔
      SpecialLinearTriangularSchemeR6.pointEquiv K I w A f∈strictKernel I w A := by
  constructor
  · rintro ⟨g,rfl⟩
    rw [inclusion_point]
    exact (pointEquiv K I w A g).property
  · intro hf
    refine ⟨(pointEquiv K I w A).symm
      ⟨SpecialLinearTriangularSchemeR6.pointEquiv K I w A f,hf⟩,?_⟩
    apply (SpecialLinearTriangularSchemeR6.pointEquiv K I w A).injective
    rw [inclusion_point,MulEquiv.apply_symm_apply]

theorem factors_iff_identity (A : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶
      (SpecialLinearTriangularSchemeR6.specialGroup K I w).X) :
    (∃ g : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (kernelGroup K I w).X,
      g ≫ (inclusion K I w).hom.hom=f) ↔
      f ≫ (SpecialLinearTriangularProjectionSchemeR6.projection K I w).hom.hom=1 := by
  rw [factors_iff]
  change projection I w A (SpecialLinearTriangularSchemeR6.pointEquiv K I w A f)=1 ↔ _
  rw [← SpecialLinearTriangularProjectionSchemeR6.projection_point]
  constructor
  · intro h
    apply (SpecialLinearCentralizerSchemeR6.pointEquiv K I w A).injective
    simpa only [map_one] using h
  · intro h
    rw [h,map_one]

theorem inclusion_point_injective (A : CommAlgCat.{u} K) :
    Function.Injective (fun f : (algSpec (CommRingCat.of K)).obj (op A) ⟶
      (kernelGroup K I w).X => f ≫ (inclusion K I w).hom.hom) := by
  intro f g h
  apply (pointEquiv K I w A).injective
  apply Subtype.ext
  have he := congrArg (SpecialLinearTriangularSchemeR6.pointEquiv K I w A) h
  exact (inclusion_point K I w A f).symm.trans (he.trans (inclusion_point K I w A g))

end Feit.SpecialLinearStrictSchemeR6
