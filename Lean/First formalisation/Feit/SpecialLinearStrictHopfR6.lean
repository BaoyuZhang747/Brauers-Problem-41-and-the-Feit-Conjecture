import Feit.SpecialLinearStrictCoordinateR6

/-! The actual identity-fiber quotient has the Hopf structure represented by
its original strict matrix kernel. Its quotient map respects the genuine
matrix multiplication and identity; no subgroup-scheme compatibility is assumed. -/

noncomputable section
open CategoryTheory Opposite Bialgebra
open scoped BigOperators TensorProduct CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
namespace Feit.SpecialLinearStrictHopfR6
open SpecialLinearStrictCoordinateR6 SpecialLinearStrictEntriesR6 SpecialLinearWeightedTriangularR6

universe u
variable (K I : Type u) [CommRing K] [Fintype I] [DecidableEq I] (w : I → ℤ)

instance kernelCommRing : CommRing (KernelRing K I w) := by
  letI := SpecialLinearStrictCoordinateR6.parabolicCommRing K I w
  infer_instance

instance kernelAlgebra : Algebra K (KernelRing K I w) := by
  letI := SpecialLinearStrictCoordinateR6.parabolicCommRing K I w
  letI := SpecialLinearStrictCoordinateR6.parabolicAlgebra K I w
  infer_instance

abbrev coordinateObject : (CommAlgCat.{u} K)ᵒᵖ := op (CommAlgCat.of K (KernelRing K I w))

def points : ((CommAlgCat.{u} K)ᵒᵖ)ᵒᵖ ⥤ MonCat.{u} where
  obj A := MonCat.of (strictKernel I w A.unop.unop)
  map f := MonCat.ofHom (kernelMap I w f.unop.unop.hom.toRingHom)
  map_id A := by
    apply MonCat.hom_ext
    apply MonoidHom.ext
    intro g
    rfl
  map_comp f g := by
    apply MonCat.hom_ext
    apply MonoidHom.ext
    intro x
    rfl

set_option maxHeartbeats 800000 in
def represented : (points K I w ⋙ forget MonCat).RepresentableBy (coordinateObject K I w) where
  homEquiv {X} :=
    { toFun := fun f => toKernel K I w f.unop.hom
      invFun := fun g => (CommAlgCat.ofHom (fromKernel K I w g)).op
      left_inv := fun f => by
        apply Quiver.Hom.unop_inj
        apply CommAlgCat.hom_ext
        exact fromKernel_toKernel K I w f.unop.hom
      right_inv := fun g => by
        change toKernel K I w (A := X.unop) (fromKernel K I w (A := X.unop) g)=g
        exact toKernel_fromKernel K I w (A := X.unop) g }
  homEquiv_comp f g := toKernel_comp K I w g.unop.hom f.unop.hom

instance coordinateMonObj : MonObj (coordinateObject K I w) :=
  MonObj.ofRepresentableBy (coordinateObject K I w) (points K I w) (represented K I w)

def pointMulEquiv (A : CommAlgCat.{u} K) :
    (op A ⟶ coordinateObject K I w) ≃* strictKernel I w A :=
  ((yonedaMonObjIsoOfRepresentableBy (coordinateObject K I w) (points K I w)
    (represented K I w)).app (op (op A))).monCatIsoToMulEquiv

theorem pointMulEquiv_apply (A : CommAlgCat.{u} K) (f : op A ⟶ coordinateObject K I w) :
    pointMulEquiv K I w A f=toKernel K I w f.unop.hom := rfl

instance coordinateGrpObj : GrpObj (coordinateObject K I w) :=
  GrpObj.ofInvertible (coordinateObject K I w) (fun X f =>
    let e := pointMulEquiv K I w X.unop
    { invOf := e.symm ((e f)⁻¹)
      invOf_mul_self := e.injective (by simp)
      mul_invOf_self := e.injective (by simp) })

instance coordinateHopf : HopfAlgebra K (KernelRing K I w) :=
  ((commHopfAlgCatEquivCogrpCommAlgCat K).inverse.obj
    (op (Grp.mk (coordinateObject K I w)))).hopfAlgebra

theorem counit_eq : counitAlgHom K (KernelRing K I w)=
    fromKernel K I w (1 : strictKernel I w K) := rfl

set_option maxHeartbeats 800000 in
theorem comul_eq : comulAlgHom K (KernelRing K I w)=
    fromKernel K I w (A := KernelRing K I w ⊗[K] KernelRing K I w)
      (toKernel K I w (Algebra.TensorProduct.includeLeft :
        KernelRing K I w →ₐ[K] KernelRing K I w ⊗[K] KernelRing K I w) *
       toKernel K I w (Algebra.TensorProduct.includeRight :
        KernelRing K I w →ₐ[K] KernelRing K I w ⊗[K] KernelRing K I w)) := rfl

def entry (i j : I) : KernelRing K I w := kernelQuotient K I w
  (SpecialLinearTriangularCoordinateR6.specialQuotient K I w
    (GeneralLinearTriangularCoordinateR6.quotientMap K I w
      (GeneralLinearCoordinateAlgebraR6.entry K I i j)))

theorem kernelQuotient_counit :
    (counitAlgHom K (KernelRing K I w)).comp (kernelQuotient K I w)=
      counitAlgHom K (ParabolicRing K I w) := by
  rw [counit_eq,fromKernel_comp,SpecialLinearTriangularHopfR6.counit_eq]
  rfl

set_option maxHeartbeats 800000 in
theorem comul_entry (i j : I) :
    comulAlgHom K (KernelRing K I w) (entry K I w i j)=
      ∑ k,entry K I w i k ⊗ₜ[K] entry K I w k j := by
  rw [entry,comul_eq,fromKernel_entry]
  change ∑ k,(toKernel K I w (Algebra.TensorProduct.includeLeft :
      KernelRing K I w →ₐ[K] KernelRing K I w ⊗[K] KernelRing K I w)).val.val.val i k *
    (toKernel K I w (Algebra.TensorProduct.includeRight :
      KernelRing K I w →ₐ[K] KernelRing K I w ⊗[K] KernelRing K I w)).val.val.val k j=_
  simp only [toKernel_entry,entry,Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.includeRight_apply,Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]

theorem kernelQuotient_comul :
    (Algebra.TensorProduct.map (kernelQuotient K I w) (kernelQuotient K I w)).comp
      (comulAlgHom K (ParabolicRing K I w))=
        (comulAlgHom K (KernelRing K I w)).comp (kernelQuotient K I w) := by
  apply Ideal.Quotient.algHom_ext
  apply Ideal.Quotient.algHom_ext
  apply GeneralLinearDiagonalHopfR6.coordinate_algHom_ext K I
    (A := KernelRing K I w ⊗[K] KernelRing K I w)
  intro i j
  change (Algebra.TensorProduct.map (kernelQuotient K I w) (kernelQuotient K I w))
    (comulAlgHom K (ParabolicRing K I w)
      (SpecialLinearTriangularCoordinateR6.specialQuotient K I w
        (GeneralLinearTriangularCoordinateR6.quotientMap K I w
          (GeneralLinearCoordinateAlgebraR6.entry K I i j))))=
    comulAlgHom K (KernelRing K I w) (entry K I w i j)
  rw [comul_entry]
  simp only [SpecialLinearTriangularHopfR6.comul_entry,map_sum,
    Algebra.TensorProduct.map_tmul,entry]

def kernelQuotientBialgHom : ParabolicRing K I w →ₐc[K] KernelRing K I w :=
  .ofAlgHom (kernelQuotient K I w) (kernelQuotient_counit K I w) (kernelQuotient_comul K I w)

end Feit.SpecialLinearStrictHopfR6
