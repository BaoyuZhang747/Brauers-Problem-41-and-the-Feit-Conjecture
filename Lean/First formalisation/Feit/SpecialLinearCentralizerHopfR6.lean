import Feit.SpecialLinearCentralizerCoordinateR6
import Feit.GeneralLinearCentralizerHopfR6

/-! The literal determinant-one centralizer functor gives its representing
coordinate ring a genuine Hopf structure. Compatibility of the determinant
quotient with both group operations is derived from the actual matrix formulas. -/

noncomputable section
open CategoryTheory Opposite Bialgebra
open scoped BigOperators TensorProduct CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
namespace Feit.SpecialLinearCentralizerHopfR6
open SpecialLinearCentralizerCoordinateR6 SpecialLinearWeightBlocksR6
open GeneralLinearCentralizerCoordinateR6 GeneralLinearCentralizerDeterminantR6

universe u
variable (K I : Type u) [CommRing K] [Fintype I] [DecidableEq I] (w : I → ℤ)

local instance specialCommRing : CommRing (SpecialRing K I w) := inferInstance
local instance specialAlgebra : Algebra K (SpecialRing K I w) := inferInstance

abbrev coordinateObject : (CommAlgCat.{u} K)ᵒᵖ := op (CommAlgCat.of K (SpecialRing K I w))

def points : ((CommAlgCat.{u} K)ᵒᵖ)ᵒᵖ ⥤ MonCat.{u} where
  obj A := MonCat.of (specialCentralizer I w A.unop.unop)
  map f := MonCat.ofHom (specialMap I w f.unop.unop.hom.toRingHom)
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
    { toFun := fun f => toSpecial K I w f.unop.hom
      invFun := fun g => (CommAlgCat.ofHom (fromSpecial K I w g)).op
      left_inv := fun f => by
        apply Quiver.Hom.unop_inj
        apply CommAlgCat.hom_ext
        exact fromSpecial_toSpecial K I w f.unop.hom
      right_inv := fun g => by
        change toSpecial K I w (A := X.unop)
          (fromSpecial K I w (A := X.unop) g)=g
        exact toSpecial_fromSpecial K I w (A := X.unop) g }
  homEquiv_comp f g := toSpecial_comp K I w g.unop.hom f.unop.hom

instance coordinateMonObj : MonObj (coordinateObject K I w) :=
  MonObj.ofRepresentableBy (coordinateObject K I w) (points K I w) (represented K I w)

def pointMulEquiv (A : CommAlgCat.{u} K) :
    (op A ⟶ coordinateObject K I w) ≃* specialCentralizer I w A :=
  ((yonedaMonObjIsoOfRepresentableBy (coordinateObject K I w) (points K I w)
    (represented K I w)).app (op (op A))).monCatIsoToMulEquiv

theorem pointMulEquiv_apply (A : CommAlgCat.{u} K) (f : op A ⟶ coordinateObject K I w) :
    pointMulEquiv K I w A f=toSpecial K I w f.unop.hom := rfl

instance coordinateGrpObj : GrpObj (coordinateObject K I w) :=
  GrpObj.ofInvertible (coordinateObject K I w) (fun X f =>
    let e := pointMulEquiv K I w X.unop
    { invOf := e.symm ((e f)⁻¹)
      invOf_mul_self := e.injective (by simp)
      mul_invOf_self := e.injective (by simp) })

instance coordinateHopf : HopfAlgebra K (SpecialRing K I w) :=
  ((commHopfAlgCatEquivCogrpCommAlgCat K).inverse.obj
    (op (Grp.mk (coordinateObject K I w)))).hopfAlgebra

theorem counit_eq : counitAlgHom K (SpecialRing K I w)=
    fromSpecial K I w (1 : specialCentralizer I w K) := rfl

set_option maxHeartbeats 800000 in
theorem comul_eq : comulAlgHom K (SpecialRing K I w)=
    fromSpecial K I w (A := SpecialRing K I w ⊗[K] SpecialRing K I w)
      (toSpecial K I w (A := SpecialRing K I w ⊗[K] SpecialRing K I w)
        (Algebra.TensorProduct.includeLeft :
          SpecialRing K I w →ₐ[K] SpecialRing K I w ⊗[K] SpecialRing K I w) *
       toSpecial K I w (A := SpecialRing K I w ⊗[K] SpecialRing K I w)
        (Algebra.TensorProduct.includeRight :
          SpecialRing K I w →ₐ[K] SpecialRing K I w ⊗[K] SpecialRing K I w)) := rfl

theorem specialQuotient_counit :
    (counitAlgHom K (SpecialRing K I w)).comp (specialQuotient K I w)=
      counitAlgHom K (CentralizerRing K I w) := by
  rw [counit_eq,fromSpecial_comp,GeneralLinearCentralizerHopfR6.counit_eq,map_one]

set_option maxHeartbeats 800000 in
theorem comul_entry (i j : I) :
    comulAlgHom K (SpecialRing K I w)
      (specialQuotient K I w (quotientMap K I w (GeneralLinearCoordinateAlgebraR6.entry K I i j)))=
      ∑ k,specialQuotient K I w (quotientMap K I w (GeneralLinearCoordinateAlgebraR6.entry K I i k)) ⊗ₜ[K]
        specialQuotient K I w (quotientMap K I w (GeneralLinearCoordinateAlgebraR6.entry K I k j)) := by
  rw [comul_eq,fromSpecial_entry]
  change ∑ k,(toSpecial K I w (Algebra.TensorProduct.includeLeft :
      SpecialRing K I w →ₐ[K] SpecialRing K I w ⊗[K] SpecialRing K I w)).val.val i k *
    (toSpecial K I w (Algebra.TensorProduct.includeRight :
      SpecialRing K I w →ₐ[K] SpecialRing K I w ⊗[K] SpecialRing K I w)).val.val k j=_
  simp only [toSpecial_entry,Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.includeRight_apply,Algebra.TensorProduct.tmul_mul_tmul,
    mul_one,one_mul]

theorem specialQuotient_comul :
    (Algebra.TensorProduct.map (specialQuotient K I w) (specialQuotient K I w)).comp
      (comulAlgHom K (CentralizerRing K I w))=
        (comulAlgHom K (SpecialRing K I w)).comp (specialQuotient K I w) := by
  apply Ideal.Quotient.algHom_ext
  apply GeneralLinearDiagonalHopfR6.coordinate_algHom_ext K I
    (A := SpecialRing K I w ⊗[K] SpecialRing K I w)
  intro i j
  change (Algebra.TensorProduct.map (specialQuotient K I w) (specialQuotient K I w))
    (comulAlgHom K (CentralizerRing K I w)
      (quotientMap K I w (GeneralLinearCoordinateAlgebraR6.entry K I i j)))=
    comulAlgHom K (SpecialRing K I w)
      (specialQuotient K I w (quotientMap K I w (GeneralLinearCoordinateAlgebraR6.entry K I i j)))
  simp only [GeneralLinearCentralizerHopfR6.comul_entry,map_sum,
    Algebra.TensorProduct.map_tmul,comul_entry]

def specialQuotientBialgHom : CentralizerRing K I w →ₐc[K] SpecialRing K I w :=
  .ofAlgHom (specialQuotient K I w) (specialQuotient_counit K I w) (specialQuotient_comul K I w)

end Feit.SpecialLinearCentralizerHopfR6
