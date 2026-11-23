import Feit.GeneralLinearCentralizerCoordinateR6
import Feit.GeneralLinearDiagonalHopfR6

/-! The represented universal Laurent centralizer has its actual matrix group
law and Hopf algebra. Its closed-equation quotient map is proved to preserve
counit and comultiplication, yielding a genuine bialgebra quotient of the GL coordinate algebra. -/

noncomputable section
open CategoryTheory Opposite Bialgebra
open scoped BigOperators TensorProduct CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
namespace Feit.GeneralLinearCentralizerHopfR6
open GeneralLinearCentralizerCoordinateR6 GeneralLinearWeightCentralizerR6

universe u
variable (K I : Type u) [CommRing K] [Fintype I] [DecidableEq I] (w : I → ℤ)

abbrev coordinateObject : (CommAlgCat.{u} K)ᵒᵖ :=
  op (CommAlgCat.of K (CentralizerRing K I w))

def points : ((CommAlgCat.{u} K)ᵒᵖ)ᵒᵖ ⥤ MonCat.{u} where
  obj A := MonCat.of (centralizer I w A.unop.unop)
  map f := MonCat.ofHom (GeneralLinearWeightCentralizerR6.map I w f.unop.unop.hom.toRingHom)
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

def represented : (points K I w ⋙ forget MonCat).RepresentableBy (coordinateObject K I w) where
  homEquiv {X} :=
    { toFun := fun f => toCentralizer K I w f.unop.hom
      invFun := fun g => (CommAlgCat.ofHom (fromCentralizer K I w g)).op
      left_inv := fun f => by
        apply Quiver.Hom.unop_inj
        apply CommAlgCat.hom_ext
        exact fromCentralizer_toCentralizer K I w f.unop.hom
      right_inv := fun g => toCentralizer_fromCentralizer K I w g }
  homEquiv_comp f g := toCentralizer_comp K I w g.unop.hom f.unop.hom

instance coordinateMonObj : MonObj (coordinateObject K I w) :=
  MonObj.ofRepresentableBy (coordinateObject K I w) (points K I w) (represented K I w)

def pointMulEquiv (A : CommAlgCat.{u} K) :
    ((op A) ⟶ coordinateObject K I w) ≃* centralizer I w A :=
  ((yonedaMonObjIsoOfRepresentableBy (coordinateObject K I w) (points K I w)
    (represented K I w)).app (op (op A))).monCatIsoToMulEquiv

theorem pointMulEquiv_apply (A : CommAlgCat.{u} K)
    (f : (op A) ⟶ coordinateObject K I w) :
    pointMulEquiv K I w A f = toCentralizer K I w f.unop.hom := rfl

instance coordinateGrpObj : GrpObj (coordinateObject K I w) :=
  GrpObj.ofInvertible (coordinateObject K I w) (fun X f =>
    let e := pointMulEquiv K I w X.unop
    { invOf := e.symm ((e f)⁻¹)
      invOf_mul_self := e.injective (by simp)
      mul_invOf_self := e.injective (by simp) })

instance coordinateHopf : HopfAlgebra K (CentralizerRing K I w) :=
  ((commHopfAlgCatEquivCogrpCommAlgCat K).inverse.obj
    (op (Grp.mk (coordinateObject K I w)))).hopfAlgebra

theorem counit_eq : counitAlgHom K (CentralizerRing K I w)=
    fromCentralizer K I w (1 : centralizer I w K) := rfl

theorem comul_eq : comulAlgHom K (CentralizerRing K I w)=
    fromCentralizer K I w (A := CentralizerRing K I w ⊗[K] CentralizerRing K I w)
      (toCentralizer K I w (A := CentralizerRing K I w ⊗[K] CentralizerRing K I w) (Algebra.TensorProduct.includeLeft :
        CentralizerRing K I w →ₐ[K] CentralizerRing K I w ⊗[K] CentralizerRing K I w) *
       toCentralizer K I w (A := CentralizerRing K I w ⊗[K] CentralizerRing K I w) (Algebra.TensorProduct.includeRight :
        CentralizerRing K I w →ₐ[K] CentralizerRing K I w ⊗[K] CentralizerRing K I w)) := rfl

theorem quotientMap_counit :
    (counitAlgHom K (CentralizerRing K I w)).comp (quotientMap K I w)=
      counitAlgHom K (GeneralLinearCoordinateAlgebraR6.CoordinateRing K I) := by
  rw [counit_eq,fromCentralizer_comp,GeneralLinearDiagonalHopfR6.counit_eq]
  rfl

set_option maxHeartbeats 800000 in
theorem comul_entry (i j : I) :
    comulAlgHom K (CentralizerRing K I w)
      (quotientMap K I w (GeneralLinearCoordinateAlgebraR6.entry K I i j))=
      ∑ k,quotientMap K I w (GeneralLinearCoordinateAlgebraR6.entry K I i k) ⊗ₜ[K]
        quotientMap K I w (GeneralLinearCoordinateAlgebraR6.entry K I k j) := by
  rw [comul_eq,fromCentralizer_entry]
  simp only [Subgroup.coe_mul,Units.val_mul,Matrix.mul_apply,
    toCentralizer_entry,Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.includeRight_apply,Algebra.TensorProduct.tmul_mul_tmul,
    mul_one,one_mul]

theorem quotientMap_comul :
    (Algebra.TensorProduct.map (quotientMap K I w) (quotientMap K I w)).comp
      (comulAlgHom K (GeneralLinearCoordinateAlgebraR6.CoordinateRing K I))=
        (comulAlgHom K (CentralizerRing K I w)).comp (quotientMap K I w) := by
  apply GeneralLinearDiagonalHopfR6.coordinate_algHom_ext K I
    (A := CentralizerRing K I w ⊗[K] CentralizerRing K I w)
  intro i j
  simp only [AlgHom.comp_apply,GeneralLinearDiagonalHopfR6.comul_entry,
    map_sum,Algebra.TensorProduct.map_tmul,comul_entry]

/-- Compatibility is derived from the represented actual subgroup operations. -/
def quotientBialgHom : GeneralLinearCoordinateAlgebraR6.CoordinateRing K I →ₐc[K]
    CentralizerRing K I w :=
  .ofAlgHom (quotientMap K I w) (quotientMap_counit K I w) (quotientMap_comul K I w)

theorem quotientBialgHom_entry (i j : I) :
    quotientBialgHom K I w (GeneralLinearCoordinateAlgebraR6.entry K I i j)=
      quotientMap K I w (GeneralLinearCoordinateAlgebraR6.entry K I i j) := rfl

end Feit.GeneralLinearCentralizerHopfR6
