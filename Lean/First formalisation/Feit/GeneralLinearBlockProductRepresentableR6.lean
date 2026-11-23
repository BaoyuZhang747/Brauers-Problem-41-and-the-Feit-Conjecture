import Feit.GeneralLinearRepresentableHopfR6
import Feit.GeneralLinearWeightBlocksR6

/-! The genuine finite categorical product of the actual block-GL affine
coordinate objects represents the literal product of block matrix groups.
Its group-object structure is obtained from that natural representation. -/

noncomputable section
open CategoryTheory Opposite Limits
open scoped Classical CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
namespace Feit.GeneralLinearBlockProductRepresentableR6
open WeightedZeroGradeBlocksR3 (Weight Fiber)
open GeneralLinearCoordinateAlgebraR6 GeneralLinearWeightBlocksR6

universe u
variable (K I : Type u) [CommRing K] [Fintype I] [DecidableEq I] (w : I → ℤ)

abbrev blockObject (a : Weight w) : (CommAlgCat.{u} K)ᵒᵖ :=
  GeneralLinearRepresentableHopfR6.coordinateObject K (Fiber w a)

/-- The categorical product, not an object defined by a desired equivalence. -/
abbrev coordinateObject : (CommAlgCat.{u} K)ᵒᵖ := ∏ᶜ blockObject K I w

def toFactors (A : CommAlgCat.{u} K) (f : op A ⟶ coordinateObject K I w) : Factors I w A :=
  fun a => toMatrix K (Fiber w a) (f ≫ Pi.π (blockObject K I w) a).unop.hom

def fromFactors (A : CommAlgCat.{u} K) (g : Factors I w A) : op A ⟶ coordinateObject K I w :=
  Pi.lift (fun a => (CommAlgCat.ofHom (fromMatrix K (Fiber w a) (g a))).op)

theorem fromFactors_toFactors (A : CommAlgCat.{u} K) (f : op A ⟶ coordinateObject K I w) :
    fromFactors K I w A (toFactors K I w A f)=f := by
  apply Pi.hom_ext
  intro a
  rw [fromFactors,Pi.lift_π]
  apply Quiver.Hom.unop_inj
  apply CommAlgCat.hom_ext
  exact fromMatrix_toMatrix K (Fiber w a) (f ≫ Pi.π (blockObject K I w) a).unop.hom

theorem toFactors_fromFactors (A : CommAlgCat.{u} K) (g : Factors I w A) :
    toFactors K I w A (fromFactors K I w A g)=g := by
  funext a
  unfold toFactors fromFactors
  rw [Pi.lift_π]
  exact toMatrix_fromMatrix K (Fiber w a) (g a)

theorem toFactors_comp (A B : CommAlgCat.{u} K)
    (f : op A ⟶ coordinateObject K I w) (g : A ⟶ B) :
    toFactors K I w B (g.op ≫ f)=factorsMap I w g.hom.toRingHom (toFactors K I w A f) := by
  funext a
  change toMatrix K (Fiber w a) ((g.op ≫ f) ≫ Pi.π (blockObject K I w) a).unop.hom=_
  rw [Category.assoc]
  exact toMatrix_comp K (Fiber w a) (f ≫ Pi.π (blockObject K I w) a).unop.hom g.hom

def points : ((CommAlgCat.{u} K)ᵒᵖ)ᵒᵖ ⥤ MonCat.{u} where
  obj A := MonCat.of (Factors I w A.unop.unop)
  map f := MonCat.ofHom (factorsMap I w f.unop.unop.hom.toRingHom)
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
    { toFun := toFactors K I w X.unop
      invFun := fromFactors K I w X.unop
      left_inv := fromFactors_toFactors K I w X.unop
      right_inv := toFactors_fromFactors K I w X.unop }
  homEquiv_comp f g := toFactors_comp K I w _ _ g f.unop

instance coordinateMonObj : MonObj (coordinateObject K I w) :=
  MonObj.ofRepresentableBy (coordinateObject K I w) (points K I w) (represented K I w)

def pointMulEquiv (A : CommAlgCat.{u} K) :
    (op A ⟶ coordinateObject K I w) ≃* Factors I w A :=
  ((yonedaMonObjIsoOfRepresentableBy (coordinateObject K I w) (points K I w)
    (represented K I w)).app (op (op A))).monCatIsoToMulEquiv

theorem pointMulEquiv_apply (A : CommAlgCat.{u} K) (f : op A ⟶ coordinateObject K I w) :
    pointMulEquiv K I w A f=toFactors K I w A f := rfl

theorem pointMulEquiv_entry (A : CommAlgCat.{u} K) (f : op A ⟶ coordinateObject K I w)
    (a : Weight w) (i j : Fiber w a) :
    (pointMulEquiv K I w A f a).val i j=
      (f ≫ Pi.π (blockObject K I w) a).unop.hom (entry K (Fiber w a) i j) :=
  toMatrix_apply K (Fiber w a) _ i j

instance coordinateGrpObj : GrpObj (coordinateObject K I w) :=
  GrpObj.ofInvertible (coordinateObject K I w) (fun X f =>
    let e := pointMulEquiv K I w X.unop
    { invOf := e.symm ((e f)⁻¹)
      invOf_mul_self := e.injective (by simp)
      mul_invOf_self := e.injective (by simp) })

end Feit.GeneralLinearBlockProductRepresentableR6
