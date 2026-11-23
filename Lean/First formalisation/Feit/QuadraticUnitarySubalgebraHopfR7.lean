import Feit.QuadraticUnitarySubalgebraCoordinateR7
import Feit.QuadraticUnitaryHopfR7
import Feit.GeneralLinearDiagonalHopfR6

/-! The represented lower unitary group has its genuine Hopf structure.
Its quotient from the actual ambient F-unitary coordinate algebra respects
the group law, proved through the literal all-algebra point formulas. -/

noncomputable section
open CategoryTheory Opposite Bialgebra
open scoped TensorProduct CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Feit.QuadraticUnitarySubalgebraHopfR7
open QuadraticUnitarySubalgebraCoordinateR7

universe u
variable (I F K : Type u) [Fintype I] [DecidableEq I]
  [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2) (E : Subalgebra K (Matrix I I K))

local instance coordinateCommRing : CommRing (CoordinateRing I F K hquad E) :=
  inferInstanceAs (CommRing (AmbientRing I F K hquad ⧸ equationIdeal I F K hquad E))

local instance coordinateTensorCommRing :
    CommRing (CoordinateRing I F K hquad E ⊗[F] CoordinateRing I F K hquad E) :=
  Algebra.TensorProduct.instCommRing (R := F)
    (A := CoordinateRing I F K hquad E) (B := CoordinateRing I F K hquad E)

abbrev coordinateObject : (CommAlgCat.{u} F)ᵒᵖ :=
  op (CommAlgCat.of F (CoordinateRing I F K hquad E))

def points : ((CommAlgCat.{u} F)ᵒᵖ)ᵒᵖ ⥤ MonCat.{u} where
  obj A := MonCat.of (QuadraticUnitarySubalgebraPointsR7.points I F K hquad E A.unop.unop)
  map f := MonCat.ofHom (QuadraticUnitarySubalgebraPointsR7.map I F K hquad E _ _ f.unop.unop.hom)
  map_id A := by
    apply MonCat.hom_ext
    apply MonoidHom.ext
    intro g
    exact QuadraticUnitarySubalgebraPointsR7.map_id I F K hquad E A.unop.unop g
  map_comp f g := by
    apply MonCat.hom_ext
    apply MonoidHom.ext
    intro x
    exact (QuadraticUnitarySubalgebraPointsR7.map_comp I F K hquad E _ _ _
      f.unop.unop.hom g.unop.unop.hom x).symm

private def homAlgEquiv (X : (CommAlgCat.{u} F)ᵒᵖ) :
    (X ⟶ coordinateObject I F K hquad E) ≃
      (CoordinateRing I F K hquad E →ₐ[F] X.unop) where
  toFun f := f.unop.hom
  invFun f := (CommAlgCat.ofHom f).op
  left_inv f := by
    apply Quiver.Hom.unop_inj
    apply CommAlgCat.hom_ext
    rfl
  right_inv f := rfl

def represented : (points I F K hquad E ⋙ forget MonCat).RepresentableBy
    (coordinateObject I F K hquad E) where
  homEquiv {X} := (homAlgEquiv I F K hquad E X).trans
    (coordinateEquiv I F K hquad E (A := X.unop))
  homEquiv_comp {X X'} f g := toPoints_comp I F K hquad E
    (A := X'.unop) (B := X.unop) g.unop.hom f.unop.hom

instance coordinateMonObj : MonObj (coordinateObject I F K hquad E) :=
  MonObj.ofRepresentableBy (coordinateObject I F K hquad E) (points I F K hquad E)
    (represented I F K hquad E)

def pointMulEquiv (A : CommAlgCat.{u} F) :
    ((op A) ⟶ coordinateObject I F K hquad E) ≃*
      QuadraticUnitarySubalgebraPointsR7.points I F K hquad E A :=
  ((yonedaMonObjIsoOfRepresentableBy (coordinateObject I F K hquad E) (points I F K hquad E)
    (represented I F K hquad E)).app (op (op A))).monCatIsoToMulEquiv

theorem pointMulEquiv_apply (A : CommAlgCat.{u} F)
    (f : (op A) ⟶ coordinateObject I F K hquad E) :
    pointMulEquiv I F K hquad E A f = toPoints I F K hquad E f.unop.hom := rfl

instance coordinateGrpObj : GrpObj (coordinateObject I F K hquad E) :=
  GrpObj.ofInvertible (coordinateObject I F K hquad E) (fun X f =>
    let e := pointMulEquiv I F K hquad E X.unop
    { invOf := e.symm ((e f)⁻¹)
      invOf_mul_self := e.injective (by simp)
      mul_invOf_self := e.injective (by simp) })

instance coordinateHopf : HopfAlgebra F (CoordinateRing I F K hquad E) :=
  ((commHopfAlgCatEquivCogrpCommAlgCat F).inverse.obj
    (op (Grp.mk (coordinateObject I F K hquad E)))).hopfAlgebra

theorem counit_eq : counitAlgHom F (CoordinateRing I F K hquad E) =
    fromPoints I F K hquad E (1 : QuadraticUnitarySubalgebraPointsR7.points I F K hquad E F) := rfl

theorem comul_eq : comulAlgHom F (CoordinateRing I F K hquad E) =
    fromPoints I F K hquad E
      (A := CoordinateRing I F K hquad E ⊗[F] CoordinateRing I F K hquad E)
      (toPoints I F K hquad E (A := CoordinateRing I F K hquad E ⊗[F] CoordinateRing I F K hquad E) (Algebra.TensorProduct.includeLeft :
        CoordinateRing I F K hquad E →ₐ[F] CoordinateRing I F K hquad E ⊗[F] CoordinateRing I F K hquad E) *
       toPoints I F K hquad E (A := CoordinateRing I F K hquad E ⊗[F] CoordinateRing I F K hquad E) (Algebra.TensorProduct.includeRight :
        CoordinateRing I F K hquad E →ₐ[F] CoordinateRing I F K hquad E ⊗[F] CoordinateRing I F K hquad E)) := rfl

theorem ambient_counit_eq : counitAlgHom F (AmbientRing I F K hquad) =
    QuadraticUnitaryCoordinateR7.fromPoints I F K hquad
      (1 : QuadraticSplitUnitaryCoordinatesR7.unitary I F K hquad F) := rfl

theorem ambient_comul_eq : comulAlgHom F (AmbientRing I F K hquad) =
    QuadraticUnitaryCoordinateR7.fromPoints I F K hquad
      (A := AmbientRing I F K hquad ⊗[F] AmbientRing I F K hquad)
      (QuadraticUnitaryCoordinateR7.toPoints I F K hquad (Algebra.TensorProduct.includeLeft :
        AmbientRing I F K hquad →ₐ[F] AmbientRing I F K hquad ⊗[F] AmbientRing I F K hquad) *
       QuadraticUnitaryCoordinateR7.toPoints I F K hquad (Algebra.TensorProduct.includeRight :
        AmbientRing I F K hquad →ₐ[F] AmbientRing I F K hquad ⊗[F] AmbientRing I F K hquad)) := rfl

theorem quotientMap_counit :
    (counitAlgHom F (CoordinateRing I F K hquad E)).comp (quotientMap I F K hquad E) =
      counitAlgHom F (AmbientRing I F K hquad) := by
  rw [counit_eq,fromPoints_comp,ambient_counit_eq]
  rfl

private theorem ambient_fromPoints_product_natural
    {A B : Type u} [CommRing A] [Algebra F A] [CommRing B] [Algebra F B]
    (f : A →ₐ[F] B)
    (x y : QuadraticSplitUnitaryCoordinatesR7.unitary I F K hquad A) :
    f.comp (QuadraticUnitaryCoordinateR7.fromPoints I F K hquad (x*y)) =
      QuadraticUnitaryCoordinateR7.fromPoints I F K hquad
        (QuadraticSplitUnitaryCoordinatesR7.map I F K hquad F A B f x *
         QuadraticSplitUnitaryCoordinatesR7.map I F K hquad F A B f y) := by
  apply (QuadraticUnitaryCoordinateR7.coordinateEquiv I F K hquad).injective
  change QuadraticUnitaryCoordinateR7.toPoints I F K hquad _ =
    QuadraticUnitaryCoordinateR7.toPoints I F K hquad _
  rw [QuadraticUnitaryCoordinateR7.toPoints_comp,
    QuadraticUnitaryCoordinateR7.toPoints_fromPoints,
    QuadraticUnitaryCoordinateR7.toPoints_fromPoints,map_mul]

private theorem ambient_map_toPoints_eq
    {A B : Type u} [CommRing A] [Algebra F A] [CommRing B] [Algebra F B]
    (f : A →ₐ[F] B) (p : AmbientRing I F K hquad →ₐ[F] A)
    (q : AmbientRing I F K hquad →ₐ[F] B) (hp : f.comp p=q) :
    QuadraticSplitUnitaryCoordinatesR7.map I F K hquad F A B f
      (QuadraticUnitaryCoordinateR7.toPoints I F K hquad p)=
        QuadraticUnitaryCoordinateR7.toPoints I F K hquad q := by
  rw [← QuadraticUnitaryCoordinateR7.toPoints_comp I F K hquad (A := A) (B := B),hp]

private theorem ambient_comul_map {S : Type u} [CommRing S] [Algebra F S]
    (q : AmbientRing I F K hquad →ₐ[F] S) :
    (Algebra.TensorProduct.map q q).comp (comulAlgHom F (AmbientRing I F K hquad)) =
      QuadraticUnitaryCoordinateR7.fromPoints I F K hquad (A := S ⊗[F] S)
        (QuadraticUnitaryCoordinateR7.toPoints I F K hquad
          ((Algebra.TensorProduct.includeLeft : S →ₐ[F] S ⊗[F] S).comp q) *
         QuadraticUnitaryCoordinateR7.toPoints I F K hquad
          ((Algebra.TensorProduct.includeRight : S →ₐ[F] S ⊗[F] S).comp q)) := by
  rw [ambient_comul_eq,ambient_fromPoints_product_natural I F K hquad
    (A := AmbientRing I F K hquad ⊗[F] AmbientRing I F K hquad) (B := S ⊗[F] S)]
  apply congrArg (QuadraticUnitaryCoordinateR7.fromPoints I F K hquad (A := S ⊗[F] S))
  apply congrArg₂ (·*·)
  · apply ambient_map_toPoints_eq I F K hquad
      (A := AmbientRing I F K hquad ⊗[F] AmbientRing I F K hquad) (B := S ⊗[F] S)
    exact Algebra.TensorProduct.map_comp_includeLeft q q
  · apply ambient_map_toPoints_eq I F K hquad
      (A := AmbientRing I F K hquad ⊗[F] AmbientRing I F K hquad) (B := S ⊗[F] S)
    exact Algebra.TensorProduct.map_comp_includeRight q q

theorem quotientMap_comul :
    (Algebra.TensorProduct.map (quotientMap I F K hquad E) (quotientMap I F K hquad E)).comp
      (comulAlgHom F (AmbientRing I F K hquad)) =
        (comulAlgHom F (CoordinateRing I F K hquad E)).comp (quotientMap I F K hquad E) := by
  rw [comul_eq,fromPoints_comp]
  exact ambient_comul_map I F K hquad (quotientMap I F K hquad E)

def quotientBialgHom : AmbientRing I F K hquad →ₐc[F] CoordinateRing I F K hquad E :=
  .ofAlgHom (quotientMap I F K hquad E) (quotientMap_counit I F K hquad E)
    (quotientMap_comul I F K hquad E)

end Feit.QuadraticUnitarySubalgebraHopfR7
