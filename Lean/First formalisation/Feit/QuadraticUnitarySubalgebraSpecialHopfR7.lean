import Feit.QuadraticUnitarySubalgebraSpecialCoordinateR7
import Feit.QuadraticUnitarySubalgebraHopfR7
import Feit.GeneralLinearDiagonalHopfR6

/-! The actual determinant-one lower unitary group is represented by the
two-coordinate determinant quotient. Its genuine Hopf structure and inclusion
are derived from the exact group law on every commutative F-algebra. -/

noncomputable section
open CategoryTheory Opposite Bialgebra
open scoped TensorProduct CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Feit.QuadraticUnitarySubalgebraSpecialHopfR7
open QuadraticUnitarySubalgebraSpecialCoordinateR7

universe u
variable (I F K : Type u) [Fintype I] [DecidableEq I]
  [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2) (E : Subalgebra K (Matrix I I K))

local instance lowerCommRing : CommRing (LowerRing I F K hquad E) :=
  inferInstanceAs (CommRing (QuadraticUnitarySubalgebraCoordinateR7.AmbientRing I F K hquad ⧸
    QuadraticUnitarySubalgebraCoordinateR7.equationIdeal I F K hquad E))

local instance lowerTensorCommRing :
    CommRing (LowerRing I F K hquad E ⊗[F] LowerRing I F K hquad E) :=
  Algebra.TensorProduct.instCommRing (R := F)
    (A := LowerRing I F K hquad E) (B := LowerRing I F K hquad E)

local instance coordinateCommRing : CommRing (SpecialRing I F K hquad E) :=
  inferInstanceAs (CommRing (LowerRing I F K hquad E ⧸ determinantIdeal I F K hquad E))

local instance coordinateTensorCommRing :
    CommRing (SpecialRing I F K hquad E ⊗[F] SpecialRing I F K hquad E) :=
  Algebra.TensorProduct.instCommRing (R := F)
    (A := SpecialRing I F K hquad E) (B := SpecialRing I F K hquad E)

abbrev coordinateObject : (CommAlgCat.{u} F)ᵒᵖ :=
  op (CommAlgCat.of F (SpecialRing I F K hquad E))

def points : ((CommAlgCat.{u} F)ᵒᵖ)ᵒᵖ ⥤ MonCat.{u} where
  obj A := MonCat.of (QuadraticUnitarySubalgebraSpecialR7.points I F K hquad E A.unop.unop)
  map f := MonCat.ofHom (QuadraticUnitarySubalgebraSpecialR7.map I F K hquad E _ _ f.unop.unop.hom)
  map_id A := by
    apply MonCat.hom_ext
    apply MonoidHom.ext
    intro g
    exact QuadraticUnitarySubalgebraSpecialR7.map_id I F K hquad E A.unop.unop g
  map_comp f g := by
    apply MonCat.hom_ext
    apply MonoidHom.ext
    intro x
    exact (QuadraticUnitarySubalgebraSpecialR7.map_comp I F K hquad E _ _ _
      f.unop.unop.hom g.unop.unop.hom x).symm

private def homAlgEquiv (X : (CommAlgCat.{u} F)ᵒᵖ) :
    (X ⟶ coordinateObject I F K hquad E) ≃
      (SpecialRing I F K hquad E →ₐ[F] X.unop) where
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
  homEquiv_comp {X X'} f g := toSpecial_comp I F K hquad E
    (A := X'.unop) (B := X.unop) g.unop.hom f.unop.hom

instance coordinateMonObj : MonObj (coordinateObject I F K hquad E) :=
  MonObj.ofRepresentableBy (coordinateObject I F K hquad E) (points I F K hquad E)
    (represented I F K hquad E)

def pointMulEquiv (A : CommAlgCat.{u} F) :
    ((op A) ⟶ coordinateObject I F K hquad E) ≃*
      QuadraticUnitarySubalgebraSpecialR7.points I F K hquad E A :=
  ((yonedaMonObjIsoOfRepresentableBy (coordinateObject I F K hquad E) (points I F K hquad E)
    (represented I F K hquad E)).app (op (op A))).monCatIsoToMulEquiv

theorem pointMulEquiv_apply (A : CommAlgCat.{u} F)
    (f : (op A) ⟶ coordinateObject I F K hquad E) :
    pointMulEquiv I F K hquad E A f = toSpecial I F K hquad E f.unop.hom := rfl

instance coordinateGrpObj : GrpObj (coordinateObject I F K hquad E) :=
  GrpObj.ofInvertible (coordinateObject I F K hquad E) (fun X f =>
    let e := pointMulEquiv I F K hquad E X.unop
    { invOf := e.symm ((e f)⁻¹)
      invOf_mul_self := e.injective (by simp)
      mul_invOf_self := e.injective (by simp) })

instance coordinateHopf : HopfAlgebra F (SpecialRing I F K hquad E) :=
  ((commHopfAlgCatEquivCogrpCommAlgCat F).inverse.obj
    (op (Grp.mk (coordinateObject I F K hquad E)))).hopfAlgebra

theorem counit_eq : counitAlgHom F (SpecialRing I F K hquad E) =
    fromSpecial I F K hquad E (1 : QuadraticUnitarySubalgebraSpecialR7.points I F K hquad E F) := rfl

theorem comul_eq : comulAlgHom F (SpecialRing I F K hquad E) =
    fromSpecial I F K hquad E
      (A := SpecialRing I F K hquad E ⊗[F] SpecialRing I F K hquad E)
      (toSpecial I F K hquad E (A := SpecialRing I F K hquad E ⊗[F] SpecialRing I F K hquad E) (Algebra.TensorProduct.includeLeft :
        SpecialRing I F K hquad E →ₐ[F] SpecialRing I F K hquad E ⊗[F] SpecialRing I F K hquad E) *
       toSpecial I F K hquad E (A := SpecialRing I F K hquad E ⊗[F] SpecialRing I F K hquad E) (Algebra.TensorProduct.includeRight :
        SpecialRing I F K hquad E →ₐ[F] SpecialRing I F K hquad E ⊗[F] SpecialRing I F K hquad E)) := rfl

theorem ambient_counit_eq : counitAlgHom F (LowerRing I F K hquad E) =
    QuadraticUnitarySubalgebraCoordinateR7.fromPoints I F K hquad E
      (1 : QuadraticUnitarySubalgebraPointsR7.points I F K hquad E F) := rfl

theorem ambient_comul_eq : comulAlgHom F (LowerRing I F K hquad E) =
    QuadraticUnitarySubalgebraCoordinateR7.fromPoints I F K hquad E
      (A := LowerRing I F K hquad E ⊗[F] LowerRing I F K hquad E)
      (QuadraticUnitarySubalgebraCoordinateR7.toPoints I F K hquad E (Algebra.TensorProduct.includeLeft :
        LowerRing I F K hquad E →ₐ[F] LowerRing I F K hquad E ⊗[F] LowerRing I F K hquad E) *
       QuadraticUnitarySubalgebraCoordinateR7.toPoints I F K hquad E (Algebra.TensorProduct.includeRight :
        LowerRing I F K hquad E →ₐ[F] LowerRing I F K hquad E ⊗[F] LowerRing I F K hquad E)) := rfl

theorem specialQuotient_counit :
    (counitAlgHom F (SpecialRing I F K hquad E)).comp (specialQuotient I F K hquad E) =
      counitAlgHom F (LowerRing I F K hquad E) := by
  rw [counit_eq,fromSpecial_comp,ambient_counit_eq]
  rfl

private theorem ambient_fromPoints_product_natural
    {A B : Type u} [CommRing A] [Algebra F A] [CommRing B] [Algebra F B]
    (f : A →ₐ[F] B)
    (x y : QuadraticUnitarySubalgebraPointsR7.points I F K hquad E A) :
    f.comp (QuadraticUnitarySubalgebraCoordinateR7.fromPoints I F K hquad E (x*y)) =
      QuadraticUnitarySubalgebraCoordinateR7.fromPoints I F K hquad E
        (QuadraticUnitarySubalgebraPointsR7.map I F K hquad E A B f x *
         QuadraticUnitarySubalgebraPointsR7.map I F K hquad E A B f y) := by
  apply (QuadraticUnitarySubalgebraCoordinateR7.coordinateEquiv I F K hquad E).injective
  change QuadraticUnitarySubalgebraCoordinateR7.toPoints I F K hquad E _ =
    QuadraticUnitarySubalgebraCoordinateR7.toPoints I F K hquad E _
  rw [QuadraticUnitarySubalgebraCoordinateR7.toPoints_comp,
    QuadraticUnitarySubalgebraCoordinateR7.toPoints_fromPoints,
    QuadraticUnitarySubalgebraCoordinateR7.toPoints_fromPoints,map_mul]

private theorem ambient_map_toPoints_eq
    {A B : Type u} [CommRing A] [Algebra F A] [CommRing B] [Algebra F B]
    (f : A →ₐ[F] B) (p : LowerRing I F K hquad E →ₐ[F] A)
    (q : LowerRing I F K hquad E →ₐ[F] B) (hp : f.comp p=q) :
    QuadraticUnitarySubalgebraPointsR7.map I F K hquad E A B f
      (QuadraticUnitarySubalgebraCoordinateR7.toPoints I F K hquad E p)=
        QuadraticUnitarySubalgebraCoordinateR7.toPoints I F K hquad E q := by
  rw [← QuadraticUnitarySubalgebraCoordinateR7.toPoints_comp I F K hquad E (A := A) (B := B),hp]

private theorem ambient_comul_map {S : Type u} [CommRing S] [Algebra F S]
    (q : LowerRing I F K hquad E →ₐ[F] S) :
    (Algebra.TensorProduct.map q q).comp (comulAlgHom F (LowerRing I F K hquad E)) =
      QuadraticUnitarySubalgebraCoordinateR7.fromPoints I F K hquad E (A := S ⊗[F] S)
        (QuadraticUnitarySubalgebraCoordinateR7.toPoints I F K hquad E
          ((Algebra.TensorProduct.includeLeft : S →ₐ[F] S ⊗[F] S).comp q) *
         QuadraticUnitarySubalgebraCoordinateR7.toPoints I F K hquad E
          ((Algebra.TensorProduct.includeRight : S →ₐ[F] S ⊗[F] S).comp q)) := by
  rw [ambient_comul_eq,ambient_fromPoints_product_natural I F K hquad E
    (A := LowerRing I F K hquad E ⊗[F] LowerRing I F K hquad E) (B := S ⊗[F] S)]
  apply congrArg (QuadraticUnitarySubalgebraCoordinateR7.fromPoints I F K hquad E (A := S ⊗[F] S))
  apply congrArg₂ (·*·)
  · apply ambient_map_toPoints_eq I F K hquad E
      (A := LowerRing I F K hquad E ⊗[F] LowerRing I F K hquad E) (B := S ⊗[F] S)
    exact Algebra.TensorProduct.map_comp_includeLeft q q
  · apply ambient_map_toPoints_eq I F K hquad E
      (A := LowerRing I F K hquad E ⊗[F] LowerRing I F K hquad E) (B := S ⊗[F] S)
    exact Algebra.TensorProduct.map_comp_includeRight q q

theorem specialQuotient_comul :
    (Algebra.TensorProduct.map (specialQuotient I F K hquad E) (specialQuotient I F K hquad E)).comp
      (comulAlgHom F (LowerRing I F K hquad E)) =
        (comulAlgHom F (SpecialRing I F K hquad E)).comp (specialQuotient I F K hquad E) := by
  rw [comul_eq,fromSpecial_comp]
  change (Algebra.TensorProduct.map (specialQuotient I F K hquad E)
    (specialQuotient I F K hquad E)).comp (comulAlgHom F (LowerRing I F K hquad E)) =
      QuadraticUnitarySubalgebraCoordinateR7.fromPoints I F K hquad E
        (A := SpecialRing I F K hquad E ⊗[F] SpecialRing I F K hquad E)
        (QuadraticUnitarySubalgebraCoordinateR7.toPoints I F K hquad E
          ((Algebra.TensorProduct.includeLeft : SpecialRing I F K hquad E →ₐ[F]
            SpecialRing I F K hquad E ⊗[F] SpecialRing I F K hquad E).comp (specialQuotient I F K hquad E)) *
         QuadraticUnitarySubalgebraCoordinateR7.toPoints I F K hquad E
          ((Algebra.TensorProduct.includeRight : SpecialRing I F K hquad E →ₐ[F]
            SpecialRing I F K hquad E ⊗[F] SpecialRing I F K hquad E).comp (specialQuotient I F K hquad E)))
  exact ambient_comul_map I F K hquad E (specialQuotient I F K hquad E)

def specialQuotientBialgHom : LowerRing I F K hquad E →ₐc[F] SpecialRing I F K hquad E :=
  .ofAlgHom (specialQuotient I F K hquad E) (specialQuotient_counit I F K hquad E)
    (specialQuotient_comul I F K hquad E)

end Feit.QuadraticUnitarySubalgebraSpecialHopfR7
