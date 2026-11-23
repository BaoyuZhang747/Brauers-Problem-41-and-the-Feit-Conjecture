import Feit.QuadraticSplitUnitaryCoordinatesR7
import Feit.ImportedAlgebraCategoryCommAlgCatBasicR6
import Mathlib.Algebra.Category.Grp.Basic

/-! The genuine quadratic unitary F-group functor and its special subgroup,
over every commutative F-algebra. Scalar restriction to the SAME specified
splitting field is naturally the literal GL/SL functor. No representability
or geometric Levi predicate is assumed by these constructions. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
open scoped TensorProduct
namespace Feit.QuadraticUnitaryFunctorR7
open QuadraticSplitUnitaryCoordinatesR7

universe u
variable (I F K : Type u) [Fintype I] [DecidableEq I]
  [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2)

/-- Actual unitary Gram groups on the quadratic tensor algebras. -/
def points : CommAlgCat.{u} F ⥤ GrpCat.{u} where
  obj A := GrpCat.of (unitary I F K hquad A)
  map {A B} f := GrpCat.ofHom (QuadraticSplitUnitaryCoordinatesR7.map I F K hquad F A B f.hom)
  map_id A := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro g
    apply Subtype.ext
    apply Units.ext
    ext i j
    change Algebra.TensorProduct.map (AlgHom.id F K) (AlgHom.id F A) (g.val.val i j) = _
    rw [Algebra.TensorProduct.map_id]
    rfl
  map_comp {A B C} f g := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro x
    apply Subtype.ext
    apply Units.ext
    ext i j
    change Algebra.TensorProduct.map (AlgHom.id F K) (g.hom.comp f.hom) (x.val.val i j) = _
    exact congrArg (fun q : K ⊗[F] A →ₐ[F] K ⊗[F] C => q (x.val.val i j))
      (Algebra.TensorProduct.map_comp (AlgHom.id F K) (AlgHom.id F K) g.hom f.hom)

/-- Determinant-one points, with the same tensor and coefficient maps. -/
def specialPoints : CommAlgCat.{u} F ⥤ GrpCat.{u} where
  obj A := GrpCat.of (special I F K hquad A)
  map {A B} f := GrpCat.ofHom (specialMap I F K hquad F A B f.hom)
  map_id A := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro g
    apply Subtype.ext
    exact ConcreteCategory.congr_hom ((points I F K hquad).map_id A) g.val
  map_comp {A B C} f g := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro x
    apply Subtype.ext
    exact ConcreteCategory.congr_hom ((points I F K hquad).map_comp f g) x.val

/-- The original determinant-one subgroup inclusion is natural. -/
def specialInclusion : specialPoints I F K hquad ⟶ points I F K hquad where
  app A := GrpCat.ofHom (special I F K hquad A).subtype
  naturality {A B} f := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro x
    rfl

variable (L : Type u) [Field L] [Algebra F L] (e : K →ₐ[F] L)

/-- Restrict the actual scalar algebra along F → L. -/
def scalarRestriction : CommAlgCat.{u} L ⥤ CommAlgCat.{u} F where
  obj A :=
    letI : Algebra F A := Algebra.compHom A (algebraMap F L)
    CommAlgCat.of F A
  map {A B} f :=
    letI : Algebra F A := Algebra.compHom A (algebraMap F L)
    letI : Algebra F B := Algebra.compHom B (algebraMap F L)
    letI : IsScalarTower F L A := .of_algebraMap_eq' rfl
    letI : IsScalarTower F L B := .of_algebraMap_eq' rfl
    CommAlgCat.ofHom (f.hom.restrictScalars F)

/-- Literal GL points, with entrywise algebra maps. -/
def linearPoints : CommAlgCat.{u} L ⥤ GrpCat.{u} where
  obj A := GrpCat.of (Matrix.GeneralLinearGroup I A)
  map f := GrpCat.ofHom (Matrix.GeneralLinearGroup.map f.hom.toRingHom)
  map_id A := by apply GrpCat.hom_ext; apply MonoidHom.ext; intro g; rfl
  map_comp f g := by apply GrpCat.hom_ext; apply MonoidHom.ext; intro x; rfl

/-- Literal SL points, with the actual determinant-one maps. -/
def specialLinearPoints : CommAlgCat.{u} L ⥤ GrpCat.{u} where
  obj A := GrpCat.of (Matrix.SpecialLinearGroup I A)
  map f := GrpCat.ofHom (Matrix.SpecialLinearGroup.map f.hom.toRingHom)
  map_id A := by apply GrpCat.hom_ext; apply MonoidHom.ext; intro g; rfl
  map_comp f g := by apply GrpCat.hom_ext; apply MonoidHom.ext; intro x; rfl

local instance restrictedAlgebra (A : CommAlgCat.{u} L) : Algebra F A :=
  Algebra.compHom A (algebraMap F L)
local instance restrictedTower (A : CommAlgCat.{u} L) : IsScalarTower F L A :=
  .of_algebraMap_eq' rfl

/-- The actual F-unitary functor splits over the original embedding, naturally
on every commutative L-algebra, including nonreduced algebras. -/
def splitIso : scalarRestriction F L ⋙ points I F K hquad ≅ linearPoints I L :=
  NatIso.ofComponents (fun A => by
    letI : Algebra F A := Algebra.compHom A (algebraMap F L)
    letI : IsScalarTower F L A := .of_algebraMap_eq' rfl
    exact (QuadraticSplitUnitaryCoordinatesR7.equiv I F K hquad L e A).toGrpIso) (by
      intro A B f
      apply GrpCat.hom_ext
      apply MonoidHom.ext
      intro g
      exact QuadraticSplitUnitaryCoordinatesR7.equiv_natural I F K hquad L e A B f.hom g)

/-- The determinant-one F-functor splits to actual SL with the same coordinates. -/
def specialSplitIso : scalarRestriction F L ⋙ specialPoints I F K hquad ≅
    specialLinearPoints I L :=
  NatIso.ofComponents (fun A => by
    letI : Algebra F A := Algebra.compHom A (algebraMap F L)
    letI : IsScalarTower F L A := .of_algebraMap_eq' rfl
    exact (QuadraticSplitUnitaryCoordinatesR7.specialEquiv I F K hquad L e A).toGrpIso) (by
      intro A B f
      apply GrpCat.hom_ext
      apply MonoidHom.ext
      intro g
      exact QuadraticSplitUnitaryCoordinatesR7.specialEquiv_natural I F K hquad L e A B f.hom g)

end Feit.QuadraticUnitaryFunctorR7
