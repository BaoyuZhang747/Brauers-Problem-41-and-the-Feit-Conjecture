import Feit.SourceUnitaryLowerFGraphR7

/-! Actual F-functor automorphisms for the SAME original corrected graph
on the descended lower GU and SU groups. Their ambient and determinant-one
inclusions commute as natural transformations, without an assumed action
or representability comparison. -/

noncomputable section
open scoped Classical
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUnitaryLowerFGraphFunctorR7
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteUnitaryEigenKernelProfilesR3 ScalarLabelWeightedSupportR6
open SourceUnitaryLowerTensorComparisonR7 SourceUnitaryLowerFGraphR7

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L)
  (K : Type) [Field K] [Algebra F K] (hquad : Module.finrank F K=2) (e : K→ₐ[F]L)
  (z : fixedTorus (inverseFrobenius F L) 1)
  (hgraph : ∀x,weight L (inverseFrobenius F L) d n lam (z.val*x⁻¹)=weight L (inverseFrobenius F L) d n lam x)

def functor : CommAlgCat.{0} F ⥤ GrpCat.{0} where
  obj A := GrpCat.of (points F L d n lam hn hLang K hquad e z hgraph A)
  map {A B} f := GrpCat.ofHom (QuadraticUnitarySubalgebraPointsR7.map (Fin n) F K hquad
    (rationalAlgebra F L d n lam hn hLang K e z hgraph) A B f.hom)
  map_id A := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    exact QuadraticUnitarySubalgebraPointsR7.map_id (Fin n) F K hquad
      (rationalAlgebra F L d n lam hn hLang K e z hgraph) A
  map_comp {A B C} f g := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro x
    exact (QuadraticUnitarySubalgebraPointsR7.map_comp (Fin n) F K hquad
      (rationalAlgebra F L d n lam hn hLang K e z hgraph) A B C f.hom g.hom x).symm

def specialFunctor : CommAlgCat.{0} F ⥤ GrpCat.{0} where
  obj A := GrpCat.of (specialPoints F L d n lam hn hLang K hquad e z hgraph A)
  map {A B} f := GrpCat.ofHom (SourceUnitaryLowerFGraphR7.specialMap F L d n lam hn hLang K hquad e z hgraph A B f.hom)
  map_id A := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro x
    apply Subtype.ext
    exact ConcreteCategory.congr_hom ((QuadraticUnitaryFunctorR7.specialPoints (Fin n) F K hquad).map_id A) x.val
  map_comp {A B C} f g := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro x
    apply Subtype.ext
    exact ConcreteCategory.congr_hom ((QuadraticUnitaryFunctorR7.specialPoints (Fin n) F K hquad).map_comp f g) x.val

def inclusion : functor F L d n lam hn hLang K hquad e z hgraph ⟶
    QuadraticUnitaryFunctorR7.points (Fin n) F K hquad where
  app A := GrpCat.ofHom (points F L d n lam hn hLang K hquad e z hgraph A).subtype
  naturality {A B} f := by apply GrpCat.hom_ext;apply MonoidHom.ext;intro g;rfl

def specialInclusion : specialFunctor F L d n lam hn hLang K hquad e z hgraph ⟶
    QuadraticUnitaryFunctorR7.specialPoints (Fin n) F K hquad where
  app A := GrpCat.ofHom (specialPoints F L d n lam hn hLang K hquad e z hgraph A).subtype
  naturality {A B} f := by apply GrpCat.hom_ext;apply MonoidHom.ext;intro g;rfl

def determinantOneInclusion : specialFunctor F L d n lam hn hLang K hquad e z hgraph ⟶
    functor F L d n lam hn hLang K hquad e z hgraph where
  app A := GrpCat.ofHom
    { toFun := fun g=>⟨g.val.val,g.property⟩
      map_one' := rfl
      map_mul' _ _ := rfl }
  naturality {A B} f := by apply GrpCat.hom_ext;apply MonoidHom.ext;intro g;rfl

def ambientGraphIso : QuadraticUnitaryFunctorR7.points (Fin n) F K hquad ≅
    QuadraticUnitaryFunctorR7.points (Fin n) F K hquad :=
  NatIso.ofComponents (fun A=>(ambientGraph F L d n lam hn hLang K hquad e z hgraph A).toGrpIso) (by
    intro A B f
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro g
    exact (ambientGraph_natural F L d n lam hn hLang K hquad e z hgraph A B f.hom g).symm)

def ambientSpecialGraphIso : QuadraticUnitaryFunctorR7.specialPoints (Fin n) F K hquad ≅
    QuadraticUnitaryFunctorR7.specialPoints (Fin n) F K hquad :=
  NatIso.ofComponents (fun A=>(ambientSpecialGraph F L d n lam hn hLang K hquad e z hgraph A).toGrpIso) (by
    intro A B f
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro g
    exact (ambientSpecialGraph_natural F L d n lam hn hLang K hquad e z hgraph A B f.hom g).symm)

variable (hDescent :
  letI : Algebra K L := e.toRingHom.toAlgebra
  letI : IsScalarTower F K L := IsScalarTower.of_algHom e
  letI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.tower_top (K:=F) K
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  AlgebraicClosureMatrixSubspaceDescentStatementR7.Statement K L (Fin n))

def graphIso : functor F L d n lam hn hLang K hquad e z hgraph ≅
    functor F L d n lam hn hLang K hquad e z hgraph :=
  NatIso.ofComponents (fun A=>(graph F L d n lam hn hLang K hquad e z hgraph A hDescent).toGrpIso) (by
    intro A B f
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro g
    exact (graph_natural F L d n lam hn hLang K hquad e z hgraph A B f.hom hDescent g).symm)

def specialGraphIso : specialFunctor F L d n lam hn hLang K hquad e z hgraph ≅
    specialFunctor F L d n lam hn hLang K hquad e z hgraph :=
  NatIso.ofComponents (fun A=>(specialGraph F L d n lam hn hLang K hquad e z hgraph A hDescent).toGrpIso) (by
    intro A B f
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro g
    exact (specialGraph_natural F L d n lam hn hLang K hquad e z hgraph A B f.hom hDescent g).symm)

theorem graph_inclusion :
    (graphIso F L d n lam hn hLang K hquad e z hgraph hDescent).hom ≫
      inclusion F L d n lam hn hLang K hquad e z hgraph=
    inclusion F L d n lam hn hLang K hquad e z hgraph ≫
      (ambientGraphIso F L d n lam hn hLang K hquad e z hgraph).hom := by
  apply NatTrans.ext
  funext A
  apply GrpCat.hom_ext
  apply MonoidHom.ext
  intro g
  rfl

theorem specialGraph_inclusion :
    (specialGraphIso F L d n lam hn hLang K hquad e z hgraph hDescent).hom ≫
      specialInclusion F L d n lam hn hLang K hquad e z hgraph=
    specialInclusion F L d n lam hn hLang K hquad e z hgraph ≫
      (ambientSpecialGraphIso F L d n lam hn hLang K hquad e z hgraph).hom := by
  apply NatTrans.ext
  funext A
  apply GrpCat.hom_ext
  apply MonoidHom.ext
  intro g
  rfl

theorem determinantOne_graph :
    (specialGraphIso F L d n lam hn hLang K hquad e z hgraph hDescent).hom ≫
      determinantOneInclusion F L d n lam hn hLang K hquad e z hgraph=
    determinantOneInclusion F L d n lam hn hLang K hquad e z hgraph ≫
      (graphIso F L d n lam hn hLang K hquad e z hgraph hDescent).hom := by
  apply NatTrans.ext
  funext A
  apply GrpCat.hom_ext
  apply MonoidHom.ext
  intro g
  rfl

end Feit.SourceUnitaryLowerFGraphFunctorR7
