import Feit.SourceUnitaryTensorAlgebraR7
import Feit.QuadraticUnitaryFunctorR7

/-! The actual same-h subgroup functors over the splitting field, with
literal natural inclusions into quadratic GU/SU and a natural equivalence
to the unit-point functor of the SAME conjugated matrix algebra. These are
L-functors; effective descent to F is a separate construction. -/

noncomputable section
open CategoryTheory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUnitaryTensorFunctorR7
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteUnitaryEigenKernelProfilesR3 ScalarLabelProjectiveCentralizerR6
open ScalarLabelWeightedSupportR6 SourceUnitaryTensorSubgroupsR7

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L)
  (K : Type) [Field K] [Algebra F K] (hquad : Module.finrank F K=2) (e : K→ₐ[F]L)
  (z : fixedTorus (inverseFrobenius F L) 1)
  (hgraph : ∀x,weight L (inverseFrobenius F L) d n lam (z.val*x⁻¹)=weight L (inverseFrobenius F L) d n lam x)

local instance restrictedAlgebra (A : CommAlgCat.{0} L) : Algebra F A :=
  Algebra.compHom A (algebraMap F L)
local instance restrictedTower (A : CommAlgCat.{0} L) : IsScalarTower F L A :=
  .of_algebraMap_eq' rfl

def points : CommAlgCat.{0} L ⥤ GrpCat.{0} where
  obj A := GrpCat.of (subgroup F L d n lam hn hLang K hquad e z hgraph A)
  map f := GrpCat.ofHom
    (SourceUnitaryTensorNaturalityR7.subgroupMap F L d n lam hn hLang K hquad e z hgraph _ _ f.hom)
  map_id A := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    exact SourceUnitaryTensorNaturalityR7.subgroupMap_id F L d n lam hn hLang K hquad e z hgraph A
  map_comp {A B C} f g := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro x
    exact (SourceUnitaryTensorNaturalityR7.subgroupMap_comp
      F L d n lam hn hLang K hquad e z hgraph A B f.hom C g.hom x).symm

def specialPoints : CommAlgCat.{0} L ⥤ GrpCat.{0} where
  obj A := GrpCat.of (specialSubgroup F L d n lam hn hLang K hquad e z hgraph A)
  map f := GrpCat.ofHom
    (SourceUnitaryTensorNaturalityR7.specialMap F L d n lam hn hLang K hquad e z hgraph _ _ f.hom)
  map_id A := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    exact SourceUnitaryTensorNaturalityR7.specialMap_id F L d n lam hn hLang K hquad e z hgraph A
  map_comp {A B C} f g := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro x
    exact (SourceUnitaryTensorNaturalityR7.specialMap_comp
      F L d n lam hn hLang K hquad e z hgraph A B f.hom C g.hom x).symm

def inclusion : points F L d n lam hn hLang K hquad e z hgraph ⟶
    QuadraticUnitaryFunctorR7.scalarRestriction F L ⋙ QuadraticUnitaryFunctorR7.points (Fin n) F K hquad where
  app A := GrpCat.ofHom (subgroup F L d n lam hn hLang K hquad e z hgraph A).subtype
  naturality {A B} f := by apply GrpCat.hom_ext; apply MonoidHom.ext; intro x; rfl

def specialInclusion : specialPoints F L d n lam hn hLang K hquad e z hgraph ⟶
    QuadraticUnitaryFunctorR7.scalarRestriction F L ⋙ QuadraticUnitaryFunctorR7.specialPoints (Fin n) F K hquad where
  app A := GrpCat.ofHom (specialSubgroup F L d n lam hn hLang K hquad e z hgraph A).subtype
  naturality {A B} f := by apply GrpCat.hom_ext; apply MonoidHom.ext; intro x; rfl

def determinantOneInclusion : specialPoints F L d n lam hn hLang K hquad e z hgraph ⟶
    points F L d n lam hn hLang K hquad e z hgraph where
  app A := GrpCat.ofHom
    { toFun g := ⟨g.val.val,g.property⟩
      map_one' := rfl
      map_mul' _ _ := rfl }
  naturality {A B} f := by apply GrpCat.hom_ext; apply MonoidHom.ext; intro x; rfl

def algebraPoints : CommAlgCat.{0} L ⥤ GrpCat.{0} where
  obj A := GrpCat.of (MatrixSubalgebraUnitFunctorR7.points L A (Fin n)
    (SourceUnitaryTensorAlgebraR7.sourceAlgebra F L d n lam hn hLang z hgraph))
  map {A B} f := GrpCat.ofHom (MatrixSubalgebraUnitFunctorR7.pointsMap L A (Fin n)
    (SourceUnitaryTensorAlgebraR7.sourceAlgebra F L d n lam hn hLang z hgraph) B f.hom)
  map_id A := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    exact MatrixSubalgebraUnitFunctorR7.pointsMap_id L A (Fin n)
      (SourceUnitaryTensorAlgebraR7.sourceAlgebra F L d n lam hn hLang z hgraph)
  map_comp {A B C} f g := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro x
    exact (MatrixSubalgebraUnitFunctorR7.pointsMap_comp L A (Fin n)
      (SourceUnitaryTensorAlgebraR7.sourceAlgebra F L d n lam hn hLang z hgraph) B C f.hom g.hom x).symm

def unitPointsIso : points F L d n lam hn hLang K hquad e z hgraph ≅
    algebraPoints F L d n lam hn hLang z hgraph :=
  NatIso.ofComponents (fun A =>
    (SourceUnitaryTensorAlgebraR7.unitPointsEquiv F L d n lam hn hLang K hquad e z hgraph A).toGrpIso) (by
      intro A B f
      apply GrpCat.hom_ext
      apply MonoidHom.ext
      exact SourceUnitaryTensorAlgebraR7.unitPointsEquiv_natural
        F L d n lam hn hLang K hquad e z hgraph A B f.hom)

theorem unitPointsIso_inclusion (A : CommAlgCat.{0} L)
    (g : subgroup F L d n lam hn hLang K hquad e z hgraph A) :
    ((unitPointsIso F L d n lam hn hLang K hquad e z hgraph).hom.app A g).val=
      QuadraticSplitUnitaryCoordinatesR7.equiv (Fin n) F K hquad L e A g.val := rfl

end Feit.SourceUnitaryTensorFunctorR7
