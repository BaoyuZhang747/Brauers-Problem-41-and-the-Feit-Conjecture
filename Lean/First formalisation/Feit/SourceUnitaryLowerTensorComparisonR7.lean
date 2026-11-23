import Feit.QuadraticUnitarySubalgebraSplitR7
import Feit.SourceUnitaryRationalAdjointR7
import Feit.SourceUnitaryAlgebraBaseChangeR7
import Feit.SourceUnitaryTensorAlgebraR7

/-! The actual descended K-subalgebra defines exactly the SAME-h unitary
tensor subgroup over every commutative L-algebra. Its determinant-one
subgroup and ambient inclusions are retained literally. All comparisons
come from the original Lang matrix, its proved adjoint stability, and the
registered matrix-subspace descent; no subgroup comparison is assumed. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUnitaryLowerTensorComparisonR7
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

def rationalAlgebra : Subalgebra K (Matrix (Fin n) (Fin n) K) :=
  SourceUnitaryRationalAlgebraR7.algebra F L d n lam hn hLang K e
    (ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam z.val hgraph)

variable (A : Type) [CommRing A] [Algebra L A] [Algebra F A] [IsScalarTower F L A]

abbrev lowerPoints := QuadraticUnitarySubalgebraPointsR7.points (Fin n) F K hquad
  (rationalAlgebra F L d n lam hn hLang K e z hgraph) A

def specialLowerPoints : Subgroup (QuadraticSplitUnitaryCoordinatesR7.special (Fin n) F K hquad A) :=
  (lowerPoints F L d n lam hn hLang K hquad e z hgraph A).comap
    (QuadraticSplitUnitaryCoordinatesR7.special (Fin n) F K hquad A).subtype

variable (hDescent :
  letI : Algebra K L := e.toRingHom.toAlgebra
  letI : IsScalarTower F K L := IsScalarTower.of_algHom e
  letI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.tower_top (K:=F) K
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  AlgebraicClosureMatrixSubspaceDescentStatementR7.Statement K L (Fin n))

include hDescent in
theorem mem_lowerPoints_iff (g : QuadraticSplitUnitaryCoordinatesR7.unitary (Fin n) F K hquad A) :
    g∈lowerPoints F L d n lam hn hLang K hquad e z hgraph A ↔
      g∈subgroup F L d n lam hn hLang K hquad e z hgraph A := by
  letI : Algebra K A := Algebra.compHom A e.toRingHom
  have h0 := QuadraticUnitarySubalgebraSplitR7.mem_points_iff (Fin n) F K hquad L e A
    (rationalAlgebra F L d n lam hn hLang K e z hgraph)
    (SourceUnitaryRationalAdjointR7.source_algebra_adjoint F L d n lam hn hLang K hquad e z hgraph) g
  have h1 := SourceUnitaryAlgebraBaseChangeR7.unit_points_eq F L d n lam hn hLang K hquad e hDescent A
    (ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam z.val hgraph)
    (SourceUnitaryFrobeniusCentralizerR6.weight_fibers F L d n lam z.val hgraph)
  exact h0.trans ((show QuadraticSplitUnitaryCoordinatesR7.equiv (Fin n) F K hquad L e A g∈
      MatrixSubalgebraUnitFunctorR7.points K A (Fin n)
        (rationalAlgebra F L d n lam hn hLang K e z hgraph) ↔
      QuadraticSplitUnitaryCoordinatesR7.equiv (Fin n) F K hquad L e A g∈
        MatrixSubalgebraUnitFunctorR7.points L A (Fin n)
          (SourceUnitaryTensorAlgebraR7.sourceAlgebra F L d n lam hn hLang z hgraph) from by
      unfold rationalAlgebra
      rw [h1]
      rfl).trans
        (SourceUnitaryTensorAlgebraR7.mem_unit_points F L d n lam hn hLang K hquad e z hgraph A g).symm)

include hDescent in
theorem points_eq : lowerPoints F L d n lam hn hLang K hquad e z hgraph A=
    subgroup F L d n lam hn hLang K hquad e z hgraph A := by
  ext g
  exact mem_lowerPoints_iff F L d n lam hn hLang K hquad e z hgraph A hDescent g

include hDescent in
theorem special_points_eq : specialLowerPoints F L d n lam hn hLang K hquad e z hgraph A=
    specialSubgroup F L d n lam hn hLang K hquad e z hgraph A := by
  unfold specialLowerPoints specialSubgroup
  rw [points_eq F L d n lam hn hLang K hquad e z hgraph A hDescent]

def comparison : lowerPoints F L d n lam hn hLang K hquad e z hgraph A ≃*
    subgroup F L d n lam hn hLang K hquad e z hgraph A :=
  MulEquiv.subgroupCongr (points_eq F L d n lam hn hLang K hquad e z hgraph A hDescent)

def specialComparison : specialLowerPoints F L d n lam hn hLang K hquad e z hgraph A ≃*
    specialSubgroup F L d n lam hn hLang K hquad e z hgraph A :=
  MulEquiv.subgroupCongr (special_points_eq F L d n lam hn hLang K hquad e z hgraph A hDescent)

theorem comparison_val (g : lowerPoints F L d n lam hn hLang K hquad e z hgraph A) :
    (comparison F L d n lam hn hLang K hquad e z hgraph A hDescent g).val=g.val := rfl

theorem specialComparison_val (g : specialLowerPoints F L d n lam hn hLang K hquad e z hgraph A) :
    (specialComparison F L d n lam hn hLang K hquad e z hgraph A hDescent g).val=g.val := rfl

theorem inclusion_square (g : specialLowerPoints F L d n lam hn hLang K hquad e z hgraph A) :
    (comparison F L d n lam hn hLang K hquad e z hgraph A hDescent ⟨g.val.val,g.property⟩).val=
      (specialComparison F L d n lam hn hLang K hquad e z hgraph A hDescent g).val.val := rfl

variable (B : Type) [CommRing B] [Algebra L B] [Algebra F B] [IsScalarTower F L B]
  (f : A→ₐ[L]B)

theorem comparison_natural (g : lowerPoints F L d n lam hn hLang K hquad e z hgraph A) :
    comparison F L d n lam hn hLang K hquad e z hgraph B hDescent
      (QuadraticUnitarySubalgebraPointsR7.map (Fin n) F K hquad
        (rationalAlgebra F L d n lam hn hLang K e z hgraph) A B (f.restrictScalars F) g)=
      SourceUnitaryTensorNaturalityR7.subgroupMap F L d n lam hn hLang K hquad e z hgraph A B f
        (comparison F L d n lam hn hLang K hquad e z hgraph A hDescent g) := by
  apply Subtype.ext
  rfl

end Feit.SourceUnitaryLowerTensorComparisonR7
