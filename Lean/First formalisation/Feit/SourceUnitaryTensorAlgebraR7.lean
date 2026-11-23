import Feit.SourceUnitaryTensorNaturalityR7
import Feit.ConjugateWeightBaseChangeR7

/-! The same-h quadratic tensor subgroup is exactly the actual unit points
of the original conjugated equality-weight matrix algebra after base change.
The comparison retains the literal matrix inclusion and is natural on all
commutative test algebras. This does not assert descent to an F-subalgebra. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUnitaryTensorAlgebraR7
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteUnitaryEigenKernelProfilesR3 ScalarLabelProjectiveCentralizerR6
open ScalarLabelWeightedSupportR6 SourceUnitaryFixedReindexR6
open SourceUnitaryTensorGraphR7 SourceUnitaryTensorSubgroupsR7

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L)
  (K : Type) [Field K] [Algebra F K] (hquad : Module.finrank F K=2) (e : K→ₐ[F]L)
  (z : fixedTorus (inverseFrobenius F L) 1)
  (hgraph : ∀x,weight L (inverseFrobenius F L) d n lam (z.val*x⁻¹)=weight L (inverseFrobenius F L) d n lam x)
  (A : Type) [CommRing A] [Algebra L A] [Algebra F A] [IsScalarTower F L A]

local notation "J" => Index L (inverseFrobenius F L) d n lam

def reindexedWeights (i : Fin n) : ℤ :=
  ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam z.val hgraph
    ((indexEquiv F L d n lam).symm i)

def sourceAlgebra : Subalgebra L (Matrix (Fin n) (Fin n) L) :=
  ConjugateWeightMatrixAlgebraR7.conjugateAlgebra L (Fin n)
    (reindexedWeights F L d n lam z hgraph)
      (SourceUnitaryLangDescentR6.solution F L d n lam hn hLang)

theorem reindex_mem (g : GeneralLinearGroup (Fin n) A) :
    (reindexA F L d n lam A).symm g∈GeneralLinearWeightCentralizerR6.centralizer J
      (ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam z.val hgraph) A ↔
    g∈GeneralLinearWeightCentralizerR6.centralizer (Fin n) (reindexedWeights F L d n lam z hgraph) A := by
  rw [GeneralLinearWeightCentralizerR6.mem_centralizer,GeneralLinearWeightCentralizerR6.mem_centralizer]
  constructor
  · intro hg i j hij
    have hh := hg ((indexEquiv F L d n lam).symm i) ((indexEquiv F L d n lam).symm j) hij
    change g ((indexEquiv F L d n lam) ((indexEquiv F L d n lam).symm i))
      ((indexEquiv F L d n lam) ((indexEquiv F L d n lam).symm j))=0 at hh
    simpa only [Equiv.apply_symm_apply] using hh
  · intro hg i j hij
    change g ((indexEquiv F L d n lam) i) ((indexEquiv F L d n lam) j)=0
    apply hg
    simpa only [reindexedWeights,Equiv.symm_apply_apply] using hij

theorem mem_unit_points (g : QuadraticSplitUnitaryCoordinatesR7.unitary (Fin n) F K hquad A) :
    g∈subgroup F L d n lam hn hLang K hquad e z hgraph A ↔
      QuadraticSplitUnitaryCoordinatesR7.equiv (Fin n) F K hquad L e A g∈
        MatrixSubalgebraUnitFunctorR7.points L A (Fin n)
          (sourceAlgebra F L d n lam hn hLang z hgraph) := by
  change coordinates F L d n lam hn hLang K hquad e A g∈
    GeneralLinearWeightCentralizerR6.centralizer J
      (ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam z.val hgraph) A ↔ _
  rw [coordinates_apply]
  exact (reindex_mem F L d n lam z hgraph A _).trans
    (ConjugateWeightBaseChangeR7.unit_points_iff (Fin n)
      (reindexedWeights F L d n lam z hgraph) A L
        (SourceUnitaryLangDescentR6.solution F L d n lam hn hLang) _).symm

def unitPointsEquiv : subgroup F L d n lam hn hLang K hquad e z hgraph A ≃*
    MatrixSubalgebraUnitFunctorR7.points L A (Fin n)
      (sourceAlgebra F L d n lam hn hLang z hgraph) where
  toFun g := ⟨QuadraticSplitUnitaryCoordinatesR7.equiv (Fin n) F K hquad L e A g.val,
    (mem_unit_points F L d n lam hn hLang K hquad e z hgraph A g.val).mp g.property⟩
  invFun g := ⟨(QuadraticSplitUnitaryCoordinatesR7.equiv (Fin n) F K hquad L e A).symm g.val,
    (mem_unit_points F L d n lam hn hLang K hquad e z hgraph A _).mpr (by
      rw [MulEquiv.apply_symm_apply]; exact g.property)⟩
  left_inv g := Subtype.ext ((QuadraticSplitUnitaryCoordinatesR7.equiv (Fin n) F K hquad L e A).symm_apply_apply g.val)
  right_inv g := Subtype.ext ((QuadraticSplitUnitaryCoordinatesR7.equiv (Fin n) F K hquad L e A).apply_symm_apply g.val)
  map_mul' g k := Subtype.ext (map_mul _ g.val k.val)

theorem unitPointsEquiv_val (g : subgroup F L d n lam hn hLang K hquad e z hgraph A) :
    (unitPointsEquiv F L d n lam hn hLang K hquad e z hgraph A g).val=
      QuadraticSplitUnitaryCoordinatesR7.equiv (Fin n) F K hquad L e A g.val := rfl

theorem special_mem_unit_points (g : QuadraticSplitUnitaryCoordinatesR7.special (Fin n) F K hquad A) :
    g∈specialSubgroup F L d n lam hn hLang K hquad e z hgraph A ↔
      (QuadraticSplitUnitaryCoordinatesR7.specialEquiv (Fin n) F K hquad L e A g).toGL∈
        MatrixSubalgebraUnitFunctorR7.points L A (Fin n)
          (sourceAlgebra F L d n lam hn hLang z hgraph) := by
  rw [QuadraticSplitUnitaryCoordinatesR7.specialEquiv_toGL]
  exact mem_unit_points F L d n lam hn hLang K hquad e z hgraph A g.val

variable (B : Type) [CommRing B] [Algebra L B] [Algebra F B] [IsScalarTower F L B]
  (f : A →ₐ[L] B)

theorem unitPointsEquiv_natural (g : subgroup F L d n lam hn hLang K hquad e z hgraph A) :
    unitPointsEquiv F L d n lam hn hLang K hquad e z hgraph B
      (SourceUnitaryTensorNaturalityR7.subgroupMap F L d n lam hn hLang K hquad e z hgraph A B f g)=
        MatrixSubalgebraUnitFunctorR7.pointsMap L A (Fin n)
          (sourceAlgebra F L d n lam hn hLang z hgraph) B f
            (unitPointsEquiv F L d n lam hn hLang K hquad e z hgraph A g) := by
  apply Subtype.ext
  exact QuadraticSplitUnitaryCoordinatesR7.equiv_natural (Fin n) F K hquad L e A B f g.val

end Feit.SourceUnitaryTensorAlgebraR7
