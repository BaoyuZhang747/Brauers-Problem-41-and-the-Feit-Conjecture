import Feit.MarkedLinearOriginalRankR6
import Feit.MarkedLinearHCOriginalFourierR6
import Feit.CommonBoundedSourceCanonicalR6

/-! The literal marked GL numerator has a finite expansion into the original
canonical numerators. Every summand is indexed by a genuine weighted Schur
index and its actual source scalar label. The original rank, torus, psi and
usual transpose convention are preserved. No coefficient comparison or
character expansion is an assumption. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.MarkedLinearFourierExpansionR6
open BoundedPermutationOrbitsR3 FinitePointPartitionLabelsR6
open ActualSourceScalarLabelsR5 FiniteTorusDualLabelsR3 FiniteMatrixPrimaryOrbitsR3
open FiniteTorusCharacterFourierR3

variable (F L : Type) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p) (n : ℕ)

local notation "f" => MulEquiv.toEquiv (torusAutomorphism (scalarFrobenius F L) (commonLevel n))
local instance orbitFintype : Fintype (Orbits f) := Fintype.ofFinite _

abbrev Index := MultialphabetSchurBasisR6.Index (orbitDegree f) n n

def label (i : Index F L n) : LinearScalarLabels F L n :=
  ScalarOrbitSchurLabelsR6.ofIndex f n n i

theorem label_injective : Function.Injective (label F L n) :=
  ScalarOrbitSchurLabelsR6.ofIndex_injective f n n

theorem canonical_vector_val (i : Index F L n) :
    (CommonBoundedSourceCanonicalR6.vector F L p psi n (label F L n i)).val =
      ∏o : Orbits f, FiniteNewtonDeterminantR3.diagramExpression
        (MarkedLinearHCOriginalFourierR6.power F L p psi n o)
        (PartitionShapeEquivalenceR3.diagram (i.2 o)) := by
  rw [CommonBoundedSourceCanonicalR6.vector_val]
  unfold CommonBoundedSourceFourierR6.product
  apply Finset.prod_congr rfl
  intro o _
  rw [show extend f (label F L n i) o =
      (PartitionShapeEquivalenceR3.diagram (i.2 o)).transpose from
    ScalarOrbitSchurLabelsR6.extend_ofIndex f n n i o]
  rw [YoungDiagram.transpose_transpose]
  rfl

variable (Lambda mu : YoungDiagram) (lam : LinearScalarLabels F L n)
  (hdom : YoungDiagramRemovableDominoR6.RemovableDomino Lambda mu)
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (ht : HallLittlewoodSchurTriangularityR3.SchurTriangularityInput h)

def coefficient (i : Index F L n) : ℚ :=
  (MultialphabetSchurBasisR6.basis h hb ht ℚ (orbitDegree f) n n (orbitDegree_pos f)).repr
    (MarkedLinearOriginalRankR6.vector f (points f lam) (points_invariant f lam)
      Lambda mu hdom n n (MarkedLinearOriginalRankR6.rank_points f n lam)) i

def target : Index F L n :=
  MarkedLinearOriginalRankR6.target f (points f lam) (points_invariant f lam)
    n n (MarkedLinearOriginalRankR6.rank_points f n lam) le_rfl

theorem target_label : label F L n (target F L n lam) = lam := by
  apply Subtype.ext
  funext o
  have he := MarkedLinearOriginalRankR6.target_label f (points f lam)
    (points_invariant f lam) n n (MarkedLinearOriginalRankR6.rank_points f n lam) le_rfl o
  refine he.trans ?_
  have hh : ∀q : Orbits f, descend f (points f lam) (points_invariant f lam) q=extend f lam q := by
    intro q
    induction q using Quotient.inductionOn with
    | h x => rfl
  exact (hh o.val).trans (extend_apply f lam o)

theorem target_coefficient (hpieri : FiniteSchurBranchingInputR6.OneBoxPieriInput) :
    coefficient F L n Lambda mu lam hdom h hb ht (target F L n lam)=1 :=
  MarkedLinearOriginalRankR6.coefficient f (points f lam) (points_invariant f lam)
    Lambda mu hdom n n (MarkedLinearOriginalRankR6.rank_points f n lam) le_rfl h hb ht hpieri

variable (homega : FiniteSchurOmegaInputR6.PowerSumOmegaInput h hb ht)
  (hdual : FiniteDualJacobiTrudiInputR6.DualJacobiTrudiInput)

include homega hdual in
theorem polynomial_expansion :
    (MarkedLinearHCCanonicalValueR6.markedVector F L p psi n Lambda mu lam hdom).val =
      ∑i : Index F L n, coefficient F L n Lambda mu lam hdom h hb ht i •
        (CommonBoundedSourceCanonicalR6.vector F L p psi n (label F L n i)).val := by
  rw [MarkedLinearHCOriginalFourierR6.markedVector_val]
  have he := MarkedLinearOriginalRankR6.expansion f (points f lam)
    (points_invariant f lam) Lambda mu hdom n n
    (MarkedLinearOriginalRankR6.rank_points f n lam) le_rfl h hb ht
    (MarkedLinearHCOriginalFourierR6.power F L p psi n) homega hdual
  change MarkedLinearNewtonExpansionR6.newtonProduct f (points f lam)
    (points_invariant f lam) Lambda mu (MarkedLinearHCOriginalFourierR6.power F L p psi n) = _
  rw [he]
  apply Finset.sum_congr rfl
  intro i _
  rw [canonical_vector_val]
  rfl

include homega hdual in
theorem vector_expansion :
    MarkedLinearHCCanonicalValueR6.markedVector F L p psi n Lambda mu lam hdom =
      ∑i : Index F L n, (coefficient F L n Lambda mu lam hdom h hb ht i : ℂ) •
        CommonBoundedSourceCanonicalR6.vector F L p psi n (label F L n i) := by
  apply Subtype.ext
  rw [polynomial_expansion F L p psi n Lambda mu lam hdom h hb ht homega hdual]
  simp only [Submodule.coe_sum,Submodule.coe_smul]
  apply Finset.sum_congr rfl
  intro i _
  exact (algebraMap_smul ℂ (coefficient F L n Lambda mu lam hdom h hb ht i)
    (CommonBoundedSourceCanonicalR6.vector F L p psi n (label F L n i)).val).symm

end Feit.MarkedLinearFourierExpansionR6
