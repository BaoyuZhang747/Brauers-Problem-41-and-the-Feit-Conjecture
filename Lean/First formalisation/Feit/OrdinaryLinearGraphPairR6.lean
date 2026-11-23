import Feit.CenteredLinearEmbeddedPairR3

/-! The actual signed string reversal transports inverse transpose to the
same U1/eta pair for arbitrary centered string lengths. Its determinant is
unrestricted: the later selected-character inertia correction supplies the
SL factor. No length-one block, determinant correction, graph invariance of
eta, or pair-transport premise is assumed. The trace identity and genuine
Heisenberg uniqueness prove the character transport. -/

noncomputable section
namespace Feit.OrdinaryLinearGraphPairR6
open CenteredJordanSumR2 CenteredUnipotentHeisenbergR2
open CenteredLinearGraphFiltrationR3 WeightedUnipotentSubgroupsR2
open CenteredLinearEmbeddedPairR3

variable (K : Type) [Field K] {S : Type} [Fintype S] [DecidableEq S]
  (lengths : S → ℕ)

theorem mem_normal_iff (u : upper K lengths) :
    graphFiltrationEquiv K lengths 1 zero_lt_one u ∈ normal K lengths ↔
      u ∈ normal K lengths :=
  graphAutomorphism_mem_iff K lengths 2 (by decide) u.val

def normalAutomorphism : MulAut (normal K lengths) :=
  FiniteHeisenbergDomainTransportR2.restriction (normal K lengths)
    (graphFiltrationEquiv K lengths 1 zero_lt_one) (mem_normal_iff K lengths)

theorem trace_invariant
    (u : WeightedUnipotentTraceCharacterR2.second (K := K) (weights lengths)) :
    Matrix.trace (shiftOperator lengths K *
      ((graphFiltrationEquiv K lengths 2 (by decide) u).val.val - 1)) =
        Matrix.trace (shiftOperator lengths K * (u.val.val - 1)) := by
  exact WeightedGraphTraceTransportR3.trace_graphConjugation (weights lengths)
    (shiftOperator lengths K) (shiftOperator_mem_grade lengths K)
    (CenteredGraphConjugacyR3.graphUnit lengths)
    (CenteredGraphConjugacyR3.graph_conjugates_shift lengths) u.val u.property

variable (p : ℕ) [Fact p.Prime] [Finite K] [Algebra (ZMod p) K]

omit [Finite K] in
theorem normalTheta_invariant (v : normal K lengths) :
    theta K lengths p (normalAutomorphism K lengths v) = theta K lengths p v := by
  apply Units.ext
  rw [theta, WeightedUnipotentThetaInvarianceR2.normalTheta_apply,
    WeightedUnipotentThetaInvarianceR2.normalTheta_apply]
  congr 2
  exact trace_invariant K lengths
    (WeightedUnipotentThetaInvarianceR2.normalSecondEquiv (weights lengths) v)

theorem eta_invariant (u : upper K lengths) :
    eta K lengths p (graphFiltrationEquiv K lengths 1 zero_lt_one u) = eta K lengths p u :=
  (FiniteHeisenbergDomainTransportR2.domain_values_fixed_iff (normal K lengths)
    (graphFiltrationEquiv K lengths 1 zero_lt_one) (mem_normal_iff K lengths)
    (theta K lengths p) (CenteredUnipotentHeisenbergR2.theta_invariant K lengths p)
    (commutator_mem_normal K lengths) (theta_radical K lengths p)).mpr
      (normalTheta_invariant K lengths p) u

def correctedGraph : MulAut (Matrix.SpecialLinearGroup (Index lengths) K) :=
  LinearMatrixConjugationR3.specialLinear (CenteredGraphConjugacyR3.graphUnit lengths) *
    StandardLinearAutomorphismsR3.graph K (Index lengths)

theorem correctedGraph_inclusion (u : upper K lengths) :
    inclusion K lengths (graphFiltrationEquiv K lengths 1 zero_lt_one u) =
      correctedGraph K lengths (inclusion K lengths u) := by
  apply Matrix.SpecialLinearGroup.toGL_injective
  change _ = Matrix.SpecialLinearGroup.toGL
    (LinearMatrixConjugationR3.specialLinear (CenteredGraphConjugacyR3.graphUnit lengths)
      (StandardLinearAutomorphismsR3.graph K (Index lengths) (inclusion K lengths u)))
  rw [LinearMatrixConjugationR3.toGL_specialLinear, StandardLinearAutomorphismsR3.toGL_graph,
    toGL_inclusion, toGL_inclusion, graphFiltrationEquiv_val]
  exact graphAutomorphism_apply K lengths u.val

theorem correctedGraph_mem_pair : correctedGraph K lengths ∈ pair K lengths p := by
  apply EmbeddedPairAutomorphismsR3.mem_of_equiv (embeddedUpper K lengths)
    (embeddedEta K lengths p) (upperEquiv K lengths) (eta K lengths p)
    (embeddedEta_original K lengths p) (correctedGraph K lengths)
    (graphFiltrationEquiv K lengths 1 zero_lt_one)
  · exact correctedGraph_inclusion K lengths
  · exact eta_invariant K lengths p

end Feit.OrdinaryLinearGraphPairR6
