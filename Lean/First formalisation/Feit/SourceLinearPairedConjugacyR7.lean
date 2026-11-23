import Feit.SourceLinearSimultaneousDualR7
import Feit.ClassicalBlockPairedConjugacyR7
import Feit.SourcePairedProjectiveFixedR7

/-! Every actual original graph and prime-field correction has inverse-dual
rational conjugacy for ONE constructed original lower parameter. The
reflection, full containment, projective fixedness and rational discrepancy
are all proved. No conjugacy or simultaneous-inversion premise is supplied. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceLinearPairedConjugacyR7
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open ClassicalBlockRationalDLInterfaceR7
open SourceLinearSimultaneousDualR7

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n)
  (z : fixedTorus (scalarFrobenius F L) 1)
  (hgraph : ∀x,weight L (scalarFrobenius F L) d n lam (z.val*x⁻¹)=weight L (scalarFrobenius F L) d n lam x)
  (hn : 0<n)
local notation "W" => ScalarLabelAllGraphWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam z.val hgraph
local notation "hW" => SourceLinearCentralizerLangR7.graph_fibers F L d n lam z.val hgraph
local notation "D" => SourceLinearConcreteDualR7.datum F L d n lam hn W hW
local notation "s" => lowerParameter F L p d n lam z hgraph hn
local notation "s₀" => ProjGenLinGroup.mk (SourceLinearInverseDualParameterR7.primalMatrix F L d n lam)
local notation "r" => reversal F L p d n lam z hgraph

theorem graph_conjugate : ∃x : rationalDual F L D true,x*s*x⁻¹=
    ((SourceLinearPairedGraphActionR7.pairedAction F L d n lam hn z hgraph p).dualAction true).symm s := by
  exact ClassicalBlockPairedConjugacyR7.inverse_dual_conjugate F L D p
    (SourceLinearPairedGraphActionR7.permutation F L d n lam z hgraph) r
    (SourceLinearPairedGraphActionR7.permutation_fibers F L d n lam hn z hgraph)
    (SourceLinearPairedGraphActionR7.permutation_commute F L d n lam hn z hgraph)
    (reversal_conjugates F L p d n lam z hgraph)
    (graph_error_weight F L p d n lam z hgraph)
    true (RingEquiv.refl L) 0 (by intro x; simp) s₀ s
    (lowerParameter_projective F L p d n lam z hgraph hn)
    (SourcePairedProjectiveFixedR7.linear_graph_fixed F L d n lam z hgraph)

theorem field_conjugate (k : ℕ) (c : fixedTorus (scalarFrobenius F L) 1)
    (hfield : ∀x,weight L (scalarFrobenius F L) d n lam
      (c.val*ScalarLabelFieldCentralizerR6.unitAction L (iterateFrobeniusEquiv L p k) x)=
        weight L (scalarFrobenius F L) d n lam x) :
    ∃x : rationalDual F L D true,x*s*x⁻¹=
      ((SourceLinearPairedFieldActionR7.pairedAction F L d n lam hn z.val hgraph p k c hfield).dualAction true).symm s := by
  exact ClassicalBlockPairedConjugacyR7.inverse_dual_conjugate F L D p
    (SourceLinearPairedFieldActionR7.permutation F L d n lam p k c hfield) r
    (SourceLinearPairedFieldActionR7.permutation_fibers F L d n lam hn z.val hgraph p k c hfield)
    (SourceLinearPairedFieldActionR7.permutation_commute F L d n lam hn z.val hgraph p k c hfield)
    (reversal_conjugates F L p d n lam z hgraph)
    (field_error_weight F L p d n lam z hgraph k c hfield)
    false (iterateFrobeniusEquiv L p k) k (by intro x; rfl) s₀ s
    (lowerParameter_projective F L p d n lam z hgraph hn)
    (SourcePairedProjectiveFixedR7.linear_field_fixed F L d n lam p k c hfield)

end Feit.SourceLinearPairedConjugacyR7
