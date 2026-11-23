import Feit.SourceUnitaryOrbitSimultaneousDualR7
import Feit.ClassicalBlockPairedConjugacyR7

/-! Every optional graph-field correction preserving the original scalar
multiplicities has actual inverse-dual rational conjugacy for one fixed
ALL-ORBIT source parameter. No separately invariant graph, replacement
weight family, arbitrary reversal or conjugacy premise is used. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUnitaryOrbitPairedConjugacyR7
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open ClassicalBlockRationalDLInterfaceR7
open SourceUnitaryOrbitSimultaneousDualR7

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n) (hn : 0<n)
local notation "W" => ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam
local notation "hW" => SourceUnitaryCentralizerLangR7.orbit_fibers F L d n lam
local notation "D" => SourceUnitaryConcreteDualR7.datum F L d n lam hn W hW
local notation "s" => lowerParameter F L p d n lam hn
local notation "s₀" => ProjGenLinGroup.mk (SourceUnitaryInverseDualParameterR7.primalMatrix F L d n lam)
local notation "r" => reversal F L p d n lam

theorem action_conjugate (b : Bool) (k : ℕ) (c : fixedTorus (inverseFrobenius F L) 1)
    (hc : ∀x,weight L (inverseFrobenius F L) d n lam
      (c.val*ScalarLabelOptionalFieldR7.unitAction L b (iterateFrobeniusEquiv L p k) x)=
        weight L (inverseFrobenius F L) d n lam x) :
    ∃x : rationalDual F L D true,x*s*x⁻¹=
      ((SourceUnitaryOrbitPairedActionR7.pairedAction F L p d n lam hn b k c hc).dualAction true).symm s := by
  exact ClassicalBlockPairedConjugacyR7.inverse_dual_conjugate F L D p
    (SourceUnitaryOrbitPairedActionR7.permutation F L p d n lam b k c hc) r
    (SourceUnitaryOrbitPairedActionR7.permutation_fibers F L p d n lam hn b k c hc)
    (SourceUnitaryOrbitPairedActionR7.permutation_commute F L p d n lam hn b k c hc)
    (reversal_conjugates F L p d n lam)
    (action_error_weight F L p d n lam b k c hc)
    b (iterateFrobeniusEquiv L p k) k (by intro x; rfl) s₀ s
    (lowerParameter_projective F L p d n lam hn)
    (SourceUnitaryOrbitPairedActionR7.projective_fixed F L p d n lam b k c hc)

end Feit.SourceUnitaryOrbitPairedConjugacyR7
