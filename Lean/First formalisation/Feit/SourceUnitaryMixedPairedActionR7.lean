import Feit.SourceUnitaryOrbitPairedActionR7
import Feit.SourceUnitarySimultaneousDualR7
import Feit.ClassicalBlockPairedConjugacyR7

/-! Literal optional graph-field words on the original ALL-PAIR datum.
The actual affine multiplicity identity of the WHOLE word derives rational
dual conjugacy for the SAME previously constructed simultaneous parameter.
No separate fixedness of the graph and field factors is assumed. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUnitaryMixedPairedActionR7
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open ScalarLabelAffineOrbitActionR6 ScalarLabelPrimeUnitActionsR7
open SourceUnitaryFixedReindexR6 SourceUnitaryFrobeniusCentralizerR6
open SourceUnitarySimultaneousDualR7 SourceUnitaryInverseDualParameterR7
open SourceStandardFrobeniusIndexR7 PairedPermutationReindexR7
open BlockReversalPairedProjectiveR7
open ClassicalBlockRationalDLInterfaceR7 ClassicalBlockDLEquivarianceInterfaceR7

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n) (hn : 0<n)
  (z : fixedTorus (inverseFrobenius F L) 1)
  (hgraph : ∀x,weight L (inverseFrobenius F L) d n lam (z.val*x⁻¹)=weight L (inverseFrobenius F L) d n lam x)
  (b : Bool) (k : ℕ) (c : fixedTorus (inverseFrobenius F L) 1)
  (hc : ∀x,weight L (inverseFrobenius F L) d n lam
    (c.val*ScalarLabelOptionalFieldR7.unitAction L b (iterateFrobeniusEquiv L p k) x)=
      weight L (inverseFrobenius F L) d n lam x)
local notation "W" => ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam z.val hgraph
local notation "hW" => SourceUnitaryCentralizerLangR7.graph_fibers F L d n lam z.val hgraph
local notation "D" => SourceUnitaryConcreteDualR7.datum F L d n lam hn W hW
local notation "a" => indexEquiv F L d n lam
local notation "E" => frobeniusIndex F L d n lam
local notation "U" => ScalarLabelOptionalFieldR7.unitAction L b (iterateFrobeniusEquiv L p k)
local notation "V" => ScalarLabelOptionalFieldR7.index L (inverseFrobenius F L) d n lam b (iterateFrobeniusEquiv L p k) c.val hc
local notation "v" => SourceUnitaryOrbitPairedActionR7.permutation F L p d n lam b k c hc
local notation "r" => reversal F L p d n lam z hgraph
local notation "s" => lowerParameter F L p d n lam z hgraph hn

theorem permutation_commute : Commute v (D).permutation :=
  SourceUnitaryOrbitPairedActionR7.permutation_commute F L p d n lam hn b k c hc

theorem permutation_fibers (i j : Fin n) :
    (D).weight (v i)=(D).weight (v j) ↔(D).weight i=(D).weight j :=
  transfer_fibers a V W (weight_fibers L (inverseFrobenius F L) d n lam U c.val hc z.val hgraph) i j

def pairedAction : PairedBlockAction F L p D :=
  ClassicalBlockMonomialActionR7.pairedAction L F p D v
    (permutation_fibers F L p d n lam hn z hgraph b k c hc)
    (permutation_commute F L p d n lam hn z hgraph b k c hc)
    b (iterateFrobeniusEquiv L p k) k (by intro x; rfl)

theorem action_error_weight (i : Fin n) :
    weights F L d n lam W (errorPermutation (Fin n) v r i)=weights F L d n lam W i := by
  apply transfer_error_weight a W V
    (ScalarLabelSimultaneousIndexReflectionR7.indexReflection L (primeAction L p)
      (inverseFrobenius F L) d n lam z.val hgraph E hW)
  intro j
  exact ScalarLabelSimultaneousIndexReflectionR7.affine_error_weight L (primeAction L p)
    (inverseFrobenius F L) d n lam z.val hgraph E hW U
    (ScalarLabelOptionalFieldR7.prime_mem L p b k) c.val hc
    (SourceUnitaryOrbitPairedActionR7.index_commute F L p d n lam b k c hc) j

theorem action_conjugate : ∃x : rationalDual F L D true,x*s*x⁻¹=
    ((pairedAction F L p d n lam hn z hgraph b k c hc).dualAction true).symm s := by
  exact ClassicalBlockPairedConjugacyR7.inverse_dual_conjugate F L D p v r
    (permutation_fibers F L p d n lam hn z hgraph b k c hc)
    (permutation_commute F L p d n lam hn z hgraph b k c hc)
    (reversal_conjugates F L p d n lam z hgraph)
    (action_error_weight F L p d n lam z hgraph b k c hc)
    b (iterateFrobeniusEquiv L p k) k (by intro x; rfl)
    (ProjGenLinGroup.mk (SourceUnitaryInverseDualParameterR7.primalMatrix F L d n lam)) s
    (lowerParameter_projective F L p d n lam z hgraph hn)
    (SourceUnitaryOrbitPairedActionR7.projective_fixed F L p d n lam b k c hc)

end Feit.SourceUnitaryMixedPairedActionR7
