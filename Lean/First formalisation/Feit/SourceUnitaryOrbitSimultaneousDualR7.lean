import Feit.ScalarLabelOrbitIndexReflectionR7
import Feit.ScalarLabelPrimeUnitActionsR7
import Feit.PairedPermutationReindexR7
import Feit.SourceUnitaryFlexibleDualR7
import Feit.SourceUnitaryOrbitPairedActionR7

/-! A single actual reflection for the original Unitary source reverses
Frobenius and all admitted optional graph-field block actions simultaneously.
The literal ALL-ORBIT weights are retained without a graph datum.
The exact source parameter and every internal cycle return map are retained.
The generator discrepancy is derived pointwise, not supplied. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUnitaryOrbitSimultaneousDualR7
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open ScalarLabelOrbitWeightsR6 ScalarLabelAffineOrbitActionR6
open ScalarLabelPrimeUnitActionsR7 ScalarLabelReflectionGroupR7
open ScalarLabelOrbitIndexReflectionR7
open SourceUnitaryFixedReindexR6 SourceUnitaryFrobeniusCentralizerR6
open SourceUnitaryInverseDualParameterR7 SourceStandardFrobeniusIndexR7
open BlockReversalPairedProjectiveR7 PairedPermutationReindexR7
open ClassicalBlockRationalDLInterfaceR7

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n)
local notation "S" => Index L (inverseFrobenius F L) d n lam
local notation "W" => sourceWeights L (inverseFrobenius F L) d n lam
local notation "E" => frobeniusIndex F L d n lam
local notation "hW" => SourceUnitaryCentralizerLangR7.orbit_fibers F L d n lam
local notation "a" => indexEquiv F L d n lam
local notation "r₀" => indexReflection L (primeAction L p) (inverseFrobenius F L) d n lam E hW

def reversal : Equiv.Perm (Fin n) := transfer a r₀

theorem reversal_conjugates : reversal F L p d n lam *
    SourceStandardFrobeniusIndexR7.Unitary.standardIndex F L d n lam *
      (reversal F L p d n lam)⁻¹=
        (SourceStandardFrobeniusIndexR7.Unitary.standardIndex F L d n lam)⁻¹ :=
  transfer_conjugates a r₀ E
    (index_conjugates L (primeAction L p) (inverseFrobenius F L) d n lam E hW)

theorem reversal_fibers (i j : Fin n) :
    weights F L d n lam W (reversal F L p d n lam i)=
      weights F L d n lam W (reversal F L p d n lam j) ↔
        weights F L d n lam W i=weights F L d n lam W j :=
  transfer_fibers a r₀ W
    (index_fibers L (primeAction L p) (inverseFrobenius F L) d n lam E hW) i j

theorem action_error_weight (b : Bool) (k : ℕ)
    (c : fixedTorus (inverseFrobenius F L) 1)
    (hc : ∀x,weight L (inverseFrobenius F L) d n lam
      (c.val*ScalarLabelOptionalFieldR7.unitAction L b (iterateFrobeniusEquiv L p k) x)=
        weight L (inverseFrobenius F L) d n lam x) (i : Fin n) :
    weights F L d n lam W
      (errorPermutation (Fin n) (SourceUnitaryOrbitPairedActionR7.permutation F L p d n lam b k c hc)
        (reversal F L p d n lam) i)=weights F L d n lam W i := by
  apply transfer_error_weight a W
    (ScalarLabelOptionalFieldR7.index L (inverseFrobenius F L) d n lam b (iterateFrobeniusEquiv L p k) c.val hc) r₀
  intro j
  exact affine_error_weight L (primeAction L p) (inverseFrobenius F L) d n lam E hW
    (ScalarLabelOptionalFieldR7.unitAction L b (iterateFrobeniusEquiv L p k))
    (ScalarLabelOptionalFieldR7.prime_mem L p b k) c.val hc
    (SourceUnitaryOrbitPairedActionR7.index_commute F L p d n lam b k c hc) j

variable (hn : 0<n)
local notation "D" => SourceUnitaryConcreteDualR7.datum F L d n lam hn W hW

def lowerParameter : rationalDual F L D true :=
  SourceUnitaryFlexibleDualR7.lowerParameter F L d n lam hn W hW
    (reversal F L p d n lam) (reversal_conjugates F L p d n lam)
    (reversal_fibers F L p d n lam)
    (fullCentralizer_le L (inverseFrobenius F L) d n lam)

theorem lowerParameter_projective : (lowerParameter F L p d n lam hn).val=
    BlockReversalProjectiveTransportR7.projective (Fin n) L (reversal F L p d n lam)
      (ProjGenLinGroup.mk (SourceUnitaryInverseDualParameterR7.primalMatrix F L d n lam)) :=
  (BlockReversalProjectiveTransportR7.projective_mk (Fin n) L
    (reversal F L p d n lam) (SourceUnitaryInverseDualParameterR7.primalMatrix F L d n lam)).symm

theorem lower_semisimple : semisimple F L D (lowerParameter F L p d n lam hn).val :=
  SourceUnitaryFlexibleDualR7.lower_semisimple F L d n lam hn W hW
    (reversal F L p d n lam) (reversal_conjugates F L p d n lam)
    (reversal_fibers F L p d n lam)
    (fullCentralizer_le L (inverseFrobenius F L) d n lam)

theorem lower_full_algebraic : fullAlgebraicCentralizerContained F L D
    (lowerParameter F L p d n lam hn) :=
  SourceUnitaryFlexibleDualR7.lower_full_algebraic F L d n lam hn W hW
    (reversal F L p d n lam) (reversal_conjugates F L p d n lam)
    (reversal_fibers F L p d n lam)
    (fullCentralizer_le L (inverseFrobenius F L) d n lam)

theorem lower_full_rational : fullCentralizerContained F L D
    (lowerParameter F L p d n lam hn) :=
  SourceUnitaryFlexibleDualR7.lower_full_rational F L d n lam hn W hW
    (reversal F L p d n lam) (reversal_conjugates F L p d n lam)
    (reversal_fibers F L p d n lam)
    (fullCentralizer_le L (inverseFrobenius F L) d n lam)

end Feit.SourceUnitaryOrbitSimultaneousDualR7
