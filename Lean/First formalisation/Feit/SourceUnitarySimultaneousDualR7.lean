import Feit.ScalarLabelSimultaneousIndexReflectionR7
import Feit.ScalarLabelPrimeUnitActionsR7
import Feit.PairedPermutationReindexR7
import Feit.SourceUnitaryFlexibleDualR7
import Feit.SourceUnitaryPairedGraphActionR7
import Feit.SourceUnitaryPairedFieldActionR7

/-! A single actual reflection for the original Unitary source reverses
Frobenius and all induced prime-field/graph block actions simultaneously.
The exact source parameter and every internal cycle return map are retained.
The generator discrepancy is derived pointwise, not supplied. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUnitarySimultaneousDualR7
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open ScalarLabelAllGraphWeightsR6 ScalarLabelAffineOrbitActionR6
open ScalarLabelPrimeUnitActionsR7 ScalarLabelReflectionGroupR7
open ScalarLabelSimultaneousIndexReflectionR7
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
  (z : fixedTorus (inverseFrobenius F L) 1)
  (hgraph : ∀x,weight L (inverseFrobenius F L) d n lam (z.val*x⁻¹)=weight L (inverseFrobenius F L) d n lam x)
local notation "S" => Index L (inverseFrobenius F L) d n lam
local notation "W" => sourceWeights L (inverseFrobenius F L) d n lam z.val hgraph
local notation "E" => frobeniusIndex F L d n lam
local notation "hW" => SourceUnitaryCentralizerLangR7.graph_fibers F L d n lam z.val hgraph
local notation "a" => indexEquiv F L d n lam
local notation "r₀" => indexReflection L (primeAction L p) (inverseFrobenius F L) d n lam z.val hgraph E hW

def reversal : Equiv.Perm (Fin n) := transfer a r₀

theorem reversal_conjugates : reversal F L p d n lam z hgraph *
    SourceStandardFrobeniusIndexR7.Unitary.standardIndex F L d n lam *
      (reversal F L p d n lam z hgraph)⁻¹=
        (SourceStandardFrobeniusIndexR7.Unitary.standardIndex F L d n lam)⁻¹ :=
  transfer_conjugates a r₀ E
    (index_conjugates L (primeAction L p) (inverseFrobenius F L) d n lam z.val hgraph E hW)

theorem reversal_fibers (i j : Fin n) :
    weights F L d n lam W (reversal F L p d n lam z hgraph i)=
      weights F L d n lam W (reversal F L p d n lam z hgraph j) ↔
        weights F L d n lam W i=weights F L d n lam W j :=
  transfer_fibers a r₀ W
    (index_fibers L (primeAction L p) (inverseFrobenius F L) d n lam z.val hgraph E hW) i j

theorem graph_error_weight (i : Fin n) :
    weights F L d n lam W
      (errorPermutation (Fin n) (SourceUnitaryPairedGraphActionR7.permutation F L d n lam z hgraph)
        (reversal F L p d n lam z hgraph) i)=weights F L d n lam W i := by
  apply transfer_error_weight a W
    (ScalarLabelGraphPermutationR6.permutation L (inverseFrobenius F L) d n lam z.val hgraph) r₀
  intro j
  have hce : Commute (indexAction L (inverseFrobenius F L) d n lam (MulEquiv.inv Lˣ) z.val hgraph) E := by
    rw [graph_index_eq]
    apply Equiv.ext
    intro t
    exact (SourceUnitaryFrobeniusGraphR6.index_commute F L d n lam z hgraph t).symm
  have h := affine_error_weight L (primeAction L p) (inverseFrobenius F L) d n lam z.val hgraph E hW
    (MulEquiv.inv Lˣ) (inversion_mem L (primeAction L p)) z.val hgraph hce j
  simpa only [graph_index_eq,errorPermutation] using h

theorem field_error_weight (k : ℕ) (c : fixedTorus (inverseFrobenius F L) 1)
    (hfield : ∀x,weight L (inverseFrobenius F L) d n lam
      (c.val*ScalarLabelFieldCentralizerR6.unitAction L (iterateFrobeniusEquiv L p k) x)=
        weight L (inverseFrobenius F L) d n lam x) (i : Fin n) :
    weights F L d n lam W
      (errorPermutation (Fin n) (SourceUnitaryPairedFieldActionR7.permutation F L d n lam p k c hfield)
        (reversal F L p d n lam z hgraph) i)=weights F L d n lam W i := by
  apply transfer_error_weight a W
    (ScalarLabelFieldCentralizerR6.fieldIndex L (inverseFrobenius F L) d n lam (iterateFrobeniusEquiv L p k) c.val hfield) r₀
  intro j
  have ha : ScalarLabelFieldCentralizerR6.unitAction L (iterateFrobeniusEquiv L p k)∈
      linearParts L (primeAction L p) := by
    change Units.mapEquiv (iterateFrobeniusEquiv L p k).toMulEquiv∈linearParts L (primeAction L p)
    rw [←primeAction_power L p k]
    exact power_mem L (primeAction L p) k
  have hce : Commute (ScalarLabelFieldCentralizerR6.fieldIndex L (inverseFrobenius F L) d n lam
      (iterateFrobeniusEquiv L p k) c.val hfield) E := by
    apply Equiv.ext
    intro t
    exact (SourceUnitaryFrobeniusFieldR6.index_commute F L d n lam (iterateFrobeniusEquiv L p k) c hfield t).symm
  exact affine_error_weight L (primeAction L p) (inverseFrobenius F L) d n lam z.val hgraph E hW
    (ScalarLabelFieldCentralizerR6.unitAction L (iterateFrobeniusEquiv L p k)) ha c.val hfield hce j

variable (hn : 0<n)
local notation "D" => SourceUnitaryConcreteDualR7.datum F L d n lam hn W hW

def lowerParameter : rationalDual F L D true :=
  SourceUnitaryFlexibleDualR7.lowerParameter F L d n lam hn W hW
    (reversal F L p d n lam z hgraph) (reversal_conjugates F L p d n lam z hgraph)
    (reversal_fibers F L p d n lam z hgraph)
    (fullCentralizer_le L (inverseFrobenius F L) d n lam z.val hgraph)

theorem lowerParameter_projective : (lowerParameter F L p d n lam z hgraph hn).val=
    BlockReversalProjectiveTransportR7.projective (Fin n) L (reversal F L p d n lam z hgraph)
      (ProjGenLinGroup.mk (SourceUnitaryInverseDualParameterR7.primalMatrix F L d n lam)) :=
  (BlockReversalProjectiveTransportR7.projective_mk (Fin n) L
    (reversal F L p d n lam z hgraph) (SourceUnitaryInverseDualParameterR7.primalMatrix F L d n lam)).symm

theorem lower_semisimple : semisimple F L D (lowerParameter F L p d n lam z hgraph hn).val :=
  SourceUnitaryFlexibleDualR7.lower_semisimple F L d n lam hn W hW
    (reversal F L p d n lam z hgraph) (reversal_conjugates F L p d n lam z hgraph)
    (reversal_fibers F L p d n lam z hgraph)
    (fullCentralizer_le L (inverseFrobenius F L) d n lam z.val hgraph)

theorem lower_full_algebraic : fullAlgebraicCentralizerContained F L D
    (lowerParameter F L p d n lam z hgraph hn) :=
  SourceUnitaryFlexibleDualR7.lower_full_algebraic F L d n lam hn W hW
    (reversal F L p d n lam z hgraph) (reversal_conjugates F L p d n lam z hgraph)
    (reversal_fibers F L p d n lam z hgraph)
    (fullCentralizer_le L (inverseFrobenius F L) d n lam z.val hgraph)

theorem lower_full_rational : fullCentralizerContained F L D
    (lowerParameter F L p d n lam z hgraph hn) :=
  SourceUnitaryFlexibleDualR7.lower_full_rational F L d n lam hn W hW
    (reversal F L p d n lam z hgraph) (reversal_conjugates F L p d n lam z hgraph)
    (reversal_fibers F L p d n lam z hgraph)
    (fullCentralizer_le L (inverseFrobenius F L) d n lam z.val hgraph)

end Feit.SourceUnitarySimultaneousDualR7
