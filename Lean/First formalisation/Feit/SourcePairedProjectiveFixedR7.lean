import Feit.SourceLinearPairedGraphActionR7
import Feit.SourceLinearPairedFieldActionR7
import Feit.SourceUnitaryPairedGraphActionR7
import Feit.SourceUnitaryPairedFieldActionR7

/-! Every actual original graph and field correction fixes the SAME original
projective parameter in standard index coordinates. The original scalar
factor is killed only by the actual scalar quotient; no fixedness premise
or replacement parameter is supplied. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourcePairedProjectiveFixedR7
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteUnitaryEigenKernelProfilesR3 ScalarLabelWeightedSupportR6
open FiniteMatrixPrimaryOrbitsR3 ScalarLabelProjectiveCentralizerR6
open ProjectiveMatrixFrobeniusR7

section Linear
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance linearTorusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n)

 theorem linear_graph_fixed (z : fixedTorus (scalarFrobenius F L) 1)
    (hgraph : ∀x,weight L (scalarFrobenius F L) d n lam (z.val*x⁻¹)=weight L (scalarFrobenius F L) d n lam x) :
    action (Fin n) L (SourceLinearPairedGraphActionR7.permutation F L d n lam z hgraph)
      true (RingEquiv.refl L) (ProjGenLinGroup.mk (SourceLinearInverseDualParameterR7.primalMatrix F L d n lam))=
        ProjGenLinGroup.mk (SourceLinearInverseDualParameterR7.primalMatrix F L d n lam) := by
  rw [action_mk]
  change ProjGenLinGroup.mk (WeightCentralizerFrobeniusPowerR6.ambient (Fin n) L
    (SourceLinearPairedGraphActionR7.permutation F L d n lam z hgraph) true (RingEquiv.refl L)
      (SourceLinearFixedReindexR6.reindexGL F L d n lam
        (ScalarLabelProjectiveCentralizerR6.matrix L (scalarFrobenius F L) d n lam)))=_
  rw [SourceLinearPairedGraphActionR7.matrix_square,
    ScalarLabelGraphPermutationR6.corrected_source_matrix,map_mul,map_mul]
  have hs := SourceParameterReindexR7.scalar (Index L (scalarFrobenius F L) d n lam) (Fin n) L
    (SourceLinearFixedReindexR6.indexEquiv F L d n lam) z.val⁻¹
  change SourceLinearFixedReindexR6.reindexGL F L d n lam
    (GeneralLinearGroup.scalar (Index L (scalarFrobenius F L) d n lam) z.val⁻¹)=
      GeneralLinearGroup.scalar (Fin n) z.val⁻¹ at hs
  rw [hs,ProjGenLinGroup.mk_scalar,one_mul]
  rfl

 theorem linear_field_fixed (p : ℕ) [Fact p.Prime] [CharP L p] (k : ℕ)
    (c : fixedTorus (scalarFrobenius F L) 1)
    (hfield : ∀x,weight L (scalarFrobenius F L) d n lam
      (c.val*ScalarLabelFieldCentralizerR6.unitAction L (iterateFrobeniusEquiv L p k) x)=
        weight L (scalarFrobenius F L) d n lam x) :
    action (Fin n) L (SourceLinearPairedFieldActionR7.permutation F L d n lam p k c hfield)
      false (iterateFrobeniusEquiv L p k)
      (ProjGenLinGroup.mk (SourceLinearInverseDualParameterR7.primalMatrix F L d n lam))=
        ProjGenLinGroup.mk (SourceLinearInverseDualParameterR7.primalMatrix F L d n lam) := by
  rw [action_mk]
  change ProjGenLinGroup.mk (WeightCentralizerFrobeniusPowerR6.ambient (Fin n) L
    (SourceLinearPairedFieldActionR7.permutation F L d n lam p k c hfield) false (iterateFrobeniusEquiv L p k)
      (SourceLinearFixedReindexR6.reindexGL F L d n lam
        (ScalarLabelProjectiveCentralizerR6.matrix L (scalarFrobenius F L) d n lam)))=_
  rw [SourceLinearPairedFieldActionR7.matrix_square,
    ScalarLabelFieldCentralizerR6.corrected_source_matrix,map_mul,map_mul]
  have hs := SourceParameterReindexR7.scalar (Index L (scalarFrobenius F L) d n lam) (Fin n) L
    (SourceLinearFixedReindexR6.indexEquiv F L d n lam) c.val⁻¹
  change SourceLinearFixedReindexR6.reindexGL F L d n lam
    (GeneralLinearGroup.scalar (Index L (scalarFrobenius F L) d n lam) c.val⁻¹)=
      GeneralLinearGroup.scalar (Fin n) c.val⁻¹ at hs
  rw [hs,ProjGenLinGroup.mk_scalar,one_mul]
  rfl

end Linear

section Unitary
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance unitaryTorusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n)

 theorem unitary_graph_fixed (z : fixedTorus (inverseFrobenius F L) 1)
    (hgraph : ∀x,weight L (inverseFrobenius F L) d n lam (z.val*x⁻¹)=weight L (inverseFrobenius F L) d n lam x) :
    action (Fin n) L (SourceUnitaryPairedGraphActionR7.permutation F L d n lam z hgraph)
      true (RingEquiv.refl L) (ProjGenLinGroup.mk (SourceUnitaryInverseDualParameterR7.primalMatrix F L d n lam))=
        ProjGenLinGroup.mk (SourceUnitaryInverseDualParameterR7.primalMatrix F L d n lam) := by
  rw [action_mk]
  change ProjGenLinGroup.mk (WeightCentralizerFrobeniusPowerR6.ambient (Fin n) L
    (SourceUnitaryPairedGraphActionR7.permutation F L d n lam z hgraph) true (RingEquiv.refl L)
      (SourceUnitaryFixedReindexR6.reindexGL F L d n lam
        (ScalarLabelProjectiveCentralizerR6.matrix L (inverseFrobenius F L) d n lam)))=_
  rw [SourceUnitaryPairedGraphActionR7.matrix_square,
    ScalarLabelGraphPermutationR6.corrected_source_matrix,map_mul,map_mul]
  have hs := SourceParameterReindexR7.scalar (Index L (inverseFrobenius F L) d n lam) (Fin n) L
    (SourceUnitaryFixedReindexR6.indexEquiv F L d n lam) z.val⁻¹
  change SourceUnitaryFixedReindexR6.reindexGL F L d n lam
    (GeneralLinearGroup.scalar (Index L (inverseFrobenius F L) d n lam) z.val⁻¹)=
      GeneralLinearGroup.scalar (Fin n) z.val⁻¹ at hs
  rw [hs,ProjGenLinGroup.mk_scalar,one_mul]
  rfl

 theorem unitary_field_fixed (p : ℕ) [Fact p.Prime] [CharP L p] (k : ℕ)
    (c : fixedTorus (inverseFrobenius F L) 1)
    (hfield : ∀x,weight L (inverseFrobenius F L) d n lam
      (c.val*ScalarLabelFieldCentralizerR6.unitAction L (iterateFrobeniusEquiv L p k) x)=
        weight L (inverseFrobenius F L) d n lam x) :
    action (Fin n) L (SourceUnitaryPairedFieldActionR7.permutation F L d n lam p k c hfield)
      false (iterateFrobeniusEquiv L p k)
      (ProjGenLinGroup.mk (SourceUnitaryInverseDualParameterR7.primalMatrix F L d n lam))=
        ProjGenLinGroup.mk (SourceUnitaryInverseDualParameterR7.primalMatrix F L d n lam) := by
  rw [action_mk]
  change ProjGenLinGroup.mk (WeightCentralizerFrobeniusPowerR6.ambient (Fin n) L
    (SourceUnitaryPairedFieldActionR7.permutation F L d n lam p k c hfield) false (iterateFrobeniusEquiv L p k)
      (SourceUnitaryFixedReindexR6.reindexGL F L d n lam
        (ScalarLabelProjectiveCentralizerR6.matrix L (inverseFrobenius F L) d n lam)))=_
  rw [SourceUnitaryPairedFieldActionR7.matrix_square,
    ScalarLabelFieldCentralizerR6.corrected_source_matrix,map_mul,map_mul]
  have hs := SourceParameterReindexR7.scalar (Index L (inverseFrobenius F L) d n lam) (Fin n) L
    (SourceUnitaryFixedReindexR6.indexEquiv F L d n lam) c.val⁻¹
  change SourceUnitaryFixedReindexR6.reindexGL F L d n lam
    (GeneralLinearGroup.scalar (Index L (inverseFrobenius F L) d n lam) c.val⁻¹)=
      GeneralLinearGroup.scalar (Fin n) c.val⁻¹ at hs
  rw [hs,ProjGenLinGroup.mk_scalar,one_mul]
  rfl

end Unitary

end Feit.SourcePairedProjectiveFixedR7
