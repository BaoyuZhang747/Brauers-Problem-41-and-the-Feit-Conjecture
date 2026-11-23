import Feit.SourceStandardFrobeniusIndexR7

/-! The original full-F index permutation preserves the SAME all-graph
weight fibres after the original source reindexing. This is a literal
specialization of the existing affine-orbit fibre theorem. It neither
asserts equality of individual weights nor constructs a torus frame. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace Feit.SourceReferenceTorusFullFFibersR9.Linear
open FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 ScalarLabelWeightedSupportR6
open FiniteFieldFixedMatricesR3
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) :=
  Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n)
  (z : fixedTorus (scalarFrobenius F L) 1)
  (hgraph : ∀ x, weight L (scalarFrobenius F L) d n lam (z.val*x⁻¹) =
    weight L (scalarFrobenius F L) d n lam x)
local notation "W" => ScalarLabelAllGraphWeightsR6.sourceWeights L
  (scalarFrobenius F L) d n lam z.val hgraph
local notation "a" => SourceLinearFixedReindexR6.indexEquiv F L d n lam
local notation "WF" => W ∘ (SourceLinearFixedReindexR6.indexEquiv F L d n lam).symm
local notation "E" => SourceStandardFrobeniusIndexR7.Linear.standardIndex F L d n lam

theorem standardIndex_fibers (i j : Fin n) :
    WF (E i) = WF (E j) ↔ WF i = WF j :=
  SourceStandardFrobeniusIndexR7.transfer_fibers a
    (SourceLinearFrobeniusCentralizerR6.frobeniusIndex F L d n lam) W
    (ScalarLabelAffineOrbitActionR6.weight_fibers L (scalarFrobenius F L) d n lam
      (ScalarLabelFieldCentralizerR6.unitAction L (qFrobeniusEquiv F L)) 1
      (SourceLinearFrobeniusCentralizerR6.frobenius_weight F L d n lam)
      z.val hgraph) i j
end Feit.SourceReferenceTorusFullFFibersR9.Linear

namespace Feit.SourceReferenceTorusFullFFibersR9.Unitary
open FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteUnitaryEigenKernelProfilesR3 ScalarLabelWeightedSupportR6
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) :=
  Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n)
  (z : fixedTorus (inverseFrobenius F L) 1)
  (hgraph : ∀ x, weight L (inverseFrobenius F L) d n lam (z.val*x⁻¹) =
    weight L (inverseFrobenius F L) d n lam x)
local notation "W" => ScalarLabelAllGraphWeightsR6.sourceWeights L
  (inverseFrobenius F L) d n lam z.val hgraph
local notation "a" => SourceUnitaryFixedReindexR6.indexEquiv F L d n lam
local notation "WF" => W ∘ (SourceUnitaryFixedReindexR6.indexEquiv F L d n lam).symm
local notation "E" => SourceStandardFrobeniusIndexR7.Unitary.standardIndex F L d n lam

theorem standardIndex_fibers (i j : Fin n) :
    WF (E i) = WF (E j) ↔ WF i = WF j :=
  SourceStandardFrobeniusIndexR7.transfer_fibers a
    (SourceUnitaryFrobeniusCentralizerR6.frobeniusIndex F L d n lam) W
    (SourceUnitaryFrobeniusCentralizerR6.weight_fibers F L d n lam z.val hgraph) i j
end Feit.SourceReferenceTorusFullFFibersR9.Unitary
