import Feit.SourceLinearRegularPointR8
import Feit.SourceLinearRationalWeightSubgroupR6
import Feit.SubgroupActionRestrictionR8

/-! The literal source-word action on the original regular group preserves
SAME-h rational weight subgroups. Its all-element matrix square is used to
derive the pullback identity; no normalization comparison is supplied. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceLinearRegularNormalizationR8
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open CenteredStandardUnitaryGroupR3 FiniteFieldFixedMatricesR3
open SourceOptionalWordMatrixR8 StandardUnitaryMatrixActionsR7
open MatrixPermutationConjugationR3
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.LinearStatement F L)
variable [Algebra (ZMod p) F]
open SourceLinearFixedReindexR6

local notation "back" => SourceLinearRationalCentralizerR6.pullback F L d n lam hn hLang
variable (b : Bool) (k : ℕ) (c : fixedTorus (scalarFrobenius F L) 1)
  (hc : ∀x,weight L (scalarFrobenius F L) d n lam
    (c.val*ScalarLabelOptionalFieldR7.unitAction L b (iterateFrobeniusEquiv L p k) x)=weight L (scalarFrobenius F L) d n lam x)
local notation "sw" => SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn b k c hc hLang
local notation "V" => ScalarLabelOptionalFieldR7.index L (scalarFrobenius F L) d n lam b (iterateFrobeniusEquiv L p k) c.val hc

theorem pullback_sourceWord (g : GeneralLinearGroup (Fin n) F) :
    back (StandardLinearRegularMatrixR8.regularGAction F n p sw g)=
      ScalarLabelOptionalFieldR7.corrected L (scalarFrobenius F L) d n lam b (iterateFrobeniusEquiv L p k) c.val hc (back g) := by
  have hx := SourceLinearLangChoiceR6.fixedToStandard_embedding F L d n lam hn hLang
    ((SourceLinearLangChoiceR6.fixedToStandard F L d n lam hn hLang).symm g)
  rw [MulEquiv.apply_symm_apply] at hx
  have he := SourceLinearRegularPointR8.sourceWord_matrix F L p d n lam hn hLang b k c hc
    ((SourceLinearFixedReindexR6.reindexGL F L d n lam) (back g)) g hx
  apply (SourceLinearFixedReindexR6.reindexGL F L d n lam).injective
  rw [SourceLinearRationalCentralizerR6.pullback_formula,MulEquiv.apply_symm_apply,he]
  rw [←SourceLinearOrbitPairedActionR7.matrix_square F L p d n lam b k c hc (back g)]
  group

theorem sourceWord_mem (w : Index L (scalarFrobenius F L) d n lam→ℤ)
    (hw : ∀i j,w (V i)=w (V j) ↔w i=w j) (g : GeneralLinearGroup (Fin n) F) :
    StandardLinearRegularMatrixR8.regularGAction F n p sw g∈SourceLinearRationalWeightSubgroupR6.rationalL F L d n lam hn hLang w ↔
      g∈SourceLinearRationalWeightSubgroupR6.rationalL F L d n lam hn hLang w := by
  rw [SourceLinearRationalWeightSubgroupR6.mem_rationalL,SourceLinearRationalWeightSubgroupR6.mem_rationalL,
    pullback_sourceWord F L p d n lam hn hLang b k c hc g]
  exact WeightCentralizerFrobeniusPowerR6.ambient_mem _ L w V hw b (iterateFrobeniusEquiv L p k) (back g)

theorem orbit_mem (g : GeneralLinearGroup (Fin n) F) :
    StandardLinearRegularMatrixR8.regularGAction F n p sw g∈SourceLinearRationalWeightSubgroupR6.rationalL F L d n lam hn hLang
      (ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam) ↔
    g∈SourceLinearRationalWeightSubgroupR6.rationalL F L d n lam hn hLang
      (ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam) :=
  sourceWord_mem F L p d n lam hn hLang b k c hc _
    (ScalarLabelOptionalFieldR7.orbit_fibers L (scalarFrobenius F L) d n lam b (iterateFrobeniusEquiv L p k) c.val hc) g

theorem mixed_mem (z : fixedTorus (scalarFrobenius F L) 1)
    (hgraph : ∀x,weight L (scalarFrobenius F L) d n lam (z.val*x⁻¹)=weight L (scalarFrobenius F L) d n lam x)
    (g : GeneralLinearGroup (Fin n) F) :
    StandardLinearRegularMatrixR8.regularGAction F n p sw g∈SourceLinearRationalWeightSubgroupR6.rationalL F L d n lam hn hLang
      (ScalarLabelAllGraphWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam z.val hgraph) ↔
    g∈SourceLinearRationalWeightSubgroupR6.rationalL F L d n lam hn hLang
      (ScalarLabelAllGraphWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam z.val hgraph) :=
  sourceWord_mem F L p d n lam hn hLang b k c hc _
    (ScalarLabelAffineOrbitActionR6.weight_fibers L (scalarFrobenius F L) d n lam
      (ScalarLabelOptionalFieldR7.unitAction L b (iterateFrobeniusEquiv L p k)) c.val hc z.val hgraph) g

end Feit.SourceLinearRegularNormalizationR8
