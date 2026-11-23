import Feit.SourceUnitaryRegularPointR8
import Feit.SourceUnitaryRationalSubgroupR6
import Feit.SubgroupActionRestrictionR8

/-! The literal source-word action on the original regular group preserves
SAME-h rational weight subgroups. Its all-element matrix square is used to
derive the pullback identity; no normalization comparison is supplied. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUnitaryRegularNormalizationR8
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open CenteredStandardUnitaryGroupR3 FiniteFieldFixedMatricesR3
open SourceOptionalWordMatrixR8 StandardUnitaryMatrixActionsR7
open MatrixPermutationConjugationR3
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L)
variable (K : Type) [Field K] [Algebra F K] (hquad : Module.finrank F K=2) (e : K→ₐ[F]L)
variable [Algebra (ZMod p) K]
variable (f : ℕ) (hq : Nat.card F=p^f)
open SourceUnitaryFixedReindexR6

local notation "back" => SourceUnitaryRationalSubgroupR6.backMatrix F L d n lam hn hLang K hquad e
variable (b : Bool) (k : ℕ) (c : fixedTorus (inverseFrobenius F L) 1)
  (hc : ∀x,weight L (inverseFrobenius F L) d n lam
    (c.val*ScalarLabelOptionalFieldR7.unitAction L b (iterateFrobeniusEquiv L p k) x)=weight L (inverseFrobenius F L) d n lam x)
local notation "sw" => SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn b k c hc hLang K hquad e f
local notation "V" => ScalarLabelOptionalFieldR7.index L (inverseFrobenius F L) d n lam b (iterateFrobeniusEquiv L p k) c.val hc

include hq in
theorem pullback_sourceWord (g : standardGU F K hquad n) :
    back (StandardUnitaryRegularMatrixR8.regularGAction F K hquad n p sw g)=
      ScalarLabelOptionalFieldR7.corrected L (inverseFrobenius F L) d n lam b (iterateFrobeniusEquiv L p k) c.val hc (back g) := by
  have hx := SourceUnitaryLangDescentR6.equiv_embedding F L d n lam hn hLang K hquad e
    ((SourceUnitaryLangDescentR6.equiv F L d n lam hn hLang K hquad e).symm g)
  rw [MulEquiv.apply_symm_apply,SourceUnitaryRationalSubgroupR6.inverse_matrix] at hx
  have he := SourceUnitaryRegularPointR8.sourceWord_matrix F L p d n lam hn hLang K hquad e f hq b k c hc
    ((SourceUnitaryFixedReindexR6.reindexGL F L d n lam) (back g)) g hx
  apply (SourceUnitaryFixedReindexR6.reindexGL F L d n lam).injective
  rw [SourceUnitaryRationalSubgroupR6.backMatrix,MulEquiv.apply_symm_apply,he]
  rw [←SourceUnitaryOrbitPairedActionR7.matrix_square F L p d n lam b k c hc (back g)]
  group

include hq in
theorem sourceWord_mem (w : Index L (inverseFrobenius F L) d n lam→ℤ)
    (hw : ∀i j,w (V i)=w (V j) ↔w i=w j) (g : standardGU F K hquad n) :
    StandardUnitaryRegularMatrixR8.regularGAction F K hquad n p sw g∈SourceUnitaryRationalSubgroupR6.rationalL F L d n lam hn hLang K hquad e w ↔
      g∈SourceUnitaryRationalSubgroupR6.rationalL F L d n lam hn hLang K hquad e w := by
  rw [SourceUnitaryRationalSubgroupR6.mem_rationalL,SourceUnitaryRationalSubgroupR6.mem_rationalL,
    pullback_sourceWord F L p d n lam hn hLang K hquad e f hq b k c hc g]
  exact WeightCentralizerFrobeniusPowerR6.ambient_mem _ L w V hw b (iterateFrobeniusEquiv L p k) (back g)

include hq in
theorem orbit_mem (g : standardGU F K hquad n) :
    StandardUnitaryRegularMatrixR8.regularGAction F K hquad n p sw g∈SourceUnitaryRationalSubgroupR6.rationalL F L d n lam hn hLang K hquad e
      (ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam) ↔
    g∈SourceUnitaryRationalSubgroupR6.rationalL F L d n lam hn hLang K hquad e
      (ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam) :=
  sourceWord_mem F L p d n lam hn hLang K hquad e f hq b k c hc _
    (ScalarLabelOptionalFieldR7.orbit_fibers L (inverseFrobenius F L) d n lam b (iterateFrobeniusEquiv L p k) c.val hc) g

include hq in
theorem mixed_mem (z : fixedTorus (inverseFrobenius F L) 1)
    (hgraph : ∀x,weight L (inverseFrobenius F L) d n lam (z.val*x⁻¹)=weight L (inverseFrobenius F L) d n lam x)
    (g : standardGU F K hquad n) :
    StandardUnitaryRegularMatrixR8.regularGAction F K hquad n p sw g∈SourceUnitaryRationalSubgroupR6.rationalL F L d n lam hn hLang K hquad e
      (ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam z.val hgraph) ↔
    g∈SourceUnitaryRationalSubgroupR6.rationalL F L d n lam hn hLang K hquad e
      (ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam z.val hgraph) :=
  sourceWord_mem F L p d n lam hn hLang K hquad e f hq b k c hc _
    (ScalarLabelAffineOrbitActionR6.weight_fibers L (inverseFrobenius F L) d n lam
      (ScalarLabelOptionalFieldR7.unitAction L b (iterateFrobeniusEquiv L p k)) c.val hc z.val hgraph) g

end Feit.SourceUnitaryRegularNormalizationR8
