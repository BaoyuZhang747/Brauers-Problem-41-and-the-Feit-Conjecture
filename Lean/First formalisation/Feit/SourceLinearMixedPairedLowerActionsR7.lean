import Feit.SourceLinearMixedPairedActionR7

/-! SAME-h original standard and lower ALL-PAIR actions for every admitted
optional graph-field correction. Both actions are transported through the
actual original coordinate equivalences; their common inclusion and matrix
squares are derived. The graph datum defines the fixed all-pair subgroup; the whole word
need not have separately invariant graph and field factors. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceLinearMixedPairedLowerActionsR7
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open SourceLinearConcretePrimalR7 SourceLinearLangCoordinatesR6
open SourceLinearRationalWeightSubgroupR6
open ClassicalBlockRationalDLInterfaceR7 ClassicalBlockDLEquivarianceInterfaceR7
open CenteredStandardSpecialUnitaryR3 FiniteFieldFixedMatricesR3

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n) (hn : 0<n)
  (z : fixedTorus (scalarFrobenius F L) 1)
  (hgraph : ∀x,weight L (scalarFrobenius F L) d n lam (z.val*x⁻¹)=weight L (scalarFrobenius F L) d n lam x)
  (b : Bool) (k : ℕ) (c : fixedTorus (scalarFrobenius F L) 1)
  (hc : ∀x,weight L (scalarFrobenius F L) d n lam
    (c.val*ScalarLabelOptionalFieldR7.unitAction L b (iterateFrobeniusEquiv L p k) x)=
      weight L (scalarFrobenius F L) d n lam x)
  (hLang : FiniteClassicalLangStatementR6.LinearStatement F L)

local notation "W" => ScalarLabelAllGraphWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam z.val hgraph
local notation "hW" => SourceLinearCentralizerLangR7.graph_fibers F L d n lam z.val hgraph
local notation "D" => SourceLinearConcreteDualR7.datum F L d n lam hn W hW
local notation "A" => SourceLinearMixedPairedActionR7.pairedAction F L p d n lam hn z hgraph b k c hc
local notation "eG" => standardEquiv F L d n lam hn W hW hLang 
local notation "eM" => lowerStandardEquiv F L d n lam hn W hW hLang 

def standardAction : MulAut (SpecialLinearGroup (Fin n) F) :=
  MulAut.congr eG ((A).primalAction false)

def lowerAction : MulAut (rationalM F L d n lam hn hLang  W) :=
  MulAut.congr eM ((A).primalAction true)

theorem standard_action (x : rationalGroup F L D false) :
    eG ((A).primalAction false x)=
      standardAction F L p d n lam hn z hgraph b k c hc hLang  (eG x) := by
  simp only [standardAction,MulAut.congr_apply,MulEquiv.trans_apply,MulEquiv.symm_apply_apply]

theorem lower_action (x : rationalGroup F L D true) :
    eM ((A).primalAction true x)=
      lowerAction F L p d n lam hn z hgraph b k c hc hLang  (eM x) := by
  simp only [lowerAction,MulAut.congr_apply,MulEquiv.trans_apply,MulEquiv.symm_apply_apply]

theorem lowerAction_val (g : rationalM F L d n lam hn hLang  W) :
    (lowerAction F L p d n lam hn z hgraph b k c hc hLang  g).val=
      standardAction F L p d n lam hn z hgraph b k c hc hLang  g.val := by
  obtain ⟨x,rfl⟩ := (eM).surjective g
  rw [←lower_action,lower_inclusion,lower_inclusion,←standard_action]
  apply congrArg eG
  apply Subtype.ext
  exact ((A).primal_square true x).trans
    ((A).primal_square false ⟨x.val,x.property.1⟩).symm

theorem standard_matrix (x : rationalGroup F L D false) :
    (fun g : SpecialLinearGroup (Fin n) F => unitEmbedding (algebraMap F L) (SpecialLinearGroup.toGL g)) (standardAction F L p d n lam hn z hgraph b k c hc hLang  (eG x))=
      SourceLinearLangChoiceR6.conjugator F L d n lam hn hLang *
        WeightCentralizerFrobeniusPowerR6.ambient (Fin n) L
          (SourceLinearOrbitPairedActionR7.permutation F L p d n lam b k c hc)
          b (iterateFrobeniusEquiv L p k) x.val * (SourceLinearLangChoiceR6.conjugator F L d n lam hn hLang)⁻¹ := by
  rw [←standard_action]
  exact standard_embedding F L d n lam hn W hW hLang ((A).primalAction false x)

end Feit.SourceLinearMixedPairedLowerActionsR7
