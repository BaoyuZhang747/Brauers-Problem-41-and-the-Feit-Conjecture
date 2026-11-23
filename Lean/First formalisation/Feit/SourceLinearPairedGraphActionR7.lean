import Feit.ClassicalBlockMonomialActionR7
import Feit.SourceLinearConcretePrimalR7
import Feit.SourceLinearRationalSpecialActionsR6

/-! The original corrected graph generator as an actual dual-compatible
paired block action. The original index permutation, all-pair weights and
SAME Lang transport are retained. Both full matrix Frobenius commutations
and the finite source/standard action squares are derived. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceLinearPairedGraphActionR7
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelProjectiveCentralizerR6 ScalarLabelWeightedSupportR6
open SourceLinearFrobeniusCentralizerR6 SourceLinearFixedReindexR6
open SourceLinearConcreteDualR7 SourceLinearConcretePrimalR7
open SourceLinearLangCoordinatesR6 SourceLinearRationalSpecialActionsR6
open ClassicalBlockRationalDLInterfaceR7 ClassicalBlockDLEquivarianceInterfaceR7
open SourceStandardFrobeniusIndexR7

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n) (hn : 0<n)
  (z : fixedTorus (scalarFrobenius F L) 1)
  (hgraph : ∀x,weight L (scalarFrobenius F L) d n lam (z.val*x⁻¹)=weight L (scalarFrobenius F L) d n lam x)
local notation "S" => Index L (scalarFrobenius F L) d n lam
local notation "a" => indexEquiv F L d n lam
local notation "E" => frobeniusIndex F L d n lam
local notation "V" => ScalarLabelGraphPermutationR6.permutation L (scalarFrobenius F L) d n lam z.val hgraph
local notation "W" => ScalarLabelAllGraphWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam z.val hgraph
local notation "hW" => SourceLinearCentralizerLangR7.graph_fibers F L d n lam z.val hgraph
local notation "D" => datum F L d n lam hn W hW

def permutation : Equiv.Perm (Fin n) := transfer a V

theorem permutation_commute : Commute (permutation F L d n lam z hgraph) (D).permutation := by
  apply Equiv.ext
  intro j
  change a (V ((a).symm (a (E ((a).symm j)))) )=
    a (E ((a).symm (a (V ((a).symm j)))))
  simp only [Equiv.symm_apply_apply]
  exact congrArg a (SourceLinearFrobeniusGraphR6.index_commute F L d n lam z hgraph ((a).symm j)).symm

theorem permutation_fibers (i j : Fin n) :
    (D).weight (permutation F L d n lam z hgraph i)=(D).weight (permutation F L d n lam z hgraph j) ↔
      (D).weight i=(D).weight j := by
  apply transfer_fibers a V W
  intro i j
  rw [ScalarLabelAllGraphWeightsR6.sourceWeights_reverse,
    ScalarLabelAllGraphWeightsR6.sourceWeights_reverse,neg_inj]

def pairedAction (p : ℕ) : PairedBlockAction F L p D :=
  ClassicalBlockMonomialActionR7.pairedAction L F p D (permutation F L d n lam z hgraph)
    (permutation_fibers F L d n lam hn z hgraph) (permutation_commute F L d n lam hn z hgraph)
    true (RingEquiv.refl L) 0 (by intro x; simp)

theorem matrix_square (g : GeneralLinearGroup S L) :
    WeightCentralizerFrobeniusPowerR6.ambient (Fin n) L (permutation F L d n lam z hgraph)
      true (RingEquiv.refl L) (reindexGL F L d n lam g)=
      reindexGL F L d n lam (GeneralLinearCorrectedGraphR6.corrected S L V g) := by
  apply Units.ext
  ext i j
  change g.inv ((a).symm (a ((V).symm ((a).symm j))))
      ((a).symm (a ((V).symm ((a).symm i))))=
    g.inv ((V).symm ((a).symm j)) ((V).symm ((a).symm i))
  simp only [Equiv.symm_apply_apply]

theorem source_action (p : ℕ) (g : sourceSpecial F L d n lam) :
    sourceEquiv F L d n lam hn W hW (graphSourceSpecial F L d n lam z hgraph g)=
      (pairedAction F L d n lam hn z hgraph p).primalAction false
        (sourceEquiv F L d n lam hn W hW g) := by
  apply Subtype.ext
  change reindexGL F L d n lam (GeneralLinearCorrectedGraphR6.corrected S L V g.val)=
    WeightCentralizerFrobeniusPowerR6.ambient (Fin n) L (permutation F L d n lam z hgraph)
      true (RingEquiv.refl L) (reindexGL F L d n lam g.val)
  exact (matrix_square F L d n lam z hgraph g.val).symm

variable (hLang : FiniteClassicalLangStatementR6.LinearStatement F L)

theorem standard_action (p : ℕ) (g : rationalGroup F L D false) :
    standardEquiv F L d n lam hn W hW hLang
      ((pairedAction F L d n lam hn z hgraph p).primalAction false g)=
      graphSpecial F L d n lam hn hLang z hgraph
        (standardEquiv F L d n lam hn W hW hLang g) := by
  obtain ⟨s,rfl⟩ := (sourceEquiv F L d n lam hn W hW).surjective g
  rw [←source_action]
  change SourceLinearLangChoiceR6.specialToStandard F L d n lam hn hLang
      ((sourceEquiv F L d n lam hn W hW).symm
        (sourceEquiv F L d n lam hn W hW (graphSourceSpecial F L d n lam z hgraph s)))=
    SourceLinearLangChoiceR6.specialToStandard F L d n lam hn hLang
      (graphSourceSpecial F L d n lam z hgraph
        ((SourceLinearLangChoiceR6.specialToStandard F L d n lam hn hLang).symm
          (SourceLinearLangChoiceR6.specialToStandard F L d n lam hn hLang
            ((sourceEquiv F L d n lam hn W hW).symm (sourceEquiv F L d n lam hn W hW s)))))
  simp only [MulEquiv.symm_apply_apply]

end Feit.SourceLinearPairedGraphActionR7
