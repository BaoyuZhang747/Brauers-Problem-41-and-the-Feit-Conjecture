import Feit.ClassicalBlockMonomialActionR7
import Feit.SourceUnitaryConcretePrimalR7
import Feit.SourceUnitaryRationalSpecialActionsR6

/-! Literal prime-power field generators as paired actions on the SAME
original all-pair block datum. The coefficient is the actual p^k map,
not an arbitrary extension with a supplied power equation. Original scalar
correction, inverse dual permutation and SAME Lang finite actions are retained. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUnitaryPairedFieldActionR7
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelProjectiveCentralizerR6 ScalarLabelWeightedSupportR6
open SourceUnitaryFrobeniusCentralizerR6 SourceUnitaryFixedReindexR6
open SourceUnitaryConcreteDualR7 SourceUnitaryConcretePrimalR7
open SourceUnitaryLangCoordinatesR6 SourceUnitaryRationalSpecialActionsR6
open ClassicalBlockRationalDLInterfaceR7 ClassicalBlockDLEquivarianceInterfaceR7
open SourceStandardFrobeniusIndexR7

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n) (hn : 0<n)
  (z : Lˣ) (hgraph : ∀x,weight L (inverseFrobenius F L) d n lam (z*x⁻¹)=weight L (inverseFrobenius F L) d n lam x)
  (p : ℕ) [Fact p.Prime] [CharP L p] (k : ℕ)
  (c : fixedTorus (inverseFrobenius F L) 1)
  (hfield : ∀x,weight L (inverseFrobenius F L) d n lam
    (c.val*ScalarLabelFieldCentralizerR6.unitAction L (iterateFrobeniusEquiv L p k) x)=
      weight L (inverseFrobenius F L) d n lam x)
local notation "sigma" => iterateFrobeniusEquiv L p k
local notation "S" => Index L (inverseFrobenius F L) d n lam
local notation "a" => indexEquiv F L d n lam
local notation "E" => frobeniusIndex F L d n lam
local notation "V" => ScalarLabelFieldCentralizerR6.fieldIndex L (inverseFrobenius F L) d n lam sigma c.val hfield
local notation "W" => ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam z hgraph
local notation "hW" => SourceUnitaryCentralizerLangR7.graph_fibers F L d n lam z hgraph
local notation "D" => datum F L d n lam hn W hW

def permutation : Equiv.Perm (Fin n) := transfer a V

theorem permutation_commute : Commute (permutation F L d n lam p k c hfield) (D).permutation := by
  apply Equiv.ext
  intro j
  change a (V ((a).symm (a (E ((a).symm j)))))=
    a (E ((a).symm (a (V ((a).symm j)))))
  simp only [Equiv.symm_apply_apply]
  exact congrArg a (SourceUnitaryFrobeniusFieldR6.index_commute F L d n lam sigma c hfield ((a).symm j)).symm

theorem permutation_fibers (i j : Fin n) :
    (D).weight (permutation F L d n lam p k c hfield i)=(D).weight (permutation F L d n lam p k c hfield j) ↔
      (D).weight i=(D).weight j :=
  transfer_fibers a V W (ScalarLabelAffineOrbitActionR6.weight_fibers L (inverseFrobenius F L) d n lam
    (ScalarLabelFieldCentralizerR6.unitAction L sigma) c.val hfield z hgraph) i j

def pairedAction : PairedBlockAction F L p D :=
  ClassicalBlockMonomialActionR7.pairedAction L F p D (permutation F L d n lam p k c hfield)
    (permutation_fibers F L d n lam hn z hgraph p k c hfield)
    (permutation_commute F L d n lam hn z hgraph p k c hfield)
    false sigma k (by intro x; rfl)

theorem matrix_square (g : GeneralLinearGroup S L) :
    WeightCentralizerFrobeniusPowerR6.ambient (Fin n) L (permutation F L d n lam p k c hfield)
      false sigma (reindexGL F L d n lam g)=
      reindexGL F L d n lam (ScalarLabelFieldCentralizerR6.corrected L (inverseFrobenius F L) d n lam sigma c.val hfield g) := by
  apply Units.ext
  ext i j
  change sigma (g.val ((a).symm (a ((V).symm ((a).symm i))))
      ((a).symm (a ((V).symm ((a).symm j)))))=
    sigma (g.val ((V).symm ((a).symm i)) ((V).symm ((a).symm j)))
  simp only [Equiv.symm_apply_apply]

theorem source_action (g : sourceSpecial F L d n lam) :
    sourceEquiv F L d n lam hn W hW (fieldSourceSpecial F L d n lam sigma c hfield g)=
      (pairedAction F L d n lam hn z hgraph p k c hfield).primalAction false
        (sourceEquiv F L d n lam hn W hW g) := by
  apply Subtype.ext
  change reindexGL F L d n lam (ScalarLabelFieldCentralizerR6.corrected L (inverseFrobenius F L) d n lam sigma c.val hfield g.val)=
    WeightCentralizerFrobeniusPowerR6.ambient (Fin n) L (permutation F L d n lam p k c hfield)
      false sigma (reindexGL F L d n lam g.val)
  exact (matrix_square F L d n lam p k c hfield g.val).symm

variable (hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L)
  (K : Type*) [Field K] [Algebra F K] (hquad : Module.finrank F K=2) (iK : K →ₐ[F] L)

theorem standard_action (g : rationalGroup F L D false) :
    standardEquiv F L d n lam hn W hW hLang K hquad iK
      ((pairedAction F L d n lam hn z hgraph p k c hfield).primalAction false g)=
      fieldSpecial F L d n lam hn hLang K hquad iK sigma c hfield
        (standardEquiv F L d n lam hn W hW hLang K hquad iK g) := by
  obtain ⟨s,rfl⟩ := (sourceEquiv F L d n lam hn W hW).surjective g
  rw [←source_action]
  change SourceUnitaryLangDescentR6.specialEquiv F L d n lam hn hLang K hquad iK
      ((sourceEquiv F L d n lam hn W hW).symm
        (sourceEquiv F L d n lam hn W hW (fieldSourceSpecial F L d n lam sigma c hfield s)))=
    SourceUnitaryLangDescentR6.specialEquiv F L d n lam hn hLang K hquad iK
      (fieldSourceSpecial F L d n lam sigma c hfield
        ((SourceUnitaryLangDescentR6.specialEquiv F L d n lam hn hLang K hquad iK).symm
          (SourceUnitaryLangDescentR6.specialEquiv F L d n lam hn hLang K hquad iK
            ((sourceEquiv F L d n lam hn W hW).symm (sourceEquiv F L d n lam hn W hW s)))))
  simp only [MulEquiv.symm_apply_apply]

end Feit.SourceUnitaryPairedFieldActionR7
