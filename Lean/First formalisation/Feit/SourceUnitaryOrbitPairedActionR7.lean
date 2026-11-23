import Feit.ScalarLabelOptionalFieldR7
import Feit.SourceUnitaryPairedFieldActionR7
import Feit.PairedPermutationReindexR7

/-! Actual optional graph-field paired actions on the original ALL-ORBIT
datum. No separately invariant graph or all-pair replacement is used.
Rational index commutation, original matrix fixedness and the literal source
action square are derived from the original affine multiplicity identity. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUnitaryOrbitPairedActionR7
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open SourceUnitaryFixedReindexR6 SourceUnitaryFrobeniusCentralizerR6
open SourceUnitaryConcretePrimalR7 SourceUnitaryConcreteDualR7
open SourceUnitaryLangCoordinatesR6 SourceStandardFrobeniusIndexR7
open ClassicalBlockRationalDLInterfaceR7 ClassicalBlockDLEquivarianceInterfaceR7

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n) (hn : 0<n)
  (b : Bool) (k : ℕ) (c : fixedTorus (inverseFrobenius F L) 1)
  (hc : ∀x,weight L (inverseFrobenius F L) d n lam
    (c.val*ScalarLabelOptionalFieldR7.unitAction L b (iterateFrobeniusEquiv L p k) x)=
      weight L (inverseFrobenius F L) d n lam x)
local notation "S" => Index L (inverseFrobenius F L) d n lam
local notation "W" => ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam
local notation "hW" => SourceUnitaryCentralizerLangR7.orbit_fibers F L d n lam
local notation "D" => datum F L d n lam hn W hW
local notation "a" => indexEquiv F L d n lam
local notation "V" => ScalarLabelOptionalFieldR7.index L (inverseFrobenius F L) d n lam b (iterateFrobeniusEquiv L p k) c.val hc

def permutation : Equiv.Perm (Fin n) := transfer a V

theorem index_commute : Commute V (frobeniusIndex F L d n lam) := by
  have hfix : inverseFrobenius F L c.val=c.val := by
    have h := c.property
    change (inverseFrobenius F L)^[1] c.val=c.val at h
    simpa only [Function.iterate_one] using h
  exact ScalarLabelOptionalFieldR7.index_commute L (inverseFrobenius F L) d n lam b
    (iterateFrobeniusEquiv L p k) c.val hc (frobenius_weight F L d n lam) hfix
    (SourceUnitaryFrobeniusFieldR6.scalar_commute F L (iterateFrobeniusEquiv L p k))

theorem permutation_commute : Commute (permutation F L p d n lam b k c hc) (D).permutation :=
  PairedPermutationReindexR7.transfer_commute a V (frobeniusIndex F L d n lam)
    (index_commute F L p d n lam b k c hc)

theorem permutation_fibers (i j : Fin n) :
    (D).weight (permutation F L p d n lam b k c hc i)=
      (D).weight (permutation F L p d n lam b k c hc j) ↔(D).weight i=(D).weight j :=
  transfer_fibers a V W
    (ScalarLabelOptionalFieldR7.orbit_fibers L (inverseFrobenius F L) d n lam b (iterateFrobeniusEquiv L p k) c.val hc) i j

def pairedAction : PairedBlockAction F L p D :=
  ClassicalBlockMonomialActionR7.pairedAction L F p D (permutation F L p d n lam b k c hc)
    (permutation_fibers F L p d n lam hn b k c hc)
    (permutation_commute F L p d n lam hn b k c hc)
    b (iterateFrobeniusEquiv L p k) k (by intro x; rfl)

theorem matrix_square (g : GeneralLinearGroup S L) :
    WeightCentralizerFrobeniusPowerR6.ambient (Fin n) L (permutation F L p d n lam b k c hc)
      b (iterateFrobeniusEquiv L p k) (reindexGL F L d n lam g)=
        reindexGL F L d n lam
          (ScalarLabelOptionalFieldR7.corrected L (inverseFrobenius F L) d n lam b (iterateFrobeniusEquiv L p k) c.val hc g) := by
  have h (v : Equiv.Perm S) (bb : Bool) :
      WeightCentralizerFrobeniusPowerR6.ambient (Fin n) L (transfer a v)
        bb (iterateFrobeniusEquiv L p k) (reindexGL F L d n lam g)=
      reindexGL F L d n lam
        (WeightCentralizerFrobeniusPowerR6.ambient S L v bb (iterateFrobeniusEquiv L p k) g) := by
    cases bb with
    | false =>
      apply Units.ext
      ext i j
      change (iterateFrobeniusEquiv L p k) (g.val ((a).symm (a (v.symm ((a).symm i))))
        ((a).symm (a (v.symm ((a).symm j)))))=
          (iterateFrobeniusEquiv L p k) (g.val (v.symm ((a).symm i)) (v.symm ((a).symm j)))
      simp only [Equiv.symm_apply_apply]
    | true =>
      apply Units.ext
      ext i j
      change (iterateFrobeniusEquiv L p k) (g.inv ((a).symm (a (v.symm ((a).symm j))))
        ((a).symm (a (v.symm ((a).symm i)))))=
          (iterateFrobeniusEquiv L p k) (g.inv (v.symm ((a).symm j)) (v.symm ((a).symm i)))
      simp only [Equiv.symm_apply_apply]
  exact h V b

theorem projective_fixed : ProjectiveMatrixFrobeniusR7.action (Fin n) L
    (permutation F L p d n lam b k c hc) b (iterateFrobeniusEquiv L p k)
      (ProjGenLinGroup.mk (SourceUnitaryInverseDualParameterR7.primalMatrix F L d n lam))=
        ProjGenLinGroup.mk (SourceUnitaryInverseDualParameterR7.primalMatrix F L d n lam) := by
  rw [ProjectiveMatrixFrobeniusR7.action_mk]
  change ProjGenLinGroup.mk (WeightCentralizerFrobeniusPowerR6.ambient (Fin n) L
    (permutation F L p d n lam b k c hc) b (iterateFrobeniusEquiv L p k)
      (reindexGL F L d n lam (matrix L (inverseFrobenius F L) d n lam)))=_
  rw [matrix_square,ScalarLabelOptionalFieldR7.source_matrix,map_mul,map_mul]
  have hs := SourceParameterReindexR7.scalar S (Fin n) L a c.val⁻¹
  change reindexGL F L d n lam (GeneralLinearGroup.scalar S c.val⁻¹)=
    GeneralLinearGroup.scalar (Fin n) c.val⁻¹ at hs
  rw [hs,ProjGenLinGroup.mk_scalar,one_mul]
  rfl

def sourceAction : MulAut (sourceSpecial F L d n lam) :=
  MulAut.congr (sourceEquiv F L d n lam hn W hW).symm
    ((pairedAction F L p d n lam hn b k c hc).primalAction false)

theorem sourceAction_val (g : sourceSpecial F L d n lam) :
    (sourceAction F L p d n lam hn b k c hc g).val=
      ScalarLabelOptionalFieldR7.corrected L (inverseFrobenius F L) d n lam b (iterateFrobeniusEquiv L p k) c.val hc g.val := by
  change (reindexGL F L d n lam).symm
    (WeightCentralizerFrobeniusPowerR6.ambient (Fin n) L (permutation F L p d n lam b k c hc)
      b (iterateFrobeniusEquiv L p k) (reindexGL F L d n lam g.val))=_
  rw [matrix_square,MulEquiv.symm_apply_apply]

end Feit.SourceUnitaryOrbitPairedActionR7
