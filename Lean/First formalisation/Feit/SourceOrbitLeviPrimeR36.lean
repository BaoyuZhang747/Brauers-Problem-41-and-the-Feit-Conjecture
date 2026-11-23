import Feit.SourceSpecialWordDiagonalR8
import Feit.SpecialLinearLeviPrimeWordR8

/-! The determinant-adjusted original word restricts to its SAME orbit Levi.
The retained diagonal and permutation identities supply the lower map;
neither the lower action nor its covariance is an external premise. -/
noncomputable section
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
open CategoryTheory AlgebraicGeometry Matrix
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace Feit.SourceOrbitLeviPrimeR36
open FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open MatrixPermutationConjugationR3 FiniteFieldFixedMatricesR3
open SpecialLinearCentralizerSchemeR6 SpecialLinearConjugateAmbientSchemeR8
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]

namespace Linear
variable (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n) (hn : 0 < n)
  (hLang : FiniteClassicalLangStatementR6.LinearStatement F L)
  (b : Bool) (k : ℕ) (c : fixedTorus (scalarFrobenius F L) 1)
  (hc : ∀ x, weight L (scalarFrobenius F L) d n lam
    (c.val * ScalarLabelOptionalFieldR7.unitAction L b (iterateFrobeniusEquiv L p k) x) =
      weight L (scalarFrobenius F L) d n lam x)
local notation "C0" => SourceLinearLangChoiceR6.conjugator F L d n lam hn hLang
local notation "g" => SourceLinearWholeWordRecognitionR8.inner F L p d n lam hn b k c hc hLang
local notation "Y" => unitEmbedding (algebraMap F L)
  (SpecialLinearGroup.toGL (SourceLinearFixedDiagonalAdjustmentR8.specialLeft F L d n lam hn hLang g))
local notation "D" => SourceSpecialWordMatrixR8.Linear.diagonalMatrix F L p d n lam hn hLang b k c hc
local notation "v" => SourceLinearOrbitPairedActionR7.permutation F L p d n lam b k c hc
local notation "W" => ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam
local notation "w" => W ∘ (SourceLinearFixedReindexR6.indexEquiv F L d n lam).symm

theorem source_matrix_equation :
    Y * permutationUnit L (1 : Equiv.Perm (Fin n)) *
      StandardUnitaryMatrixActionsR7.matrixAction L (iterateFrobeniusEquiv L p k) b C0 =
        C0 * D * permutationUnit L v := by
  have hp : permutationUnit L (1 : Equiv.Perm (Fin n)) = 1 :=
    map_one ((Matrix.permMatrixHom (R := L) (n := Fin n)).toHomUnits)
  rw [hp, mul_one, SourceSpecialWordMatrixR8.Linear.specialLeft_embedding
    F L p d n lam hn hLang b k c hc]
  group

def lowerWord : End (specialGroup L (Fin n) w) :=
  SpecialLinearLeviPrimeWordR8.lowerWord L (Fin n) p k b 1 v Y C0 D
    (source_matrix_equation F L p d n lam hn hLang b k c hc) w
    (SourceSpecialWordDiagonalR8.Linear.diagonalMatrix_mem F L p d n lam hn hLang b k c hc w)
    (SourceLinearOrbitPairedActionR7.permutation_fibers F L p d n lam hn b k c hc)

theorem lowerWord_square :
    lowerWord F L p d n lam hn hLang b k c hc ≫ inclusion L (Fin n) w C0 =
      inclusion L (Fin n) w C0 ≫ SpecialLinearCorrectedPrimeSchemeR8.morphism L (Fin n) p k b 1 Y :=
  SpecialLinearLeviPrimeWordR8.lowerWord_square L (Fin n) p k b 1 v Y C0 D
    (source_matrix_equation F L p d n lam hn hLang b k c hc) w
    (SourceSpecialWordDiagonalR8.Linear.diagonalMatrix_mem F L p d n lam hn hLang b k c hc w)
    (SourceLinearOrbitPairedActionR7.permutation_fibers F L p d n lam hn b k c hc)
end Linear

namespace Unitary
variable (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n) (hn : 0 < n)
  (hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L)
  (K : Type) [Field K] [Algebra F K] (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
  (b : Bool) (k : ℕ) (c : fixedTorus (inverseFrobenius F L) 1)
  (hc : ∀ x, weight L (inverseFrobenius F L) d n lam
    (c.val * ScalarLabelOptionalFieldR7.unitAction L b (iterateFrobeniusEquiv L p k) x) =
      weight L (inverseFrobenius F L) d n lam x)
local notation "C0" => SourceUnitaryLangDescentR6.solution F L d n lam hn hLang
local notation "g" => SourceUnitaryWholeWordRecognitionR8.inner F L p d n lam hn b k c hc hLang K hquad e
local notation "Y" => unitEmbedding e.toRingHom
  ((SourceUnitaryFixedDiagonalAdjustmentR8.specialLeft F L d n lam hn hLang K hquad e g).val)
local notation "D" => SourceSpecialWordMatrixR8.Unitary.diagonalMatrix F L p d n lam hn hLang K hquad e b k c hc
local notation "v" => SourceUnitaryOrbitPairedActionR7.permutation F L p d n lam b k c hc
local notation "W" => ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam
local notation "w" => W ∘ (SourceUnitaryFixedReindexR6.indexEquiv F L d n lam).symm

theorem source_matrix_equation :
    Y * permutationUnit L (1 : Equiv.Perm (Fin n)) *
      StandardUnitaryMatrixActionsR7.matrixAction L (iterateFrobeniusEquiv L p k) b C0 =
        C0 * D * permutationUnit L v := by
  have hp : permutationUnit L (1 : Equiv.Perm (Fin n)) = 1 :=
    map_one ((Matrix.permMatrixHom (R := L) (n := Fin n)).toHomUnits)
  rw [hp, mul_one, SourceSpecialWordMatrixR8.Unitary.specialLeft_embedding
    F L p d n lam hn hLang K hquad e b k c hc]
  group

def lowerWord : End (specialGroup L (Fin n) w) :=
  SpecialLinearLeviPrimeWordR8.lowerWord L (Fin n) p k b 1 v Y C0 D
    (source_matrix_equation F L p d n lam hn hLang K hquad e b k c hc) w
    (SourceSpecialWordDiagonalR8.Unitary.diagonalMatrix_mem F L p d n lam hn hLang K hquad e b k c hc w)
    (SourceUnitaryOrbitPairedActionR7.permutation_fibers F L p d n lam hn b k c hc)

theorem lowerWord_square :
    lowerWord F L p d n lam hn hLang K hquad e b k c hc ≫ inclusion L (Fin n) w C0 =
      inclusion L (Fin n) w C0 ≫ SpecialLinearCorrectedPrimeSchemeR8.morphism L (Fin n) p k b 1 Y :=
  SpecialLinearLeviPrimeWordR8.lowerWord_square L (Fin n) p k b 1 v Y C0 D
    (source_matrix_equation F L p d n lam hn hLang K hquad e b k c hc) w
    (SourceSpecialWordDiagonalR8.Unitary.diagonalMatrix_mem F L p d n lam hn hLang K hquad e b k c hc w)
    (SourceUnitaryOrbitPairedActionR7.permutation_fibers F L p d n lam hn b k c hc)
end Unitary
end Feit.SourceOrbitLeviPrimeR36
