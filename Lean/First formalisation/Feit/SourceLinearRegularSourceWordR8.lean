import Feit.SourceLinearWholeWordRecognitionR8
import Feit.StandardLinearRegularWordR8

/-! Literal SAME-source preferred words and their left regular compensations
in the genuine finite semilinear extension. Exact source recognition is
derived, not supplied as a covariance premise. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceLinearRegularSourceWordR8
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open SourceLinearConcretePrimalR7 FiniteFieldFixedMatricesR3
open StandardUnitaryMatrixActionsR7 SourceOptionalWordMatrixR8
open ClassicalBlockRationalDLInterfaceR7 MatrixPermutationConjugationR3

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n) (hn : 0<n)
  (b : Bool) (k : ℕ) (c : fixedTorus (scalarFrobenius F L) 1)
  (hc : ∀x,weight L (scalarFrobenius F L) d n lam
    (c.val*ScalarLabelOptionalFieldR7.unitAction L b (iterateFrobeniusEquiv L p k) x)=
      weight L (scalarFrobenius F L) d n lam x)
  (hLang : FiniteClassicalLangStatementR6.LinearStatement F L)


variable [Algebra (ZMod p) F]

def sourceWord : StandardLinearRegularExtensionR8.Extension F n p :=
  StandardLinearRegularWordR8.word F n p (SourceLinearWholeWordRecognitionR8.inner F L p d n lam hn b k c hc hLang) (if b then 1 else 0) k

def compensated (l : GeneralLinearGroup (Fin n) F) : StandardLinearRegularExtensionR8.Extension F n p :=
  StandardLinearRegularExtensionR8.regular F n p l*sourceWord F L p d n lam hn b k c hc hLang

theorem action_orbit :
    StandardLinearRegularExtensionR8.action F n p (sourceWord F L p d n lam hn b k c hc hLang)=SourceLinearOrbitPairedLowerActionsR7.standardAction F L p d n lam hn b k c hc hLang := by
  rw [sourceWord,StandardLinearRegularWordR8.action_word F n p (SourceLinearWholeWordRecognitionR8.inner F L p d n lam hn b k c hc hLang) ]
  have hr := SourceLinearWholeWordRecognitionR8.orbit_recognition F L p d n lam hn b k c hc hLang (SourceOptionalWordActionR8.linearPrimeRing F p k) (SourceOptionalWordActionR8.linearPrimeRing_extension F L p k)
  rw [SourceOptionalWordActionR8.linear_primeWord F p n b k] at hr
  cases b <;> simpa only [Bool.false_eq_true,if_false,if_true,pow_zero,pow_one] using hr.symm

theorem action_mixed (z : fixedTorus (scalarFrobenius F L) 1)
    (hgraph : ∀x,weight L (scalarFrobenius F L) d n lam (z.val*x⁻¹)=weight L (scalarFrobenius F L) d n lam x) :
    StandardLinearRegularExtensionR8.action F n p (sourceWord F L p d n lam hn b k c hc hLang)=SourceLinearMixedPairedLowerActionsR7.standardAction F L p d n lam hn z hgraph b k c hc hLang := by
  rw [sourceWord,StandardLinearRegularWordR8.action_word F n p (SourceLinearWholeWordRecognitionR8.inner F L p d n lam hn b k c hc hLang) ]
  have hr := SourceLinearWholeWordRecognitionR8.mixed_recognition F L p d n lam hn b k c hc hLang (SourceOptionalWordActionR8.linearPrimeRing F p k) (SourceOptionalWordActionR8.linearPrimeRing_extension F L p k) z hgraph
  rw [SourceOptionalWordActionR8.linear_primeWord F p n b k] at hr
  cases b <;> simpa only [Bool.false_eq_true,if_false,if_true,pow_zero,pow_one] using hr.symm

theorem action_regular (l : GeneralLinearGroup (Fin n) F) :
    StandardLinearRegularExtensionR8.action F n p (StandardLinearRegularExtensionR8.regular F n p l)=LinearMatrixConjugationR3.specialLinear l := by
  change LinearMatrixConjugationR3.specialLinear l*
    StandardLinearGraphFieldOuterR7.productAction F (Fin n) p 1= _
  rw [map_one,mul_one]

theorem action_compensated_orbit (l : GeneralLinearGroup (Fin n) F) :
    StandardLinearRegularExtensionR8.action F n p (compensated F L p d n lam hn b k c hc hLang l)=LinearMatrixConjugationR3.specialLinear l*(SourceLinearOrbitPairedLowerActionsR7.standardAction F L p d n lam hn b k c hc hLang) := by
  rw [compensated,map_mul,action_regular,action_orbit F L p d n lam hn b k c hc hLang ]

theorem action_compensated_mixed (z : fixedTorus (scalarFrobenius F L) 1)
    (hgraph : ∀x,weight L (scalarFrobenius F L) d n lam (z.val*x⁻¹)=weight L (scalarFrobenius F L) d n lam x)
    (l : GeneralLinearGroup (Fin n) F) :
    StandardLinearRegularExtensionR8.action F n p (compensated F L p d n lam hn b k c hc hLang l)=LinearMatrixConjugationR3.specialLinear l*(SourceLinearMixedPairedLowerActionsR7.standardAction F L p d n lam hn z hgraph b k c hc hLang) := by
  rw [compensated,map_mul,action_regular,action_mixed F L p d n lam hn b k c hc hLang z hgraph]

end Feit.SourceLinearRegularSourceWordR8
