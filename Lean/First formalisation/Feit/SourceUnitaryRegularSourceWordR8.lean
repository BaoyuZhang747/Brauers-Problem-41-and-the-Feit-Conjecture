import Feit.SourceUnitaryWholeWordRecognitionR8
import Feit.StandardUnitaryRegularWordR8

/-! Literal SAME-source preferred words and their left regular compensations
in the genuine finite semilinear extension. Exact source recognition is
derived, not supplied as a covariance premise. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUnitaryRegularSourceWordR8
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open SourceUnitaryConcretePrimalR7 FiniteFieldFixedMatricesR3
open StandardUnitaryMatrixActionsR7 SourceOptionalWordMatrixR8
open ClassicalBlockRationalDLInterfaceR7 MatrixPermutationConjugationR3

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
  (hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L)
variable (K : Type) [Field K] [Algebra F K] (hquad : Module.finrank F K=2) (e : K →ₐ[F] L)

variable [Algebra (ZMod p) K] (f : ℕ)

def sourceWord : StandardUnitaryRegularExtensionR8.Extension F K hquad n p :=
  StandardUnitaryRegularWordR8.word F K hquad n p (SourceUnitaryWholeWordRecognitionR8.inner F L p d n lam hn b k c hc hLang K hquad e) f (if b then 1 else 0) k

def compensated (l : standardGU F K hquad n) : StandardUnitaryRegularExtensionR8.Extension F K hquad n p :=
  StandardUnitaryRegularExtensionR8.regular F K hquad n p l*sourceWord F L p d n lam hn b k c hc hLang K hquad e f

theorem action_orbit (hq : Nat.card F=p^f) :
    StandardUnitaryRegularExtensionR8.action F K hquad n p (sourceWord F L p d n lam hn b k c hc hLang K hquad e f)=SourceUnitaryOrbitPairedLowerActionsR7.standardAction F L p d n lam hn b k c hc hLang K hquad e := by
  rw [sourceWord,StandardUnitaryRegularWordR8.action_word F K hquad n p (SourceUnitaryWholeWordRecognitionR8.inner F L p d n lam hn b k c hc hLang K hquad e) f hq ]
  have hr := SourceUnitaryWholeWordRecognitionR8.orbit_recognition F L p d n lam hn b k c hc hLang K hquad e (UnitaryPrimeWordEmbeddingR7.primeRing F K hquad p k) (UnitaryPrimeWordEmbeddingR7.primeRing_extension F K hquad p L e k)
  rw [SourceOptionalWordActionR8.unitary_primeWord F K hquad p n b k] at hr
  cases b <;> simpa only [Bool.false_eq_true,if_false,if_true,pow_zero,pow_one] using hr.symm

theorem action_mixed (hq : Nat.card F=p^f) (z : fixedTorus (inverseFrobenius F L) 1)
    (hgraph : ∀x,weight L (inverseFrobenius F L) d n lam (z.val*x⁻¹)=weight L (inverseFrobenius F L) d n lam x) :
    StandardUnitaryRegularExtensionR8.action F K hquad n p (sourceWord F L p d n lam hn b k c hc hLang K hquad e f)=SourceUnitaryMixedPairedLowerActionsR7.standardAction F L p d n lam hn z hgraph b k c hc hLang K hquad e := by
  rw [sourceWord,StandardUnitaryRegularWordR8.action_word F K hquad n p (SourceUnitaryWholeWordRecognitionR8.inner F L p d n lam hn b k c hc hLang K hquad e) f hq ]
  have hr := SourceUnitaryWholeWordRecognitionR8.mixed_recognition F L p d n lam hn b k c hc hLang K hquad e (UnitaryPrimeWordEmbeddingR7.primeRing F K hquad p k) (UnitaryPrimeWordEmbeddingR7.primeRing_extension F K hquad p L e k) z hgraph
  rw [SourceOptionalWordActionR8.unitary_primeWord F K hquad p n b k] at hr
  cases b <;> simpa only [Bool.false_eq_true,if_false,if_true,pow_zero,pow_one] using hr.symm

theorem action_regular (l : standardGU F K hquad n) :
    StandardUnitaryRegularExtensionR8.action F K hquad n p (StandardUnitaryRegularExtensionR8.regular F K hquad n p l)=StandardSpecialUnitaryAutomorphismsR3.conjugation F K hquad n l := by
  change StandardSpecialUnitaryAutomorphismsR3.conjugation F K hquad n l*
    StandardUnitaryRegularActionR8.specialAction F K hquad n p 1= _
  rw [map_one,mul_one]

theorem action_compensated_orbit (hq : Nat.card F=p^f) (l : standardGU F K hquad n) :
    StandardUnitaryRegularExtensionR8.action F K hquad n p (compensated F L p d n lam hn b k c hc hLang K hquad e f l)=StandardSpecialUnitaryAutomorphismsR3.conjugation F K hquad n l*(SourceUnitaryOrbitPairedLowerActionsR7.standardAction F L p d n lam hn b k c hc hLang K hquad e) := by
  rw [compensated,map_mul,action_regular,action_orbit F L p d n lam hn b k c hc hLang K hquad e f hq]

theorem action_compensated_mixed (hq : Nat.card F=p^f) (z : fixedTorus (inverseFrobenius F L) 1)
    (hgraph : ∀x,weight L (inverseFrobenius F L) d n lam (z.val*x⁻¹)=weight L (inverseFrobenius F L) d n lam x)
    (l : standardGU F K hquad n) :
    StandardUnitaryRegularExtensionR8.action F K hquad n p (compensated F L p d n lam hn b k c hc hLang K hquad e f l)=StandardSpecialUnitaryAutomorphismsR3.conjugation F K hquad n l*(SourceUnitaryMixedPairedLowerActionsR7.standardAction F L p d n lam hn z hgraph b k c hc hLang K hquad e) := by
  rw [compensated,map_mul,action_regular,action_mixed F L p d n lam hn b k c hc hLang K hquad e f hq z hgraph]

end Feit.SourceUnitaryRegularSourceWordR8
