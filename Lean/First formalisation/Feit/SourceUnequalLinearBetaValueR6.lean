import Feit.SourceUnequalLinearBetaFunctionalR6
import Feit.SourceUnequalLinearNumeratorVectorR6
import Feit.SourceUnequalLinearScalarFunctionalR6
import Feit.SourceUnequalActualScalarR6

/-! The literal original selected unequal GL beta value on the shortest
string scalar is its actual etaH degree times the original same-psi larger-colour support
weight. The original full-dual Green character, total eta multiplicity one,
actual tensor theta functional, chosen omega coefficient and remaining
allocation sum are joined here. No scalar value, polynomial comparison or
total multiplicity is supplied as an extra hypothesis. The source's odd-q
and p-coprime-k assumptions derive 2k-coprimality. For k=1 there is no x
with x^k=1 and x!=1; this is the nonidentity value endpoint only. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Feit.SourceUnequalLinearBetaValueR6
open OrdinaryUniformRootCosetR6 FiniteSourceTwoColourTorusR6 SourceUnequalActualAdamsR6
open FiniteMatrixPrimaryOrbitsR3 CenteredUnipotentCharacterValuesR2
open SourceUniformAllocationShapesR6 CenteredJordanSumR2
open SourceUnequalLinearBetaProjectorR6 OrdinaryUnequalSelectorCoordinatesR6 OrdinaryUnequalLengthsR6
open CenteredScalarCentralizerHeisenbergR6 CenteredScalarGreenFunctionalR6
open FiniteTorusDualLabelsR3 FiniteDualSupportAdamsR6 FiniteDualScalarExpressionsR6
open FiniteDualOrbitPowersR3 FiniteFrobeniusPowerTransformR3

variable
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (ht : HallLittlewoodSchurTriangularityR3.SchurTriangularityInput h)
  (hs : HallLittlewoodAlphabetStabilityR6.ZeroAdjoiningInput h)
  (hdual : FiniteDualJacobiTrudiInputR6.DualJacobiTrudiInput)
  (homega : FiniteSchurOmegaInputR6.PowerSumOmegaInput h hb ht)
  (hmon : SchurMonomialTriangularityInputR6.SchurMonomialTriangularityInput)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGL : FullGreenCharacterFormulaInputR4.LinearCharacterFormulaInput h hb hJordan)
  (hGLunip : GreenCharacterFormulaInputR3.LinearCharacterFormulaInput h hb hJordan)
  (hKostka : AllPartitionKostkaMultiplicityInputR3.LinearMultiplicityInput h hb hJordan)
  (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p] [Algebra (ZMod p) F]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (k : ℕ) [NeZero k] (hkp : k.Coprime p) (hq : Odd (Nat.card F)) (lam : Lˣ)
  (a b : ℕ) (ha : 0 < a) (hbpos : 0<b) (hab : b<a) (hstable : Stable (scalarFrobenius F L) k lam)

local notation "h2kp" => SourceUnequalFieldParametersR6.two_mul_coprime F hq L p k hkp

variable (x : Fˣ) (hx : x ^ k = 1) (hxne : x ≠ 1)
  (chi : Irr (Matrix.SpecialLinearGroup (Index (lengths k a b)) F))
  (hchi : characterInnerProduct
    (SourceLinearStaircaseIsotypicR3.eta F (lengths k a b) p :
      SourceLinearStaircaseIsotypicR3.upper F (lengths k a b) → ℂ)
    ((chi : _ → ℂ) ∘ (SourceLinearStaircaseIsotypicR3.upper F (lengths k a b)).subtype) = 1)
  (hAbove : Irr.LiesAbove Matrix.SpecialLinearGroup.toGL chi
    (originalXi h hb hJordan hGL F L p ψ k
      (SourceUnequalFieldParametersR6.two_mul_coprime F hq L p k hkp)
      lam a b ha hbpos hab hstable))

include ht hs hdual homega hmon hGLunip hKostka hxne hAbove in
theorem original_beta_value (input : ComplementConjugacyInputR3.PublishedInput) :
    SourceLinearStaircaseIsotypicR3.beta F (lengths k a b) p chi hchi
      (CenteredLinearScalarElementR5.lowerElement F (lengths k a b) (shortest a ha) p x
        (by rw [shortest_length k a b ha hab]; exact hx)) =
      ((etaH F (lengths k a b) (shortest a ha) p x hxne).degree : ℂ) *
        SourceUnequalActualScalarR6.linearWeight F L p ψ k hkp hq lam a b ha hbpos hstable
          (DeterminantScalarTorusR5.linearUnitsEquiv F L x) := by
  rw [SourceUnequalLinearBetaFunctionalR6.original_beta_functional
    h hb ht hs hdual homega hmon hJordan hGL hGLunip hKostka
    F L p ψ k h2kp lam a b ha hbpos hab hstable x hx hxne chi hchi hAbove input]
  rw [SourceUnequalLinearNumeratorVectorR6.original_twoVector_eq_numeratorVector
    F L p ψ k h2kp lam a b ha hbpos hstable x hxne hab]
  let ll := SourceUnequalActualAdamsR6.linearLabel F L p ψ k h2kp lam a b ha hbpos hstable
  let c := fun o : Support (scalarFrobenius F L) (commonLevel (rank k a b)) (rank k a b) ll =>
    orbitWeight L (scalarFrobenius F L) (Nat.card F : ℤ)
      (ActualSourceScalarLabelsR5.linear_power F L) (linear_power_conditions F)
      (commonLevel (rank k a b)) (commonLevel_pos _) (rank k a b)
      (DeterminantScalarTorusR5.linearUnitsEquiv F L x) o.val
  have hdim := FullGreenLinearReindexR6.centered_card
    (lengths k a b) (rank k a b) (sum_lengths_rank k a b hab.le)
  exact SourceUnequalLinearScalarFunctionalR6.formalProduct_functional
    F L p ψ (scalarFrobenius F L) (Nat.card F : ℤ)
    (ActualSourceScalarLabelsR5.linear_power F L) (ActualSourceScalarLabelsR5.linear_cast_zero F L)
    k h2kp lam hstable a b ha hbpos hab
    (SourceUnequalLinearBetaFunctionalR6.dimension_pos k a b ha hbpos hab) hJordan x hxne
    hdim.symm.le c
    (SourceUnequalLinearNumeratorVectorR6.formal_weighted F L p ψ k h2kp lam a b ha hbpos hstable
      _ hdim (DeterminantScalarTorusR5.linearUnitsEquiv F L x))
    h hb ht homega hmon hs hdual hGLunip hKostka

end Feit.SourceUnequalLinearBetaValueR6
