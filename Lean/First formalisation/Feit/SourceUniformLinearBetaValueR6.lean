import Feit.SourceUniformLinearNumeratorVectorR6
import Feit.SourceUniformLinearScalarFunctionalR6
import Feit.SourceUniformSupportFieldR6

/-! The literal original selected uniform GL beta value on the shortest
string scalar is its actual etaH degree times the original same-psi support
weight. The original full-dual Green character, total eta multiplicity one,
actual tensor theta functional, chosen omega coefficient and remaining
allocation sum are joined here. No scalar value, polynomial comparison or
total multiplicity is supplied as an extra hypothesis. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Feit.SourceUniformLinearBetaValueR6
open OrdinaryUniformRootCosetR6 OrdinaryUniformTorusLabelR6 OrdinaryUniformActualLabelsR6
open FiniteMatrixPrimaryOrbitsR3 CenteredUnipotentCharacterValuesR2
open SourceUniformAllocationShapesR6 CenteredJordanSumR2
open SourceUniformLinearBetaProjectorR6 OrdinaryUniformSelectorCoordinatesR6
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
  (k : ℕ) [NeZero k] (hkp : k.Coprime p) (lam : Lˣ)
  (a : ℕ) (ha : 0 < a) (hstable : Stable (scalarFrobenius F L) k lam)
  (x : Fˣ) (hx : x ^ k = 1) (hxne : x ≠ 1)
  (chi : Irr (Matrix.SpecialLinearGroup (Index (uniformLengths k a)) F))
  (hchi : characterInnerProduct
    (SourceLinearStaircaseIsotypicR3.eta F (uniformLengths k a) p :
      SourceLinearStaircaseIsotypicR3.upper F (uniformLengths k a) → ℂ)
    ((chi : _ → ℂ) ∘ (SourceLinearStaircaseIsotypicR3.upper F (uniformLengths k a)).subtype) = 1)
  (hAbove : Irr.LiesAbove Matrix.SpecialLinearGroup.toGL chi
    (originalXi h hb hJordan hGL F L p ψ k hkp lam a ha hstable))

include ht hs hdual homega hmon hGLunip hKostka hxne hAbove in
theorem original_beta_value (ha2 : 2 ≤ a) (input : ComplementConjugacyInputR3.PublishedInput) :
    SourceLinearStaircaseIsotypicR3.beta F (uniformLengths k a) p chi hchi
      (CenteredLinearScalarElementR5.lowerElement F (uniformLengths k a) (shortest a ha) p x
        (by rw [shortest_length k a ha]; exact hx)) =
      ((etaH F (uniformLengths k a) (shortest a ha) p x hxne).degree : ℂ) *
        SourceUniformSupportFieldR6.linearSupportWeight F L p ψ k hkp lam a ha hstable
          (DeterminantScalarTorusR5.linearUnitsEquiv F L x) := by
  rw [SourceUniformLinearBetaFunctionalR6.original_beta_functional
    h hb ht hs hdual homega hmon hJordan hGL hGLunip hKostka
    F L p ψ k hkp lam a ha hstable x hx hxne chi hchi hAbove input]
  rw [SourceUniformLinearNumeratorVectorR6.original_twoVector_eq_numeratorVector
    F L p ψ k hkp lam a ha hstable x hxne ha2]
  let label := linearDualLabel F L p ψ k hkp lam a ha hstable
  let w := supportDegree (scalarFrobenius F L) (commonLevel (rank k a)) (rank k a) label
  let c := fun o : Support (scalarFrobenius F L) (commonLevel (rank k a)) (rank k a) label =>
    orbitWeight L (scalarFrobenius F L) (Nat.card F : ℤ)
      (fun y => by simpa only [zpow_natCast] using linear_apply F L y)
      (linear_power_conditions F) (commonLevel (rank k a)) (commonLevel_pos _) (rank k a)
      (DeterminantScalarTorusR5.linearUnitsEquiv F L x) o.val
  have hdim := FullGreenLinearReindexR6.centered_card
    (uniformLengths k a) (rank k a) (sum_lengths_rank k a)
  exact SourceUniformLinearScalarFunctionalR6.formalProduct_functional
    F L k a (NeZero.pos k) ha ha2
    (SourceUniformLinearBetaFunctionalR6.dimension_pos k a ha) hJordan x hxne w c
    (SourceUniformDualSupportR6.linear_support_degree F L p ψ k hkp lam a ha hstable)
    (supportDegree_pos (scalarFrobenius F L) (commonLevel (rank k a)) (rank k a) label)
    hdim.symm.le
    (SourceUniformLinearNumeratorVectorR6.formal_weighted F L p ψ k hkp lam a ha hstable
      _ hdim (DeterminantScalarTorusR5.linearUnitsEquiv F L x))
    h hb ht homega hmon p hs hdual hGLunip hKostka

end Feit.SourceUniformLinearBetaValueR6
