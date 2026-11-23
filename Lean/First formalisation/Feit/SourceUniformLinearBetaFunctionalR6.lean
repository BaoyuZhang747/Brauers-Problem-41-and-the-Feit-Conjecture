import Feit.SourceUniformLinearBetaProjectorR6
import Feit.FullGreenLinearReindexR6
import Feit.CenteredScalarGreenFunctionalR6

/-! The actual original selected beta value is precisely the genuine
two-alphabet theta coefficient functional of the original full-dual
numerator. The original canonical character is compared to the raw Green
value by the proved matrix reindexing theorem. Ambient total1 is derived.
No polynomial evaluation, beta value or shifted-pairing equality is assumed. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Feit.SourceUniformLinearBetaFunctionalR6
open OrdinaryUniformRootCosetR6 OrdinaryUniformTorusLabelR6 OrdinaryUniformActualLabelsR6
open FiniteMatrixPrimaryOrbitsR3 CenteredUnipotentCharacterValuesR2
open SourceUniformAllocationShapesR6 CenteredJordanSumR2
open SourceUniformLinearBetaProjectorR6 OrdinaryUniformSelectorCoordinatesR6
open CenteredScalarCentralizerHeisenbergR6 CenteredScalarGreenFunctionalR6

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

local notation "D" => Fintype.card (Index (uniformLengths k a))
local notation "label" => linearDualLabel F L p ψ k hkp lam a ha hstable
local notation "labelRaw" => cast (congrArg (FiniteTorusDualLabelsR3.LinearLabels F L)
  (Eq.symm (FullGreenLinearReindexR6.centered_card (uniformLengths k a) (rank k a) (sum_lengths_rank k a)))) label

include ha in
theorem dimension_pos : 0 < D := by
  rw [FullGreenLinearReindexR6.centered_card (uniformLengths k a) (rank k a) (sum_lengths_rank k a)]
  exact rank_pos ha

variable (x : Fˣ) (hx : x ^ k = 1) (hxne : x ≠ 1)
  (chi : Irr (Matrix.SpecialLinearGroup (Index (uniformLengths k a)) F))
  (hchi : characterInnerProduct
    (SourceLinearStaircaseIsotypicR3.eta F (uniformLengths k a) p :
      SourceLinearStaircaseIsotypicR3.upper F (uniformLengths k a) → ℂ)
    ((chi : _ → ℂ) ∘ (SourceLinearStaircaseIsotypicR3.upper F (uniformLengths k a)).subtype) = 1)
  (hAbove : Irr.LiesAbove Matrix.SpecialLinearGroup.toGL chi
    (originalXi h hb hJordan hGL F L p ψ k hkp lam a ha hstable))

include ht hs hdual homega hmon hGLunip hKostka hxne hAbove in
theorem original_beta_functional (input : ComplementConjugacyInputR3.PublishedInput) :
    SourceLinearStaircaseIsotypicR3.beta F (uniformLengths k a) p chi hchi
      (CenteredLinearScalarElementR5.lowerElement F (uniformLengths k a) (shortest a ha) p x
        (by rw [shortest_length k a ha]; exact hx)) =
      coefficientFunctional F (uniformLengths k a) (shortest a ha) p x L hJordan h hb
        (CenteredScalarTwoAlphabetExpressionR6.linearTwoVector F L D (dimension_pos k a ha)
          x hxne labelRaw) := by
  rw [original_beta_etaH_formula h hb ht hs hdual homega hmon hJordan hGL hGLunip hKostka
    F L p ψ k hkp lam a ha hstable x hx hxne chi hchi hAbove input]
  rw [twoAlphabet_etaH F (uniformLengths k a) (shortest a ha) p x hxne L hJordan h hb
    (dimension_pos k a ha) labelRaw]
  congr 1
  congr 1
  funext u
  exact FullGreenLinearReindexR6.originalCharacter_apply F L hJordan h hb hGL
    (uniformLengths k a) (rank k a) (rank_pos ha) (sum_lengths_rank k a) label
    (CenteredLinearScalarElementR5.scalarHom F (uniformLengths k a) (shortest a ha) x * u.val.val)

end Feit.SourceUniformLinearBetaFunctionalR6
