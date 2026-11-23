import Feit.SourceUnequalUnitaryBetaProjectorR6
import Feit.FullGreenUnitaryReindexR6
import Feit.CenteredUnitaryGreenFunctionalR6

/-! The same original unequal selected SU beta value is the actual two-alphabet
theta functional of its full-dual GU numerator. The original scalar element,
Gram isometry, embedding e, lambda and psi are unchanged. Ambient total1 is
derived by the previous module; no shifted value or functional premise is
introduced. Numerical evaluation of this functional remains a later step. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Feit.SourceUnequalUnitaryBetaFunctionalR6
open OrdinaryUniformRootCosetR6 FiniteSourceTwoColourTorusR6 SourceUnequalActualAdamsR6
open FiniteUnitaryEigenKernelProfilesR3 CenteredUnipotentCharacterValuesR2
open SourceUniformAllocationShapesR6 SourceUnequalUnitaryBetaProjectorR6
open OrdinaryUnequalSelectorCoordinatesR6 OrdinaryUnequalLengthsR6 CenteredUnitaryFiltrationR2
open CenteredUnitaryTransvectionsR3 CenteredUnitaryUnipotentGenerationR3
open CenteredUnitaryScalarCentralizerR3 CenteredUnitaryGreenFunctionalR6

variable
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (ht : HallLittlewoodSchurTriangularityR3.SchurTriangularityInput h)
  (hs : HallLittlewoodAlphabetStabilityR6.ZeroAdjoiningInput h)
  (hdual : FiniteDualJacobiTrudiInputR6.DualJacobiTrudiInput)
  (homega : FiniteSchurOmegaInputR6.PowerSumOmegaInput h hb ht)
  (hmon : SchurMonomialTriangularityInputR6.SchurMonomialTriangularityInput)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGU : FullGreenCharacterFormulaInputR4.UnitaryCharacterFormulaInput h hb hJordan)
  (hGUunip : GreenCharacterFormulaInputR3.UnitaryCharacterFormulaInput h hb hJordan)
  (hKostka : AllPartitionKostkaMultiplicityInputR3.UnitaryMultiplicityInput h hb hJordan)
  (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K=2) (e : K →ₐ[F] L)
  (p : ℕ) [Fact p.Prime] [CharP L p] [Algebra (ZMod p) F]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (k : ℕ) [NeZero k] (h2kp : (2*k).Coprime p) (lam : Lˣ)
  (a b : ℕ) (ha : 0<a) (hbpos : 0<b) (hab : b<a) (hstable : Stable (inverseFrobenius F L) k lam)

local instance : Finite (specialUnitarySubgroup F K hquad (lengths k a b)) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance
local instance : Finite (unitarySubgroup F K hquad (lengths k a b)) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

local notation "hp" => OrdinaryUnequalLengthsR6.lengths_pos k a b (NeZero.pos k)
local notation "label" => SourceUnequalActualAdamsR6.unitaryLabel F L p ψ k h2kp lam a b ha hbpos hstable
local notation "labelRaw" => cast (congrArg (FiniteTorusDualLabelsR3.UnitaryLabels F L)
  (Eq.symm (sum_lengths_rank k a b hab.le))) label

variable (x : normOneUnits F K hquad) (hx : x^k=1) (hxne : x≠1)
  (chi : Irr (specialUnitarySubgroup F K hquad (lengths k a b)))
  (hchi : characterInnerProduct
    (SourceUnitaryStaircaseIsotypicR3.eta F K hquad (lengths k a b) p :
      SourceUnitaryStaircaseIsotypicR3.upper F K hquad (lengths k a b) → ℂ)
    ((chi : _ → ℂ) ∘ (SourceUnitaryStaircaseIsotypicR3.upper F K hquad (lengths k a b)).subtype)=1)
  (hAbove : Irr.LiesAbove (specialUnitaryInclusion F K hquad (lengths k a b)) chi
    (originalXi h hb hJordan hGU F K L hquad e p ψ k h2kp lam a b ha hbpos hab hstable))

include ht hs hdual homega hmon hGUunip hKostka hAbove in
theorem original_beta_functional (input : ComplementConjugacyInputR3.PublishedInput) :
    SourceUnitaryStaircaseIsotypicR3.beta F K hquad (lengths k a b) p chi hchi
      (CenteredUnitaryScalarElementR5.lowerElement F K hquad (lengths k a b) (shortest a ha)
        hp x (by rw [shortest_length k a b ha hab]; exact hx) p) =
      coefficientFunctional F K hquad (lengths k a b) (shortest a ha) p x hp L e hJordan h hb
        (CenteredUnitaryTwoAlphabetExpressionR6.unitaryTwoVector F K hquad L e
          (∑s,lengths k a b s)
          (CenteredUnitaryTwoAlphabetExpressionR6.dimension_pos (lengths k a b) (shortest a ha) hp)
          x hxne labelRaw) := by
  rw [original_beta_etaH_formula h hb ht hs hdual homega hmon hJordan hGU hGUunip hKostka
    F K L hquad e p ψ k h2kp lam a b ha hbpos hab hstable x hx hxne chi hchi hAbove input]
  rw [twoAlphabet_etaH F K hquad (lengths k a b) (shortest a ha) p x hxne hp
    L e hJordan h hb labelRaw]
  congr 1
  congr 1
  funext u
  exact FullGreenUnitaryReindexR6.originalCharacter_apply F K L hquad e hJordan h hb hGU
    (lengths k a b) (rank k a b) (rank_pos ha hbpos) (sum_lengths_rank k a b hab.le) label
    (centralizerShifted F K hquad (lengths k a b) (shortest a ha) x hp u)

end Feit.SourceUnequalUnitaryBetaFunctionalR6
