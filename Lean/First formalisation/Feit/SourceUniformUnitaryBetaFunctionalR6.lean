import Feit.SourceUniformUnitaryBetaProjectorR6
import Feit.FullGreenUnitaryReindexR6
import Feit.CenteredUnitaryGreenFunctionalR6

/-! The same original selected SU beta value is the actual two-alphabet
theta functional of its full-dual GU numerator. The original scalar element,
Gram isometry, embedding e, lambda and psi are unchanged. Ambient total1 is
derived by the previous module; no shifted value or functional premise is
introduced. Numerical evaluation of this functional remains a later step. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Feit.SourceUniformUnitaryBetaFunctionalR6
open OrdinaryUniformRootCosetR6 OrdinaryUniformTorusLabelR6 OrdinaryUniformActualLabelsR6
open FiniteUnitaryEigenKernelProfilesR3 CenteredUnipotentCharacterValuesR2
open SourceUniformAllocationShapesR6 SourceUniformUnitaryBetaProjectorR6
open OrdinaryUniformSelectorCoordinatesR6 CenteredUnitaryFiltrationR2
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
  (k : ℕ) [NeZero k] (hkp : k.Coprime p) (lam : Lˣ)
  (a : ℕ) (ha : 0<a) (hstable : Stable (inverseFrobenius F L) k lam)

local instance : Finite (specialUnitarySubgroup F K hquad (uniformLengths k a)) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance
local instance : Finite (unitarySubgroup F K hquad (uniformLengths k a)) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

local notation "hp" => fun s : Fin a => Nat.mul_pos (NeZero.pos k) (Nat.sub_pos_of_lt (Fin.isLt s))
local notation "label" => unitaryDualLabel F L p ψ k hkp lam a ha hstable
local notation "labelRaw" => cast (congrArg (FiniteTorusDualLabelsR3.UnitaryLabels F L)
  (Eq.symm (sum_lengths_rank k a))) label

variable (x : normOneUnits F K hquad) (hx : x^k=1) (hxne : x≠1)
  (chi : Irr (specialUnitarySubgroup F K hquad (uniformLengths k a)))
  (hchi : characterInnerProduct
    (SourceUnitaryStaircaseIsotypicR3.eta F K hquad (uniformLengths k a) p :
      SourceUnitaryStaircaseIsotypicR3.upper F K hquad (uniformLengths k a) → ℂ)
    ((chi : _ → ℂ) ∘ (SourceUnitaryStaircaseIsotypicR3.upper F K hquad (uniformLengths k a)).subtype)=1)
  (hAbove : Irr.LiesAbove (specialUnitaryInclusion F K hquad (uniformLengths k a)) chi
    (originalXi h hb hJordan hGU F K L hquad e p ψ k hkp lam a ha hstable))

include ht hs hdual homega hmon hGUunip hKostka hAbove in
theorem original_beta_functional (input : ComplementConjugacyInputR3.PublishedInput) :
    SourceUnitaryStaircaseIsotypicR3.beta F K hquad (uniformLengths k a) p chi hchi
      (CenteredUnitaryScalarElementR5.lowerElement F K hquad (uniformLengths k a) (shortest a ha)
        hp x (by rw [shortest_length k a ha]; exact hx) p) =
      coefficientFunctional F K hquad (uniformLengths k a) (shortest a ha) p x hp L e hJordan h hb
        (CenteredUnitaryTwoAlphabetExpressionR6.unitaryTwoVector F K hquad L e
          (∑s,uniformLengths k a s)
          (CenteredUnitaryTwoAlphabetExpressionR6.dimension_pos (uniformLengths k a) (shortest a ha) hp)
          x hxne labelRaw) := by
  rw [original_beta_etaH_formula h hb ht hs hdual homega hmon hJordan hGU hGUunip hKostka
    F K L hquad e p ψ k hkp lam a ha hstable x hx hxne chi hchi hAbove input]
  rw [twoAlphabet_etaH F K hquad (uniformLengths k a) (shortest a ha) p x hxne hp
    L e hJordan h hb labelRaw]
  congr 1
  congr 1
  funext u
  exact FullGreenUnitaryReindexR6.originalCharacter_apply F K L hquad e hJordan h hb hGU
    (uniformLengths k a) (rank k a) (rank_pos ha) (sum_lengths_rank k a) label
    (centralizerShifted F K hquad (uniformLengths k a) (shortest a ha) x hp u)

end Feit.SourceUniformUnitaryBetaFunctionalR6
