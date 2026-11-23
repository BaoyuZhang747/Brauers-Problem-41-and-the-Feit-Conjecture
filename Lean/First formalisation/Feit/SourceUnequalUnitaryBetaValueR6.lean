import Feit.SourceUnequalUnitaryBetaFunctionalR6
import Feit.SourceUnequalUnitaryNumeratorVectorR6
import Feit.SourceUnequalUnitaryScalarFunctionalR6
import Feit.SourceUnequalUnitaryFiberSignR6
import Feit.SourceUnequalActualScalarR6

/-! The literal original selected unequal SU beta value is its actual etaH
degree times a derived nonzero rational unitary sign and the original
same-psi support product. The raw full-dual vector, actual scalar tensor
functional, chosen omega coefficient and remaining allocation are joined.
No target value, functional equality or total multiplicity is a premise.
Odd-q and p-coprime-k give the actual 2k-coprimality. The k=1 nonidentity
branch is empty; no nonidentity scalar witness is asserted here. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Feit.SourceUnequalUnitaryBetaValueR6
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
  (k : ℕ) [NeZero k] (hkp : k.Coprime p) (hq : Odd (Nat.card F)) (lam : Lˣ)
  (a b : ℕ) (ha : 0<a) (hbpos : 0<b) (hab : b<a) (hstable : Stable (inverseFrobenius F L) k lam)

local notation "h2kp" => SourceUnequalFieldParametersR6.two_mul_coprime F hq L p k hkp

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
    (originalXi h hb hJordan hGU F K L hquad e p ψ k
      (SourceUnequalFieldParametersR6.two_mul_coprime F hq L p k hkp)
      lam a b ha hbpos hab hstable))

open FiniteTorusDualLabelsR3 FiniteDualSupportAdamsR6 FiniteDualScalarExpressionsR6
open FiniteDualOrbitPowersR3 FiniteFrobeniusPowerTransformR3
open SourceUnequalUnitaryFiberSignR6

include ht hs hdual homega hmon hGUunip hKostka hAbove in
theorem original_beta_value (input : ComplementConjugacyInputR3.PublishedInput) :
    ∃ δ : ℚ, δ ≠ 0 ∧ δ * δ = 1 ∧
    SourceUnitaryStaircaseIsotypicR3.beta F K hquad (lengths k a b) p chi hchi
      (CenteredUnitaryScalarElementR5.lowerElement F K hquad (lengths k a b) (shortest a ha)
        hp x (by rw [shortest_length k a b ha hab]; exact hx) p) =
      (((CenteredUnitaryScalarHeisenbergR6.etaH F K hquad (lengths k a b)
        (shortest a ha) p x hxne).degree : ℚ) * δ : ℚ) *
        SourceUnequalActualScalarR6.unitaryWeight F L p ψ k hkp hq lam a b ha hbpos hstable
          (DeterminantScalarTorusR5.unitaryUnitsEquiv F L K hquad e x) := by
  refine ⟨sign k a b ha hp, sign_ne_zero k a b ha hp,
    sign_mul_self k a b ha hp, ?_⟩
  rw [SourceUnequalUnitaryBetaFunctionalR6.original_beta_functional
    h hb ht hs hdual homega hmon hJordan hGU hGUunip hKostka
    F K L hquad e p ψ k h2kp lam a b ha hbpos hab hstable x hx hxne chi hchi hAbove input]
  rw [SourceUnequalUnitaryNumeratorVectorR6.original_twoVector_eq_numeratorVector
    F L p ψ k h2kp lam a b ha hbpos hstable K hquad e x hxne hab, map_smul, smul_eq_mul]
  let ll := SourceUnequalActualAdamsR6.unitaryLabel F L p ψ k h2kp lam a b ha hbpos hstable
  let c := fun o : Support (inverseFrobenius F L) (commonLevel (rank k a b)) (rank k a b) ll =>
    orbitWeight L (inverseFrobenius F L) (-(Nat.card F : ℤ))
      (ActualSourceScalarLabelsR5.unitary_power F L) (unitary_power_conditions F)
      (commonLevel (rank k a b)) (commonLevel_pos _) (rank k a b)
      (DeterminantScalarTorusR5.unitaryUnitsEquiv F L K hquad e x) o.val
  have hv := SourceUnequalUnitaryScalarFunctionalR6.formalProduct_functional
    F K hquad L e p ψ (inverseFrobenius F L) (-(Nat.card F : ℤ))
    (ActualSourceScalarLabelsR5.unitary_power F L) (ActualSourceScalarLabelsR5.unitary_cast_zero F L)
    k h2kp lam hstable a b ha hbpos hab hJordan x hxne (sum_lengths_rank k a b hab.le).symm.le c
    (SourceUnequalUnitaryNumeratorVectorR6.formal_weighted F L p ψ k h2kp lam a b ha hbpos hstable
      _ (sum_lengths_rank k a b hab.le) (DeterminantScalarTorusR5.unitaryUnitsEquiv F L K hquad e x))
    h hb ht homega hmon hs hdual hGUunip hKostka
  refine (congrArg (fun z : ℂ =>
    (-1 : ℂ)^(rank k a b/2+
      (k*FiniteGreenAlphabetR3.partitionStatistic (StaircaseYoungDiagramsR2.staircase a)+
       k*FiniteGreenAlphabetR3.partitionStatistic (StaircaseYoungDiagramsR2.staircase b))) * z) hv).trans ?_
  change _ = (((CenteredUnitaryScalarHeisenbergR6.etaH F K hquad (lengths k a b)
    (shortest a ha) p x hxne).degree : ℚ) * sign k a b ha hp : ℚ) *
      ∏o,c o ^ (if ll.val o.val=StaircaseYoungDiagramsR2.staircase a then 1 else 0)
  push_cast
  rw [cast_sign]
  dsimp only [ll, SourceUnequalActualAdamsR6.unitaryLabel,
    SourceUnequalDualSupportR6.dualLabel, ActualSourceScalarLabelsR5.unitaryLabelsEquiv,
    SourcePacketTwoColourR6.unitaryScalarLabel, commonLevel]
  simp only [Nat.add_assoc]
  ring

end Feit.SourceUnequalUnitaryBetaValueR6
