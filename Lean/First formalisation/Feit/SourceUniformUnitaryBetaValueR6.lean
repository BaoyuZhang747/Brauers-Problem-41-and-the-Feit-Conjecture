import Feit.SourceUniformUnitaryBetaFunctionalR6
import Feit.SourceUniformUnitaryNumeratorVectorR6
import Feit.SourceUniformUnitaryScalarFunctionalR6
import Feit.SourceUniformUnitaryFiberSignR6
import Feit.SourceUniformSupportFieldR6

/-! The literal original selected uniform SU beta value is its actual etaH
degree times a derived nonzero rational unitary sign and the original
same-psi support product. The raw full-dual vector, actual scalar tensor
functional, chosen omega coefficient and remaining allocation are joined.
No target value, functional equality or total multiplicity is a premise. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Feit.SourceUniformUnitaryBetaValueR6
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
  (a : ℕ) (ha : 0<a) (ha2 : 2≤a) (hstable : Stable (inverseFrobenius F L) k lam)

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

open FiniteTorusDualLabelsR3 FiniteDualSupportAdamsR6 FiniteDualScalarExpressionsR6
open FiniteDualOrbitPowersR3 FiniteFrobeniusPowerTransformR3
open SourceUniformUnitaryFiberSignR6

include ht hs hdual homega hmon hGUunip hKostka hAbove ha2 in
theorem original_beta_value (input : ComplementConjugacyInputR3.PublishedInput) :
    ∃ δ : ℚ, δ ≠ 0 ∧
    SourceUnitaryStaircaseIsotypicR3.beta F K hquad (uniformLengths k a) p chi hchi
      (CenteredUnitaryScalarElementR5.lowerElement F K hquad (uniformLengths k a) (shortest a ha)
        hp x (by rw [shortest_length k a ha]; exact hx) p) =
      (((CenteredUnitaryScalarHeisenbergR6.etaH F K hquad (uniformLengths k a)
        (shortest a ha) p x hxne).degree : ℚ) * δ : ℚ) *
        SourceUniformSupportFieldR6.unitarySupportWeight F L p ψ k hkp lam a ha hstable
          (DeterminantScalarTorusR5.unitaryUnitsEquiv F L K hquad e x) := by
  refine ⟨sign k a ha hp, sign_ne_zero k a ha hp, ?_⟩
  rw [SourceUniformUnitaryBetaFunctionalR6.original_beta_functional
    h hb ht hs hdual homega hmon hJordan hGU hGUunip hKostka
    F K L hquad e p ψ k hkp lam a ha hstable x hx hxne chi hchi hAbove input]
  rw [SourceUniformUnitaryNumeratorVectorR6.original_twoVector_eq_numeratorVector
    F L p ψ k hkp lam a ha hstable K hquad e x hxne ha2, map_smul, smul_eq_mul]
  let ll := unitaryDualLabel F L p ψ k hkp lam a ha hstable
  let w := supportDegree (inverseFrobenius F L) (commonLevel (rank k a)) (rank k a) ll
  let c := fun o : Support (inverseFrobenius F L) (commonLevel (rank k a)) (rank k a) ll =>
    orbitWeight L (inverseFrobenius F L) (-(Nat.card F : ℤ))
      (unitary_apply F L) (unitary_power_conditions F)
      (commonLevel (rank k a)) (commonLevel_pos _) (rank k a)
      (DeterminantScalarTorusR5.unitaryUnitsEquiv F L K hquad e x) o.val
  have hv := SourceUniformUnitaryScalarFunctionalR6.formalProduct_functional
    F K hquad L e k a (NeZero.pos k) ha ha2 hJordan x hxne w c
    (SourceUniformDualSupportR6.unitary_support_degree F L p ψ k hkp lam a ha hstable)
    (supportDegree_pos (inverseFrobenius F L) (commonLevel (rank k a)) (rank k a) ll)
    (sum_lengths_rank k a).symm.le
    (SourceUniformUnitaryNumeratorVectorR6.formal_weighted F L p ψ k hkp lam a ha hstable
      _ (sum_lengths_rank k a) (DeterminantScalarTorusR5.unitaryUnitsEquiv F L K hquad e x))
    h hb ht homega hmon p hs hdual hGUunip hKostka
  refine (congrArg (fun z : ℂ =>
    (-1 : ℂ)^(rank k a / 2 + k *
      FiniteGreenAlphabetR3.partitionStatistic (StaircaseYoungDiagramsR2.staircase a)) * z) hv).trans ?_
  change _ = (((CenteredUnitaryScalarHeisenbergR6.etaH F K hquad (uniformLengths k a)
    (shortest a ha) p x hxne).degree : ℚ) * sign k a ha hp : ℚ) * ∏o,c o
  push_cast
  rw [cast_sign]
  ring

end Feit.SourceUniformUnitaryBetaValueR6
