import Feit.SourceUnequalUnitaryMultiplicityR6
import Feit.SourceUnitaryScalarEtaProjectorR6
import Feit.OrdinaryUnitarySupplementCoordinatesR6
import Feit.SourceUnequalActualAdamsR6
import Feit.SourceUniformAllocationShapesR6

/-! The original unequal full-dual character and its actual shortest-string
beta projector, retaining the full row sums k*((a-i)+(b-i)), original lambda,
psi and (for GU) embedding. The ambient eta multiplicity is derived from
the proved unequal total1 theorem through the actual coordinate square.
The shifted etaH pairing remains unevaluated here. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Feit.SourceUnequalUnitaryBetaProjectorR6
open OrdinaryUniformRootCosetR6 FiniteSourceTwoColourTorusR6 SourcePacketTwoColourR6 SourceUnequalActualAdamsR6
open FiniteUnitaryEigenKernelProfilesR3 SourcePacketCriterionR6
open CenteredUnipotentCharacterValuesR2 OrdinaryUnequalSelectorCoordinatesR6
open OrdinaryUnequalLengthsR6 SourceUniformAllocationShapesR6 CenteredUnitaryFiltrationR2
open CenteredUnitaryTransvectionsR3 CenteredUnitaryUnipotentGenerationR3
open CenteredUnitaryScalarCentralizerR3 OrdinaryUnitarySupplementCoordinatesR6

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
  (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
  (p : ℕ) [Fact p.Prime] [CharP L p] [Algebra (ZMod p) F]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (k : ℕ) [NeZero k] (h2kp : (2*k).Coprime p) (lam : Lˣ)
  (a b : ℕ) (ha : 0<a) (hbpos : 0<b) (hab : b<a) (hstable : Stable (inverseFrobenius F L) k lam)

local instance : Finite (unitarySubgroup F K hquad (lengths k a b)) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance
local instance : Finite (specialUnitarySubgroup F K hquad (lengths k a b)) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance
local instance : Finite (CenteredStandardSpecialUnitaryR3.standardSU F K hquad (rank k a b)) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

def originalXi (hab : b<a) (hstable : Stable (inverseFrobenius F L) k lam) :
    Irr (unitarySubgroup F K hquad (lengths k a b)) :=
  SourceSingleStringFullGreenR6.unitaryCharacter F K hquad (lengths k a b)
    (rank k a b) (sum_lengths_rank k a b hab.le) h hb hJordan hGU L e (rank_pos ha hbpos)
    (SourceUnequalActualAdamsR6.unitaryLabel F L p ψ k h2kp lam a b ha hbpos hstable)

local notation "rho" => unitaryRho h hb hJordan hGU F K L hquad e
  (rank k a b) (rank_pos ha hbpos) p ψ (unitaryScalarLabel F L p ψ k h2kp lam a b ha hbpos hstable)

include ht hs hdual homega hmon hGUunip hKostka in
theorem original_eta_multiplicity_one :
    characterInnerProduct
      (SourceUnitaryStaircaseIsotypicR3.eta F K hquad (lengths k a b) p :
        SourceUnitaryStaircaseIsotypicR3.upper F K hquad (lengths k a b) → ℂ)
      ((originalXi h hb hJordan hGU F K L hquad e p ψ k h2kp lam a b ha hbpos hab hstable : _ → ℂ) ∘
        specialUnitaryInclusion F K hquad (lengths k a b) ∘
          (SourceUnitaryStaircaseIsotypicR3.upper F K hquad (lengths k a b)).subtype) = 1 := by
  let E := unequalUpperEquiv F K hquad k a b hab
  have he := VirtualFiberProduct.pairing_comp_equiv E
    (unitaryEta F K hquad k a b hab p : unitaryUpper F K hquad k a b hab → ℂ)
    ((rho : _ → ℂ) ∘ CenteredStandardSpecialUnitaryR3.toGU F K hquad (rank k a b) ∘
      (unitaryUpper F K hquad k a b hab).subtype)
  change characterInnerProduct (fun u => unitaryEta F K hquad k a b hab p (E u))
    (fun u => rho (CenteredStandardSpecialUnitaryR3.toGU F K hquad (rank k a b) (E u).val)) = _ at he
  have heta : ∀ u, unitaryEta F K hquad k a b hab p (E u) =
      SourceUnitaryStaircaseIsotypicR3.eta F K hquad (lengths k a b) p u :=
    unequalEta_original F K hquad k a b hab p
  have hval : ∀ u, rho (CenteredStandardSpecialUnitaryR3.toGU F K hquad (rank k a b) (E u).val) =
      originalXi h hb hJordan hGU F K L hquad e p ψ k h2kp lam a b ha hbpos hab hstable
        (specialUnitaryInclusion F K hquad (lengths k a b) u.val) := by
    intro u
    change rho (CenteredStandardSpecialUnitaryR3.toGU F K hquad (rank k a b)
      (unequalUpperEquiv F K hquad k a b hab u).val) = _
    rw [unequalUpperEquiv_val, ← unequal_ambient_square]
    simp only [originalXi, SourceSingleStringFullGreenR6.unitaryCharacter,
      VirtualFiberProduct.pullbackIrr_apply, SourcePacketCriterionR6.unitaryRho,
      SourceUnequalActualAdamsR6.unitaryLabel]
  simp_rw [heta, hval] at he
  exact he.trans (SourceUnequalUnitaryMultiplicityR6.total_multiplicity_one
    h hb ht hs hdual homega hmon hJordan hGUunip hKostka F K L hquad e p ψ
      k h2kp lam a b ha hbpos hab hstable hGU)

omit [NeZero k] in
theorem shortest_length (hab : b<a) : lengths k a b (shortest a ha) = k := by
  exact lengths_last k a b hab

variable (x : normOneUnits F K hquad) (hx : x^k=1) (hxne : x≠1)
  (chi : Irr (specialUnitarySubgroup F K hquad (lengths k a b)))
  (hchi : characterInnerProduct
    (SourceUnitaryStaircaseIsotypicR3.eta F K hquad (lengths k a b) p :
      SourceUnitaryStaircaseIsotypicR3.upper F K hquad (lengths k a b) → ℂ)
    ((chi : _ → ℂ) ∘ (SourceUnitaryStaircaseIsotypicR3.upper F K hquad (lengths k a b)).subtype)=1)
  (hAbove : Irr.LiesAbove (specialUnitaryInclusion F K hquad (lengths k a b)) chi
    (originalXi h hb hJordan hGU F K L hquad e p ψ k h2kp lam a b ha hbpos hab hstable))

include ht hs hdual homega hmon hGUunip hKostka hAbove in
theorem original_beta_etaH_formula (input : ComplementConjugacyInputR3.PublishedInput) :
    SourceUnitaryStaircaseIsotypicR3.beta F K hquad (lengths k a b) p chi hchi
      (CenteredUnitaryScalarElementR5.lowerElement F K hquad (lengths k a b) (shortest a ha)
        (lengths_pos k a b (NeZero.pos k)) x
        (by rw [shortest_length k a b ha hab]; exact hx) p) =
      ((CenteredUnitaryScalarHeisenbergR6.etaH F K hquad (lengths k a b) (shortest a ha) p x hxne).degree : ℂ) *
        characterInnerProduct
          (CenteredUnitaryScalarHeisenbergR6.etaH F K hquad (lengths k a b) (shortest a ha) p x hxne : _ → ℂ)
          (SourceUnitaryScalarEtaProjectorR6.shiftedAmbient F K hquad (lengths k a b) (shortest a ha)
            (lengths_pos k a b (NeZero.pos k)) x
            (by rw [shortest_length k a b ha hab]; exact hx)
            (originalXi h hb hJordan hGU F K L hquad e p ψ k h2kp lam a b ha hbpos hab hstable)) := by
  exact SourceUnitaryScalarEtaProjectorR6.beta_etaH_formula F K hquad (lengths k a b)
    (shortest a ha) (lengths_pos k a b (NeZero.pos k)) p x _ hxne chi _ hchi
    (original_eta_multiplicity_one h hb ht hs hdual homega hmon hJordan hGU hGUunip hKostka
      F K L hquad e p ψ k h2kp lam a b ha hbpos hab hstable) hAbove input

end Feit.SourceUnequalUnitaryBetaProjectorR6
