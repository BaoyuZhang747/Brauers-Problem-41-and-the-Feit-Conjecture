import Feit.SourceUniformUnitaryMultiplicityR6
import Feit.SourceUnitaryScalarEtaProjectorR6
import Feit.OrdinaryUniformAmbientCoordinatesR6
import Feit.SourceUniformAllocationShapesR6

/-! The unchanged original uniform GU character satisfies the actual eta
multiplicity hypothesis of its scalar beta projector. The canonical total1
theorem is transported through the same standard isometry and reindexing.
The resulting shifted etaH pairing remains unevaluated in this module. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Feit.SourceUniformUnitaryBetaProjectorR6
open OrdinaryUniformRootCosetR6 OrdinaryUniformTorusLabelR6 OrdinaryUniformActualLabelsR6
open FiniteUnitaryEigenKernelProfilesR3 SourcePacketCriterionR6
open CenteredUnipotentCharacterValuesR2 OrdinaryUniformSelectorCoordinatesR6
open SourceUniformAllocationShapesR6 CenteredUnitaryFiltrationR2
open CenteredUnitaryTransvectionsR3 CenteredUnitaryUnipotentGenerationR3
open CenteredUnitaryScalarCentralizerR3 OrdinaryUniformBetaCoordinatesR6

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
  (k : ℕ) [NeZero k] (hkp : k.Coprime p) (lam : Lˣ)
  (a : ℕ) (ha : 0<a) (hstable : Stable (inverseFrobenius F L) k lam)

local instance : Finite (unitarySubgroup F K hquad (uniformLengths k a)) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance
local instance : Finite (specialUnitarySubgroup F K hquad (uniformLengths k a)) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance
local instance : Finite (CenteredStandardSpecialUnitaryR3.standardSU F K hquad (rank k a)) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

def originalXi : Irr (unitarySubgroup F K hquad (uniformLengths k a)) :=
  SourceSingleStringFullGreenR6.unitaryCharacter F K hquad (uniformLengths k a)
    (rank k a) (sum_lengths_rank k a) h hb hJordan hGU L e (rank_pos ha)
    (unitaryDualLabel F L p ψ k hkp lam a ha hstable)

local notation "rho" => unitaryRho h hb hJordan hGU F K L hquad e
  (rank k a) (rank_pos ha) p ψ (unitaryScalarLabel F L p ψ k hkp lam a ha hstable)

include ht hs hdual homega hmon hGUunip hKostka in
theorem original_eta_multiplicity_one :
    characterInnerProduct
      (SourceUnitaryStaircaseIsotypicR3.eta F K hquad (uniformLengths k a) p :
        SourceUnitaryStaircaseIsotypicR3.upper F K hquad (uniformLengths k a) → ℂ)
      ((originalXi h hb hJordan hGU F K L hquad e p ψ k hkp lam a ha hstable : _ → ℂ) ∘
        specialUnitaryInclusion F K hquad (uniformLengths k a) ∘
          (SourceUnitaryStaircaseIsotypicR3.upper F K hquad (uniformLengths k a)).subtype) = 1 := by
  let E := unitaryUpperEquiv F K hquad k a
  have he := VirtualFiberProduct.pairing_comp_equiv E
    (unitaryEta F K hquad k a p : unitaryUpper F K hquad k a → ℂ)
    ((rho : _ → ℂ) ∘ CenteredStandardSpecialUnitaryR3.toGU F K hquad (rank k a) ∘
      (unitaryUpper F K hquad k a).subtype)
  change characterInnerProduct (fun u => unitaryEta F K hquad k a p (E u))
    (fun u => rho (CenteredStandardSpecialUnitaryR3.toGU F K hquad (rank k a) (E u).val)) = _ at he
  have heta : ∀ u, unitaryEta F K hquad k a p (E u) =
      SourceUnitaryStaircaseIsotypicR3.eta F K hquad (uniformLengths k a) p u :=
    unitaryEta_original F K hquad k a p
  have hval : ∀ u, rho (CenteredStandardSpecialUnitaryR3.toGU F K hquad (rank k a) (E u).val) =
      originalXi h hb hJordan hGU F K L hquad e p ψ k hkp lam a ha hstable
        (specialUnitaryInclusion F K hquad (uniformLengths k a) u.val) := by
    intro u
    change rho (CenteredStandardSpecialUnitaryR3.toGU F K hquad (rank k a)
      (unitaryUpperEquiv F K hquad k a u).val) = _
    rw [unitaryUpperEquiv_val, ← OrdinaryUniformAmbientCoordinatesR6.unitary_ambient_square]
    simp only [originalXi, SourceSingleStringFullGreenR6.unitaryCharacter,
      VirtualFiberProduct.pullbackIrr_apply, SourcePacketCriterionR6.unitaryRho,
      OrdinaryUniformActualLabelsR6.unitaryDualLabel]
  simp_rw [heta, hval] at he
  exact he.trans (SourceUniformUnitaryMultiplicityR6.total_multiplicity_one
    h hb ht hs hdual homega hmon hJordan hGUunip hKostka F K L hquad e p ψ
      k hkp lam a ha hstable hGU)

omit [NeZero k] in
theorem shortest_length : uniformLengths k a (shortest a ha) = k := by
  change k*(a-(a-1))=k
  rw [show a-(a-1)=1 by omega, mul_one]

variable (x : normOneUnits F K hquad) (hx : x^k=1) (hxne : x≠1)
  (chi : Irr (specialUnitarySubgroup F K hquad (uniformLengths k a)))
  (hchi : characterInnerProduct
    (SourceUnitaryStaircaseIsotypicR3.eta F K hquad (uniformLengths k a) p :
      SourceUnitaryStaircaseIsotypicR3.upper F K hquad (uniformLengths k a) → ℂ)
    ((chi : _ → ℂ) ∘ (SourceUnitaryStaircaseIsotypicR3.upper F K hquad (uniformLengths k a)).subtype)=1)
  (hAbove : Irr.LiesAbove (specialUnitaryInclusion F K hquad (uniformLengths k a)) chi
    (originalXi h hb hJordan hGU F K L hquad e p ψ k hkp lam a ha hstable))

include ht hs hdual homega hmon hGUunip hKostka hAbove in
theorem original_beta_etaH_formula (input : ComplementConjugacyInputR3.PublishedInput) :
    SourceUnitaryStaircaseIsotypicR3.beta F K hquad (uniformLengths k a) p chi hchi
      (CenteredUnitaryScalarElementR5.lowerElement F K hquad (uniformLengths k a) (shortest a ha)
        (fun s => Nat.mul_pos (NeZero.pos k) (Nat.sub_pos_of_lt s.isLt)) x
        (by rw [shortest_length k a ha]; exact hx) p) =
      ((CenteredUnitaryScalarHeisenbergR6.etaH F K hquad (uniformLengths k a) (shortest a ha) p x hxne).degree : ℂ) *
        characterInnerProduct
          (CenteredUnitaryScalarHeisenbergR6.etaH F K hquad (uniformLengths k a) (shortest a ha) p x hxne : _ → ℂ)
          (SourceUnitaryScalarEtaProjectorR6.shiftedAmbient F K hquad (uniformLengths k a) (shortest a ha)
            (fun s => Nat.mul_pos (NeZero.pos k) (Nat.sub_pos_of_lt s.isLt)) x
            (by rw [shortest_length k a ha]; exact hx)
            (originalXi h hb hJordan hGU F K L hquad e p ψ k hkp lam a ha hstable)) := by
  exact SourceUnitaryScalarEtaProjectorR6.beta_etaH_formula F K hquad (uniformLengths k a)
    (shortest a ha) (fun s => Nat.mul_pos (NeZero.pos k) (Nat.sub_pos_of_lt s.isLt)) p x _ hxne chi _ hchi
    (original_eta_multiplicity_one h hb ht hs hdual homega hmon hJordan hGU hGUunip hKostka
      F K L hquad e p ψ k hkp lam a ha hstable) hAbove input

end Feit.SourceUniformUnitaryBetaProjectorR6
