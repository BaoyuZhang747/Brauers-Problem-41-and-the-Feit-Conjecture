import Feit.SourceUniformUnitaryMultiplicityR6
import Feit.SourceUnitaryEveryMatchedCasesR6

/-! Exact transport from the internally selected original beta field to
the full all-original-constituent matched-pair and field conclusion, for
arbitrary reduced conductor. Total eta multiplicity one is derived.
The selected beta field equality remains an explicit OPEN manuscript
obligation here. It is not a published input or a source theorem proof;
a final consumer must supply the independently proved value/field result. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace Feit.SourceUniformUnitaryGeneralAssemblyR6
open FullGreenFormulaClassificationInputR5 SourcePacketCriterionR6
open OrdinaryUniformRootCosetR6 OrdinaryUniformTorusLabelR6 OrdinaryUniformActualLabelsR6
open FiniteUnitaryEigenKernelProfilesR3 OrdinaryUniformSelectorCoordinatesR6
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open SourceUnitaryMatchedCasesR6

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
  (hsep : UnitaryFormulaInjectivityInput h hb hJordan)
  (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
  (p : ℕ) [Fact p.Prime] [CharP L p] [Algebra (ZMod p) F]
  (psi : SourceFiniteFieldConventionR5.Convention L p)

local instance (n : ℕ) : Finite (standardGU F K hquad n) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance
local instance (n : ℕ) : Finite (standardSU F K hquad n) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

variable (k : ℕ) [NeZero k] (hkp : k.Coprime p) (hk : 2 ≤ k) (lam : Lˣ)
  (a : ℕ) (ha : 0 < a) (hstable : Stable (inverseFrobenius F L) k lam)
  (hSU : BrauerRealisationInput (standardSU F K hquad (rank k a)))
  (t : ℤ) (hlam : (psi lam).val ^ (-(Nat.card F : ℤ)-1) = ScalarRootJoinCongruenceR3.primitiveUnit k ^ t)
  (hKL : StandardUnitaryQuotientGenerationInputR3.QuotientGenerationInput)
  [Group.IsPerfect (standardSU F K hquad (rank k a))]
  [IsSimpleGroup (StandardUnitaryQuotientGenerationInputR3.centralQuotient F K hquad (rank k a))]
  (hn : 3 ≤ rank k a)

local notation "rho" => unitaryRho h hb hJordan hGU F K L hquad e (rank k a) (rank_pos ha) p psi
  (unitaryScalarLabel F L p psi k hkp lam a ha hstable)
local notation "totalProof" => SourceUniformUnitaryMultiplicityR6.total_multiplicity_one
  h hb ht hs hdual homega hmon hJordan hGUunip hKostka
  F K L hquad e p psi k hkp lam a ha hstable hGU
local notation "theta0" => SourceUnitaryEveryMatchedCasesR6.uniformSelected
  h hb hJordan hGU F K L hquad e p psi k hkp lam a ha hstable totalProof
local notation "r" => Nat.gcd k (Nat.card F+1) / Nat.gcd (Nat.gcd k (Nat.card F+1)) t.natAbs


local notation "selectedProof" => And.right (OrdinarySelectedCharacterR6.selected_pairings
  (toGU F K hquad (rank k a)) (Subgroup.subtype (unitaryUpper F K hquad k a)) rho
  (unitaryEta F K hquad k a p) totalProof)

include hsep hlam hSU hKL hk hn in
theorem conclusion_of_selected_beta_field
    (hOmega : BrauerRealisationInput (cover theta0))
    (hLower : BrauerRealisationInput (coverLower theta0
      (unitaryUpper F K hquad k a) (unitaryEta F K hquad k a p)))
    (hbeta : (unitaryBeta F K hquad k a p theta0 selectedProof).field =
      cyclotomicField r ⊔ cyclotomicField p) :
    SourceUniformConclusionR6.UnitaryConclusion F K hquad (rank k a) rho r p := by
  intro chi hAbove
  have hp := OrdinarySelectedCharacterR6.selected_pairings
    (toGU F K hquad (rank k a)) (unitaryUpper F K hquad k a).subtype rho
    (unitaryEta F K hquad k a p) totalProof
  have h0 : Irr.LiesAbove (toGU F K hquad (rank k a)) theta0 rho := by
    change _ ≠ 0
    rw [hp.1]
    exact one_ne_zero
  have hreal := unitary_realization_multiplicity F K hquad k a p theta0 hp.2
  have hupper := SourceUniformSelectedFieldsR6.unitary_chi_field_le
    h hb hJordan hGU hsep F K L hquad e p psi k hkp hk lam a ha hstable
    hSU t hlam theta0 h0 hreal totalProof
  have hfield : (theta0).field ≤ (unitaryBeta F K hquad k a p theta0 hp.2).field :=
    hupper.trans (le_of_eq hbeta.symm)
  have hproduct := SourceUnitaryCanonicalSupplementR6.uniform_innerProduct
    h hb hJordan hGU F K L hquad e p psi k hkp lam a ha hstable hsep
    theta0 hKL hn totalProof h0 hp.2
  have hproper := (unitary_geometry F K hquad k a p hk (by omega)).2
  obtain ⟨g, _, hsel, hbt, _, _, _, _, P, E, _, htrace⟩ :=
    OrdinarySelectorMatchedTransportR6.every_constituent_source_selector
      (StandardUnitaryDeterminantQuotientR3.determinantHom F K hquad (rank k a))
      (toGU F K hquad (rank k a))
      (UnitaryDeterminantRestrictionR4.toGU_injective F K hquad (rank k a))
      (StandardUnitaryDeterminantQuotientR3.determinantHom_ker F K hquad (rank k a))
      (unitaryUpper F K hquad k a) (unitaryEta F K hquad k a p) rho
      theta0 chi h0 hAbove hreal hproduct hproper hfield hOmega hLower
  have hjoin := SourceUniformAllConstituentFieldsR6.unitary_constituent_field_join
    h hb hJordan hGU hsep F K L hquad e p psi k hkp hk lam a ha hstable
    hSU t hlam totalProof chi hAbove
  exact SourceConstituentConclusionAssemblyR6.of_beta chi r p _ P E htrace
    (hbt.symm.trans hbeta) hjoin

end Feit.SourceUniformUnitaryGeneralAssemblyR6
