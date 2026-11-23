import Feit.SourceUniformLinearMultiplicityOneR6
import Feit.SourceLinearCaseConclusionsR6

/-! Exact transport from the internally selected original beta field to
the full all-original-constituent matched-pair and field conclusion, for
arbitrary reduced conductor. Total eta multiplicity one is derived.
The selected beta field equality remains an explicit OPEN manuscript
obligation here. It is not a published input or a source theorem proof;
a final consumer must supply the independently proved value/field result. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace Feit.SourceUniformLinearGeneralAssemblyR6
open FullGreenFormulaClassificationInputR5 SourcePacketCriterionR6
open OrdinaryUniformRootCosetR6 OrdinaryUniformTorusLabelR6 OrdinaryUniformActualLabelsR6
open FiniteMatrixPrimaryOrbitsR3 OrdinaryUniformSelectorCoordinatesR6
open SourceLinearMatchedCasesR6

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
  (hsep : LinearFormulaInjectivityInput h hb hJordan)
  (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p] [Algebra (ZMod p) F]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (k : ℕ) [NeZero k] (hkp : k.Coprime p) (hk : 2 ≤ k) (lam : Lˣ)
  (a : ℕ) (ha : 0 < a) (hstable : Stable (scalarFrobenius F L) k lam)
  (hSL : BrauerRealisationInput (Matrix.SpecialLinearGroup (Fin (rank k a)) F))
  (t : ℤ) (hlam : (psi lam).val ^ ((Nat.card F : ℤ)-1) = ScalarRootJoinCongruenceR3.primitiveUnit k ^ t)
  (hKL : StandardLinearQuotientGenerationInputR3.QuotientGenerationInput)
  [Group.IsPerfect (Matrix.SpecialLinearGroup (Fin (rank k a)) F)]
  [IsSimpleGroup (StandardLinearQuotientGenerationInputR3.centralQuotient F (Fin (rank k a)))]
  (hn : 3 ≤ rank k a)

local notation "rho" => linearRho h hb hJordan hGL F L (rank k a) (rank_pos ha) p psi
  (linearScalarLabel F L p psi k hkp lam a ha hstable)
local notation "totalProof" => SourceUniformLinearMultiplicityOneR6.total_eta_multiplicity_one
  h hb ht hs hdual homega hmon hJordan hGL hGLunip hKostka F L p psi k hkp lam a ha hstable
local notation "theta0" => OrdinarySelectedCharacterR6.selected Matrix.SpecialLinearGroup.toGL
  (Subgroup.subtype (linearUpper F k a)) rho (linearEta F k a p) totalProof
local notation "r" => Nat.gcd k (Nat.card F-1) / Nat.gcd (Nat.gcd k (Nat.card F-1)) t.natAbs


local notation "selectedProof" => And.right (OrdinarySelectedCharacterR6.selected_pairings
  Matrix.SpecialLinearGroup.toGL (Subgroup.subtype (linearUpper F k a)) rho
  (linearEta F k a p) totalProof)

include hsep hlam hSL hKL hk hn in
theorem conclusion_of_selected_beta_field
    (hOmega : BrauerRealisationInput (cover theta0))
    (hLower : BrauerRealisationInput (coverLower theta0
      (linearUpper F k a) (linearEta F k a p)))
    (hbeta : (linearBeta F k a p theta0 selectedProof).field =
      cyclotomicField r ⊔ cyclotomicField p) :
    SourceUniformConclusionR6.LinearConclusion F (rank k a) rho r p := by
  intro chi hAbove
  have hp := OrdinarySelectedCharacterR6.selected_pairings
    Matrix.SpecialLinearGroup.toGL (linearUpper F k a).subtype rho
    (linearEta F k a p) totalProof
  have h0 : Irr.LiesAbove Matrix.SpecialLinearGroup.toGL theta0 rho :=
    hp.1.trans_ne one_ne_zero
  have hreal := linear_realization_multiplicity F k a p theta0 hp.2
  have hupper := SourceUniformSelectedFieldsR6.linear_chi_field_le
    h hb hJordan hGL hsep F L p psi k hkp hk lam a ha hstable
    hSL t hlam theta0 h0 hreal totalProof
  have hfield : (theta0).field ≤ (linearBeta F k a p theta0 hp.2).field :=
    hupper.trans (le_of_eq hbeta.symm)
  have hproduct := OrdinaryLinearSupplementCoordinatesR6.uniform_full_innerProduct
    h hb hJordan hGL hsep hKL F L p psi k hkp lam a ha hstable hn
    theta0 totalProof h0 hp.2
  have hproper := (linear_geometry F k a p hk (by omega)).2
  obtain ⟨g, _, hsel, hbt, _, _, _, _, P, E, _, htrace⟩ :=
    OrdinarySelectorMatchedTransportR6.every_constituent_source_selector
      Matrix.GeneralLinearGroup.det Matrix.SpecialLinearGroup.toGL
      Matrix.SpecialLinearGroup.toGL_injective
      (GeneralLinearDeterminantQuotientR3.determinant_ker F (Fin (rank k a)))
      (linearUpper F k a) (linearEta F k a p) rho theta0 chi h0 hAbove
      hreal hproduct hproper hfield hOmega hLower
  have hjoin := SourceUniformAllConstituentFieldsR6.linear_constituent_field_join
    h hb hJordan hGL hsep F L p psi k hkp hk lam a ha hstable
    hSL t hlam totalProof chi hAbove
  exact SourceConstituentConclusionAssemblyR6.of_beta chi r p _ P E htrace
    (hbt.symm.trans hbeta) hjoin

end Feit.SourceUniformLinearGeneralAssemblyR6
