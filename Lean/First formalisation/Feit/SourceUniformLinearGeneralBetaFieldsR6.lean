import Feit.SourceUniformLinearBetaValueR6
import Feit.SourceUniformGeneralBetaFieldNormalizationR6
import Feit.SourceUniformSupportFieldR6
import Feit.SourceUniformNontrivialScalarR6
import Feit.SourceUniformCanonicalBetaFieldsR6
import Feit.SourceUniformSmallFieldsR6


/-! Exact field of the same canonical selected beta for every positive uniform
staircase size. Total eta multiplicity and the literal original beta value are
proved upstream. The conditional normalization helper's OPEN value hypothesis
is discharged here, using the original value theorem on the same coordinate
pullback of chi. Height one and reduced conductor at most two use the existing
source bounds; the general case uses the actual nontrivial scalar value. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace Feit.SourceUniformLinearGeneralBetaFieldsR6
open FullGreenCharacterFormulaInputR4 FullGreenFormulaClassificationInputR5
open SourcePacketCriterionR6 OrdinaryUniformActualLabelsR6
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open OrdinaryUniformTorusLabelR6 OrdinaryUniformRootCosetR6
open OrdinaryUniformSelectorCoordinatesR6 OrdinaryUniformBetaCoordinatesR6
open OrdinaryUniformAmbientCoordinatesR6 DeterminantScalarTorusR5
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open CenteredUnipotentCharacterValuesR2 SourceUniformAllocationShapesR6

variable
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (ht : HallLittlewoodSchurTriangularityR3.SchurTriangularityInput h)
  (hs : HallLittlewoodAlphabetStabilityR6.ZeroAdjoiningInput h)
  (hdual : FiniteDualJacobiTrudiInputR6.DualJacobiTrudiInput)
  (homega : FiniteSchurOmegaInputR6.PowerSumOmegaInput h hb ht)
  (hmon : SchurMonomialTriangularityInputR6.SchurMonomialTriangularityInput)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})

section Linear
variable
  (hGL : LinearCharacterFormulaInput h hb hJordan)
  (hGLunip : GreenCharacterFormulaInputR3.LinearCharacterFormulaInput h hb hJordan)
  (hKostka : AllPartitionKostkaMultiplicityInputR3.LinearMultiplicityInput h hb hJordan)
  (hsep : LinearFormulaInjectivityInput h hb hJordan)
  (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p] [Algebra (ZMod p) F]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (k : ℕ) [NeZero k] (hkp : k.Coprime p) (lam : Lˣ)
  (a : ℕ) (ha : 0 < a) (hstable : Stable (scalarFrobenius F L) k lam)
  (b : ℤ)
  (hlam : (ψ lam).val ^ ((Nat.card F : ℤ)-1) = ScalarRootJoinCongruenceR3.primitiveUnit k ^ b)
  (chi : Irr (Matrix.SpecialLinearGroup (Fin (rank k a)) F))
  (hAbove : Irr.LiesAbove Matrix.SpecialLinearGroup.toGL chi
    (linearRho h hb hJordan hGL F L (rank k a) (rank_pos ha) p ψ
      (linearScalarLabel F L p ψ k hkp lam a ha hstable)))
  (hmult : characterInnerProduct (linearEta F k a p : linearUpper F k a → ℂ)
    ((chi : _ → ℂ) ∘ (linearUpper F k a).subtype) = 1)

include ht hs hdual homega hmon hGLunip hKostka hsep hlam hAbove in
theorem beta_field_lower (ha2 : 2 ≤ a)
    (hr : 2 < Nat.gcd k (Nat.card F-1) / Nat.gcd (Nat.gcd k (Nat.card F-1)) b.natAbs)
    (input : ComplementConjugacyInputR3.PublishedInput) :
    cyclotomicField (Nat.gcd k (Nat.card F-1) /
      Nat.gcd (Nat.gcd k (Nat.card F-1)) b.natAbs) ≤
      (linearBeta F k a p chi hmult).field := by
  apply SourceUniformGeneralBetaFieldNormalizationR6.linear_field_lower_of_original_values
    h hb hJordan hGL hsep F L p ψ k hkp lam a ha hstable b hlam chi hAbove hmult hr
  intro lam0 hs0 hAbove0 x hx hxne
  refine ⟨1, one_ne_zero, ?_⟩
  simpa only [mul_one, Rat.cast_natCast] using
    SourceUniformLinearBetaValueR6.original_beta_value
      h hb ht hs hdual homega hmon hJordan hGL hGLunip hKostka
      F L p ψ k hkp lam0 a ha hs0 x hx hxne
      (VirtualFiberProduct.pullbackIrr (linearEquiv F k a) chi)
      (linear_multiplicity F k a p chi hmult) hAbove0 ha2 input

include ht hs hdual homega hmon hGLunip hKostka hsep hlam hAbove in
theorem beta_field_eq (hk : 2 ≤ k)
    (hSL : BrauerRealisationInput (Matrix.SpecialLinearGroup (Fin (rank k a)) F))
    (input : ComplementConjugacyInputR3.PublishedInput) :
    (linearBeta F k a p chi hmult).field =
      cyclotomicField (Nat.gcd k (Nat.card F-1) /
        Nat.gcd (Nat.gcd k (Nat.card F-1)) b.natAbs) ⊔ cyclotomicField p := by
  have htotal := SourceUniformLinearMultiplicityOneR6.total_eta_multiplicity_one
    h hb ht hs hdual homega hmon hJordan hGL hGLunip hKostka
    F L p ψ k hkp lam a ha hstable
  by_cases haone : a = 1
  · subst a
    exact SourceUniformCanonicalBetaFieldsR6.linear_beta_field_eq
      h hb hJordan hGL hsep F L p ψ k hkp lam hstable b hlam chi hAbove hmult hk hSL htotal
  have hupper := SourceUniformSelectedFieldsR6.linear_beta_field_le
    h hb hJordan hGL hsep F L p ψ k hkp hk lam a ha hstable hSL b hlam
    chi hAbove (linear_realization_multiplicity F k a p chi hmult) htotal
  apply le_antisymm hupper
  apply sup_le
  · by_cases hrsmall : Nat.gcd k (Nat.card F-1) /
        Nat.gcd (Nat.gcd k (Nat.card F-1)) b.natAbs ≤ 2
    · rw [SourceUniformSmallFieldsR6.cyclotomic_small _
        (PrimitivePowerValueFieldR3.quotient_gcd_pos
          (Nat.gcd_pos_of_pos_left _ (NeZero.pos k)) b.natAbs) hrsmall]
      exact bot_le
    · exact beta_field_lower h hb ht hs hdual homega hmon hJordan
        hGL hGLunip hKostka hsep F L p ψ k hkp lam a ha hstable b hlam
        chi hAbove hmult (by omega) (by omega) input
  · exact (linear_beta_field_bounds F k a p chi hmult hk (by omega)).1
end Linear
end Feit.SourceUniformLinearGeneralBetaFieldsR6
