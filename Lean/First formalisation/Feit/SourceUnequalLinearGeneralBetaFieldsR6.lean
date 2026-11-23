import Feit.SourceUnequalLinearBetaValueR6
import Feit.SourceUnequalGeneralBetaFieldNormalizationR6
import Feit.SourceUnequalSelectedFieldsR6
import Feit.SourceUniformSmallFieldsR6


/-! Exact field of the same canonical selected unequal beta. Total eta
multiplicity and the literal original beta value are proved upstream; that
value explicitly discharges the conditional normalization helper. Only the
larger-colour scalar of degree mass k is used, retaining original psi/lambda,
the actual unequal rows, and the same chi. Odd q derives 2k-coprimality, k=1
is allowed, and the reduced-conductor-at-most-two case uses source bounds. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace Feit.SourceUnequalLinearGeneralBetaFieldsR6
open FullGreenCharacterFormulaInputR4 FullGreenFormulaClassificationInputR5
open SourcePacketCriterionR6 SourcePacketTwoColourR6
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open FiniteSourceTwoColourTorusR6 OrdinaryUniformRootCosetR6
open OrdinaryUnequalSelectorCoordinatesR6 OrdinaryUnequalBetaCoordinatesR6
open OrdinaryUnitarySupplementCoordinatesR6 DeterminantScalarTorusR5
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open OrdinaryUnequalLengthsR6 SourceUniformAllocationShapesR6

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
  (k : ℕ) [NeZero k] (hkp : k.Coprime p) (hq : Odd (Nat.card F)) (lam : Lˣ)
  (a b : ℕ) (ha : 0 < a) (hbpos : 0<b) (hab : b<a) (hstable : Stable (scalarFrobenius F L) k lam)
  (t : ℤ)
  (hlam : (ψ lam).val ^ ((Nat.card F : ℤ)-1) = ScalarRootJoinCongruenceR3.primitiveUnit k ^ t)


variable (chi : Irr (Matrix.SpecialLinearGroup (Fin (rank k a b)) F))
  (hAbove : Irr.LiesAbove Matrix.SpecialLinearGroup.toGL chi
    (linearRho h hb hJordan hGL F L (rank k a b) (rank_pos ha hbpos) p ψ
      (linearScalarLabel F L p ψ k (SourceUnequalFieldParametersR6.two_mul_coprime F hq L p k hkp) lam a b ha hbpos hstable)))
  (hmult : characterInnerProduct (linearEta F k a b hab p : linearUpper F k a b hab → ℂ)
    ((chi : _ → ℂ) ∘ (linearUpper F k a b hab).subtype) = 1)

include ht hs hdual homega hmon hGLunip hKostka hsep hlam hAbove in
theorem beta_field_lower
    (hr : 2 < Nat.gcd k (Nat.card F-1) / Nat.gcd (Nat.gcd k (Nat.card F-1)) t.natAbs)
    (input : ComplementConjugacyInputR3.PublishedInput) :
    cyclotomicField (Nat.gcd k (Nat.card F-1) /
      Nat.gcd (Nat.gcd k (Nat.card F-1)) t.natAbs) ≤
      (linearBeta F k a b hab p chi hmult).field := by
  apply SourceUnequalGeneralBetaFieldNormalizationR6.linear_field_lower_of_original_values
    h hb hJordan hGL hsep F L p ψ k hkp hq lam a b ha hbpos hab hstable t hlam
    chi hAbove hmult hr
  intro lam0 hs0 hAbove0 x hx hxne
  refine ⟨1, one_ne_zero, ?_⟩
  simpa only [mul_one, Rat.cast_natCast] using
    SourceUnequalLinearBetaValueR6.original_beta_value
      h hb ht hs hdual homega hmon hJordan hGL hGLunip hKostka
      F L p ψ k hkp hq lam0 a b ha hbpos hab hs0 x hx hxne
      (VirtualFiberProduct.pullbackIrr (linearEquiv F k a b hab) chi)
      (linear_multiplicity F k a b hab p chi hmult) hAbove0 input

include ht hs hdual homega hmon hGLunip hKostka hsep hlam hAbove in
theorem beta_field_eq (hSL : BrauerRealisationInput (Matrix.SpecialLinearGroup (Fin (rank k a b)) F))
    (input : ComplementConjugacyInputR3.PublishedInput) :
    (linearBeta F k a b hab p chi hmult).field =
      cyclotomicField (Nat.gcd k (Nat.card F-1) /
        Nat.gcd (Nat.gcd k (Nat.card F-1)) t.natAbs) ⊔ cyclotomicField p := by
  have htotal := SourceUnequalLinearMultiplicityOneR6.total_eta_multiplicity_one
    h hb ht hs hdual homega hmon hJordan hGL hGLunip hKostka
    F L p ψ k (SourceUnequalFieldParametersR6.two_mul_coprime F hq L p k hkp) lam a b ha hbpos hab hstable
  have hupper := SourceUnequalSelectedFieldsR6.linear_beta_field_le
    h hb hJordan hGL hsep F L p ψ k (SourceUnequalFieldParametersR6.two_mul_coprime F hq L p k hkp) lam a b ha hbpos hab hstable hSL t hlam
    chi hAbove (linear_realization_multiplicity F k a b hab p chi hmult) htotal
  apply le_antisymm hupper
  apply sup_le
  · by_cases hrsmall : Nat.gcd k (Nat.card F-1) /
        Nat.gcd (Nat.gcd k (Nat.card F-1)) t.natAbs ≤ 2
    · rw [SourceUniformSmallFieldsR6.cyclotomic_small _
        (PrimitivePowerValueFieldR3.quotient_gcd_pos
          (Nat.gcd_pos_of_pos_left _ (NeZero.pos k)) t.natAbs) hrsmall]
      exact bot_le
    · exact beta_field_lower h hb ht hs hdual homega hmon hJordan hGL hGLunip hKostka hsep
        F L p ψ k hkp hq lam a b ha hbpos hab hstable t hlam chi hAbove hmult
        (by omega) input
  · exact (linear_beta_field_bounds F k a b hab p chi hmult (NeZero.pos k) hbpos).1
end Linear
end Feit.SourceUnequalLinearGeneralBetaFieldsR6
