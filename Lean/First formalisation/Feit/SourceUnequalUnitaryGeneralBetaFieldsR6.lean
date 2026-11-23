import Feit.SourceUnequalUnitaryBetaValueR6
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
namespace Feit.SourceUnequalUnitaryGeneralBetaFieldsR6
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

section Unitary
variable
  (hGU : UnitaryCharacterFormulaInput h hb hJordan)
  (hGUunip : GreenCharacterFormulaInputR3.UnitaryCharacterFormulaInput h hb hJordan)
  (hKostka : AllPartitionKostkaMultiplicityInputR3.UnitaryMultiplicityInput h hb hJordan)
  (hsep : UnitaryFormulaInjectivityInput h hb hJordan)
  (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
  (p : ℕ) [Fact p.Prime] [CharP L p] [Algebra (ZMod p) F]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (k : ℕ) [NeZero k] (hkp : k.Coprime p) (hq : Odd (Nat.card F)) (lam : Lˣ)
  (a b : ℕ) (ha : 0 < a) (hbpos : 0<b) (hab : b<a) (hstable : Stable (inverseFrobenius F L) k lam)
  (t : ℤ)
  (hlam : (ψ lam).val ^ (-(Nat.card F : ℤ)-1) = ScalarRootJoinCongruenceR3.primitiveUnit k ^ t)


local instance : Finite (standardGU F K hquad (rank k a b)) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance
local instance : Finite (standardSU F K hquad (rank k a b)) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance
local instance : Finite (SourceUnitaryStaircaseIsotypicR3.Ambient F K hquad
    (lengths k a b)) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

variable (chi : Irr (standardSU F K hquad (rank k a b)))
  (hAbove : Irr.LiesAbove (toGU F K hquad (rank k a b)) chi
    (unitaryRho h hb hJordan hGU F K L hquad e (rank k a b) (rank_pos ha hbpos) p ψ
      (unitaryScalarLabel F L p ψ k (SourceUnequalFieldParametersR6.two_mul_coprime F hq L p k hkp) lam a b ha hbpos hstable)))
  (hmult : characterInnerProduct
    (unitaryEta F K hquad k a b hab p : unitaryUpper F K hquad k a b hab → ℂ)
    ((chi : _ → ℂ) ∘ (unitaryUpper F K hquad k a b hab).subtype) = 1)

include ht hs hdual homega hmon hGUunip hKostka hsep hlam hAbove in
theorem beta_field_lower
    (hr : 2 < Nat.gcd k (Nat.card F+1) / Nat.gcd (Nat.gcd k (Nat.card F+1)) t.natAbs)
    (input : ComplementConjugacyInputR3.PublishedInput) :
    cyclotomicField (Nat.gcd k (Nat.card F+1) /
      Nat.gcd (Nat.gcd k (Nat.card F+1)) t.natAbs) ≤
      (unitaryBeta F K hquad k a b hab p chi hmult).field := by
  apply SourceUnequalGeneralBetaFieldNormalizationR6.unitary_field_lower_of_original_values
    h hb hJordan hGU hsep F K L hquad e p ψ k hkp hq lam a b ha hbpos hab hstable t hlam
    chi hAbove hmult hr
  intro lam0 hs0 hAbove0 x hx hxne
  obtain ⟨δ, hδ, _, hv⟩ := SourceUnequalUnitaryBetaValueR6.original_beta_value
      h hb ht hs hdual homega hmon hJordan hGU hGUunip hKostka
      F K L hquad e p ψ k hkp hq lam0 a b ha hbpos hab hs0 x hx hxne
      (VirtualFiberProduct.pullbackIrr (unequalAmbientEquiv F K hquad k a b hab) chi)
      (unitary_multiplicity F K hquad k a b hab p chi hmult) hAbove0 input
  exact ⟨δ, hδ, hv⟩

include ht hs hdual homega hmon hGUunip hKostka hsep hlam hAbove in
theorem beta_field_eq (hSU : BrauerRealisationInput (standardSU F K hquad (rank k a b)))
    (input : ComplementConjugacyInputR3.PublishedInput) :
    (unitaryBeta F K hquad k a b hab p chi hmult).field =
      cyclotomicField (Nat.gcd k (Nat.card F+1) /
        Nat.gcd (Nat.gcd k (Nat.card F+1)) t.natAbs) ⊔ cyclotomicField p := by
  have htotal := SourceUnequalUnitaryMultiplicityR6.total_multiplicity_one
    h hb ht hs hdual homega hmon hJordan hGUunip hKostka
    F K L hquad e p ψ k (SourceUnequalFieldParametersR6.two_mul_coprime F hq L p k hkp) lam a b ha hbpos hab hstable hGU
  have hupper := SourceUnequalSelectedFieldsR6.unitary_beta_field_le
    h hb hJordan hGU hsep F K L hquad e p ψ k (SourceUnequalFieldParametersR6.two_mul_coprime F hq L p k hkp) lam a b ha hbpos hab hstable hSU t hlam
    chi hAbove (unitary_realization_multiplicity F K hquad k a b hab p chi hmult) htotal
  apply le_antisymm hupper
  apply sup_le
  · by_cases hrsmall : Nat.gcd k (Nat.card F+1) /
        Nat.gcd (Nat.gcd k (Nat.card F+1)) t.natAbs ≤ 2
    · rw [SourceUniformSmallFieldsR6.cyclotomic_small _
        (PrimitivePowerValueFieldR3.quotient_gcd_pos
          (Nat.gcd_pos_of_pos_left _ (NeZero.pos k)) t.natAbs) hrsmall]
      exact bot_le
    · exact beta_field_lower h hb ht hs hdual homega hmon hJordan hGU hGUunip hKostka hsep
        F K L hquad e p ψ k hkp hq lam a b ha hbpos hab hstable t hlam chi hAbove hmult
        (by omega) input
  · exact (unitary_beta_field_bounds F K hquad k a b hab p chi hmult (NeZero.pos k) hbpos).1
end Unitary
end Feit.SourceUnequalUnitaryGeneralBetaFieldsR6
