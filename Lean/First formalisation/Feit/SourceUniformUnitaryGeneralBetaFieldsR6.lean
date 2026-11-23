import Feit.SourceUniformUnitaryBetaValueR6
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
namespace Feit.SourceUniformUnitaryGeneralBetaFieldsR6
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
  (k : ℕ) [NeZero k] (hkp : k.Coprime p) (lam : Lˣ)
  (a : ℕ) (ha : 0 < a) (hstable : Stable (inverseFrobenius F L) k lam)
  (b : ℤ)
  (hlam : (ψ lam).val ^ (-(Nat.card F : ℤ)-1) = ScalarRootJoinCongruenceR3.primitiveUnit k ^ b)

local instance : Finite (standardGU F K hquad (rank k a)) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance
local instance : Finite (standardSU F K hquad (rank k a)) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance
local instance : Finite (SourceUnitaryStaircaseIsotypicR3.Ambient F K hquad
    (uniformLengths k a)) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

variable (chi : Irr (standardSU F K hquad (rank k a)))
  (hAbove : Irr.LiesAbove (toGU F K hquad (rank k a)) chi
    (unitaryRho h hb hJordan hGU F K L hquad e (rank k a) (rank_pos ha) p ψ
      (unitaryScalarLabel F L p ψ k hkp lam a ha hstable)))
  (hmult : characterInnerProduct
    (unitaryEta F K hquad k a p : unitaryUpper F K hquad k a → ℂ)
    ((chi : _ → ℂ) ∘ (unitaryUpper F K hquad k a).subtype) = 1)

include ht hs hdual homega hmon hGUunip hKostka hsep hlam hAbove in
theorem beta_field_lower (ha2 : 2 ≤ a)
    (hr : 2 < Nat.gcd k (Nat.card F+1) / Nat.gcd (Nat.gcd k (Nat.card F+1)) b.natAbs)
    (input : ComplementConjugacyInputR3.PublishedInput) :
    cyclotomicField (Nat.gcd k (Nat.card F+1) /
      Nat.gcd (Nat.gcd k (Nat.card F+1)) b.natAbs) ≤
      (unitaryBeta F K hquad k a p chi hmult).field := by
  apply SourceUniformGeneralBetaFieldNormalizationR6.unitary_field_lower_of_original_values
    h hb hJordan hGU hsep F K L hquad e p ψ k hkp lam a ha hstable b hlam chi hAbove hmult hr
  intro lam0 hs0 hAbove0 x hx hxne
  exact SourceUniformUnitaryBetaValueR6.original_beta_value
    h hb ht hs hdual homega hmon hJordan hGU hGUunip hKostka
    F K L hquad e p ψ k hkp lam0 a ha ha2 hs0 x hx hxne
    (VirtualFiberProduct.pullbackIrr (unitaryAmbientEquiv F K hquad k a) chi)
    (unitary_multiplicity F K hquad k a p chi hmult) hAbove0 input

include ht hs hdual homega hmon hGUunip hKostka hsep hlam hAbove in
theorem beta_field_eq (hk : 2 ≤ k)
    (hSU : BrauerRealisationInput (standardSU F K hquad (rank k a)))
    (input : ComplementConjugacyInputR3.PublishedInput) :
    (unitaryBeta F K hquad k a p chi hmult).field =
      cyclotomicField (Nat.gcd k (Nat.card F+1) /
        Nat.gcd (Nat.gcd k (Nat.card F+1)) b.natAbs) ⊔ cyclotomicField p := by
  have htotal := SourceUniformUnitaryMultiplicityR6.total_multiplicity_one
    h hb ht hs hdual homega hmon hJordan hGUunip hKostka
    F K L hquad e p ψ k hkp lam a ha hstable hGU
  by_cases haone : a = 1
  · subst a
    exact SourceUniformCanonicalBetaFieldsR6.unitary_beta_field_eq
      h hb hJordan hGU hsep F K L hquad e p ψ k hkp lam hstable b hlam
      chi hAbove hmult hk hSU htotal
  have hupper := SourceUniformSelectedFieldsR6.unitary_beta_field_le
    h hb hJordan hGU hsep F K L hquad e p ψ k hkp hk lam a ha hstable hSU b hlam
    chi hAbove (unitary_realization_multiplicity F K hquad k a p chi hmult) htotal
  apply le_antisymm hupper
  apply sup_le
  · by_cases hrsmall : Nat.gcd k (Nat.card F+1) /
        Nat.gcd (Nat.gcd k (Nat.card F+1)) b.natAbs ≤ 2
    · rw [SourceUniformSmallFieldsR6.cyclotomic_small _
        (PrimitivePowerValueFieldR3.quotient_gcd_pos
          (Nat.gcd_pos_of_pos_left _ (NeZero.pos k)) b.natAbs) hrsmall]
      exact bot_le
    · exact beta_field_lower h hb ht hs hdual homega hmon hJordan
        hGU hGUunip hKostka hsep F K L hquad e p ψ k hkp lam a ha hstable b hlam
        chi hAbove hmult (by omega) (by omega) input
  · exact (unitary_beta_field_bounds F K hquad k a p chi hmult hk (by omega)).1
end Unitary
end Feit.SourceUniformUnitaryGeneralBetaFieldsR6
