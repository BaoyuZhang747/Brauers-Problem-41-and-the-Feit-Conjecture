import Feit.SourcePacketCyclotomicR6
import Feit.SourceUniformCyclotomicPowerR6
import Feit.OrdinaryUniformActualLabelsR6

/-! The actual uniform constituent-packet stabilizer, round08
uniform_staircases.tex 40--52, under arbitrary automorphisms of Qab.
The original lambda, the single staircase, fixed psi and exact GU embedding
are retained. Only k prime to p is required; characteristic two is included.
The prescribed exponent acts on original psi(lambda). Canonical value
covariance, constituent transport, one-colour label translation and its
original-lambda congruence are proved dependencies. Only the inherited lower
Brauer input names the constituent permutation. No beta, individual-field,
matched-pair or whole Proposition6.2 assertion is made. -/

noncomputable section
namespace Feit.SourceUniformCyclotomicPacketR6
open FullGreenCharacterFormulaInputR4 FullGreenFormulaClassificationInputR5
open SourcePacketCriterionR6 SourcePacketCyclotomicR6 OrdinaryUniformActualLabelsR6
open ActualSourceScalarLabelsR5 SourceScalarCyclotomicLabelsR6
open FiniteTorusCharacterFourierR3 FiniteMatrixPrimaryOrbitsR3
open FiniteUnitaryEigenKernelProfilesR3 NilpotentJordanBasisInputR3
open OrdinaryUniformRootCosetR6 OrdinaryUniformTorusLabelR6
open ScalarRootJoinCongruenceR3 SourceScalarCyclotomicExponentR6
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hbasis : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInput.{0,0})

section Linear
variable (hGL : LinearCharacterFormulaInput h hbasis hJordan)
  (hsep : LinearFormulaInjectivityInput h hbasis hJordan)
  (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (k : ℕ) [NeZero k] (hkp : k.Coprime p) (lam : Lˣ)
  (a : ℕ) (ha : 0 < a)
  (hstable : Stable (scalarFrobenius F L) k lam)
  (hSL : BrauerRealisationInput (Matrix.SpecialLinearGroup (Fin (rank k a)) F))
  (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (u : ℕ) (t : ℤ)
  (hu : (σ (psiValue L p ψ lam) : ℂ) = ((ψ lam).val : ℂ) ^ u)
  (hlam : (ψ lam).val ^ ((Nat.card F : ℤ) - 1) = primitiveUnit k ^ t)

include hsep hu hlam in
theorem linear_packet_fixed_iff_gcd_dvd :
    Irr.galoisConjugate hSL σ ''
      linearPacket h hbasis hJordan hGL F L (rank k a) (rank_pos ha) p ψ
        (linearScalarLabel F L p ψ k hkp lam a ha hstable) =
      linearPacket h hbasis hJordan hGL F L (rank k a) (rank_pos ha) p ψ
        (linearScalarLabel F L p ψ k hkp lam a ha hstable) ↔
      (Nat.gcd k (Nat.card F - 1) : ℤ) ∣ t * ((u : ℤ) - 1) := by
  rw [linear_packet_fixed_iff_scalar h hbasis hJordan hGL hsep F L
    (rank k a) (rank_pos ha) p ψ σ _ hSL]
  have habs : ((Nat.card F : ℤ) - 1).natAbs = Nat.card F - 1 := by
    have hq : 1 ≤ Nat.card F := Nat.card_pos
    rw [show (Nat.card F : ℤ) - 1 = ((Nat.card F - 1 : ℕ) : ℤ) by omega]
    exact Int.natAbs_natCast _
  simpa only [linearScalarPower, linearScalarAction, linearScalarLabel, habs] using
    SourceUniformCyclotomicPowerR6.labels_power_exists_scalar_iff_gcd F L p ψ
      (scalarFrobenius F L) (Nat.card F : ℤ) (linear_power F L) (linear_cast_zero F L)
      k hkp lam hstable a ha σ u hu t hlam

include hsep hu hlam in
theorem linear_packet_fixed_iff_reduced_dvd :
    Irr.galoisConjugate hSL σ ''
      linearPacket h hbasis hJordan hGL F L (rank k a) (rank_pos ha) p ψ
        (linearScalarLabel F L p ψ k hkp lam a ha hstable) =
      linearPacket h hbasis hJordan hGL F L (rank k a) (rank_pos ha) p ψ
        (linearScalarLabel F L p ψ k hkp lam a ha hstable) ↔
      ((Nat.gcd k (Nat.card F - 1) /
        Nat.gcd (Nat.gcd k (Nat.card F - 1)) t.natAbs : ℕ) : ℤ) ∣ ((u : ℤ) - 1) := by
  rw [linear_packet_fixed_iff_gcd_dvd h hbasis hJordan hGL hsep F L p ψ
    k hkp lam a ha hstable hSL σ u t hu hlam]
  exact reduced_gcd_dvd_iff (Nat.gcd_pos_of_pos_left (Nat.card F - 1) (NeZero.pos k))
    t ((u : ℤ) - 1)
end Linear

section Unitary
variable (hGU : UnitaryCharacterFormulaInput h hbasis hJordan)
  (hsep : UnitaryFormulaInjectivityInput h hbasis hJordan)
  (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (k : ℕ) [NeZero k] (hkp : k.Coprime p) (lam : Lˣ)
  (a : ℕ) (ha : 0 < a)
  (hstable : Stable (inverseFrobenius F L) k lam)
  (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (u : ℕ) (t : ℤ)
  (hu : (σ (psiValue L p ψ lam) : ℂ) = ((ψ lam).val : ℂ) ^ u)
  (hlam : (ψ lam).val ^ (-(Nat.card F : ℤ) - 1) = primitiveUnit k ^ t)

local instance : Finite (standardGU F K hquad (rank k a)) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

local instance : Finite (standardSU F K hquad (rank k a)) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

variable (hSU : BrauerRealisationInput (standardSU F K hquad (rank k a)))

include hsep hu hlam in
theorem unitary_packet_fixed_iff_gcd_dvd :
    Irr.galoisConjugate hSU σ ''
      unitaryPacket h hbasis hJordan hGU F K L hquad e (rank k a) (rank_pos ha) p ψ
        (unitaryScalarLabel F L p ψ k hkp lam a ha hstable) =
      unitaryPacket h hbasis hJordan hGU F K L hquad e (rank k a) (rank_pos ha) p ψ
        (unitaryScalarLabel F L p ψ k hkp lam a ha hstable) ↔
      (Nat.gcd k (Nat.card F + 1) : ℤ) ∣ t * ((u : ℤ) - 1) := by
  rw [unitary_packet_fixed_iff_scalar h hbasis hJordan hGU hsep F K L hquad e
    (rank k a) (rank_pos ha) p ψ σ _ hSU]
  have habs : (-(Nat.card F : ℤ) - 1).natAbs = Nat.card F + 1 := by
    rw [show -(Nat.card F : ℤ) - 1 = -((Nat.card F + 1 : ℕ) : ℤ) by push_cast; ring]
    simp only [Int.natAbs_neg, Int.natAbs_natCast]
  simpa only [unitaryScalarPower, unitaryScalarAction, unitaryScalarLabel, habs] using
    SourceUniformCyclotomicPowerR6.labels_power_exists_scalar_iff_gcd F L p ψ
      (inverseFrobenius F L) (-(Nat.card F : ℤ)) (unitary_power F L) (unitary_cast_zero F L)
      k hkp lam hstable a ha σ u hu t hlam

include hsep hu hlam in
theorem unitary_packet_fixed_iff_reduced_dvd :
    Irr.galoisConjugate hSU σ ''
      unitaryPacket h hbasis hJordan hGU F K L hquad e (rank k a) (rank_pos ha) p ψ
        (unitaryScalarLabel F L p ψ k hkp lam a ha hstable) =
      unitaryPacket h hbasis hJordan hGU F K L hquad e (rank k a) (rank_pos ha) p ψ
        (unitaryScalarLabel F L p ψ k hkp lam a ha hstable) ↔
      ((Nat.gcd k (Nat.card F + 1) /
        Nat.gcd (Nat.gcd k (Nat.card F + 1)) t.natAbs : ℕ) : ℤ) ∣ ((u : ℤ) - 1) := by
  rw [unitary_packet_fixed_iff_gcd_dvd h hbasis hJordan hGU hsep F K L hquad e p ψ
    k hkp lam a ha hstable σ u t hu hlam hSU]
  exact reduced_gcd_dvd_iff (Nat.gcd_pos_of_pos_left (Nat.card F + 1) (NeZero.pos k))
    t ((u : ℤ) - 1)
end Unitary
end Feit.SourceUniformCyclotomicPacketR6
