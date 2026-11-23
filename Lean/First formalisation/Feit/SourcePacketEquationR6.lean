import Feit.SourcePacketTwoColourR6
import Feit.FiniteSourceTwoColourCongruenceR6

/-! Equation 6.3's congruence for the canonical actual character of the
constructed unequal source support. Actual restriction packets, both original
cosets, the original lambda equation, fixed psi and exact GU embedding occur
in the statement. The scalar-translate and congruence conditions are derived.
Identifying the manuscript's geometric rho with this actual canonical
character remains a separate source obligation. No individual constituent
field or full staircase proposition is claimed. -/

noncomputable section
namespace Feit.SourcePacketEquationR6
open FullGreenCharacterFormulaInputR4 FullGreenFormulaClassificationInputR5
open SourcePacketCriterionR6 SourcePacketGaloisR6 SourcePacketTwoColourR6
open ActualSourceScalarLabelsR5 SourceScalarGaloisLabelsR5
open FiniteTorusCharacterFourierR3 FiniteMatrixPrimaryOrbitsR3
open FiniteUnitaryEigenKernelProfilesR3 NilpotentJordanBasisInputR3
open OrdinaryUniformRootCosetR6 FiniteSourceTwoColourTorusR6
open ScalarRootJoinCongruenceR3 FiniteSourceTwoColourCongruenceR6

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
  (k : ℕ) [NeZero k] (h2kp : (2 * k).Coprime p) (lam : Lˣ)
  (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
  (hstable : Stable (scalarFrobenius F L) k lam) (σ : ℂ ≃ₐ[ℚ] ℂ) (t : ℤ)
  (hlam : (ψ lam).val ^ ((Nat.card F : ℤ) - 1) = primitiveUnit k ^ t)

include hsep hab hlam in
theorem linear_packet_iff_gcd_dvd :
    linearPacket h hbasis hJordan hGL F L (rank k a b) (rank_pos ha hb) p ψ
        (linearScalarLabel F L p ψ k h2kp lam a b ha hb hstable) =
      linearPacket h hbasis hJordan hGL F L (rank k a b) (rank_pos ha hb) p ψ
        (linearScalarPower F L p ψ (rank k a b) σ
          (linearScalarLabel F L p ψ k h2kp lam a b ha hb hstable)) ↔
      (Nat.gcd k (Nat.card F - 1) : ℤ) ∣
        t * ((linearExponent F L p ψ k a b σ : ℤ) - 1) := by
  rw [linear_packet_iff_coset_translate h hbasis hJordan hGL hsep F L p ψ
    k h2kp lam a b ha hb hab hstable σ]
  have hq : 1 ≤ Nat.card F := Nat.card_pos
  have habs : ((Nat.card F : ℤ) - 1).natAbs = Nat.card F - 1 := by
    rw [show (Nat.card F : ℤ) - 1 = ((Nat.card F - 1 : ℕ) : ℤ) by omega]
    exact Int.natAbs_natCast _
  simpa only [habs] using exists_scalar_coset_translate_iff F L p ψ
    (scalarFrobenius F L) (Nat.card F : ℤ) (linear_power F L) (linear_cast_zero F L)
    k h2kp lam a b σ t hlam

include hsep hab hlam in
theorem linear_packet_iff_reduced_dvd :
    linearPacket h hbasis hJordan hGL F L (rank k a b) (rank_pos ha hb) p ψ
        (linearScalarLabel F L p ψ k h2kp lam a b ha hb hstable) =
      linearPacket h hbasis hJordan hGL F L (rank k a b) (rank_pos ha hb) p ψ
        (linearScalarPower F L p ψ (rank k a b) σ
          (linearScalarLabel F L p ψ k h2kp lam a b ha hb hstable)) ↔
      ((Nat.gcd k (Nat.card F - 1) /
        Nat.gcd (Nat.gcd k (Nat.card F - 1)) t.natAbs : ℕ) : ℤ) ∣
          ((linearExponent F L p ψ k a b σ : ℤ) - 1) := by
  rw [linear_packet_iff_gcd_dvd h hbasis hJordan hGL hsep F L p ψ
    k h2kp lam a b ha hb hab hstable σ t hlam]
  exact reduced_gcd_dvd_iff (Nat.gcd_pos_of_pos_left (Nat.card F - 1) (NeZero.pos k))
    t ((linearExponent F L p ψ k a b σ : ℤ) - 1)

end Linear

section Unitary
variable (hGU : UnitaryCharacterFormulaInput h hbasis hJordan)
  (hsep : UnitaryFormulaInjectivityInput h hbasis hJordan)
  (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (k : ℕ) [NeZero k] (h2kp : (2 * k).Coprime p) (lam : Lˣ)
  (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
  (hstable : Stable (inverseFrobenius F L) k lam) (σ : ℂ ≃ₐ[ℚ] ℂ) (t : ℤ)
  (hlam : (ψ lam).val ^ (-(Nat.card F : ℤ) - 1) = primitiveUnit k ^ t)

include hsep hab hlam in
theorem unitary_packet_iff_gcd_dvd :
    unitaryPacket h hbasis hJordan hGU F K L hquad e (rank k a b) (rank_pos ha hb) p ψ
        (unitaryScalarLabel F L p ψ k h2kp lam a b ha hb hstable) =
      unitaryPacket h hbasis hJordan hGU F K L hquad e (rank k a b) (rank_pos ha hb) p ψ
        (unitaryScalarPower F L p ψ (rank k a b) σ
          (unitaryScalarLabel F L p ψ k h2kp lam a b ha hb hstable)) ↔
      (Nat.gcd k (Nat.card F + 1) : ℤ) ∣
        t * ((unitaryExponent F L p ψ k a b σ : ℤ) - 1) := by
  rw [unitary_packet_iff_coset_translate h hbasis hJordan hGU hsep F K L hquad e p ψ
    k h2kp lam a b ha hb hab hstable σ]
  have habs : (-(Nat.card F : ℤ) - 1).natAbs = Nat.card F + 1 := by
    rw [show -(Nat.card F : ℤ) - 1 = -((Nat.card F + 1 : ℕ) : ℤ) by push_cast; ring]
    simp only [Int.natAbs_neg, Int.natAbs_natCast]
  simpa only [habs] using exists_scalar_coset_translate_iff F L p ψ
    (inverseFrobenius F L) (-(Nat.card F : ℤ)) (unitary_power F L) (unitary_cast_zero F L)
    k h2kp lam a b σ t hlam

include hsep hab hlam in
theorem unitary_packet_iff_reduced_dvd :
    unitaryPacket h hbasis hJordan hGU F K L hquad e (rank k a b) (rank_pos ha hb) p ψ
        (unitaryScalarLabel F L p ψ k h2kp lam a b ha hb hstable) =
      unitaryPacket h hbasis hJordan hGU F K L hquad e (rank k a b) (rank_pos ha hb) p ψ
        (unitaryScalarPower F L p ψ (rank k a b) σ
          (unitaryScalarLabel F L p ψ k h2kp lam a b ha hb hstable)) ↔
      ((Nat.gcd k (Nat.card F + 1) /
        Nat.gcd (Nat.gcd k (Nat.card F + 1)) t.natAbs : ℕ) : ℤ) ∣
          ((unitaryExponent F L p ψ k a b σ : ℤ) - 1) := by
  rw [unitary_packet_iff_gcd_dvd h hbasis hJordan hGU hsep F K L hquad e p ψ
    k h2kp lam a b ha hb hab hstable σ t hlam]
  exact reduced_gcd_dvd_iff (Nat.gcd_pos_of_pos_left (Nat.card F + 1) (NeZero.pos k))
    t ((unitaryExponent F L p ψ k a b σ : ℤ) - 1)

end Unitary
end Feit.SourcePacketEquationR6
