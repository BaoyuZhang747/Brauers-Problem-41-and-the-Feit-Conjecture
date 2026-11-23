import Feit.SourcePacketEquationR6
import Feit.SourcePacketExponentR6

/-! Eq. 6.3 for the manuscript's prescribed exponent. It suffices that the
exponent describes sigma on the original psi-image of lambda; the manuscript
common order need not contain the whole n!-torus. The proved chosen-exponent
action gives equality of the two powers of the actual original scalar. All
packet/congruence statements are then derived, with no normalized lambda or
arbitrary-rho equality premise. Geometric family interpretation is separate. -/

noncomputable section
namespace Feit.SourcePacketPrescribedExponentR6
open SourcePacketExponentR6 SourcePacketTwoColourR6 SourcePacketCriterionR6
open SourceScalarGaloisLabelsR5 ActualSourceScalarLabelsR5
open FiniteTorusCharacterFourierR3 OrdinaryUniformRootCosetR6
open FiniteSourceTwoColourTorusR6 FiniteSourceTwoColourPowerR6
open ScalarCosetStabilizerR3 ScalarRootJoinCongruenceR3
open FiniteSourceOriginalCosetCongruenceR6

section Scalar
variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (φ : MulAut Lˣ) (Q : ℤ) (hφ : ∀ x, φ x = x ^ Q) (hQ : (Q : L) = 0)

theorem point_power_eq_of_psi_action (d : ℕ) (hd : 0 < d)
    (σ : ℂ ≃ₐ[ℚ] ℂ) (x : fixedTorus φ d) (u : ℕ)
    (hu : σ ((ψ x.val).val : ℂ) = ((ψ x.val).val : ℂ) ^ u) :
    x.val ^ exponent F L p ψ φ Q hφ hQ d hd σ = x.val ^ u := by
  have he := (exponent_psi F L p ψ φ Q hφ hQ d hd σ x).symm.trans hu
  apply ψ.injective
  apply Subtype.ext
  apply Units.ext
  simpa only [map_pow, Subgroup.coe_pow, Units.val_pow_eq_pow_val] using he

theorem support_power_eq (k : ℕ) [NeZero k] (h2kp : (2 * k).Coprime p)
    (lam : Lˣ) (hstable : Stable φ k lam) (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (σ : ℂ ≃ₐ[ℚ] ℂ) (u : ℕ)
    (hu : σ ((ψ lam).val : ℂ) = ((ψ lam).val : ℂ) ^ u) :
    lam ^ sourceExponent F p ψ φ Q hφ hQ k a b σ = lam ^ u := by
  let x := toTorus φ (2 * k) lam (largeStable φ k lam hstable) F p ψ h2kp
    (rank k a b) (two_k_le_rank k ha hb) ⟨lam, self_mem_support _ _⟩
  exact point_power_eq_of_psi_action F L p ψ φ Q hφ hQ
    (rank k a b).factorial (Nat.factorial_pos _) σ x u hu

include F hφ hQ in
theorem coset_translate_power_iff (k : ℕ) [NeZero k] (h2kp : (2 * k).Coprime p)
    (lam : Lˣ) (u : ℕ) (t : ℤ)
    (hlam : (ψ lam).val ^ (Q - 1) = primitiveUnit k ^ t) :
    (∃ c : fixedTorus φ 1, coset k (c.val * lam) = coset k (lam ^ u)) ↔
      (Nat.gcd k (Q - 1).natAbs : ℤ) ∣ t * ((u : ℤ) - 1) := by
  rw [translate_exists_iff (rootsOfUnity k L) (fixedTorus φ 1),
    ScalarTorusCardinalityR3.fixedTorus_eq_rootsOfUnity L φ Q hφ 1]
  simp only [pow_one]
  have he : lam⁻¹ * lam ^ u = lam ^ ((u : ℤ) - 1) := by
    rw [zpow_sub, zpow_natCast, zpow_one]
    exact mul_comm _ _
  rw [he]
  apply source_signed_original_mem_join_iff F L p ψ k (Q - 1) (NeZero.pos k)
  · simpa only [pow_one] using
      SourceScalarTorusConventionR4.denominator_ne_zero L Q hQ 1 Nat.one_pos
  · exact h2kp.coprime_dvd_left (dvd_mul_left k 2)
  · simpa only [pow_one] using
      SourceScalarTorusConventionR4.order_coprime L p Q hQ 1 Nat.one_pos
  · exact hlam
end Scalar

open FullGreenCharacterFormulaInputR4 FullGreenFormulaClassificationInputR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open NilpotentJordanBasisInputR3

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
  (hstable : Stable (scalarFrobenius F L) k lam) (σ : ℂ ≃ₐ[ℚ] ℂ) (u : ℕ) (t : ℤ)
  (hu : σ ((ψ lam).val : ℂ) = ((ψ lam).val : ℂ) ^ u)
  (hlam : (ψ lam).val ^ ((Nat.card F : ℤ) - 1) = primitiveUnit k ^ t)

include hsep hab hu hlam in
theorem linear_packet_iff_gcd_dvd :
    linearPacket h hbasis hJordan hGL F L (rank k a b) (rank_pos ha hb) p ψ
        (linearScalarLabel F L p ψ k h2kp lam a b ha hb hstable) =
      linearPacket h hbasis hJordan hGL F L (rank k a b) (rank_pos ha hb) p ψ
        (linearScalarPower F L p ψ (rank k a b) σ
          (linearScalarLabel F L p ψ k h2kp lam a b ha hb hstable)) ↔
      (Nat.gcd k (Nat.card F - 1) : ℤ) ∣ t * ((u : ℤ) - 1) := by
  rw [linear_packet_iff_coset_translate h hbasis hJordan hGL hsep F L p ψ
    k h2kp lam a b ha hb hab hstable σ]
  have hp := support_power_eq F L p ψ (scalarFrobenius F L) (Nat.card F : ℤ)
    (linear_power F L) (linear_cast_zero F L) k h2kp lam hstable a b ha hb σ u hu
  change lam ^ linearExponent F L p ψ k a b σ = lam ^ u at hp
  rw [hp]
  have habs : ((Nat.card F : ℤ) - 1).natAbs = Nat.card F - 1 := by
    have hq : 1 ≤ Nat.card F := Nat.card_pos
    rw [show (Nat.card F : ℤ) - 1 = ((Nat.card F - 1 : ℕ) : ℤ) by omega]
    exact Int.natAbs_natCast _
  simpa only [habs] using coset_translate_power_iff F L p ψ (scalarFrobenius F L)
    (Nat.card F : ℤ) (linear_power F L) (linear_cast_zero F L) k h2kp lam u t hlam

include hsep hab hu hlam in
theorem linear_packet_iff_reduced_dvd :
    linearPacket h hbasis hJordan hGL F L (rank k a b) (rank_pos ha hb) p ψ
        (linearScalarLabel F L p ψ k h2kp lam a b ha hb hstable) =
      linearPacket h hbasis hJordan hGL F L (rank k a b) (rank_pos ha hb) p ψ
        (linearScalarPower F L p ψ (rank k a b) σ
          (linearScalarLabel F L p ψ k h2kp lam a b ha hb hstable)) ↔
      ((Nat.gcd k (Nat.card F - 1) /
        Nat.gcd (Nat.gcd k (Nat.card F - 1)) t.natAbs : ℕ) : ℤ) ∣ ((u : ℤ) - 1) := by
  rw [linear_packet_iff_gcd_dvd h hbasis hJordan hGL hsep F L p ψ
    k h2kp lam a b ha hb hab hstable σ u t hu hlam]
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
  (k : ℕ) [NeZero k] (h2kp : (2 * k).Coprime p) (lam : Lˣ)
  (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
  (hstable : Stable (inverseFrobenius F L) k lam) (σ : ℂ ≃ₐ[ℚ] ℂ) (u : ℕ) (t : ℤ)
  (hu : σ ((ψ lam).val : ℂ) = ((ψ lam).val : ℂ) ^ u)
  (hlam : (ψ lam).val ^ (-(Nat.card F : ℤ) - 1) = primitiveUnit k ^ t)

include hsep hab hu hlam in
theorem unitary_packet_iff_gcd_dvd :
    unitaryPacket h hbasis hJordan hGU F K L hquad e (rank k a b) (rank_pos ha hb) p ψ
        (unitaryScalarLabel F L p ψ k h2kp lam a b ha hb hstable) =
      unitaryPacket h hbasis hJordan hGU F K L hquad e (rank k a b) (rank_pos ha hb) p ψ
        (unitaryScalarPower F L p ψ (rank k a b) σ
          (unitaryScalarLabel F L p ψ k h2kp lam a b ha hb hstable)) ↔
      (Nat.gcd k (Nat.card F + 1) : ℤ) ∣ t * ((u : ℤ) - 1) := by
  rw [unitary_packet_iff_coset_translate h hbasis hJordan hGU hsep F K L hquad e p ψ
    k h2kp lam a b ha hb hab hstable σ]
  have hp := support_power_eq F L p ψ (inverseFrobenius F L) (-(Nat.card F : ℤ))
    (unitary_power F L) (unitary_cast_zero F L) k h2kp lam hstable a b ha hb σ u hu
  change lam ^ unitaryExponent F L p ψ k a b σ = lam ^ u at hp
  rw [hp]
  have habs : (-(Nat.card F : ℤ) - 1).natAbs = Nat.card F + 1 := by
    rw [show -(Nat.card F : ℤ) - 1 = -((Nat.card F + 1 : ℕ) : ℤ) by push_cast; ring]
    simp only [Int.natAbs_neg, Int.natAbs_natCast]
  simpa only [habs] using coset_translate_power_iff F L p ψ (inverseFrobenius F L)
    (-(Nat.card F : ℤ)) (unitary_power F L) (unitary_cast_zero F L) k h2kp lam u t hlam

include hsep hab hu hlam in
theorem unitary_packet_iff_reduced_dvd :
    unitaryPacket h hbasis hJordan hGU F K L hquad e (rank k a b) (rank_pos ha hb) p ψ
        (unitaryScalarLabel F L p ψ k h2kp lam a b ha hb hstable) =
      unitaryPacket h hbasis hJordan hGU F K L hquad e (rank k a b) (rank_pos ha hb) p ψ
        (unitaryScalarPower F L p ψ (rank k a b) σ
          (unitaryScalarLabel F L p ψ k h2kp lam a b ha hb hstable)) ↔
      ((Nat.gcd k (Nat.card F + 1) /
        Nat.gcd (Nat.gcd k (Nat.card F + 1)) t.natAbs : ℕ) : ℤ) ∣ ((u : ℤ) - 1) := by
  rw [unitary_packet_iff_gcd_dvd h hbasis hJordan hGU hsep F K L hquad e p ψ
    k h2kp lam a b ha hb hab hstable σ u t hu hlam]
  exact reduced_gcd_dvd_iff (Nat.gcd_pos_of_pos_left (Nat.card F + 1) (NeZero.pos k))
    t ((u : ℤ) - 1)
end Unitary
end Feit.SourcePacketPrescribedExponentR6
