import Feit.OddDOriginalCanonicalTwistR57
import Feit.TorusFourierCoefficientFieldR3
import Feit.CyclotomicParityNormalization

/-! A focused original y1 upper-field application. For coefficient automorphisms
fixing CF4, the SAME adjoint parameter is fixed by the coefficient power.
The actual regular-dual lift differs only by a rational kernel element. The
retained SV and central-twist clauses and rational equal-cusp/staircase labels
therefore preserve the SAME ordinary restriction packet.

This does not prove preservation for every central-character-fixing automorphism,
nor the full beta field equality. Actual canonical/Jordan/regular-dual source
applicability is retained. No inverse conjugator, component defect, chosen torus
transport or evaluated central charge is needed for this smaller Galois group. -/
noncomputable section
set_option Elab.async false
namespace Feit.OddDOriginalY1FourFixedPacketR67

private theorem four_fixed_power_data
    (e : ℕ) (he : 0 < e)
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (tau : ℂ ≃ₐ[ℚ] ℂ)
    (hcompat : ∀ z : cyclotomicClosure, (sigma z : ℂ) = tau (z : ℂ))
    (hfour : ∀ z : cyclotomicClosure, (z : ℂ) ∈ cyclotomicField 4 → sigma z = z) :
    ∃ b : ℕ, Nat.Coprime b e ∧ b % 4 = 1 ∧
      ∀ z : cyclotomicClosure, z ^ e = 1 → sigma z = z ^ b := by
  have hm : 0 < 4 * e := Nat.mul_pos (by decide) he
  obtain ⟨b, _, hcop, hpower⟩ :=
    TorusFourierCoefficientFieldR3.exists_root_power_action hm
      (Complex.isPrimitiveRoot_exp (4 * e) hm.ne') tau
  have hImem : Complex.I ∈ cyclotomicField 4 :=
    mem_cyclotomicField_of_pow_eq_one Complex.I_pow_four
  let iClosure : cyclotomicClosure :=
    ⟨Complex.I, (cyclotomicField_le_closure (by decide : 0 < 4)) hImem⟩
  have htI : tau Complex.I = Complex.I := by
    have hv := congrArg (fun z : cyclotomicClosure => (z : ℂ)) (hfour iClosure hImem)
    exact (hcompat iClosure).symm.trans hv
  have hIpower : Complex.I ^ (4 * e) = 1 := by
    rw [pow_mul, Complex.I_pow_four, one_pow]
  have hmod : b % 4 = 1 :=
    OddDOriginalRationalPowerR57.original_charge_exponent 0 1 b (by decide)
      Complex.I (by simp) ((hpower Complex.I hIpower).symm.trans htI)
  refine ⟨b, hcop.of_dvd_right (dvd_mul_left e 4), hmod, ?_⟩
  intro z hz
  apply Subtype.ext
  change (sigma z : ℂ) = (z : ℂ) ^ b
  rw [hcompat]
  apply hpower
  have hzC : (z : ℂ) ^ e = 1 :=
    congrArg (fun w : cyclotomicClosure => (w : ℂ)) hz
  rw [Nat.mul_comm 4 e, pow_mul, hzC, one_pow]

/-- Original equal-cusp packet preservation for the CF4-fixed Galois subgroup.
The output includes its literal rational kernel witness and the same-rho twist. -/
theorem original_four_fixed_packet
    {G D Dtilde : Type*} [Group G] [Finite G] [Group D] [Group Dtilde]
    (N : Subgroup G) [N.Normal]
    (Ftilde : Dtilde →* Dtilde) (q : Dtilde →* D)
    (s : D) (hs4 : s ^ 4 = 1)
    (sTilde : Dtilde) (hqs : q sTilde = s) (hFsTilde : Ftilde sTilde = sTilde)
    (R : Subgroup Dtilde) (hR : ∀ x, x ∈ R ↔ Ftilde x = x)
    {O J HO HJ : Type*} [Group HO] [Group HJ]
    (orthogonal : O → Irr HO) (typeA : J → Irr HJ)
    (hOrthogonal : Function.Injective orthogonal) (hTypeA : Function.Injective typeA)
    (cusp : O) (staircase : J)
    (hCuspRat : ∀ x, ∃ a : ℚ, orthogonal cusp x = (a : ℂ))
    (hStaircaseRat : ∀ x, ∃ a : ℚ, typeA staircase x = (a : ℂ))
    (coefficientO : (ℂ ≃ₐ[ℚ] ℂ) → O → O)
    (coefficientJ : (ℂ ≃ₐ[ℚ] ℂ) → J → J)
    (coefficientTuple : (ℂ ≃ₐ[ℚ] ℂ) → O × O × J → O × O × J)
    (hCoefficientO : ∀ t v x, orthogonal (coefficientO t v) x = t (orthogonal v x))
    (hCoefficientJ : ∀ t j x, typeA (coefficientJ t j) x = t (typeA j x))
    (hCoefficientTuple : ∀ t (v w : O) (j : J),
      coefficientTuple t (v, w, j) = (coefficientO t v, coefficientO t w, coefficientJ t j))
    (lineEquiv : ↥(q.ker ⊓ R) ≃* (G ⧸ N →* ℂˣ))
    (character : Dtilde → O × O × J → Irr G)
    (hG : BrauerRealisationInput G) (hN : BrauerRealisationInput N)
    (hcomplex : ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      ∃ tau : ℂ ≃ₐ[ℚ] ℂ,
        ∀ z : cyclotomicClosure, (sigma z : ℂ) = tau (z : ℂ))
    (hSV : ∀ (sigma0 : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
      (tau0 : ℂ ≃ₐ[ℚ] ℂ) (r : ℕ),
      (∀ z : cyclotomicClosure, (sigma0 z : ℂ) = tau0 (z : ℂ)) →
      Nat.Coprime r (Monoid.exponent G) →
      (∀ z : cyclotomicClosure, z ^ Monoid.exponent G = 1 → sigma0 z = z ^ r) →
      ∀ label, Irr.galoisConjugate hG sigma0 (character sTilde label) =
        character (sTilde ^ r) (coefficientTuple tau0 label))
    (hCentral : ∀ z : ↥(q.ker ⊓ R), ∀ label,
      character (sTilde * z) label =
        (character sTilde label).twist ((lineEquiv z).comp (QuotientGroup.mk' N)))
    (rho : Irr G) (hrho : rho = character sTilde (cusp, cusp, staircase))
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hfour : ∀ z : cyclotomicClosure, (z : ℂ) ∈ cyclotomicField 4 → sigma z = z) :
    ∃ b : ℕ, Nat.Coprime b (Monoid.exponent G) ∧ b % 4 = 1 ∧ s ^ b = s ∧
      ∃ z : ↥(q.ker ⊓ R), (z : Dtilde) = sTilde⁻¹ * sTilde ^ b ∧
        let nu : G →* ℂˣ := (lineEquiv z).comp (QuotientGroup.mk' N)
        (∀ n : N, nu n = 1) ∧ Irr.galoisConjugate hG sigma rho = rho.twist nu ∧
        ∀ psi : Irr N,
          Irr.LiesAbove N.subtype (Irr.galoisConjugate hN sigma psi) rho ↔
            Irr.LiesAbove N.subtype psi rho := by
  obtain ⟨tau, hcompat⟩ := hcomplex sigma
  have he : 0 < Monoid.exponent G := Nat.pos_of_ne_zero Monoid.exponent_ne_zero_of_finite
  obtain ⟨b, hcop, hmod, hpower⟩ := four_fixed_power_data (Monoid.exponent G) he
    sigma tau hcompat hfour
  have hsb : s ^ b = s := by rw [pow_eq_pow_mod b hs4, hmod, pow_one]
  let z0 : Dtilde := sTilde⁻¹ * sTilde ^ b
  have hqz : q z0 = 1 := by
    dsimp only [z0]
    rw [map_mul, map_inv, map_pow, hqs, hsb, inv_mul_cancel]
  have hFz : Ftilde z0 = z0 := by
    dsimp only [z0]
    rw [map_mul, map_inv, map_pow, hFsTilde]
  let z : ↥(q.ker ⊓ R) := ⟨z0, hqz, (hR z0).mpr hFz⟩
  have hprod : sTilde * (z : Dtilde) = sTilde ^ b := by
    change sTilde * (sTilde⁻¹ * sTilde ^ b) = sTilde ^ b
    rw [← mul_assoc, mul_inv_cancel, one_mul]
  have hcoeff : coefficientTuple tau (cusp, cusp, staircase) = (cusp, cusp, staircase) :=
    OddDEqualCuspLabelInvarianceR57.tuple_coefficient_fixed orthogonal typeA
      hOrthogonal hTypeA tau (coefficientO tau) (coefficientJ tau)
      (hCoefficientO tau) (hCoefficientJ tau) (coefficientTuple tau)
      (hCoefficientTuple tau) cusp staircase hCuspRat hStaircaseRat
  let nu : G →* ℂˣ := (lineEquiv z).comp (QuotientGroup.mk' N)
  have hnu : ∀ n : N, nu n = 1 := by
    intro n
    change lineEquiv z ((n : G) : G ⧸ N) = 1
    rw [(QuotientGroup.eq_one_iff (n : G)).mpr n.property, map_one]
  have htwist : Irr.galoisConjugate hG sigma rho = rho.twist nu := by
    rw [hrho]
    have hc := hCentral z (cusp, cusp, staircase)
    rw [hprod] at hc
    exact (hSV sigma tau b hcompat hcop hpower (cusp, cusp, staircase)).trans
      ((congrArg (character (sTilde ^ b)) hcoeff).trans hc)
  exact ⟨b, hcop, hmod, hsb, z, rfl, hnu, htwist,
    fun psi => OriginalCentralTwistPacketR57.liesAbove_iff N hG hN sigma rho nu hnu htwist psi⟩

end Feit.OddDOriginalY1FourFixedPacketR67
