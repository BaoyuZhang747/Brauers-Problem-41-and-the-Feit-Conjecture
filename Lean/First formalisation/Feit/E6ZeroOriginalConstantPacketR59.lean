import Feit.E6ZeroOriginalRepeatedCharacterR59
import Feit.E6FaithfulOrbitFieldsR54
import Feit.OrdinaryCyclotomicPacketsR6
import Feit.OrdinaryPacketAutomorphismR6

/-! The SAME original constant-label restriction packet. The actual GM
construction supplies the natural diagonal C3 torsor on literal constituents;
it does not supply constituent rationality or a fixed constituent. Positive
domain pullback, actual field/graph squares and the original torus generator
derive those outcomes using the retained odd-torsor theorem. The diagonal
representative is not assumed to have order three. -/
noncomputable section
set_option Elab.async false
open scoped Classical
namespace Feit.E6ZeroOriginalConstantPacketR59
open E6ZeroCyclicLabelsR53

private theorem field_bot_of_cubic_real {A : Type*} (chi : A → ℂ)
    (hupper : characterField chi ≤ cyclotomicField 3)
    (hreal : ∀ a, star (chi a) = chi a) : characterField chi = ⊥ := by
  by_contra hnotBot
  letI : FiniteDimensional ℚ (characterField chi) := FiniteDimensional.of_injective
    (IntermediateField.inclusion hupper).toLinearMap
    (IntermediateField.inclusion hupper).injective
  have hpos : 0 < Module.finrank ℚ (characterField chi) := Module.finrank_pos
  have hneOne : Module.finrank ℚ (characterField chi) ≠ 1 := by
    intro h
    exact hnotBot (IntermediateField.finrank_eq_one_iff.mp h)
  have hdegree : Module.finrank ℚ (cyclotomicField 3) = 2 := by
    rw [cyclotomicField_finrank]
    decide
  have heq : characterField chi = cyclotomicField 3 := by
    apply IntermediateField.eq_of_le_of_finrank_le hupper
    change Module.finrank ℚ (cyclotomicField 3) ≤ Module.finrank ℚ (characterField chi)
    omega
  exact E6ZeroOrientedFullActorR57.cubic_not_real chi heq hreal

/-- Constant labels make the SAME canonical upper rational. The two value
premises are supplied by the retained original JordanInputs application. -/
theorem constant_upper_rational {T : Type*} [Group T]
    (family : Triple 3 → Irr T) (i : Triple 3) (hi : Fixed i)
    (hupper : (family i).field ≤ cyclotomicField 3)
    (hconjugate : ∀ t, star (family i t) = family (flip i) t) :
    (family i).field = ⊥ := by
  have hfinite : ∀ j : Triple 3, Fixed j → flip j = j := by decide
  exact field_bot_of_cubic_real (family i) hupper
    (fun t => (hconjugate t).trans (congrArg (fun j => family j t) (hfinite i hi)))

abbrev C3 := Multiplicative (ZMod 3)
def generator : C3 := Multiplicative.ofAdd 1

private theorem generator_cases (c : C3) :
    c = 1 ∨ c = generator ∨ c = generator ^ 2 := by
  have h : ∀ c : C3, c = 1 ∨ c = generator ∨ c = generator ^ 2 := by decide
  exact h c

variable {T N : Type} [Group T] [Finite T] [Group N] [Finite N]

abbrev Packet (j : N →* T) (rho : Irr T) :=
  {theta : Irr N // Irr.LiesAbove j theta rho}

private def domainMap (j : N →* T) (rho : Irr T)
    (a : MulAut N) (b : MulAut T)
    (hsquare : ∀ n, j (a n) = b (j n))
    (hupper : ∀ t, rho (b t) = rho t) (theta : Packet j rho) : Packet j rho := by
  have hcov : Irr.automorphism b.symm rho = rho.twist 1 := by
    rw [Irr.twist_one]
    apply Irr.ext
    intro t
    simpa only [Irr.automorphism_apply, MulEquiv.symm_symm] using hupper t
  have hmem := OrdinaryPacketAutomorphismR6.liesAbove_of_twist_covariance
    j a.symm b.symm (OrdinaryPacketAutomorphismR6.inverse_square j a b hsquare)
    rho theta.val 1 (fun n => rfl) hcov theta.property
  have heq : Irr.automorphism a.symm theta.val = Irr.domainConjugate a theta.val := by
    apply Irr.ext
    intro n
    simp only [Irr.automorphism_apply, MulEquiv.symm_symm, Irr.domainConjugate_apply]
  exact ⟨Irr.domainConjugate a theta.val, heq ▸ hmem⟩

private def coefficientMap (j : N →* T) (rho : Irr T)
    (hT : BrauerRealisationInput T) (hN : BrauerRealisationInput N)
    (hrational : rho.field = ⊥)
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (theta : Packet j rho) : Packet j rho := by
  have hfix : Irr.galoisConjugate hT sigma rho = rho := by
    apply (Irr.galoisConjugate_eq_self_iff hT sigma rho).mpr
    rw [hrational]
    intro x hx
    obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp hx
    have he : x = algebraMap ℚ cyclotomicClosure q := by
      apply Subtype.ext
      simpa using hq.symm
    rw [he, sigma.commutes]
  have hv (t : T) : rho t = (sigma (rho.closureValue t) : ℂ) := by
    simpa only [Irr.galoisConjugate_apply] using
      (congrArg (fun chi : Irr T => chi t) hfix).symm
  have he := OrdinaryCyclotomicPacketsR6.packet_image_of_values j sigma rho rho hN hv
  have hm : Irr.galoisConjugate hN sigma theta.val ∈
      Irr.galoisConjugate hN sigma '' {chi : Irr N | Irr.LiesAbove j chi rho} :=
    ⟨theta.val, theta.property, rfl⟩
  rw [he] at hm
  exact ⟨Irr.galoisConjugate hN sigma theta.val, hm⟩

variable (j : N →* T) (rho : Irr T) [Torsor C3 (Packet j rho)]
  (delta : MulAut N)
  (htranslate : ∀ (theta : Packet j rho) n,
    (generator • theta).val n = theta.val (delta n))

include htranslate in
private theorem translation_power (n : ℕ) (theta : Packet j rho) (x : N) :
    (generator ^ n • theta).val x = theta.val ((delta ^ n) x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
      rw [pow_succ', mul_smul, htranslate, ih]
      simp only [pow_succ, MulAut.mul_apply]

include htranslate in
private theorem translation_inverse (theta : Packet j rho) (x : N) :
    (generator⁻¹ • theta).val x = theta.val (delta.symm x) := by
  have h := htranslate (generator⁻¹ • theta) (delta.symm x)
  simpa only [smul_inv_smul, MulEquiv.apply_symm_apply] using h.symm

include htranslate in
/-- Every member of the literal original packet is rational and field-fixed;
there is exactly one graph-fixed member. All coefficient/domain operations
and the affine inversion law are constructed from actual value squares. -/
theorem packet_inputs
    (hT : BrauerRealisationInput T) (hN : BrauerRealisationInput N)
    (hrational : rho.field = ⊥)
    (gamma phi : MulAut N) (gammaT phiT : MulAut T)
    (hgammaSquare : ∀ n, j (gamma n) = gammaT (j n))
    (hphiSquare : ∀ n, j (phi n) = phiT (j n))
    (hgammaUpper : ∀ t, rho (gammaT t) = rho t)
    (hphiUpper : ∀ t, rho (phiT t) = rho t)
    (hgammaDelta : ∀ x, delta (gamma x) = gamma (delta.symm x))
    (p : ℕ) (hp : p % 3 = 1)
    (hphiDelta : ∀ x, phi (delta x) = (delta ^ p) (phi x))
    (hcommute : Function.Commute gamma phi) :
    (∀ theta : Packet j rho, theta.val.field = ⊥) ∧
    (∀ (theta : Packet j rho) x, theta.val (phi x) = theta.val x) ∧
    ∃! theta : Packet j rho, ∀ x, theta.val (gamma x) = theta.val x := by
  let iota := domainMap j rho gamma gammaT hgammaSquare hgammaUpper
  let fieldMap := domainMap j rho phi phiT hphiSquare hphiUpper
  have hiotaValue (theta : Packet j rho) (x : N) :
      (iota theta).val x = theta.val (gamma x) :=
    Irr.domainConjugate_apply gamma theta.val x
  have hfieldValue (theta : Packet j rho) (x : N) :
      (fieldMap theta).val x = theta.val (phi x) :=
    Irr.domainConjugate_apply phi theta.val x
  have hgraphOne (theta : Packet j rho) :
      iota (generator • theta) = generator⁻¹ • iota theta := by
    apply Subtype.ext
    apply Irr.ext
    intro x
    rw [hiotaValue, htranslate, translation_inverse j rho delta htranslate,
      hiotaValue, hgammaDelta]
  have hgraph : OddAffineTorsor.IsAffineInversion (G := C3) iota := by
    intro c theta
    rcases generator_cases c with rfl | rfl | rfl
    · simp
    · exact hgraphOne theta
    · rw [pow_two, mul_smul, hgraphOne, hgraphOne, ← mul_smul]
      simp only [mul_inv_rev]
  have hcard : Nat.card C3 = 3 := by simp [C3]
  have hcoefficient (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
      (theta : Packet j rho) :
      coefficientMap j rho hT hN hrational sigma theta = theta := by
    let s := coefficientMap j rho hT hN hrational sigma
    have hsValue (theta : Packet j rho) (x : N) :
        (s theta).val x = (sigma (theta.val.closureValue x) : ℂ) :=
      Irr.galoisConjugate_apply hN sigma theta.val x
    have hs : Function.Commute iota s := by
      intro t
      apply Subtype.ext
      exact (Irr.galoisConjugate_domainConjugate hN sigma gamma t.val).symm
    have hsOne (t : Packet j rho) : s (generator • t) = generator • s t := by
      apply Subtype.ext
      apply Irr.ext
      intro x
      rw [hsValue, htranslate, hsValue]
      congr 2
      apply Subtype.ext
      simpa only [Irr.closureValue_coe] using htranslate t x
    have hsc (c : C3) (t : Packet j rho) : s (c • t) = c • s t := by
      rcases generator_cases c with rfl | rfl | rfl
      · simp
      · exact hsOne t
      · simp only [pow_two, mul_smul, hsOne]
    exact E6FaithfulOrbitFieldsR54.commuting_map_identity hcard iota hgraph s hs hsc theta
  have hfieldOne (theta : Packet j rho) :
      fieldMap (generator • theta) = generator • fieldMap theta := by
    have hg3 : generator ^ 3 = (1 : C3) := by decide
    have hp' : p = 3 * (p / 3) + 1 := by omega
    have hgp : generator ^ p = generator := by
      rw [hp', pow_add, pow_mul, hg3, one_pow, one_mul, pow_one]
    apply Subtype.ext
    apply Irr.ext
    intro x
    rw [hfieldValue, htranslate, htranslate, hfieldValue, hphiDelta]
    have h := translation_power j rho delta htranslate p theta (phi x)
    rw [hgp, htranslate] at h
    exact h
  have hfieldCommute : Function.Commute iota fieldMap := by
    intro theta
    apply Subtype.ext
    apply Irr.ext
    intro x
    simpa only [hiotaValue, hfieldValue] using congrArg theta.val (hcommute x).symm
  have hfieldTranslate (c : C3) (theta : Packet j rho) :
      fieldMap (c • theta) = c • fieldMap theta := by
    rcases generator_cases c with rfl | rfl | rfl
    · simp
    · exact hfieldOne theta
    · simp only [pow_two, mul_smul, hfieldOne]
  have hfield (theta : Packet j rho) : fieldMap theta = theta :=
    E6FaithfulOrbitFieldsR54.commuting_map_identity hcard iota hgraph
      fieldMap hfieldCommute hfieldTranslate theta
  refine ⟨?_, ?_, ?_⟩
  · intro theta
    apply le_antisymm
    · apply (Irr.field_le_iff_galois_fixed_numberField_r2 hN theta.val ⊥ bot_le).mpr
      intro sigma
      exact congrArg Subtype.val (hcoefficient sigma.val theta)
    · exact bot_le
  · intro theta x
    simpa only [hfieldValue] using
      congrArg (fun t : Packet j rho => t.val x) (hfield theta)
  · have hodd : Odd (Nat.card C3) := by rw [hcard]; decide
    obtain ⟨theta, htheta, hunique⟩ :=
      OddAffineTorsor.exists_unique_fixed hodd iota hgraph
    refine ⟨theta, ?_, ?_⟩
    · intro x
      simpa only [hiotaValue] using congrArg (fun t : Packet j rho => t.val x) htheta
    · intro other hother
      apply hunique other
      apply Subtype.ext
      apply Irr.ext
      intro x
      rw [hiotaValue]
      exact hother x

end Feit.E6ZeroOriginalConstantPacketR59
