import Feit.G2IsolatedJordanAdapterR30

/-! The original order-three/four F4 Jordan argument.  The label degree is an
ordered PAIR of factor degrees, never their product.  Its injectivity is a
separate native arithmetic premise, discharged by the displayed type-A lists.
The source dictionary contains the same canonical SV criterion and ordinary
isotypy covariance; original rationality and field invariance are deductions.
The exceptional characteristic-two isotypy swaps factors and is not used here.
-/
set_option Elab.async false
noncomputable section
namespace Feit.F4IsolatedJordanAdapterR34
open LangFixedTransporterR3 G2IsolatedRationalInversionR30
open G2IsolatedJordanAdapterR30 (RootPower)

/-- Coprime powers of an original order-three/four parameter are equal or
inverse. The order-four calculation is independent of any character input. -/
theorem order_three_four_power {D : Type*} [Group D]
    (s : D) (d : ℕ) (hd : d = 3 ∨ d = 4) (hs : orderOf s = d)
    (r : ℕ) (hr : Nat.Coprime r d) : s ^ r = s ∨ s ^ r = s⁻¹ := by
  rcases hd with rfl | rfl
  · exact order_three_power s hs r hr
  · have hn : r % 2 ≠ 0 := by
      intro hzero
      have hbad : 2 = 1 := Nat.eq_one_of_dvd_coprimes hr
        (Nat.dvd_of_mod_eq_zero hzero) (by decide)
      omega
    have hlt : r % 4 < 4 := Nat.mod_lt r (by decide)
    have hcases : r % 4 = 1 ∨ r % 4 = 3 := by omega
    have hp : s ^ r = s ^ (r % 4) := by
      simpa only [hs] using (pow_mod_orderOf s r).symm
    have hfour : s ^ 4 = 1 := by simpa only [hs] using pow_orderOf_eq_one s
    have hcube : s ^ 3 = s⁻¹ := eq_inv_iff_mul_eq_one.mpr (by
      simpa only [pow_succ] using hfour)
    rcases hcases with h | h
    · exact Or.inl (hp.trans (by rw [h, pow_one]))
    · exact Or.inr (hp.trans (by rw [h, hcube]))

theorem power_conjugator34 {D : Type*} [Group D]
    (s : D) (d : ℕ) (hd : d = 3 ∨ d = 4) (hs : orderOf s = d)
    (w : D) (hw : w * s * w⁻¹ = s⁻¹) (r : ℕ) (hr : Nat.Coprime r d) :
    ∃ v : D, v * s * v⁻¹ = s ^ r := by
  rcases order_three_four_power s d hd hs r hr with h | h
  · exact ⟨1, by simpa only [one_mul, inv_one, mul_one] using h.symm⟩
  · exact ⟨w, hw.trans h.symm⟩

/-- Original ordered product labels and their actual factorwise transports.
No label fixedness, original rationality, or original invariance is an input.
Only the original rational class and ordinary-field image are consumed. -/
structure JordanSource {T D I : Type*} [Group T] [Group D]
    (s : D) (phi : MulAut T) (d : ℕ) (factorDegrees : I → ℕ × ℕ) where
  character : D → I → Irr T
  injective : Function.Injective (character s)
  common_exponent : Monoid.exponent T = Monoid.exponent D
  conjugationLabel : D → D → Equiv.Perm I
  coefficientLabel : (ℂ ≃ₐ[ℚ] ℂ) → Equiv.Perm I
  fieldParameter : D
  fieldLabel : Equiv.Perm I
  conjugation_degree : ∀ t w, w * s * w⁻¹ = t → ∀ i,
    factorDegrees (conjugationLabel t w i) = factorDegrees i
  coefficient_degree : ∀ tau i,
    factorDegrees (coefficientLabel tau i) = factorDegrees i
  field_degree : ∀ i, factorDegrees (fieldLabel i) = factorDegrees i
  conjugation_character : ∀ t w, w * s * w⁻¹ = t → ∀ i,
    character t (conjugationLabel t w i) = character s i
  ordinary_covariance : ∀ i g,
    character s i g = character fieldParameter (fieldLabel i) (phi.symm g)
  fieldPower : ℕ
  fieldPower_coprime : Nat.Coprime fieldPower d
  sv_criterion : ∀ i,
    (∀ tau : ℂ ≃ₐ[ℚ] ℂ, ∃ r : ℕ,
      Nat.Coprime r (Monoid.exponent T) ∧ RootPower (Monoid.exponent T) tau r ∧
      (∃ w : D, w * s * w⁻¹ = s ^ r) ∧
      ∀ w : D, w * s * w⁻¹ = s ^ r →
        conjugationLabel (s ^ r) w i = coefficientLabel tau i) →
    (character s i).field ≤ ⊥

theorem field_le_bot {T D I : Type*} [Group T] [Finite T] [Group D]
    (s : D) (d : ℕ) (hd : d = 3 ∨ d = 4) (hs : orderOf s = d)
    (phi : MulAut T) (factorDegrees : I → ℕ × ℕ)
    (hdegree : Function.Injective factorDegrees) (J : JordanSource s phi d factorDegrees)
    (w : D) (hw : w * s * w⁻¹ = s⁻¹) (i : I) :
    (J.character s i).field ≤ ⊥ := by
  apply J.sv_criterion i
  intro tau
  have hm : 0 < Monoid.exponent T :=
    Nat.pos_of_ne_zero Monoid.exponent_ne_zero_of_finite
  obtain ⟨r, _hrlt, hr, hroot⟩ :=
    TorusFourierCoefficientFieldR3.exists_root_power_action hm
      (Complex.isPrimitiveRoot_exp (Monoid.exponent T) hm.ne') tau
  have hdiv : d ∣ Monoid.exponent T := by
    rw [J.common_exponent, ← hs]
    exact Monoid.order_dvd_exponent s
  have hrd : Nat.Coprime r d := hr.of_dvd_right hdiv
  refine ⟨r, hr, hroot, power_conjugator34 s d hd hs w hw r hrd, ?_⟩
  intro u hu
  exact (hdegree (J.conjugation_degree (s ^ r) u hu i)).trans
    (hdegree (J.coefficient_degree tau i)).symm

theorem field_invariant {T D I : Type*} [Group T] [Group D]
    (s : D) (d : ℕ) (hd : d = 3 ∨ d = 4) (hs : orderOf s = d)
    (phi : MulAut T) (factorDegrees : I → ℕ × ℕ)
    (hdegree : Function.Injective factorDegrees) (J : JordanSource s phi d factorDegrees)
    (w : D) (hw : w * s * w⁻¹ = s⁻¹)
    (hparameter : ∃ v : D, v * (s ^ J.fieldPower) * v⁻¹ = J.fieldParameter) :
    ∀ i g, J.character s i (phi g) = J.character s i g := by
  obtain ⟨u, hu⟩ := power_conjugator34 s d hd hs w hw J.fieldPower J.fieldPower_coprime
  obtain ⟨v, hv⟩ := hparameter
  have huv : (v * u) * s * (v * u)⁻¹ = J.fieldParameter := by
    calc
      (v * u) * s * (v * u)⁻¹ = v * (u * s * u⁻¹) * v⁻¹ := by group
      _ = J.fieldParameter := by rw [hu, hv]
  intro i g
  have hconj : J.conjugationLabel J.fieldParameter (v * u) i = i :=
    hdegree (J.conjugation_degree J.fieldParameter (v * u) huv i)
  have hfield : J.fieldLabel i = i := hdegree (J.field_degree i)
  have hchar : J.character J.fieldParameter i = J.character s i := by
    simpa only [hconj] using J.conjugation_character J.fieldParameter (v * u) huv i
  calc
    J.character s i (phi g) =
        J.character J.fieldParameter (J.fieldLabel i) (phi.symm (phi g)) :=
      J.ordinary_covariance i (phi g)
    _ = J.character s i g := by rw [phi.symm_apply_apply, hfield, hchar]

/-- Correct the geometric inverter by Lang, then derive both original
character conditions required by the nonsplit-field caller for the SAME chi. -/
theorem rational_and_invariant {T D I : Type*} [Group T] [Finite T] [Group D]
    (F : MulAut D) (s : fixedSubgroup F) (d : ℕ) (hd : d = 3 ∨ d = 4)
    (hs : orderOf s = d) (phi : MulAut T) (factorDegrees : I → ℕ × ℕ)
    (hdegree : Function.Injective factorDegrees) (J : JordanSource s phi d factorDegrees)
    (w : D) (hw : w * (s : D) * w⁻¹ = (s : D)⁻¹)
    (hLang : Function.Surjective (lang (centralizerFrobenius F s)))
    (hparameter : ∃ v : fixedSubgroup F,
      v * (s ^ J.fieldPower) * v⁻¹ = J.fieldParameter) :
    (∀ i g, ∃ c : ℚ, J.character s i g = (c : ℂ)) ∧
      ∀ i g, J.character s i (phi g) = J.character s i g := by
  obtain ⟨v, hv⟩ := exists_rational_inverter F s w hw hLang
  refine ⟨?_, field_invariant s d hd hs phi factorDegrees hdegree J v hv hparameter⟩
  intro i g
  have hvfield : J.character s i g ∈ (J.character s i).field :=
    mem_characterField (J.character s i : T → ℂ) g
  have hvbot := field_le_bot s d hd hs phi factorDegrees hdegree J v hv i hvfield
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hvbot
  exact ⟨c, by simpa using hc.symm⟩

end Feit.F4IsolatedJordanAdapterR34
