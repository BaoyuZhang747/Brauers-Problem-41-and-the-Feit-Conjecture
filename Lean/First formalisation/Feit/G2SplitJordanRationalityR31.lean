import Feit.G2IsolatedJordanAdapterR30

/-! Rationality of the SAME split cubic Jordan family.
The common-multiple SV criterion is a restriction consequence of the published
common-exponent criterion. Actual unipotent transports preserve split degrees;
their fixedness and the desired rationality are deductions. -/
set_option Elab.async false
noncomputable section
namespace Feit.G2SplitJordanRationalityR31
open G2IsolatedJordanAdapterR30 G2IsolatedRationalInversionR30

def splitDegree (q : ℕ) (i : Fin 3) : ℕ :=
  if i = 0 then 1 else if i = 1 then q * (q + 1) else q ^ 3

private theorem split_degree_injective (q : ℕ) (hq : 2 ≤ q) :
    Function.Injective (splitDegree q) := by
  have hmid : 1 < q * (q + 1) := by
    have h := Nat.mul_le_mul_left q (show 1 ≤ q + 1 by omega)
    simp only [mul_one] at h
    omega
  have hsquare : q + 1 < q * q := by
    have h := Nat.mul_le_mul_left q hq
    omega
  have htop : q * (q + 1) < q ^ 3 := by
    have h := Nat.mul_lt_mul_of_pos_left hsquare (show 0 < q by omega)
    simpa only [pow_succ, pow_two, pow_zero, one_mul, mul_assoc] using h
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    norm_num [splitDegree] at hij ⊢ <;> omega

/-- The canonical split-A2 family and its actual transports. The SV field
criterion is conditional on both rational conjugacy and label agreement.
No equality of primal/dual group exponents or fixed-label premise is supplied. -/
structure Source {T D : Type*} [Group T] [Group D] (s : D) (q : ℕ) where
  character : Fin 3 → Irr T
  conjugationLabel : D → D → Equiv.Perm (Fin 3)
  coefficientLabel : (ℂ ≃ₐ[ℚ] ℂ) → Equiv.Perm (Fin 3)
  conjugation_degree : ∀ t w, w * s * w⁻¹ = t → ∀ i,
    splitDegree q (conjugationLabel t w i) = splitDegree q i
  coefficient_degree : ∀ tau i,
    splitDegree q (coefficientLabel tau i) = splitDegree q i
  sv_criterion : ∀ i,
    (∀ tau : ℂ ≃ₐ[ℚ] ℂ, ∃ r : ℕ,
      Nat.Coprime r (Nat.lcm (Monoid.exponent T) (Monoid.exponent D)) ∧
      RootPower (Nat.lcm (Monoid.exponent T) (Monoid.exponent D)) tau r ∧
      (∃ w : D, w * s * w⁻¹ = s ^ r) ∧
      ∀ w : D, w * s * w⁻¹ = s ^ r →
        conjugationLabel (s ^ r) w i = coefficientLabel tau i) →
    (character i).field ≤ ⊥

theorem field_le_bot {T D : Type*} [Group T] [Finite T] [Group D] [Finite D]
    (s : D) (hs : orderOf s = 3) (q : ℕ) (hq : 2 ≤ q)
    (J : Source (T := T) s q) (n : D) (hn : n * s * n⁻¹ = s⁻¹)
    (i : Fin 3) : (J.character i).field ≤ ⊥ := by
  apply J.sv_criterion i
  intro tau
  have hm : 0 < Nat.lcm (Monoid.exponent T) (Monoid.exponent D) := by
    exact Nat.lcm_pos
      (Nat.pos_of_ne_zero (Monoid.exponent_ne_zero_of_finite (G := T)))
      (Nat.pos_of_ne_zero (Monoid.exponent_ne_zero_of_finite (G := D)))
  obtain ⟨r, _hrlt, hr, hroot⟩ :=
    TorusFourierCoefficientFieldR3.exists_root_power_action hm
      (Complex.isPrimitiveRoot_exp _ hm.ne') tau
  have hdiv : 3 ∣ Monoid.exponent D := by
    rw [← hs]
    exact Monoid.order_dvd_exponent s
  have hr3 : Nat.Coprime r 3 :=
    hr.of_dvd_right (hdiv.trans (Nat.dvd_lcm_right _ _))
  refine ⟨r, hr, hroot, power_conjugator s hs n hn r hr3, ?_⟩
  intro w hw
  exact (split_degree_injective q hq (J.conjugation_degree (s ^ r) w hw i)).trans
    (split_degree_injective q hq (J.coefficient_degree tau i)).symm

theorem character_rational {T D : Type*} [Group T] [Finite T] [Group D] [Finite D]
    (s : D) (hs : orderOf s = 3) (q : ℕ) (hq : 2 ≤ q)
    (J : Source (T := T) s q) (n : D) (hn : n * s * n⁻¹ = s⁻¹)
    (i : Fin 3) (g : T) : ∃ c : ℚ, J.character i g = (c : ℂ) := by
  have hv := field_le_bot s hs q hq J n hn i
    (mem_characterField (J.character i : T → ℂ) g)
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hv
  exact ⟨c, by simpa using hc.symm⟩

end Feit.G2SplitJordanRationalityR31
