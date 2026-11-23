import Feit.TrialityA2StabilizerIncidenceR54
import Feit.TrialityA2OriginalPrimaryDataR50

/-! The characteristic and rational-form inference in the original T4
argument. The field size is the same q=p^f, not a separate parameter.
Actual stabilizer incidence gives order three by the retained parameter
proof. This excludes characteristic three; even f then excludes the
unitary sign using the retained primary-power calculation.
Actual series, normalizer and field-size dictionaries remain internal.
-/
noncomputable section
set_option Elab.async false
namespace Feit.TrialityA2OriginalCharacteristicR54
open TrialityA2StabilizerIncidenceR54 CyclicCharacterStabilizerR12

theorem characteristic_from_original_parameter
    {T : Type*} [Group T] (t : T) (p f : ℕ) (hf : 0 < f)
    (ht : orderOf t = 3) (hne : t ≠ 1)
    (hclass : t ^ (p ^ f) = t ∨ t ^ (p ^ f) = t⁻¹) : p.Coprime 3 := by
  apply ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr ?_).symm
  intro hdiv
  have hq : orderOf t ∣ p ^ f := by rw [ht]; exact hdiv.pow hf.ne'
  have hone : t ^ (p ^ f) = 1 := orderOf_dvd_iff_pow_eq_one.mp hq
  rcases hclass with h | h
  · exact hne (h.symm.trans hone)
  · have hi : t⁻¹ = 1 := h.symm.trans hone
    exact hne (inv_eq_one.mp hi)

theorem even_form_from_original_parameter
    {T : Type*} [Group T] (t : T) (p f : ℕ) (ht : orderOf t = 3)
    (hp : p.Coprime 3) (hf : Even f)
    (sign : ℤ) (hsign : sign = 1 ∨ sign = -1)
    (hpower : t ^ (p ^ f) = t ^ sign) : sign = 1 := by
  rcases hsign with h | h
  · exact h
  · have hfixed := TrialityA2OriginalPrimaryDataR50.original_parameter_primary_fixed t ht p f hp hf
    rw [hfixed, h, zpow_neg_one] at hpower
    have htwo : t ^ 2 = 1 := calc
      t ^ 2 = t * t := pow_two t
      _ = t⁻¹ * t := congrArg (fun u => u * t) hpower
      _ = 1 := inv_mul_cancel t
    have hdiv : 3 ∣ (2 : ℕ) := by
      rw [← ht]
      exact orderOf_dvd_iff_pow_eq_one.mpr htwo
    norm_num at hdiv

theorem characteristic_and_form_from_actual_stabilizer
    {S D Z N T : Type} [Group S] [Finite S] [Group D] [Group Z] [Group N] [Group T]
    (phi : MulAut S) (chi : Irr S) (f p q : ℕ) (hf : 0 < f) (hfield : q = p ^ f)
    (horder : orderOf phi = 3 * f)
    (hthree : 3 ∣ Nat.card (stabilizer phi chi))
    (B : NormalizerData D Z N) (j : T →* Z) (hj : Function.Injective j) (t : T)
    (ht : j t ∈ B.regular) (htq : j (t ^ q) ∈ B.regular)
    (series : D → Set (Irr S))
    (hcov : ∀ u : T, ∀ psi ∈ series (B.embedding (j u)),
      Irr.automorphism (phi ^ f) psi ∈ series (B.embedding (j (u ^ q))))
    (hdisjoint : ∀ u v : D, ∀ psi : Irr S, psi ∈ series u → psi ∈ series v →
      ∃ g : D, g * u * g⁻¹ = v)
    (hchi : chi ∈ series (B.embedding (j t)))
    (sign : ℤ) (hsign : sign = 1 ∨ sign = -1) (hne : t ≠ 1)
    (hperiod : t ^ ((q : ℤ)^2 + sign * q + 1) = 1) :
    p.Coprime 3 ∧ (Even f → sign = 1) := by
  have hc := parameter_class_from_actual_stabilizer phi chi f q horder hthree
    B j hj t ht htq series hcov hdisjoint hchi
  have ho := TrialityA2OriginalParameterR49.original_parameter_order_three
    (q : ℤ) sign hsign t hne hperiod (by simpa only [zpow_natCast] using hc)
  have hp := characteristic_from_original_parameter t p f hf ho.1 hne (by simpa only [hfield] using hc)
  refine ⟨hp, fun heven => ?_⟩
  exact even_form_from_original_parameter t p f ho.1 hp heven sign hsign
    (by simpa only [zpow_natCast, hfield] using ho.2)

end Feit.TrialityA2OriginalCharacteristicR54
