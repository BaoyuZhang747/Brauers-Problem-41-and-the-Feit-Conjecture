import Feit.G2IsolatedJordanAdapterR30
import Mathlib.Data.Nat.Prime.Basic

/-! The order-two Jordan series: rational centralizer labels and inner
conjugation discharge the universal SV criterion. The two middle degrees
coincide, so no degree-injectivity argument is used. -/
set_option Elab.async false
noncomputable section
namespace Feit.G2OrderTwoJordanRationalityR30
open G2IsolatedJordanAdapterR30

structure Source {T D : Type*} [Group T] [Group D] (s : D) where
  character : (Fin 2 × Fin 2) → Irr T
  unipotent : (Fin 2 × Fin 2) → Irr (Subgroup.centralizer ({s} : Set D))
  unipotent_injective : Function.Injective unipotent
  unipotent_rational : ∀ i x, ∃ c : ℚ, unipotent i x = (c : ℂ)
  common_exponent : Monoid.exponent T = Monoid.exponent D
  conjugationLabel : D → Equiv.Perm (Fin 2 × Fin 2)
  coefficientLabel : (ℂ ≃ₐ[ℚ] ℂ) → Equiv.Perm (Fin 2 × Fin 2)
  conjugation_character : ∀ (w : Subgroup.centralizer ({s} : Set D)) i x,
    unipotent (conjugationLabel w.val i) x = unipotent i (w * x * w⁻¹)
  coefficient_character : ∀ tau i x,
    unipotent (coefficientLabel tau i) x = tau (unipotent i x)
  sv_criterion : ∀ i,
    (∀ tau : ℂ ≃ₐ[ℚ] ℂ, ∃ r : ℕ,
      Nat.Coprime r (Monoid.exponent T) ∧ RootPower (Monoid.exponent T) tau r ∧
      (∃ w : D, w * s * w⁻¹ = s ^ r) ∧
      ∀ w : D, w * s * w⁻¹ = s ^ r →
        conjugationLabel w i = coefficientLabel tau i) →
    (character i).field ≤ ⊥

theorem coefficient_label_fixed {T D : Type*} [Group T] [Group D]
    (s : D) (J : Source (T := T) s) (tau : ℂ ≃ₐ[ℚ] ℂ) (i : Fin 2 × Fin 2) :
    J.coefficientLabel tau i = i := by
  apply J.unipotent_injective
  apply Irr.ext
  intro x
  rw [J.coefficient_character]
  obtain ⟨c, hc⟩ := J.unipotent_rational i x
  rw [hc]
  exact map_ratCast tau c

theorem inner_label_fixed {T D : Type*} [Group T] [Group D]
    (s : D) (J : Source (T := T) s)
    (w : Subgroup.centralizer ({s} : Set D)) (i : Fin 2 × Fin 2) :
    J.conjugationLabel w.val i = i := by
  apply J.unipotent_injective
  apply Irr.ext
  intro x
  rw [J.conjugation_character, Irr.apply_conj]

theorem field_le_bot {T D : Type*} [Group T] [Finite T] [Group D]
    (s : D) (hs : orderOf s = 2) (J : Source (T := T) s) (i : Fin 2 × Fin 2) :
    (J.character i).field ≤ ⊥ := by
  apply J.sv_criterion i
  intro tau
  have hm : 0 < Monoid.exponent T :=
    Nat.pos_of_ne_zero Monoid.exponent_ne_zero_of_finite
  obtain ⟨r, _hrlt, hr, hroot⟩ :=
    TorusFourierCoefficientFieldR3.exists_root_power_action hm
      (Complex.isPrimitiveRoot_exp (Monoid.exponent T) hm.ne') tau
  have hdiv : 2 ∣ Monoid.exponent T := by
    rw [J.common_exponent, ← hs]
    exact Monoid.order_dvd_exponent s
  have hodd : Odd r := Nat.coprime_two_right.mp (hr.of_dvd_right hdiv)
  have hpower : s ^ r = s := by
    obtain ⟨k, rfl⟩ := hodd
    have hsquare : s ^ 2 = 1 := by rw [← hs]; exact pow_orderOf_eq_one s
    rw [pow_add, pow_mul, hsquare, one_pow, one_mul, pow_one]
  refine ⟨r, hr, hroot, ⟨1, by simp [hpower]⟩, ?_⟩
  intro w hw
  rw [hpower] at hw
  have hmem : w ∈ Subgroup.centralizer ({s} : Set D) :=
    Subgroup.mem_centralizer_singleton_iff.mpr (mul_inv_eq_iff_eq_mul.mp hw)
  exact (inner_label_fixed s J ⟨w, hmem⟩ i).trans
    (coefficient_label_fixed s J tau i).symm

theorem character_rational {T D : Type*} [Group T] [Finite T] [Group D]
    (s : D) (hs : orderOf s = 2) (J : Source (T := T) s)
    (i : Fin 2 × Fin 2) (g : T) : ∃ c : ℚ, J.character i g = (c : ℂ) := by
  have hval := field_le_bot s hs J i (mem_characterField (J.character i : T → ℂ) g)
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hval
  exact ⟨c, by simpa using hc.symm⟩

end Feit.G2OrderTwoJordanRationalityR30
