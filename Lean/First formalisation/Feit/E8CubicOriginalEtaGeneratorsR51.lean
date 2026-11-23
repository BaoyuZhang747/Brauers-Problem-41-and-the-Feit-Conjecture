import Feit.E8CubicOriginalIntegralNormR51
import Feit.E8CubicOriginalPureFourR51
import Mathlib.Data.Nat.ChineseRemainder

/-! Same eta on actual cyclic generators. The ordinary powering rule is
the precise universal Serre input for the SAME character and element.
Finite CRT and the actual cyclotomic lift are constructed here. The norm
map, coset, quotient order and norm power law remain the original geometric
objects, not an arbitrary equal-size partition or desired eta equality.
-/
noncomputable section
set_option Elab.async false
namespace Feit.E8CubicOriginalEtaGeneratorsR51
open FiniteCyclotomicExponentTests E8CubicOriginalPureFourR51

theorem original_generators_coprime_power
    {T : Type*} [Group T] [Finite T] (x y : T)
    (hgen : Subgroup.zpowers x = Subgroup.zpowers y) :
    ∃ a : ℕ, a.Coprime (orderOf x) ∧ x ^ a = y := by
  obtain ⟨a, ha⟩ := (isOfFinOrder_of_finite x).mem_powers_iff_mem_zpowers.mpr
    (hgen.symm ▸ Subgroup.mem_zpowers y)
  obtain ⟨b, hb⟩ := (isOfFinOrder_of_finite y).mem_powers_iff_mem_zpowers.mpr
    (hgen ▸ Subgroup.mem_zpowers x)
  change x ^ a = y at ha
  change y ^ b = x at hb
  refine ⟨a, Nat.coprime_of_mul_modEq_one b ?_, ha⟩
  apply (pow_eq_pow_iff_modEq (x := x)).mp
  rw [pow_mul, ha, hb, pow_one]

theorem original_generator_crt (r d a : ℕ) (hrd : r.Coprime d)
    (ha : a.Coprime d) :
    ∃ k : ℕ, k ≡ 1 [MOD r] ∧ k ≡ a [MOD d] ∧ k.Coprime (r * d) := by
  let k := Nat.chineseRemainder hrd 1 a
  have hkr : (k : ℕ).Coprime r := by
    rw [Nat.coprime_iff_gcd_eq_one, k.property.1.gcd_eq, Nat.gcd_one_left]
  have hkd : (k : ℕ).Coprime d := by
    rw [Nat.coprime_iff_gcd_eq_one, k.property.2.gcd_eq]
    exact ha.gcd_eq_one
  exact ⟨k, k.property.1, k.property.2, hkr.mul_right hkd⟩

theorem exists_original_root_power_action (m k : ℕ) (hm : 0 < m)
    (hk : k.Coprime m) :
    ∃ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      ∀ z : cyclotomicClosure, z ^ m = 1 → sigma z = z ^ k := by
  letI : NeZero m := ⟨hm.ne'⟩
  let u : (ZMod m)ˣ := ZMod.unitOfCoprime k hk
  obtain ⟨sigma, hext⟩ := exists_cyclotomicClosure_automorphism_extension
    (cyclotomicField_le_closure hm) (automorphism m u)
  refine ⟨sigma, fun z hz => lifted_root_action (dvd_refl m) u k ?_ sigma hext z hz⟩
  simp only [ZMod.unitsMap_self, MonoidHom.id_apply, u, ZMod.coe_unitOfCoprime]

theorem original_norm_order
    {A T : Type*} [Group A] [Group T] (h : A) (n : T) (r : ℕ)
    (hr : 0 < r) (hquot : r ∣ orderOf h) (hnorm : orderOf n = orderOf (h ^ r)) :
    orderOf h = r * orderOf n := by
  rw [hnorm, orderOf_pow_of_dvd hr.ne' hquot, Nat.mul_div_cancel' hquot]

/-- The phase is from the same normalized extension. The powering law is
only the universal ordinary-character input, at the original element order. -/
theorem original_norm_preserved_by_power
    {A : Type*} [Group A] [Finite A] (X : Irr A) (h : A) (k : ℕ)
    (hk : k.Coprime (orderOf h))
    (zeta : cyclotomicClosure) (hzeta : IsPrimitiveRoot zeta 3)
    (hphase : ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      sigma zeta = zeta → ∃ b : cyclotomicClosure,
        b ^ 3 = 1 ∧ sigma (X.closureValue h) = b * X.closureValue h)
    (hpower : ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      (∀ z : cyclotomicClosure, z ^ orderOf h = 1 → sigma z = z ^ k) →
      sigma (X.closureValue h) = X.closureValue (h ^ k)) :
    X.closureValue (h ^ k) * closureConjugation (X.closureValue (h ^ k)) =
      X.closureValue h * closureConjugation (X.closureValue h) := by
  obtain ⟨sigma, hroots⟩ := exists_original_root_power_action (orderOf h) k
    (orderOf_pos h) hk
  have hv := hpower sigma hroots
  have hn := E8CubicOriginalIntegralNormR51.original_norm_fixed
    (X.closureValue h) zeta hzeta hphase sigma
  rw [map_mul, ← closureConjugation_commute sigma (X.closureValue h), hv] at hn
  exact hn

/-- Every fibre and power uses the literal original norm map from the
generating coset. No equality of eta on generators is supplied. -/
theorem original_eta_generator_invariance
    {A T : Type*} [Group A] [Finite A] [Group T] [Finite T]
    (X : Irr A) (C : Set A) (norm : C → T) (hlift : Function.Surjective norm)
    (r : ℕ) (hr : 0 < r)
    (hcoset : ∀ h : C, ∀ k : ℕ, k ≡ 1 [MOD r] → h.val ^ k ∈ C)
    (hnormpower : ∀ h : C, ∀ k : ℕ, ∀ hk : k ≡ 1 [MOD r],
      norm ⟨h.val ^ k, hcoset h k hk⟩ = (norm h) ^ k)
    (hquot : ∀ h : C, r ∣ orderOf h.val)
    (hnormorder : ∀ h : C, orderOf (norm h) = orderOf (h.val ^ r))
    (hcop : ∀ n : T, r.Coprime (orderOf n))
    (eta : T → ℕ)
    (hvalue : ∀ h : C, X.closureValue h.val * closureConjugation (X.closureValue h.val) =
      (eta (norm h) : cyclotomicClosure))
    (zeta : cyclotomicClosure) (hzeta : IsPrimitiveRoot zeta 3)
    (hphase : ∀ h : C, ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      sigma zeta = zeta → ∃ b : cyclotomicClosure,
        b ^ 3 = 1 ∧ sigma (X.closureValue h.val) = b * X.closureValue h.val)
    (hpower : ∀ h : A, ∀ k : ℕ, ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      (∀ z : cyclotomicClosure, z ^ orderOf h = 1 → sigma z = z ^ k) →
      sigma (X.closureValue h) = X.closureValue (h ^ k)) :
    ∀ x y : T, Subgroup.zpowers x = Subgroup.zpowers y → eta x = eta y := by
  intro x y hgen
  obtain ⟨a, ha, hay⟩ := original_generators_coprime_power x y hgen
  obtain ⟨k, hkr, hka, hk⟩ := original_generator_crt r (orderOf x) a (hcop x) ha
  obtain ⟨h, hx⟩ := hlift x
  let h' : C := ⟨h.val ^ k, hcoset h k hkr⟩
  have hn' : norm h' = y := by
    rw [hnormpower h k hkr, hx]
    exact (pow_eq_pow_iff_modEq.mpr hka).trans hay
  have ho : orderOf h.val = r * orderOf x := by
    rw [← hx]
    exact original_norm_order h.val (norm h) r hr (hquot h) (hnormorder h)
  have he := original_norm_preserved_by_power X h.val k (by simpa only [ho] using hk)
    zeta hzeta (hphase h) (hpower h.val k)
  have hv' := hvalue h'
  change X.closureValue (h.val ^ k) * closureConjugation (X.closureValue (h.val ^ k)) = _ at hv'
  rw [he, hvalue h, hx, hn'] at hv'
  exact_mod_cast hv'

end Feit.E8CubicOriginalEtaGeneratorsR51
