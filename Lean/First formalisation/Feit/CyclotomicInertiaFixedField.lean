import Feit.CyclotomicInertiaRoots

/-! The actual inertia fixed field of a cyclotomic number field at p is its
prime-to-p cyclotomic subfield. Both the root fixedness and the full inertia
cardinality are used; no ramification-separation conclusion is an input. -/

noncomputable section
namespace Feit.CyclotomicInertia
open NumberField IsCyclotomicExtension Ideal

variable (n : ℕ) [NeZero n] (E : Type*) [Field E] [NumberField E]
  [IsCyclotomicExtension {n} ℚ E]
  (p : ℕ) [Fact (Nat.Prime p)] (P : Ideal (𝓞 E)) [P.IsMaximal]
  [P.LiesOver (Ideal.span {(p : ℤ)})]

omit [Fact (Nat.Prime p)] in
theorem inertia_fixes_prime_to_root {m : ℕ} [NeZero m]
    (hmn : m ∣ n) (hm : p.Coprime m) {x : E} (hx : x ^ m = 1)
    {σ : Gal(E/ℚ)} (hσ : σ ∈ P.inertia Gal(E/ℚ)) : σ x = x := by
  have hζ : IsPrimitiveRoot (zeta n ℚ E ^ (n / m)) m :=
    IsPrimitiveRoot.pow (NeZero.pos n) (zeta_spec n ℚ E) (Nat.div_mul_cancel hmn).symm
  have he := inertia_exponent_mod_eq_one n E p P hmn hm hζ hσ
  have hmod : Nat.ModEq m
      (IsCyclotomicExtension.Rat.galEquivZMod n E σ).val.val 1 :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using he)
  have hxn : x ^ n = 1 := by
    obtain ⟨k, rfl⟩ := hmn
    rw [pow_mul, hx, one_pow]
  rw [IsCyclotomicExtension.Rat.galEquivZMod_apply_of_pow_eq n E σ hxn]
  simpa using pow_eq_pow_of_modEq hmod hx

omit [NeZero n] in
theorem inertia_card_prime_part {k m : ℕ} (hn : n = p ^ (k + 1) * m)
    (hm : ¬ p ∣ m) : Nat.card (P.inertia Gal(E/ℚ)) = p ^ k * (p - 1) := by
  let : (Ideal.span {(p : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast (Fact.out : p.Prime).ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp (Fact.out : p.Prime))
  let : IsGalois ℚ E := IsCyclotomicExtension.isGalois {n} ℚ E
  rw [Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(E/ℚ))
    (Ideal.span {(p : ℤ)}) P]
  exact IsCyclotomicExtension.Rat.ramificationIdxIn_eq n E hn hm

theorem fixedField_eq_prime_to_adjoin {k m : ℕ} [NeZero m]
    (hn : n = p ^ (k + 1) * m) (hm : ¬ p ∣ m) :
    IntermediateField.fixedField (P.inertia Gal(E/ℚ)) =
      IntermediateField.adjoin ℚ {zeta n ℚ E ^ (n / m)} := by
  have hp : p.Prime := Fact.out
  have hmn : m ∣ n := by rw [hn]; exact dvd_mul_left _ _
  have hζ : IsPrimitiveRoot (zeta n ℚ E ^ (n / m)) m :=
    IsPrimitiveRoot.pow (NeZero.pos n) (zeta_spec n ℚ E) (Nat.div_mul_cancel hmn).symm
  let F := IntermediateField.adjoin ℚ {zeta n ℚ E ^ (n / m)}
  let I := P.inertia Gal(E/ℚ)
  letI : IsCyclotomicExtension {m} ℚ F :=
    (IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin
      (K := ℚ) (L := E) (n := m) F hζ).mpr rfl
  have hF : Module.finrank ℚ F = m.totient :=
    IsCyclotomicExtension.finrank F (Polynomial.cyclotomic.irreducible_rat (NeZero.pos m))
  have hle : F ≤ IntermediateField.fixedField I := by
    apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    rcases Set.mem_singleton_iff.mp hx with rfl
    change zeta n ℚ E ^ (n / m) ∈ IntermediateField.fixedField I
    rw [IntermediateField.mem_fixedField_iff]
    intro σ hσ
    exact inertia_fixes_prime_to_root n E p P hmn
      (hp.coprime_iff_not_dvd.mpr hm) hζ.pow_eq_one hσ
  have hcard : Nat.card I = p ^ k * (p - 1) := inertia_card_prime_part n E p P hn hm
  have hpos : 0 < p ^ k * (p - 1) := Nat.mul_pos (pow_pos hp.pos k)
    (Nat.sub_pos_of_lt hp.one_lt)
  have ht := Module.finrank_mul_finrank ℚ (IntermediateField.fixedField I) E
  rw [IntermediateField.finrank_fixedField_eq_card, hcard,
    IsCyclotomicExtension.finrank E (Polynomial.cyclotomic.irreducible_rat (NeZero.pos n)),
    hn, Nat.totient_mul ((hp.coprime_iff_not_dvd.mpr hm).pow_left (k + 1)),
    Nat.totient_prime_pow_succ hp] at ht
  have hfix : Module.finrank ℚ (IntermediateField.fixedField I) = m.totient := by
    apply Nat.eq_of_mul_eq_mul_right hpos
    simpa only [mul_comm] using ht
  exact (IntermediateField.eq_of_le_of_finrank_le hle (by rw [hF, hfix])).symm

end Feit.CyclotomicInertia
