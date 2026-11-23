import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois

/-!
# Inertia fixes the prime-to-residue-characteristic roots of unity

This is a literal statement about a prime of a cyclotomic number field.
Reduction of a primitive root remains primitive, so a trivial residue action
forces a trivial exponent action on those roots.
-/

noncomputable section
namespace Feit.CyclotomicInertia
open NumberField IsCyclotomicExtension Ideal
open scoped Pointwise

variable (n : ℕ) [NeZero n] (E : Type*) [Field E] [NumberField E]
  [IsCyclotomicExtension {n} ℚ E]
  (p : ℕ) [Fact (Nat.Prime p)] (P : Ideal (𝓞 E)) [P.IsMaximal]
  [P.LiesOver (Ideal.span {(p : ℤ)})]

attribute [local instance] Ideal.Quotient.field

omit [Fact (Nat.Prime p)] in
theorem inertia_exponent_mod_eq_one {m : ℕ} [NeZero m]
    (hmn : m ∣ n) (hm : p.Coprime m) {ζ : E} (hζ : IsPrimitiveRoot ζ m)
    {σ : Gal(E/ℚ)} (hσ : σ ∈ P.inertia Gal(E/ℚ)) :
    (((IsCyclotomicExtension.Rat.galEquivZMod n E σ).val.val : ℕ) : ZMod m) = 1 := by
  have hzero : (Ideal.Quotient.mk P (σ • hζ.toInteger)) = Ideal.Quotient.mk P hζ.toInteger := by
    apply Ideal.Quotient.eq.mpr
    exact (AddSubgroup.mem_inertia.mp hσ) hζ.toInteger
  have hroot : IsPrimitiveRoot (Ideal.Quotient.mk P hζ.toInteger) m := by
    refine hζ.toInteger_isPrimitiveRoot.idealQuotient_mk
      (by simpa using IsMaximal.ne_top inferInstance) ?_
    rw [← Ideal.pow_inertiaDeg p P]
    exact Nat.Coprime.pow_left _ hm
  have hn : hζ.toInteger ^ n = 1 :=
    (hζ.toInteger_isPrimitiveRoot.pow_eq_one_iff_dvd n).mpr hmn
  rw [IsCyclotomicExtension.Rat.galEquivZMod_smul_of_pow_eq n E σ hn,
    map_pow] at hzero
  have hpow : (Ideal.Quotient.mk P hζ.toInteger) ^
      (IsCyclotomicExtension.Rat.galEquivZMod n E σ).val.val =
      (Ideal.Quotient.mk P hζ.toInteger) ^ 1 := by simpa using hzero
  rw [(hroot.isOfFinOrder (NeZero.ne m)).pow_inj_mod, ← hroot.eq_orderOf,
    ← ZMod.natCast_eq_natCast_iff'] at hpow
  simpa using hpow

omit [NeZero n] in
theorem inertia_card_two_part {c m : ℕ} (hn : n = 2 ^ (c + 1) * m)
    (hm : ¬ 2 ∣ m) (hP : P.LiesOver (Ideal.span {(2 : ℤ)})) :
    Nat.card (P.inertia Gal(E/ℚ)) = 2 ^ c := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : P.LiesOver (Ideal.span {(2 : ℤ)}) := hP
  let : (Ideal.span {(2 : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by norm_num : (2 : ℤ) ≠ 0)).mpr
      (Nat.prime_iff_prime_int.mp Nat.prime_two)
  let : IsGalois ℚ E := IsCyclotomicExtension.isGalois {n} ℚ E
  rw [Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(E/ℚ))
    (Ideal.span {(2 : ℤ)}) P]
  simpa only [Nat.cast_ofNat, Nat.reduceSub, mul_one] using
    IsCyclotomicExtension.Rat.ramificationIdxIn_eq n E hn hm

end Feit.CyclotomicInertia
