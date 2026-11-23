import Feit.CyclotomicNormDegree

/-! A constructed generator of the relative cyclotomic extension in
`cyclic_norm_matching.tex`. The primitive roots are compatible powers of one
primitive root in the literal complex cyclotomic field. -/

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Feit.CyclotomicNormUnit

theorem autToPow_power {E : Type*} [Field E] [Algebra ℚ E]
    {m n : ℕ} [NeZero m] [NeZero n] (hnm : n ∣ m)
    {ζ η : E} (hζ : IsPrimitiveRoot ζ m) (hη : IsPrimitiveRoot η n)
    (c : ℕ) (he : η = ζ ^ c) (σ : E ≃ₐ[ℚ] E) :
    ZMod.unitsMap hnm (hζ.autToPow ℚ σ) = hη.autToPow ℚ σ := by
  apply Units.ext
  rw [ZMod.unitsMap_val, ZMod.cast_eq_val]
  conv_rhs => rw [← ZMod.natCast_zmod_val (hη.autToPow ℚ σ : ZMod n)]
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mpr
  have hpower : η ^ (hζ.autToPow ℚ σ : ZMod m).val =
      η ^ (hη.autToPow ℚ σ : ZMod n).val := by
    rw [hη.autToPow_spec ℚ σ, he, map_pow, ← hζ.autToPow_spec ℚ σ, pow_right_comm]
  have hmod := (hη.isOfFinOrder (NeZero.ne n)).pow_eq_pow_iff_modEq.mp hpower
  simpa only [← hη.eq_orderOf] using hmod

theorem aut_apply_of_exponent {E : Type*} [Field E] [Algebra ℚ E]
    {n : ℕ} [NeZero n] {ζ : E} (hζ : IsPrimitiveRoot ζ n)
    (σ : E ≃ₐ[ℚ] E) (k : ℕ)
    (hk : (hζ.autToPow ℚ σ : ZMod n) = k) : σ ζ = ζ ^ k := by
  rw [← hζ.autToPow_spec ℚ σ, hk, ZMod.val_natCast, hζ.eq_orderOf, pow_mod_orderOf]

variable (B p a : ℕ) [NeZero B] [NeZero p]

def totalRoot : cyclotomicField (B * 2 ^ a * p) :=
  IsCyclotomicExtension.zeta (B * 2 ^ a * p) ℚ (cyclotomicField (B * 2 ^ a * p))

theorem totalRoot_primitive : IsPrimitiveRoot (totalRoot B p a) (B * 2 ^ a * p) :=
  IsCyclotomicExtension.zeta_spec _ _ _

def rootBF : cyclotomicField (B * 2 ^ a * p) := totalRoot B p a ^ p
def rootP : cyclotomicField (B * 2 ^ a * p) := totalRoot B p a ^ (B * 2 ^ a)
def rootBase : cyclotomicField (B * 2 ^ a * p) := totalRoot B p a ^ (2 ^ a)
def rootF : cyclotomicField (B * 2 ^ a * p) := rootBF B p a ^ B

theorem rootBF_primitive : IsPrimitiveRoot (rootBF B p a) (B * 2 ^ a) := by
  have h := (totalRoot_primitive B p a).pow_of_dvd (NeZero.ne p)
    (dvd_mul_left p (B * 2 ^ a))
  simpa only [rootBF, Nat.mul_div_cancel _ (NeZero.pos p)] using h

theorem rootP_primitive : IsPrimitiveRoot (rootP B p a) p := by
  have h := (totalRoot_primitive B p a).pow_of_dvd (NeZero.ne (B * 2 ^ a))
    (dvd_mul_right (B * 2 ^ a) p)
  simpa only [rootP, Nat.mul_div_cancel_left _ (NeZero.pos (B * 2 ^ a))] using h

theorem rootBase_primitive : IsPrimitiveRoot (rootBase B p a) (B * p) := by
  have h := (totalRoot_primitive B p a).pow_of_dvd (NeZero.ne (2 ^ a))
    (dvd_mul_of_dvd_left (dvd_mul_left (2 ^ a) B) p)
  have he : B * 2 ^ a * p / 2 ^ a = B * p := by
    rw [Nat.mul_right_comm, Nat.mul_div_cancel _ (NeZero.pos (2 ^ a))]
  simpa only [rootBase, he] using h

theorem rootF_primitive : IsPrimitiveRoot (rootF B p a) (2 ^ a) := by
  have h := (rootBF_primitive B p a).pow_of_dvd (NeZero.ne B) (dvd_mul_right B (2 ^ a))
  simpa only [rootF, Nat.mul_div_cancel_left _ (NeZero.pos B)] using h

end Feit.CyclotomicNormUnit
