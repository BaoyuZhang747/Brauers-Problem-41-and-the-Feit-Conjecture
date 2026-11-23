import Feit.ScalarTorusNormR3

/-! The image of actual norm inflation is exactly the characters fixed by
the smaller Frobenius power. The kernel statement is proved by taking a
root in the algebraically closed scalar field; no Hilbert-90 or character
descent statement is assumed. -/

noncomputable section
namespace Feit.ScalarTorusNormDescentR3
open FiniteTorusNormR3 FiniteTorusCharacterFourierR3 ScalarTorusNormR3
open scoped BigOperators

section General
variable {T : Type*} [CommGroup T] (φ : MulAut T)

theorem torusAutomorphism_pow_val (n k : ℕ) (x : fixedTorus φ n) :
    ((torusAutomorphism φ n ^ k) x).val = (φ ^ k) x.val := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', MulAut.mul_apply, torusAutomorphism_val, ih,
      pow_succ', MulAut.mul_apply]

theorem torusAutomorphism_period (r : ℕ) (x : fixedTorus φ r) :
    (torusAutomorphism φ r ^ r) x = x := by
  apply Subtype.ext
  rw [torusAutomorphism_pow_val, aut_pow_apply]
  exact x.property

theorem norm_frobenius_pow (r s k : ℕ) (x : fixedTorus φ (r*s)) :
    norm φ r s ((torusAutomorphism φ (r*s) ^ k) x) =
      (torusAutomorphism φ r ^ k) (norm φ r s x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', MulAut.mul_apply, norm_frobenius, ih,
      pow_succ', MulAut.mul_apply]

theorem norm_smaller_frobenius (r s : ℕ) (x : fixedTorus φ (r*s)) :
    norm φ r s ((torusAutomorphism φ (r*s) ^ r) x) = norm φ r s x := by
  rw [norm_frobenius_pow, torusAutomorphism_period]

def lang (r s : ℕ) : fixedTorus φ (r*s) →* fixedTorus φ (r*s) where
  toFun x := x⁻¹ * (torusAutomorphism φ (r*s) ^ r) x
  map_one' := by simp
  map_mul' x y := by simp only [mul_inv_rev, map_mul]; ac_rfl

theorem lang_mem_norm_ker (r s : ℕ) (x : fixedTorus φ (r*s)) :
    lang φ r s x ∈ (norm φ r s).ker := by
  change norm φ r s (x⁻¹ * (torusAutomorphism φ (r*s) ^ r) x) = 1
  rw [map_mul, map_inv, norm_smaller_frobenius, inv_mul_cancel]

variable {C : Type*} [CommGroup C]

theorem inflate_fixed (r s : ℕ) (χ : fixedTorus φ r →* C) :
    (inflate φ r s χ).comp (torusAutomorphism φ (r*s) ^ r).toMonoidHom =
      inflate φ r s χ := by
  ext x
  exact congrArg χ (norm_smaller_frobenius φ r s x)

end General

section Scalar
variable (L : Type*) [Field L] [IsAlgClosed L]
  (φ : MulAut Lˣ) (Q : ℤ) (hφ : ∀ x, φ x = x ^ Q)

include hφ in
theorem norm_ker_eq_lang_range (r s : ℕ) (hQ : Q ^ r ≠ 1) :
    (norm φ r s).ker = (lang φ r s).range := by
  apply le_antisymm
  · intro y hy
    have hy' : y.val ^ (∑ i ∈ Finset.range s, (Q ^ r) ^ i) = 1 := by
      have h := congrArg Subtype.val (MonoidHom.mem_ker.mp hy)
      rw [norm_zpow φ Q hφ] at h
      exact h
    obtain ⟨z, hz⟩ := units_zpow_surjective L (Q ^ r - 1) (sub_ne_zero.mpr hQ) y.val
    dsimp only at hz
    have hperiod : (φ ^ (r*s)) z = z := by
      rw [aut_pow_zpow φ Q hφ]
      have he : z ^ (Q ^ (r*s) - 1) = 1 := by
        rw [pow_mul, ← geom_sum_mul (Q ^ r) s, mul_comm, zpow_mul, hz]
        exact hy'
      simpa only [zpow_sub, zpow_one, mul_inv_eq_one] using he
    let v : fixedTorus φ (r*s) := ⟨z, by
      change φ^[r*s] z = z
      rw [← aut_pow_apply]
      exact hperiod⟩
    refine ⟨v, Subtype.ext ?_⟩
    change z⁻¹ * ((torusAutomorphism φ (r*s) ^ r) v).val = y.val
    rw [torusAutomorphism_pow_val, aut_pow_zpow φ Q hφ]
    change z⁻¹ * z ^ (Q ^ r) = y.val
    calc
      z⁻¹ * z ^ (Q ^ r) = z ^ (Q ^ r) * z⁻¹ := mul_comm _ _
      _ = z ^ (Q ^ r - 1) := by rw [zpow_sub, zpow_one]
      _ = y.val := hz
  · rintro _ ⟨x, rfl⟩
    exact lang_mem_norm_ker φ r s x

variable {C : Type*} [CommGroup C]

include hφ in
theorem existsUnique_inflate_of_fixed (r s : ℕ) (hQ : Q ^ r ≠ 1)
    (hQneg : Q ^ r ≠ -1) (hs : 0 < s) (χ : fixedTorus φ (r*s) →* C)
    (hχ : χ.comp (torusAutomorphism φ (r*s) ^ r).toMonoidHom = χ) :
    ∃! ξ : fixedTorus φ r →* C, inflate φ r s ξ = χ := by
  have hker : (norm φ r s).ker ≤ χ.ker := by
    rw [norm_ker_eq_lang_range L φ Q hφ r s hQ]
    rintro _ ⟨x, rfl⟩
    change χ (x⁻¹ * (torusAutomorphism φ (r*s) ^ r) x) = 1
    rw [map_mul, map_inv]
    have hfix := DFunLike.congr_fun hχ x
    change χ ((torusAutomorphism φ (r*s) ^ r) x) = χ x at hfix
    rw [hfix, inv_mul_cancel]
  have hsurj := norm_surjective_of_power L φ Q hφ r s hQneg hs
  let ξ := (norm φ r s).liftOfSurjective hsurj ⟨χ, hker⟩
  have hξ : inflate φ r s ξ = χ := by
    exact (norm φ r s).liftOfRightInverse_comp _ _ ⟨χ, hker⟩
  refine ⟨ξ, hξ, ?_⟩
  intro η hη
  ext y
  obtain ⟨x, rfl⟩ := hsurj y
  exact (DFunLike.congr_fun hη x).trans (DFunLike.congr_fun hξ x).symm

include hφ in
theorem exists_inflate_iff_fixed (r s : ℕ) (hQ : Q ^ r ≠ 1)
    (hQneg : Q ^ r ≠ -1) (hs : 0 < s) (χ : fixedTorus φ (r*s) →* C) :
    (∃ ξ : fixedTorus φ r →* C, inflate φ r s ξ = χ) ↔
      χ.comp (torusAutomorphism φ (r*s) ^ r).toMonoidHom = χ := by
  constructor
  · rintro ⟨ξ, rfl⟩
    exact inflate_fixed φ r s ξ
  · intro hχ
    exact (existsUnique_inflate_of_fixed L φ Q hφ r s hQ hQneg hs χ hχ).exists

end Scalar
end Feit.ScalarTorusNormDescentR3
