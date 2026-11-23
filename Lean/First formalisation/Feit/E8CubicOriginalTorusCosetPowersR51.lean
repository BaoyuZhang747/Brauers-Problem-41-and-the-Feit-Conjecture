import Feit.LangNormCarrier

/-! Literal powers in the original torus generating coset. The normal group
and its embedding in the algebraic torus are the same objects as in Lang's
norm construction. No Shintani representative is selected. The finite-order
and norm-power identities are deductions from the actual semidirect product.
-/
noncomputable section
set_option Elab.async false
namespace Feit.E8CubicOriginalTorusCosetPowersR51
open LangNormCarrier

variable {N Q X : Type*} [Group N] [Group Q] [Group X]
  (action : Q →* MulAut N) (i : N →* X) (F : X →* X) (phi : Q)
  (hcompat : ∀ n : N, i (action phi n) = F (i n))
  (r : ℕ) (horder : orderOf phi = r)

theorem original_power_right (x : N) (k : ℕ) :
    ((⟨x, phi⟩ : N ⋊[action] Q) ^ k).right = phi ^ k :=
  map_pow (SemidirectProduct.rightHom : N ⋊[action] Q →* Q) _ _

include horder in
theorem original_power_coset (x : N) (k : ℕ) (hk : k ≡ 1 [MOD r]) :
    ((⟨x, phi⟩ : N ⋊[action] Q) ^ k).right = phi := by
  rw [original_power_right]
  have he : phi ^ k = phi ^ 1 := pow_eq_pow_iff_modEq.mpr (by simpa only [horder] using hk)
  simpa only [pow_one] using he

include horder in
theorem original_norm_inl (x : N) :
    (SemidirectProduct.inl (((⟨x, phi⟩ : N ⋊[action] Q) ^ r).left) : N ⋊[action] Q) =
      (⟨x, phi⟩ : N ⋊[action] Q) ^ r := by
  apply SemidirectProduct.ext
  · rfl
  · change 1 = ((⟨x, phi⟩ : N ⋊[action] Q) ^ r).right
    rw [original_power_right, ← horder, pow_orderOf_eq_one]

include hcompat horder in
theorem original_torus_norm_power (x : N) (k : ℕ) (hk : k ≡ 1 [MOD r]) :
    twistedProduct F (i (((⟨x, phi⟩ : N ⋊[action] Q) ^ k).left)) r =
      (twistedProduct F (i x) r) ^ k := by
  let h : N ⋊[action] Q := ⟨x, phi⟩
  have hp : (⟨(h ^ k).left, phi⟩ : N ⋊[action] Q) = h ^ k := by
    apply SemidirectProduct.ext
    · rfl
    · exact (original_power_coset action phi r horder x k hk).symm
  have hn : (SemidirectProduct.inl ((h ^ r).left) : N ⋊[action] Q) = h ^ r :=
    original_norm_inl action phi r horder x
  have he : (h ^ k) ^ r = (h ^ r) ^ k := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  calc
    _ = i (((⟨(h ^ k).left, phi⟩ : N ⋊[action] Q) ^ r).left) :=
      (semidirect_power_left F action i phi hcompat (h ^ k).left r).symm
    _ = i (((h ^ k) ^ r).left) := by rw [hp]
    _ = i (((h ^ r) ^ k).left) := by rw [he]
    _ = i ((h ^ r).left ^ k) := by rw [← hn, ← map_pow]; rfl
    _ = i ((h ^ r).left) ^ k := map_pow i _ _
    _ = _ := by rw [semidirect_power_left F action i phi hcompat x r]

include horder in
theorem original_quotient_order_dvd (x : N) :
    r ∣ orderOf (⟨x, phi⟩ : N ⋊[action] Q) := by
  rw [← horder]
  exact orderOf_map_dvd (SemidirectProduct.rightHom : N ⋊[action] Q →* Q) ⟨x,phi⟩

include hcompat horder in
theorem original_torus_coset_order (hi : Function.Injective i) (hr : 0 < r) (x : N) :
    orderOf (⟨x, phi⟩ : N ⋊[action] Q) = r * orderOf (twistedProduct F (i x) r) := by
  have hn : orderOf (twistedProduct F (i x) r) =
      orderOf ((⟨x, phi⟩ : N ⋊[action] Q) ^ r) := by
    rw [← semidirect_power_left F action i phi hcompat x r, orderOf_injective i hi]
    rw [← original_norm_inl action phi r horder x]
    exact (orderOf_injective
      (SemidirectProduct.inl : N →* N ⋊[action] Q) SemidirectProduct.inl_injective _).symm
  rw [hn, orderOf_pow_of_dvd hr.ne' (original_quotient_order_dvd action phi r horder x),
    Nat.mul_div_cancel' (original_quotient_order_dvd action phi r horder x)]

end Feit.E8CubicOriginalTorusCosetPowersR51
