import Feit.B3CentralTwistPairR44

/-! The original odd-power scalar calculation before canonical Jordan
covariance in odd B. The scalar Frobenius sign and the three normal forms
(involution, central square, or order four with the displayed rational
inverter) yield the actual rational central multiple. No power-conjugacy
conclusion or character Galois conclusion is supplied. The concrete
semisimple representatives/inverter and subsequent label compatibility
still need their original source specialization. -/

noncomputable section
set_option Elab.async false
namespace Feit.B3CentralScalarPowersR44

variable {C G : Type*} [CommGroup C] [Group G]
    (iota : C →* G) (hcentral : ∀ c g, Commute (iota c) g)
    (sigma : MulAut C) (F : MulAut G)
    (tau delta : C) (hdelta : delta ^ 2 = 1)
    (htau : sigma tau = delta * tau)

include hdelta htau in
theorem even_scalar_fixed (m : ℕ) :
    sigma (tau ^ (2 * m)) = tau ^ (2 * m) := by
  have hd : delta ^ (2 * m) = 1 := by rw [pow_mul, hdelta, one_pow]
  simp only [map_pow, htau, mul_pow, hd, one_mul]

include hcentral in
theorem conjugate_lift_odd_power (y g : G) (m : ℕ)
    (hconj : g * y ^ (2 * m + 1) * g⁻¹ = y) :
    g * (iota tau * y) ^ (2 * m + 1) * g⁻¹ =
      iota (tau ^ (2 * m)) * (iota tau * y) := by
  have hcomm := hcentral (tau ^ (2 * m + 1)) g
  calc
    g * (iota tau * y) ^ (2 * m + 1) * g⁻¹ =
        g * (iota (tau ^ (2 * m + 1)) * y ^ (2 * m + 1)) * g⁻¹ := by
      rw [(hcentral tau y).mul_pow, map_pow]
    _ = iota (tau ^ (2 * m + 1)) * (g * y ^ (2 * m + 1) * g⁻¹) := by
      rw [← mul_assoc g, ← hcomm.eq]
      simp only [mul_assoc]
    _ = iota (tau ^ (2 * m + 1)) * y := by rw [hconj]
    _ = iota (tau ^ (2 * m)) * (iota tau * y) := by
      rw [pow_add, pow_one, map_mul, mul_assoc]

include hcentral hdelta htau in
/-- The involution case and the a=0 central-square case, with the actual
fixed scalar sign and identity conjugator. -/
theorem central_square_power (y : G) (eps : C)
    (heps : sigma eps = eps) (hy : y ^ 2 = iota eps) (m : ℕ) :
    ∃ c : C, sigma c = c ∧
      (iota tau * y) ^ (2 * m + 1) = iota c * (iota tau * y) := by
  let c := (tau ^ 2 * eps) ^ m
  have ht2 : sigma (tau ^ 2) = tau ^ 2 := by
    simpa using even_scalar_fixed sigma tau delta hdelta htau 1
  have hc : sigma c = c := by simp only [c, map_pow, map_mul, ht2, heps]
  have hs : (iota tau * y) ^ 2 = iota (tau ^ 2 * eps) := by
    rw [(hcentral tau y).mul_pow, hy, ← map_pow, ← map_mul]
  refine ⟨c, hc, ?_⟩
  rw [pow_add, pow_one, pow_mul, hs, ← map_pow]

include hcentral hdelta htau in
/-- In the noncentral order-four case, the displayed rational inverter
handles the cubic residue; both odd residues use the same fixed scalar. -/
theorem order_four_power (y r : G) (hy4 : y ^ 4 = 1)
    (hr : r * y ^ 3 * r⁻¹ = y) (hrF : F r = r) (m : ℕ) :
    ∃ c : C, sigma c = c ∧
      ∃ g : G, F g = g ∧
        g * (iota tau * y) ^ (2 * m + 1) * g⁻¹ =
          iota c * (iota tau * y) := by
  refine ⟨tau ^ (2 * m), even_scalar_fixed sigma tau delta hdelta htau m, ?_⟩
  rcases Nat.even_or_odd m with hm | hm
  · obtain ⟨n, hn⟩ := hm
    have hpow : y ^ (2 * m + 1) = y := by
      rw [show 2 * m + 1 = 4 * n + 1 by omega, pow_add, pow_mul, hy4,
        one_pow, pow_one, one_mul]
    refine ⟨1, map_one F, conjugate_lift_odd_power iota hcentral tau y 1 m ?_⟩
    simpa only [one_mul, inv_one, mul_one] using hpow
  · obtain ⟨n, hn⟩ := hm
    have hpow : y ^ (2 * m + 1) = y ^ 3 := by
      rw [show 2 * m + 1 = 4 * n + 3 by omega, pow_add, pow_mul, hy4,
        one_pow, one_mul]
    refine ⟨r, hrF, conjugate_lift_odd_power iota hcentral tau y r m ?_⟩
    simpa only [hpow] using hr

end Feit.B3CentralScalarPowersR44
