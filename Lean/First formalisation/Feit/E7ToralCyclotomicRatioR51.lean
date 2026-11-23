import Feit.CyclotomicKummerCocycle

/-! The actual primary ratio is primitive, directly from its root-power
coordinate. The arithmetic generator equations are independent of X and
of its returns. No phase or common-return conclusion is an input. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7ToralCyclotomicRatioR51

theorem primitive_ratio_of_power
    (D M t : ℕ) (hD : 0 < D) (hM : 0 < M) (ht : t.Coprime M)
    (z : cyclotomicClosureˣ)
    (hz : IsPrimitiveRoot (z : cyclotomicClosure) (D * M))
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (haction : sigma (z : cyclotomicClosure) =
      (z : cyclotomicClosure) ^ (1 + D * t)) :
    IsPrimitiveRoot (CyclotomicKummerCocycle.ratio z sigma : cyclotomicClosure) M := by
  have hroot : IsPrimitiveRoot ((z : cyclotomicClosure) ^ D) M := by
    have h := hz.pow_of_dvd hD.ne' (dvd_mul_right D M)
    simpa only [Nat.mul_div_cancel_left M hD] using h
  have hratio : (CyclotomicKummerCocycle.ratio z sigma : cyclotomicClosure) =
      ((z : cyclotomicClosure) ^ D) ^ t := by
    rw [CyclotomicKummerCocycle.ratio_val, haction, pow_add, pow_one,
      mul_div_cancel_left₀ _ z.ne_zero, pow_mul]
  rw [hratio]
  exact hroot.pow_of_coprime t ht

end Feit.E7ToralCyclotomicRatioR51
