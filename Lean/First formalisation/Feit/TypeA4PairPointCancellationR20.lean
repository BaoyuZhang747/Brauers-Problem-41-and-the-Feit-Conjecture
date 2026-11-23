import Feit.TypeA4PairOrderFivePointR20

/-! The literal positive lift cancels the p-power action on the SAME order-five
point for the two residues in the manuscript. This is units arithmetic on the
constructed torus; an actual field Frobenius and finite-group attachment are separate. -/
noncomputable section
namespace Feit.TypeA4PairPointCancellationR20
open TypeA4PairGlueLatticeR20 TypeA4PairPositiveLiftR20 TypeA4PairOrderFivePointR20

variable {K : Type*} [Field K] {ζ : Kˣ} (hζ : IsPrimitiveRoot ζ 5)

/-- The existing order-five point gives cancellation for the exact exponent
congruence; no scalar action on a separately supplied point is assumed. -/
theorem scalar_cancel (p n : ℕ) (hmod : (p * 2 ^ n) % 5 = 1) (x : glued) :
    p • point hζ ((gluedPositiveLift.toEquiv ^ n) x) = point hζ x := by
  rw [point_positiveLift_power, ← mul_smul]
  have h := mod_addOrderOf_nsmul (point hζ) (p * 2 ^ n)
  rw [point_order, hmod, one_nsmul] at h
  exact (congrArg (fun t : glued →+ Additive Kˣ => t x) h).symm

/-- Residue2 uses the third positive-lift power, while residue3 uses the first. -/
theorem exists_positiveLift_cancel (p : ℕ) (hp : p % 5 = 2 ∨ p % 5 = 3) :
    ∃ n : ℕ, (n = 1 ∨ n = 3) ∧ ∀ x : glued,
      p • point hζ ((gluedPositiveLift.toEquiv ^ n) x) = point hζ x := by
  rcases hp with hp | hp
  · refine ⟨3, Or.inr rfl, ?_⟩
    exact scalar_cancel hζ p 3 (by norm_num [Nat.mul_mod, hp])
  · refine ⟨1, Or.inl rfl, ?_⟩
    exact scalar_cancel hζ p 1 (by norm_num [Nat.mul_mod, hp])

/-- Literal unit-valued form for combination with the actual Frobenius map. -/
theorem exists_positiveLift_unit_cancel (p : ℕ) (hp : p % 5 = 2 ∨ p % 5 = 3) :
    ∃ n : ℕ, (n = 1 ∨ n = 3) ∧ ∀ x : glued,
      (point hζ ((gluedPositiveLift.toEquiv ^ n) x)).toMul ^ p = (point hζ x).toMul := by
  obtain ⟨n, hn, h⟩ := exists_positiveLift_cancel hζ p hp
  refine ⟨n, hn, ?_⟩
  intro x
  exact congrArg Additive.toMul (h x)

end Feit.TypeA4PairPointCancellationR20
