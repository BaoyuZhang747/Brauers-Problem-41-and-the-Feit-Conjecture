import Feit.FiniteWeylPowersR11
import Mathlib.Data.Nat.ModEq

/-! Literal positive-congruence formulation of manuscript frob:finite-weyl-powers.
The progression presentation in the parent covers all positive congruent powers,
including the degenerate modulus zero and modulus one without extra assumptions. -/
noncomputable section
namespace Feit.FiniteWeylPowersCongruenceR11
variable (W : Type*) [Group W] [Finite W] (phi : MulAut W)
  {H : Type*} [Group H] (rho : W →* H) (F : H)
  (hF : ∀ w, rho (phi w) = F * rho w * F⁻¹)

include hF in
/-- The exact manuscript identity for every positive exponent congruent to one. -/
theorem finite_weyl_powers (M : ℕ)
    (hM : Monoid.exponent (FiniteWeylPowersR11.Extension W phi) ∣ M)
    (w : W) (b : ℕ) (hb : 0 < b) (hcong : Nat.ModEq M b 1) :
    (rho w * F)^b = rho w * F^b := by
  obtain ⟨k, rfl⟩ :=
    (Nat.modEq_iff_exists_eq_add (Nat.succ_le_of_lt hb)).mp hcong.symm
  exact FiniteWeylPowersR11.finite_weyl_powers W phi rho F hF M hM w k

end Feit.FiniteWeylPowersCongruenceR11
