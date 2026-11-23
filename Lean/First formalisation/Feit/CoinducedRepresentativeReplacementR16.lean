import Feit.CarterRepresentativeChangeR14

/-! Cancellation of the same genuine source matrix on both sides of a
two-average identity. The three rational scales are arbitrary. -/
noncomputable section
namespace Feit.CoinducedRepresentativeReplacementR16
open CarterThetaCoefficientReturnR14 CarterRepresentativeChangeR14

variable {K G V : Type*} [Field K] [CharZero K] [Group G] [Fintype G]
  [AddCommGroup V] [Module K V]

theorem comp_iff_right_source (P Q U : Subgroup G)
    (rho : Representation K P V) (tau : Representation K Q V)
    (f : Representation.coindV P.subtype rho)
    (g : Representation.coindV Q.subtype tau)
    (a m : G) (p : P) (q : Q)
    (hconj : (q : G) * m = m * (p : G))
    (hvalue : tau q⁻¹ = rho p⁻¹) (s r : ℚ) :
    (rationalTheta (K := K) U (a * (q : G)) s g.val =
      rationalTheta (K := K) U ((a * (q : G)) * m) r f.val) ↔
    (rationalTheta (K := K) U a s g.val =
      rationalTheta (K := K) U (a * m) r f.val) := by
  have hfactor : (a * (q : G)) * m = (a * m) * (p : G) := by
    rw [mul_assoc, hconj, ← mul_assoc]
  have hinj : Function.Injective (tau q⁻¹) := by
    intro x y hxy
    have hh := congrArg (tau q) hxy
    have hmul : tau q * tau q⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel, map_one]
    change (tau q * tau q⁻¹) x = (tau q * tau q⁻¹) y at hh
    rw [hmul] at hh
    exact hh
  constructor
  · intro h
    funext x
    have hx := congrFun h x
    rw [rationalTheta_right_source Q tau, hfactor,
      rationalTheta_right_source P rho, ← hvalue] at hx
    exact hinj hx
  · intro h
    funext x
    rw [rationalTheta_right_source Q tau, hfactor,
      rationalTheta_right_source P rho, ← hvalue]
    exact congrArg (tau q⁻¹) (congrFun h x)

end Feit.CoinducedRepresentativeReplacementR16
