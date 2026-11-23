import Feit.CoinducedCarterTranslationR14
import Feit.CarterThetaCoefficientReturnR14

/-! Literal change of a representative by an element of the original inducing
subgroup. The original rho matrix is derived from the actual coinduced function
law. No homomorphic representative section or gallery identity is assumed. -/
noncomputable section
open scoped BigOperators Classical
namespace Feit.CarterRepresentativeChangeR14
open RadicalAverageTranslationR14 CarterThetaCoefficientReturnR14

variable {K G V : Type*} [Field K] [Group G] [Fintype G]
  [AddCommGroup V] [Module K V]

local instance subgroupFintype (H : Subgroup G) : Fintype H := Fintype.ofFinite _

variable (P : Subgroup G) (ρ : Representation K P V)

theorem translate_right_source (n : G) (p : P)
    (f : Representation.coindV P.subtype ρ) (x : G) :
    translate (K := K) (n * (p : G)) f.val x =
      ρ p⁻¹ (translate (K := K) n f.val x) := by
  change f.val ((n * (p : G))⁻¹ * x) = ρ p⁻¹ (f.val (n⁻¹ * x))
  rw [mul_inv_rev, mul_assoc]
  exact f.property p⁻¹ (n⁻¹ * x)

theorem theta_right_source (U : Subgroup G) (n : G) (p : P)
    (f : Representation.coindV P.subtype ρ) (x : G) :
    theta (K := K) U (n * (p : G)) f.val x =
      ρ p⁻¹ (theta (K := K) U n f.val x) := by
  rw [theta_apply, theta_apply, map_smul, map_sum]
  apply congrArg (fun v : V => (Nat.card U : K)⁻¹ • v)
  apply Finset.sum_congr rfl
  intro u _
  simpa only [translate_apply, mul_assoc] using
    translate_right_source P ρ n p f ((u : G) * x)

theorem rationalTheta_right_source [CharZero K]
    (U : Subgroup G) (n : G) (p : P) (s : ℚ)
    (f : Representation.coindV P.subtype ρ) (x : G) :
    rationalTheta (K := K) U (n * (p : G)) s f.val x =
      ρ p⁻¹ (rationalTheta (K := K) U n s f.val x) := by
  change (s : K) • theta (K := K) U (n * (p : G)) f.val x =
    ρ p⁻¹ ((s : K) • theta (K := K) U n f.val x)
  rw [theta_right_source P ρ, map_smul]

end Feit.CarterRepresentativeChangeR14
