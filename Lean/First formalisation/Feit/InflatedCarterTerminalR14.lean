import Feit.InflatedCarterThetaR14
import Feit.CarterRepresentativeChangeR14
import Feit.CyclicLiftSourceTransportR14

/-! The terminal representative on the original inflated coinduced carrier.
Radical invariance derives theta(1)=1 on that carrier; the actual inducing
representation then supplies theta(t)=rho(t^-1). The chosen source extension
cancels this value at t=n^r. No theta-word collapse or desired period is assumed. -/
noncomputable section
namespace Feit.InflatedCarterTerminalR14
open ParabolicLeviProjectionR13 (inflate)
open RadicalAverageTranslationR14 (theta translate)

variable {K S V : Type*} [Field K] [CharZero K] [Group S] [Fintype S]
  [AddCommGroup V] [Module K V]
variable (P L U : Subgroup S) (hLP : L ≤ P) (hUP : U ≤ P)
  (hdis : L ⊓ U = ⊥)
  (hfactor : ∀ p : P, ∃ l : L, ∃ u : U, (p : S) = l * u)
  [(U.subgroupOf P).Normal] (ρ : Representation K L V)

local notation "ρP" => inflate P L U hLP hUP hdis hfactor ρ
local notation "CP" => Representation.coindV P.subtype ρP

theorem theta_one (f : CP) : theta (K := K) U 1 f.val = f.val := by
  have ht : translate (K := K) 1 f.val = f.val := by
    funext x
    simp only [RadicalAverageTranslationR14.translate_apply, inv_one, one_mul]
  change RadicalAverageProductCompositionR14.average U (translate (K := K) 1 f.val) = f.val
  rw [ht]
  exact RadicalThetaReductionR14.average_fixed U f.val
    (InflatedCarterThetaR14.coind_left_invariant P L U hLP hUP hdis hfactor ρ f)
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne')

theorem theta_levi (t : L) (f : CP) (x : S) :
    theta (K := K) U (t : S) f.val x = ρ t⁻¹ (f.val x) := by
  have h := CarterRepresentativeChangeR14.theta_right_source P ρP U 1
    (Subgroup.inclusion hLP t) f x
  rw [one_mul] at h
  change theta (K := K) U (t : S) f.val x =
    ρP (Subgroup.inclusion hLP t⁻¹) (theta (K := K) U 1 f.val x) at h
  rw [ParabolicLeviProjectionR13.inflate_levi,
    theta_one P L U hLP hUP hdis hfactor ρ f] at h
  exact h

theorem levi_cancel (t : L) (f : CP) (x : S) :
    ρ t (theta (K := K) U (t : S) f.val x) = f.val x := by
  rw [theta_levi P L U hLP hUP hdis hfactor ρ t f x]
  have h : ρ t * ρ t⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  exact LinearMap.congr_fun h (f.val x)

theorem source_power_cancel (phi : MulAut S) (n : S)
    (Ξ : Representation K (CyclicLiftQuotientR14.carrier phi L n) V)
    (hext : ∀ l : L, Ξ (CyclicLiftSourceTransportR14.lowerHom phi L n l) = ρ l)
    (r : ℕ) (horder : orderOf phi = r) (hfix : phi n = n) (hpow : n ^ r ∈ L)
    (f : CP) (x : S) :
    ((CyclicLiftSourceTransportR14.sourceUnit phi L n Ξ).val ^ r)
      (theta (K := K) U (n ^ r) f.val x) = f.val x := by
  rw [CyclicLiftSourceTransportR14.source_power phi L n Ξ ρ hext r horder hfix hpow]
  exact levi_cancel P L U hLP hUP hdis hfactor ρ ⟨n ^ r, hpow⟩ f x

end Feit.InflatedCarterTerminalR14
