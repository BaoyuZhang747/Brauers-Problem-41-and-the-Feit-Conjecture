import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The original faithful E6 argument separates the eight published triality
degrees for every q >= 2. These are arithmetic inequalities only; the cited
degree table and original Jordan/regular-embedding correspondence are separate. -/
set_option Elab.async false
namespace Feit.E6FaithfulTrialityDegreesR53

def phi12 (q : ℚ) : ℚ := q^4-q^2+1

theorem degree_chain (q : ℚ) (hq : 2 ≤ q) :
    1 < q*phi12 q ∧
    q*phi12 q < q^3/2*(q-1)^2*phi12 q ∧
    q^3/2*(q-1)^2*phi12 q < q^3/2*(q-1)^2*(q^2+q+1)^2 ∧
    q^3/2*(q-1)^2*(q^2+q+1)^2 < q^3/2*(q+1)^2*(q^2-q+1)^2 ∧
    q^3/2*(q+1)^2*(q^2-q+1)^2 < q^3/2*(q+1)^2*phi12 q ∧
    q^3/2*(q+1)^2*phi12 q < q^7*phi12 q ∧
    q^7*phi12 q < q^12 := by
  have hq0 : 0 < q := by linarith
  have hm : 0 < q-1 := by linarith
  have hs : 0 < q^2-1 := by nlinarith
  have hp : 0 < phi12 q := by
    unfold phi12
    nlinarith [sq_nonneg (q^2-1)]
  have hlo : 0 < q^2*(q-1)^2-2 := by
    have h1 : 4 ≤ q^2 := by nlinarith
    have h2 : 1 ≤ (q-1)^2 := by nlinarith
    have hmul := mul_le_mul h1 h2 (by norm_num : (0:ℚ) ≤ 1) (sq_nonneg q)
    nlinarith
  have hhi : 0 < 2*q^4-(q+1)^2 := by
    have hh : 0 ≤ q^2-(q+1) := by nlinarith
    have hprod : 0 ≤ (q^2-(q+1))*(q^2+(q+1)) :=
      mul_nonneg hh (by positivity)
    have h4 : 0 < q^4 := by positivity
    nlinarith [hprod]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · apply sub_pos.mp
    calc
      0 < (q-1)*(q^4+q^3+1) := by positivity
      _ = q*phi12 q-1 := by unfold phi12; ring
  · apply sub_pos.mp
    calc
      0 < q*phi12 q*(q^2*(q-1)^2-2)/2 := by positivity
      _ = q^3/2*(q-1)^2*phi12 q-q*phi12 q := by ring
  · apply sub_pos.mp
    calc
      0 < q^4*(q^2-1)^2 := by positivity
      _ = q^3/2*(q-1)^2*(q^2+q+1)^2-q^3/2*(q-1)^2*phi12 q := by
        unfold phi12
        ring
  · apply sub_pos.mp
    calc
      0 < 2*q^6 := by positivity
      _ = q^3/2*(q+1)^2*(q^2-q+1)^2-q^3/2*(q-1)^2*(q^2+q+1)^2 := by ring
  · apply sub_pos.mp
    calc
      0 < q^4*(q^2-1)^2 := by positivity
      _ = q^3/2*(q+1)^2*phi12 q-q^3/2*(q+1)^2*(q^2-q+1)^2 := by
        unfold phi12
        ring
  · apply sub_pos.mp
    calc
      0 < q^3*phi12 q*(2*q^4-(q+1)^2)/2 := by positivity
      _ = q^7*phi12 q-q^3/2*(q+1)^2*phi12 q := by ring
  · apply sub_pos.mp
    calc
      0 < q^7*(q-1)*(q^4+q+1) := by positivity
      _ = q^12-q^7*phi12 q := by unfold phi12; ring

end Feit.E6FaithfulTrialityDegreesR53
