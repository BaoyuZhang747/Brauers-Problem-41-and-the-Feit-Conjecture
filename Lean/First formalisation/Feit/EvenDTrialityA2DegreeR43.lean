import Feit.VirtualDeterminant
import Mathlib.Tactic.Linarith

/-! The manuscript's three-character A2 degree calculation. Published
classification supplies exactly the three labels and their degrees; the
trivial and Steinberg coefficients are the precise cited inputs. The middle
coefficient two is DERIVED from the actual virtual degree for either parity,
not supplied as a multiplicity assumption. -/

noncomputable section
open scoped Classical BigOperators
namespace Feit.EvenDTrialityA2DegreeR43
variable {M : Type} [Group M] [Finite M]

/-- Evaluate the degree of the actual virtual character from its precise
three-label support. No decomposition equality is assumed. -/
theorem degree_three (R : VirtualCharacter M) (a b c : Irr M)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hsupport : R.support ⊆ {a, b, c}) :
    VirtualCharacter.degree R = R a * (a.degree : ℤ) +
      R b * (b.degree : ℤ) + R c * (c.degree : ℤ) := by
  classical
  calc
    VirtualCharacter.degree R = ∑ chi ∈ ({a, b, c} : Finset (Irr M)),
        R chi * (chi.degree : ℤ) :=
      Finsupp.sum_of_support_subset R hsupport _ (by intros; simp)
    _ = _ := by simp [hab, hac, hbc, add_assoc]

/-- Both parity cases: delta=1 is split, delta=-1 is unitary. The virtual
Deligne--Lusztig degree and the three ordinary degrees force coefficient 2. -/
theorem middle_coefficient_two (R : VirtualCharacter M) (a b c : Irr M)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hsupport : R.support ⊆ {a, b, c}) (q delta : ℤ) (hq : 2 ≤ q)
    (hdelta : delta = 1 ∨ delta = -1)
    (hdegreeA : (a.degree : ℤ) = 1)
    (hdegreeB : (b.degree : ℤ) = q * (q + delta))
    (hdegreeC : (c.degree : ℤ) = q^3)
    (htrivial : R a = 1) (hsteinberg : R c = delta)
    (hdegree : VirtualCharacter.degree R =
      delta * (q + delta) * (q^2 + delta*q + 1)) :
    R b = 2 := by
  have hsum := degree_three R a b c hab hac hbc hsupport
  rw [hdegreeA, hdegreeB, hdegreeC, htrivial, hsteinberg, hdegree] at hsum
  have hq0 : q ≠ 0 := by omega
  rcases hdelta with rfl | rfl
  · have hqp : q + 1 ≠ 0 := by omega
    have hz : (R b - 2) * (q * (q + 1)) = 0 := by nlinarith [hsum]
    have h := (mul_eq_zero.mp hz).resolve_right (mul_ne_zero hq0 hqp)
    omega
  · have hqm : q + -1 ≠ 0 := by omega
    have hz : (R b - 2) * (q * (q + -1)) = 0 := by nlinarith [hsum]
    have h := (mul_eq_zero.mp hz).resolve_right (mul_ne_zero hq0 hqm)
    omega

end Feit.EvenDTrialityA2DegreeR43

