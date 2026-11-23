import Feit.CenteredUnitaryTraceHomR2
import Feit.FiniteAdditiveCharacterFieldR2
import Feit.ComplementQuotientLines

/-! The actual trace character on the genuine signed unitary U2.
The matrix trace is already F-valued. Only the finite-field trace F to
ZMod p is composed with the primitive exponential character. The proved
surjectivity of the actual U2 trace homomorphism gives exact order and field. -/

noncomputable section
namespace Feit.CenteredUnitaryTraceCharacterR3
open CenteredUnitaryTraceHomR2 FiniteAdditiveCharacterFieldR2

variable (p : ℕ) [Fact p.Prime]
    (F K : Type*) [Field F] [Finite F] [Field K]
    [Algebra (ZMod p) F] [Algebra F K]
    (hquad : Module.finrank F K = 2)
    {S : Type*} [Fintype S] [DecidableEq S] (lengths : S → ℕ)

/-- The source character, constructed on the actual unitary U2. -/
def theta : second F K hquad lengths →* ℂˣ :=
  (traceLinearCharacter p F).comp (traceHom F K hquad lengths)

@[simp] theorem theta_apply (u : second F K hquad lengths) :
    (theta p F K hquad lengths u : ℂ) = primeCharacter p
      (Algebra.trace (ZMod p) F (traceHom F K hquad lengths u).toAdd) := by
  change (linearCharacter p (Algebra.trace (ZMod p) F)
    (traceHom F K hquad lengths u) : ℂ) = _
  rw [linearCharacter_apply]
  rfl

theorem theta_value_pow (u : second F K hquad lengths) :
    (theta p F K hquad lengths u : ℂ) ^ p = 1 := by
  rw [theta_apply]
  exact primeCharacter_value_pow p _

theorem theta_eq_one_of_third (u : second F K hquad lengths)
    (hu : u.val.val - 1 ∈ WeightedMatrixFiltrationR2.filtration K
      (CenteredJordanSumR2.weights lengths) 3) :
    theta p F K hquad lengths u = 1 := by
  change traceLinearCharacter p F (traceHom F K hquad lengths u) = 1
  rw [traceHom_eq_one_of_third F K hquad lengths u hu, map_one]

theorem theta_order (hsupport : ∃ s, 2 ≤ lengths s) :
    orderOf (theta p F K hquad lengths) = p := by
  unfold theta
  rw [ComplementQuotientLines.orderOf_comp_of_surjective _
    (traceHom_surjective F K hquad lengths hsupport), traceLinearCharacter_order]

theorem theta_field (hsupport : ∃ s, 2 ≤ lengths s) :
    characterField (fun u => (theta p F K hquad lengths u : ℂ)) = cyclotomicField p := by
  change characterField ((fun x : Multiplicative F =>
    (traceLinearCharacter p F x : ℂ)) ∘ traceHom F K hquad lengths) = _
  rw [characterField_comp_eq_of_surjective _ _
    (traceHom_surjective F K hquad lengths hsupport), traceLinearCharacter_field]

end Feit.CenteredUnitaryTraceCharacterR3
