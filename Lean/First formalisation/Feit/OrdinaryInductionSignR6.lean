import Feit.OrdinaryMultiplicityMatrixR6

/-! An actual ordinary induced-character multiplicity cannot be negative.
Thus a proved signed unit coefficient has sign +1. The argument uses the
already constructed intertwining dimension, not a positivity hypothesis. -/

noncomputable section
namespace Feit.OrdinaryInductionSignR6
open OrdinaryMultiplicityMatrixR6

theorem natCast_ne_neg_one (m : ℕ) : (m : ℂ)≠-1 := by
  intro he
  have hr := congrArg Complex.re he
  simp only [Complex.natCast_re,Complex.neg_re,Complex.one_re] at hr
  have hp : (0:ℝ)≤(m:ℝ) := Nat.cast_nonneg m
  linarith

variable {G M : Type} [Group G] [Group M] [Finite G] [Finite M]
  (P : Subgroup G) (pi : P →* M) (chi : Irr G) (beta : Irr M)

theorem pairing_ne_neg_one :
    characterInnerProduct (chi : G → ℂ)
      (inducedCharacterFunction P (fun t => beta (pi t)))≠-1 := by
  rw [← multiplicity_cast P pi chi beta]
  exact natCast_ne_neg_one _

theorem pairing_one_of_signed
    (hsign : characterInnerProduct (chi : G → ℂ)
        (inducedCharacterFunction P (fun t => beta (pi t)))=1 ∨
      characterInnerProduct (chi : G → ℂ)
        (inducedCharacterFunction P (fun t => beta (pi t)))=-1) :
    characterInnerProduct (chi : G → ℂ)
      (inducedCharacterFunction P (fun t => beta (pi t)))=1 := by
  rcases hsign with h | h
  · exact h
  · exact False.elim (pairing_ne_neg_one P pi chi beta h)

theorem pairing_one_of_square_one
    (hsquare : (characterInnerProduct (chi : G → ℂ)
      (inducedCharacterFunction P (fun t => beta (pi t))))^2=1) :
    characterInnerProduct (chi : G → ℂ)
      (inducedCharacterFunction P (fun t => beta (pi t)))=1 :=
  pairing_one_of_signed P pi chi beta (sq_eq_one_iff.mp hsquare)

end Feit.OrdinaryInductionSignR6
