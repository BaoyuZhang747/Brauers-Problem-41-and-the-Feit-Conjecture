import Feit.LinearCharacters
import Feit.CharacterTypes
import Feit.CenteredStandardUnitaryGroupR3

/-! Actual rank-zero GL and GU character factors. The empty matrix group has
one element, so its unique irreducible character is constructed directly from
the trivial one-dimensional representation. No positive-rank Green formula or
new published comparison is used. These are the literal factors needed when
the middle block of a marked parabolic has rank zero. -/

noncomputable section
namespace Feit.RankZeroCharacterFactorsR6
open CenteredStandardUnitaryGroupR3

section General
variable (G : Type*) [Group G]

/-- The actual trace character of the trivial one-dimensional representation. -/
def trivialCharacter : Irr G :=
  Irr.ofOrdinary (OrdinaryIrreducibleCharacter.ofLinearCharacter (1 : G →* ℂˣ))

@[simp] theorem trivialCharacter_apply (g : G) : trivialCharacter G g = 1 := by
  simp [trivialCharacter]

@[simp] theorem trivialCharacter_degree : (trivialCharacter G).degree = 1 := by
  simp [trivialCharacter]

variable [Subsingleton G]

theorem irreducible_degree_one (χ : Irr G) : χ.degree = 1 := by
  letI : IsMulCommutative G := IsMulCommutative.of_comm (fun _ _ => Subsingleton.elim _ _)
  exact χ.realization.degree_eq_one_of_isMulCommutative

theorem irreducible_value_one (χ : Irr G) (g : G) : χ g = 1 := by
  rw [Subsingleton.elim g 1, Irr.apply_one, irreducible_degree_one G χ]
  simp

theorem irreducible_unique (χ : Irr G) : χ = trivialCharacter G := by
  apply Irr.ext
  intro g
  rw [trivialCharacter_apply, irreducible_value_one G χ g]

end General

section Linear
variable (F : Type*) [Field F]

/-- The canonical character of the literal group of invertible empty matrices. -/
def linearCharacter : Irr ((Matrix (Fin 0) (Fin 0) F)ˣ) :=
  trivialCharacter _

theorem linearCharacter_unique (χ : Irr ((Matrix (Fin 0) (Fin 0) F)ˣ)) :
    χ = linearCharacter F := irreducible_unique _ χ

@[simp] theorem linearCharacter_apply (g : (Matrix (Fin 0) (Fin 0) F)ˣ) :
    linearCharacter F g = 1 := trivialCharacter_apply _ g

@[simp] theorem linearCharacter_degree : (linearCharacter F).degree = 1 :=
  trivialCharacter_degree _

end Linear

section Unitary
variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K = 2)

/-- The canonical character of the actual standard unitary group in rank zero. -/
def unitaryCharacter : Irr (standardGU F K hquad 0) := trivialCharacter _

theorem unitaryCharacter_unique (χ : Irr (standardGU F K hquad 0)) :
    χ = unitaryCharacter F K hquad := irreducible_unique _ χ

@[simp] theorem unitaryCharacter_apply (g : standardGU F K hquad 0) :
    unitaryCharacter F K hquad g = 1 := trivialCharacter_apply _ g

@[simp] theorem unitaryCharacter_degree : (unitaryCharacter F K hquad).degree = 1 :=
  trivialCharacter_degree _

end Unitary
end Feit.RankZeroCharacterFactorsR6
