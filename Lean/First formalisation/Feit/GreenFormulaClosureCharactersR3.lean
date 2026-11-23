import Feit.GreenFormulaRestrictionsR3
import Feit.FiniteFieldFrobeniusCayleyR2

/-! Concrete ambient choices for the formula-defined characters.

The actual `AlgebraicClosure F` lies in the same universe as `F` and already
has its field, algebraic-extension and algebraically-closed instances.
The quadratic embedding is the existing proved
`FiniteFieldFrobeniusCayleyR2.closureEmbedding`: finite dimensionality follows
from `finrank = 2`, and `IsAlgClosed.lift` constructs the embedding.
Thus the character and determinant-one restriction APIs below require no
ambient-field or embedding availability premise. All reviewed mathematical
input propositions remain explicit; no new existence input is introduced. -/

noncomputable section
namespace Feit.GreenFormulaClosureCharactersR3
open GreenCharacterFormulaInputR3 GreenUnipotentRestrictionInputR3
open PartitionJordanStringsR3 NilpotentJordanBasisInputR3
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInput.{0,0})

section Linear
variable (hGL : LinearCharacterFormulaInput h hb hJordan)
  (F : Type) [Field F] [Finite F] (n : ℕ) (hn : 0 < n) (lam : PartitionOf n)

/-- The canonical actual GL character at the constructed algebraic closure. -/
def linearCharacter : Irr ((Matrix (Fin n) (Fin n) F)ˣ) :=
  GreenFormulaCharactersR3.linearCharacter h hb hJordan hGL F (AlgebraicClosure F) n hn lam

@[simp] theorem linearCharacter_apply (g : (Matrix (Fin n) (Fin n) F)ˣ) :
    linearCharacter h hb hJordan hGL F n hn lam g =
      (linearValueN h hb F (AlgebraicClosure F) hJordan n lam g : ℂ) := rfl

theorem linearCharacter_field :
    (linearCharacter h hb hJordan hGL F n hn lam).field = ⊥ :=
  GreenFormulaCharacterFieldsR3.linearCharacter_field h hb hJordan hGL
    F (AlgebraicClosure F) n hn lam

variable (hres : LinearUnipotentRestrictionInput h hb hJordan)

/-- The same character restricted irreducibly to the actual SL group. -/
def linearRestriction : Irr (Matrix.SpecialLinearGroup (Fin n) F) :=
  GreenFormulaRestrictionsR3.linearRestriction h hb hJordan hGL hres
    F (AlgebraicClosure F) n hn lam

@[simp] theorem linearRestriction_apply (g : Matrix.SpecialLinearGroup (Fin n) F) :
    linearRestriction h hb hJordan hGL F n hn lam hres g =
      linearCharacter h hb hJordan hGL F n hn lam (Matrix.SpecialLinearGroup.toGL g) :=
  GreenFormulaRestrictionsR3.linearRestriction_apply h hb hJordan hGL hres
    F (AlgebraicClosure F) n hn lam g

theorem linearRestriction_field :
    (linearRestriction h hb hJordan hGL F n hn lam hres).field = ⊥ :=
  GreenFormulaRestrictionsR3.linearRestriction_field h hb hJordan hGL hres
    F (AlgebraicClosure F) n hn lam

theorem linearRestriction_degree :
    (linearRestriction h hb hJordan hGL F n hn lam hres).degree =
      (linearCharacter h hb hJordan hGL F n hn lam).degree :=
  GreenFormulaRestrictionsR3.linearRestriction_degree h hb hJordan hGL hres
    F (AlgebraicClosure F) n hn lam

end Linear

section Unitary
variable (hGU : UnitaryCharacterFormulaInput h hb hJordan)
  (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2) (n : ℕ) (hn : 0 < n) (lam : PartitionOf n)

/-- The canonical GU character using the existing actual quadratic embedding. -/
def unitaryCharacter : Irr (standardGU F K hquad n) :=
  GreenFormulaCharactersR3.unitaryCharacter h hb hJordan hGU
    F K (AlgebraicClosure F) hquad
    (FiniteFieldFrobeniusCayleyR2.closureEmbedding F K hquad) n hn lam

@[simp] theorem unitaryCharacter_apply (g : standardGU F K hquad n) :
    unitaryCharacter h hb hJordan hGU F K hquad n hn lam g =
      (FiniteGreenMatrixValuesR3.unitaryValue h hb F K (AlgebraicClosure F) hquad
        (FiniteFieldFrobeniusCayleyR2.closureEmbedding F K hquad) hJordan n lam g : ℂ) := rfl

theorem unitaryCharacter_field :
    (unitaryCharacter h hb hJordan hGU F K hquad n hn lam).field = ⊥ :=
  GreenFormulaCharacterFieldsR3.unitaryCharacter_field h hb hJordan hGU
    F K (AlgebraicClosure F) hquad
    (FiniteFieldFrobeniusCayleyR2.closureEmbedding F K hquad) n hn lam

variable (hres : UnitaryUnipotentRestrictionInput h hb hJordan)

/-- The same character restricted irreducibly to the actual SU group. -/
def unitaryRestriction : Irr (standardSU F K hquad n) :=
  GreenFormulaRestrictionsR3.unitaryRestriction h hb hJordan hGU hres
    F K (AlgebraicClosure F) hquad
    (FiniteFieldFrobeniusCayleyR2.closureEmbedding F K hquad) n hn lam

@[simp] theorem unitaryRestriction_apply (g : standardSU F K hquad n) :
    unitaryRestriction h hb hJordan hGU F K hquad n hn lam hres g =
      unitaryCharacter h hb hJordan hGU F K hquad n hn lam (toGU F K hquad n g) :=
  GreenFormulaRestrictionsR3.unitaryRestriction_apply h hb hJordan hGU hres
    F K (AlgebraicClosure F) hquad
    (FiniteFieldFrobeniusCayleyR2.closureEmbedding F K hquad) n hn lam g

theorem unitaryRestriction_field :
    (unitaryRestriction h hb hJordan hGU F K hquad n hn lam hres).field = ⊥ :=
  GreenFormulaRestrictionsR3.unitaryRestriction_field h hb hJordan hGU hres
    F K (AlgebraicClosure F) hquad
    (FiniteFieldFrobeniusCayleyR2.closureEmbedding F K hquad) n hn lam

theorem unitaryRestriction_degree :
    (unitaryRestriction h hb hJordan hGU F K hquad n hn lam hres).degree =
      (unitaryCharacter h hb hJordan hGU F K hquad n hn lam).degree :=
  GreenFormulaRestrictionsR3.unitaryRestriction_degree h hb hJordan hGU hres
    F K (AlgebraicClosure F) hquad
    (FiniteFieldFrobeniusCayleyR2.closureEmbedding F K hquad) n hn lam

end Unitary
end Feit.GreenFormulaClosureCharactersR3
