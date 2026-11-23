import Feit.StandardLinearRegularExtensionR8
import Feit.StandardLinearNoGraphArithmeticR7

/-! Literal corrected prime-field/graph words in the genuine regular
extension. The left GL matrix is retained, including its scalar part. -/
noncomputable section
namespace Feit.StandardLinearRegularWordR8
open Matrix StandardLinearRegularExtensionR8
variable (F : Type) [Field F] [Finite F] (n p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]

def preferred (d k : ℕ) : Multiplicative (ZMod 2)×(F≃ₐ[ZMod p]F) :=
  ((Multiplicative.ofAdd (1:ZMod 2))^d,
    (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) F)^k)

def word (g : GeneralLinearGroup (Fin n) F) (d k : ℕ) : Extension F n p :=
  ⟨g,preferred F p d k⟩

theorem preferred_action (d k : ℕ) :
    StandardLinearGraphFieldOuterR7.productAction F (Fin n) p (preferred F p d k)=
      (StandardLinearAutomorphismsR3.graph F (Fin n))^d*
        (StandardLinearNoGraphArithmeticR7.primeWord F (Fin n) p)^k := by
  change StandardLinearGraphFieldOuterR7.graphHom F (Fin n) ((Multiplicative.ofAdd (1:ZMod 2))^d)*
    StandardLinearGraphFieldOuterR7.coefficientAction F (Fin n) p
      ((FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) F)^k)=_
  rw [map_pow,map_pow,StandardLinearGraphFieldOuterR7.graphHom_generator]
  rfl

theorem action_word (g : GeneralLinearGroup (Fin n) F) (d k : ℕ) :
    action F n p (word F n p g d k)=LinearMatrixConjugationR3.specialLinear g*
      ((StandardLinearAutomorphismsR3.graph F (Fin n))^d*
        (StandardLinearNoGraphArithmeticR7.primeWord F (Fin n) p)^k) := by
  rw [word,action_element,preferred_action]
  rfl

theorem projection_word (g : GeneralLinearGroup (Fin n) F) (d k : ℕ) :
    StandardLinearStabilizerImageR7.projection F (Fin n) (action F n p (word F n p g d k))=
      (StandardLinearStabilizerImageR7.projection F (Fin n) (StandardLinearAutomorphismsR3.graph F (Fin n)))^d*
      (StandardLinearStabilizerImageR7.projection F (Fin n) (StandardLinearNoGraphArithmeticR7.primeWord F (Fin n) p))^k := by
  rw [action_word,map_mul,StandardLinearStabilizerImageR7.conjugation_projection,one_mul,map_mul,map_pow,map_pow]

end Feit.StandardLinearRegularWordR8
