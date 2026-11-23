import Feit.RegularMatrixExtensionActionR8
import Feit.StandardLinearRegularWordR8
import Feit.SourceOptionalWordActionR8

/-! The genuine regular linear extension acts on its original GL matrices
and actual PGL quotient, compatibly with every preferred word. -/
noncomputable section
open scoped Classical
namespace Feit.StandardLinearRegularMatrixR8
open Matrix StandardLinearRegularExtensionR8
variable (F : Type) [Field F] [Finite F] (n p : ℕ)
  [Fact p.Prime] [Algebra (ZMod p) F]

def regularGAction : Extension F n p→*MulAut (GeneralLinearGroup (Fin n) F) :=
  RegularMatrixExtensionActionR8.regularGAction (StandardLinearRegularActionR8.productAction F (Fin n) p)

def projectiveAction : Extension F n p→*MulAut (ProjGenLinGroup (Fin n) F) :=
  (ProjectiveMatrixFrobeniusR7.automorphismHom (Fin n) F).comp (regularGAction F n p)

theorem action_element (x : Extension F n p) (g : GeneralLinearGroup (Fin n) F) :
    regularGAction F n p x g=x.left*StandardLinearRegularActionR8.productAction F (Fin n) p x.right g*x.left⁻¹ := rfl

theorem action_regular (g : GeneralLinearGroup (Fin n) F) :
    regularGAction F n p (regular F n p g)=MulAut.conj g :=
  RegularMatrixExtensionActionR8.regularGAction_regular _ g

theorem projective_mk (x : Extension F n p) (g : GeneralLinearGroup (Fin n) F) :
    projectiveAction F n p x (ProjGenLinGroup.mk g)=ProjGenLinGroup.mk (regularGAction F n p x g) :=
  ProjectiveMatrixFrobeniusR7.automorphismHom_mk (Fin n) F _ g

theorem preferred_action (b : Bool) (k : ℕ) :
    StandardLinearRegularActionR8.productAction F (Fin n) p
      (StandardLinearRegularWordR8.preferred F p (if b then 1 else 0) k)=
        StandardUnitaryMatrixActionsR7.matrixAction F (SourceOptionalWordActionR8.linearPrimeRing F p k) b := by
  cases b <;>
    simp only [Bool.false_eq_true,if_false,if_true,StandardLinearRegularWordR8.preferred,
      StandardLinearRegularActionR8.productAction,pow_zero,pow_one,
      StandardLinearRegularActionR8.graphHom,show Multiplicative.ofAdd (1:ZMod 2)≠1 by decide,
      ite_false,ite_true,one_mul] <;> rfl

theorem word_matrix (g x : GeneralLinearGroup (Fin n) F) (b : Bool) (k : ℕ) :
    regularGAction F n p (StandardLinearRegularWordR8.word F n p g (if b then 1 else 0) k) x=
      g*StandardUnitaryMatrixActionsR7.matrixAction F (SourceOptionalWordActionR8.linearPrimeRing F p k) b x*g⁻¹ := by
  rw [action_element]
  change g*StandardLinearRegularActionR8.productAction F (Fin n) p
    (StandardLinearRegularWordR8.preferred F p (if b then 1 else 0) k) x*g⁻¹=_
  rw [preferred_action]
end Feit.StandardLinearRegularMatrixR8
