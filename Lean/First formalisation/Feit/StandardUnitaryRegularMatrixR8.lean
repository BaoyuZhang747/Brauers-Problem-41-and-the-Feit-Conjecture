import Feit.RegularMatrixExtensionActionR8
import Feit.StandardUnitaryRegularWordR8
import Feit.StandardLinearRegularActionR8
import Feit.UnitaryPrimeWordEmbeddingR7

/-! The genuine regular unitary extension acts on original GU and actual
ambient K-matrices/PGL. The preferred graph coordinate is identified on
GU itself using its identity Hermitian form, with the same q=p^f. -/
noncomputable section
open scoped Classical
namespace Feit.StandardUnitaryRegularMatrixR8
open Matrix CenteredStandardUnitaryGroupR3 StandardUnitaryRegularExtensionR8
open QuadraticFiniteFieldTraceOneR2
variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K=2) (n p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]

def regularGAction : Extension F K hquad n p→*MulAut (standardGU F K hquad n) :=
  RegularMatrixExtensionActionR8.regularGAction (StandardUnitaryRegularActionR8.regularAction F K hquad n p)

theorem coefficient_square (tau : K≃ₐ[ZMod p]K) (g : standardGU F K hquad n) :
    (StandardUnitaryRegularActionR8.regularAction F K hquad n p tau g).val=
      StandardLinearRegularActionR8.coefficientsHom K (Fin n) p tau g.val := rfl

def matrixAction : Extension F K hquad n p→*MulAut (GeneralLinearGroup (Fin n) K) :=
  RegularMatrixExtensionActionR8.matrixAction (Fin n) K (standardGU F K hquad n).subtype
    (StandardUnitaryRegularActionR8.regularAction F K hquad n p)
    (StandardLinearRegularActionR8.coefficientsHom K (Fin n) p)
    (coefficient_square F K hquad n p)

def projectiveAction : Extension F K hquad n p→*MulAut (ProjGenLinGroup (Fin n) K) :=
  (ProjectiveMatrixFrobeniusR7.automorphismHom (Fin n) K).comp (matrixAction F K hquad n p)

theorem action_element (x : Extension F K hquad n p) (g : standardGU F K hquad n) :
    regularGAction F K hquad n p x g=x.left*StandardUnitaryRegularActionR8.regularAction F K hquad n p x.right g*x.left⁻¹ := rfl

theorem action_regular (g : standardGU F K hquad n) :
    regularGAction F K hquad n p (regular F K hquad n p g)=MulAut.conj g :=
  RegularMatrixExtensionActionR8.regularGAction_regular _ g

theorem inclusion_square (x : Extension F K hquad n p) (g : standardGU F K hquad n) :
    matrixAction F K hquad n p x g.val=(regularGAction F K hquad n p x g).val :=
  RegularMatrixExtensionActionR8.inclusion_square (Fin n) K _ _ _ _ x g

theorem projective_mk (x : Extension F K hquad n p) (g : standardGU F K hquad n) :
    projectiveAction F K hquad n p x (ProjGenLinGroup.mk g.val)=
      ProjGenLinGroup.mk (regularGAction F K hquad n p x g).val := by
  change ProjectiveMatrixFrobeniusR7.automorphismHom (Fin n) K (matrixAction F K hquad n p x) (ProjGenLinGroup.mk g.val)=_
  rw [ProjectiveMatrixFrobeniusR7.automorphismHom_mk,inclusion_square]

theorem preferred_action (f : ℕ) (hq : Nat.card F=p^f) (b : Bool) (k : ℕ) :
    StandardUnitaryRegularActionR8.regularAction F K hquad n p
      (StandardUnitaryRegularWordR8.preferred F K hquad p f (if b then 1 else 0) k)=
        StandardUnitaryMatrixActionsR7.groupAction F n K hquad
          (UnitaryPrimeWordEmbeddingR7.primeRing F K hquad p k) b := by
  letI : Finite K := finite_extension F K hquad
  have hsigma : ((FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) K)^f).toRingEquiv=(sigma F K hquad).toRingEquiv := by
    apply RingEquiv.ext
    intro x
    change ((FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) K)^f) x=sigma F K hquad x
    rw [AlgEquiv.coe_pow,FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate,ZMod.card,sigma_apply,hq]
  cases b
  · simp only [Bool.false_eq_true,if_false,StandardUnitaryRegularWordR8.preferred,pow_zero,one_mul]
    rfl
  · simp only [if_true,StandardUnitaryRegularWordR8.preferred,pow_one,map_mul]
    change StandardGeneralUnitaryAutomorphismsR3.coefficientAutomorphism F K hquad n
      ((FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) K)^f).toRingEquiv*
        StandardGeneralUnitaryAutomorphismsR3.coefficientAutomorphism F K hquad n
          ((FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) K)^k).toRingEquiv=_
    rw [hsigma]
    rfl

theorem word_matrix (f : ℕ) (hq : Nat.card F=p^f)
    (g x : standardGU F K hquad n) (b : Bool) (k : ℕ) :
    regularGAction F K hquad n p
      (StandardUnitaryRegularWordR8.word F K hquad n p g f (if b then 1 else 0) k) x=
        g*StandardUnitaryMatrixActionsR7.groupAction F n K hquad
          (UnitaryPrimeWordEmbeddingR7.primeRing F K hquad p k) b x*g⁻¹ := by
  rw [action_element]
  change g*StandardUnitaryRegularActionR8.regularAction F K hquad n p
    (StandardUnitaryRegularWordR8.preferred F K hquad p f (if b then 1 else 0) k) x*g⁻¹=_
  rw [preferred_action F K hquad n p f hq]
end Feit.StandardUnitaryRegularMatrixR8
