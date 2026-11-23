import Feit.PermutationMatrixAutomorphismsR7
import Feit.StandardUnitaryFixedPointsR6
import Feit.StandardGeneralUnitaryAutomorphismsR3

/-! Literal standard coefficient and graph-coefficient actions, with their
SAME-embedding matrix squares and actual inverse-q Frobenius commutation.
No comparison or action recognition is assumed. -/
noncomputable section
open scoped Classical
namespace Feit.StandardUnitaryMatrixActionsR7
open Matrix MatrixGraphFrobeniusR3 MatrixPermutationConjugationR3
open PermutationMatrixAutomorphismsR7 FiniteFieldFixedMatricesR3
open StandardUnitaryFixedPointsR6 CenteredStandardUnitaryGroupR3

variable (L : Type*) [Field L] {I J : Type*}
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def matrixAction (sigma : L ≃+* L) (b : Bool) : MulAut (GeneralLinearGroup I L) :=
  if b then inverseTranspose*coefficients sigma else coefficients sigma

theorem matrixAction_permutation (sigma : L ≃+* L) (b : Bool) (p : Equiv.Perm I) :
    matrixAction L sigma b (permutationUnit L p)=permutationUnit L p := by
  cases b
  · exact coefficients_permutation L sigma p
  · change inverseTranspose (coefficients sigma (permutationUnit L p))=_
    rw [coefficients_permutation,inverseTranspose_permutation]

theorem matrixAction_reindex (e : I≃J) (sigma : L≃+*L) (b : Bool)
    (g : GeneralLinearGroup I L) :
    matrixAction L sigma b (Units.mapEquiv (Matrix.reindexRingEquiv L e).toMulEquiv g)=
      Units.mapEquiv (Matrix.reindexRingEquiv L e).toMulEquiv (matrixAction L sigma b g) := by
  cases b <;> apply Units.ext <;> rfl

variable (F : Type*) [Field F] [Finite F] [Algebra F L] [Algebra.IsAlgebraic F L]
  (n : ℕ)

theorem standardF_permutation (p : Equiv.Perm (Fin n)) :
    standardF F L n (permutationUnit L p)=permutationUnit L p := by
  rw [standardF_apply,coefficients_permutation,inverseTranspose_permutation]

theorem standardF_action_commute (sigma : L≃+*L) (b : Bool) :
    Function.Commute (standardF F L n) (matrixAction L sigma b) := by
  cases b
  · intro g
    simp only [standardF_apply]
    apply Units.ext
    ext i j
    change qFrobeniusEquiv F L (sigma (g.inv j i))=sigma (qFrobeniusEquiv F L (g.inv j i))
    rw [qFrobeniusEquiv_apply,qFrobeniusEquiv_apply,map_pow]
  · intro g
    simp only [standardF_apply]
    apply Units.ext
    ext i j
    change qFrobeniusEquiv F L (sigma (g.val i j))=sigma (qFrobeniusEquiv F L (g.val i j))
    rw [qFrobeniusEquiv_apply,qFrobeniusEquiv_apply,map_pow]

variable (K : Type*) [Field K] [Algebra F K]
  (hquad : Module.finrank F K=2) (e : K→ₐ[F]L)

def groupAction (tau : K≃+*K) (b : Bool) : MulAut (standardGU F K hquad n) :=
  if b then StandardGeneralUnitaryAutomorphismsR3.graph F K hquad n *
    StandardGeneralUnitaryAutomorphismsR3.coefficientAutomorphism F K hquad n tau
  else StandardGeneralUnitaryAutomorphismsR3.coefficientAutomorphism F K hquad n tau

omit [Algebra.IsAlgebraic F L] in
theorem embedding_action (sigma : L≃+*L) (tau : K≃+*K)
    (hs : ∀ x, sigma (e x)=e (tau x)) (b : Bool) (g : standardGU F K hquad n) :
    unitEmbedding e.toRingHom (groupAction F n K hquad tau b g).val=
      matrixAction L sigma b (unitEmbedding e.toRingHom g.val) := by
  cases b
  · apply Units.ext
    ext i j
    change e (tau (g.val.val i j))=sigma (e (g.val.val i j))
    exact (hs _).symm
  · change unitEmbedding e.toRingHom
      (StandardGeneralUnitaryAutomorphismsR3.graph F K hquad n
        (StandardGeneralUnitaryAutomorphismsR3.coefficientAutomorphism F K hquad n tau g)).val=_
    rw [StandardGeneralUnitaryAutomorphismsR3.graph_val]
    apply Units.ext
    ext i j
    change e (tau (g.val.inv j i))=sigma (e (g.val.inv j i))
    exact (hs _).symm

end Feit.StandardUnitaryMatrixActionsR7
