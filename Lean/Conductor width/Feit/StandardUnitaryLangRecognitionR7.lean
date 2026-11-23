import Feit.StandardUnitaryMatrixActionsR7
import Feit.LangCorrectedActionRecognitionR7

/-! Actual standard GU recognition of a permutation-corrected coefficient
or graph-coefficient action after the SAME Lang coordinate h. The inner
factor is a constructed original GU element, not a projective class.
Preservation of the corrected action does not assert that its two factors
separately normalize a chosen subgroup. -/
noncomputable section
open scoped Classical
namespace Feit.StandardUnitaryLangRecognitionR7
open Matrix MatrixGraphFrobeniusR3 MatrixPermutationConjugationR3
open PermutationMatrixAutomorphismsR7 StandardUnitaryMatrixActionsR7
open StandardUnitaryFixedPointsR6 FiniteFieldFixedMatricesR3
open CenteredStandardUnitaryGroupR3 LangCorrectedActionRecognitionR7

variable (F L : Type*) [Field F] [Finite F] [Field L] [Algebra F L]
  [Algebra.IsAlgebraic F L] (n : ℕ)
  {I : Type*} [Fintype I] [DecidableEq I] (eI : I≃Fin n)

def reindexedPermutation (p : Equiv.Perm I) : GeneralLinearGroup (Fin n) L :=
  Units.mapEquiv (Matrix.reindexRingEquiv L eI).toMulEquiv (permutationUnit L p)

theorem reindexedPermutation_action (sigma : L≃+*L) (b : Bool) (p : Equiv.Perm I) :
    matrixAction L sigma b (reindexedPermutation L n eI p)=reindexedPermutation L n eI p := by
  unfold reindexedPermutation
  rw [matrixAction_reindex,matrixAction_permutation]

theorem reindexedPermutation_fixed (p : Equiv.Perm I) :
    standardF F L n (reindexedPermutation L n eI p)=reindexedPermutation L n eI p := by
  rw [standardF_apply]
  exact reindexedPermutation_action L n eI (qFrobeniusEquiv F L) true p

theorem reindexedPermutation_commute (p q : Equiv.Perm I) (hpq : Commute p q) :
    Commute (reindexedPermutation L n eI p) (reindexedPermutation L n eI q) :=
  (permutation_commute L p q hpq).map
    (Units.mapEquiv (Matrix.reindexRingEquiv L eI).toMulEquiv).toMonoidHom

variable (p q : Equiv.Perm I) (hpq : Commute p q)
  (h : GeneralLinearGroup (Fin n) L)
  (hLang : h⁻¹*standardF F L n h=reindexedPermutation L n eI p)
  (sigma : L≃+*L) (b : Bool)

def fixedInner : fixedGU F L n :=
  fixedConjugator (standardF F L n) (matrixAction L sigma b)
    (reindexedPermutation L n eI p) (reindexedPermutation L n eI q) h hLang
    (standardF_action_commute L F n sigma b)
    (reindexedPermutation_action L n eI sigma b p)
    (reindexedPermutation_fixed F L n eI q)
    (reindexedPermutation_commute L n eI p q hpq)

variable (K : Type*) [Field K] [Algebra F K]
  (hquad : Module.finrank F K=2) (e : K→ₐ[F]L)

def innerElement : standardGU F K hquad n :=
  (StandardUnitaryFixedPointsR6.equiv F L n K hquad e).symm
    (fixedInner F L n eI p q hpq h hLang sigma b)

theorem innerElement_embedding :
    unitEmbedding e.toRingHom (innerElement F L n eI p q hpq h hLang sigma b K hquad e).val=
      h*reindexedPermutation L n eI q*(matrixAction L sigma b h)⁻¹ :=
  equiv_symm_embedding F L n K hquad e _

def recognizedAction (tau : K≃+*K) : MulAut (standardGU F K hquad n) :=
  MulAut.conj (innerElement F L n eI p q hpq h hLang sigma b K hquad e)*
    groupAction F n K hquad tau b

theorem recognizedAction_embedding (tau : K≃+*K)
    (hs : ∀ x, sigma (e x)=e (tau x)) (g : standardGU F K hquad n) :
    unitEmbedding e.toRingHom
      (recognizedAction F L n eI p q hpq h hLang sigma b K hquad e tau g).val=
      h*(reindexedPermutation L n eI q*
        matrixAction L sigma b (h⁻¹*unitEmbedding e.toRingHom g.val*h)*
        (reindexedPermutation L n eI q)⁻¹)*h⁻¹ := by
  change unitEmbedding e.toRingHom
    ((innerElement F L n eI p q hpq h hLang sigma b K hquad e).val*
      (groupAction F n K hquad tau b g).val*
      (innerElement F L n eI p q hpq h hLang sigma b K hquad e).val⁻¹)=_
  rw [map_mul,map_mul,map_inv,innerElement_embedding,
    embedding_action L F n K hquad e sigma tau hs b g]
  exact (transported_apply h (reindexedPermutation L n eI q) (matrixAction L sigma b)
    (unitEmbedding e.toRingHom g.val)).symm

end Feit.StandardUnitaryLangRecognitionR7
