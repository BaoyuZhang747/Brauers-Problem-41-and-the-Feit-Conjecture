import Feit.TypeAFrameWrapResidualR9
import Feit.WeightCentralizerFrobeniusPowerR6
import Feit.StandardUnitaryMatrixActionsR7

/-! The graph part of the actual signed prime-word defect is retained
literally. Its power and permutation identities give the exact last-frame
residual; no pure-inner specialization or inverse Frobenius is used. -/
noncomputable section
namespace Feit.TypeAPrimeGraphWrapR9
open Matrix MatrixPermutationConjugationR3 StandardUnitaryMatrixActionsR7
open MatrixPrimeFrobeniusR6 WeightCentralizerFrobeniusPowerR6
open CorrectedAutomorphismNormR6
variable (I L : Type*) [Fintype I] [DecidableEq I] [Field L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]

theorem action_product (k : ℕ) (b : Bool) :
    matrixAction L (I:=I) (iterateFrobeniusEquiv L p k) b =
      optionalGraph I L b * coefficientFrobenius I L p k := by
  cases b
  · simp only [matrixAction,optionalGraph,Bool.false_eq_true,if_false,one_mul]
    rfl
  · rfl

theorem action_power (k N : ℕ) (b : Bool) :
    (matrixAction L (I:=I) (iterateFrobeniusEquiv L p k) b)^N =
      (optionalGraph I L b)^N * coefficientFrobenius I L p (k*N) := by
  have hc : Commute (optionalGraph I L b) (coefficientFrobenius I L p k) := by
    cases b
    · exact Commute.one_left _
    · exact graph_commute I L p k
  rw [action_product,hc.mul_pow,coefficient_power]

def graphCorrection (N : ℕ) (b epsilon : Bool) : MulAut (GeneralLinearGroup I L) :=
  (optionalGraph I L b)^N * (optionalGraph I L epsilon)⁻¹

theorem action_power_graph (k N : ℕ) (b epsilon : Bool) :
    (matrixAction L (I:=I) (iterateFrobeniusEquiv L p k) b)^N =
      graphCorrection I L N b epsilon *
        matrixAction L (iterateFrobeniusEquiv L p (k*N)) epsilon := by
  rw [action_power,graphCorrection,action_product]
  group

theorem graphCorrection_permutation (N : ℕ) (b epsilon : Bool) (v : Equiv.Perm I) :
    graphCorrection I L N b epsilon (permutationUnit L v)=permutationUnit L v := by
  have hg (a : Bool) : optionalGraph I L a (permutationUnit L v)=permutationUnit L v := by
    cases a
    · rfl
    · exact PermutationMatrixAutomorphismsR7.inverseTranspose_permutation L v
  have hi : ((optionalGraph I L epsilon)⁻¹) (permutationUnit L v)=permutationUnit L v := by
    change (optionalGraph I L epsilon).symm (permutationUnit L v)=_
    apply (optionalGraph I L epsilon).injective
    rw [MulEquiv.apply_symm_apply,hg]
  have hpow (n : ℕ) : ((optionalGraph I L b)^n) (permutationUnit L v)=permutationUnit L v := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ']
      change optionalGraph I L b (((optionalGraph I L b)^n) (permutationUnit L v))=_
      rw [ih,hg]
  change ((optionalGraph I L b)^N) (((optionalGraph I L epsilon)⁻¹) (permutationUnit L v))=_
  rw [hi,hpow]

/-- Exact prime-word wrap, with its ordered norm and both GL/GU graph signs. -/
theorem wrap_residual (k n : ℕ) (b epsilon : Bool) (Y : GeneralLinearGroup I L)
    (v E : Equiv.Perm I) (C : ℕ → GeneralLinearGroup I L)
    (hstep : ∀j, Y * matrixAction L (iterateFrobeniusEquiv L p k) b (C j)=
      C (j+1) * permutationUnit L v)
    (hF : matrixAction L (iterateFrobeniusEquiv L p (k*(n+1))) epsilon (C 0)=
      C 0 * permutationUnit L E) :
    (C 0)⁻¹ * (graphCorrection I L (n+1) b epsilon).symm
      ((orderedNorm (matrixAction L (iterateFrobeniusEquiv L p k) b) Y (n+1))⁻¹ * Y) *
      (graphCorrection I L (n+1) b epsilon).symm
        (matrixAction L (iterateFrobeniusEquiv L p k) b (C n)) =
      permutationUnit L (E * (v^n)⁻¹) :=
  TypeAFrameWrapResidualR9.wrap_residual I L
    (matrixAction L (iterateFrobeniusEquiv L p k) b) Y v C
    (matrixAction_permutation L _ b v) hstep
    (graphCorrection I L (n+1) b epsilon)
    (matrixAction L (iterateFrobeniusEquiv L p (k*(n+1))) epsilon)
    (orderedNorm (matrixAction L (iterateFrobeniusEquiv L p k) b) Y (n+1)) E n
    (graphCorrection_permutation I L (n+1) b epsilon v) rfl
    (action_power_graph I L p k (n+1) b epsilon) hF

end Feit.TypeAPrimeGraphWrapR9
