import Feit.TypeAPrimeGraphWrapR9
import Feit.TypeAMonomialTorusBaseChangeR9
import Feit.WeightCentralizerActionPowersR7

/-! WORK ONLY: the actual graph correction changes only the graph bit of
 the wrap arrow. The same positive coefficient power extends to every
 coefficient algebra. Original selected-frame, full-F and KH identifications
 remain separate. No inverse coefficient Frobenius is used on test algebras. -/
noncomputable section
namespace Feit.TypeAPrimeGraphWrapChartsR9
open Matrix MatrixPermutationConjugationR3 StandardUnitaryMatrixActionsR7
open WeightCentralizerFrobeniusPowerR6 WeightCentralizerActionPowersR7
open CorrectedAutomorphismNormR6 ClassicalConcreteTorusBaseChangeR8
open TypeAMonomialTorusChartsR9 TypeAPrimeGraphWrapR9

/-- Graph bit of the actual power defect Gamma. -/
def defectGraph (N : ℕ) (b epsilon : Bool) : Bool :=
  Bool.xor (powerGraph b N) epsilon

/-- Graph bit of Gamma inverse followed by the original local word. -/
def wrapGraph (N : ℕ) (b epsilon : Bool) : Bool :=
  Bool.xor (defectGraph N b epsilon) b

variable (I L : Type) [Fintype I] [DecidableEq I] [Field L]

theorem optionalGraph_inv (b : Bool) : (optionalGraph I L b)⁻¹=optionalGraph I L b := by
  cases b <;> apply MulEquiv.ext <;> intro g <;> rfl

theorem optionalGraph_mul (a b : Bool) :
    optionalGraph I L a*optionalGraph I L b=optionalGraph I L (Bool.xor a b) := by
  cases a <;> cases b <;> apply MulEquiv.ext <;> intro g <;> apply Units.ext <;> rfl

theorem graphCorrection_eq (N : ℕ) (b epsilon : Bool) :
    graphCorrection I L N b epsilon=optionalGraph I L (defectGraph N b epsilon) := by
  rw [graphCorrection,optionalGraph_power,optionalGraph_inv,optionalGraph_mul]
  rfl

variable [IsAlgClosed L] (p : ℕ) [Fact p.Prime] [CharP L p]

theorem wrap_action (k N : ℕ) (b epsilon : Bool) :
    (graphCorrection I L N b epsilon).symm *
        matrixAction L (iterateFrobeniusEquiv L p k) b =
      matrixAction L (iterateFrobeniusEquiv L p k) (wrapGraph N b epsilon) := by
  rw [TypeAPrimeGraphWrapR9.action_product I L p k b,
    TypeAPrimeGraphWrapR9.action_product I L p k (wrapGraph N b epsilon)]
  change (graphCorrection I L N b epsilon)⁻¹ *
      (optionalGraph I L b*MatrixPrimeFrobeniusR6.coefficientFrobenius I L p k)=_
  rw [graphCorrection_eq,optionalGraph_inv,←mul_assoc,optionalGraph_mul]
  rfl

def wrapInner (k N : ℕ) (b epsilon : Bool) (Y : GeneralLinearGroup I L) :
    GeneralLinearGroup I L :=
  (graphCorrection I L N b epsilon).symm
    ((orderedNorm (matrixAction L (iterateFrobeniusEquiv L p k) b) Y N)⁻¹*Y)

variable (k n : ℕ) (b epsilon : Bool) (Y : GeneralLinearGroup I L)
  (v E : Equiv.Perm I) (C : ℕ → GeneralLinearGroup I L)
  (hstep : ∀j, Y*matrixAction L (iterateFrobeniusEquiv L p k) b (C j)=
    C (j+1)*permutationUnit L v)
  (hF : matrixAction L (iterateFrobeniusEquiv L p (k*(n+1))) epsilon (C 0)=
    C 0*permutationUnit L E)

include hstep hF in
theorem wrap_matrix_residual :
    (C 0)⁻¹*wrapInner I L p k (n+1) b epsilon Y*
        matrixAction L (iterateFrobeniusEquiv L p k) (wrapGraph (n+1) b epsilon) (C n)=
      permutationUnit L (E*(v^n)⁻¹) := by
  have ha := congrArg (fun z : MulAut (GeneralLinearGroup I L)=>z (C n))
    (wrap_action I L p k (n+1) b epsilon)
  have hr := TypeAPrimeGraphWrapR9.wrap_residual I L p k n b epsilon Y v E C hstep hF
  change (C 0)⁻¹*wrapInner I L p k (n+1) b epsilon Y*
    (graphCorrection I L (n+1) b epsilon).symm
      (matrixAction L (iterateFrobeniusEquiv L p k) b (C n))=_ at hr
  change (graphCorrection I L (n+1) b epsilon).symm
      (matrixAction L (iterateFrobeniusEquiv L p k) b (C n)) =
      matrixAction L (iterateFrobeniusEquiv L p k) (wrapGraph (n+1) b epsilon) (C n) at ha
  rw [ha] at hr
  exact hr

include hstep hF in
theorem wrap_chart (A : Type) [CommRing A] [Algebra L A] (t : I → Aˣ) :
    GeneralLinearGroup.map (algebraMap L A) (wrapInner I L p k (n+1) b epsilon Y)*
      TypeATorusForwardConjugationR8.matrixWord L I p k (wrapGraph (n+1) b epsilon) 1 A
        (GeneralLinearGroup.map (algebraMap L A) (C n)*diagonalUnit A I t*
          (GeneralLinearGroup.map (algebraMap L A) (C n))⁻¹)*
      (GeneralLinearGroup.map (algebraMap L A) (wrapInner I L p k (n+1) b epsilon Y))⁻¹ =
    GeneralLinearGroup.map (algebraMap L A) (C 0)*
      diagonalUnit A I (diagonalAction I A
        (SpecialLinearPolynomialActionsR8.scalarPower L p k A)
        (wrapGraph (n+1) b epsilon) (E*(v^n)⁻¹) t)*
      (GeneralLinearGroup.map (algebraMap L A) (C 0))⁻¹ := by
  have hd : diagonalUnit L I (fun _=>(1:Lˣ))=1 := by
    apply Units.ext
    exact Matrix.diagonal_one
  have hp : permutationUnit L (1:Equiv.Perm I)=1 :=
    map_one ((Matrix.permMatrixHom (R:=L) (n:=I)).toHomUnits)
  have hr : (C 0)⁻¹*wrapInner I L p k (n+1) b epsilon Y*
      MatrixSemilinearBaseChangeR8.frobenius I L
        (iterateFrobeniusEquiv L p k).toRingHom (wrapGraph (n+1) b epsilon) 1 (C n)=
      diagonalUnit L I (fun _=>(1:Lˣ))*permutationUnit L (E*(v^n)⁻¹) := by
    change (C 0)⁻¹*wrapInner I L p k (n+1) b epsilon Y*
      (permutationUnit L 1*MatrixSemilinearBaseChangeR8.word I L
        (iterateFrobeniusEquiv L p k).toRingHom (wrapGraph (n+1) b epsilon) (C n)*
        (permutationUnit L 1)⁻¹)=_
    simp only [hp,inv_one,one_mul,mul_one,hd,MatrixSemilinearBaseChangeR8.word_field]
    exact wrap_matrix_residual I L p k n b epsilon Y v E C hstep hF
  have hf (x : L) : SpecialLinearPolynomialActionsR8.scalarPower L p k A (algebraMap L A x)=
      algebraMap L A (iterateFrobeniusEquiv L p k x) :=
    (map_pow (algebraMap L A) x (p^k)).symm
  have h := TypeAMonomialTorusBaseChangeR9.base_chart I L
    (iterateFrobeniusEquiv L p k).toRingHom (wrapGraph (n+1) b epsilon) 1 (E*(v^n)⁻¹)
    (wrapInner I L p k (n+1) b epsilon Y) (C n) (C 0) (fun _=>(1:Lˣ)) hr A
    (SpecialLinearPolynomialActionsR8.scalarPower L p k A) hf t
  simpa only [TypeATorusForwardConjugationR8.matrixWord,mul_one] using h

end Feit.TypeAPrimeGraphWrapChartsR9
