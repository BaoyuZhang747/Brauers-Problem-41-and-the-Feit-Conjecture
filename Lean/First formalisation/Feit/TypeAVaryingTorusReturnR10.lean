import Feit.TypeAVaryingCyclicReturnR10

/-! Varying local torus permutations compose in their actual order. The
same return is proved for arbitrary full GL matrices and unit tuples;
the opposite word reverses the order and inverts each permutation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeAVaryingTorusReturnR10
open TypeAVaryingCyclicReturnR10 TypeAReferenceTorusReturnR9
open TypeAMatrixWordReturnR9 TypeAPrimeGraphWrapChartsR9
open WeightCentralizerActionPowersR7
variable {I : Type} (e : ℕ→Equiv.Perm I)

def permutationPrefix : ℕ→Equiv.Perm I
  | 0 => 1
  | n+1 => e n*permutationPrefix n

variable (T : Type*) [CommGroup T] (q : ℤ)

theorem forward_tuple (n : ℕ) (u : I→T) :
    forward (fun j=>tupleAction I T (e j) q) n u=
      tupleAction I T (permutationPrefix e n) (q^n) u := by
  induction n with
  | zero =>
    funext i
    change u i=u i^(q^0)
    simp
  | succ n ih =>
    change tupleAction I T (e n) q (forward (fun j=>tupleAction I T (e j) q) n u)=_
    rw [ih,tupleAction_comp]
    simp only [permutationPrefix,pow_succ']

theorem backward_tuple (n : ℕ) (u : I→T) :
    backward (fun j=>tupleAction I T (e j).symm q) n u=
      tupleAction I T (permutationPrefix e n).symm (q^n) u := by
  induction n generalizing u with
  | zero =>
    funext i
    change u i=u i^(q^0)
    simp
  | succ n ih =>
    change backward (fun j=>tupleAction I T (e j).symm q) n (tupleAction I T (e n).symm q u)=_
    rw [ih,tupleAction_comp]
    have hp : (permutationPrefix e n).symm*(e n).symm=(permutationPrefix e (n+1)).symm := by
      change (permutationPrefix e n)⁻¹*(e n)⁻¹=(e n*permutationPrefix e n)⁻¹
      group
    rw [hp,pow_succ]

theorem primal_tuple_return (p k n : ℕ) (b epsilon : Bool) (u : I→T) :
    tupleAction I T (e n) (SignedPrimeTorusDenominatorR8.signedPrimePower p k
      (wrapGraph (n+1) b epsilon))
      (forward (fun j=>tupleAction I T (e j)
        (SignedPrimeTorusDenominatorR8.signedPrimePower p k b)) n u)=
    tupleAction I T (permutationPrefix e (n+1))
      (SignedPrimeTorusDenominatorR8.signedPrimePower p (k*(n+1)) epsilon) u := by
  rw [forward_tuple,tupleAction_comp,signed_wrap]
  rfl

theorem dual_tuple_return (p k n : ℕ) (b epsilon : Bool) (u : I→T) :
    backward (fun j=>tupleAction I T (e j).symm
      (SignedPrimeTorusDenominatorR8.signedPrimePower p k b)) n
      (tupleAction I T (e n).symm (SignedPrimeTorusDenominatorR8.signedPrimePower p k
        (wrapGraph (n+1) b epsilon)) u)=
    tupleAction I T (permutationPrefix e (n+1)).symm
      (SignedPrimeTorusDenominatorR8.signedPrimePower p (k*(n+1)) epsilon) u := by
  rw [backward_tuple,tupleAction_comp]
  have hp : (permutationPrefix e n).symm*(e n).symm=(permutationPrefix e (n+1)).symm := by
    change (permutationPrefix e n)⁻¹*(e n)⁻¹=(e n*permutationPrefix e n)⁻¹
    group
  rw [hp,mul_comm ((SignedPrimeTorusDenominatorR8.signedPrimePower p k b)^n),
    signed_wrap]

open Matrix TypeATorusForwardConjugationR8
variable (L : Type) [Field L] [Fintype I] [DecidableEq I]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (A : Type) [CommRing A] [Algebra L A]

theorem forward_matrix (k n : ℕ) (b : Bool) (g : GeneralLinearGroup I A) :
    forward (fun j=>matrixWord L I p k b (e j) A) n g=
      matrixWord L I p (k*n) (powerGraph b n) (permutationPrefix e n) A g := by
  induction n with
  | zero =>
    have hz : powerGraph b 0=false := powerGraph_even b 0 ⟨0,rfl⟩
    change g=matrixWord L I p (k*0) (powerGraph b 0) 1 A g
    simpa only [Nat.mul_zero,hz] using (matrixWord_zero L I p A g).symm
  | succ n ih =>
    change matrixWord L I p k b (e n) A (forward (fun j=>matrixWord L I p k b (e j) A) n g)=_
    rw [ih,matrixWord_comp,graph_power_succ]
    congr 1
    simp only [permutationPrefix,Nat.mul_succ,Nat.add_comm]

theorem backward_matrix (k n : ℕ) (b : Bool) (g : GeneralLinearGroup I A) :
    backward (fun j=>matrixWord L I p k b (e j).symm A) n g=
      matrixWord L I p (k*n) (powerGraph b n) (permutationPrefix e n).symm A g := by
  induction n generalizing g with
  | zero =>
    have hz : powerGraph b 0=false := powerGraph_even b 0 ⟨0,rfl⟩
    change g=matrixWord L I p (k*0) (powerGraph b 0) 1 A g
    simpa only [Nat.mul_zero,hz] using (matrixWord_zero L I p A g).symm
  | succ n ih =>
    change backward (fun j=>matrixWord L I p k b (e j).symm A) n (matrixWord L I p k b (e n).symm A g)=_
    rw [ih,matrixWord_comp,Bool.xor_comm,graph_power_succ]
    have hp : (permutationPrefix e n).symm*(e n).symm=(permutationPrefix e (n+1)).symm := by
      change (permutationPrefix e n)⁻¹*(e n)⁻¹=(e n*permutationPrefix e n)⁻¹
      group
    rw [hp,Nat.mul_succ]

theorem primal_matrix_return (k n : ℕ) (b epsilon : Bool) (g : GeneralLinearGroup I A) :
    matrixWord L I p k (wrapGraph (n+1) b epsilon) (e n) A
      (forward (fun j=>matrixWord L I p k b (e j) A) n g)=
      matrixWord L I p (k*(n+1)) epsilon (permutationPrefix e (n+1)) A g := by
  rw [forward_matrix,matrixWord_comp,wrap_graph_total]
  congr 1
  simp only [permutationPrefix,Nat.mul_succ,Nat.add_comm]

theorem dual_matrix_return (k n : ℕ) (b epsilon : Bool) (g : GeneralLinearGroup I A) :
    backward (fun j=>matrixWord L I p k b (e j).symm A) n
      (matrixWord L I p k (wrapGraph (n+1) b epsilon) (e n).symm A g)=
      matrixWord L I p (k*(n+1)) epsilon (permutationPrefix e (n+1)).symm A g := by
  rw [backward_matrix,matrixWord_comp,Bool.xor_comm,wrap_graph_total]
  have hp : (permutationPrefix e n).symm*(e n).symm=(permutationPrefix e (n+1)).symm := by
    change (permutationPrefix e n)⁻¹*(e n)⁻¹=(e n*permutationPrefix e n)⁻¹
    group
  rw [hp,Nat.mul_succ]

end Feit.TypeAVaryingTorusReturnR10
