import Feit.MultialphabetSymmetricCoordinatesR3

/-! Literal multiplication in the graded spaces of weighted, separately
symmetric finite polynomials. These maps retain the actual common alphabet;
no character-product comparison is supplied. -/

noncomputable section
namespace Feit.MultialphabetSymmetricMultiplicationR6
open MvPolynomial MultialphabetSymmetricCoordinatesR3

variable {O : Type*} [Fintype O] [DecidableEq O]
  (R : Type*) [CommSemiring R] (w : O → ℕ) (n : ℕ)

def one : space R w n 0 :=
  ⟨1, isWeightedHomogeneous_one R _, fun _ => map_one _⟩

@[simp] theorem one_val : (one R w n).val = 1 := rfl

def mul {a b : ℕ} (P : space R w n a) (Q : space R w n b) : space R w n (a+b) :=
  ⟨P.val * Q.val, P.property.1.mul Q.property.1, by
    intro e
    rw [map_mul,P.property.2 e,Q.property.2 e]⟩

@[simp] theorem mul_val {a b : ℕ} (P : space R w n a) (Q : space R w n b) :
    (mul R w n P Q).val = P.val * Q.val := rfl

theorem mul_smul {a b : ℕ} (c d : R) (P : space R w n a) (Q : space R w n b) :
    mul R w n (c • P) (d • Q) = (c*d) • mul R w n P Q := by
  apply Subtype.ext
  change (c • P.val) * (d • Q.val) = (c*d) • (P.val*Q.val)
  simp [smul_smul, mul_comm]

theorem mul_one_val {a : ℕ} (P : space R w n a) :
    (mul R w n P (one R w n)).val=P.val := by simp

theorem one_mul_val {a : ℕ} (P : space R w n a) :
    (mul R w n (one R w n) P).val=P.val := by simp

end Feit.MultialphabetSymmetricMultiplicationR6
