import Feit.CoxeterHeckePresentationR2
import Feit.StandardMatrixProductCornerR2

/-! The full rational split model of the prescribed equal-parameter B2
Hecke algebra. In the original F4 application Q=(2^f)^3 with f>0.
The ordinary W(B2) degrees (four of degree one and one of degree two),
Tits specialization, and rational splitting are the cited background.
Writing the split algebra as this matrix product is the separate standard
Wedderburn consequence. No exceptional automorphism, label permutation,
normalized implementer, or group-character extension is supplied here. -/
noncomputable section
set_option Elab.async false
namespace Feit.B2RationalSplitModelInputR30
open StandardMatrixProductCornerR2

abbrev Label := (Bool × Bool) ⊕ Unit

def size : Label → ℕ
  | .inl _ => 1
  | .inr _ => 2

abbrev Hecke (Q : ℚ) :=
  CoxeterHeckePresentationR2.Algebra ℚ (CoxeterMatrix.B 2) (fun _ => Q)

abbrev Model := MatrixProduct (K := ℚ) (fun l : Label => Fin (size l))

def scalarValue (Q : ℚ) (a : Bool) : ℚ := if a then Q else -1

/-- A full split model on the SAME two literal generators. The four
one-dimensional factors have the four ordered quadratic-root evaluations;
the remaining factor is one full two-by-two matrix algebra. This predicate
is not inhabited here; its original positive-parameter scope is separate. -/
def Input (Q : ℚ) : Prop :=
  ∃ e : Hecke Q ≃ₐ[ℚ] Model, ∀ a b : Bool,
    (e (CoxeterHeckePresentationR2.generator ℚ (CoxeterMatrix.B 2)
      (fun _ => Q) (0 : Fin 2)) (.inl (a, b))) (0 : Fin 1) (0 : Fin 1) = scalarValue Q a ∧
    (e (CoxeterHeckePresentationR2.generator ℚ (CoxeterMatrix.B 2)
      (fun _ => Q) (1 : Fin 2)) (.inl (a, b))) (0 : Fin 1) (0 : Fin 1) = scalarValue Q b

#check Label
#check size
#check Hecke
#check Model
#check scalarValue
#check Input

end Feit.B2RationalSplitModelInputR30
