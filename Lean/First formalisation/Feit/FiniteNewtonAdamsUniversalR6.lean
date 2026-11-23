import Feit.FiniteNewtonWeightedCoefficientsR3
import Feit.FiniteGreenNumeratorBoundsR3
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

/-! Bounded universal rational Newton expressions for actual Adams powers.
The variables are the positive formal power sums p_1,...,p_D. A literal
diagram expression of orbit weight w has weighted degree w times its card.
Evaluation gives the original positive or signed Adams determinant, using
the proved bound on all positive Newton indices. No omega input is used. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.FiniteNewtonAdamsUniversalR6
open MvPolynomial FiniteNewtonDeterminantR3

def formalPower (D r : ℕ) : MvPolynomial (Fin D) ℚ :=
  if hr : 0 < r ∧ r ≤ D then X ⟨r-1, by omega⟩ else 0

theorem formalPower_weighted (D r : ℕ) :
    (formalPower D r).IsWeightedHomogeneous (fun i => i.val+1) r := by
  unfold formalPower
  split_ifs with hr
  · simpa only [Nat.sub_add_cancel (Nat.succ_le_iff.mpr hr.1)] using
      isWeightedHomogeneous_X (R := ℚ) (fun i : Fin D => i.val+1) ⟨r-1, by omega⟩
  · exact isWeightedHomogeneous_zero ℚ _ _

def formalDiagram (D w : ℕ) (mu : YoungDiagram) : MvPolynomial (Fin D) ℚ :=
  diagramExpression (fun j => formalPower D (w*j)) mu

theorem formalDiagram_weighted (D w : ℕ) (mu : YoungDiagram) :
    (formalDiagram D w mu).IsWeightedHomogeneous (fun i => i.val+1) (w*mu.card) :=
  FiniteNewtonWeightedCoefficientsR3.diagramExpression_weighted _ w _
    (fun j => formalPower_weighted D (w*j)) mu

def formalProduct {O : Type*} [Fintype O] (D : ℕ)
    (w : O → ℕ) (mu : O → YoungDiagram) : MvPolynomial (Fin D) ℚ :=
  ∏ o, formalDiagram D (w o) (mu o)

theorem formalProduct_weighted {O : Type*} [Fintype O] (D : ℕ)
    (w : O → ℕ) (mu : O → YoungDiagram) :
    (formalProduct D w mu).IsWeightedHomogeneous (fun i => i.val+1)
      (∑ o, w o*(mu o).card) :=
  IsWeightedHomogeneous.prod _ _ _ (fun o _ => formalDiagram_weighted D (w o) (mu o))

variable (R : Type*) [CommRing R] [Algebra ℚ R] (n D : ℕ)

def powerSubstitution : MvPolynomial (Fin D) ℚ →ₐ[ℚ] MvPolynomial (Fin n) R :=
  aeval (fun i => psum (Fin n) R (i.val+1))

def signedPowerSubstitution : MvPolynomial (Fin D) ℚ →ₐ[ℚ] MvPolynomial (Fin n) R :=
  aeval (fun i => (-1 : R)^i.val • psum (Fin n) R (i.val+1))

theorem powerSubstitution_formalPower (r : ℕ) (hr : 0 < r) (hrD : r ≤ D) :
    powerSubstitution R n D (formalPower D r) = psum (Fin n) R r := by
  simp only [formalPower, dif_pos (And.intro hr hrD), powerSubstitution, aeval_X,
    Nat.sub_add_cancel (Nat.succ_le_iff.mpr hr)]

theorem signedPowerSubstitution_formalPower (r : ℕ) (hr : 0 < r) (hrD : r ≤ D) :
    signedPowerSubstitution R n D (formalPower D r) =
      (-1 : R)^(r-1) • psum (Fin n) R r := by
  simp only [formalPower, dif_pos (And.intro hr hrD), signedPowerSubstitution, aeval_X,
    Nat.sub_add_cancel (Nat.succ_le_iff.mpr hr)]

theorem powerSubstitution_formalDiagram (w : ℕ) (hw : 0 < w)
    (mu : YoungDiagram) (hD : w*mu.card ≤ D) :
    powerSubstitution R n D (formalDiagram D w mu) =
      diagramExpression (fun j => psum (Fin n) R (w*j)) mu := by
  rw [formalDiagram, map_diagramExpression]
  apply FiniteGreenNumeratorBoundsR3.diagramExpression_congr
  intro j hj hjmu
  exact powerSubstitution_formalPower R n D (w*j)
    (Nat.mul_pos hw (by omega)) ((Nat.mul_le_mul_left w hjmu).trans hD)

theorem signedPowerSubstitution_formalDiagram (w : ℕ) (hw : 0 < w)
    (mu : YoungDiagram) (hD : w*mu.card ≤ D) :
    signedPowerSubstitution R n D (formalDiagram D w mu) =
      diagramExpression (fun j => (-1 : R)^(w*j-1) • psum (Fin n) R (w*j)) mu := by
  rw [formalDiagram, map_diagramExpression]
  apply FiniteGreenNumeratorBoundsR3.diagramExpression_congr
  intro j hj hjmu
  exact signedPowerSubstitution_formalPower R n D (w*j)
    (Nat.mul_pos hw (by omega)) ((Nat.mul_le_mul_left w hjmu).trans hD)

theorem powerSubstitution_formalProduct {O : Type*} [Fintype O]
    (w : O → ℕ) (hw : ∀ o, 0 < w o) (mu : O → YoungDiagram)
    (hD : ∑ o, w o*(mu o).card ≤ D) :
    powerSubstitution R n D (formalProduct D w mu) =
      ∏ o, diagramExpression (fun j => psum (Fin n) R (w o*j)) (mu o) := by
  rw [formalProduct, map_prod]
  apply Finset.prod_congr rfl
  intro o _
  exact powerSubstitution_formalDiagram R n D (w o) (hw o) (mu o)
    ((Finset.single_le_sum (fun o _ => Nat.zero_le (w o*(mu o).card))
      (Finset.mem_univ o)).trans hD)

theorem signedPowerSubstitution_formalProduct {O : Type*} [Fintype O]
    (w : O → ℕ) (hw : ∀ o, 0 < w o) (mu : O → YoungDiagram)
    (hD : ∑ o, w o*(mu o).card ≤ D) :
    signedPowerSubstitution R n D (formalProduct D w mu) =
      ∏ o, diagramExpression
        (fun j => (-1 : R)^(w o*j-1) • psum (Fin n) R (w o*j)) (mu o) := by
  rw [formalProduct, map_prod]
  apply Finset.prod_congr rfl
  intro o _
  exact signedPowerSubstitution_formalDiagram R n D (w o) (hw o) (mu o)
    ((Finset.single_le_sum (fun o _ => Nat.zero_le (w o*(mu o).card))
      (Finset.mem_univ o)).trans hD)

end Feit.FiniteNewtonAdamsUniversalR6
