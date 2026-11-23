import Feit.TwoAlphabetNewtonTensorR6
import Feit.StaircasePositiveAdamsProductR6

/-! Literal polynomial bridge after omega has acted on the chosen factor.
Chosen formal powers map to a positive letter, remaining formal powers keep
their signed Newton atoms. Finite support expansion gives the exact chosen
degree filter; staircase branching then gives the positive allocation sum.
This module assumes no character/functional comparison. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Feit.TwoAlphabetChosenExtractionR6
open MvPolynomial TwoAlphabetNewtonTensorR6 FiniteNewtonDeterminantR3
open FiniteSchurAdamsOneBoxR6 StaircaseYoungDiagramsR2

variable (R : Type*) [CommRing R] [Algebra ℚ R] (n D : ℕ)

def signs (_b : Bool) (i : Fin D) : R := (-1 : R)^i.val

def postOmegaLetter : MvPolynomial (Bool × Fin D) R →ₐ[R]
    Polynomial (MvPolynomial (Fin n) R) :=
  aeval (fun i => if i.1 then Polynomial.X^(i.2.val+1)
    else Polynomial.C ((-1 : R)^i.2.val • psum (Fin n) R (i.2.val+1)))

theorem postOmegaLetter_expansion (P : MvPolynomial (Bool × Fin D) R) :
    postOmegaLetter R n D P =
      ∑ m ∈ P.support, Polynomial.C
        (P.coeff m • localMonomial R n D (signs R D) m false) *
          Polynomial.X^(localDegree D m true) := by
  change eval₂ (Polynomial.C.comp MvPolynomial.C)
    (fun i => if i.1 then Polynomial.X^(i.2.val+1)
      else Polynomial.C ((-1 : R)^i.2.val • psum (Fin n) R (i.2.val+1))) P = _
  rw [eval₂_eq']
  apply Finset.sum_congr rfl
  intro m _
  rw [Fintype.prod_prod_type]
  have hp : (∏ i : Fin D, (Polynomial.X^(i.val+1))^(m (true,i))) =
      (Polynomial.X : Polynomial (MvPolynomial (Fin n) R))^(localDegree D m true) := by
    simp only [← pow_mul, Nat.mul_comm, Finset.prod_pow_eq_pow_sum, localDegree]
  have hm : (∏ i : Fin D,
      (Polynomial.C ((-1 : R)^i.val • psum (Fin n) R (i.val+1)))^(m (false,i))) =
      Polynomial.C (localMonomial R n D (signs R D) m false) := by
    simp only [localMonomial, signs, map_prod, map_pow]
  simp only [Bool.false_eq_true, if_false, if_true, Fintype.prod_bool, RingHom.comp_apply]
  rw [hp, hm]
  simp only [smul_eq_C_mul, map_mul]
  ring

theorem postOmegaLetter_coeff (P : MvPolynomial (Bool × Fin D) R) (k : ℕ) :
    (postOmegaLetter R n D P).coeff k =
      ∑ m ∈ P.support, if localDegree D m true=k then
        P.coeff m • localMonomial R n D (signs R D) m false else 0 := by
  rw [postOmegaLetter_expansion, Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro m _
  rw [Polynomial.coeff_C_mul_X_pow]
  by_cases he : localDegree D m true=k
  · simp [he]
  · simp [he, Ne.symm he]

omit [Algebra ℚ R] in
theorem postOmegaLetter_formalAtom (r : ℕ) (hr : 0<r) (hrD : r≤D) (c : R) :
    postOmegaLetter R n D (formalAtom R D r c) =
      Polynomial.C ((-1 : R)^(r-1) • psum (Fin n) R r) +
        Polynomial.C (MvPolynomial.C c) * Polynomial.X^r := by
  simp [formalAtom, hr, hrD, postOmegaLetter, Algebra.smul_def, add_comm,
    show 1+(r-1)=r by omega]

theorem postOmegaLetter_formalDiagram (w : ℕ) (hw : 0<w) (c : R)
    (mu : YoungDiagram) (hD : w*mu.card≤D) :
    postOmegaLetter R n D (formalDiagram R D w c mu) =
      diagramExpression
        (adamsLetter (fun j => (-1 : R)^(w*j-1) • psum (Fin n) R (w*j)) w
          (fun j => (MvPolynomial.C c)^j)) mu := by
  change (postOmegaLetter R n D).restrictScalars ℚ
    (diagramExpression (fun j => formalAtom R D (w*j) (c^j)) mu) = _
  rw [map_diagramExpression]
  apply FiniteGreenNumeratorBoundsR3.diagramExpression_congr
  intro j hj hjmu
  change postOmegaLetter R n D (formalAtom R D (w*j) (c^j)) = _
  rw [postOmegaLetter_formalAtom R n D (w*j) (Nat.mul_pos hw (by omega))
    ((Nat.mul_le_mul_left w hjmu).trans hD)]
  simp only [adamsLetter, map_pow]

variable {O : Type*} [Fintype O] (w : O → ℕ) (hw : ∀ o,0<w o)
  (c : O → R) (mu : O → YoungDiagram) (hD : ∀o,w o*(mu o).card≤D)

include hw hD in
theorem postOmegaLetter_formalProduct :
    postOmegaLetter R n D (formalProduct R D w c mu) =
      ∏ o, diagramExpression
        (adamsLetter (fun j => (-1 : R)^(w o*j-1) • psum (Fin n) R (w o*j)) (w o)
          (fun j => (MvPolynomial.C (c o))^j)) (mu o) := by
  rw [formalProduct, map_prod]
  apply Finset.prod_congr rfl
  intro o _
  exact postOmegaLetter_formalDiagram R n D (w o) (hw o) (c o) (mu o) (hD o)

omit mu hD in
include hw in
theorem staircase_coefficient_allocation (a k : ℕ)
    (hD : ∀o,w o*(staircase a).card≤D) :
    (postOmegaLetter R n D (formalProduct R D w c (fun _ => staircase a))).coeff k =
      ∑ s ∈ (Finset.univ.filter fun s : O → Finset (Fin a) =>
          StaircaseAdamsProductR6.allocationDegree w s=k),
        StaircasePositiveAdamsProductR6.positiveAllocationWeight
          (fun o j => (-1 : R)^(w o*j-1) • psum (Fin n) R (w o*j))
          (fun o => MvPolynomial.C (c o)) s := by
  rw [postOmegaLetter_formalProduct R n D w hw c (fun _ => staircase a) hD]
  exact StaircasePositiveAdamsProductR6.full_product_coeff w _ _ a k

end Feit.TwoAlphabetChosenExtractionR6
