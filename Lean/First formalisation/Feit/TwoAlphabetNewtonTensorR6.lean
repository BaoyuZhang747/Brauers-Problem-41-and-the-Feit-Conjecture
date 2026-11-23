import Feit.FiniteNewtonAdamsUniversalR6
import Mathlib.Algebra.BigOperators.Finprod

/-! A bounded two-alphabet Newton numerator, before any one-letter
specialization.  Its literal finite monomial expansion separates into the
chosen and remaining power products, retaining arbitrary scalar weights.
All identities are polynomial identities; no theta or partial-omega
comparison is postulated. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.TwoAlphabetNewtonTensorR6
open MvPolynomial FiniteNewtonDeterminantR3

variable (R : Type*) [CommRing R] [Algebra ℚ R]

def formalAtom (D r : ℕ) (c : R) : MvPolynomial (Bool × Fin D) R :=
  if hr : 0 < r ∧ r ≤ D then
    c • X (true, ⟨r-1, by omega⟩) + X (false, ⟨r-1, by omega⟩)
  else 0

theorem formalAtom_weighted (D r : ℕ) (c : R) :
    (formalAtom R D r c).IsWeightedHomogeneous (fun i => i.2.val+1) r := by
  unfold formalAtom
  split_ifs with hr
  · have hx (b : Bool) : (X (b, ⟨r-1, by omega⟩) : MvPolynomial (Bool × Fin D) R).IsWeightedHomogeneous
        (fun i => i.2.val+1) r := by
      simpa only [Nat.sub_add_cancel (Nat.succ_le_iff.mpr hr.1)] using
        isWeightedHomogeneous_X (R := R) (fun i : Bool × Fin D => i.2.val+1)
          (b, ⟨r-1, by omega⟩)
    rw [smul_eq_C_mul]
    exact ((hx true).C_mul c).add (hx false)
  · exact isWeightedHomogeneous_zero R _ _

def formalDiagram (D w : ℕ) (c : R) (mu : YoungDiagram) :
    MvPolynomial (Bool × Fin D) R :=
  diagramExpression (fun j => formalAtom R D (w*j) (c^j)) mu

theorem formalDiagram_weighted (D w : ℕ) (c : R) (mu : YoungDiagram) :
    (formalDiagram R D w c mu).IsWeightedHomogeneous
      (fun i => i.2.val+1) (w*mu.card) :=
  FiniteNewtonWeightedCoefficientsR3.diagramExpression_weighted _ w _
    (fun j => formalAtom_weighted R D (w*j) (c^j)) mu

def formalProduct {O : Type*} [Fintype O] (D : ℕ)
    (w : O → ℕ) (c : O → R) (mu : O → YoungDiagram) :
    MvPolynomial (Bool × Fin D) R :=
  ∏ o, formalDiagram R D (w o) (c o) (mu o)

theorem formalProduct_weighted {O : Type*} [Fintype O] (D : ℕ)
    (w : O → ℕ) (c : O → R) (mu : O → YoungDiagram) :
    (formalProduct R D w c mu).IsWeightedHomogeneous
      (fun i => i.2.val+1) (∑ o, w o*(mu o).card) :=
  IsWeightedHomogeneous.prod _ _ _ (fun o _ => formalDiagram_weighted R D (w o) (c o) (mu o))

def localDegree (D : ℕ) (m : (Bool × Fin D) →₀ ℕ) (b : Bool) : ℕ :=
  ∑ i : Fin D, m (b,i) * (i.val+1)

theorem sum_localDegree (D : ℕ) (m : (Bool × Fin D) →₀ ℕ) :
    (∑ b, localDegree D m b) = Finsupp.weight (fun i => i.2.val+1) m := by
  rw [Finsupp.weight_eq_sum, Fintype.sum_prod_type]
  rfl

omit [Algebra ℚ R] in
theorem support_total_degree {D N : ℕ} (P : MvPolynomial (Bool × Fin D) R)
    (hP : P.IsWeightedHomogeneous (fun i => i.2.val+1) N)
    (m : (Bool × Fin D) →₀ ℕ) (hm : m ∈ P.support) :
    (∑ b, localDegree D m b) = N := by
  rw [sum_localDegree]
  by_contra he
  exact (mem_support_iff.mp hm) (hP.coeff_eq_zero m he)

variable {A : Type*} (n D : ℕ) (j : Bool → A) (ε : Bool → Fin D → R)

def substitution : MvPolynomial (Bool × Fin D) R →ₐ[R] MvPolynomial (A × Fin n) R :=
  aeval (fun i => rename (fun k => (j i.1,k)) (ε i.1 i.2 • psum (Fin n) R (i.2.val+1)))

def localMonomial (m : (Bool × Fin D) →₀ ℕ) (b : Bool) : MvPolynomial (Fin n) R :=
  ∏ i : Fin D, (ε b i • psum (Fin n) R (i.val+1))^(m (b,i))

omit [Algebra ℚ R] in
theorem substitution_expansion (P : MvPolynomial (Bool × Fin D) R) :
    substitution R n D j ε P =
      ∑ m ∈ P.support, (coeff m P) •
        ∏ b : Bool, rename (fun k => (j b,k)) (localMonomial R n D ε m b) := by
  change eval₂ C (fun i => rename (fun k => (j i.1,k))
    (ε i.1 i.2 • psum (Fin n) R (i.2.val+1))) P = _
  rw [eval₂_eq']
  apply Finset.sum_congr rfl
  intro m _
  rw [smul_eq_C_mul, Fintype.prod_prod_type]
  apply congrArg (fun z => C (coeff m P) * z)
  apply Finset.prod_congr rfl
  intro b _
  simp only [localMonomial, map_prod, map_pow]

omit [Algebra ℚ R] in
theorem substitution_formalAtom (r : ℕ) (hr : 0 < r) (hrD : r ≤ D) (c : R) :
    substitution R n D j ε (formalAtom R D r c) =
      c • rename (fun k => (j true,k))
        (ε true ⟨r-1, by omega⟩ • psum (Fin n) R r) +
      rename (fun k => (j false,k))
        (ε false ⟨r-1, by omega⟩ • psum (Fin n) R r) := by
  simp only [formalAtom, dif_pos (And.intro hr hrD), map_add, map_smul,
    substitution, aeval_X, Nat.sub_add_cancel (Nat.succ_le_iff.mpr hr)]

theorem substitution_formalDiagram (w : ℕ) (hw : 0 < w) (c : R)
    (mu : YoungDiagram) (hD : w*mu.card ≤ D) :
    substitution R n D j ε (formalDiagram R D w c mu) =
      diagramExpression (fun r =>
        if hr : 0 < w*r ∧ w*r ≤ D then
          c^r • rename (fun k => (j true,k))
            (ε true ⟨w*r-1, by omega⟩ • psum (Fin n) R (w*r)) +
          rename (fun k => (j false,k))
            (ε false ⟨w*r-1, by omega⟩ • psum (Fin n) R (w*r))
        else 0) mu := by
  change (substitution R n D j ε).restrictScalars ℚ
    (diagramExpression (fun r => formalAtom R D (w*r) (c^r)) mu) = _
  rw [map_diagramExpression]
  apply FiniteGreenNumeratorBoundsR3.diagramExpression_congr
  intro r hr hrmu
  have hpos : 0 < w*r := Nat.mul_pos hw (by omega)
  have hle : w*r ≤ D := (Nat.mul_le_mul_left w hrmu).trans hD
  rw [dif_pos ⟨hpos,hle⟩]
  exact substitution_formalAtom R n D j ε (w*r) hpos hle (c^r)

end Feit.TwoAlphabetNewtonTensorR6
