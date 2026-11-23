import Feit.FiniteNewtonElementaryR6
import Feit.FiniteNewtonSymmetricVectorsR6
import Feit.FiniteGreenNumeratorBoundsR3
import Feit.ImportedSymmetricFundamentalR6

/-! A genuine algebra map from finite symmetric polynomials to an arbitrary
rational commutative algebra, specified by its first n power sums. The map
is constructed from the elementary-symmetric algebra equivalence; its power
sum and bounded Newton determinant formulas follow from the proved Newton
recursion. No polynomial identity or coefficient comparison is assumed. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.FiniteSymmetricNewtonEvaluationR6
open MvPolynomial FiniteNewtonDeterminantR3

variable {A : Type*} [CommRing A] [Algebra ℚ A]

theorem powers_eq_of_complete_eq (P Q : ℕ → A) (n : ℕ)
    (h : ∀j, j ≤ n → complete P j = complete Q j) :
    ∀j, 0 < j → j ≤ n → P j = Q j := by
  intro j hj hjn
  induction j using Nat.strong_induction_on with
  | h j ih =>
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj)
    have he := congrArg (fun z : A => (r+1 : ℚ) • z) (h (r+1) hjn)
    rw [complete_succ,complete_succ] at he
    simp only [smul_smul] at he
    have hr : (r+1 : ℚ) ≠ 0 := by positivity
    simp only [Nat.cast_add,Nat.cast_one,mul_inv_cancel₀ hr,one_smul] at he
    rw [Fin.sum_univ_castSucc,Fin.sum_univ_castSucc] at he
    simp only [Fin.val_castSucc,Fin.val_last,Nat.sub_self,complete_zero,mul_one] at he
    have hs : (∑i : Fin r, P (i.val+1)*complete P (r-i.val)) =
        ∑i : Fin r, Q (i.val+1)*complete Q (r-i.val) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [ih (i.val+1) (by omega) (by omega) (by omega),h (r-i.val) (by omega)]
    rw [hs] at he
    exact add_left_cancel he

def power (n j : ℕ) : symmetricSubalgebra (Fin n) ℚ :=
  ⟨psum (Fin n) ℚ j,psum_isSymmetric _ _ _⟩

def elementary (n j : ℕ) : symmetricSubalgebra (Fin n) ℚ :=
  ⟨esymm (Fin n) ℚ j,esymm_isSymmetric _ _ _⟩

def evaluate (n : ℕ) (P : ℕ → A) : symmetricSubalgebra (Fin n) ℚ →ₐ[ℚ] A :=
  (aeval (fun i : Fin n => complete (fun r => (-1 : ℚ)^(r-1) • P r) (i.val+1))).comp
    (esymmAlgEquiv (Fin n) ℚ (Fintype.card_fin n)).symm.toAlgHom

theorem evaluate_elementary (n : ℕ) (P : ℕ → A) (j : ℕ)
    (hj : j ≤ n) : evaluate n P (elementary n j) =
      complete (fun r => (-1 : ℚ)^(r-1) • P r) j := by
  by_cases hz : j=0
  · subst j
    have he : elementary n 0=1 := by
      apply Subtype.ext
      change esymm (Fin n) ℚ 0=1
      exact esymm_zero _ _
    rw [he,map_one,complete_zero]
  · have he : elementary n j = elementary n ((⟨j-1,by omega⟩ : Fin n).val+1) := by
      congr 1
      simp only [Fin.val_mk]
      omega
    rw [he]
    change aeval _ ((esymmAlgEquiv (Fin n) ℚ (Fintype.card_fin n)).symm
      ⟨esymm (Fin n) ℚ ((⟨j-1,by omega⟩ : Fin n)+1),_⟩)=_
    rw [esymmAlgEquiv_symm_apply,aeval_X]
    congr 1
    simp only [Fin.val_mk]
    omega

theorem complete_signed_power (n j : ℕ) :
    complete (fun r => (-1 : ℚ)^(r-1) • power n r) j = elementary n j := by
  apply Subtype.ext
  change (symmetricSubalgebra (Fin n) ℚ).val
    (complete (fun r => (-1 : ℚ)^(r-1) • power n r) j)=esymm (Fin n) ℚ j
  rw [map_complete]
  simpa only [map_smul,power,Subalgebra.val_apply] using
    FiniteNewtonElementaryR6.complete_signed_psum (Fin n) ℚ j

theorem evaluate_power (n : ℕ) (P : ℕ → A) (j : ℕ)
    (hj : 0<j) (hjn : j≤n) : evaluate n P (power n j)=P j := by
  have hc : ∀r, r≤n →
      complete (fun i => (-1 : ℚ)^(i-1) • evaluate n P (power n i)) r =
        complete (fun i => (-1 : ℚ)^(i-1) • P i) r := by
    intro r hr
    have he := congrArg (evaluate n P) (complete_signed_power n r)
    rw [map_complete,evaluate_elementary n P r hr] at he
    simpa only [map_smul] using he
  have he := powers_eq_of_complete_eq _ _ n hc j hj hjn
  have hh := congrArg (fun z : A => ((-1 : ℚ)^(j-1))⁻¹ • z) he
  have hz : (-1 : ℚ)^(j-1) ≠ 0 := pow_ne_zero _ (by norm_num)
  simpa only [smul_smul,inv_mul_cancel₀ hz,
    one_smul] using hh

def diagram (n : ℕ) (μ : YoungDiagram) : symmetricSubalgebra (Fin n) ℚ :=
  ⟨diagramExpression (psum (Fin n) ℚ) μ,
    FiniteNewtonSymmetricVectorsR6.diagram_symmetric ℚ n _
      (fun j => psum_isSymmetric _ _ j) μ⟩

theorem diagram_eq (n : ℕ) (μ : YoungDiagram) :
    diagram n μ=diagramExpression (power n) μ := by
  apply Subtype.ext
  exact (map_diagramExpression (symmetricSubalgebra (Fin n) ℚ).val (power n) μ).symm

theorem evaluate_diagram (n : ℕ) (P : ℕ → A) (μ : YoungDiagram)
    (hμ : μ.card≤n) : evaluate n P (diagram n μ)=diagramExpression P μ := by
  rw [diagram_eq,map_diagramExpression]
  apply FiniteGreenNumeratorBoundsR3.diagramExpression_congr
  intro r hr hrμ
  exact evaluate_power n P r hr (hrμ.trans hμ)

end Feit.FiniteSymmetricNewtonEvaluationR6
