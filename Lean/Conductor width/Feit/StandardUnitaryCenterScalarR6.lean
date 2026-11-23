import Feit.StandardUnitaryDeterminantQuotientR3
import Feit.StandardMatrixReindexConjugationR3

/-! The whole center of the actual standard SU in odd characteristic is
scalar. Determinant-one sign diagonals eliminate off-diagonal entries, and
even permutation units equate all diagonal entries. This is a matrix proof,
with no projective simplicity or classification input. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.StandardUnitaryCenterScalarR6
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open StandardUnitaryDeterminantQuotientR3 CenteredUnitaryScalarCentralizerR3
open QuadraticFiniteFieldTraceOneR2 MatrixPermutationConjugationR3

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K=2) (n : ℕ)

def normNegOne : normOneUnits F K hquad :=
  ⟨-1,by
    rw [mem_normOneUnits]
    change sigma F K hquad (-1:K)*(-1)=1
    rw [map_neg,map_one]
    ring⟩

def pairSign (i j : Fin n) : standardSU F K hquad n :=
  ⟨diagonalUnit K n i (-1) * diagonalUnit K n j (-1),by
    rw [mem_standardSU]
    refine ⟨(standardGU F K hquad n).mul_mem
      (diagonalUnit_mem F K hquad n i (normNegOne F K hquad))
      (diagonalUnit_mem F K hquad n j (normNegOne F K hquad)),?_⟩
    change Matrix.det ((diagonalUnit K n i (-1)).val * (diagonalUnit K n j (-1)).val)=1
    rw [Matrix.det_mul]
    simp [diagonalUnit]⟩

theorem pairSign_val (i j : Fin n) :
    (pairSign F K hquad n i j).val.val=
      Matrix.diagonal (fun t => (if t=i then (-1:K) else 1)*(if t=j then -1 else 1)) := by
  change Matrix.diagonal _ * Matrix.diagonal _ = _
  exact Matrix.diagonal_mul_diagonal _ _

theorem permutation_mem (e : Equiv.Perm (Fin n)) :
    permutationUnit K e ∈ standardGU F K hquad n := by
  rw [mem_standardGU]
  have he := congrArg Units.val
    (StandardMatrixReindexConjugationR3.permutation_transpose K (sigma F K hquad).toRingEquiv e)
  change ((permutationUnit K e).val.map (sigma F K hquad)).transpose=
    ((permutationUnit K e)⁻¹).val at he
  rw [he]
  exact (permutationUnit K e).inv_val

def evenPermutation (e : Equiv.Perm (Fin n)) (he : Equiv.Perm.sign e=1) :
    standardSU F K hquad n :=
  ⟨permutationUnit K e,(mem_standardSU F K hquad n _).mpr
    ⟨permutation_mem F K hquad n e,by rw [det_permutationUnit,he]; simp⟩⟩

theorem third_index (hn : 3≤n) (i j : Fin n) : ∃k : Fin n,k≠i ∧ k≠j := by
  have hc : ({i,j} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
    have hh := (Finset.card_le_two : ({i,j} : Finset (Fin n)).card≤2)
    simpa only [Finset.card_univ,Fintype.card_fin] using lt_of_le_of_lt hh (by omega : 2<n)
  obtain ⟨k,_,hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  exact ⟨k,by simpa only [Finset.mem_insert,Finset.mem_singleton,not_or] using hk⟩

theorem central_off_diagonal (hn : 3≤n) (h2 : (2:K)≠0)
    (A : Subgroup.center (standardSU F K hquad n)) (i j : Fin n) (hij : i≠j) :
    A.val.val.val i j=0 := by
  obtain ⟨k,hki,hkj⟩ := third_index n hn i j
  have he := congrArg (fun u : standardSU F K hquad n => u.val.val i j)
    (Subgroup.mem_center_iff.mp A.property (pairSign F K hquad n i k))
  change ((pairSign F K hquad n i k).val.val * A.val.val.val) i j=
    (A.val.val.val * (pairSign F K hquad n i k).val.val) i j at he
  rw [pairSign_val,Matrix.diagonal_mul,Matrix.mul_diagonal] at he
  simp only [ite_true,if_neg hki.symm,if_neg hij.symm,if_neg hkj.symm,
    neg_mul,one_mul,mul_one] at he
  have hz : (2:K)*A.val.val.val i j=0 := by
    calc
      (2:K)*A.val.val.val i j=A.val.val.val i j+A.val.val.val i j := by ring
      _=(-A.val.val.val i j)+A.val.val.val i j := congrArg (fun t => t+A.val.val.val i j) he.symm
      _=0 := neg_add_cancel _
  exact (mul_eq_zero.mp hz).resolve_left h2

theorem central_diagonal_matrix (hn : 3≤n) (h2 : (2:K)≠0)
    (A : Subgroup.center (standardSU F K hquad n)) :
    A.val.val.val=Matrix.diagonal (fun i => A.val.val.val i i) := by
  ext i j
  by_cases hij : i=j
  · subst j; simp
  · simpa only [Matrix.diagonal_apply_ne _ hij] using
      central_off_diagonal F K hquad n hn h2 A i j hij

theorem central_diagonal_eq (hn : 3≤n) (h2 : (2:K)≠0)
    (A : Subgroup.center (standardSU F K hquad n)) (i j : Fin n) :
    A.val.val.val i i=A.val.val.val j j := by
  by_cases hij : i=j
  · subst j; rfl
  obtain ⟨k,hki,hkj⟩ := third_index n hn i j
  let e : Equiv.Perm (Fin n) := Equiv.swap i k * Equiv.swap j k
  have hsign : Equiv.Perm.sign e=1 := by
    simp [e,map_mul,Equiv.Perm.sign_swap hki.symm,Equiv.Perm.sign_swap hkj.symm]
  have hei : e j=i := by simp [e,Equiv.Perm.mul_apply]
  have hei' : e.symm i=j := by rw [← hei,e.symm_apply_apply]
  have hp : (permutationUnit K e).val i j=1 := by rw [permutationUnit_apply,if_pos hei']
  have he := congrArg (fun u : standardSU F K hquad n => u.val.val i j)
    (Subgroup.mem_center_iff.mp A.property (evenPermutation F K hquad n e hsign))
  change ((permutationUnit K e).val * A.val.val.val) i j=
    (A.val.val.val * (permutationUnit K e).val) i j at he
  rw [central_diagonal_matrix F K hquad n hn h2 A,
    Matrix.mul_diagonal,Matrix.diagonal_mul,hp,one_mul,mul_one] at he
  exact he.symm

theorem central_eq_scalar (hn : 3≤n) (h2 : (2:K)≠0)
    (A : Subgroup.center (standardSU F K hquad n)) (i : Fin n) :
    A.val.val.val=Matrix.scalar (Fin n) (A.val.val.val i i) := by
  calc
    A.val.val.val=Matrix.diagonal (fun j => A.val.val.val j j) :=
      central_diagonal_matrix F K hquad n hn h2 A
    _=Matrix.scalar (Fin n) (A.val.val.val i i) := by
      apply congrArg Matrix.diagonal
      funext j
      exact central_diagonal_eq F K hquad n hn h2 A j i

end Feit.StandardUnitaryCenterScalarR6
