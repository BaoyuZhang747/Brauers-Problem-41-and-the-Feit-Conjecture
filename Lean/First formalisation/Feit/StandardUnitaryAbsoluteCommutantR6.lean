import Feit.StandardUnitaryNaturalIrreducibilityR6

/-! The commutant over ANY extension field of the original finite standard
SU is scalar in dimension at least three. Actual determinant-one diagonals
with entries z,z^-1 isolate off-diagonal entries, including characteristic
two. Actual even permutation units equate diagonal entries. The same fixed
embedding e is used throughout; no infinite-group commutation is assumed. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.StandardUnitaryAbsoluteCommutantR6
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open StandardUnitaryDeterminantQuotientR3 CenteredUnitaryScalarCentralizerR3
open StandardUnitaryCenterScalarR6 StandardUnitaryNaturalIrreducibilityR6
open MatrixPermutationConjugationR3

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K=2) (n : ℕ)

def pairDiagonal (i j : Fin n) (z : normOneUnits F K hquad) : standardSU F K hquad n :=
  ⟨diagonalUnit K n i z.val * diagonalUnit K n j z.val⁻¹,by
    rw [mem_standardSU]
    refine ⟨(standardGU F K hquad n).mul_mem
      (diagonalUnit_mem F K hquad n i z)
      (diagonalUnit_mem F K hquad n j z⁻¹),?_⟩
    change Matrix.det ((diagonalUnit K n i z.val).val * (diagonalUnit K n j z.val⁻¹).val)=1
    rw [Matrix.det_mul]
    simp [diagonalUnit]⟩

theorem pairDiagonal_val (i j : Fin n) (z : normOneUnits F K hquad) :
    (pairDiagonal F K hquad n i j z).val.val=
      Matrix.diagonal (fun t => (if t=i then (z.val:K) else 1)*(if t=j then ((z.val⁻¹:Kˣ):K) else 1)) := by
  change Matrix.diagonal _ * Matrix.diagonal _ = _
  exact Matrix.diagonal_mul_diagonal _ _

variable (L : Type*) [Field L] [Algebra F L] (e : K →ₐ[F] L)

theorem pairDiagonal_map (i j : Fin n) (z : normOneUnits F K hquad) :
    (pairDiagonal F K hquad n i j z).val.val.map e=
      Matrix.diagonal (fun t => (if t=i then e (z.val:K) else 1)*
        (if t=j then e ((z.val⁻¹:Kˣ):K) else 1)) := by
  rw [pairDiagonal_val,Matrix.diagonal_map (map_zero e)]
  apply congrArg Matrix.diagonal
  funext t
  simp only [map_mul]
  split_ifs <;> simp

variable (A : Matrix (Fin n) (Fin n) L)
  (hA : ∀g : standardSU F K hquad n,
    A * g.val.val.map e = g.val.val.map e * A)
include hA

theorem commutant_off_diagonal (hn : 3≤n) (i j : Fin n) (hij : i≠j) :
    A i j=0 := by
  obtain ⟨k,hki,hkj⟩ := third_index n hn i j
  obtain ⟨z,hz⟩ := normOne_exists_ne_one F K hquad
  have hez : e (z.val:K)≠1 := by
    intro h
    apply hz
    apply e.injective
    change e (z.val:K)=e (1:K)
    simpa only [map_one] using h
  have he := congrArg (fun B : Matrix (Fin n) (Fin n) L => B i j)
    (hA (pairDiagonal F K hquad n i k z))
  rw [pairDiagonal_map,Matrix.mul_diagonal,Matrix.diagonal_mul] at he
  simp only [ite_true,if_neg hki.symm,if_neg hij.symm,if_neg hkj.symm,
    mul_one] at he
  have he' : e (z.val:K)*A i j=1*A i j := by simpa only [one_mul] using he.symm
  have hzA : (e (z.val:K)-1)*A i j=0 := by rw [sub_mul,he',sub_self]
  exact (mul_eq_zero.mp hzA).resolve_left (sub_ne_zero.mpr hez)

theorem commutant_diagonal_matrix (hn : 3≤n) :
    A=Matrix.diagonal (fun i => A i i) := by
  ext i j
  by_cases hij : i=j
  · subst j; simp
  · simpa only [Matrix.diagonal_apply_ne _ hij] using
      commutant_off_diagonal F K hquad n L e A hA hn i j hij

theorem commutant_diagonal_eq (hn : 3≤n) (i j : Fin n) : A i i=A j j := by
  by_cases hij : i=j
  · subst j; rfl
  obtain ⟨k,hki,hkj⟩ := third_index n hn i j
  let t : Equiv.Perm (Fin n) := Equiv.swap i k * Equiv.swap j k
  have hsign : Equiv.Perm.sign t=1 := by
    simp [t,map_mul,Equiv.Perm.sign_swap hki.symm,Equiv.Perm.sign_swap hkj.symm]
  have htj : t j=i := by simp [t,Equiv.Perm.mul_apply]
  have htj' : t.symm i=j := by rw [← htj,t.symm_apply_apply]
  have hp : ((permutationUnit K t).val.map e) i j=1 := by
    change e ((permutationUnit K t).val i j)=1
    rw [permutationUnit_apply,if_pos htj',map_one]
  have he := congrArg (fun B : Matrix (Fin n) (Fin n) L => B i j)
    (hA (evenPermutation F K hquad n t hsign))
  change (A * (permutationUnit K t).val.map e) i j=
    ((permutationUnit K t).val.map e * A) i j at he
  rw [commutant_diagonal_matrix F K hquad n L e A hA hn,
    Matrix.diagonal_mul,Matrix.mul_diagonal,hp,mul_one,one_mul] at he
  exact he

theorem commutant_eq_scalar (hn : 3≤n) (i : Fin n) :
    A=Matrix.scalar (Fin n) (A i i) := by
  calc
    A=Matrix.diagonal (fun j => A j j) := commutant_diagonal_matrix F K hquad n L e A hA hn
    _=Matrix.scalar (Fin n) (A i i) := by
      apply congrArg Matrix.diagonal
      funext j
      exact commutant_diagonal_eq F K hquad n L e A hA hn j i

theorem exists_scalar (hn : 3≤n) : ∃c:L,A=Matrix.scalar (Fin n) c :=
  ⟨A ⟨0,by omega⟩ ⟨0,by omega⟩,
    commutant_eq_scalar F K hquad n L e A hA hn ⟨0,by omega⟩⟩

end Feit.StandardUnitaryAbsoluteCommutantR6
