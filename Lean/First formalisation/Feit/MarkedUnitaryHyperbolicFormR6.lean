import Feit.MarkedLinearLeviFactorsR6
import Feit.CenteredStandardUnitaryGroupR3
import Feit.MatrixPermutationConjugationR3

/-! The marked unitary form pairs the two outside coordinate spaces and
restricts to the identity form in the middle. A trace-one construction gives
an actual isometry to the standard form in every characteristic. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.MarkedUnitaryHyperbolicFormR6
open Matrix MarkedLinearParabolicGeometryR6 MatrixPermutationConjugationR3
open QuadraticFiniteFieldTraceOneR2 QuadraticHermitianPairIsometryR3
open QuadraticHermitianBlockAssemblyR3 HermitianIsometryGroupEquivR3
open FiniteUnitaryFixedMatricesR3 CenteredStandardUnitaryGroupR3

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K=2) (l v : ℕ)

def reversal : Equiv.Perm (Index l v) where
  toFun
    | .inl i => .inr (.inr i)
    | .inr (.inl i) => .inr (.inl i)
    | .inr (.inr i) => .inl i
  invFun
    | .inl i => .inr (.inr i)
    | .inr (.inl i) => .inr (.inl i)
    | .inr (.inr i) => .inl i
  left_inv i := by rcases i with i | (i | i) <;> rfl
  right_inv i := by rcases i with i | (i | i) <;> rfl

def formUnit : (Matrix (Index l v) (Index l v) K)ˣ := permutationUnit K (reversal l v)

theorem form_first_last (i j : Fin l) :
    (formUnit K l v).val (.inl i) (.inr (.inr j))=if i=j then 1 else 0 := by
  simp [formUnit,permutationUnit_apply,reversal]
theorem form_middle (i j : Fin v) :
    (formUnit K l v).val (.inr (.inl i)) (.inr (.inl j))=if i=j then 1 else 0 := by
  simp [formUnit,permutationUnit_apply,reversal]
theorem form_last_first (i j : Fin l) :
    (formUnit K l v).val (.inr (.inr i)) (.inl j)=if i=j then 1 else 0 := by
  simp [formUnit,permutationUnit_apply,reversal]

theorem form_hermitian :
    ((formUnit K l v).val.map (sigma F K hquad)).transpose=(formUnit K l v).val := by
  ext i j
  rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
    simp [formUnit,permutationUnit_apply,reversal,Matrix.transpose_apply,Matrix.map_apply,eq_comm,-sigma_apply]

abbrev blockSize : Fin l ⊕ Fin v → ℕ
  | .inl _ => 2
  | .inr _ => 1

def coordinateEquiv : (Σ b, Fin (blockSize l v b)) ≃ Index l v where
  toFun
    | ⟨.inl i,j⟩ => if j=0 then .inl i else .inr (.inr i)
    | ⟨.inr i,_⟩ => .inr (.inl i)
  invFun
    | .inl i => ⟨.inl i,0⟩
    | .inr (.inl i) => ⟨.inr i,0⟩
    | .inr (.inr i) => ⟨.inl i,1⟩
  left_inv i := by
    rcases i with ⟨i,j⟩
    cases i with
    | inl i => fin_cases j <;> simp
    | inr i => fin_cases j; rfl
  right_inv i := by rcases i with i | (i | i) <;> simp

def localForm (b : Fin l ⊕ Fin v) : Matrix (Fin (blockSize l v b)) (Fin (blockSize l v b)) K :=
  match b with
  | .inl _ => pairForm F K hquad 1
  | .inr _ => 1

def localIsometry (b : Fin l ⊕ Fin v) : (Matrix (Fin (blockSize l v b)) (Fin (blockSize l v b)) K)ˣ :=
  match b with
  | .inl _ => pairIsometry F K hquad 1 one_ne_zero
  | .inr _ => 1

theorem localIsometry_gram (b : Fin l ⊕ Fin v) :
    (((localIsometry F K hquad l v b).val).map (sigma F K hquad)).transpose *
      localForm F K hquad l v b * (localIsometry F K hquad l v b).val=1 := by
  cases b with
  | inl i => exact pairIsometry_gram F K hquad 1 one_ne_zero
  | inr i =>
    change ((1 : Matrix (Fin 1) (Fin 1) K).map (sigma F K hquad)).transpose*1*1=1
    have hm : (1 : Matrix (Fin 1) (Fin 1) K).map (sigma F K hquad)=1 := by
      ext i j
      simp [Matrix.map_apply,Matrix.one_apply,-sigma_apply]
    rw [hm,Matrix.transpose_one,mul_one,mul_one]

theorem form_in_pair_coordinates :
    (formUnit K l v).val.submatrix (coordinateEquiv l v) (coordinateEquiv l v)=
      Matrix.blockDiagonal' (localForm F K hquad l v) := by
  classical
  ext ⟨b,i⟩ ⟨c,j⟩
  by_cases hbc : b=c
  · subst c
    rw [Matrix.blockDiagonal'_apply_eq]
    cases b with
    | inl b =>
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.submatrix_apply,formUnit,coordinateEquiv,reversal,
          localForm,pairForm]
    | inr b =>
      fin_cases i
      fin_cases j
      simp [Matrix.submatrix_apply,formUnit,coordinateEquiv,reversal,localForm]
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hbc]
    cases b <;> cases c <;> fin_cases i <;> fin_cases j <;>
      simp_all [Matrix.submatrix_apply,formUnit,coordinateEquiv,reversal]

def pairBlockIsometry : (Matrix (Σ b, Fin (blockSize l v b)) (Σ b, Fin (blockSize l v b)) K)ˣ :=
  blockDiagonalUnit K (fun b => Fin (blockSize l v b)) (localIsometry F K hquad l v)

theorem pairBlockIsometry_gram :
    (((pairBlockIsometry F K hquad l v).val).map (sigma F K hquad)).transpose *
      (formUnit K l v).val.submatrix (coordinateEquiv l v) (coordinateEquiv l v) *
        (pairBlockIsometry F K hquad l v).val=1 := by
  classical
  rw [form_in_pair_coordinates F K hquad]
  change (((blockDiagonalUnit K _ (localIsometry F K hquad l v)).val).map _).transpose *
    Matrix.blockDiagonal' (localForm F K hquad l v) *
      (blockDiagonalUnit K _ (localIsometry F K hquad l v)).val=_
  rw [blockDiagonalUnit_gram]
  simp only [localIsometry_gram]
  exact Matrix.blockDiagonal'_one

def isometry : (Matrix (Index l v) (Index l v) K)ˣ :=
  Units.mapEquiv (Matrix.reindexRingEquiv K (coordinateEquiv l v)).toMulEquiv
    (pairBlockIsometry F K hquad l v)

theorem isometry_gram :
    (((isometry F K hquad l v).val).map (sigma F K hquad)).transpose *
      (formUnit K l v).val * (isometry F K hquad l v).val=1 := by
  let R := Matrix.reindexRingEquiv K (coordinateEquiv l v)
  have hmap (A : Matrix (Σ b, Fin (blockSize l v b)) (Σ b, Fin (blockSize l v b)) K) :
      ((R A).map (sigma F K hquad)).transpose=R ((A.map (sigma F K hquad)).transpose) := by
    ext i j; rfl
  have hH : R ((formUnit K l v).val.submatrix (coordinateEquiv l v) (coordinateEquiv l v))=
      (formUnit K l v).val := R.apply_symm_apply (formUnit K l v).val
  change ((R (pairBlockIsometry F K hquad l v).val).map _).transpose *
    (formUnit K l v).val * R (pairBlockIsometry F K hquad l v).val=_
  rw [hmap,← hH,← map_mul,← map_mul,pairBlockIsometry_gram,map_one]

def hyperbolicGU : Subgroup (Matrix (Index l v) (Index l v) K)ˣ :=
  unitaryGroup (sigma F K hquad).toRingEquiv (formUnit K l v)

def standardIndexEquiv : Index l v ≃ Fin (2*l+v) :=
  (Fintype.equivFin (Index l v)).trans
    (finCongr (by simp [Index,Nat.two_mul,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]))

def standardEquiv : hyperbolicGU F K hquad l v ≃* standardGU F K hquad (2*l+v) :=
  (groupEquiv (sigma F K hquad).toRingEquiv (formUnit K l v) 1
    (isometry F K hquad l v) (isometry_gram F K hquad l v)).symm.trans
    (standardReindexEquiv (MarkedUnitaryHyperbolicFormR6.standardIndexEquiv l v) (sigma F K hquad).toRingEquiv)

theorem standardEquiv_val (g : hyperbolicGU F K hquad l v) :
    (standardEquiv F K hquad l v g).val=unitReindex (MarkedUnitaryHyperbolicFormR6.standardIndexEquiv l v)
      ((isometry F K hquad l v)⁻¹*g.val*isometry F K hquad l v) := rfl

end Feit.MarkedUnitaryHyperbolicFormR6
