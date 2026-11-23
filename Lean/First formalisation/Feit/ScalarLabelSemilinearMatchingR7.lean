import Feit.ScalarLabelOrbitSemilinearR6
import Feit.StandardUnitaryMatrixActionsR7
import Feit.WeightCentralizerFixedDeterminantR7

/-! Actual semilinear projective stabilization derives original multiplicity
invariance. A nonzero determinant term supplies an eigenvalue matching; no
multiplicity or weight-block preservation premise is supplied. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.ScalarLabelSemilinearMatchingR7
open Matrix ProjectiveDiagonalCentralizerR6 MatrixPermutationConjugationR3
open StandardUnitaryMatrixActionsR7 WeightCentralizerFixedDeterminantR7
open WeightedAffineGraphActionsR6

variable (L I : Type*) [Field L] [Fintype I] [DecidableEq I]

theorem matrixAction_diagonal (sigma : L ≃+* L) (b : Bool) (v : I → Lˣ) :
    matrixAction L sigma b (diagonalUnit L I v) =
      diagonalUnit L I (fun i => scalarAction L b sigma (v i)) := by
  apply Units.ext
  ext i j
  cases b
  · change sigma (Matrix.diagonal (fun k => (v k:L)) i j)=
      Matrix.diagonal (fun k => (StandardMatrixFixedDeterminantR6.scalarCoefficients L sigma (v k):L)) i j
    by_cases hij:i=j
    · subst j; simp [StandardMatrixFixedDeterminantR6.scalarCoefficients]
    · simp [Matrix.diagonal_apply,hij]
  · change sigma (Matrix.diagonal (fun k => (↑((v k)⁻¹):L)) j i)=
      Matrix.diagonal (fun k => (StandardMatrixFixedDeterminantR6.scalarInverseCoefficients L sigma (v k):L)) i j
    by_cases hij:i=j
    · subst j; simp [StandardMatrixFixedDeterminantR6.scalarInverseCoefficients,StandardMatrixFixedDeterminantR6.scalarCoefficients]
    · simp [Matrix.diagonal_apply,hij,Ne.symm hij]

theorem intertwines_iff (v u : I → Lˣ) (g : GeneralLinearGroup I L) (z : Lˣ) :
    g*diagonalUnit L I u=GeneralLinearGroup.scalar I z*diagonalUnit L I v*g ↔
      ∀ i j,g.val i j≠0 → u j=z*v i := by
  constructor
  · intro h i j hn
    have he := congrArg (fun A : GeneralLinearGroup I L => A.val i j) h
    simp only [Units.val_mul,diagonalUnit,GeneralLinearGroup.coe_scalar,Matrix.scalar_apply,
      Matrix.diagonal_mul_diagonal,Matrix.mul_diagonal,Matrix.diagonal_mul] at he
    apply Units.ext
    exact mul_left_cancel₀ hn (he.trans (mul_comm _ _))
  · intro h
    apply Units.ext
    ext i j
    simp only [Units.val_mul,diagonalUnit,GeneralLinearGroup.coe_scalar,Matrix.scalar_apply,
      Matrix.diagonal_mul_diagonal,Matrix.mul_diagonal,Matrix.diagonal_mul]
    by_cases hn:g.val i j=0
    · simp [hn]
    · have he := congrArg (fun u : Lˣ => (u:L)) (h i j hn)
      rw [he,Units.val_mul]
      ring

theorem exists_matching (v : I → Lˣ) (sigma : L ≃+* L) (b : Bool)
    (g : GeneralLinearGroup I L) (z : Lˣ)
    (hs : g*matrixAction L sigma b (diagonalUnit L I v)*g⁻¹=
      GeneralLinearGroup.scalar I z*diagonalUnit L I v) :
    ∃ e : Equiv.Perm I,∀ i,v (e i)=z⁻¹*scalarAction L b sigma (v i) := by
  obtain ⟨e,he⟩ := exists_nonzero_permutation L I g
  have ht : g*diagonalUnit L I (fun i => scalarAction L b sigma (v i))=
      GeneralLinearGroup.scalar I z*diagonalUnit L I v*g := by
    have hh := congrArg (fun x : GeneralLinearGroup I L => x*g) hs
    simpa only [inv_mul_cancel_right,matrixAction_diagonal] using hh
  refine ⟨e,fun i => ?_⟩
  have hi := (intertwines_iff L I v _ g z).mp ht (e i) i (he i)
  simpa only [inv_mul_cancel_left] using (congrArg (fun x : Lˣ => z⁻¹*x) hi).symm

theorem matching_multiplicity (v : I → Lˣ) (a : Equiv.Perm Lˣ)
    (e : Equiv.Perm I) (he : ∀ i,v (e i)=a (v i)) (x : Lˣ) :
    multiplicity L I v (a x)=multiplicity L I v x := by
  symm
  apply Fintype.card_congr
  exact e.subtypeEquiv (fun i => by rw [he i]; exact a.injective.eq_iff.symm)

theorem permutation_intertwines (v : I → Lˣ) (sigma : L≃+*L) (b : Bool)
    (z : Lˣ) (e : Equiv.Perm I)
    (he : ∀ i,v (e i)=z⁻¹*scalarAction L b sigma (v i)) :
    permutationUnit L e*matrixAction L sigma b (diagonalUnit L I v)*(permutationUnit L e)⁻¹=
      GeneralLinearGroup.scalar I z*diagonalUnit L I v := by
  apply (mul_inv_eq_iff_eq_mul).mpr
  rw [matrixAction_diagonal,intertwines_iff]
  intro i j hij
  have heq : e.symm i=j := by
    by_contra h
    exact hij (by simp [permutationUnit_apply,h])
  have hi : e j=i := by rw [←heq,Equiv.apply_symm_apply]
  rw [←hi,he]
  simp only [mul_inv_cancel_left]

open FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6

variable (phi : MulAut Lˣ) (d n : ℕ) [Finite (fixedTorus phi d)]
local instance torusFintype : Fintype (fixedTorus phi d) := Fintype.ofFinite _
variable (lam : ScalarLabels L phi d n)

omit [Fintype I] [DecidableEq I] in
theorem source_matching (sigma : L≃+*L) (b : Bool)
    (g : GeneralLinearGroup (Index L phi d n lam) L) (z : Lˣ)
    (hs : g*matrixAction L sigma b (matrix L phi d n lam)*g⁻¹=
      GeneralLinearGroup.scalar _ z*matrix L phi d n lam) :
    ∃ e : Equiv.Perm (Index L phi d n lam),
      (∀ i,eigenvalue L phi d n lam (e i)=z⁻¹*scalarAction L b sigma (eigenvalue L phi d n lam i)) ∧
      (∀ i j,ScalarLabelOrbitWeightsR6.sourceWeights L phi d n lam (e i)=
          ScalarLabelOrbitWeightsR6.sourceWeights L phi d n lam (e j) ↔
        ScalarLabelOrbitWeightsR6.sourceWeights L phi d n lam i=
          ScalarLabelOrbitWeightsR6.sourceWeights L phi d n lam j) := by
  obtain ⟨e,he⟩ := exists_matching L (Index L phi d n lam) (eigenvalue L phi d n lam) sigma b g z hs
  have hm : ∀ x,weight L phi d n lam (z⁻¹*scalarAction L b sigma x)=weight L phi d n lam x := by
    intro x
    have hh := matching_multiplicity L (Index L phi d n lam) (eigenvalue L phi d n lam)
      (affine (scalarAction L b sigma) z⁻¹) e he x
    simpa only [multiplicity_eq,affine_apply] using hh
  refine ⟨e,he,fun i j => ?_⟩
  rw [ScalarLabelOrbitWeightsR6.sourceWeights_eq_iff,ScalarLabelOrbitWeightsR6.sourceWeights_eq_iff,
    he i,he j]
  exact affine_rel_iff (weight L phi d n lam) (scalarAction L b sigma) z⁻¹ hm _ _

end Feit.ScalarLabelSemilinearMatchingR7
