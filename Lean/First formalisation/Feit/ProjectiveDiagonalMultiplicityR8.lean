import Feit.ProjectiveDiagonalCentralizerR6
import Feit.ScalarLabelOptionalFieldR7
import Feit.StandardUnitaryMatrixActionsR7

/-! Actual diagonal intertwiners preserve eigenvalue multiplicity, with the
literal scalar and optional graph/coefficient action retained. No character,
series, weight invariance, or rational conjugacy conclusion is assumed. -/
noncomputable section
open scoped Classical
namespace Feit.ProjectiveDiagonalMultiplicityR8
open Matrix ProjectiveDiagonalCentralizerR6
variable (L I : Type*) [Field L] [Fintype I] [DecidableEq I]

theorem intertwiner_entries (lam mu : I→Lˣ) (g : GeneralLinearGroup I L) (c : Lˣ)
    (hg : g*diagonalUnit L I lam=GeneralLinearGroup.scalar I c*diagonalUnit L I mu*g) :
    ∀i j,g.val i j≠0 → lam j=c*mu i := by
  intro i j hn
  have he := congrArg (fun A : GeneralLinearGroup I L => A.val i j) hg
  simp only [Units.val_mul,diagonalUnit,GeneralLinearGroup.coe_scalar,Matrix.scalar_apply,
    Matrix.diagonal_mul_diagonal,Matrix.mul_diagonal,Matrix.diagonal_mul] at he
  apply Units.ext
  exact mul_left_cancel₀ hn (he.trans (mul_comm _ _))

theorem multiplicity_intertwiner (lam mu : I→Lˣ) (g : GeneralLinearGroup I L) (c : Lˣ)
    (hg : g*diagonalUnit L I lam=GeneralLinearGroup.scalar I c*diagonalUnit L I mu*g)
    (x : Lˣ) : multiplicity L I lam (c*x)=multiplicity L I mu x := by
  obtain ⟨e,he⟩ := exists_nonzero_permutation L I g
  have hl : ∀i,lam i=c*mu (e i) := fun i => intertwiner_entries L I lam mu g c hg (e i) i (he i)
  apply Fintype.card_congr
  exact e.subtypeEquiv (fun i => by rw [hl i,mul_left_cancel_iff])

theorem multiplicity_map (lam : I→Lˣ) (a : Lˣ≃Lˣ) (x : Lˣ) :
    multiplicity L I (a ∘ lam) (a x)=multiplicity L I lam x := by
  apply Fintype.card_congr
  exact Equiv.subtypeEquivRight (fun i => a.injective.eq_iff)

theorem multiplicity_reindex {J : Type*} [Fintype J] [DecidableEq J]
    (lam : I→Lˣ) (a : I≃J) (x : Lˣ) :
    multiplicity L J (lam ∘ a.symm) x=multiplicity L I lam x := by
  apply Fintype.card_congr
  exact a.symm.subtypeEquiv (fun _ => Iff.rfl)

theorem optional_diagonal (lam : I→Lˣ) (b : Bool) (sigma : L≃+*L) :
    StandardUnitaryMatrixActionsR7.matrixAction L sigma b (diagonalUnit L I lam)=
      diagonalUnit L I (ScalarLabelOptionalFieldR7.unitAction L b sigma ∘ lam) := by
  cases b <;> apply Units.ext <;> ext i j
  · change sigma ((Matrix.diagonal (fun i => (lam i:L))) i j)=
      (Matrix.diagonal (fun i => sigma (lam i:L))) i j
    by_cases h : i=j <;> simp [Matrix.diagonal_apply,h]
  · change sigma ((Matrix.diagonal (fun i => (((lam i)⁻¹:Lˣ):L))) j i)=
      (Matrix.diagonal (fun i => sigma (((lam i)⁻¹:Lˣ):L))) i j
    by_cases h : i=j
    · subst j; simp
    · simp [Matrix.diagonal_apply,h,Ne.symm h]

theorem optional_intertwiner (lam : I→Lˣ) (b : Bool) (sigma : L≃+*L)
    (g : GeneralLinearGroup I L) (c : Lˣ)
    (hg : g*diagonalUnit L I lam=GeneralLinearGroup.scalar I c*
      StandardUnitaryMatrixActionsR7.matrixAction L sigma b (diagonalUnit L I lam)*g) :
    ∀x,multiplicity L I lam (c*ScalarLabelOptionalFieldR7.unitAction L b sigma x)=
      multiplicity L I lam x := by
  rw [optional_diagonal] at hg
  intro x
  exact (multiplicity_intertwiner L I lam _ g c hg _).trans
    (multiplicity_map L I lam (ScalarLabelOptionalFieldR7.unitAction L b sigma).toEquiv x)

end Feit.ProjectiveDiagonalMultiplicityR8
