import Feit.OddOrthogonalNormCoordinatesR34

/-! Literal third-hyperbolic-coordinate torus in the original GL3 block.
Only the selected diag(SL2,1) rotations commute with this torus. No assertion
that the whole SL3 block centralizes it is made or used. -/
noncomputable section
set_option Elab.async false
namespace Feit.OddOrthogonalThirdTorusR34
open Matrix FieldPrimeCyclicTwelveMatricesR32 OddOrthogonalNormCoordinatesR34
open scoped MatrixGroups

variable {k : Type*} [Field k] [Finite k]

/-- The manuscript's third hyperbolic scaling, before the original block map. -/
def third : kˣ →* GL (Fin 3) k where
  toFun a := ⟨Matrix.diagonal (fun j : Fin 3 => if j = 2 then (a : k) else 1),
    Matrix.diagonal (fun j : Fin 3 => if j = 2 then ((a⁻¹ : kˣ) : k) else 1), by
      rw [Matrix.diagonal_mul_diagonal]
      apply congrArg Matrix.diagonal
      funext j
      by_cases h : j = 2 <;> simp [h], by
      rw [Matrix.diagonal_mul_diagonal]
      apply congrArg Matrix.diagonal
      funext j
      by_cases h : j = 2 <;> simp [h]⟩
  map_one' := by
    apply Units.ext
    ext a b
    simp [Matrix.diagonal_apply, Matrix.one_apply]
  map_mul' a b := by
    apply Units.ext
    change Matrix.diagonal (fun j : Fin 3 => if j = 2 then ((a * b : kˣ) : k) else 1) =
      Matrix.diagonal (fun j : Fin 3 => if j = 2 then (a : k) else 1) *
      Matrix.diagonal (fun j : Fin 3 => if j = 2 then (b : k) else 1)
    rw [Matrix.diagonal_mul_diagonal]
    apply congrArg Matrix.diagonal
    funext j
    by_cases h : j = 2 <;> simp [h]

theorem third_matrix (a : kˣ) :
    (third a : Matrix (Fin 3) (Fin 3) k) = !![1, 0, 0; 0, 1, 0; 0, 0, (a : k)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [third, Matrix.diagonal_apply]

theorem third_injective : Function.Injective (third : kˣ →* GL (Fin 3) k) := by
  intro a b h
  apply Units.ext
  exact congrArg (fun M : GL (Fin 3) k => M 2 2) h

theorem third_det (a : kˣ) : GeneralLinearGroup.det (third a) = a := by
  apply Units.ext
  change Matrix.det (third a : Matrix (Fin 3) (Fin 3) k) = (a : k)
  rw [third_matrix]
  simp [Matrix.det_fin_three]

theorem rotation_commutes_third (M : SL(3, k)) (hM : RotationCoordinates M) (a : kˣ) :
    Commute (SpecialLinearGroup.toGL M) (third a) := by
  obtain ⟨r, s, hM⟩ := hM
  change SpecialLinearGroup.toGL M * third a = third a * SpecialLinearGroup.toGL M
  apply Units.ext
  change (M : Matrix (Fin 3) (Fin 3) k) * (third a : Matrix (Fin 3) (Fin 3) k) =
    (third a : Matrix (Fin 3) (Fin 3) k) * (M : Matrix (Fin 3) (Fin 3) k)
  rw [hM, third_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_fin_three]

theorem quarter_coordinates : RotationCoordinates (blockQuarter : SL(3, k)) := by
  refine ⟨0, -1, ?_⟩
  simp [blockQuarter]

/-- Disjointness follows from the literal determinant, not commutativity of SL3. -/
theorem special_torus_disjoint :
    (SpecialLinearGroup.toGL : SL(3, k) →* GL (Fin 3) k).range ⊓ third.range = ⊥ := by
  apply bot_unique
  rintro x ⟨⟨M, rfl⟩, a, ha⟩
  have hdet : GeneralLinearGroup.det (SpecialLinearGroup.toGL M) = 1 := by
    apply Units.ext
    exact M.property
  have ha1 : a = 1 := (third_det a).symm.trans ((congrArg GeneralLinearGroup.det ha).trans hdet)
  apply Subgroup.mem_bot.mpr
  rw [← ha, ha1, map_one]

theorem third_map (sigma : k ≃+* k) (a : kˣ) :
    GeneralLinearGroup.map sigma.toRingHom (third a) = third (Units.map sigma.toMonoidHom a) := by
  apply Units.ext
  ext i j
  change sigma ((third a) i j) = third (Units.map sigma.toMonoidHom a) i j
  rw [show (third a : Matrix (Fin 3) (Fin 3) k) = _ from third_matrix a,
    show (third (Units.map sigma.toMonoidHom a) : Matrix (Fin 3) (Fin 3) k) = _ from
      third_matrix (Units.map sigma.toMonoidHom a)]
  fin_cases i <;> fin_cases j <;> simp

end Feit.OddOrthogonalThirdTorusR34
