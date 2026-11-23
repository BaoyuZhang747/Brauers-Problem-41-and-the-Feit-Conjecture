import Feit.ConductorWidthUnitaryHMatrix

/-! The Heisenberg group embeds in the original identity-Gram SU3 by a
constructed change of Hermitian form. No abstract isomorphism or Sylow
identification is supplied. -/

noncomputable section
open scoped Classical
namespace Feit.ConductorWidthUnitaryHeisenberg
open ConductorWidthUnitary QuadraticFiniteFieldTraceOneR2 QuadraticHermitianPairIsometryR3
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open FiniteUnitaryFixedMatricesR3 HermitianIsometryGroupEquivR3

variable (q : ℕ) [Fact q.Prime]

def gramUnit : (Matrix (Fin 3) (Fin 3) (QuadraticField q))ˣ where
  val := reversingGram q
  inv := reversingGram q
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [reversingGram, Matrix.mul_apply, Fin.sum_univ_three]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [reversingGram, Matrix.mul_apply, Fin.sum_univ_three]

def formMatrix : Matrix (Fin 3) (Fin 3) (QuadraticField q) :=
  let P := pairIsometryMatrix (ZMod q) (QuadraticField q) (quadratic_degree q) 1
  !![P 0 0, 0, P 0 1; 0, 1, 0; P 1 0, 0, P 1 1]

theorem formMatrix_gram : ((formMatrix q).map (frob q)).transpose * reversingGram q *
    formMatrix q = 1 := by
  have hp := pairIsometryMatrix_gram (ZMod q) (QuadraticField q) (quadratic_degree q)
    1 one_ne_zero
  have hc (i j : Fin 2) := congrArg (fun M : Matrix (Fin 2) (Fin 2) (QuadraticField q) => M i j) hp
  simp only [Matrix.mul_apply, Fin.sum_univ_two, pairForm, map_one] at hc
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [formMatrix, reversingGram, Matrix.mul_apply, Fin.sum_univ_three, -sigma_apply]
  · simpa using hc 0 0
  · simpa using hc 0 1
  · simpa using hc 1 0
  · simpa using hc 1 1

def formUnit : (Matrix (Fin 3) (Fin 3) (QuadraticField q))ˣ :=
  ((Matrix.isUnit_iff_isUnit_det _).mpr
    (Matrix.isUnit_det_of_left_inverse (formMatrix_gram q))).unit

theorem formUnit_val : (formUnit q).val = formMatrix q :=
  ((Matrix.isUnit_iff_isUnit_det _).mpr
    (Matrix.isUnit_det_of_left_inverse (formMatrix_gram q))).unit_spec

theorem formUnit_gram : (((formUnit q).val).map (frob q)).transpose *
    (gramUnit q).val * (formUnit q).val = 1 := by
  rw [formUnit_val]
  exact formMatrix_gram q

def reversingInclusion (hq : Admissible q) : H q →*
    unitaryGroup (frob q).toRingEquiv (gramUnit q) where
  toFun u := ⟨matrixUnit q hq u,
    (mem_unitaryGroup _ _ _).mpr (rawMatrix_gram q hq u)⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' u v := Subtype.ext (map_mul _ _ _)

def standardInclusion (hq : Admissible q) : H q →* GU3 q :=
  ((groupEquiv (frob q).toRingEquiv (gramUnit q) 1 (formUnit q)
    (formUnit_gram q)).symm.toMonoidHom).comp (reversingInclusion q hq)

theorem standardInclusion_val (hq : Admissible q) (u : H q) :
    (standardInclusion q hq u).val = (formUnit q)⁻¹ * matrixUnit q hq u * formUnit q := rfl

theorem standardInclusion_det (hq : Admissible q) (u : H q) :
    Matrix.det (standardInclusion q hq u).val.val = 1 := by
  rw [standardInclusion_val]
  change Matrix.det ((formUnit q)⁻¹.val * (matrixUnit q hq u).val * (formUnit q).val) = 1
  rw [Matrix.det_mul, Matrix.det_mul, matrixUnit_val, rawMatrix_det, mul_one,
    ← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one]

def inclusion (hq : Admissible q) : H q →* SU3 q where
  toFun u := ⟨(standardInclusion q hq u).val,
    (mem_standardSU (ZMod q) (QuadraticField q) (quadratic_degree q) 3 _).mpr
      ⟨(standardInclusion q hq u).property, standardInclusion_det q hq u⟩⟩
  map_one' := by
    apply Subtype.ext
    exact congrArg (fun g : GU3 q => g.val) (map_one (standardInclusion q hq))
  map_mul' u v := by
    apply Subtype.ext
    exact congrArg (fun g : GU3 q => g.val) (map_mul (standardInclusion q hq) u v)

theorem inclusion_injective (hq : Admissible q) : Function.Injective (inclusion q hq) := by
  intro u v h
  apply matrixUnit_injective q hq
  have he : (formUnit q)⁻¹ * matrixUnit q hq u * formUnit q =
      (formUnit q)⁻¹ * matrixUnit q hq v * formUnit q := congrArg Subtype.val h
  exact mul_left_cancel (mul_right_cancel he)

@[simp] theorem inclusion_toGU (hq : Admissible q) (u : H q) :
    specialInclusion q (inclusion q hq u) = standardInclusion q hq u := rfl

abbrev image (hq : Admissible q) := (inclusion q hq).range

def imageEquiv (hq : Admissible q) : H q ≃* image q hq :=
  MonoidHom.ofInjective (inclusion_injective q hq)

theorem image_card (hq : Admissible q) : Nat.card (image q hq) = q ^ 3 := by
  rw [← Nat.card_congr (imageEquiv q hq).toEquiv]
  exact card_H q

end Feit.ConductorWidthUnitaryHeisenberg
