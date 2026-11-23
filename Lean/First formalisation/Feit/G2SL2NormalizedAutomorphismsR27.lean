import Feit.G2SL2AutomorphismNormalizationR27

/-! A normalized automorphism of the same native SL(2,8) is its actual
coefficient action. Root membership, the parameter map and its ring laws are
derived. No automorphism classification or original fixed-G2 recognition is assumed. -/

noncomputable section
namespace Feit.G2SL2NormalizedAutomorphismsR27
open G2F8CoefficientActionR26 SL2BruhatCoordinatesR19
open G2SL2AutomorphismNormalizationR27

private theorem upper_injective : Function.Injective (upper (k := F8)) := by
  intro x y h
  have hh := congrArg (fun g : SL => g 0 1) h
  simpa only [upper_coe, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons] using hh

private theorem upper_mul (x y : F8) : upper x * upper y = upper (x + y) :=
  (Matrix.SpecialLinearGroup.transvection_add (show (0 : Fin 2) ≠ 1 by decide) x y).symm

def parameter (β : MulAut SL) (x : F8) : F8 := β (upper x) 0 1

theorem upper_image (β : MulAut SL) (hu : β (upper (1 : F8)) = upper 1) (x : F8) :
    β (upper x) = upper (parameter β x) := by
  apply (commute_upper_iff _).mp
  have h : upper x * upper (1 : F8) = upper 1 * upper x := by
    rw [upper_mul, upper_mul, add_comm]
  simpa only [map_mul, hu] using congrArg β h

theorem parameter_zero (β : MulAut SL) : parameter β 0 = 0 := by
  simp [parameter]

theorem parameter_one (β : MulAut SL) (hu : β (upper (1 : F8)) = upper 1) :
    parameter β 1 = 1 := by
  have h := congrArg (fun g : SL => g 0 1) hu
  simpa [parameter, upper_coe] using h

theorem parameter_add (β : MulAut SL) (hu : β (upper (1 : F8)) = upper 1)
    (x y : F8) : parameter β (x + y) = parameter β x + parameter β y := by
  apply upper_injective
  calc
    upper (parameter β (x + y)) = β (upper (x + y)) := (upper_image β hu (x + y)).symm
    _ = β (upper x * upper y) := congrArg β (upper_mul x y).symm
    _ = β (upper x) * β (upper y) := map_mul β _ _
    _ = upper (parameter β x) * upper (parameter β y) :=
      congrArg₂ (fun a b : SL => a * b) (upper_image β hu x) (upper_image β hu y)
    _ = upper (parameter β x + parameter β y) := upper_mul _ _

theorem parameter_injective (β : MulAut SL) (hu : β (upper (1 : F8)) = upper 1) :
    Function.Injective (parameter β) := by
  intro x y h
  apply upper_injective
  apply β.injective
  simp only [upper_image β hu, h]

theorem parameter_bijective (β : MulAut SL) (hu : β (upper (1 : F8)) = upper 1) :
    Function.Bijective (parameter β) :=
  ⟨parameter_injective β hu, Finite.surjective_of_injective (parameter_injective β hu)⟩

theorem parameter_ne_zero (β : MulAut SL) (hu : β (upper (1 : F8)) = upper 1)
    {x : F8} (hx : x ≠ 0) : parameter β x ≠ 0 := by
  intro h
  exact hx (parameter_injective β hu (h.trans (parameter_zero β).symm))

theorem weyl_fixed (β : MulAut SL) (hu : β (upper (1 : F8)) = upper 1)
    (hl : β (lower (1 : F8)) = lower 1) : β weyl = weyl := by
  simp only [weyl_word, CharTwo.neg_eq, map_mul, hu, hl]

theorem lower_image (β : MulAut SL) (hu : β (upper (1 : F8)) = upper 1)
    (hl : β (lower (1 : F8)) = lower 1) (x : F8) :
    β (lower x) = lower (parameter β x) := by
  have hx : weyl * upper x * weyl⁻¹ = lower x := by
    simpa only [CharTwo.neg_eq] using weyl_upper_conjugate x
  rw [← hx, map_mul, map_mul, map_inv, weyl_fixed β hu hl, upper_image β hu]
  simpa only [CharTwo.neg_eq] using weyl_upper_conjugate (parameter β x)

private theorem conjugate_upper_right (g : SL) :
    (g * upper (1 : F8) * g⁻¹ : SL) 0 1 = (g 0 0) ^ 2 := by
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
    upper_coe, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  ring

private theorem n_coe (x : F8) (hx : x ≠ 0) :
    ((upper x * lower (x⁻¹) * upper x : SL) : Matrix (Fin 2) (Fin 2) F8) =
      !![0, x; x⁻¹, 0] := by
  simp [Matrix.SpecialLinearGroup.coe_mul, upper_coe, lower_coe, Matrix.mul_fin_two,
    hx, CharTwo.add_self_eq_zero, mul_assoc]

private theorem n_conjugate_upper (x : F8) (hx : x ≠ 0) :
    (upper x * lower (x⁻¹) * upper x) * upper (1 : F8) *
      (upper x * lower (x⁻¹) * upper x)⁻¹ = lower ((x⁻¹) ^ 2) := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_inv]
  simp only [n_coe x hx, upper_coe, lower_coe]
  simp [Matrix.adjugate_fin_two, Matrix.mul_fin_two, hx, CharTwo.neg_eq, pow_two]

theorem parameter_inv (β : MulAut SL) (hu : β (upper (1 : F8)) = upper 1)
    (hl : β (lower (1 : F8)) = lower 1) (x : F8) :
    parameter β (x⁻¹) = (parameter β x)⁻¹ := by
  by_cases hx : x = 0
  · simp only [hx, inv_zero, parameter_zero]
  have hn := congrArg β (n_conjugate_upper x hx)
  simp only [map_mul, map_inv, upper_image β hu, lower_image β hu hl,
    parameter_one β hu] at hn
  have hz : (1 + parameter β x * parameter β (x⁻¹)) ^ 2 = 0 := by
    have h := congrArg (fun g : SL => g 0 1) hn
    rw [conjugate_upper_right] at h
    simpa [Matrix.SpecialLinearGroup.coe_mul, upper_coe, lower_coe,
      Matrix.mul_apply, Fin.sum_univ_two] using h
  have hz' : 1 + parameter β x * parameter β (x⁻¹) = 0 :=
    CharTwo.sq_injective (hz.trans (zero_pow (by decide : (2 : ℕ) ≠ 0)).symm)
  have hm : parameter β x * parameter β (x⁻¹) = 1 :=
    (CharTwo.add_eq_zero.mp hz').symm
  exact eq_inv_of_mul_eq_one_right hm

theorem diagonal_image (β : MulAut SL) (hu : β (upper (1 : F8)) = upper 1)
    (hl : β (lower (1 : F8)) = lower 1) (x : F8) (hx : x ≠ 0) :
    β (diagonal x hx) = diagonal (parameter β x) (parameter_ne_zero β hu hx) := by
  calc
    β (diagonal x hx) = upper (parameter β x) * lower ((parameter β x)⁻¹) *
        upper (parameter β x) * weyl := by
      rw [diagonal_word]
      simp only [map_mul, CharTwo.neg_eq, upper_image β hu, lower_image β hu hl,
        parameter_inv β hu hl, weyl_fixed β hu hl]
    _ = diagonal (parameter β x) (parameter_ne_zero β hu hx) := by
      simpa only [CharTwo.neg_eq] using
        (diagonal_word (parameter β x) (parameter_ne_zero β hu hx)).symm

theorem parameter_square_mul (β : MulAut SL) (hu : β (upper (1 : F8)) = upper 1)
    (hl : β (lower (1 : F8)) = lower 1) (x y : F8) :
    parameter β (x ^ 2 * y) = parameter β x ^ 2 * parameter β y := by
  by_cases hx : x = 0
  · simp only [hx, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, parameter_zero]
  have h := congrArg β (diagonal_upper_conjugate x hx y)
  simp only [map_mul, map_inv, diagonal_image β hu hl, upper_image β hu] at h
  rw [diagonal_upper_conjugate] at h
  exact (upper_injective h).symm

theorem parameter_square (β : MulAut SL) (hu : β (upper (1 : F8)) = upper 1)
    (hl : β (lower (1 : F8)) = lower 1) (x : F8) :
    parameter β (x ^ 2) = parameter β x ^ 2 := by
  simpa only [mul_one, parameter_one β hu] using parameter_square_mul β hu hl x 1

theorem parameter_mul (β : MulAut SL) (hu : β (upper (1 : F8)) = upper 1)
    (hl : β (lower (1 : F8)) = lower 1) (x y : F8) :
    parameter β (x * y) = parameter β x * parameter β y := by
  let t : F8 := G2F8CoefficientActionR26.frobenius.symm x
  have ht : t ^ 2 = x := by
    rw [← frobenius_apply, AlgEquiv.apply_symm_apply]
  calc
    parameter β (x * y) = parameter β (t ^ 2 * y) := by rw [ht]
    _ = parameter β t ^ 2 * parameter β y := parameter_square_mul β hu hl t y
    _ = parameter β (t ^ 2) * parameter β y := by rw [parameter_square β hu hl]
    _ = parameter β x * parameter β y := by rw [ht]

def parameterHom (β : MulAut SL) (hu : β (upper (1 : F8)) = upper 1)
    (hl : β (lower (1 : F8)) = lower 1) : F8 →+* F8 where
  toFun := parameter β
  map_zero' := parameter_zero β
  map_one' := parameter_one β hu
  map_add' := parameter_add β hu
  map_mul' := parameter_mul β hu hl

def fieldAutomorphism (β : MulAut SL) (hu : β (upper (1 : F8)) = upper 1)
    (hl : β (lower (1 : F8)) = lower 1) : Galois :=
  let f : F8 ≃+* F8 := RingEquiv.ofBijective (parameterHom β hu hl) (parameter_bijective β hu)
  AlgEquiv.ofRingEquiv (f := f) (fun z => RingHom.congr_fun
    (Subsingleton.elim (f.toRingHom.comp (algebraMap (ZMod 2) F8))
      (algebraMap (ZMod 2) F8)) z)

theorem fieldAutomorphism_apply (β : MulAut SL) (hu : β (upper (1 : F8)) = upper 1)
    (hl : β (lower (1 : F8)) = lower 1) (x : F8) :
    fieldAutomorphism β hu hl x = parameter β x := rfl

private theorem coefficient_upper (σ : Galois) (x : F8) :
    coefficientAction σ (upper x) = upper (σ x) := by
  apply Subtype.ext
  ext i j
  change σ ((upper x : Matrix (Fin 2) (Fin 2) F8) i j) =
    (upper (σ x) : Matrix (Fin 2) (Fin 2) F8) i j
  simp only [upper_coe]
  fin_cases i <;> fin_cases j <;> simp

private theorem coefficient_lower (σ : Galois) (x : F8) :
    coefficientAction σ (lower x) = lower (σ x) := by
  apply Subtype.ext
  ext i j
  change σ ((lower x : Matrix (Fin 2) (Fin 2) F8) i j) =
    (lower (σ x) : Matrix (Fin 2) (Fin 2) F8) i j
  simp only [lower_coe]
  fin_cases i <;> fin_cases j <;> simp

theorem eq_coefficientAction (β : MulAut SL) (hu : β (upper (1 : F8)) = upper 1)
    (hl : β (lower (1 : F8)) = lower 1) :
    β = coefficientAction (fieldAutomorphism β hu hl) := by
  apply MulEquiv.ext
  intro g
  refine Matrix.SL2.transvection_induction
    (fun g => β g = coefficientAction (fieldAutomorphism β hu hl) g) ?_ ?_ g
  · intro i j hij x
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · change β (upper x) = coefficientAction (fieldAutomorphism β hu hl) (upper x)
      rw [upper_image β hu, coefficient_upper, fieldAutomorphism_apply]
    · change β (lower x) = coefficientAction (fieldAutomorphism β hu hl) (lower x)
      rw [lower_image β hu hl, coefficient_lower, fieldAutomorphism_apply]
    · exact (hij rfl).elim
  · intro a b ha hb
    simp only [map_mul, ha, hb]

theorem exists_field_automorphism (β : MulAut SL)
    (hu : β (upper (1 : F8)) = upper 1) (hl : β (lower (1 : F8)) = lower 1) :
    ∃ σ : Galois, β = coefficientAction σ :=
  ⟨fieldAutomorphism β hu hl, eq_coefficientAction β hu hl⟩

end Feit.G2SL2NormalizedAutomorphismsR27
