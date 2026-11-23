import Feit.F4FullWeightFamilySelectionR32
import Feit.F4HeckeFourierPolynomialSumsR32
import Feit.F4CoxeterCoefficientRowsR30

/-! The three literal native polynomial rows select actual local graded data.
The full original filtration and normalized trace precede every compatible
embedding and local response. No selected family or signed total is a premise. -/
noncomputable section
open scoped BigOperators
namespace Feit.F4NativePolynomialFamilySelectionR32
open F4FullWeightFamilySelectionR32 F4HeckeFourierPolynomialSumsR32
open F4RationalGradedPullbackR31 F4CoxeterCoefficientRowsR30
set_option Elab.async false

variable {A B K : Type*} [Group A] [Finite A] [Field K] [Algebra ℚ K]
  (N : Subgroup A) [N.Normal] (a : A) (m : ℕ)
  (D : Geometry (B := B) (conjugationAction N a) m)
  (iK : cyclotomicField 8 →ₐ[ℚ] K) (f M : ℕ) (thetaK : N → K)

/-- The original negative row has the literal scalar -q cubed and signed total one. -/
theorem minus_selected_data (hf : 0 < f) (hM : 0 < M)
    (F : FullData N a m D (-1) ((Units.map iK.toMonoidHom (twoUnit 8)) ^ f) thetaK)
    (htrace : ∀ r : ℕ, 0 < r → M ∣ r →
      (∑ i, (((-1 : ℤ) ^ F.degree i * (F.multiplicity i : ℤ) : ℤ) : K) *
        (((-1 : Kˣ) * ((Units.map iK.toMonoidHom (twoUnit 8)) ^ f) ^ F.weight i : Kˣ) : K) ^ r) =
      (-1 : K) ^ r * algebraMap ℚ K
        ((∑ i : Fin 25, Polynomial.C (fourier i 0) * w8Values i).eval
          (((2 ^ f : ℕ) : ℚ) ^ r))) :
    ∃ Fsel : F4RationalGradedFamilyR31.Data N a m D
        (-(((Units.map iK.toMonoidHom (twoUnit 8)) ^ f) ^ 3)) thetaK,
      (∑ i, (-1 : ℤ) ^ Fsel.degree i * (Fsel.multiplicity i : ℤ)) = 1 := by
  let u := (Units.map iK.toMonoidHom (twoUnit 8)) ^ f
  have hq : 2 ≤ 2 ^ f := Nat.le_self_pow hf.ne' 2
  have hu : (u : K) = algebraMap ℚ K ((2 ^ f : ℕ) : ℚ) := by
    change iK (2 : cyclotomicField 8) ^ f = _
    simp only [map_ofNat, Nat.cast_pow, Nat.cast_ofNat, map_pow]
  have hxi : (-1 : Kˣ) ^ 2 = 1 := by
    apply Units.ext
    change (-1 : K) ^ 2 = 1
    norm_num
  have hc : (∑ i : Fin 25, Polynomial.C (fourier i 0) * w8Values i).coeff 3 =
      (1 : ℚ) := by
    rw [w8_minus_polynomial]
    exact Polynomial.coeff_X_pow_self 3
  have hd := selected_signed_degree_eq N a m D (-1) u thetaK F
    (∑ i : Fin 25, Polynomial.C (fourier i 0) * w8Values i)
    (2 ^ f) M 2 3 hq hM (by decide) hu hxi htrace 1 hc
  have hs : ∃ Fsel : F4RationalGradedFamilyR31.Data N a m D ((-1 : Kˣ) * u ^ 3) thetaK,
      (∑ i, (-1 : ℤ) ^ Fsel.degree i * (Fsel.multiplicity i : ℤ)) = 1 :=
    ⟨selectedData N a m D (-1) u thetaK F 3, hd⟩
  exact (congrArg (fun mu : Kˣ =>
    ∃ Fsel : F4RationalGradedFamilyR31.Data N a m D mu thetaK,
      (∑ i, (-1 : ℤ) ^ Fsel.degree i * (Fsel.multiplicity i : ℤ)) = 1)
    (neg_one_mul (u ^ 3))).mp hs

/-- The first positive row retains the coefficient three and the literal scalar q to the sixth. -/
theorem first_plus_selected_data (hf : 0 < f) (hM : 0 < M)
    (F : FullData N a m D 1 ((Units.map iK.toMonoidHom (twoUnit 8)) ^ f) thetaK)
    (htrace : ∀ r : ℕ, 0 < r → M ∣ r →
      (∑ i, (((-1 : ℤ) ^ F.degree i * (F.multiplicity i : ℤ) : ℤ) : K) *
        (((1 : Kˣ) * ((Units.map iK.toMonoidHom (twoUnit 8)) ^ f) ^ F.weight i : Kˣ) : K) ^ r) =
      (1 : K) ^ r * algebraMap ℚ K
        ((∑ i : Fin 25, Polynomial.C (fourier i 1) * w4Values i).eval
          (((2 ^ f : ℕ) : ℚ) ^ r))) :
    ∃ Fsel : F4RationalGradedFamilyR31.Data N a m D
        (((Units.map iK.toMonoidHom (twoUnit 8)) ^ f) ^ 6) thetaK,
      (∑ i, (-1 : ℤ) ^ Fsel.degree i * (Fsel.multiplicity i : ℤ)) = 3 := by
  let u := (Units.map iK.toMonoidHom (twoUnit 8)) ^ f
  have hq : 2 ≤ 2 ^ f := Nat.le_self_pow hf.ne' 2
  have hu : (u : K) = algebraMap ℚ K ((2 ^ f : ℕ) : ℚ) := by
    change iK (2 : cyclotomicField 8) ^ f = _
    simp only [map_ofNat, Nat.cast_pow, Nat.cast_ofNat, map_pow]
  have hc : (∑ i : Fin 25, Polynomial.C (fourier i 1) * w4Values i).coeff 6 =
      (3 : ℚ) := by
    rw [w4_first_plus_polynomial]
    norm_num
  have hd := selected_signed_degree_eq N a m D 1 u thetaK F
    (∑ i : Fin 25, Polynomial.C (fourier i 1) * w4Values i)
    (2 ^ f) M 1 6 hq hM (by decide) hu (one_pow 1) htrace 3 hc
  have hs : ∃ Fsel : F4RationalGradedFamilyR31.Data N a m D ((1 : Kˣ) * u ^ 6) thetaK,
      (∑ i, (-1 : ℤ) ^ Fsel.degree i * (Fsel.multiplicity i : ℤ)) = 3 :=
    ⟨selectedData N a m D 1 u thetaK F 6, hd⟩
  exact (congrArg (fun mu : Kˣ =>
    ∃ Fsel : F4RationalGradedFamilyR31.Data N a m D mu thetaK,
      (∑ i, (-1 : ℤ) ^ Fsel.degree i * (Fsel.multiplicity i : ℤ)) = 3)
    (one_mul (u ^ 6))).mp hs

/-- The second positive row has the same scalar q to the sixth and signed total one. -/
theorem second_plus_selected_data (hf : 0 < f) (hM : 0 < M)
    (F : FullData N a m D 1 ((Units.map iK.toMonoidHom (twoUnit 8)) ^ f) thetaK)
    (htrace : ∀ r : ℕ, 0 < r → M ∣ r →
      (∑ i, (((-1 : ℤ) ^ F.degree i * (F.multiplicity i : ℤ) : ℤ) : K) *
        (((1 : Kˣ) * ((Units.map iK.toMonoidHom (twoUnit 8)) ^ f) ^ F.weight i : Kˣ) : K) ^ r) =
      (1 : K) ^ r * algebraMap ℚ K
        ((∑ i : Fin 25, Polynomial.C (fourier i 2) * w4Values i).eval
          (((2 ^ f : ℕ) : ℚ) ^ r))) :
    ∃ Fsel : F4RationalGradedFamilyR31.Data N a m D
        (((Units.map iK.toMonoidHom (twoUnit 8)) ^ f) ^ 6) thetaK,
      (∑ i, (-1 : ℤ) ^ Fsel.degree i * (Fsel.multiplicity i : ℤ)) = 1 := by
  let u := (Units.map iK.toMonoidHom (twoUnit 8)) ^ f
  have hq : 2 ≤ 2 ^ f := Nat.le_self_pow hf.ne' 2
  have hu : (u : K) = algebraMap ℚ K ((2 ^ f : ℕ) : ℚ) := by
    change iK (2 : cyclotomicField 8) ^ f = _
    simp only [map_ofNat, Nat.cast_pow, Nat.cast_ofNat, map_pow]
  have hc : (∑ i : Fin 25, Polynomial.C (fourier i 2) * w4Values i).coeff 6 =
      (1 : ℚ) := by
    rw [w4_second_plus_polynomial]
    exact Polynomial.coeff_X_pow_self 6
  have hd := selected_signed_degree_eq N a m D 1 u thetaK F
    (∑ i : Fin 25, Polynomial.C (fourier i 2) * w4Values i)
    (2 ^ f) M 1 6 hq hM (by decide) hu (one_pow 1) htrace 1 hc
  have hs : ∃ Fsel : F4RationalGradedFamilyR31.Data N a m D ((1 : Kˣ) * u ^ 6) thetaK,
      (∑ i, (-1 : ℤ) ^ Fsel.degree i * (Fsel.multiplicity i : ℤ)) = 1 :=
    ⟨selectedData N a m D 1 u thetaK F 6, hd⟩
  exact (congrArg (fun mu : Kˣ =>
    ∃ Fsel : F4RationalGradedFamilyR31.Data N a m D mu thetaK,
      (∑ i, (-1 : ℤ) ^ Fsel.degree i * (Fsel.multiplicity i : ℤ)) = 1)
    (one_mul (u ^ 6))).mp hs

#check minus_selected_data
#check first_plus_selected_data
#check second_plus_selected_data

end Feit.F4NativePolynomialFamilySelectionR32
