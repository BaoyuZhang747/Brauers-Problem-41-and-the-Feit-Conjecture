import Feit.SignedHermitianStringCoefficientsR2

/-! Actual coefficient ratios for the signed Hermitian string forms. The
ratio tau(c_d)/c_d descends to the finite base field, and finite-field norm
surjectivity constructs a nonzero lift. No fixed-form or norm-solvability
premise is imposed, in any characteristic. -/

noncomputable section
namespace Feit.SignedHermitianCoefficientRatiosR3
open QuadraticFiniteFieldTraceOneR2 QuadraticFrobeniusDescentR2
open SignedHermitianStringCoefficientsR2

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K = 2)

theorem quadratic_norm_formula (x : K) :
    algebraMap F K (Algebra.norm F x) = sigma F K hquad x * x := by
  let : Finite K := finite_extension F K hquad
  rw [FiniteField.algebraMap_norm_eq_pow_sum F K x, hquad]
  simp [Finset.sum_range_succ, pow_add, sigma_apply, mul_comm]

/-- Every nonzero actual fixed scalar is a norm of an actual unit. -/
theorem exists_norm_unit (c : K) (hc : c ≠ 0)
    (hfixed : sigma F K hquad c = c) :
    ∃ b : Kˣ, sigma F K hquad (b : K) * (b : K) = c := by
  let : Finite K := finite_extension F K hquad
  obtain ⟨a, ha⟩ := fixed_mem_range F K hquad c hfixed
  have ha0 : a ≠ 0 := by
    intro hz
    exact hc (ha.symm.trans (by rw [hz, map_zero]))
  obtain ⟨b, hb⟩ := FiniteField.unitsMap_norm_surjective F K (Units.mk0 a ha0)
  refine ⟨b, ?_⟩
  rw [← quadratic_norm_formula F K hquad]
  have hn : Algebra.norm F (b : K) = a := congrArg Units.val hb
  rw [hn, ha]

variable (τ : K ≃+* K)

theorem sigma_commute (x : K) :
    sigma F K hquad (τ x) = τ (sigma F K hquad x) := by
  simp only [sigma_apply, map_pow]

def lengthRatio (d : ℕ) : K :=
  τ (lengthCoefficient F K hquad d) / lengthCoefficient F K hquad d

theorem lengthRatio_ne_zero (d : ℕ) : lengthRatio F K hquad τ d ≠ 0 := by
  apply div_ne_zero _ (lengthCoefficient_ne_zero F K hquad d)
  simpa only [map_zero] using τ.injective.ne (lengthCoefficient_ne_zero F K hquad d)

theorem lengthRatio_fixed (d : ℕ) :
    sigma F K hquad (lengthRatio F K hquad τ d) = lengthRatio F K hquad τ d := by
  by_cases he : Even d
  · simp only [lengthRatio, lengthCoefficient, if_pos he, map_div₀,
      sigma_commute, skewCoefficient_sigma, map_neg]
    ring
  · simp [lengthRatio, lengthCoefficient, he]

theorem lengthRatio_mem_base (d : ℕ) :
    lengthRatio F K hquad τ d ∈ Set.range (algebraMap F K) :=
  fixed_mem_range F K hquad _ (lengthRatio_fixed F K hquad τ d)

/-- A chosen norm lift of the proved rational coefficient ratio. -/
def lengthScale (d : ℕ) : Kˣ :=
  (exists_norm_unit F K hquad (lengthRatio F K hquad τ d)
    (lengthRatio_ne_zero F K hquad τ d) (lengthRatio_fixed F K hquad τ d)).choose

theorem lengthScale_norm (d : ℕ) :
    sigma F K hquad (lengthScale F K hquad τ d : K) *
      (lengthScale F K hquad τ d : K) = lengthRatio F K hquad τ d :=
  (exists_norm_unit F K hquad (lengthRatio F K hquad τ d)
    (lengthRatio_ne_zero F K hquad τ d) (lengthRatio_fixed F K hquad τ d)).choose_spec

theorem entryCoefficient_scale (d : ℕ) (i : Fin d) :
    sigma F K hquad (lengthScale F K hquad τ d : K) *
      entryCoefficient F K hquad d i * (lengthScale F K hquad τ d : K) =
        τ (entryCoefficient F K hquad d i) := by
  rw [mul_right_comm, lengthScale_norm, lengthRatio, entryCoefficient]
  simp only [map_mul, map_pow, map_neg, map_one]
  field_simp [lengthCoefficient_ne_zero F K hquad d]

end Feit.SignedHermitianCoefficientRatiosR3
