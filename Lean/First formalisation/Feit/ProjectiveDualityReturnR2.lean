import Feit.ProjectiveMatrixDualityR2

/-!
# The exact coefficient return of the duality cochain

Schur's lemma on the actual irreducible normal representation compares the
two intertwining matrices. Thus the scalar cochain equation is derived,
without a scalar-compatibility assumption or an involution hypothesis on d.
Source: round08 `parts/duality_return.tex`, lines 60--80.
-/

noncomputable section
namespace Feit.ProjectiveMatrixDuality

open ProjectiveCochains

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

theorem conj_comp (A B M : (Matrix ι ι K)ˣ) :
    MulAut.conj A (MulAut.conj B M) = MulAut.conj (A * B) M := by
  simp [MulAut.conj_apply, mul_assoc]

theorem coefficient_conj (σ : K ≃+* K) (T M : (Matrix ι ι K)ˣ) :
    coefficient σ (MulAut.conj T M) =
      MulAut.conj (coefficient σ T) (coefficient σ M) := by
  simp only [MulAut.conj_apply, map_mul, map_inv]

theorem dual_conj (T M : (Matrix ι ι K)ˣ) :
    dual (MulAut.conj T M) = MulAut.conj (dual T) (dual M) := by
  simp only [MulAut.conj_apply, map_mul, map_inv]

/-- The two orders of applying duality and coefficients give this literal
matrix comparison before Schur's lemma removes the conjugators. -/
theorem duality_coefficient_comparison {G J : Type*} [Group G] [Group J]
    (π : G →* J) (d : MulAut G) (hd : ∀ g, π (d g) = π g)
    (P : G → (Matrix ι ι K)ˣ) (c r : J → Kˣ)
    (σ : K ≃+* K) (T S : (Matrix ι ι K)ˣ)
    (hT : ∀ g, P (d g) = scalar (c (π g)) * MulAut.conj T (dual (P g)))
    (hS : ∀ g, coefficient σ (P g) = scalar (r (π g)) * MulAut.conj S (P g))
    (g : G) :
    scalar (unitAction σ (c (π g)) * (r (π g))⁻¹) *
        MulAut.conj (coefficient σ T * dual S) (dual (P g)) =
      scalar (r (π g) * c (π g)) * MulAut.conj (S * T) (dual (P g)) := by
  calc
    _ = coefficient σ (P (d g)) := by
      rw [hT, map_mul (coefficient σ), coefficient_scalar, coefficient_conj, coefficient_dual, hS,
        map_mul dual, dual_scalar, dual_conj, map_mul (MulAut.conj (coefficient σ T)),
        conj_scalar, conj_comp, ← mul_assoc, ← map_mul scalar]
    _ = _ := by
      rw [hS, hd, hT, map_mul (MulAut.conj S), conj_scalar,
        conj_comp, ← mul_assoc, ← map_mul scalar]

section Schur

variable {N : Type*} [Group N]

/-- Actual coordinate matrices of an ordinary representation. -/
def representationMatrix (ρ : Representation ℂ N (ι → ℂ)) :
    N →* (Matrix ι ι ℂ)ˣ :=
  (Units.map LinearMap.toMatrixAlgEquiv'.toMonoidHom).comp ρ.asGroupHom

@[simp] theorem representationMatrix_coe (ρ : Representation ℂ N (ι → ℂ)) (n : N) :
    (representationMatrix ρ n : Matrix ι ι ℂ) = LinearMap.toMatrixAlgEquiv' (ρ n) := rfl

/-- Equal conjugations on an irreducible normal representation are equal
on every matrix, by the scalar conclusion of Schur's lemma. -/
theorem conjugations_eq_of_irreducible [Nonempty ι]
    (ρ : Representation ℂ N (ι → ℂ)) [Representation.IsIrreducible ρ]
    (A B : (Matrix ι ι ℂ)ˣ)
    (h : ∀ n, MulAut.conj A (representationMatrix ρ n) =
      MulAut.conj B (representationMatrix ρ n))
    (M : (Matrix ι ι ℂ)ˣ) : MulAut.conj A M = MulAut.conj B M := by
  have hc : ∀ n, (B⁻¹ * A) * representationMatrix ρ n =
      representationMatrix ρ n * (B⁻¹ * A) := by
    intro n
    have hh := congrArg (fun z => B⁻¹ * z * A) (h n)
    simpa only [MulAut.conj_apply, mul_assoc, inv_mul_cancel_left,
      inv_mul_cancel, mul_one] using hh
  obtain ⟨a, ha⟩ := Feit.scalar_matrix_of_commutes ρ (B⁻¹ * A : (Matrix ι ι ℂ)ˣ)
    (fun n => by simpa only [Units.val_mul, representationMatrix_coe]
      using congrArg Units.val (hc n))
  have ha0 : a ≠ 0 := by
    intro hzero
    exact (B⁻¹ * A).ne_zero (by simpa [hzero] using ha)
  have hu : B⁻¹ * A = scalar (ι := ι) (Units.mk0 a ha0) := by
    apply Units.ext
    simpa only [scalar_coe, Units.val_mk0] using ha
  have hA : A = scalar (Units.mk0 a ha0) * B := by
    rw [(scalar_commute (Units.mk0 a ha0) B).eq, ← hu]
    simp only [mul_inv_cancel_left]
  rw [hA, scalar_mul_conj]

/-- The coefficient equation for c follows from the actual normal Schur
comparison. All displayed cochain identities are conclusions. -/
theorem cochain_coefficient_return [Nonempty ι]
    {G J : Type*} [Group G] [Group J]
    (π : G →* J) (hπ : Function.Surjective π) (j : N →* G)
    (hj : ∀ n, π (j n) = 1)
    (ρ : Representation ℂ N (ι → ℂ)) [Representation.IsIrreducible ρ]
    (P : G → (Matrix ι ι ℂ)ˣ) (hP : ∀ n, P (j n) = representationMatrix ρ n)
    (d : MulAut G) (hd : ∀ g, π (d g) = π g)
    (c r : J → ℂˣ) (hc : c 1 = 1) (hr : r 1 = 1)
    (σ : ℂ ≃+* ℂ) (T S : (Matrix ι ι ℂ)ˣ)
    (hT : ∀ g, P (d g) = scalar (c (π g)) * MulAut.conj T (dual (P g)))
    (hS : ∀ g, coefficient σ (P g) = scalar (r (π g)) * MulAut.conj S (P g))
    (q : J) : unitAction σ (c q) / c q = r q ^ 2 := by
  let U := coefficient σ T * dual S
  let V := S * T
  have hcomp := duality_coefficient_comparison π d hd P c r σ T S hT hS
  have hnormal : ∀ n, MulAut.conj (dual U) (representationMatrix ρ n) =
      MulAut.conj (dual V) (representationMatrix ρ n) := by
    intro n
    have hn := hcomp (j n)
    simp only [hj, hc, hr, map_one, inv_one, mul_one, one_mul] at hn
    have hh := congrArg dual hn
    simpa only [dual_conj, dual_dual, hP] using hh
  obtain ⟨g, rfl⟩ := hπ q
  have hconj : MulAut.conj U (dual (P g)) = MulAut.conj V (dual (P g)) := by
    have hh := congrArg dual
      (conjugations_eq_of_irreducible ρ (dual U) (dual V) hnormal (P g))
    simpa only [dual_conj, dual_dual] using hh
  have he := hcomp g
  change scalar (unitAction σ (c (π g)) * (r (π g))⁻¹) *
      MulAut.conj U (dual (P g)) =
    scalar (r (π g) * c (π g)) * MulAut.conj V (dual (P g)) at he
  rw [hconj] at he
  have hu := scalar_injective (mul_right_cancel he)
  have hh : unitAction σ (c (π g)) = r (π g) * c (π g) * r (π g) := by
    have hh := congrArg (fun z => z * r (π g)) hu
    simpa only [mul_assoc, inv_mul_cancel, mul_one] using hh
  rw [hh]
  simp only [div_eq_mul_inv, pow_two]
  calc
    _ = (r (π g) * r (π g)) * (c (π g) * (c (π g))⁻¹) := by ac_rfl
    _ = _ := by simp

end Schur
end Feit.ProjectiveMatrixDuality
