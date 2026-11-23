import Feit.ConductorWidthGaussDescent
import Feit.ConductorWidthUnitaryGroup

/-! A fixed actual generator of Q(sqrt(-q)) and the precise outer-value
descent target for the manuscript parameters. Galois covariance of the
outer values remains a separate representation-theoretic obligation. -/
noncomputable section
open scoped Classical
namespace Feit.ConductorWidthUnitary
open ConductorWidth ConductorWidth.Monomial FiniteAdditiveCharacterFieldR2
variable (q : ℕ) [Fact q.Prime]

theorem unitary_primeCharacter_primitive : (primeCharacter q).IsPrimitive := by
  apply AddChar.IsPrimitive.of_ne_one
  intro h
  have he := congrArg (fun ψ : AddChar (ZMod q) ℂ => ψ 1) h
  rw [primeCharacter_one, AddChar.one_apply] at he
  exact (root_primitive q).ne_one (Fact.out : q.Prime).one_lt he

def gaussRoot : ℂ := quadraticGauss q (primeCharacter q)

theorem admissible_mod_four (hq : Admissible q) : q % 4 = 3 := by
  rcases hq with rfl | hq
  · decide
  · omega

theorem gaussRoot_ne_zero (hq : Admissible q) : gaussRoot q ≠ 0 :=
  quadraticGauss_ne_zero q (by have := admissible_ge_three hq; omega)
    (primeCharacter q) (unitary_primeCharacter_primitive q)

theorem gaussRoot_square (hq : Admissible q) : gaussRoot q ^ 2 = -(q : ℂ) := by
  have hn : ¬ IsSquare (-1 : ZMod q) := by
    rw [FiniteField.isSquare_neg_one_iff, ZMod.card, admissible_mod_four q hq]
    simp
  have hc : quadraticChar (ZMod q) (-1) = -1 :=
    quadraticChar_neg_one_iff_not_isSquare.mpr hn
  rw [gaussRoot, quadraticGauss_sq q (by have := admissible_ge_three hq; omega)
    (primeCharacter q) (unitary_primeCharacter_primitive q), hc]
  simp

theorem gaussRoot_mem_cyclotomic : gaussRoot q ∈ cyclotomicField q :=
  quadraticGauss_mem_cyclotomic q (primeCharacter q)

theorem gaussRoot_not_rational (hq : Admissible q) :
    gaussRoot q ∉ (⊥ : IntermediateField ℚ ℂ) :=
  quadraticGauss_not_mem_bot q (by have := admissible_ge_three hq; omega)
    (primeCharacter q) (unitary_primeCharacter_primitive q)

theorem imaginary_root_square :
    (Complex.I * (Real.sqrt (q : ℝ) : ℂ)) ^ 2 = -(q : ℂ) := by
  rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg q)]
  simp

theorem gaussRoot_eq_sqrt_or_neg (hq : Admissible q) :
    gaussRoot q = Complex.I * (Real.sqrt (q : ℝ) : ℂ) ∨
      gaussRoot q = -(Complex.I * (Real.sqrt (q : ℝ) : ℂ)) := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [gaussRoot_square q hq, imaginary_root_square q]

theorem outer_value_of_quadratic_covariance (hq : Admissible q)
    (x : ℂ) (hx : x ∈ cyclotomicClosure)
    (hcov : ∀ τ : ℂ ≃+* ℂ, ∃ a : (ZMod q)ˣ,
      (∀ z : ZMod q, τ (primeCharacter q z) = primeCharacter q ((a : ZMod q) * z)) ∧
      τ x = (quadraticChar (ZMod q) a : ℂ) * x) :
    ∃ r : ℚ, x = (r : ℂ) * (Complex.I * (Real.sqrt (q : ℝ) : ℂ)) := by
  obtain ⟨r, hr⟩ := rational_gauss_multiple_of_covariance q
    (by have := admissible_ge_three hq; omega)
    (primeCharacter q) (unitary_primeCharacter_primitive q) x hx hcov
  change x = (r : ℂ) * gaussRoot q at hr
  rcases gaussRoot_eq_sqrt_or_neg q hq with h | h
  · exact ⟨r, by rw [hr, h]⟩
  · exact ⟨-r, by rw [hr, h]; push_cast; ring⟩

end Feit.ConductorWidthUnitary
