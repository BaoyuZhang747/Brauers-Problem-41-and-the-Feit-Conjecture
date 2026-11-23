import Feit.F4SqrtTwoCyclotomicFieldR29
import Feit.CyclotomicParityNormalization

/-! The actual coefficient units for the seven F4 Coxeter rows. These are
paper-specific consequences of the retained cyclotomic membership proofs;
no new root, cohomology object, character or normalization input is supplied. -/
noncomputable section
set_option Elab.async false
namespace Feit.F4CoxeterCoefficientRowsR30

def twoUnit (n : ℕ) : (cyclotomicField n)ˣ := Units.mk0 2 (by norm_num)

def eighthRoot : (cyclotomicField 8)ˣ :=
  Units.mk0 ⟨(Real.sqrt 2 : ℂ), F4SqrtTwoCyclotomicFieldR29.sqrt_two_mem⟩ (by
    intro h
    have hc : (Real.sqrt 2 : ℂ) = 0 := congrArg Subtype.val h
    exact (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))
      (Complex.ofReal_eq_zero.mp hc))

theorem eighthRoot_value :
    (((eighthRoot : (cyclotomicField 8)ˣ) : cyclotomicField 8) : ℂ) =
      (Real.sqrt 2 : ℂ) := rfl

theorem eighthRoot_square : eighthRoot ^ 2 = twoUnit 8 := by
  apply Units.ext
  apply Subtype.ext
  change (Real.sqrt (2 : ℝ) : ℂ) ^ 2 = 2
  exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

theorem eighth_I_mem : Complex.I ∈ cyclotomicField 8 :=
  I_mem_cyclotomicField_of_four_dvd (by decide)

theorem twelfth_I_mem : Complex.I ∈ cyclotomicField 12 :=
  I_mem_cyclotomicField_of_four_dvd (by decide)

def twelfthFactor : (cyclotomicField 12)ˣ := twoUnit 12

theorem twelfthFactor_value :
    (((twelfthFactor : (cyclotomicField 12)ˣ) : cyclotomicField 12) : ℂ) = 2 := rfl

/-- The four nonreal cuspidal rows use q squared over the same K12. -/
theorem twelfth_eigenvalue (xi : (cyclotomicField 12)ˣ) (f : ℕ) :
    xi * ((twelfthFactor ^ 2) ^ f) = xi * ((twoUnit 12 ^ f) ^ 2) := by
  apply congrArg (fun x => xi * x)
  change ((twoUnit 12) ^ 2) ^ f = ((twoUnit 12) ^ f) ^ 2
  simp only [← pow_mul]
  congr 1
  ring

/-- The three B2 rows use the same sqrt2 unit to the literal j. -/
theorem eighth_eigenvalue (xi : (cyclotomicField 8)ˣ) (f j : ℕ) :
    xi * (((eighthRoot ^ j) ^ 2) ^ f) = xi * ((twoUnit 8 ^ f) ^ j) := by
  apply congrArg (fun x => xi * x)
  calc
    ((eighthRoot ^ j) ^ 2) ^ f = (eighthRoot ^ 2) ^ (f * j) := by
      simp only [← pow_mul]
      congr 1
      ring
    _ = ((twoUnit 8) ^ f) ^ j := by rw [eighthRoot_square, pow_mul]

#check twoUnit
#check eighthRoot
#check eighthRoot_value
#check eighthRoot_square
#check eighth_I_mem
#check twelfth_I_mem
#check twelfthFactor
#check twelfthFactor_value
#check twelfth_eigenvalue
#check eighth_eigenvalue

end Feit.F4CoxeterCoefficientRowsR30
