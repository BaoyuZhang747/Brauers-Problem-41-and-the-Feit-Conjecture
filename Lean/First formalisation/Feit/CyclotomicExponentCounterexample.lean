import Feit.FiniteCyclotomicExponentTests

/-! A narrow check of the modulus convention in finite_cyclic.tex 95--99.
A root of unity lying in Q_m need not be an m-th root. For m=3,
r=-zeta_3 lies in Q_3 but the automorphism indexed by 2 does not send
r to r^2. This does not invalidate the criterion with a larger valid modulus. -/

noncomputable section
namespace Feit.CyclotomicExponentCounterexample

def zeta : cyclotomicField 3 := IsCyclotomicExtension.zeta 3 ℚ (cyclotomicField 3)
def root : cyclotomicField 3 := -zeta
def residue : (ZMod 3)ˣ := Units.mk0 2 (by decide)

theorem zeta_cube : zeta ^ 3 = 1 :=
  (IsCyclotomicExtension.zeta_spec 3 ℚ (cyclotomicField 3)).pow_eq_one

theorem root_sixth : root ^ 6 = 1 := by
  change (-zeta) ^ 6 = 1
  have hp : zeta ^ 6 = 1 := by
    rw [show (6 : ℕ) = 3 * 2 by decide, pow_mul, zeta_cube, one_pow]
  rw [neg_pow, hp]
  norm_num

theorem root_not_third : root ^ 3 ≠ 1 := by
  change (-zeta) ^ 3 ≠ 1
  rw [neg_pow, zeta_cube]
  norm_num

theorem indexed_action :
    FiniteCyclotomicExponentTests.automorphism 3 residue root = -(zeta ^ 2) := by
  rw [root, map_neg]
  exact congrArg Neg.neg (FiniteCyclotomicExponentTests.automorphism_zeta 3 residue)

theorem indexed_action_ne_power :
    FiniteCyclotomicExponentTests.automorphism 3 residue root ≠ root ^ 2 := by
  rw [indexed_action, root, neg_sq]
  intro he
  exact (pow_ne_zero 2
    ((IsCyclotomicExtension.zeta_spec 3 ℚ (cyclotomicField 3)).ne_zero (by decide)))
      (CharZero.neg_eq_self_iff.mp he)

end Feit.CyclotomicExponentCounterexample
