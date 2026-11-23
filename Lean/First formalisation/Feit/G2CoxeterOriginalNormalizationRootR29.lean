import Feit.G2PrincipalParityResponseR28

/-! The existing negative-three root, in the actual cyclotomic coefficient
field and then under the prescribed local embedding. No new root is chosen. -/
noncomputable section
namespace Feit.G2CoxeterOriginalNormalizationRootR29

set_option Elab.async false

open G2FixedSixCharacterR26 G2PrincipalParityResponseR28

theorem negativeThreeRoot_mem : negativeThreeRoot ∈ cyclotomicField 3 := by
  change 2 * (zeta3 : ℂ) + 1 ∈ cyclotomicField 3
  exact (cyclotomicField 3).add_mem
    ((cyclotomicField 3).mul_mem ((cyclotomicField 3).natCast_mem 2)
      (mem_cyclotomicField_of_pow_eq_one zeta3_primitive.pow_eq_one))
    (cyclotomicField 3).one_mem

def sourceRoot : (cyclotomicField 3)ˣ :=
  Units.mk0 ⟨negativeThreeRoot, negativeThreeRoot_mem⟩ (by
    intro h
    exact negativeThreeRoot_ne_zero (congrArg Subtype.val h))

theorem sourceRoot_value :
    (((sourceRoot : (cyclotomicField 3)ˣ) : cyclotomicField 3) : ℂ) =
      negativeThreeRoot := rfl

theorem sourceRoot_square : (sourceRoot : cyclotomicField 3) ^ 2 = -3 := by
  apply Subtype.ext
  exact negativeThreeRoot_square

variable {Kv : Type*} [Field Kv] [Algebra ℚ Kv]

def localRoot (iK : cyclotomicField 3 →ₐ[ℚ] Kv) : Kvˣ :=
  Units.map iK.toMonoidHom sourceRoot

theorem localRoot_square (iK : cyclotomicField 3 →ₐ[ℚ] Kv) :
    (localRoot iK : Kv) ^ 2 = -3 := by
  change (iK (sourceRoot : cyclotomicField 3)) ^ 2 = -3
  rw [← map_pow, sourceRoot_square, map_neg, map_ofNat]

#check negativeThreeRoot_mem
#check sourceRoot
#check sourceRoot_value
#check sourceRoot_square
#check localRoot
#check localRoot_square

end Feit.G2CoxeterOriginalNormalizationRootR29
