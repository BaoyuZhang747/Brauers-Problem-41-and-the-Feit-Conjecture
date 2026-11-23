import Feit.RationalLatticePairingR8

/-! An explicit integral numerator for the actual rational difference
inverse. The denominator is the signed scalar-period difference c-1;
no parity change or prime-to-p identification is hidden in this formula. -/
noncomputable section
open scoped TensorProduct BigOperators
set_option backward.isDefEq.respectTransparency false
namespace Feit.RationalLatticeDenominatorR8
open RationalLatticeOperatorsR8 RationalLatticePairingR8
variable (X Y : Type*) [AddCommGroup X] [AddCommGroup Y]

def numerator (f : AddMonoid.End X) (m : ℕ) (x : X) : X :=
  ∑i ∈ Finset.range m,(f^i) x

variable (f : AddMonoid.End X) (m : ℕ) (c : ℤ)
  (hc : (c : ℚ)≠1) (hperiod : f^m=c • (1 : AddMonoid.End X))

theorem inverse_integral (x : X) :
    (differenceEquiv X f m c hc hperiod).symm (integral X x)=
      ((c : ℚ)-1)⁻¹ • integral X (numerator X f m x) := by
  change ((c : ℚ)-1)⁻¹ •
    ((∑i ∈ Finset.range m,(extension X X f)^i) (integral X x))=_
  congr 1
  let ev : Module.End ℚ (RationalSpace X) →+ RationalSpace X :=
    { toFun := fun T=>T (integral X x)
      map_zero' := rfl
      map_add' := fun _ _=>rfl }
  calc
    _ = ∑i ∈ Finset.range m,((extension X X f)^i) (integral X x) :=
      map_sum ev _ _
    _ = ∑i ∈ Finset.range m,integral X ((f^i) x) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact extension_pow_tmul X f i 1 x
    _ = integral X (numerator X f m x) := (map_sum (integral X) _ _).symm

theorem pairing_inverse_integral (p : X →+ Y →+ ℤ) (x : X) (y : Y) :
    pairing X Y p ((differenceEquiv X f m c hc hperiod).symm
      (integral X x)) (integral Y y)=
      (p (numerator X f m x) y : ℚ)/((c : ℚ)-1) := by
  rw [inverse_integral,map_smul,LinearMap.smul_apply,pairing_integral]
  change ((c : ℚ)-1)⁻¹*(p (numerator X f m x) y : ℚ)=_
  rw [div_eq_mul_inv,mul_comm]

end Feit.RationalLatticeDenominatorR8
