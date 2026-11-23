import Feit.RationalLatticePairingR8
import Feit.LatticeFractionalPairingR8

/-! The fractional pairing on the literal integral difference cokernels.
The rational spaces, pairing, adjoint operators and difference inverse are
constructed from the integer data. Values lie in Q/Z. Recognition as a
prime-to-p roots-of-unity pairing is deliberately a separate assertion. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.RationalLatticeFractionalRealizationR8
open RationalLatticeOperatorsR8 RationalLatticePairingR8

abbrev Fractional := ℚ ⧸ (Int.castAddHom ℚ).range

def evaluate : ℚ →+ Fractional := QuotientAddGroup.mk' (Int.castAddHom ℚ).range

@[simp] theorem evaluate_int (z : ℤ) : evaluate (z : ℚ)=0 :=
  (QuotientAddGroup.eq_zero_iff _).mpr ⟨z,rfl⟩

variable (X Y : Type*) [AddCommGroup X] [AddCommGroup Y]
variable (p : X →+ Y →+ ℤ) (f : AddMonoid.End X) (g : AddMonoid.End Y)
  (m : ℕ) (c : ℤ) (hc : (c : ℚ)≠1) (hperiod : f^m=c • (1 : AddMonoid.End X))
  (hadj : ∀x y,p (f x) y=p x (g y))

def quotientPair : (X ⧸ (f-1).range) →+ (Y ⧸ (g-1).range) →+ Fractional :=
  LatticeFractionalPairingR8.quotientPair ℚ (RationalSpace X) (RationalSpace Y)
    X Y Fractional (pairing X Y p) evaluate (integral X) (integral Y)
    (extension X X f) (extension Y Y g)
    (f-1 : AddMonoid.End X) (g-1 : AddMonoid.End Y)
    (differenceEquiv X f m c hc hperiod)
    (hD:=fun _=>rfl)
    (hX:=extension_difference X f)
    (hY:=extension_difference Y g)
    (hAdj:=extension_adjoint X Y p f g hadj)
    (hIntegral:=by intro x y; rw [pairing_integral,evaluate_int])

theorem quotientPair_mk (x : X) (y : Y) :
    quotientPair X Y p f g m c hc hperiod hadj
      (QuotientAddGroup.mk' (f-1).range x) (QuotientAddGroup.mk' (g-1).range y)=
      evaluate (pairing X Y p ((differenceEquiv X f m c hc hperiod).symm
        (integral X x)) (integral Y y)) := rfl

theorem left_relation (x : X) (y : Y) :
    evaluate (pairing X Y p ((differenceEquiv X f m c hc hperiod).symm
      (integral X ((f-1) x))) (integral Y y))=0 := by
  rw [inverse_integral_difference,pairing_integral,evaluate_int]

include hadj in
theorem right_relation (x : X) (y : Y) :
    evaluate (pairing X Y p ((differenceEquiv X f m c hc hperiod).symm
      (integral X x)) (integral Y ((g-1) y)))=0 := by
  exact LatticeFractionalPairingR8.right_relation ℚ (RationalSpace X) (RationalSpace Y)
    X Y Fractional (pairing X Y p) evaluate (integral X) (integral Y)
    (extension X X f) (extension Y Y g) (g-1 : AddMonoid.End Y)
    (differenceEquiv X f m c hc hperiod) (fun _=>rfl)
    (extension_difference Y g) (extension_adjoint X Y p f g hadj)
    (by intro a b; rw [pairing_integral,evaluate_int]) x y

end Feit.RationalLatticeFractionalRealizationR8
