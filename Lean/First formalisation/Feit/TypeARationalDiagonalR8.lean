import Feit.TypeADiagonalPeriodR8
import Feit.RationalLatticeDenominatorR8
import Feit.SignedPrimeTorusDenominatorR8

/-! Literal rationalization and difference inverses of the actual type-A
diagonal character/cocharacter maps. The signed prime-power denominator
and its integral numerator are derived from the actual finite permutation.
No rational Frobenius map, inverse or pairing comparison is supplied. -/
noncomputable section
open scoped TensorProduct BigOperators
namespace Feit.TypeARationalDiagonalR8
open TypeADiagonalLatticesR8 TypeADiagonalFrobeniusR8 TypeADiagonalPeriodR8
open RationalLatticeOperatorsR8
variable (I : Type*) [Fintype I] [DecidableEq I]

abbrev CharacterSpace := RationalSpace (Character I)
abbrev CocharacterSpace := RationalSpace (Cocharacter I)

def rationalPairing : CharacterSpace I→ₗ[ℚ]CocharacterSpace I→ₗ[ℚ]ℚ :=
  RationalLatticePairingR8.pairing (Character I) (Cocharacter I) (pairing I)

theorem pairing_integral (x : Character I) (y : Cocharacter I) :
    rationalPairing I (integral (Character I) x) (integral (Cocharacter I) y)=
      (pairing I x y:ℚ) :=
  RationalLatticePairingR8.pairing_integral (Character I) (Cocharacter I) (pairing I) x y

theorem character_embedding_injective (i₀ : I) :
    Function.Injective (integral (Character I)) :=
  RationalLatticePairingR8.integral_injective_left (Character I) (Cocharacter I)
    (pairing I) (pairing_injective I i₀)

variable (e : Equiv.Perm I) (Q : ℤ)

def characterExtension : Module.End ℚ (CharacterSpace I) :=
  extension (Character I) (Character I) (characterPullback I e Q)

def cocharacterExtension : Module.End ℚ (CocharacterSpace I) :=
  extension (Cocharacter I) (Cocharacter I) (cocharacterPush I e Q)

theorem rational_adjoint (x : CharacterSpace I) (y : CocharacterSpace I) :
    rationalPairing I (characterExtension I e Q x) y=
      rationalPairing I x (cocharacterExtension I e Q y) :=
  RationalLatticePairingR8.extension_adjoint (Character I) (Cocharacter I) (pairing I)
    (characterPullback I e Q) (cocharacterPush I e Q) (pairing_adjoint I e Q) x y

theorem character_period :
    (characterExtension I e Q)^(orderOf e)=
      ((Q^(orderOf e):ℤ):ℚ) • (1:Module.End ℚ (CharacterSpace I)) :=
  extension_scalar_period (Character I) (characterPullback I e Q) (orderOf e)
    (Q^(orderOf e)) (character_order_period I e Q)

theorem cocharacter_period :
    (cocharacterExtension I e Q)^(orderOf e)=
      ((Q^(orderOf e):ℤ):ℚ) • (1:Module.End ℚ (CocharacterSpace I)) :=
  extension_scalar_period (Cocharacter I) (cocharacterPush I e Q) (orderOf e)
    (Q^(orderOf e)) (cocharacter_order_period I e Q)

section PrimePower
variable (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : 0<k) (b : Bool)
local notation "q" => SignedPrimeTorusDenominatorR8.signedPrimePower p k b

include hk

theorem scalar_ne_one : ((q^(orderOf e):ℤ):ℚ)≠1 := by
  simpa only [Int.cast_pow] using
    SignedPrimeTorusDenominatorR8.rational_power_ne_one p k (orderOf e) hk (orderOf_pos e) b

def characterDifference : CharacterSpace I≃ₗ[ℚ]CharacterSpace I :=
  differenceEquiv (Character I) (characterPullback I e q) (orderOf e) (q^(orderOf e))
    (scalar_ne_one I e p k hk b) (character_order_period I e q)

def cocharacterDifference : CocharacterSpace I≃ₗ[ℚ]CocharacterSpace I :=
  differenceEquiv (Cocharacter I) (cocharacterPush I e q) (orderOf e) (q^(orderOf e))
    (scalar_ne_one I e p k hk b) (cocharacter_order_period I e q)

theorem characterDifference_integral (x : Character I) :
    characterDifference I e p k hk b (integral (Character I) x)=
      integral (Character I) ((characterEnd I e q-1) x) :=
  differenceEquiv_integral (Character I) (characterPullback I e q) (orderOf e)
    (q^(orderOf e)) (scalar_ne_one I e p k hk b) (character_order_period I e q) x

theorem cocharacterDifference_integral (y : Cocharacter I) :
    cocharacterDifference I e p k hk b (integral (Cocharacter I) y)=
      integral (Cocharacter I) ((cocharacterEnd I e q-1) y) :=
  differenceEquiv_integral (Cocharacter I) (cocharacterPush I e q) (orderOf e)
    (q^(orderOf e)) (scalar_ne_one I e p k hk b) (cocharacter_order_period I e q) y

theorem inverse_pairing_numerator (x : Character I) (y : Cocharacter I) :
    rationalPairing I ((characterDifference I e p k hk b).symm
      (integral (Character I) x)) (integral (Cocharacter I) y)=
      (pairing I (RationalLatticeDenominatorR8.numerator (Character I)
        (characterPullback I e q) (orderOf e) x) y:ℚ)/(((q^(orderOf e):ℤ):ℚ)-1) :=
  RationalLatticeDenominatorR8.pairing_inverse_integral (Character I) (Cocharacter I)
    (characterPullback I e q) (orderOf e) (q^(orderOf e))
    (scalar_ne_one I e p k hk b) (character_order_period I e q) (pairing I) x y

theorem denominator_coprime : (q^(orderOf e)-1).natAbs.Coprime p :=
  SignedPrimeTorusDenominatorR8.denominator_coprime p k (orderOf e) hk (orderOf_pos e) b

end PrimePower
end Feit.TypeARationalDiagonalR8
