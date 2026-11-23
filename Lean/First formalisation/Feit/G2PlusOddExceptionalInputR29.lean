import Feit.CyclicJoiningFixedFieldR29
import Feit.G2OriginalScalarInertiaR28
import Feit.G2PrincipalParityResponseR28

/-! The published odd-field exceptional-involution extension input.
Its original G2[1] interpretation is separate from this generalized
predicate; it does not supply an extension over the full outer group. -/
noncomputable section
namespace Feit.G2PlusOddExceptionalInputR29

set_option Elab.async false

open EndomorphismFixedPeriodR11 CyclicAutomorphismAmbient

variable {X : Type*} [Group X] (sigma : X →* X) (f : ℕ) (hr : 0 < 2 * f)
  [Finite (fixed sigma (2 * f))] (chi : Irr (fixed sigma (2 * f)))

/-- Dudas–Malle Proposition 4.1(b), on the prescribed involution preimage. -/
def Input : Prop :=
  let phi := automorphism sigma (2 * f) hr
  Odd f → ∃ X2 : CharacterExtensions.OnPreimage (normal phi)
    (normalCharacter phi chi) (Subgroup.zpowers ((generator phi) ^ f)),
    X2.val.field ≤ IntermediateField.adjoin ℚ
      {G2PrincipalParityResponseR28.negativeThreeRoot}

#check Input

end Feit.G2PlusOddExceptionalInputR29
