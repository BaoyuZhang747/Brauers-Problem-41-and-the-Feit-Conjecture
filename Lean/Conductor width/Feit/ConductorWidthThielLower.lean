import Feit.ConductorWidthThielAction
import Feit.ConductorWidthThielCoordinates

/-! The literal Thiel character needs at least one field-generating value
per odd prime-power factor. The obstruction is its proved faithful binary
Galois action, not a field-width hypothesis. -/

noncomputable section
open scoped Classical BigOperators
namespace Feit.ConductorWidth.Thiel

theorem inversion_finrank_le_fieldWidth (m : ℕ) [NeZero m] :
    Module.finrank (ZMod 2) (TwoTorsionSpace ((ZMod m)ˣ)) ≤
      fieldWidth (ordinary m).character := by
  choose ε hε using ordinary_value_sign_eigenvector m
  exact finrank_le_fieldWidth (ordinary m).character (ordinaryPowerAction m)
    (ordinaryPowerAction_injective m) (fun g => signLinear m (ε g)) hε

variable {I : Type*} [Fintype I] (n : I → ℕ)
  (hcop : Pairwise (fun i j => Nat.Coprime (n i) (n j)))
  (hpp : ∀ i, IsPrimePow (n i)) (hodd : ∀ i, Odd (n i))

include hcop hpp hodd

theorem inversion_finrank :
    Module.finrank (ZMod 2) (TwoTorsionSpace ((ZMod (∏ i, n i))ˣ)) =
      Fintype.card I := by
  letI : NeZero (∏ i, n i) := ⟨Finset.prod_ne_zero_iff.mpr (fun i _ => (hpp i).ne_zero)⟩
  apply pow_right_injective₀ (by decide : 0 < (2 : ℕ)) (by decide : (2 : ℕ) ≠ 1)
  change 2 ^ Module.finrank (ZMod 2) (TwoTorsionSpace ((ZMod (∏ i, n i))ˣ)) =
    2 ^ Fintype.card I
  rw [← inversionGroup_card n hcop hpp hodd]
  symm
  calc
    Nat.card (Index (∏ i, n i)) =
        Nat.card (TwoTorsionSpace ((ZMod (∏ i, n i))ˣ)) := rfl
    _ = _ := by
      letI := Fintype.ofFinite (TwoTorsionSpace ((ZMod (∏ i, n i))ˣ))
      rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]

/-- The lower half of Thiel's literal `v = d` comparison. -/
theorem ordinary_fieldWidth_lower :
    letI : NeZero (∏ i, n i) := ⟨Finset.prod_ne_zero_iff.mpr (fun i _ => (hpp i).ne_zero)⟩
    Fintype.card I ≤ fieldWidth (ordinary (∏ i, n i)).character := by
  letI : NeZero (∏ i, n i) := ⟨Finset.prod_ne_zero_iff.mpr (fun i _ => (hpp i).ne_zero)⟩
  rw [← inversion_finrank n hcop hpp hodd]
  exact inversion_finrank_le_fieldWidth _

end Feit.ConductorWidth.Thiel
