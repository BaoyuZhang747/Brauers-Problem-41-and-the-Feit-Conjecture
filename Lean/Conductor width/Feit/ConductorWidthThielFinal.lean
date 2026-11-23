import Feit.ConductorWidthThielUpper
import Feit.ConductorWidthThielLower
import Feit.ConductorWidthThielImage

/-! The width comparison for Thiel's literal matrix group and character.
The only inputs are the stated arithmetic conditions on the prime powers. -/
noncomputable section
open scoped Classical BigOperators Function
namespace Feit.ConductorWidth.Thiel

/-- For `d ≥ 2` pairwise coprime odd prime powers, the actual Thiel character
has the full cyclotomic character field, field width `d`, and conductor width `1`.
The field-generating coordinate values and conductor-generating full-sign value
are the explicit elements already constructed in this group. -/
theorem original_width_comparison {d : ℕ} (hd : 2 ≤ d) (n : Fin d → ℕ)
    (hcop : Pairwise (Nat.Coprime on n))
    (hpp : ∀ i, IsPrimePow (n i)) (hodd : ∀ i, Odd (n i)) :
    letI : NeZero (∏ i, n i) :=
      ⟨Finset.prod_ne_zero_iff.mpr (fun i _ => (hpp i).ne_zero)⟩
    characterField (ordinary (∏ i, n i)).character = cyclotomicField (∏ i, n i) ∧
    characterConductor (ordinary (∏ i, n i)).character = ∏ i, n i ∧
    fieldWidth (ordinary (∏ i, n i)).character = d ∧
    width (ordinary (∏ i, n i)).character = 1 ∧
    (∀ i, valueField (ordinary (∏ j, n j)).character
      (coordinateElement n hcop hpp hodd i) = cyclotomicField (n i)) ∧
    conductor (valueField (ordinary (∏ i, n i)).character
      (fullSignElement n hcop hpp hodd)) = ∏ i, n i := by
  letI : NeZero (∏ i, n i) :=
    ⟨Finset.prod_ne_zero_iff.mpr (fun i _ => (hpp i).ne_zero)⟩
  refine ⟨ordinary_characterField _, ordinary_conductor n hodd, ?_,
    ordinary_width_one n hcop hpp hodd (by omega),
    coordinate_value_field n hcop hpp hodd,
    full_sign_value_conductor n hcop hpp hodd⟩
  apply le_antisymm (ordinary_fieldWidth_upper n hcop hpp hodd)
  simpa using ordinary_fieldWidth_lower n hcop hpp hodd

end Feit.ConductorWidth.Thiel
