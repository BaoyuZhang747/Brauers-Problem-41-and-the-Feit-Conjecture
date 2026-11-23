import Feit.ConductorWidthHeisPrimitive
import Feit.ConductorWidthUnitaryHEmbed

/-! The manuscript's actual SU3 degree-q(q-1) primitivity deduction from
normal generation by the explicit embedded central Heisenberg root.
The normal-generation theorem itself is not supplied by this module. -/

noncomputable section
namespace Feit.ConductorWidthUnitary
open ConductorWidthUnitaryHeisenberg

variable (q : ℕ) [Fact q.Prime]

theorem primitive_of_central_root_normal_generation (hq : Admissible q)
    (hgen : Subgroup.normalClosure
      ({inclusion q hq (centralGenerator q).val} : Set (SU3 q)) = ⊤)
    (χ : OrdinaryIrreducibleCharacter (SU3 q))
    (hdegree : χ.degree = q * (q - 1)) : χ.IsPrimitive := by
  apply primitive_of_degree_lt_sq_and_normal_generation q (inclusion q hq)
    (centralGenerator q) hgen χ
  rw [hdegree]
  have hq3 := admissible_ge_three hq
  have he := Nat.sub_add_cancel (show 1 ≤ q by omega)
  nlinarith

theorem primitive_of_simple [IsSimpleGroup (SU3 q)] (hq : Admissible q)
    (χ : OrdinaryIrreducibleCharacter (SU3 q))
    (hdegree : χ.degree = q * (q - 1)) : χ.IsPrimitive := by
  apply primitive_of_central_root_normal_generation q hq ?_ χ hdegree
  apply Subgroup.normalClosure_normal.eq_bot_or_eq_top.resolve_left
  have hn : inclusion q hq (centralGenerator q).val ≠ 1 := by
    intro h
    exact centralGenerator_ne_one q
      (inclusion_injective q hq (h.trans (map_one (inclusion q hq)).symm))
  simpa using hn

end Feit.ConductorWidthUnitary
