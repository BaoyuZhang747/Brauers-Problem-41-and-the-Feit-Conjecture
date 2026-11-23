import Feit.EvenDOriginalA1CubeNormalizerR51
import Mathlib.Tactic.Linarith

/-! The selected original b-coroot parameter in D4. The exact zero roots
are the A1^3 subsystem; every other root exponent is plus/minus one or
plus/minus two. The orthogonal complement is the literal rational b-line.
The original torus/root evaluation and characteristic-two parameter
interpretation are kept in the precise manuscript source application. -/

set_option Elab.async false
namespace Feit.EvenDOriginalA1CubeParameterRootsR51
open scoped Matrix BigOperators
open EvenDOriginalA1CubeNormalizerR51
open EvenDTrialityA2CocharactersR43 (root pairing)

theorem original_zero_roots :
    ∀ (i j : Fin 4), i < j → ∀ (s t : Bool),
      pairing b (root i j s t) = 0 ↔
        ∃ k : Fin 6, root i j s t = subsystemRoot k := by
  decide

theorem original_root_pairing_range :
    ∀ (i j : Fin 4), i < j → ∀ (s t : Bool),
      pairing b (root i j s t) = -2 ∨
      pairing b (root i j s t) = -1 ∨
      pairing b (root i j s t) = 0 ∨
      pairing b (root i j s t) = 1 ∨
      pairing b (root i j s t) = 2 := by
  decide

theorem original_orthogonal_complement (v : Fin 4 → ℚ) :
    (∀ i : Fin 3, (∑ j : Fin 4, (alpha i j : ℚ) * v j) = 0) ↔
      ∃ a : ℚ, v = ![a,a,0,0] := by
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    change (∑ j : Fin 4, ((![1,-1,0,0] : Fin 4 → ℤ) j : ℚ) * v j) = 0 at h0
    change (∑ j : Fin 4, ((![0,0,1,-1] : Fin 4 → ℤ) j : ℚ) * v j) = 0 at h1
    change (∑ j : Fin 4, ((![0,0,1,1] : Fin 4 → ℤ) j : ℚ) * v j) = 0 at h2
    norm_num [Fin.sum_univ_succ] at h0 h1 h2
    change v 0 + -v 1 = 0 at h0
    change v 2 + -v 3 = 0 at h1
    change v 2 + v 3 = 0 at h2
    have hv1 : v 1 = v 0 := by linarith
    have hv2 : v 2 = 0 := by linarith
    have hv3 : v 3 = 0 := by linarith
    refine ⟨v 0, ?_⟩
    ext j
    fin_cases j <;> simp [hv1, hv2, hv3]
  · rintro ⟨a, rfl⟩
    intro i
    fin_cases i <;> simp [alpha, Fin.sum_univ_succ]

end Feit.EvenDOriginalA1CubeParameterRootsR51
