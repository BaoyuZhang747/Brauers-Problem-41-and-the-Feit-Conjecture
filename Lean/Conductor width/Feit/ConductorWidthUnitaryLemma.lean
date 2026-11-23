import Feit.ConductorWidthUnitaryEtaValues
import Feit.ConductorWidthUnitaryEtaSmall

/-! The actual local unitary construction of manuscript Lemma 3.1, and the
precise parity-value interface consumed by the accepted code construction.
All local characters, representations and operators are constructed. -/

noncomputable section
namespace Feit.ConductorWidthUnitary
open ConductorWidthWeil

variable (q : ℕ) [Fact q.Prime]

theorem eta_value_parity (hq : Admissible q) (a : Outer q) :
    ∃ r : ℚ, (eta q hq).character a =
      (r : ℂ) * gaussRoot q ^ ((parity q a).toAdd).val := by
  by_cases ha : parity q a = 1
  · obtain ⟨r, hr⟩ := eta_even_rational q hq a ha
    exact ⟨r, by simpa [ha] using hr⟩
  · have hb : (parity q a).toAdd = 1 := by
      have hx : (parity q a).toAdd = 0 ∨ (parity q a).toAdd = 1 :=
        (show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide) _
      rcases hx with hx | hx
      · exact False.elim (ha (Multiplicative.toAdd.injective hx))
      · exact hx
    obtain ⟨r, hr⟩ := eta_odd_gauss q hq a ha
    have hv : (1 : ZMod 2).val = 1 := by decide
    exact ⟨r, by simpa only [hb, hv, pow_one] using hr⟩

theorem unitary_lemma (hq : Admissible q) :
    IsSimpleGroup (SU3 q) ∧ Subgroup.center (SU3 q) = ⊥ ∧
    (∃ x y : SU3 q, x * y ≠ y * x) ∧
    orderOf (graphInvolution q) = 2 ∧
    graphInvolution q ∉ (MulAut.conj : SU3 q →* MulAut (SU3 q)).range ∧
    (eta q hq).degree = q * (q - 1) ∧
    (∀ s : SU3 q, (eta q hq).character (SemidirectProduct.inl s) =
      (smallSUCharacter q hq).character s) ∧
    Function.Injective (smallSUCharacter q hq).representation ∧
    (smallSUCharacter q hq).IsPrimitive ∧
    (∀ s : SU3 q, ∃ r : ℚ, (smallSUCharacter q hq).character s = (r : ℂ)) ∧
    (∀ a : Outer q, parity q a ≠ 1 → ∃ r : ℚ,
      (eta q hq).character a = (r : ℂ) * (Complex.I * (Real.sqrt (q : ℝ) : ℂ))) ∧
    ∃ a : Outer q, parity q a ≠ 1 ∧ (eta q hq).character a ≠ 0 :=
  ⟨specialUnitary_simple q hq, center_eq_bot q hq, nonabelian q hq,
    graph_order q, graph_not_inner_range q, eta_degree q hq,
    eta_restriction_small q hq, smallSU_faithful q hq, smallSU_primitive q hq,
    smallSU_rational q hq, eta_odd_sqrt q hq, eta_exists_nonzero_outer q hq⟩

end Feit.ConductorWidthUnitary
