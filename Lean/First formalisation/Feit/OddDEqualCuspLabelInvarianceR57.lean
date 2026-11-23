import Feit.CharacterTypes
import Feit.ComplexCharacterConjugation

/-! The SAME selected equal-cusp/staircase labels are fixed by their literal
graph/swap/dual and coefficient formulas. The dictionaries are actual
irreducible characters, not freely chosen label identities. Rational values
give coefficient and inverse-value fixation; the chosen orthogonal cusp's
graph invariance is the separate precise GM automorphism applicability.

No product of rational orthogonal groups is asserted: in the swapped case
the actual dictionary must describe the single q^2 rational factor. The
absent A factor and rank-one torus use their existing trivial dictionaries.
The exceptional even-D degenerate and D4 triality cases are not silently
covered by the graph input. No canonical Jordan transport, Lang correction,
ordinary central twist, rational realization or packet conclusion is proved.
-/
noncomputable section
set_option Elab.async false
namespace Feit.OddDEqualCuspLabelInvarianceR57

private theorem rational_inverse_value {H : Type*} [Group H] [Finite H]
    (chi : Irr H) (hRat : ∀ x, ∃ q : ℚ, chi x = (q : ℂ)) (x : H) :
    chi x⁻¹ = chi x := by
  have h := ComplexCharacterConjugation.character_inv chi.realization.representation x
  change chi.realization.character x⁻¹ = star (chi.realization.character x) at h
  rw [Irr.realization_character] at h
  obtain ⟨q, hq⟩ := hRat x
  rw [h, hq]
  exact star_ratCast q

private theorem rational_coefficient_label {H I : Type*} [Group H]
    (character : I → Irr H) (hInjective : Function.Injective character)
    (tau : ℂ ≃ₐ[ℚ] ℂ) (coefficient : I → I)
    (hCoefficient : ∀ i x, character (coefficient i) x = tau (character i x))
    (label : I) (hRat : ∀ x, ∃ q : ℚ, character label x = (q : ℂ)) :
    coefficient label = label := by
  apply hInjective
  apply Irr.ext
  intro x
  rw [hCoefficient]
  obtain ⟨q, hq⟩ := hRat x
  rw [hq]
  exact map_ratCast tau q

/-- The label follows from the precise chosen cusp character's graph action.
Rationality is not used to assert arbitrary graph invariance. -/
theorem graph_cusp_fixed {O H : Type*} [Group H]
    (character : O → Irr H) (hInjective : Function.Injective character)
    (graph : O → O) (graphGroup : MulAut H)
    (hGraph : ∀ u x, character (graph u) x = character u (graphGroup x))
    (cusp : O) (hCuspGraph : ∀ x, character cusp (graphGroup x) = character cusp x) :
    graph cusp = cusp := by
  apply hInjective
  apply Irr.ext
  intro x
  exact (hGraph cusp x).trans (hCuspGraph x)

/-- The geometric dual label is fixed through its actual inverse-value law. -/
theorem dual_staircase_fixed {J H : Type*} [Group H] [Finite H]
    (character : J → Irr H) (hInjective : Function.Injective character)
    (dual : J → J) (hDual : ∀ j x, character (dual j) x = character j x⁻¹)
    (staircase : J) (hRat : ∀ x, ∃ q : ℚ, character staircase x = (q : ℂ)) :
    dual staircase = staircase := by
  apply hInjective
  apply Irr.ext
  intro x
  exact (hDual staircase x).trans (rational_inverse_value (character staircase) hRat x)

theorem coefficient_cusp_fixed {O H : Type*} [Group H]
    (character : O → Irr H) (hInjective : Function.Injective character)
    (tau : ℂ ≃ₐ[ℚ] ℂ) (coefficient : O → O)
    (hCoefficient : ∀ u x, character (coefficient u) x = tau (character u x))
    (cusp : O) (hRat : ∀ x, ∃ q : ℚ, character cusp x = (q : ℂ)) :
    coefficient cusp = cusp :=
  rational_coefficient_label character hInjective tau coefficient hCoefficient cusp hRat

theorem coefficient_staircase_fixed {J H : Type*} [Group H]
    (character : J → Irr H) (hInjective : Function.Injective character)
    (tau : ℂ ≃ₐ[ℚ] ℂ) (coefficient : J → J)
    (hCoefficient : ∀ j x, character (coefficient j) x = tau (character j x))
    (staircase : J) (hRat : ∀ x, ∃ q : ℚ, character staircase x = (q : ℂ)) :
    coefficient staircase = staircase :=
  rational_coefficient_label character hInjective tau coefficient hCoefficient staircase hRat

/-- Every indicated signed graph/swap/dual formula fixes the selected tuple.
Its identification with an actual geometric transport is a separate input. -/
theorem tuple_transport_fixed {O J HO HJ : Type*}
    [Group HO] [Group HJ] [Finite HJ]
    (orthogonal : O → Irr HO) (typeA : J → Irr HJ)
    (hOrthogonal : Function.Injective orthogonal) (hTypeA : Function.Injective typeA)
    (graph : O → O) (graphGroup : MulAut HO)
    (hGraph : ∀ u x, orthogonal (graph u) x = orthogonal u (graphGroup x))
    (dual : J → J) (hDual : ∀ j x, typeA (dual j) x = typeA j x⁻¹)
    (cusp : O) (staircase : J)
    (hCuspGraph : ∀ x, orthogonal cusp (graphGroup x) = orthogonal cusp x)
    (hStaircaseRat : ∀ x, ∃ q : ℚ, typeA staircase x = (q : ℂ))
    (swap leftGraph rightGraph dualFlag : Bool) :
    let transport : O × O × J → O × O × J := fun t =>
      (if leftGraph then graph (if swap then t.2.1 else t.1)
        else (if swap then t.2.1 else t.1),
       if rightGraph then graph (if swap then t.1 else t.2.1)
        else (if swap then t.1 else t.2.1),
       if dualFlag then dual t.2.2 else t.2.2)
    transport (cusp, cusp, staircase) = (cusp, cusp, staircase) := by
  have hc := graph_cusp_fixed orthogonal hOrthogonal graph graphGroup hGraph cusp hCuspGraph
  have hs := dual_staircase_fixed typeA hTypeA dual hDual staircase hStaircaseRat
  dsimp only
  simp only [ite_self, hc, hs]

/-- Direct coefficient action on the literal selected tuple, with the same
complex coefficient automorphism in both actual character dictionaries. -/
theorem tuple_coefficient_fixed {O J HO HJ : Type*} [Group HO] [Group HJ]
    (orthogonal : O → Irr HO) (typeA : J → Irr HJ)
    (hOrthogonal : Function.Injective orthogonal) (hTypeA : Function.Injective typeA)
    (tau : ℂ ≃ₐ[ℚ] ℂ) (coefficientO : O → O) (coefficientJ : J → J)
    (hCoefficientO : ∀ u x, orthogonal (coefficientO u) x = tau (orthogonal u x))
    (hCoefficientJ : ∀ j x, typeA (coefficientJ j) x = tau (typeA j x))
    (coefficientTuple : O × O × J → O × O × J)
    (hTuple : ∀ (u v : O) (j : J),
      coefficientTuple (u, v, j) = (coefficientO u, coefficientO v, coefficientJ j))
    (cusp : O) (staircase : J)
    (hCuspRat : ∀ x, ∃ q : ℚ, orthogonal cusp x = (q : ℂ))
    (hStaircaseRat : ∀ x, ∃ q : ℚ, typeA staircase x = (q : ℂ)) :
    coefficientTuple (cusp, cusp, staircase) = (cusp, cusp, staircase) := by
  have hc := coefficient_cusp_fixed orthogonal hOrthogonal tau coefficientO
    hCoefficientO cusp hCuspRat
  have hs := coefficient_staircase_fixed typeA hTypeA tau coefficientJ
    hCoefficientJ staircase hStaircaseRat
  rw [hTuple, hc, hs]

end Feit.OddDEqualCuspLabelInvarianceR57
