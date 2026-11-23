import Feit.F4EqualCohomologyR35

/-! The original constant-radical and varying-radical normalized traces.
Both sides use the same designated cohomology and the same torus parameter.
The varying variety needs only the normal product action. The two geometric
identities are the precise Borel-independence and raw Taylor inputs; neither
is a pairing, an extension, or a coefficient-Galois fixedness conclusion. -/
noncomputable section
open scoped Classical BigOperators
set_option Elab.async false
namespace Feit.F4EqualOriginalTraceR35
open ClassicalCompactSupportInterfaceR8 IsotypicStabilizerTraceR2

variable {k : Type} [Field k] {p : ℕ}
  (C : PublishedCompactSupport k p) (Y Yvarying : Geometry k)
  (ell : CoefficientPrime p) {H B : Type} [Group H] [Finite H]
  [Group B] [Finite B] (action : H →* CategoryTheory.Aut Y.obj)
  (T : Subgroup H) (eta : Irr T) (j : B →* stabilizer T eta)
  (N : Subgroup B)

local instance torusFintype : Fintype T := Fintype.ofFinite T

/-- The exact raw geometric comparisons give the coefficient of the same R. -/
theorem restriction_pairing_from_raw_comparisons
    (varyingAction : (N × T) →* CategoryTheory.Aut Yvarying.obj)
    (R : VirtualCharacter N) (heta : eta.degree = 1)
    (hBorel : ∀ n : N,
      (Nat.card T : ℂ)⁻¹ * ∑ t : T, eta t *
        eulerTrace C Y ell action (inclusion T eta (j (n : B)) * t⁻¹) =
      (Nat.card T : ℂ)⁻¹ * ∑ t : T, eta t *
        eulerTrace C Yvarying ell varyingAction (n, t⁻¹))
    (hTaylor : ∀ n : N,
      (Nat.card T : ℂ)⁻¹ * ∑ t : T, eta t⁻¹ *
        eulerTrace C Yvarying ell varyingAction (n, t) =
      VirtualCharacter.character R n) (chi : Irr N) :
    characterInnerProduct (chi : N → ℂ)
      (fun n : N => VirtualCharacter.character
        (F4EqualVirtualProjectorR35.projected T eta j
          (F4EqualCohomologyR35.omega C Y ell action)) (n : B)) = (R chi : ℂ) := by
  refine F4EqualVirtualProjectorR35.restriction_pairing T eta j
    (F4EqualCohomologyR35.omega C Y ell action) heta N R ?_ chi
  intro n
  simp only [F4EqualCohomologyR35.omega_values]
  have hreindex (trace : T → ℂ) :
      (∑ t : T, eta t⁻¹ * trace t) = (∑ t : T, eta t * trace t⁻¹) := by
    refine Fintype.sum_equiv (Equiv.inv T) _ _ ?_
    intro t
    simp only [Equiv.inv_apply, inv_inv]
  calc
    _ = (Nat.card T : ℂ)⁻¹ * ∑ t : T, eta t⁻¹ *
        eulerTrace C Yvarying ell varyingAction (n, t) := by
      rw [hreindex, hreindex]
      exact hBorel n
    _ = _ := hTaylor n

end Feit.F4EqualOriginalTraceR35
