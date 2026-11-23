import Feit.CarterProjectiveOperatorBraidR18

/-! The scalar-removal theorem on the canonical endomorphism algebra of
an abstract complex vector space. This isolates its algebra/module instance
conversion from the concrete inflated coinduced carrier. -/
noncomputable section
namespace Feit.HeckeEndAlternatingLinesR18
open CoxeterHeckePresentationR2

variable {V I : Type*} [AddCommGroup V] [Module ℂ V]

theorem alternating_eq (t : I → Module.End ℂ V) (q : I → ℚ)
    (hq : ∀ i, 1 < q i)
    (hquad : ∀ i, t i * t i = ((q i : ℂ) - 1) • t i + (q i : ℂ) • 1)
    (hind : ∀ i, LinearIndependent ℂ ![t i, 1])
    (i j : I) (m : ℕ)
    (hline : ∃ c : ℂˣ,
      word t (CoxeterSystem.alternatingWord i j m) =
        (c : ℂ) • word t (CoxeterSystem.alternatingWord j i m)) :
    word t (CoxeterSystem.alternatingWord i j m) =
      word t (CoxeterSystem.alternatingWord j i m) ∧
      (¬Even m → q i = q j) := by
  obtain ⟨c, hc⟩ := hline
  exact (HeckeProjectiveBraidR17.alternating_eq_of_scalar
    (K := ℂ) (A := Module.End ℂ V) t q hq hquad hind i j m (c : ℂ) hc).2

end Feit.HeckeEndAlternatingLinesR18
