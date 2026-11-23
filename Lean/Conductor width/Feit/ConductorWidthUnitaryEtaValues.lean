import Feit.ConductorWidthUnitaryEtaC
import Feit.ConductorWidthUnitaryKappaTrace
import Feit.ConductorWidthQuadraticProjectorFieldC

/-! Outer values of the actual prescribed extension lie on the rational
line of the actual quadratic Gauss root, hence on Q sqrt(-q). This is
deduced from proved Galois covariance, not from an assumed field outcome. -/

noncomputable section
namespace Feit.ConductorWidthUnitary
open ConductorWidthWeil FiniteAdditiveCharacterFieldR2

variable (q : ℕ) [Fact q.Prime]

theorem eta_outer_projector (hq : Admissible q) (s : SU3 q) :
    (eta q hq).character
      (SemidirectProduct.inr ConductorWidthInvolutionExtension.generator * SemidirectProduct.inl s) =
      quadraticProjectorTrace q hq (outerSymp q * unitarySymp q (specialInclusion q s)) :=
  (eta_outer_trace q hq s).trans (kappaOperator_trace q hq s)

theorem eta_odd_covariance (hq : Admissible q) (a : Outer q) (ha : parity q a ≠ 1)
    (τ : ℂ ≃+* ℂ) :
    ∃ b : (ZMod q)ˣ,
      (∀ z : ZMod q, τ (primeCharacter q z) = primeCharacter q ((b : ZMod q) * z)) ∧
      τ ((eta q hq).character a) =
        (quadraticChar (ZMod q) (b : ZMod q) : ℂ) * (eta q hq).character a := by
  obtain ⟨s, rfl⟩ := odd_eq_generator_mul_inl q a ha
  obtain ⟨b, hb⟩ := primeCharacter_galois q τ
  refine ⟨b, hb, ?_⟩
  rw [eta_outer_projector]
  exact quadraticProjectorTrace_outer_galois q hq τ b hb s

theorem eta_odd_gauss (hq : Admissible q) (a : Outer q) (ha : parity q a ≠ 1) :
    ∃ r : ℚ, (eta q hq).character a = (r : ℂ) * gaussRoot q := by
  apply ConductorWidth.rational_gauss_multiple_of_covariance q
    (by have := admissible_ge_three hq; omega) (primeCharacter q)
    (unitary_primeCharacter_primitive q) ((eta q hq).character a)
    (representation_character_mem_closure (eta q hq).representation a)
  intro τ
  simpa only [ConductorWidth.Monomial.quadraticComplex_apply] using
    eta_odd_covariance q hq a ha τ

theorem eta_odd_sqrt (hq : Admissible q) (a : Outer q) (ha : parity q a ≠ 1) :
    ∃ r : ℚ, (eta q hq).character a =
      (r : ℂ) * (Complex.I * (Real.sqrt (q : ℝ) : ℂ)) := by
  obtain ⟨s, rfl⟩ := odd_eq_generator_mul_inl q a ha
  rw [eta_outer_projector]
  exact quadraticProjectorTrace_outer_field q hq s

end Feit.ConductorWidthUnitary
