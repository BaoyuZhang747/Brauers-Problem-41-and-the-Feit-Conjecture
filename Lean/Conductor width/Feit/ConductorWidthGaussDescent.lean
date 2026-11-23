import Feit.ConductorWidthMonomialField
import Feit.ConductorWidthWeilRational

/-! Exact quadratic Galois covariance puts an outer value in the rational
line of the actual quadratic Gauss sum. This does not assume that merely
imaginary or small absolute values determine that line. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.ConductorWidth
open Monomial

variable (p : ℕ) [Fact p.Prime]

theorem quadraticGauss_galois (ψ : AddChar (ZMod p) ℂ)
    (τ : ℂ ≃+* ℂ) (a : (ZMod p)ˣ)
    (ha : ∀ z : ZMod p, τ (ψ z) = ψ ((a : ZMod p) * z)) :
    τ (quadraticGauss p ψ) = quadraticComplex p a * quadraticGauss p ψ := by
  have he : τ (quadraticGauss p ψ) =
      gaussSum (quadraticComplex p) (ψ.mulShift (a : ZMod p)) := by
    simp only [quadraticGauss, gaussSum, map_sum, map_mul,
      quadraticComplex_apply, map_intCast, ha, AddChar.mulShift_apply]
  rw [he]
  simpa only [(quadraticComplex_isQuadratic p).inv, quadraticGauss] using
    gaussSum_mulShift_eq (quadraticComplex p) ψ a

theorem rational_gauss_multiple_of_covariance (hp : p ≠ 2)
    (ψ : AddChar (ZMod p) ℂ) (hψ : ψ.IsPrimitive)
    (x : ℂ) (hx : x ∈ cyclotomicClosure)
    (hcov : ∀ τ : ℂ ≃+* ℂ, ∃ a : (ZMod p)ˣ,
      (∀ z : ZMod p, τ (ψ z) = ψ ((a : ZMod p) * z)) ∧
      τ x = quadraticComplex p a * x) :
    ∃ r : ℚ, x = (r : ℂ) * quadraticGauss p ψ := by
  have hz := quadraticGauss_ne_zero p hp ψ hψ
  have hmem : quadraticGauss p ψ ∈ cyclotomicClosure :=
    cyclotomicField_le_closure (Fact.out : p.Prime).pos (quadraticGauss_mem_cyclotomic p ψ)
  have hfixed (τ : ℂ ≃+* ℂ) : τ (x / quadraticGauss p ψ) = x / quadraticGauss p ψ := by
    obtain ⟨a, ha, hxa⟩ := hcov τ
    have hza := quadraticGauss_galois p ψ τ a ha
    have hτz : τ (quadraticGauss p ψ) ≠ 0 := (map_ne_zero τ).mpr hz
    rw [map_div₀]
    apply (div_eq_div_iff hτz hz).mpr
    rw [hxa, hza]
    ring
  obtain ⟨r, hr⟩ := ConductorWidthWeil.rational_of_complex_fixed
    (x / quadraticGauss p ψ) (div_mem hx hmem) hfixed
  exact ⟨r, (div_eq_iff hz).mp hr⟩

end Feit.ConductorWidth
