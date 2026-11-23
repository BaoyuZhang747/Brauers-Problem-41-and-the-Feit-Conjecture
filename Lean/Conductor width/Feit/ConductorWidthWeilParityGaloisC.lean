import Feit.ConductorWidthParityTransport
import Feit.ConductorWidthWeilSympSimilitude
import Feit.ConductorWidthSympExists

/-! The literal averaging parity is preserved by the Heisenberg equivalence
between coefficient conjugation and the actual norm similitude. -/

noncomputable section
open scoped Classical
namespace Feit.ConductorWidthWeil
open ConductorWidthUnitary FiniteAdditiveCharacterFieldR2
variable (q : ℕ) [Fact q.Prime]
local instance weilParityGaloisFintypeSpace : Fintype (Space q) := Fintype.ofFinite _

theorem coefficient_parity_sum {X : Type*} [Fintype X] (d n : ℕ)
    (τ : ℂ ≃+* ℂ) (E : Module.End ℂ (Fin d → ℂ) ≃ₐ[ℂ] Module.End ℂ (Fin d → ℂ))
    (W : X → Module.End ℂ (Fin d → ℂ)) (u : X ≃ X)
    (he : ∀ v, E (coefficientEnd d τ (W v)) = W (u v)) :
    E (coefficientEnd d τ (heisenbergParity n W)) = heisenbergParity n W := by
  unfold heisenbergParity
  rw [coefficientEnd_smul]
  simp only [map_inv₀, map_natCast, map_smul, map_sum, he]
  congr 1
  exact u.sum_comp W

theorem heisenbergCharacter_galois_of_primeCharacter (hq : Admissible q)
    (τ : ℂ ≃+* ℂ) (a : (ZMod q)ˣ)
    (ha : ∀ z : ZMod q, τ (primeCharacter q z) = primeCharacter q ((a : ZMod q) * z))
    (h : Heisenberg q) :
    τ (heisenbergCharacter q hq h) = heisenbergCharacter q hq (normSimilitude q a h) := by
  by_cases hh : h ∈ central q
  · rw [heisenbergCharacter_on_central q hq ⟨h, hh⟩,
      heisenbergCharacter_on_central q hq
        ⟨normSimilitude q a h, (normSimilitude_mem_central q a h).mpr hh⟩,
      map_mul, map_pow, map_natCast, ha]
    rfl
  · rw [heisenbergCharacter_off_central q hq h hh, map_zero,
      heisenbergCharacter_off_central q hq _ ((normSimilitude_mem_central q a h).not.mpr hh)]

theorem normSimilitude_lift (a : (ZMod q)ˣ) (v : Space q) :
    normSimilitude q a (lift q v) = lift q (normVector q a v) := by
  apply Heisenberg.ext
  · rfl
  · change (a : ZMod q) * 0 = 0
    exact mul_zero _

theorem transported_actualParity (hq : Admissible q) (τ : ℂ ≃+* ℂ) (a : (ZMod q)ˣ)
    (e : (coordinateScalarExtension τ.toRingHom (heisenbergRepresentation q hq)).Equiv
      ((heisenbergRepresentation q hq).comp (normSimilitude q a).toMonoidHom)) :
    e.toLinearEquiv.conjAlgEquiv ℂ
      (coefficientEnd (heisenbergCharacter q hq).realization.dimension τ (actualParity q hq)) =
        actualParity q hq := by
  apply coefficient_parity_sum (heisenbergCharacter q hq).realization.dimension (q ^ 3)
    τ (e.toLinearEquiv.conjAlgEquiv ℂ)
    (fun v => heisenbergRepresentation q hq (lift q v)) (normVector q a).toEquiv
  intro v
  have he := conjugation_of_equiv
    (coordinateScalarExtension τ.toRingHom (heisenbergRepresentation q hq))
    ((heisenbergRepresentation q hq).comp (normSimilitude q a).toMonoidHom) e (lift q v)
  change e.toLinearEquiv.conjAlgEquiv ℂ
    (coefficientEnd (heisenbergCharacter q hq).realization.dimension τ
      (heisenbergRepresentation q hq (lift q v))) =
    heisenbergRepresentation q hq (normSimilitude q a (lift q v)) at he
  rw [normSimilitude_lift] at he
  exact he

end Feit.ConductorWidthWeil

