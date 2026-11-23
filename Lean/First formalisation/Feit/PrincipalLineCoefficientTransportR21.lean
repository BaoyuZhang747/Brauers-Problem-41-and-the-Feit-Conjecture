import Feit.CoinducedSemilinearReturnR13
import Feit.LinearCharacterFifthFieldR21
import Mathlib.Algebra.Algebra.Hom.Rat

/-! Pointwise coefficient transport between the original coinduced carriers.
The target line is the coefficient image of the given line; for an order-five
line its single coprime power is derived, rather than supplied as a law.
No domain automorphism, new finite model or normalized operator is chosen. -/

noncomputable section

namespace Feit.PrincipalLineCoefficientTransportR21

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {G H L : Type*} [Group G] [Group H] [Group L]
  (φ : H →* G) (π : H →* L) (lam : L →* ℂˣ) (σ : ℂ ≃+* ℂ)

local instance (τ : ℂ ≃+* ℂ) :
    RingHomInvPair τ.toRingHom τ.symm.toRingHom := RingHomInvPair.of_ringEquiv τ
local instance (τ : ℂ ≃+* ℂ) :
    RingHomInvPair τ.symm.toRingHom τ.toRingHom := RingHomInvPair.of_ringEquiv_symm τ

def coefficientLine : L →* ℂˣ :=
  (Units.map σ.toRingHom.toMonoidHom).comp lam

theorem coordinate_intertwines (h : H) (v : Fin 1 → ℂ) :
    coordinateSemilinear σ ((linearCharacterRepresentation lam).comp π h v) =
      (linearCharacterRepresentation (coefficientLine lam σ)).comp π h
        (coordinateSemilinear σ v) := by
  funext j
  change σ ((lam (π h) : ℂ) * v j) = σ (lam (π h) : ℂ) * σ (v j)
  exact map_mul σ _ _

theorem pointwise_mem {f : G → Fin 1 → ℂ}
    (hf : f ∈ Representation.coindV φ ((linearCharacterRepresentation lam).comp π)) :
    CoinducedSemilinearReturnR13.pointwise σ (coordinateSemilinear σ) f ∈
      Representation.coindV φ
        ((linearCharacterRepresentation (coefficientLine lam σ)).comp π) := by
  intro h x
  change coordinateSemilinear σ (f (φ h * x)) =
    (linearCharacterRepresentation (coefficientLine lam σ)).comp π h
      (coordinateSemilinear σ (f x))
  rw [hf h x, coordinate_intertwines π lam σ]

theorem pointwise_symm_mem {f : G → Fin 1 → ℂ}
    (hf : f ∈ Representation.coindV φ
      ((linearCharacterRepresentation (coefficientLine lam σ)).comp π)) :
    (CoinducedSemilinearReturnR13.pointwise σ (coordinateSemilinear σ)).symm f ∈
      Representation.coindV φ ((linearCharacterRepresentation lam).comp π) := by
  intro h x
  change (coordinateSemilinear σ).symm (f (φ h * x)) =
    (linearCharacterRepresentation lam).comp π h ((coordinateSemilinear σ).symm (f x))
  apply (coordinateSemilinear σ).injective
  rw [LinearEquiv.apply_symm_apply, coordinate_intertwines π lam σ,
    LinearEquiv.apply_symm_apply]
  exact hf h x

/-- The actual semilinear equivalence between the two original coinduced carriers. -/
def coindEquiv :
    Representation.coindV φ ((linearCharacterRepresentation lam).comp π) ≃ₛₗ[σ.toRingHom]
      Representation.coindV φ
        ((linearCharacterRepresentation (coefficientLine lam σ)).comp π) where
  toFun f := ⟨CoinducedSemilinearReturnR13.pointwise σ (coordinateSemilinear σ) f.val,
    pointwise_mem φ π lam σ f.property⟩
  invFun f := ⟨(CoinducedSemilinearReturnR13.pointwise σ (coordinateSemilinear σ)).symm
    f.val, pointwise_symm_mem φ π lam σ f.property⟩
  left_inv f := by
    apply Subtype.ext
    exact (CoinducedSemilinearReturnR13.pointwise σ (coordinateSemilinear σ)).symm_apply_apply f.val
  right_inv f := by
    apply Subtype.ext
    exact (CoinducedSemilinearReturnR13.pointwise σ (coordinateSemilinear σ)).apply_symm_apply f.val
  map_add' f g := by
    apply Subtype.ext
    exact (CoinducedSemilinearReturnR13.pointwise σ (coordinateSemilinear σ)).map_add f.val g.val
  map_smul' c f := by
    apply Subtype.ext
    exact (CoinducedSemilinearReturnR13.pointwise σ (coordinateSemilinear σ)).map_smulₛₗ c f.val

theorem coindEquiv_apply
    (f : Representation.coindV φ ((linearCharacterRepresentation lam).comp π))
    (x : G) (j : Fin 1) :
    (coindEquiv φ π lam σ f).val x j = σ (f.val x j) := rfl

theorem coindEquiv_symm_apply
    (f : Representation.coindV φ
      ((linearCharacterRepresentation (coefficientLine lam σ)).comp π))
    (x : G) (j : Fin 1) :
    ((coindEquiv φ π lam σ).symm f).val x j = σ.symm (f.val x j) := rfl

theorem coindEquiv_right (g : G)
    (f : Representation.coindV φ ((linearCharacterRepresentation lam).comp π)) :
    coindEquiv φ π lam σ
        (Representation.coind φ ((linearCharacterRepresentation lam).comp π) g f) =
      Representation.coind φ
        ((linearCharacterRepresentation (coefficientLine lam σ)).comp π) g
          (coindEquiv φ π lam σ f) := by
  apply Subtype.ext
  rfl

/-- The target is a derived single coprime power of the same order-five line. -/
theorem exists_power_transport [Finite L] (horder : orderOf lam = 5) :
    ∃ u : ℕ, u < 5 ∧ u.Coprime 5 ∧
      ∃ e : Representation.coindV φ ((linearCharacterRepresentation lam).comp π) ≃ₛₗ[σ.toRingHom]
        Representation.coindV φ ((linearCharacterRepresentation (lam ^ u)).comp π),
        (∀ f x j, (e f).val x j = σ (f.val x j)) ∧
        (∀ f x j, (e.symm f).val x j = σ.symm (f.val x j)) ∧
        (∀ g f, e (Representation.coind φ ((linearCharacterRepresentation lam).comp π) g f) =
          Representation.coind φ ((linearCharacterRepresentation (lam ^ u)).comp π) g (e f)) := by
  obtain ⟨u, hu, hcop, hline⟩ :=
    LinearCharacterFifthFieldR21.exists_coefficient_power lam horder σ.toRatAlgEquiv
  change coefficientLine lam σ = lam ^ u at hline
  refine ⟨u, hu, hcop, ?_⟩
  rw [← hline]
  exact ⟨coindEquiv φ π lam σ, coindEquiv_apply φ π lam σ,
    coindEquiv_symm_apply φ π lam σ, coindEquiv_right φ π lam σ⟩

end Feit.PrincipalLineCoefficientTransportR21
