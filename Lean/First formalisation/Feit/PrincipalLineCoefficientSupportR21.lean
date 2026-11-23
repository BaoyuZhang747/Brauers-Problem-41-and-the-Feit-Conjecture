import Feit.CarterCoefficientSupportSpaceR16
import Feit.PrincipalLineCoefficientTransportR21

/-! The constructed coefficient transport preserves the literal double-coset
support condition between the two original coinduced carriers. The transported
self-intertwiner is defined by conjugation, not supplied as matching data. -/

noncomputable section
namespace Feit.PrincipalLineCoefficientSupportR21
open Representation CoinductionSupport CoinducedSupportEvaluationR16
open PrincipalLineCoefficientTransportR21 CarterCoefficientSupportSpaceR16

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

local instance (σ : ℂ ≃+* ℂ) :
    RingHomInvPair σ.toRingHom σ.symm.toRingHom := RingHomInvPair.of_ringEquiv σ
local instance (σ : ℂ ≃+* ℂ) :
    RingHomInvPair σ.symm.toRingHom σ.toRingHom := RingHomInvPair.of_ringEquiv_symm σ

variable {G L : Type*} [Group G] [Group L]
  (P : Subgroup G) (π : P →* L) (lam : L →* ℂˣ) (σ : ℂ ≃+* ℂ)

local notation "X" => MonoidHom.comp (linearCharacterRepresentation lam) π
local notation "Y" => MonoidHom.comp (linearCharacterRepresentation (coefficientLine lam σ)) π
local notation "Cσ" => PrincipalLineCoefficientTransportR21.coindEquiv P.subtype π lam σ

theorem supportedUnit_transport (v : Fin 1 → ℂ) :
    Cσ (supportedUnit P X v) = supportedUnit P Y (coordinateSemilinear σ v) := by
  classical
  apply Subtype.ext
  funext x
  change coordinateSemilinear σ (Rep.indToCoindAux (Rep.of X) 1 v x) =
    Rep.indToCoindAux (Rep.of Y) 1 (coordinateSemilinear σ v) x
  simp only [Rep.indToCoindAux, LinearMap.pi_apply]
  split_ifs
  · exact coordinate_intertwines π lam σ _ v
  · exact map_zero (coordinateSemilinear σ)

/-- Conjugation constructs the actual target coinduced self-intertwiner. -/
def transportIntertwiner (A : IntertwiningMap (coind P.subtype X) (coind P.subtype X)) :
    IntertwiningMap (coind P.subtype Y) (coind P.subtype Y) where
  toLinearMap := (Cσ).conjRingEquiv A.toLinearMap
  isIntertwining' g := by
    apply LinearMap.ext
    intro f
    have hback : (Cσ).symm (coind P.subtype Y g f) =
        coind P.subtype X g ((Cσ).symm f) := by
      apply (Cσ).injective
      rw [LinearEquiv.apply_symm_apply, coindEquiv_right, LinearEquiv.apply_symm_apply]
    change Cσ (A ((Cσ).symm (coind P.subtype Y g f))) =
      coind P.subtype Y g (Cσ (A ((Cσ).symm f)))
    rw [hback, A.isIntertwining, coindEquiv_right]

theorem transportIntertwiner_apply
    (A : IntertwiningMap (coind P.subtype X) (coind P.subtype X)) (f : coindV P.subtype Y) :
    transportIntertwiner P π lam σ A f = Cσ (A ((Cσ).symm f)) := rfl

theorem kernel_transport
    (A : IntertwiningMap (coind P.subtype X) (coind P.subtype X)) (x : G) (v : Fin 1 → ℂ) :
    kernel P Y (transportIntertwiner P π lam σ A) x (coordinateSemilinear σ v) =
      coordinateSemilinear σ (kernel P X A x v) := by
  change (Cσ (A ((Cσ).symm (supportedUnit P Y (coordinateSemilinear σ v))))).val x =
    coordinateSemilinear σ ((A (supportedUnit P X v)).val x)
  rw [← supportedUnit_transport P π lam σ v, LinearEquiv.symm_apply_apply]
  rfl

/-- The same double coset supports the transported operator exactly when it supports the source. -/
theorem supportSpace_transport_iff
    (A : IntertwiningMap (coind P.subtype X) (coind P.subtype X)) (n : G) :
    transportIntertwiner P π lam σ A ∈ supportSpace P Y n ↔ A ∈ supportSpace P X n := by
  constructor
  · intro h v x hx
    apply (coordinateSemilinear σ).injective
    rw [map_zero, ← kernel_transport P π lam σ A x v]
    exact h (coordinateSemilinear σ v) x hx
  · intro h v x hx
    have hv := kernel_transport P π lam σ A x ((coordinateSemilinear σ).symm v)
    rw [LinearEquiv.apply_symm_apply, h _ x hx, map_zero] at hv
    exact hv

end Feit.PrincipalLineCoefficientSupportR21
