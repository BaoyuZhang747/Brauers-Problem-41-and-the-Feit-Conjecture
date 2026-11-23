import Feit.CarterCoefficientSemilinearR17
import Feit.PrincipalLineCoefficientTransportR21

/-! Coefficient transport of the literal Carter average between the two
original coinduced carriers. The target coefficient unit and its covariance
are constructed from the original unit; no target operator match is assumed. -/

noncomputable section
namespace Feit.PrincipalLineCoefficientAverageR21
open CarterCoefficientIntertwinerR15 PrincipalLineCoefficientTransportR21
open ParabolicLeviProjectionR13 CoinducedSemilinearReturnR13
open RadicalAverageTranslationR14

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

local instance (σ : ℂ ≃+* ℂ) :
    RingHomInvPair σ.toRingHom σ.symm.toRingHom := RingHomInvPair.of_ringEquiv σ
local instance (σ : ℂ ≃+* ℂ) :
    RingHomInvPair σ.symm.toRingHom σ.toRingHom := RingHomInvPair.of_ringEquiv_symm σ

variable (σ : ℂ ≃+* ℂ) (S : (Module.End ℂ (Fin 1 → ℂ))ˣ)

def conjugateUnit : (Module.End ℂ (Fin 1 → ℂ))ˣ :=
  Units.map (coordinateSemilinear σ).conjRingEquiv.toMonoidHom S

theorem conjugateUnit_apply (v : Fin 1 → ℂ) :
    (conjugateUnit σ S).val v =
      coordinateSemilinear σ (S.val ((coordinateSemilinear σ).symm v)) := rfl

variable {G : Type*} [Group G] [Fintype G]

theorem coefficientTheta_value (U : Subgroup G) (n : G) (f : G → Fin 1 → ℂ) :
    pointwise σ (coordinateSemilinear σ) (coefficientTheta U n S.val f) =
      coefficientTheta U n (conjugateUnit σ S).val
        (pointwise σ (coordinateSemilinear σ) f) := by
  have ht := CarterCoefficientSemilinearR17.pointwise_theta
    n σ (coordinateSemilinear σ) U f
  funext x
  change coordinateSemilinear σ (S.val (theta (K := ℂ) U n f x)) =
    coordinateSemilinear σ (S.val ((coordinateSemilinear σ).symm
      (theta (K := ℂ) U n (pointwise σ (coordinateSemilinear σ) f) x)))
  have hx := congrFun ht x
  change coordinateSemilinear σ (theta (K := ℂ) U n f x) =
    theta (K := ℂ) U n (pointwise σ (coordinateSemilinear σ) f) x at hx
  rw [← hx, LinearEquiv.symm_apply_apply]

variable (L : Subgroup G) (lam : L →* ℂˣ)
  (n : G) (hn : n ∈ Subgroup.normalizer (L : Set G))
  (hS : ∀ (l : L) (v : Fin 1 → ℂ),
    S.val (linearCharacterRepresentation lam (inverseLeviAction L n hn l) v) =
      linearCharacterRepresentation lam l (S.val v))

include hS in
theorem conjugateUnit_covariance (l : L) (v : Fin 1 → ℂ) :
    (conjugateUnit σ S).val
        (linearCharacterRepresentation (coefficientLine lam σ) (inverseLeviAction L n hn l) v) =
      linearCharacterRepresentation (coefficientLine lam σ) l ((conjugateUnit σ S).val v) := by
  have hcoord (a : L) (w : Fin 1 → ℂ) :
      coordinateSemilinear σ (linearCharacterRepresentation lam a w) =
        linearCharacterRepresentation (coefficientLine lam σ) a (coordinateSemilinear σ w) :=
    coordinate_intertwines (MonoidHom.id L) lam σ a w
  have hback (a : L) (w : Fin 1 → ℂ) :
      (coordinateSemilinear σ).symm
          (linearCharacterRepresentation (coefficientLine lam σ) a w) =
        linearCharacterRepresentation lam a ((coordinateSemilinear σ).symm w) := by
    apply (coordinateSemilinear σ).injective
    rw [LinearEquiv.apply_symm_apply, hcoord, LinearEquiv.apply_symm_apply]
  change coordinateSemilinear σ (S.val ((coordinateSemilinear σ).symm
      (linearCharacterRepresentation (coefficientLine lam σ) (inverseLeviAction L n hn l) v))) =
    linearCharacterRepresentation (coefficientLine lam σ) l
      (coordinateSemilinear σ (S.val ((coordinateSemilinear σ).symm v)))
  rw [hback, hS, hcoord]

variable (P U : Subgroup G) (hLP : L ≤ P) (hUP : U ≤ P)
  (hdis : L ⊓ U = ⊥)
  (hfactor : ∀ p : P, ∃ l : L, ∃ u : U, (p : G) = l * u)
  [(U.subgroupOf P).Normal]

/-- The constructed cross-source map intertwines the literal coefficient averages. -/
theorem coefficientThetaMap_transport
    (f : Representation.coindV P.subtype
      (inflate P L U hLP hUP hdis hfactor (linearCharacterRepresentation lam))) :
    PrincipalLineCoefficientTransportR21.coindEquiv P.subtype
        (projection P L U hLP hUP hdis hfactor) lam σ
        (coefficientThetaMap P L U hLP hUP hdis hfactor
          (linearCharacterRepresentation lam) n hn S.val hS f) =
      coefficientThetaMap P L U hLP hUP hdis hfactor
        (linearCharacterRepresentation (coefficientLine lam σ)) n hn
        (conjugateUnit σ S).val (conjugateUnit_covariance σ S L lam n hn hS)
        (PrincipalLineCoefficientTransportR21.coindEquiv P.subtype
          (projection P L U hLP hUP hdis hfactor) lam σ f) := by
  apply Subtype.ext
  exact coefficientTheta_value σ S U n f.val

end Feit.PrincipalLineCoefficientAverageR21
