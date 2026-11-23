import Feit.RationalLineInductionR32
import Feit.CarterCoefficientSemilinearR17

/-! The coefficient response on the original rational-beta induced space
in the linear B3 proof. The response is constructed pointwise, and it
commutes with the actual right action and literal rational HL averages.
No response or fixed-operator conclusion is an input. The identification
of the original T1,T2,J and rational matrix units with these averages
remains the explicit published-source dictionary. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3LinearOriginalInducedResponseR48
open Representation CoinducedSemilinearReturnR13 RadicalAverageTranslationR14
attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {G : Type*} [Group G] [Fintype G] (B : Subgroup G)
  (beta : B →* ℂˣ) (hbeta : ∀ b, ∃ c : ℚ, (beta b : ℂ) = (c : ℂ))
  (sigma : ℂ ≃ₐ[ℚ] ℂ)

local instance : RingHomInvPair sigma.toRingEquiv.toRingHom sigma.symm.toRingEquiv.toRingHom :=
  RingHomInvPair.of_ringEquiv sigma.toRingEquiv
local instance : RingHomInvPair sigma.symm.toRingEquiv.toRingHom sigma.toRingEquiv.toRingHom :=
  RingHomInvPair.of_ringEquiv_symm sigma.toRingEquiv

include hbeta in
theorem inducing_line_fixed (b : B) (v : Fin 1 → ℂ) :
    coordinateSemilinear sigma.toRingEquiv (linearCharacterRepresentation beta b v) =
      linearCharacterRepresentation beta b (coordinateSemilinear sigma.toRingEquiv v) := by
  funext i
  change sigma ((beta b : ℂ) * v i) = (beta b : ℂ) * sigma (v i)
  rw [map_mul]
  obtain ⟨c,hc⟩ := hbeta b
  rw [hc]
  exact congrArg (fun z : ℂ => z * sigma (v i)) (sigma.commutes c)

abbrev Space := Representation.coindV B.subtype (linearCharacterRepresentation beta)
abbrev original := finiteInducedRepresentation B (linearCharacterRepresentation beta)

def response : Space B beta ≃ₛₗ[sigma.toRingEquiv.toRingHom] Space B beta :=
  coindEquiv sigma.toRingEquiv (coordinateSemilinear sigma.toRingEquiv)
    B.subtype (linearCharacterRepresentation beta) (inducing_line_fixed B beta hbeta sigma)

theorem response_apply (f : Space B beta) (x : G) (i : Fin 1) :
    (response B beta hbeta sigma f).val x i = sigma (f.val x i) := rfl

theorem response_right (g : G) (f : Space B beta) :
    response B beta hbeta sigma (original B beta g f) =
      original B beta g (response B beta hbeta sigma f) :=
  coindEquiv_right sigma.toRingEquiv (coordinateSemilinear sigma.toRingEquiv)
    B.subtype (linearCharacterRepresentation beta) (inducing_line_fixed B beta hbeta sigma) g f

/-- This is the literal original averaging dictionary; the scalar is rational.
In particular the intentional J=q^6 B_r normalization is retained. -/
theorem rational_average_fixed
    (T : IntertwiningMap (original B beta) (original B beta))
    (U : Subgroup G) (n : G) (c : ℚ)
    (hT : ∀ f : Space B beta, (T f).val = (c : ℂ) • theta (K := ℂ) U n f.val)
    (f : Space B beta) :
    response B beta hbeta sigma (T f) = T (response B beta hbeta sigma f) := by
  apply Subtype.ext
  change pointwise sigma.toRingEquiv (coordinateSemilinear sigma.toRingEquiv) (T f).val = _
  rw [hT, map_smulₛₗ]
  change sigma (c : ℂ) •
    pointwise sigma.toRingEquiv (coordinateSemilinear sigma.toRingEquiv) (theta (K := ℂ) U n f.val) =
      (T (response B beta hbeta sigma f)).val
  have hc : sigma (c : ℂ) = (c : ℂ) := sigma.commutes c
  rw [hc, CarterCoefficientSemilinearR17.pointwise_theta, hT]
  rfl

end Feit.B3LinearOriginalInducedResponseR48
