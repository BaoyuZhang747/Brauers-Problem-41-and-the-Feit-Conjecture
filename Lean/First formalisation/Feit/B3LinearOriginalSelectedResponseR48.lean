import Feit.B3LinearOriginalInducedResponseR48
import Feit.CommutantPrimitiveSemilinearReturnR24

/-! Restrict the actual coefficient response to the literal range of the
original central-isotypic projector. Fixedness of that projector is an
operator hypothesis here; the original caller derives it from its rational
word expression. Neither the range action nor the block operator response
is assumed. No single-block dictionary is imposed on the entire induced
commutant. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3LinearOriginalSelectedResponseR48
open Representation B3LinearOriginalInducedResponseR48

variable {G : Type*} [Group G] [Fintype G]
  (B : Subgroup G) (beta : B →* ℂˣ)
  (hbeta : ∀ b, ∃ c : ℚ, (beta b : ℂ) = (c : ℂ))
  (p : IntertwiningMap (original B beta) (original B beta))
  (sigma : ℂ ≃ₐ[ℚ] ℂ)

local instance : RingHomInvPair sigma.toRingEquiv.toRingHom sigma.symm.toRingEquiv.toRingHom :=
  RingHomInvPair.of_ringEquiv sigma.toRingEquiv
local instance : RingHomInvPair sigma.symm.toRingEquiv.toRingHom sigma.toRingEquiv.toRingHom :=
  RingHomInvPair.of_ringEquiv_symm sigma.toRingEquiv

variable (hp : ∀ x, response B beta hbeta sigma (p x) =
  p (response B beta hbeta sigma x))

def selectedResponse : ↥p.range.toSubmodule ≃ₛₗ[sigma.toRingEquiv.toRingHom] ↥p.range.toSubmodule :=
  CommutantPrimitiveSemilinearReturnR24.rangeTransport sigma.toRingEquiv
    (response B beta hbeta sigma) p.toLinearMap p.toLinearMap hp

theorem selectedResponse_apply (x : ↥p.range.toSubmodule) :
    (selectedResponse B beta hbeta p sigma hp x : Space B beta) =
      response B beta hbeta sigma (x : Space B beta) := rfl

theorem selected_right (g : G) (x : ↥p.range.toSubmodule) :
    selectedResponse B beta hbeta p sigma hp (p.range.toRepresentation g x) =
      p.range.toRepresentation g (selectedResponse B beta hbeta p sigma hp x) := by
  apply Subtype.ext
  exact response_right B beta hbeta sigma g (x : Space B beta)

/-- An actual restricted block operator inherits the original response. -/
theorem selected_operator_fixed
    (T : IntertwiningMap p.range.toRepresentation p.range.toRepresentation)
    (T0 : IntertwiningMap (original B beta) (original B beta))
    (hT : ∀ x : ↥p.range.toSubmodule, (T x : Space B beta) = T0 (x : Space B beta))
    (hT0 : ∀ x, response B beta hbeta sigma (T0 x) = T0 (response B beta hbeta sigma x))
    (x : ↥p.range.toSubmodule) :
    selectedResponse B beta hbeta p sigma hp (T x) =
      T (selectedResponse B beta hbeta p sigma hp x) := by
  apply Subtype.ext
  change response B beta hbeta sigma (T x : Space B beta) =
    (T (selectedResponse B beta hbeta p sigma hp x) : Space B beta)
  simp only [hT]
  exact hT0 (x : Space B beta)

end Feit.B3LinearOriginalSelectedResponseR48
