import Feit.UniqueSelectedIrrR2
import Feit.OrdinarySurjectiveInflationR6
import Feit.E6TwistedTwoHeckeDegreesR46

/-! Twisted E6 Step 4 on the SAME Levi and parabolic character.
The unique unipotent cuspidal character is a precise published input,
with stability of that intrinsic predicate under coefficient and field
actions. Its rationality and invariance are derived by uniqueness. The
quadratic line has actual rational values; twisting and inflation construct
the original lambda. No rationality of lambda or of either induced
constituent is supplied. Original Levi identification, cuspidal uniqueness,
predicate stability and rank-one HC decomposition remain cited inputs. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6TwistedCuspidalLambdaR46

variable {L P : Type} [Group L] [Finite L] [Group P] [Finite P]

def rationalLine (theta : L →* ℚˣ) : L →* ℂˣ :=
  (Units.map (algebraMap ℚ ℂ).toMonoidHom).comp theta

@[simp] theorem rationalLine_apply (theta : L →* ℚˣ) (l : L) :
    (rationalLine theta l : ℂ) = ((theta l : ℚ) : ℂ) := rfl

def lambda (projection : P →* L) (hprojection : Function.Surjective projection)
    (theta : L →* ℚˣ) (tau : Irr L) : Irr P :=
  OrdinarySurjectiveInflationR6.inflate projection hprojection
    (tau.twist (rationalLine theta))

theorem lambda_apply (projection : P →* L) (hprojection : Function.Surjective projection)
    (theta : L →* ℚˣ) (tau : Irr L) (p : P) :
    lambda projection hprojection theta tau p =
      ((theta (projection p) : ℚ) : ℂ) * tau (projection p) := by
  simp only [lambda, OrdinarySurjectiveInflationR6.inflate_apply, Irr.twist_apply,
    rationalLine_apply]

theorem lambda_closureValue (projection : P →* L)
    (hprojection : Function.Surjective projection)
    (theta : L →* ℚˣ) (tau : Irr L) (p : P) :
    (lambda projection hprojection theta tau).closureValue p =
      algebraMap ℚ cyclotomicClosure (theta (projection p) : ℚ) *
        tau.closureValue (projection p) := by
  apply Subtype.ext
  simpa using lambda_apply projection hprojection theta tau p

theorem coefficient_fixed (projection : P →* L)
    (hprojection : Function.Surjective projection)
    (theta : L →* ℚˣ) (tau : Irr L)
    (unipotentCuspidal : Irr L → Prop) (htau : unipotentCuspidal tau)
    (hunique : ∀ eta, unipotentCuspidal eta → eta = tau)
    (hL : BrauerRealisationInput L)
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hstable : ∀ eta, unipotentCuspidal eta →
      unipotentCuspidal (Irr.galoisConjugate hL sigma eta)) (p : P) :
    sigma ((lambda projection hprojection theta tau).closureValue p) =
      (lambda projection hprojection theta tau).closureValue p := by
  have ht := UniqueSelectedIrrR2.coefficient_values_fixed unipotentCuspidal tau
    hL htau hunique sigma hstable (projection p)
  rw [lambda_closureValue, map_mul, AlgEquiv.commutes, ht]

theorem domain_fixed (projection : P →* L)
    (hprojection : Function.Surjective projection)
    (theta : L →* ℚˣ) (tau : Irr L)
    (unipotentCuspidal : Irr L → Prop) (htau : unipotentCuspidal tau)
    (hunique : ∀ eta, unipotentCuspidal eta → eta = tau)
    (phiP : MulAut P) (phiL : MulAut L)
    (hsquare : ∀ p, projection (phiP p) = phiL (projection p))
    (htheta : ∀ l, theta (phiL l) = theta l)
    (hstable : ∀ eta, unipotentCuspidal eta →
      unipotentCuspidal (Irr.domainConjugate phiL eta)) (p : P) :
    lambda projection hprojection theta tau (phiP p) =
      lambda projection hprojection theta tau p := by
  rw [lambda_apply, lambda_apply, hsquare, htheta,
    UniqueSelectedIrrR2.domain_values_fixed unipotentCuspidal tau htau hunique
      phiL hstable]

theorem original_induced_two_rational {G : Type} [Group G] [Finite G]
    (U : Subgroup G) (projection : U →* L)
    (hprojection : Function.Surjective projection)
    (theta : L →* ℚˣ) (tau : Irr L)
    (unipotentCuspidal : Irr L → Prop) (htau : unipotentCuspidal tau)
    (hunique : ∀ eta, unipotentCuspidal eta → eta = tau)
    (hL : BrauerRealisationInput L)
    (hstable : ∀ (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) eta,
      unipotentCuspidal eta → unipotentCuspidal (Irr.galoisConjugate hL sigma eta))
    (chi psi : Irr G) (q r : ℕ) (hq : 1 < q) (hr : 0 < r)
    (hGM : psi.degree = q ^ r * chi.degree ∨
      chi.degree = q ^ r * psi.degree)
    (hdecomp : inducedCharacterFunction U
      (lambda projection hprojection theta tau : U → ℂ) = fun g => chi g + psi g)
    (hG : BrauerRealisationInput G) : chi.field = ⊥ ∧ psi.field = ⊥ :=
  E6TwistedTwoHeckeDegreesR46.original_induced_rational U
    (lambda projection hprojection theta tau) chi psi q r hq hr hGM hdecomp hG
    (fun sigma p => coefficient_fixed projection hprojection theta tau
      unipotentCuspidal htau hunique hL sigma (hstable sigma) p)

end Feit.E6TwistedCuspidalLambdaR46
