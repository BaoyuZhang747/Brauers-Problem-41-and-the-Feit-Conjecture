import Feit.B3PerfectQuotientActionsR44
import Feit.B3OriginalPairedQuadraticR44
import Feit.CyclotomicConjugation

/-! The original B8 duality actor on the same perfect Spin cover.
The nonsquare diagonal actor is supplied on the actual simple quotient,
with its actual lift square. Injective centre-quotient descent derives its
cover commutation and inner-diagonal coset. The chosen GSpin character's
central quotient twists make the literal diagonal pair rational. Complex
conjugation therefore fixes rho or exchanges that pair, and the identity
or the same lifted actor supplies the required middle duality.
No cover commutation, rational-pair, character-duality or involution premise
is supplied. Actual nonsquare matrix/lift and canonical Theta/Jordan source
applications remain explicit, as do the separate B7 basic-set inputs. -/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.B3OriginalPairedDualityR44

variable {N S : Type*} [Group N] [Group S] [Fintype N] [Fintype S]
  [Group.IsPerfect N] (pi : N →* S) (hpi : Function.Surjective pi)
  (hker : pi.ker = Subgroup.center N)

local notation "desc" => CenterQuotientAutomorphisms.automorphismHom pi hpi hker

include hpi hker in
theorem commute_from_quotient (phi beta : MulAut N) (phiS betaS : MulAut S)
    (hfield : ∀ n, pi (phi n) = phiS (pi n))
    (hbeta : ∀ n, pi (beta n) = betaS (pi n)) (k : ℕ)
    (hcomm : Commute betaS (phiS ^ k)) : Commute beta (phi ^ k) := by
  apply CenterQuotientAutomorphisms.automorphismHom_injective pi hpi hker
  rw [map_mul, map_mul, map_pow,
    B3PerfectQuotientActionsR44.descent_from_square pi hpi hker phi phiS hfield,
    B3PerfectQuotientActionsR44.descent_from_square pi hpi hker beta betaS hbeta]
  exact hcomm

include hpi hker in
theorem inner_diagonal_from_quotient (beta delta : MulAut N) (betaS deltaS : MulAut S)
    (hbeta : ∀ n, pi (beta n) = betaS (pi n))
    (hdelta : ∀ n, pi (delta n) = deltaS (pi n))
    (hcoset : ∃ s : S, betaS = MulAut.conj s * deltaS) :
    ∃ n : N, beta = MulAut.conj n * delta := by
  obtain ⟨s, hs⟩ := hcoset
  obtain ⟨n, rfl⟩ := hpi s
  refine ⟨n, ?_⟩
  apply CenterQuotientAutomorphisms.automorphismHom_injective pi hpi hker
  rw [map_mul, B3PerfectQuotientActionsR44.descent_conjugation pi hpi hker,
    B3PerfectQuotientActionsR44.descent_from_square pi hpi hker beta betaS hbeta,
    B3PerfectQuotientActionsR44.descent_from_square pi hpi hker delta deltaS hdelta]
  exact hs

include hpi hker in
/-- Derive the actual middle duality actor, choosing the identity exactly
when the same rho is real. The quotient actor need not have order two. -/
theorem exists_original_duality
    (phi delta beta : MulAut N) (phiS deltaS betaS : MulAut S)
    (hfield : ∀ n, pi (phi n) = phiS (pi n))
    (hdelta : ∀ n, pi (delta n) = deltaS (pi n))
    (hbeta : ∀ n, pi (beta n) = betaS (pi n)) (k : ℕ)
    (hcomm : Commute betaS (phiS ^ k))
    (hcoset : ∃ s : S, betaS = MulAut.conj s * deltaS)
    (rho : OrdinaryIrreducibleCharacter N)
    (hdiagonal : ¬ ∀ n, rho.character (delta n) = rho.character n)
    {H : Type*} [Group H] [Finite H] (M : Subgroup H) [M.Normal]
    (spin : N ≃* M) (Theta : Irr H)
    (hrestriction : ∀ n : M, Theta (n : H) =
      rho.character (spin.symm n) + rho.character (delta (spin.symm n)))
    (htwist : ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      ∃ nu : H ⧸ M →* ℂˣ, ∀ a : H,
        (sigma (Theta.closureValue a) : ℂ) =
          (nu (QuotientGroup.mk' M a) : ℂ) * Theta a)
    (hM : BrauerRealisationInput M) :
    ∃ b : MulAut N, Commute b (phi ^ k) ∧
      ∀ n : N, rho.character (b n) = star (rho.character n) := by
  classical
  by_cases hreal : ∀ n : N, rho.character n = star (rho.character n)
  · exact ⟨1, by simp [Commute], by simpa using hreal⟩
  · let chi : Irr M := Irr.ofOrdinary (rho.pullbackOfEquiv spin.symm)
    let psi : Irr M := Irr.ofOrdinary (rho.pullbackOfEquiv (spin.symm.trans delta))
    have hne : chi ≠ psi := by
      intro he
      apply hdiagonal
      intro n
      have hv := congrArg (fun z : Irr M => z (spin n)) he
      change rho.character (spin.symm (spin n)) =
        rho.character (delta (spin.symm (spin n))) at hv
      simpa only [spin.symm_apply_apply] using hv.symm
    have hres : ∀ n : M, Theta (n : H) = chi n + psi n := hrestriction
    have hsum := B3CentralTwistPairR44.rational_pair_sum M Theta chi psi hres htwist
    have hp := B3RationalPairQuadraticR44.conjugate_mem_pair hM chi psi hne hsum
      closureConjugation
    have hdual : ∀ n : N, rho.character (delta n) = star (rho.character n) := by
      rcases hp with hp | hp
      · exfalso
        apply hreal
        intro n
        have hv := congrArg (fun z : Irr M => z (spin n)) hp
        rw [Irr.galoisConjugate_apply, closureConjugation_coe, Irr.closureValue_coe] at hv
        change star (rho.character (spin.symm (spin n))) =
          rho.character (spin.symm (spin n)) at hv
        simpa only [spin.symm_apply_apply] using hv.symm
      · intro n
        have hv := congrArg (fun z : Irr M => z (spin n)) hp
        rw [Irr.galoisConjugate_apply, closureConjugation_coe, Irr.closureValue_coe] at hv
        change star (rho.character (spin.symm (spin n))) =
          rho.character (delta (spin.symm (spin n))) at hv
        simpa only [spin.symm_apply_apply] using hv.symm
    refine ⟨beta, commute_from_quotient pi hpi hker phi beta phiS betaS
      hfield hbeta k hcomm, ?_⟩
    obtain ⟨n0, hn0⟩ := inner_diagonal_from_quotient pi hpi hker beta delta betaS deltaS
      hbeta hdelta hcoset
    intro n
    rw [hn0]
    change rho.character (n0 * delta n * n0⁻¹) = star (rho.character n)
    exact (rho.character_conj (delta n) n0).trans (hdual n)

end Feit.B3OriginalPairedDualityR44
