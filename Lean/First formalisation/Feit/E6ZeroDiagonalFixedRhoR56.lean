import Feit.E6ZeroFixedCharacterActorR55
import Feit.SourceAbelianTwoRealExtension

/-! ZERO Step5 on the original diagonal-fixed covering character.
The actual cyclic odd quotient gives the unique real extension to D.
Its field and invariance under the prescribed outer action are derived,
using the SAME descended character and actual lifts to Q. No rho, rational
rho, or invariant-rho outcome is supplied. Diagonal-fixedness, rationality
of original chi and the structural quotient/action/lift data remain internal.
This constructs the input for the series caller, not an exhaustive family. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6ZeroDiagonalFixedRhoR56
open CharacterExtensions E6ZeroFixedCharacterActorR55

variable {D : Type} [Group D] [Finite D] (S : Subgroup D) [S.Normal] (theta : Irr S)

/-- Uniqueness fixes the SAME real extension under the actual domain map. -/
theorem unique_real_domain_fixed (rho : CharacterExtensions S theta)
    (hreal : ∀ d : D, star (rho d) = rho d)
    (hunique : ∀ Y : CharacterExtensions S theta,
      (∀ d : D, star (Y d) = Y d) → Y = rho)
    (j : MulAut D) (hmap : S.map j.toMonoidHom = S)
    (hfixed : ∀ s : S, theta (subgroupAut S j hmap s) = theta s) :
    ∀ d : D, rho.val (j d) = rho.val d := by
  let Y : CharacterExtensions S theta := ⟨Irr.domainConjugate j rho.val, by
    intro s
    rw [Irr.domainConjugate_apply]
    change rho.val ((subgroupAut S j hmap s : S) : D) = theta s
    exact (rho.property _).trans (hfixed s)⟩
  have hYreal : ∀ d : D, star (Y d) = Y d := by
    intro d
    change star (Irr.domainConjugate j rho.val d) = Irr.domainConjugate j rho.val d
    simpa only [Irr.domainConjugate_apply] using hreal (j d)
  have he := hunique Y hYreal
  intro d
  have hv := congrArg (fun Z : CharacterExtensions S theta => Z.val d) he
  simpa only [Y, Irr.domainConjugate_apply] using hv

/-- Produce rho, its exact field and actual outer invariance from original chi. -/
theorem exists_original_rho
    {Q E : Type} [Group Q] [Group E]
    (pi : Q →* S) (hpi : Function.Surjective pi)
    (hker : pi.ker = Subgroup.center Q)
    (chi : OrdinaryIrreducibleCharacter Q) (hcentral : chi.centralCharacter = 1)
    (hrational : chi.field = ⊥)
    [IsCyclic (D ⧸ S)] (hodd : Odd (Nat.card (D ⧸ S)))
    (hD : BrauerRealisationInput D)
    (hdiagonal : ∀ d : D, ∀ s : S,
      (simpleCharacter S pi hpi hker chi hcentral).character (conjugationAction S d s) =
        (simpleCharacter S pi hpi hker chi hcentral).character s)
    (action : E →* MulAut D) (hmap : ∀ e, S.map (action e).toMonoidHom = S)
    (lift : E → MulAut Q)
    (hlift : ∀ e q, pi (lift e q) = subgroupAut S (action e) (hmap e) (pi q))
    (hchi : ∀ e q, chi.character (lift e q) = chi.character q) :
    let theta : Irr S := Irr.ofOrdinary (simpleCharacter S pi hpi hker chi hcentral)
    ∃ rho : CharacterExtensions S theta,
      (∀ d : D, star (rho d) = rho d) ∧ rho.val.field = chi.field ∧
      rho.val.field = ⊥ ∧ (∀ e d, rho.val (action e d) = rho.val d) ∧
      ∀ Y : CharacterExtensions S theta,
        (∀ d : D, star (Y d) = Y d) → Y = rho := by
  let theta := Irr.ofOrdinary (simpleCharacter S pi hpi hker chi hcentral)
  have hfield : theta.field = chi.field :=
    (Irr.field_ofOrdinary _).trans (simpleCharacter_field S pi hpi hker chi hcentral)
  have htheta : theta.field = ⊥ := hfield.trans hrational
  obtain ⟨rho,hreal,hrhofield,hunique⟩ := CharacterExtensions.unique_real_extension
    S theta hodd hD hdiagonal (theta.real_values_of_rational htheta)
  refine ⟨rho,hreal,hrhofield.trans hfield,hrhofield.trans htheta,?_,hunique⟩
  intro e d
  apply unique_real_domain_fixed S theta rho hreal hunique (action e) (hmap e) _ d
  intro s
  obtain ⟨q,rfl⟩ := hpi s
  change (simpleCharacter S pi hpi hker chi hcentral).character
    (subgroupAut S (action e) (hmap e) (pi q)) =
      (simpleCharacter S pi hpi hker chi hcentral).character (pi q)
  rw [← hlift e q, simpleCharacter_apply, simpleCharacter_apply]
  exact hchi e q

end Feit.E6ZeroDiagonalFixedRhoR56
