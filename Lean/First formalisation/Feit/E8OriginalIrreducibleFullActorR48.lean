import Feit.E8OriginalIrreducibleInductionR48
import Feit.E8RankOneOriginalFullActorR48

/-! Original E8 split-prime E7-Levi branch through the literal S/field ambient.
The exact GM3.3.22 ordinary irreducible induction constructs the pair; the
retained original ambient adapter identifies its full action and the SAME
proper standard parabolic. No fresh actor theory or desired relation premise.
This is one original branch, not the entire split-prime proposition.
-/
noncomputable section
set_option Elab.async false
namespace Feit.E8OriginalIrreducibleFullActorR48
open CyclicAutomorphismAmbient MultiplicityOneTheoremR6
open E8RankOneOriginalFullActorR48 CoprimeMultiplicitySourceGeometryR2

variable {S : Type} [Group S] [Fintype S]
  (phi : MulAut S) (P : Subgroup S)
local notation "N" => normal phi
local notation "H" => CyclicLiftQuotientR14.carrier phi P 1

theorem original_irreducible_full_actor
    (hP : P.map phi.toMonoidHom = P) (hproper : P < ⊤)
    (hfaithful : Function.Injective (CyclicLiftSourceTransportR14.action phi))
    (hfull : Function.Surjective (CyclicLiftSourceTransportR14.action phi))
    (theta : Irr ((N).subgroupOf H))
    (htheta : ∀ a : H, ∀ m : (N).subgroupOf H,
      theta (conjugationAction ((N).subgroupOf H) a m) = theta m)
    (chi : Irr N)
    (hdecomp : inducedCharacterFunction ((H).subgroupOf N)
      (intersectionCharacter N H theta) = (chi : N → ℂ))
    (hA : BrauerRealisationInput (Ambient phi)) (hH : BrauerRealisationInput H)
    (rhoS : OrdinaryIrreducibleCharacter S)
    (hchar : ∀ n : N, chi n = rhoS.character ((normalEquiv phi).symm n)) :
    ∃ R : CyclotomicMatchedPairRealization S rhoS rhoS.automorphismStabilizer,
      R.ambient = Ambient phi ∧ HEq R.normal N ∧ HEq R.lower H ∧
      (R.lower.subgroupOf R.normal).map R.normalEquiv.toMonoidHom = P ∧
      HEq R.pair.alpha (theta.realization.pullbackOfEquiv (intersectionEquiv N H).symm) ∧
      R.pair.alpha.field = theta.field ∧ rhoS.field ≤ theta.field := by
  obtain ⟨D, hlow, hfield, hupperfield⟩ :=
    E8OriginalIrreducibleInductionR48.original_induced_matched N H
      (CyclicLiftQuotientR14.ambient_cover phi P 1)
      (original_intersection_proper phi P hP hproper) (original_centralizer phi hfaithful)
      theta htheta chi hdecomp hA hH
  have hcharfield : chi.field = rhoS.field := by
    change characterField (chi : N → ℂ) = characterField rhoS.character
    rw [show (chi : N → ℂ) = rhoS.character ∘ (normalEquiv phi).symm from funext hchar]
    exact characterField_comp_eq_of_surjective rhoS.character (normalEquiv phi).symm
      (normalEquiv phi).symm.surjective
  let R := originalRealization phi P chi rhoS hchar hfull D
  refine ⟨R, rfl, HEq.rfl, HEq.rfl, ?_, ?_, hfield, ?_⟩
  · exact original_parabolic_image phi P hP
  · exact heq_of_eq hlow
  · rwa [hcharfield] at hupperfield

#check original_irreducible_full_actor
end Feit.E8OriginalIrreducibleFullActorR48
