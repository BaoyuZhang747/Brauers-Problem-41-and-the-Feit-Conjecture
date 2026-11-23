import Feit.E7ConnectedCoverRealizationR43
import Feit.TypeASourceTransportR43

/-! Upward inflation of an already constructed quotient-character pair to
the actual universal cover. This is the nonfaithful-character attachment for
the exceptional G2 covers, distinct from downward central-quotient descent.
The quotient pair is an internal prior construction, never a published input.
All pullback groups, coefficient matrices and returns use the retained R43
universal pullback; this file only attaches its literal normal model. -/
noncomputable section
set_option Elab.async false
namespace Feit.OriginalFullCoverInflationR54

universe u
variable {U S : Type u} [Group U] [Group S] [Finite U]
  (C : UniversalPerfectCentralCover U S) (hS : Subgroup.center S = ⊥)
  (psi : OrdinaryIrreducibleCharacter S)
  (P : CyclotomicMatchedPairRealization S psi psi.automorphismStabilizer)

/-- The literal action on the selected normal model is its full stabilizer. -/
theorem normal_full_actor :
    P.actionGroup = (psi.pullbackOfEquiv P.normalEquiv).automorphismStabilizer := by
  apply Subgroup.map_injective (f := (MulAut.congr P.normalEquiv).toMonoidHom)
    (MulAut.congr P.normalEquiv).injective
  exact P.action_image.trans
    (TypeASourceTransportR43.stabilizer_map_of_trace psi P.normalEquiv (fun _ => rfl)).symm

include hS in
/-- Centerlessness is transported through the actual normal-group map. -/
theorem normal_center : Subgroup.center P.normal = ⊥ := by
  apply bot_unique
  intro n hn
  have he : P.normalEquiv n ∈ Subgroup.center S := by
    apply Subgroup.mem_center_iff.mpr
    intro s
    obtain ⟨m, rfl⟩ := P.normalEquiv.surjective s
    simpa only [← map_mul] using
      congrArg P.normalEquiv (Subgroup.mem_center_iff.mp hn m)
  have hne : P.normalEquiv n = 1 := by
    simpa only [hS, Subgroup.mem_bot] using he
  exact P.normalEquiv.injective (hne.trans P.normalEquiv.map_one.symm)

/-- The cover map into this exact embedded model, using retained universality. -/
def normal_cover : UniversalPerfectCentralCover U P.normal :=
  C.overCentralQuotient hS
    (P.normalEquiv.symm.toMonoidHom.comp C.projection)
    (P.normalEquiv.symm.surjective.comp C.surjective) (by
      intro u hu
      apply C.central_kernel
      change C.projection u = 1
      have he := congrArg P.normalEquiv hu
      simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        MulEquiv.apply_symm_apply, map_one] using he)

/-- Realize the SAME inflated character and full actor by the retained pullback. -/
def realization (chi : OrdinaryIrreducibleCharacter U)
    (hchar : ∀ u, chi.character u = psi.character (C.projection u)) :
    CyclotomicMatchedPairRealization U chi chi.automorphismStabilizer := by
  let Q : CyclotomicMatchedPairData P.normal P.lower
      (psi.pullbackOfEquiv P.normalEquiv)
      (psi.pullbackOfEquiv P.normalEquiv).automorphismStabilizer :=
    (normal_full_actor psi P) ▸ P.pair
  apply E7ConnectedCoverRealizationR43.fullStabilizerRealization
    (normal_cover C hS psi P) (normal_center hS psi P) Q chi
  intro u
  change chi.character u = psi.character (P.normalEquiv (P.normalEquiv.symm (C.projection u)))
  rw [P.normalEquiv.apply_symm_apply]
  exact hchar u

/-- The literal representation pullback needs no additional character equality. -/
def inflated_realization :
    CyclotomicMatchedPairRealization U (psi.pullback C.projection C.surjective)
      (psi.pullback C.projection C.surjective).automorphismStabilizer :=
  realization C hS psi P (psi.pullback C.projection C.surjective) (fun _ => rfl)

end Feit.OriginalFullCoverInflationR54
