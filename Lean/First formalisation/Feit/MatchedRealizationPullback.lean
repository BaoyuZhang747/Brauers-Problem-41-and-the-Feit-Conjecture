import Feit.ComponentSourceCondition
import Feit.MatchedPullbackData
import Feit.OuterActions

/-!
# The original ambient action pulls back a realized matched pair

A realization identifies its normal group and its entire action image with
the prescribed group and actual conjugation image. This constructs the
action homomorphism needed by the normal-base theorem; action compatibility
is proved from that identification, rather than added as another hypothesis.
-/

noncomputable section
namespace Feit.CyclotomicMatchedPairRealization

universe u
variable {V : Type u} [Group V] (N : Subgroup V) [N.Normal]
  {θ : OrdinaryIrreducibleCharacter N}
  (P : CyclotomicMatchedPairRealization N θ (conjugationImage N))

/-- The exact equality of transported image subgroups is an actual group isomorphism. -/
def originalActionEquiv : P.actionGroup ≃* conjugationImage N :=
  ((MulAut.congr P.normalEquiv).subgroupMap P.actionGroup).trans
    (MulEquiv.subgroupCongr P.action_image)

/-- The ambient group's original conjugation, expressed in the realized action group. -/
def originalAmbientAction : V →* P.actionGroup :=
  (P.originalActionEquiv N).symm.toMonoidHom.comp (conjugationAction N).rangeRestrict

theorem originalAmbientAction_surjective : Function.Surjective (P.originalAmbientAction N) :=
  (P.originalActionEquiv N).symm.surjective.comp (conjugationAction N).rangeRestrict_surjective

theorem originalAmbientAction_transport (v : V) :
    MulAut.congr P.normalEquiv (P.originalAmbientAction N v : MulAut P.normal) =
      conjugationAction N v := by
  have h := (P.originalActionEquiv N).apply_symm_apply ((conjugationAction N).rangeRestrict v)
  exact congrArg Subtype.val h

/-- The normal-base compatibility condition holds for the literal original
conjugation action and the inverse normal-group identification. -/
theorem originalAmbientAction_compatible :
    MatchedPullbackData.ConjugationCompatible P.normalEquiv.symm (P.originalAmbientAction N) := by
  intro v n
  have h := congrArg (fun a : MulAut N => a n) (P.originalAmbientAction_transport N v)
  exact congrArg Subtype.val h

/-- The normal character in the realized pair is still the prescribed trace
when used through the inverse identification in the normal-base theorem. -/
theorem original_normal_trace (n : N) :
    (θ.pullbackOfEquiv P.normalEquiv).character (P.normalEquiv.symm n) = θ.character n := by
  change θ.character (P.normalEquiv (P.normalEquiv.symm n)) = θ.character n
  rw [P.normalEquiv.apply_symm_apply]

end Feit.CyclotomicMatchedPairRealization
