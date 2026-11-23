import Feit.TrialityOriginalCyclicActorR49

/-! The unchanged bounded selector deduction extracted from the timed-out union
wrapper. This independently certifies the actual fixing-root source join. -/
noncomputable section
set_option Elab.async false
namespace Feit.TrialityOriginalFixingRootSelectorR51
open TrialityOriginalFullRealizationR48

/-- The actual fixing root has step one relative to its own cyclic group. -/
theorem original_fixed_step_one {S : Type} [Group S] [Fintype S]
    (phi psi : MulAut S) (chi : Irr S)
    (hsub : Subgroup.zpowers psi=Subgroup.zpowers (phi^selectedPower phi chi)) :
    selectedPower psi chi=1 := by
  letI : Finite (MulAut S) :=
    Finite.of_injective (fun f : MulAut S => (f : S → S)) DFunLike.coe_injective
  have hfix := TrialityOriginalCyclicActorR49.generator_fixed phi chi psi hsub
  have hle : Subgroup.zpowers psi ≤ SelectorStabilizerGeometryR2.automorphisms chi :=
    Subgroup.zpowers_le.mpr hfix
  have hstab : CyclicCharacterStabilizerR12.stabilizer psi chi=⊤ := by
    apply top_unique
    intro g _
    exact hle g.property
  have hcard : Nat.card (CyclicCharacterStabilizerR12.stabilizer psi chi)=orderOf psi := by
    rw [hstab]
    exact (Nat.card_congr (Subgroup.topEquiv :
      (⊤ : Subgroup (Subgroup.zpowers psi)) ≃* Subgroup.zpowers psi).toEquiv).trans
      (Nat.card_zpowers psi)
  change orderOf psi / Nat.card (CyclicCharacterStabilizerR12.stabilizer psi chi)=1
  rw [hcard]
  exact Nat.div_self (orderOf_pos psi)

end Feit.TrialityOriginalFixingRootSelectorR51
