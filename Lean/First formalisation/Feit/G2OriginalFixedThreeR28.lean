import Feit.G2OriginalFixedSixR28

/-! The original z-subgroup and its prescribed line, obtained by restricting
the already constructed fixed-six embedding to its C3 factor. -/
noncomputable section
namespace Feit.G2OriginalFixedThreeR28
open G2F8CoefficientActionR26 G2FixedSixModelR26 G2FixedSixCharacterR26

variable {X : Type*} [Group X] (sigma : X →* X)
  (recognition : EndomorphismFixedPeriodR11.fixed sigma 1 ≃*
    MulAut G2ProjectiveSixModelR26.PSL)

def embedding : C3 →* X :=
  (G2OriginalFixedSixR28.originalEmbedding sigma recognition).comp (MonoidHom.inr C2 C3)

theorem embedding_injective : Function.Injective (embedding sigma recognition) := by
  intro a b h
  have he : ((1 : C2), a) = (1, b) :=
    G2OriginalFixedSixR28.originalEmbedding_injective sigma recognition h
  exact congrArg Prod.snd he

def lower : Subgroup X := (embedding sigma recognition).range

def originalEquiv : C3 ≃* lower sigma recognition :=
  MonoidHom.ofInjective (embedding_injective sigma recognition)

theorem lower_card : Nat.card (lower sigma recognition) = 3 := by
  rw [← Nat.card_congr (originalEquiv sigma recognition).toEquiv]
  exact c3_card

theorem lower_fixed (l : lower sigma recognition) : sigma l.val = l.val := by
  obtain ⟨c, hc⟩ := l.property
  have hl : l.val ∈ G2OriginalFixedSixR28.lower sigma recognition := by
    exact ⟨(1, c), hc⟩
  exact G2OriginalFixedSixR28.lower_fixed sigma recognition ⟨l.val, hl⟩

theorem lower_commutative : IsMulCommutative (lower sigma recognition) := by
  refine ⟨⟨fun a b => ?_⟩⟩
  apply (originalEquiv sigma recognition).symm.injective
  simp only [map_mul, mul_comm]

theorem generator_same_originalZ :
    (originalEquiv sigma recognition (Multiplicative.ofAdd 1) : X) =
      (G2OriginalFixedSixR28.originalZ sigma recognition : X) := rfl

def originalPsi : lower sigma recognition →* ℂˣ :=
  psi.comp (originalEquiv sigma recognition).symm.toMonoidHom

theorem originalPsi_injective : Function.Injective (originalPsi sigma recognition) :=
  psi_injective.comp (originalEquiv sigma recognition).symm.injective

theorem originalPsi_generator :
    originalPsi sigma recognition (originalEquiv sigma recognition (Multiplicative.ofAdd 1)) =
      zeta3 := by
  change psi ((originalEquiv sigma recognition).symm
    (originalEquiv sigma recognition (Multiplicative.ofAdd 1))) = zeta3
  rw [MulEquiv.symm_apply_apply, psi_generator]

theorem originalPsi_field :
    characterField (fun l => (originalPsi sigma recognition l : ℂ)) = cyclotomicField 3 := by
  have hp : characterField (fun c => (psi c : ℂ)) = cyclotomicField 3 := by
    simpa only [c3_card] using
      FaithfulCyclicCharacterExtensionR12.faithful_field psi psi_injective
  exact (characterField_comp_eq_of_surjective (fun c => (psi c : ℂ))
    (originalEquiv sigma recognition).symm
    (originalEquiv sigma recognition).symm.surjective).trans hp

end Feit.G2OriginalFixedThreeR28
