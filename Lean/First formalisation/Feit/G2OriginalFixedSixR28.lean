import Feit.G2ProjectiveAutomorphismEquivalenceR27
import Feit.EndomorphismFixedPeriodR11

/-! The fixed-six subgroup and its faithful line on the original point group.
The supplied recognition is the precise E2/U small-Ree identification from
Malle--Testerman, Remark 24.18; it is not asserted for arbitrary point groups.
All subgroup and character conclusions are constructed from that map. -/

noncomputable section
namespace Feit.G2OriginalFixedSixR28
open G2F8CoefficientActionR26 G2FixedSixModelR26 G2FixedSixCharacterR26
open G2ProjectiveSixModelR26 G2ProjectiveAutomorphismEquivalenceR27

variable {X : Type*} [Group X] (sigma : X →* X)
  (recognition : EndomorphismFixedPeriodR11.fixed sigma 1 ≃* MulAut PSL)

def fixedTransport : Ambient ≃* EndomorphismFixedPeriodR11.fixed sigma 1 :=
  (ambientEquiv.trans automorphismEquiv).trans recognition.symm

def transport : Ambient →* X :=
  (EndomorphismFixedPeriodR11.fixed sigma 1).subtype.comp
    (fixedTransport sigma recognition).toMonoidHom

theorem transport_injective : Function.Injective (transport sigma recognition) :=
  Subtype.val_injective.comp (fixedTransport sigma recognition).injective

theorem transport_fixed (a : Ambient) :
    sigma (transport sigma recognition a) = transport sigma recognition a := by
  unfold transport
  change sigma ((fixedTransport sigma recognition a) : X) = (fixedTransport sigma recognition a : X)
  simpa only [EndomorphismFixedPeriodR11.mem_fixed, Function.iterate_one] using
    (fixedTransport sigma recognition a).property

def originalEmbedding : C2 × C3 →* X :=
  (transport sigma recognition).comp productEmbedding

theorem originalEmbedding_injective :
    Function.Injective (originalEmbedding sigma recognition) :=
  (transport_injective sigma recognition).comp productEmbedding_injective

def lower : Subgroup X := (originalEmbedding sigma recognition).range

def originalProductEquiv : C2 × C3 ≃* lower sigma recognition :=
  MonoidHom.ofInjective (originalEmbedding_injective sigma recognition)

theorem lower_card : Nat.card (lower sigma recognition) = 6 := by
  rw [← Nat.card_congr (originalProductEquiv sigma recognition).toEquiv,
    Nat.card_congr productEquiv.toEquiv]
  exact range_card

theorem lower_fixed (l : lower sigma recognition) : sigma l.val = l.val := by
  obtain ⟨a, ha⟩ := l.property
  change transport sigma recognition (productEmbedding a) = l.val at ha
  rw [← ha]
  exact transport_fixed sigma recognition (productEmbedding a)

theorem lower_commutative : IsMulCommutative (lower sigma recognition) := by
  refine ⟨⟨fun a b => ?_⟩⟩
  apply (originalProductEquiv sigma recognition).symm.injective
  simp only [map_mul, mul_comm]

def originalV : lower sigma recognition :=
  originalProductEquiv sigma recognition (Multiplicative.ofAdd 1, 1)

def originalZ : lower sigma recognition :=
  originalProductEquiv sigma recognition (1, Multiplicative.ofAdd 1)

theorem originalV_val : (originalV sigma recognition : X) = transport sigma recognition v := by
  change transport sigma recognition (productEmbedding _) = _
  rw [productEmbedding_left_generator]

theorem originalZ_val : (originalZ sigma recognition : X) = transport sigma recognition z := by
  change transport sigma recognition (productEmbedding _) = _
  rw [productEmbedding_right_generator]

theorem originalV_order : orderOf (originalV sigma recognition : X) = 2 := by
  rw [originalV_val, orderOf_injective _ (transport_injective sigma recognition), v_order]

theorem originalZ_order : orderOf (originalZ sigma recognition : X) = 3 := by
  rw [originalZ_val, orderOf_injective _ (transport_injective sigma recognition), z_order]

theorem originalV_commutes_originalZ :
    Commute (originalV sigma recognition : X) (originalZ sigma recognition : X) := by
  rw [originalV_val, originalZ_val]
  exact v_commutes_z.map (transport sigma recognition)

theorem recognition_v : recognition (fixedTransport sigma recognition v) =
    MulAut.conj (projectivization (MatrixNormCarrier.unipotent (1 : F8))) := by
  change recognition (recognition.symm (automorphismEquiv (ambientEquiv v))) = _
  rw [MulEquiv.apply_symm_apply, automorphismEquiv_v]

theorem recognition_z : recognition (fixedTransport sigma recognition z) =
    projectiveAction G2F8CoefficientActionR26.frobenius := by
  change recognition (recognition.symm (automorphismEquiv (ambientEquiv z))) = _
  rw [MulEquiv.apply_symm_apply, automorphismEquiv_z]

def originalLambda : lower sigma recognition →* ℂˣ :=
  productLine.comp (originalProductEquiv sigma recognition).symm.toMonoidHom

theorem originalLambda_injective : Function.Injective (originalLambda sigma recognition) :=
  productLine_injective.comp (originalProductEquiv sigma recognition).symm.injective

theorem originalLambda_v : (originalLambda sigma recognition (originalV sigma recognition) : ℂ) = -1 := by
  change (productLine ((originalProductEquiv sigma recognition).symm
    (originalProductEquiv sigma recognition (Multiplicative.ofAdd 1, 1))) : ℂ) = -1
  rw [MulEquiv.symm_apply_apply]
  simpa only [productLine, MonoidHom.coprod_apply, map_one, mul_one] using epsilon_generator

theorem originalLambda_z : originalLambda sigma recognition (originalZ sigma recognition) = zeta3 := by
  change productLine ((originalProductEquiv sigma recognition).symm
    (originalProductEquiv sigma recognition (1, Multiplicative.ofAdd 1))) = zeta3
  rw [MulEquiv.symm_apply_apply]
  simpa only [productLine, MonoidHom.coprod_apply, map_one, one_mul] using psi_generator

theorem originalLambda_field :
    characterField (fun l => (originalLambda sigma recognition l : ℂ)) = cyclotomicField 3 := by
  exact (characterField_comp_eq_of_surjective (fun a => (productLine a : ℂ))
    (originalProductEquiv sigma recognition).symm
    (originalProductEquiv sigma recognition).symm.surjective).trans productLine_field

theorem originalLambda_field_adjoin :
    characterField (fun l => (originalLambda sigma recognition l : ℂ)) =
      IntermediateField.adjoin ℚ {(zeta3 : ℂ)} :=
  (originalLambda_field sigma recognition).trans
    (cyclotomicField_eq_adjoin_primitiveRoot (by decide) zeta3_primitive)

end Feit.G2OriginalFixedSixR28
