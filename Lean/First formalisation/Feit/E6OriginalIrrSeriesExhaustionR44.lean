import Feit.E6OriginalSeriesExhaustionR44
import Feit.CharacterTypes

/-! Original E6 series exhaustion at the level of CHARACTER FUNCTIONS.
OrdinaryIrreducibleCharacter stores a matrix realization: distinct records
alone do not imply distinct characters. The Carter constituent dictionary
therefore supplies injectivity after Irr.ofOrdinary. The old model-level
selector remains valid and is reused only for its intended bookkeeping.
This file derives the actual Irr-level
bijection, retaining the same original models and the native 20/2 labels. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6OriginalIrrSeriesExhaustionR44
open E6OriginalSeriesExhaustionR44 E6InvolutionPartitionExponentsR43

variable {G : Type*} [Group G]
  (series : Finset (Irr G)) (constituent : Label → OrdinaryIrreducibleCharacter G)
  (hin : ∀ l, Irr.ofOrdinary (constituent l) ∈ series)
  (hdistinct : Function.Injective (fun l => Irr.ofOrdinary (constituent l)))
  (hseries : series.card = 22)

def actualMap (l : Label) : {chi // chi ∈ series} :=
  ⟨Irr.ofOrdinary (constituent l), hin l⟩

include hdistinct hseries in
theorem actualMap_bijective : Function.Bijective (actualMap series constituent hin) := by
  classical
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, ?_⟩
  · intro a b hab
    exact hdistinct (congrArg Subtype.val hab)
  · simpa only [Fintype.card_coe, hseries] using label_card

/-- The original rational series of trace characters, not matrix records. -/
def actualEquiv : Label ≃ {chi // chi ∈ series} :=
  Equiv.ofBijective (actualMap series constituent hin)
    (actualMap_bijective series constituent hin hdistinct hseries)

def actualLabel (chi : {chi // chi ∈ series}) : Label :=
  (actualEquiv series constituent hin hdistinct hseries).symm chi

theorem actual_label_character (chi : {chi // chi ∈ series}) :
    Irr.ofOrdinary (constituent (actualLabel series constituent hin hdistinct hseries chi)) =
      chi.val := by
  exact congrArg Subtype.val
    ((actualEquiv series constituent hin hdistinct hseries).apply_symm_apply chi)

/-- Transport the already constructed model by equality of its actual trace. -/
theorem selected_model_character (chi : {chi // chi ∈ series}) :
    (constituent (actualLabel series constituent hin hdistinct hseries chi)).character =
      (chi.val : G → ℂ) := by
  exact congrArg (fun c : Irr G => (c : G → ℂ))
    (actual_label_character series constituent hin hdistinct hseries chi)

theorem odd_actual_card :
    Fintype.card {chi : {chi // chi ∈ series} //
      partitionExponent (actualLabel series constituent hin hdistinct hseries chi).1 % 2 = 1} = 2 := by
  classical
  let e : {chi : {chi // chi ∈ series} //
      partitionExponent (actualLabel series constituent hin hdistinct hseries chi).1 % 2 = 1} ≃
      {l : Label // partitionExponent l.1 % 2 = 1} :=
    (actualEquiv series constituent hin hdistinct hseries).symm.subtypeEquiv (fun chi => Iff.rfl)
  exact (Fintype.card_congr e).trans odd_label_card

theorem even_actual_card :
    Fintype.card {chi : {chi // chi ∈ series} //
      partitionExponent (actualLabel series constituent hin hdistinct hseries chi).1 % 2 = 0} = 20 := by
  classical
  let e : {chi : {chi // chi ∈ series} //
      partitionExponent (actualLabel series constituent hin hdistinct hseries chi).1 % 2 = 0} ≃
      {l : Label // partitionExponent l.1 % 2 = 0} :=
    (actualEquiv series constituent hin hdistinct hseries).symm.subtypeEquiv (fun chi => Iff.rfl)
  exact (Fintype.card_congr e).trans even_label_card

end Feit.E6OriginalIrrSeriesExhaustionR44
