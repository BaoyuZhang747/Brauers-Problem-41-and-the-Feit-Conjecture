import Feit.E6InvolutionPartitionExponentsR43
import Feit.OrdinaryCoordinates

/-! Split E6: exhaust the ORIGINAL Lusztig series by its actual induced
constituents, then transport the checked 20/2 census. The precise source
inputs concern ordinary induction, the Hecke constituent bijection, and
the original series cardinality. No extension, field bound, or compatibility
of two independently chosen Jordan labellings is an input. The two classes
are defined by Hecke labels, even when q is a square and both fields are Q. -/
noncomputable section
namespace Feit.E6OriginalSeriesExhaustionR44
open PartitionJordanStringsR3 E6InvolutionPartitionExponentsR43

abbrev Label := PartitionOf 6 × Fin 2

variable {G : Type*} [Group G]
  (series : Finset (OrdinaryIrreducibleCharacter G))
  (constituent : Label → OrdinaryIrreducibleCharacter G)
  (hin : ∀ l, constituent l ∈ series)
  (hdistinct : Function.Injective constituent)
  (hseries : series.card = 22)

def originalMap (l : Label) : {chi // chi ∈ series} := ⟨constituent l, hin l⟩

include hdistinct hseries in
theorem originalMap_bijective :
    Function.Bijective (originalMap series constituent hin) := by
  classical
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, ?_⟩
  · intro a b hab
    exact hdistinct (congrArg Subtype.val hab)
  · simpa only [Fintype.card_coe, hseries] using label_card

/-- This labels the original series by the SAME induced constituents. -/
def originalEquiv : Label ≃ {chi // chi ∈ series} :=
  Equiv.ofBijective (originalMap series constituent hin)
    (originalMap_bijective series constituent hin hdistinct hseries)

theorem originalEquiv_value (l : Label) :
    (originalEquiv series constituent hin hdistinct hseries l).val = constituent l := rfl

include hin hdistinct hseries in
/-- Every original character is one of the actual induced constituents. -/
theorem original_exhaustion (chi : OrdinaryIrreducibleCharacter G) (hchi : chi ∈ series) :
    ∃ l : Label, constituent l = chi := by
  obtain ⟨l, hl⟩ := (originalEquiv series constituent hin hdistinct hseries).surjective ⟨chi,hchi⟩
  exact ⟨l, congrArg Subtype.val hl⟩

/-- The selected Hecke label of each original character, not a new character. -/
def originalLabel (chi : {chi // chi ∈ series}) : Label :=
  (originalEquiv series constituent hin hdistinct hseries).symm chi

theorem original_label_affords (chi : {chi // chi ∈ series}) :
    constituent (originalLabel series constituent hin hdistinct hseries chi) = chi.val := by
  exact congrArg Subtype.val
    ((originalEquiv series constituent hin hdistinct hseries).apply_symm_apply chi)

theorem odd_original_card :
    Fintype.card {chi : {chi // chi ∈ series} //
      partitionExponent (originalLabel series constituent hin hdistinct hseries chi).1 % 2 = 1} = 2 := by
  classical
  let e : {chi : {chi // chi ∈ series} //
      partitionExponent (originalLabel series constituent hin hdistinct hseries chi).1 % 2 = 1} ≃
      {l : Label // partitionExponent l.1 % 2 = 1} :=
    (originalEquiv series constituent hin hdistinct hseries).symm.subtypeEquiv (fun chi => Iff.rfl)
  exact (Fintype.card_congr e).trans odd_label_card

theorem even_original_card :
    Fintype.card {chi : {chi // chi ∈ series} //
      partitionExponent (originalLabel series constituent hin hdistinct hseries chi).1 % 2 = 0} = 20 := by
  classical
  let e : {chi : {chi // chi ∈ series} //
      partitionExponent (originalLabel series constituent hin hdistinct hseries chi).1 % 2 = 0} ≃
      {l : Label // partitionExponent l.1 % 2 = 0} :=
    (originalEquiv series constituent hin hdistinct hseries).symm.subtypeEquiv (fun chi => Iff.rfl)
  exact (Fintype.card_congr e).trans even_label_card

end Feit.E6OriginalSeriesExhaustionR44
